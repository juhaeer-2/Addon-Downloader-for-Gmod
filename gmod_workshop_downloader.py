"""
Garry's Mod Workshop Downloader
===============================

* Modern Circular & Neon-Pink Cyberpunk UI (PySide6 / Qt 6) + full CLI mode.
* Complete In-App Steam Workshop Explorer (replaces needing a web browser):
    - Workshop Home + multi-page Search, Type & Style Tag filters, Quick Chips
    - Direct URL/ID opening, Author Workshop browsing, Navigation History (Back)
    - Multi-image Screenshot Carousel + Full-Resolution Zoom Lightbox
    - Live Comments reader, Changelog viewer, Requirements & DLC resolver
    - Description link extractor, Installed/Update-Available detection, Bookmarks
* Workshop collections expand immediately at ingest time into separate addon entries.
* Downloads via SteamCMD (handles both modern .gma folders and legacy .bin files),
  with isolated 1-by-1 validated retries and parallel gmad / built-in unpacking.

Requirements: Python 3.8+, internet access. Uses PySide6 for the modern GUI
(auto-prompts to install via `pip install pyside6` if missing; `--cli` needs no packages).

Usage:
    python gmod_workshop_downloader.py                      # opens modern cyberpunk GUI
    python gmod_workshop_downloader.py --cli                # interactive terminal mode
    python gmod_workshop_downloader.py LINK_OR_ID [...]     # CLI download
    python gmod_workshop_downloader.py --help
"""
from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import ctypes
import datetime
import gzip
import html as html_lib
import json
import lzma
import os
import re
import shutil
import signal
import struct
import subprocess
import sys
import tarfile
import threading
import time
import traceback
import urllib.error
import urllib.parse
import urllib.request
import webbrowser
import zipfile
import zlib
from pathlib import Path

# --------------------------------------------------------------------------- #
# Constants
# --------------------------------------------------------------------------- #
GMOD_APPID = 4000
BATCH_SIZE = 20
MIN_RETRY_ROUNDS = 10
DEFAULT_BATCH_TIMEOUT = 6 * 60 * 60
DEFAULT_UNPACK_WORKERS = min(6, max(2, os.cpu_count() or 4))

SCRIPT_DIR = Path(__file__).resolve().parent
DATA_DIR = SCRIPT_DIR / "gmod_downloader_data"
CONFIG_FILE = DATA_DIR / "config.json"
MANIFEST_FILE = DATA_DIR / "manifest.json"
BOOKMARKS_FILE = DATA_DIR / "bookmarks.json"
EXTRACT_TMP = DATA_DIR / "tmp"
FAILED_FILE = SCRIPT_DIR / "failed_downloads.txt"

API_BASE = "https://api.steampowered.com/ISteamRemoteStorage/"
ITEM_URL = "https://steamcommunity.com/sharedfiles/filedetails/?id={}"
CHANGELOG_URL = "https://steamcommunity.com/sharedfiles/filedetails/changelog/{}"
AUTHOR_URL = "https://steamcommunity.com/profiles/{}/myworkshopfiles/"
WORKSHOP_HOME_URL = f"https://steamcommunity.com/app/{GMOD_APPID}/workshop/"
BROWSE_URL = "https://steamcommunity.com/workshop/browse/"
IS_WINDOWS = sys.platform.startswith("win")

BROWSER_HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
        "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36"
    ),
    "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
    "Accept-Language": "en-US,en;q=0.9",
    "Cookie": "birthtime=0; mature_content=1; wants_mature_content=1; Steam_Language=english",
}

SUCCESS_RE = re.compile(r'Success\.\s+Downloaded item (\d+) to "(.+?)"', re.I)
ERROR_RE = re.compile(r"ERROR!.*?\bitem (\d+)\b(?:\s+failed\s*\(([^)]+)\))?", re.I)
AUTH_FAIL_RE = re.compile(
    r"(failed login|login failure|login failed|cached credentials not found|"
    r"no cached credentials|invalid password|account logon denied|two-factor code|"
    r"invalid login auth code)",
    re.I,
)
NETWORK_FAIL_RE = re.compile(r"(no connection|timeout|timed out|service unavailable|connection)", re.I)
LOGIN_OK_RE = re.compile(r"(logged in ok|waiting for user info\.\.\.\s*ok|to steam public\.\.\.\s*ok)", re.I)
ANONYMOUS_LABEL = "Anonymous (no login)"


class ApiError(Exception):
    pass


class RateLimitError(ApiError):
    def __init__(self, message: str, retry_after: int = 35) -> None:
        super().__init__(message)
        self.retry_after = retry_after


class GMAError(Exception):
    pass


class GmadFailure(GMAError):
    pass


class Cancelled(Exception):
    pass


class LoginFailed(Exception):
    pass


CANCEL = threading.Event()
POPEN_FLAGS = getattr(subprocess, "CREATE_NO_WINDOW", 0) if IS_WINDOWS else 0

_STEAM_HTTP_LOCK = threading.Lock()
_STEAM_LAST_REQ = 0.0
_STEAM_COOLDOWN_UNTIL = 0.0
_REQ_PAGE_CACHE: dict[str, tuple[list[str], list[str]]] = {}
_ITEM_BUNDLE_CACHE: dict[str, dict] = {}


class Hooks:
    def item_status(self, pid: str, text: str) -> None:
        pass

    def progress(self, fraction: float, text: str) -> None:
        pass


HOOKS = Hooks()


def steam_cooldown_remaining() -> int:
    rem = _STEAM_COOLDOWN_UNTIL - time.monotonic()
    return max(0, int(rem)) if rem > 0 else 0


# --------------------------------------------------------------------------- #
# Helpers
# --------------------------------------------------------------------------- #
def ask_yes_no(prompt: str, default: bool = True, assume_yes: bool = False) -> bool:
    if assume_yes:
        return True
    suffix = " [Y/n]: " if default else " [y/N]: "
    while True:
        try:
            answer = input(prompt + suffix).strip().lower()
        except EOFError:
            return default
        if not answer:
            return default
        if answer in ("y", "yes"):
            return True
        if answer in ("n", "no"):
            return False
        print("Please answer y or n.")


def load_json(path: Path, default):
    try:
        with open(path, "r", encoding="utf-8") as f:
            return json.load(f)
    except (OSError, ValueError):
        return default


def save_json(path: Path, data) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + ".tmp")
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(data, f, indent=2, ensure_ascii=False)
    os.replace(tmp, path)


def has_files(path: Path) -> bool:
    try:
        if path.is_file():
            return path.stat().st_size > 0
        return path.is_dir() and any(p.is_file() and p.stat().st_size > 0 for p in path.rglob("*"))
    except OSError:
        return False


def format_size(num_bytes: int) -> str:
    if num_bytes <= 0:
        return "-"
    size = float(num_bytes)
    for unit in ("B", "KB", "MB", "GB", "TB"):
        if size < 1024.0 or unit == "TB":
            return f"{int(size)} {unit}" if unit == "B" else f"{size:.1f} {unit}"
        size /= 1024.0
    return f"{num_bytes} B"


def format_duration(seconds: float) -> str:
    total = max(0, int(seconds))
    h, rem = divmod(total, 3600)
    m, s = divmod(rem, 60)
    return f"{h:d}:{m:02d}:{s:02d}" if h else f"{m:02d}:{s:02d}"


def format_timestamp(ts: int) -> str:
    if not ts or ts <= 0:
        return "-"
    try:
        return datetime.datetime.fromtimestamp(ts).strftime("%Y-%m-%d")
    except (OSError, OverflowError, ValueError):
        return "-"


def manifest_folder(entry) -> str:
    if isinstance(entry, dict):
        return str(entry.get("folder") or "")
    return str(entry or "")


def manifest_updated(entry) -> int:
    if isinstance(entry, dict):
        try:
            return int(entry.get("updated") or 0)
        except (TypeError, ValueError):
            return 0
    return 0


def open_path(path: Path) -> None:
    try:
        if IS_WINDOWS:
            os.startfile(str(path))  # type: ignore[attr-defined]
        elif sys.platform == "darwin":
            subprocess.Popen(["open", str(path)])
        else:
            subprocess.Popen(["xdg-open", str(path)])
    except OSError:
        pass


def _strip_html(raw: str) -> str:
    text = re.sub(r"<[^>]+>", " ", raw)
    text = html_lib.unescape(text)
    return re.sub(r"\s+", " ", text).strip()


def _html_to_lines(raw: str) -> str:
    text = re.sub(r"<br\s*/?>", "\n", raw, flags=re.I)
    text = re.sub(r"</(?:p|div|li|tr)>", "\n", text, flags=re.I)
    text = re.sub(r"<[^>]+>", "", text)
    text = html_lib.unescape(text)
    text = re.sub(r"[ \t]+\n", "\n", text)
    text = re.sub(r"\n{3,}", "\n\n", text)
    return text.strip()


def _clean_bbcode(raw: str) -> str:
    if not raw:
        return ""
    text = html_lib.unescape(raw)
    text = re.sub(r"\[url=([^\]]+)\](.*?)\[/url\]", r"\2 (\1)", text, flags=re.I | re.S)
    text = re.sub(
        r"\[/?(?:b|i|u|h1|h2|h3|olist|list|\*|code|quote|strike|spoiler|noparse|img|table|tr|td|th)[^\]]*\]",
        "",
        text,
        flags=re.I,
    )
    text = re.sub(r"\n{3,}", "\n\n", text)
    return text.strip()


def _upgrade_steam_img_url(url: str, width: int = 960, height: int = 540) -> str:
    url = html_lib.unescape(url).strip()
    if "steamusercontent.com" in url or "akamaihd.net" in url or "steamstatic.com" in url:
        if "imw=" in url:
            url = re.sub(r"imw=\d+", f"imw={width}", url)
            url = re.sub(r"imh=\d+", f"imh={height}", url)
    return url


def _fetch_html(url: str, timeout: int = 25, min_interval: float = 0.75) -> str:
    global _STEAM_LAST_REQ, _STEAM_COOLDOWN_UNTIL
    with _STEAM_HTTP_LOCK:
        now = time.monotonic()
        if now < _STEAM_COOLDOWN_UNTIL:
            wait_s = max(1, int(_STEAM_COOLDOWN_UNTIL - now))
            raise RateLimitError(f"Steam rate-limited (HTTP 429). Wait ~{wait_s}s.", retry_after=wait_s)
        gap = min_interval - (now - _STEAM_LAST_REQ)
        if gap > 0:
            time.sleep(gap)
        _STEAM_LAST_REQ = time.monotonic()

        req = urllib.request.Request(url, headers=BROWSER_HEADERS)
        try:
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                raw = resp.read()
                encoding = (resp.headers.get("Content-Encoding") or "").lower()
                if "gzip" in encoding or raw[:2] == b"\x1f\x8b":
                    try:
                        raw = gzip.decompress(raw)
                    except OSError:
                        pass
                return raw.decode("utf-8", errors="replace")
        except urllib.error.HTTPError as e:
            if e.code == 429:
                ra = e.headers.get("Retry-After", "") if e.headers else ""
                wait_s = int(ra) if ra.isdigit() else 35
                wait_s = max(10, min(180, wait_s))
                _STEAM_COOLDOWN_UNTIL = time.monotonic() + wait_s
                raise RateLimitError(f"Steam rate-limited (HTTP 429). Wait ~{wait_s}s.", retry_after=wait_s)
            raise


# --------------------------------------------------------------------------- #
# Steam library discovery & input parsing
# --------------------------------------------------------------------------- #
def steam_library_roots() -> list[Path]:
    home = Path.home()
    base_roots = [
        Path(r"C:\Program Files (x86)\Steam"),
        Path(r"C:\Program Files\Steam"),
        home / ".steam/steam",
        home / ".local/share/Steam",
        home / "Steam",
        home / "Library/Application Support/Steam",
    ]
    roots: list[Path] = []
    seen: set[str] = set()

    def add_root(p: Path) -> None:
        key = os.path.normcase(os.path.abspath(p))
        if key not in seen:
            seen.add(key)
            roots.append(p)

    for base in base_roots:
        add_root(base)
        vdf = base / "steamapps/libraryfolders.vdf"
        if vdf.is_file():
            try:
                text = vdf.read_text(encoding="utf-8", errors="replace")
            except OSError:
                continue
            for match in re.finditer(r'"path"\s+"([^"]+)"', text):
                add_root(Path(match.group(1).replace("\\\\", "\\")))
    return roots


def addon_dir_candidates() -> list[Path]:
    rel = Path("steamapps/common/GarrysMod/garrysmod/addons")
    return [r / rel for r in steam_library_roots()]


def parse_ids(text: str) -> tuple[list[str], list[str]]:
    ids: list[str] = []
    bad: list[str] = []
    for tok in re.split(r"[\s,;]+", text.strip()):
        if not tok:
            continue
        if tok.isdigit():
            ids.append(tok)
            continue
        m = (
            re.search(r"[?&]id=(\d+)", tok)
            or re.search(r"(?:sharedfiles|workshop)/(?:filedetails|CommunityFilePage)/(\d+)", tok)
            or re.search(r"filedetails/\?id=(\d+)", tok)
        )
        if m:
            ids.append(m.group(1))
        else:
            bad.append(tok)
    return ids, bad


def dedupe(seq):
    seen = set()
    out = []
    for x in seq:
        if x not in seen:
            seen.add(x)
            out.append(x)
    return out


def prompt_for_ids() -> list[str]:
    print("\nPaste Workshop item or collection links / IDs (one or several per line).")
    print("Press ENTER on an empty line when you are done.\n")
    ids: list[str] = []
    while True:
        try:
            line = input("> ")
        except EOFError:
            break
        if not line.strip():
            if ids:
                break
            print("  The list is empty - paste at least one link or ID.")
            continue
        new, bad = parse_ids(line)
        for b in bad:
            print(f"  Ignored (not a Workshop link or ID): {b}")
        before = len(ids)
        ids = dedupe(ids + new)
        print(
            f"  Added {len(ids) - before} new entr{'y' if len(ids) - before == 1 else 'ies'} "
            f"(list now has {len(ids)})"
        )
    return ids


# --------------------------------------------------------------------------- #
# Steam API, Collections, Requirements, Comments, Changelog & Workshop Browser
# --------------------------------------------------------------------------- #
def api_post(endpoint: str, fields: dict, attempts: int = 4, cancellable: bool = False) -> dict:
    data = urllib.parse.urlencode(fields).encode("utf-8")
    last: Exception | None = None
    for attempt in range(attempts):
        if cancellable and CANCEL.is_set():
            raise Cancelled()
        try:
            req = urllib.request.Request(
                API_BASE + endpoint,
                data=data,
                headers={"User-Agent": "gmod-workshop-downloader/2.0"},
            )
            with urllib.request.urlopen(req, timeout=30) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except (urllib.error.URLError, OSError, ValueError) as e:
            last = e
            time.sleep(1.5 * (attempt + 1))
    raise ApiError(str(last))


def get_details(ids: list[str], cancellable: bool = False) -> dict[str, dict]:
    out: dict[str, dict] = {}
    for i in range(0, len(ids), 100):
        chunk = ids[i:i + 100]
        fields: dict[str, object] = {"itemcount": len(chunk)}
        for n, pid in enumerate(chunk):
            fields[f"publishedfileids[{n}]"] = pid
        resp = api_post("GetPublishedFileDetails/v1/", fields, cancellable=cancellable).get("response", {})
        for d in resp.get("publishedfiledetails", []):
            out[str(d.get("publishedfileid"))] = d
    return out


def get_collection_children_api(collection_id: str) -> list[str]:
    fields = {"collectioncount": 1, "publishedfileids[0]": collection_id}
    try:
        resp = api_post("GetCollectionDetails/v1/", fields, attempts=2).get("response", {})
        for cd in resp.get("collectiondetails", []):
            if cd.get("result") == 1:
                children = cd.get("children", []) or []
                cids: list[str] = []
                for c in children:
                    cid = str(c.get("publishedfileid") or "")
                    if cid and cid.isdigit() and cid != collection_id and cid not in cids:
                        cids.append(cid)
                if cids:
                    return cids
    except Exception:
        pass
    return []


def scrape_collection_children(collection_id: str) -> tuple[str, list[str]]:
    url = ITEM_URL.format(collection_id)
    title = ""
    cids: list[str] = []
    try:
        page_html = _fetch_html(url, timeout=20)
        m_title = (
            re.search(r'<div\s+class="workshopItemTitle"[^>]*>([^<]+)</div>', page_html, re.I)
            or re.search(
                r"<title>Steam Community\s*::\s*Workshop Collection\s*::\s*([^<]+)</title>",
                page_html,
                re.I,
            )
        )
        if m_title:
            title = html_lib.unescape(m_title.group(1).strip())

        m_section = re.search(
            r'<div\s+class="collectionChildren"[^>]*>([\s\S]*?)</div>\s*</div>', page_html, re.I
        )
        section = m_section.group(1) if m_section else page_html

        raw_ids = re.findall(r'id="(?:sharedfile|item)_(\d+)"', section)
        if not raw_ids:
            raw_ids = re.findall(r'href="[^"]*?[?&]id=(\d+)"', html_lib.unescape(section))

        for cid in raw_ids:
            if cid != collection_id and cid.isdigit() and cid not in cids:
                cids.append(cid)
    except Exception:
        pass
    return title, cids


def resolve_items(input_ids: list[str], status_cb=None):
    details: dict[str, dict] = {}
    ordered: list[str] = []
    problems: list[tuple[str, str]] = []
    collections_expanded: list[tuple[str, str, int]] = []
    queued = set(input_ids)
    queue_ids = list(input_ids)
    expanded: set[str] = set()
    api_down = False

    while queue_ids:
        current, queue_ids = queue_ids, []
        need = [i for i in current if i not in details]
        if need and not api_down:
            if status_cb:
                status_cb(f"Fetching metadata for {len(need)} item(s)...")
            try:
                details.update(get_details(need))
            except ApiError as e:
                api_down = True
                print(f"  WARNING: could not reach the Steam API ({e}).")

        for pid in current:
            d = details.get(pid)
            known_title = (d.get("title") or "").strip() if d else ""
            declared_collection = d is not None and str(d.get("file_type")) in ("2", "collection")

            children: list[str] = []
            col_title = known_title or pid

            if not api_down:
                try:
                    children = get_collection_children_api(pid)
                except Exception:
                    pass

            if not children and (declared_collection or d is None or d.get("result") != 1):
                scraped_title, scraped_children = scrape_collection_children(pid)
                if scraped_children:
                    children = scraped_children
                    if not known_title and scraped_title:
                        col_title = scraped_title

            is_collection = declared_collection or bool(children)

            if is_collection:
                if pid in expanded:
                    continue
                expanded.add(pid)
                col_name = known_title or col_title or pid
                if not children:
                    problems.append((pid, "collection is empty, unlisted, or private"))
                    print(f"  ◈ Collection '{col_name}' ({pid}) is empty or private.")
                    continue

                collections_expanded.append((pid, col_name, len(children)))
                print(f"  ◈ Collection '{col_name}' ({pid}) contains {len(children)} separate item(s)")
                if status_cb:
                    status_cb(f"Expanded collection '{col_name}': {len(children)} item(s)")

                for cid in children:
                    if cid and cid not in queued:
                        queued.add(cid)
                        queue_ids.append(cid)
            else:
                ordered.append(pid)

    return ordered, details, problems, collections_expanded


def _extract_required_ids_from_html(page_html: str, owner_id: str) -> tuple[list[str], list[str]]:
    req_ids: list[str] = []
    seen: set[str] = set()
    dlcs: list[str] = []

    card_re = re.compile(
        r'<a[^>]+href=["\']([^"\']+)["\'][^>]*>\s*'
        r'<div[^>]*\bclass=["\'][^"\']*\brequiredItem\b[^"\']*["\'][^>]*>([\s\S]*?)</div>\s*</a>',
        re.I,
    )
    for href, inner in card_re.findall(page_html):
        m_id = re.search(r"[?&]id=(\d+)", html_lib.unescape(href))
        if m_id:
            rid = m_id.group(1)
            if rid != owner_id and rid not in seen:
                seen.add(rid)
                req_ids.append(rid)
        elif "store.steampowered.com" in href:
            name = _strip_html(inner)
            if name and name not in dlcs:
                dlcs.append(name)

    if not req_ids:
        m_box = re.search(
            r'id=["\']RequiredItems["\']([\s\S]{0,15000}?)(?:<div[^>]*\bclass=["\'][^"\']*\b(?:panel|rightDetailsBlock|detailBox)\b|$)',
            page_html,
            re.I,
        )
        if m_box:
            for m_id in re.finditer(r"filedetails/\?id=(\d+)", html_lib.unescape(m_box.group(1))):
                rid = m_id.group(1)
                if rid != owner_id and rid not in seen:
                    seen.add(rid)
                    req_ids.append(rid)

    return req_ids, dlcs


def _extract_screenshots_from_html(page_html: str, fallback_url: str = "") -> list[str]:
    urls: list[str] = []
    seen: set[str] = set()

    def add_url(raw: str) -> None:
        if not raw:
            return
        u = _upgrade_steam_img_url(raw, 960, 540)
        base_key = u.split("?", 1)[0]
        if u.startswith("http") and base_key not in seen:
            seen.add(base_key)
            urls.append(u)

    for m in re.finditer(r"ShowEnlargedImagePreview\(\s*['\"](https://[^'\"]+)['\"]", page_html, re.I):
        add_url(m.group(1))

    strip_re = re.compile(
        r'class=["\'][^"\']*\bhighlight_strip_screenshot\b[^"\']*["\'][\s\S]{0,450}?<img[^>]+src=["\']([^"\']+)["\']',
        re.I,
    )
    for m in strip_re.finditer(page_html):
        add_url(m.group(1))

    m_main = re.search(r'<img[^>]+id=["\']previewImage(?:Main)?["\'][^>]+src=["\']([^"\']+)["\']', page_html, re.I)
    if m_main:
        add_url(m_main.group(1))

    if fallback_url:
        add_url(fallback_url)
    return urls


def _extract_comments_from_html(page_html: str) -> tuple[list[dict], int]:
    comments: list[dict] = []
    total_count = 0
    m_tot = re.search(r'"total_count"\s*:\s*(\d+)', page_html)
    if m_tot:
        try:
            total_count = int(m_tot.group(1))
        except ValueError:
            pass

    blocks = re.split(r'<div[^>]*\bclass=["\'][^"\']*\bcommentthread_comment\b[^"\']*["\'][^>]*>', page_html)
    for blk in blocks[1:]:
        m_auth = re.search(r'<bdi>([\s\S]*?)</bdi>', blk, re.I) or re.search(
            r'class=["\'][^"\']*\bcommentthread_author_link\b[^"\']*["\'][^>]*>([\s\S]*?)</a>', blk, re.I
        )
        author = _strip_html(m_auth.group(1)) if m_auth else "Steam User"

        m_time = re.search(
            r'class=["\'][^"\']*\bcommentthread_comment_timestamp\b[^"\']*["\'][^>]*?(?:title=["\']([^"\']+)["\'])?[^>]*>([\s\S]*?)</span>',
            blk,
            re.I,
        )
        ts_str = ""
        if m_time:
            ts_str = _strip_html(m_time.group(2) or "") or html_lib.unescape(m_time.group(1) or "").strip()

        m_txt = re.search(
            r'class=["\'][^"\']*\bcommentthread_comment_text\b[^"\']*["\'][^>]*>([\s\S]*?)</div>',
            blk,
            re.I,
        )
        if not m_txt:
            continue
        body = _html_to_lines(m_txt.group(1))
        if body:
            comments.append({"author": author, "timestamp": ts_str, "text": body})

    return comments, max(total_count, len(comments))


def _extract_author_from_item_html(page_html: str) -> tuple[str, str]:
    """Return (author_name, creator_steamid64) if found in item HTML."""
    author_name = ""
    creator_id = ""
    m_blk = re.search(
        r'class=["\'][^"\']*\bcreatorsBlock\b[\s\S]{0,1200}?href=["\']https://steamcommunity\.com/(?:profiles|id)/([^/"\']+)["\'][^>]*>([\s\S]*?)</a>',
        page_html,
        re.I,
    )
    if m_blk:
        ident = m_blk.group(1).strip()
        if ident.isdigit():
            creator_id = ident
        author_name = _strip_html(m_blk.group(2))
    if not creator_id:
        m_own = re.search(r'"owner"\s*:\s*"(\d{17})"', page_html)
        if m_own:
            creator_id = m_own.group(1)
    return author_name, creator_id


def fetch_item_inspector_bundle(item_id: str, fallback_preview: str = "") -> dict:
    """Single cached HTML pass fetching direct requirements, screenshots, initial comments, and author info."""
    if item_id in _ITEM_BUNDLE_CACHE:
        return _ITEM_BUNDLE_CACHE[item_id]

    page_html = _fetch_html(ITEM_URL.format(item_id), timeout=15, min_interval=0.80)
    req_ids, dlcs = _extract_required_ids_from_html(page_html, item_id)
    _REQ_PAGE_CACHE[item_id] = (req_ids, dlcs)

    screenshots = _extract_screenshots_from_html(page_html, fallback_preview)
    comments, total_comments = _extract_comments_from_html(page_html)
    author_name, creator_id = _extract_author_from_item_html(page_html)

    details_map = get_details(req_ids) if req_ids else {}
    req_items: list[dict] = []
    for rid in req_ids:
        d = details_map.get(rid, {})
        if d and d.get("result") != 1:
            continue
        try:
            app = int(d.get("consumer_app_id") or GMOD_APPID)
        except (TypeError, ValueError):
            app = GMOD_APPID
        if d and app != GMOD_APPID:
            continue
        try:
            fsize = int(d.get("file_size") or 0)
        except (TypeError, ValueError):
            fsize = 0
        try:
            updated = int(d.get("time_updated") or 0)
        except (TypeError, ValueError):
            updated = 0
        req_items.append(
            {
                "id": rid,
                "title": (d.get("title") or f"Addon {rid}").strip(),
                "file_size": fsize,
                "time_updated": updated,
                "is_direct": True,
                "is_collection": str(d.get("file_type")) in ("2", "collection"),
            }
        )

    bundle = {
        "req_data": {
            "items": req_items,
            "dlcs": dlcs,
            "direct_count": len(req_ids),
            "rate_limited": False,
            "recursive": False,
        },
        "screenshots": screenshots,
        "comments": comments,
        "total_comments": total_comments,
        "author_name": author_name,
        "creator_id": creator_id,
    }
    if len(_ITEM_BUNDLE_CACHE) > 150:
        _ITEM_BUNDLE_CACHE.clear()
    _ITEM_BUNDLE_CACHE[item_id] = bundle
    return bundle


def fetch_item_comments(item_id: str, creator_id: str, start: int = 0, count: int = 15) -> dict:
    if not creator_id or not creator_id.isdigit():
        bundle = fetch_item_inspector_bundle(item_id)
        creator_id = bundle.get("creator_id", "")
        if start == 0 and bundle.get("comments"):
            return {
                "comments": bundle["comments"],
                "total": bundle["total_comments"],
                "start": 0,
            }
    if not creator_id:
        return {"comments": [], "total": 0, "start": start}

    url = f"https://steamcommunity.com/comment/PublishedFile_Public/render/{creator_id}/{item_id}/?start={start}&count={count}"
    raw_text = _fetch_html(url, timeout=15, min_interval=0.75)
    try:
        payload = json.loads(raw_text)
        c_html = payload.get("comments_html", "") or ""
        total = int(payload.get("total_count") or 0)
    except (ValueError, TypeError):
        c_html = raw_text
        total = 0

    comments, parsed_total = _extract_comments_from_html(c_html)
    return {"comments": comments, "total": max(total, parsed_total), "start": start}


def fetch_item_changelog(item_id: str) -> list[dict]:
    page_html = _fetch_html(CHANGELOG_URL.format(item_id), timeout=15, min_interval=0.75)
    entries: list[dict] = []

    blocks = re.split(r'<div[^>]*\bclass=["\'][^"\']*\bchangelog\s+headline\b[^"\']*["\'][^>]*>', page_html, flags=re.I)
    for blk in blocks[1:]:
        m_date = re.search(r"([\s\S]*?)</div>", blk, re.I)
        headline = _strip_html(m_date.group(1)) if m_date else "Update"
        m_body = re.search(r"<p[^>]*>([\s\S]*?)</p>", blk, re.I)
        notes = _html_to_lines(m_body.group(1)) if m_body else ""
        if headline or notes:
            entries.append({"headline": headline, "notes": notes or "(No patch notes written)"})

    if not entries:
        for m in re.finditer(r"Update:\s*([^<\n]+)[\s\S]{0,200}?<p[^>]*>([\s\S]*?)</p>", page_html, re.I):
            entries.append({"headline": _strip_html(m.group(1)), "notes": _html_to_lines(m.group(2))})
    return entries


def fetch_item_requirements(item_id: str, recursive: bool = True, max_depth: int = 3) -> dict:
    visited: set[str] = {item_id}
    ordered_ids: list[str] = []
    direct_ids: list[str] = []
    dlcs: list[str] = []
    frontier: list[tuple[str, int]] = [(item_id, 0)]
    rate_limited = False

    while frontier:
        cur_id, depth = frontier.pop(0)
        cached = _REQ_PAGE_CACHE.get(cur_id)
        if cached is not None:
            found_ids, found_dlcs = cached
        else:
            try:
                page_html = _fetch_html(ITEM_URL.format(cur_id), timeout=15, min_interval=0.85)
            except RateLimitError:
                if cur_id == item_id:
                    raise
                rate_limited = True
                break
            except Exception as e:
                if cur_id == item_id:
                    raise ApiError(f"Could not read requirements page: {e}")
                continue
            found_ids, found_dlcs = _extract_required_ids_from_html(page_html, cur_id)
            _REQ_PAGE_CACHE[cur_id] = (found_ids, found_dlcs)

        if cur_id == item_id:
            direct_ids = list(found_ids)
            dlcs = list(found_dlcs)

        for rid in found_ids:
            if rid not in visited:
                visited.add(rid)
                ordered_ids.append(rid)
                if recursive and depth + 1 < max_depth and len(ordered_ids) < 100:
                    frontier.append((rid, depth + 1))

    details_map = get_details(ordered_ids) if ordered_ids else {}
    items: list[dict] = []
    for rid in ordered_ids:
        d = details_map.get(rid, {})
        if d and d.get("result") != 1:
            continue
        try:
            app = int(d.get("consumer_app_id") or GMOD_APPID)
        except (TypeError, ValueError):
            app = GMOD_APPID
        if d and app != GMOD_APPID:
            continue
        try:
            fsize = int(d.get("file_size") or 0)
        except (TypeError, ValueError):
            fsize = 0
        try:
            updated = int(d.get("time_updated") or 0)
        except (TypeError, ValueError):
            updated = 0
        items.append(
            {
                "id": rid,
                "title": (d.get("title") or f"Addon {rid}").strip(),
                "file_size": fsize,
                "time_updated": updated,
                "is_direct": rid in direct_ids,
                "is_collection": str(d.get("file_type")) in ("2", "collection"),
            }
        )

    return {
        "items": items,
        "dlcs": dlcs,
        "direct_count": len(direct_ids),
        "rate_limited": rate_limited,
        "recursive": recursive,
    }


def _enrich_parsed_items(parsed_items: list[dict]) -> list[dict]:
    if not parsed_items:
        return parsed_items
    try:
        details_map = get_details([it["id"] for it in parsed_items])
    except (ApiError, Cancelled):
        details_map = {}

    if not details_map:
        return parsed_items

    filtered: list[dict] = []
    for it in parsed_items:
        d = details_map.get(it["id"])
        if not d or d.get("result") != 1:
            if not it["title"].startswith("Workshop Item "):
                filtered.append(it)
            continue
        try:
            app = int(d.get("consumer_app_id") or GMOD_APPID)
        except (TypeError, ValueError):
            app = GMOD_APPID
        if app != GMOD_APPID:
            continue
        it["detail"] = d
        if d.get("title"):
            it["title"] = d["title"].strip()
        if str(d.get("file_type")) in ("2", "collection"):
            it["is_collection"] = True
        it["creator_id"] = str(d.get("creator") or it.get("creator_id") or "")
        it["tags"] = [t.get("tag", "") for t in (d.get("tags") or []) if t.get("tag")]
        for k in ("file_size", "subscriptions", "favorited", "views", "time_created", "time_updated"):
            try:
                it[k] = int(d.get(k) or 0)
            except (TypeError, ValueError):
                it[k] = 0
        if d.get("preview_url") and not it["preview_url"]:
            it["preview_url"] = d["preview_url"]
        it["description"] = _clean_bbcode(d.get("description") or "")
        filtered.append(it)
    return filtered


def _parse_workshop_html(
    page_html: str,
    default_is_collection: bool = False,
    page: int = 1,
) -> dict:
    chunks = re.split(r"<div[^>]*\bclass=[\"'][^\"']*\bworkshopItem\b[^\"']*[\"'][^>]*>", page_html)
    parsed_items: list[dict] = []
    seen_ids: set[str] = set()

    for idx, chunk in enumerate(chunks[1:], 1):
        if idx == len(chunks) - 1:
            end_m = re.search(r"<div[^>]*\bclass=[\"'][^\"']*workshopBrowsePaging\b", chunk)
            if end_m:
                chunk = chunk[:end_m.start()]

        m_id = (
            re.search(r'data-publishedfileid=["\'](\d+)["\']', chunk)
            or re.search(r'id=["\']sharedfile_(\d+)["\']', chunk)
            or re.search(r"filedetails/\?id=(\d+)", html_lib.unescape(chunk))
        )
        if not m_id:
            continue
        pid = m_id.group(1)
        if pid in seen_ids:
            continue
        seen_ids.add(pid)

        m_title = re.search(
            r'class=["\'][^"\']*\bworkshopItemTitle\b[^"\']*["\'][^>]*>([\s\S]*?)</div>', chunk, re.I
        )
        title = _strip_html(m_title.group(1)) if m_title else f"Item {pid}"

        m_author = re.search(
            r'class=["\'][^"\']*\bworkshopItemAuthorName\b[^"\']*["\'][^>]*>([\s\S]*?)</div>', chunk, re.I
        )
        author = _strip_html(m_author.group(1)) if m_author else ""
        if author.lower().startswith("by "):
            author = author[3:].strip()

        m_img = (
            re.search(
                r'class=["\'][^"\']*\bworkshopItemPreviewImage\b[^"\']*["\'][^>]*\bsrc=["\']([^"\']+)["\']',
                chunk,
                re.I,
            )
            or re.search(
                r'<img[^>]+src=["\'](https://[^"\']*(?:steamusercontent|akamaihd|steamstatic)[^"\']+)["\']',
                chunk,
                re.I,
            )
        )
        preview_url = html_lib.unescape(m_img.group(1)) if m_img else ""

        m_count = re.search(r"Contains\s+([\d,]+)\s+item", chunk, re.I)
        col_items_count = int(m_count.group(1).replace(",", "")) if m_count else 0

        parsed_items.append(
            {
                "id": pid,
                "title": title,
                "author": author,
                "creator_id": "",
                "preview_url": preview_url,
                "is_collection": default_is_collection,
                "col_items_count": col_items_count,
                "file_size": 0,
                "subscriptions": 0,
                "favorited": 0,
                "views": 0,
                "time_created": 0,
                "time_updated": 0,
                "tags": [],
                "description": "",
                "detail": {},
            }
        )

    if not parsed_items:
        fallback_ids: list[str] = []
        for pattern in (
            r'data-publishedfileid=["\'](\d+)["\']',
            r'id=["\']sharedfile_(\d+)["\']',
            r"sharedfiles/filedetails/\?id=(\d+)",
            r'"publishedfileid"\s*:\s*"(\d+)"',
        ):
            for m in re.finditer(pattern, page_html):
                pid = m.group(1)
                if pid not in seen_ids and len(pid) >= 5:
                    seen_ids.add(pid)
                    fallback_ids.append(pid)
                    if len(fallback_ids) >= 60:
                        break
            if len(fallback_ids) >= 60:
                break

        for pid in fallback_ids:
            parsed_items.append(
                {
                    "id": pid,
                    "title": f"Workshop Item {pid}",
                    "author": "",
                    "creator_id": "",
                    "preview_url": "",
                    "is_collection": default_is_collection,
                    "col_items_count": 0,
                    "file_size": 0,
                    "subscriptions": 0,
                    "favorited": 0,
                    "views": 0,
                    "time_created": 0,
                    "time_updated": 0,
                    "tags": [],
                    "description": "",
                    "detail": {},
                }
            )

    total_entries = len(parsed_items)
    m_total = (
        re.search(r"([\d,]+)\s+entries matching filters", page_html, re.I)
        or re.search(r"Showing\s+[\d,]+\s*-\s*[\d,]+\s+of\s+([\d,]+)", page_html, re.I)
    )
    if m_total:
        try:
            total_entries = int(m_total.group(1).replace(",", ""))
        except ValueError:
            pass

    max_page = max(1, page)
    m_paging = re.search(
        r'class=["\'][^"\']*workshopBrowsePagingControls[^"\']*["\']([\s\S]{0,6000}?)</div>',
        page_html,
        re.I,
    )
    paging_html = html_lib.unescape(m_paging.group(1) if m_paging else page_html)
    for pm in re.finditer(r"[?&]p=(\d+)", paging_html):
        try:
            max_page = max(max_page, int(pm.group(1)))
        except ValueError:
            pass
    if total_entries > len(parsed_items):
        max_page = max(max_page, (total_entries + 29) // 30)

    parsed_items = _enrich_parsed_items(parsed_items)

    return {
        "items": parsed_items,
        "page": max(1, page),
        "max_page": max_page,
        "total_entries": total_entries if parsed_items else 0,
    }


def browse_workshop_home(page: int = 1) -> dict:
    if page > 1:
        return browse_workshop(query="", section="readytouseitems", sort="trend", days=7, page=page)
    try:
        page_html = _fetch_html(WORKSHOP_HOME_URL, timeout=25)
    except (urllib.error.URLError, OSError) as e:
        raise ApiError(f"Could not reach Steam Workshop Home: {e}")

    data = _parse_workshop_html(page_html, default_is_collection=False, page=1)
    if not data["items"]:
        return browse_workshop(query="", section="readytouseitems", sort="trend", days=7, page=1)
    data["max_page"] = max(data.get("max_page", 1), 100)
    data["total_entries"] = max(data.get("total_entries", len(data["items"])), len(data["items"]))
    return data


def browse_workshop(
    query: str = "",
    section: str = "readytouseitems",
    sort: str = "trend",
    days: int = 7,
    tag: str = "",
    style_tag: str = "",
    page: int = 1,
) -> dict:
    params: list[tuple[str, str]] = [
        ("appid", str(GMOD_APPID)),
        ("browsesort", sort),
        ("actualsort", sort),
        ("browsefilter", sort),
        ("section", section),
        ("p", str(max(1, page))),
    ]
    if query.strip():
        params.append(("searchtext", query.strip()))
        params.append(("childpublishedfileid", "0"))
    if days > 0 and sort in ("trend", "toprated", "totaluniquesubscribers"):
        params.append(("days", str(days)))
    if section == "readytouseitems":
        if tag:
            params.append(("requiredtags[]", tag))
        if style_tag:
            params.append(("requiredtags[]", style_tag))

    url = f"{BROWSE_URL}?{urllib.parse.urlencode(params)}"
    try:
        page_html = _fetch_html(url, timeout=25)
    except (urllib.error.URLError, OSError) as e:
        raise ApiError(f"Could not reach Steam Workshop: {e}")

    return _parse_workshop_html(page_html, default_is_collection=(section == "collections"), page=page)


def browse_author_workshop(creator_id: str, page: int = 1) -> dict:
    url = f"{AUTHOR_URL.format(creator_id)}?appid={GMOD_APPID}&p={max(1, page)}"
    try:
        page_html = _fetch_html(url, timeout=25)
    except (urllib.error.URLError, OSError) as e:
        raise ApiError(f"Could not reach author's Workshop: {e}")

    m_name = re.search(r"<title>Steam Community\s*::\s*([^:<]+?)\s*::\s*Workshop Items</title>", page_html, re.I)
    author_name = html_lib.unescape(m_name.group(1).strip()) if m_name else ""
    data = _parse_workshop_html(page_html, default_is_collection=False, page=page)
    if author_name:
        for it in data["items"]:
            if not it["author"]:
                it["author"] = author_name
    return data


def lookup_direct_items_for_browser(item_ids: list[str]) -> dict:
    """Open specific item/collection IDs directly inside the Workshop Explorer."""
    ids = dedupe([i for i in item_ids if i.isdigit()])
    details_map = get_details(ids) if ids else {}
    items: list[dict] = []
    for pid in ids:
        d = details_map.get(pid)
        is_col = False
        author = ""
        title = f"Workshop Item {pid}"
        col_count = 0
        if d and d.get("result") == 1:
            is_col = str(d.get("file_type")) in ("2", "collection")
            title = (d.get("title") or title).strip()
        if not d or is_col or d.get("result") != 1:
            children = get_collection_children_api(pid)
            if not children:
                t_col, children = scrape_collection_children(pid)
                if t_col and title.startswith("Workshop Item "):
                    title = t_col
            if children:
                is_col = True
                col_count = len(children)

        items.append(
            {
                "id": pid,
                "title": title,
                "author": author,
                "creator_id": str((d or {}).get("creator") or ""),
                "preview_url": (d or {}).get("preview_url") or "",
                "is_collection": is_col,
                "col_items_count": col_count,
                "file_size": 0,
                "subscriptions": 0,
                "favorited": 0,
                "views": 0,
                "time_created": 0,
                "time_updated": 0,
                "tags": [],
                "description": "",
                "detail": d or {},
            }
        )
    items = _enrich_parsed_items(items)
    return {"items": items, "page": 1, "max_page": 1, "total_entries": len(items)}


# --------------------------------------------------------------------------- #
# SteamCMD
# --------------------------------------------------------------------------- #
def steamcmd_exe_name() -> str:
    return "steamcmd.exe" if IS_WINDOWS else "steamcmd.sh"


def install_steamcmd(dest: Path) -> Path:
    dest.mkdir(parents=True, exist_ok=True)
    if IS_WINDOWS:
        name = "steamcmd.zip"
    elif sys.platform == "darwin":
        name = "steamcmd_osx.tar.gz"
    else:
        name = "steamcmd_linux.tar.gz"
    url = "https://steamcdn-a.akamaihd.net/client/installer/" + name
    archive = dest / name
    print(f"Downloading SteamCMD from {url} ...")
    try:
        with urllib.request.urlopen(url, timeout=60) as resp, open(archive, "wb") as f:
            shutil.copyfileobj(resp, f)
    except (urllib.error.URLError, OSError) as e:
        raise SystemExit(
            f"Could not download SteamCMD: {e}\n"
            "Check your internet/firewall, or install SteamCMD yourself and pass --steamcmd PATH."
        )

    if name.endswith(".zip"):
        with zipfile.ZipFile(archive) as z:
            z.extractall(dest)
    else:
        with tarfile.open(archive) as t:
            root = dest.resolve()
            for m in t.getmembers():
                target = (dest / m.name).resolve()
                if root != target and root not in target.parents:
                    raise SystemExit("SteamCMD archive contained an unsafe path; aborting.")
            t.extractall(dest)
    archive.unlink()

    exe = dest / steamcmd_exe_name()
    if not exe.is_file():
        raise SystemExit(f"SteamCMD install failed: {exe} not found after extraction.")
    if not IS_WINDOWS:
        exe.chmod(exe.stat().st_mode | 0o755)

    print("Initialising SteamCMD (first run self-updates, this can take a minute)...")
    try:
        proc = subprocess.Popen(
            [str(exe), "+quit"],
            cwd=str(dest),
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            encoding="utf-8",
            errors="replace",
            creationflags=POPEN_FLAGS,
        )
        assert proc.stdout is not None
        for line in proc.stdout:
            line = line.strip()
            if line:
                print("  steamcmd: " + line[:160])
        proc.wait()
    except OSError as e:
        raise SystemExit(f"SteamCMD could not be started: {e}")
    return exe


def locate_steamcmd(arg_path: str | None) -> Path | None:
    if arg_path:
        p = Path(arg_path).expanduser()
        if p.is_dir():
            p = p / steamcmd_exe_name()
        if p.is_file():
            return p.resolve()
        raise SystemExit(f"SteamCMD path not found: {arg_path}")
    local = DATA_DIR / "steamcmd" / steamcmd_exe_name()
    if local.is_file():
        return local
    found = shutil.which("steamcmd")
    if found:
        return Path(found).resolve()
    return None


def find_steamcmd(arg_path: str | None, assume_yes: bool) -> Path:
    found = locate_steamcmd(arg_path)
    if found:
        return found
    if not ask_yes_no("SteamCMD was not found. Download it automatically?", True, assume_yes):
        raise SystemExit("SteamCMD is required. Install it and pass --steamcmd PATH.")
    return install_steamcmd(DATA_DIR / "steamcmd")


def kill_tree(proc: subprocess.Popen) -> None:
    try:
        if IS_WINDOWS:
            subprocess.run(
                ["taskkill", "/F", "/T", "/PID", str(proc.pid)],
                capture_output=True,
                creationflags=POPEN_FLAGS,
            )
        else:
            os.killpg(proc.pid, signal.SIGKILL)
    except OSError:
        pass
    try:
        proc.kill()
    except OSError:
        pass


def run_steamcmd_collect(cmd: list[str], cwd: Path, timeout: int, secrets=()) -> tuple[list[str], bool]:
    proc = subprocess.Popen(
        cmd,
        cwd=str(cwd),
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        encoding="utf-8",
        errors="replace",
        creationflags=POPEN_FLAGS,
        **({} if IS_WINDOWS else {"start_new_session": True}),
    )
    stop = threading.Event()
    timed_out = threading.Event()

    def watchdog() -> None:
        if not stop.wait(timeout):
            timed_out.set()
            kill_tree(proc)

    threading.Thread(target=watchdog, daemon=True).start()
    lines: list[str] = []
    try:
        assert proc.stdout is not None
        for raw in proc.stdout:
            line = raw.strip()
            if not line:
                continue
            lines.append(line)
            shown = line
            for secret in secrets:
                if secret and len(secret) >= 3:
                    shown = shown.replace(secret, "****")
            print("  steamcmd: " + shown[:160])
        proc.wait()
    except BaseException:
        kill_tree(proc)
        raise
    finally:
        stop.set()
        if proc.poll() is None:
            kill_tree(proc)
    return lines, timed_out.is_set()


def classify_login(lines: list[str], timed_out: bool = False, had_password: bool = True) -> tuple[str, str]:
    text = "\n".join(lines).lower()
    failed = bool(re.search(r"failed login|login failure|login failed|\.\.\.\s*failed", text))
    if LOGIN_OK_RE.search(text) and not failed:
        return "ok", "Signed in."
    if timed_out:
        return (
            "timeout",
            "Steam did not answer in time. If you use the Steam Mobile app, approve the "
            "sign-in on your phone (or enter the current code) and try again.",
        )
    if "rate limit" in text:
        return "rate_limit", "Steam is rate-limiting sign-ins from this connection. Wait about 30 minutes and try again."
    if not had_password and ("cached credentials" in text or "invalid password" in text or "password:" in text):
        return "no_session", "There is no saved Steam session for this account yet - enter the password."
    if any(
        k in text
        for k in (
            "two-factor code mismatch",
            "invalid login auth code",
            "invalid auth code",
            "incorrect code",
            "twofactorcodemismatch",
        )
    ):
        return "bad_code", "That Steam Guard code was wrong or has expired. Enter a fresh code and try again."
    if "invalid password" in text:
        return "bad_password", "Wrong username or password."
    if any(
        k in text
        for k in (
            "account logon denied",
            "steam guard",
            "two-factor",
            "mobile authenticator",
            "confirm the login",
            "guard code",
        )
    ):
        return (
            "need_code",
            "Steam Guard needs a code. Enter the code from your email or the Steam Mobile app "
            "(Steam emails it when you try) and press Sign in again.",
        )
    if any(k in text for k in ("no connection", "timeout", "service unavailable", "connection")):
        return "network", "Could not reach Steam. Check your internet connection and try again."
    tail = " | ".join(lines[-2:]) if lines else "SteamCMD produced no output"
    return "failed", f"Sign-in failed: {tail}"


def steam_login(
    steamcmd: Path,
    username: str,
    password: str | None = None,
    code: str | None = None,
    timeout: int = 240,
) -> tuple[str, str]:
    cmd = [str(steamcmd), "+@NoPromptForPassword", "1", "+login", username]
    secrets: list[str] = []
    if password:
        cmd.append(password)
        secrets.append(password)
        if code:
            cmd.append(code)
            secrets.append(code)
    cmd.append("+quit")
    print(
        f"Signing in to Steam as '{username}'..."
        if password
        else f"Checking for a saved Steam session for '{username}'..."
    )
    lines, timed_out = run_steamcmd_collect(cmd, steamcmd.parent, timeout, secrets)
    status, message = classify_login(lines, timed_out, had_password=bool(password))
    print(("Signed in as " + username) if status == "ok" else message)
    return status, message


def cli_sign_in(steamcmd: Path, username: str) -> str:
    import getpass

    status, _msg = steam_login(steamcmd, username)
    if status == "ok":
        return username
    for _attempt in range(3):
        try:
            password = getpass.getpass(f"Steam password for {username} (typing is hidden): ")
        except EOFError:
            break
        if not password:
            break
        code = None
        for _ in range(3):
            status, _msg = steam_login(steamcmd, username, password, code)
            if status == "ok":
                return username
            if status in ("need_code", "bad_code"):
                try:
                    code = input("Steam Guard code: ").strip().replace(" ", "")
                except EOFError:
                    code = ""
                if not code:
                    break
                continue
            break
        if status in ("rate_limit", "network", "timeout"):
            break
    raise SystemExit("Could not sign in to Steam. Use anonymous mode (omit --login) or try again.")


def _steamcmd_content_roots(steamcmd: Path) -> list[Path]:
    rel_content = Path("steamapps/workshop/content") / str(GMOD_APPID)
    roots = [steamcmd.parent / rel_content]
    home = Path.home()
    for base in (home / ".steam/steam", home / ".local/share/Steam", home / "Steam"):
        cand = base / rel_content
        if cand not in roots:
            roots.append(cand)
    return roots


def _clear_partial_workshop_downloads(steamcmd: Path, pids: list[str]) -> None:
    dl_root = steamcmd.parent / "steamapps/workshop/downloads" / str(GMOD_APPID)
    for pid in pids:
        part_dir = dl_root / pid
        if part_dir.exists():
            shutil.rmtree(part_dir, ignore_errors=True)


def _find_downloaded_target(pid: str, reported_path: str | None, steamcmd: Path, started: float) -> Path | None:
    if reported_path:
        p = Path(reported_path)
        if has_files(p):
            return p
        if p.parent.is_dir():
            for cand in (p.parent / f"{pid}_legacy.bin", p.parent / f"{pid}.bin", p.parent / f"{pid}.gma"):
                if has_files(cand):
                    return cand

    roots = _steamcmd_content_roots(steamcmd) + [
        r / "steamapps/workshop/content" / str(GMOD_APPID) for r in steam_library_roots()
    ]
    for root in roots:
        for cand in (root / pid, root / f"{pid}_legacy.bin", root / f"{pid}.bin", root / f"{pid}.gma"):
            if has_files(cand):
                newest = cand.stat().st_mtime if cand.is_file() else max(
                    (f.stat().st_mtime for f in cand.rglob("*") if f.is_file()), default=0
                )
                if reported_path or newest >= started - 5:
                    return cand
    return None


def download_batch(
    steamcmd: Path,
    batch: list[str],
    timeout: int,
    account: str | None = None,
    validate: bool = False,
    clear_partial: bool = False,
) -> tuple[dict[str, Path], dict[str, str]]:
    if clear_partial:
        _clear_partial_workshop_downloads(steamcmd, batch)

    cmd = [
        str(steamcmd),
        "+@ShutdownOnFailedCommand",
        "0",
        "+@NoPromptForPassword",
        "1",
        "+login",
        account or "anonymous",
    ]
    for pid in batch:
        cmd += ["+workshop_download_item", str(GMOD_APPID), pid]
        if validate:
            cmd.append("validate")
    cmd.append("+quit")

    started = time.time()
    deadline = started + timeout
    reported_ok: dict[str, str] = {}
    reported_err: dict[str, str] = {}
    session_err = ""
    auth_failed: str | None = None

    proc = subprocess.Popen(
        cmd,
        cwd=str(steamcmd.parent),
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        encoding="utf-8",
        errors="replace",
        creationflags=POPEN_FLAGS,
        **({} if IS_WINDOWS else {"start_new_session": True}),
    )
    stop_watch = threading.Event()

    def watchdog() -> None:
        while not stop_watch.wait(0.5):
            if CANCEL.is_set() or time.time() > deadline:
                kill_tree(proc)
                return

    threading.Thread(target=watchdog, daemon=True).start()
    try:
        assert proc.stdout is not None
        for line in proc.stdout:
            line = line.strip()
            if not line:
                continue
            if account and auth_failed is None and AUTH_FAIL_RE.search(line) and not NETWORK_FAIL_RE.search(line):
                auth_failed = line[:200]
                print(f"  steamcmd: {line[:160]}")
            m = SUCCESS_RE.search(line)
            if m:
                reported_ok[m.group(1)] = m.group(2)
                print(f"  steamcmd: downloaded item {m.group(1)} -> {m.group(2)}")
                continue
            m = ERROR_RE.search(line)
            if m:
                reported_err[m.group(1)] = (m.group(2) or "Failed").strip()
                print(f"  steamcmd: {line[:160]}")
                continue
            low = line.lower()
            if "not logged on" in low or "rate limit" in low or re.search(r"\bfailed\b|^error!", low):
                m_paren = re.search(r"\(([^)]+)\)", line)
                session_err = m_paren.group(1).strip() if m_paren else line[:100]
                print(f"  steamcmd: {line[:160]}")
        proc.wait()
    except BaseException:
        kill_tree(proc)
        raise
    finally:
        stop_watch.set()
        if proc.poll() is None:
            kill_tree(proc)

    if CANCEL.is_set():
        raise Cancelled()
    if auth_failed and not reported_ok:
        raise LoginFailed(auth_failed)

    results: dict[str, Path] = {}
    for pid in batch:
        rep = reported_ok.get(pid)
        path = _find_downloaded_target(pid, rep, steamcmd, started) if (rep or pid not in reported_err) else None
        if path is not None:
            results[pid] = path
        elif pid not in reported_err:
            if rep:
                print(f"  WARNING: SteamCMD reported '{rep}' for {pid}, but no files were found there.")
                reported_err[pid] = f"Missing files at {rep}"
            else:
                reported_err[pid] = session_err or "No files produced (check Telemetry Log)"

    return results, reported_err


def run_batches(
    steamcmd: Path,
    ids: list[str],
    titles: dict[str, str],
    timeout: int,
    status_text: str = "Downloading",
    base_done: int = 0,
    total: int | None = None,
    account: str | None = None,
    batch_size: int = BATCH_SIZE,
    validate: bool = False,
    clear_partial: bool = False,
) -> tuple[dict[str, Path], list[str], dict[str, str]]:
    total = max(1, total or len(ids))
    batch_size = max(1, batch_size)
    ok: dict[str, Path] = {}
    failed: list[str] = []
    fail_reasons: dict[str, str] = {}
    batches = [ids[i:i + batch_size] for i in range(0, len(ids), batch_size)]

    for n, batch in enumerate(batches, 1):
        if CANCEL.is_set():
            raise Cancelled()
        mode_note = " [isolated+validate]" if (batch_size == 1 and validate) else (
            " [validate]" if validate else ""
        )
        print(f"\n--- {status_text} {n}/{len(batches)} ({len(batch)} item(s)){mode_note} ---")
        for pid in batch:
            HOOKS.item_status(pid, f"{status_text} ({n}/{len(batches)})")

        res, errs = download_batch(
            steamcmd,
            batch,
            timeout,
            account,
            validate=validate,
            clear_partial=clear_partial,
        )
        for pid in batch:
            if pid in res:
                ok[pid] = res[pid]
                HOOKS.item_status(pid, "Downloaded")
            else:
                failed.append(pid)
                reason = errs.get(pid, "Failed")
                fail_reasons[pid] = reason
                HOOKS.item_status(pid, f"Failed ({reason}) - will retry")
                print(f"  FAILED: {pid} ({reason}) {titles.get(pid) or ''}".rstrip())

        print(f"Batch {n} result: {len(res)} succeeded, {len(batch) - len(res)} failed")
        done = base_done + len(ok)
        HOOKS.progress(0.5 * done / total, f"{status_text}: {done}/{total} downloaded")

    return ok, failed, fail_reasons


# --------------------------------------------------------------------------- #
# GMA / legacy .bin / gmad unpacking
# --------------------------------------------------------------------------- #
class GMAHeader:
    def __init__(self, name: str, description: str, author: str, steamid: int, version: int):
        self.name, self.description, self.author = name, description, author
        self.steamid, self.version = steamid, version


def _read_exact(f, n: int) -> bytes:
    data = f.read(n)
    if len(data) != n:
        raise GMAError("unexpected end of file (truncated or corrupt)")
    return data


def _read_cstring(f, limit: int = 1 << 20) -> str:
    buf = bytearray()
    while True:
        b = f.read(1)
        if not b:
            raise GMAError("unexpected end of file while reading header")
        if b == b"\x00":
            return buf.decode("utf-8", errors="replace")
        buf += b
        if len(buf) > limit:
            raise GMAError("header string too long (corrupt file)")


def parse_gma_header(f):
    if _read_exact(f, 4) != b"GMAD":
        raise GMAError("not a GMA file (missing 'GMAD' signature)")
    version = _read_exact(f, 1)[0]
    if version < 1 or version > 3:
        raise GMAError(f"unsupported GMA version {version}")
    steamid, _timestamp = struct.unpack("<QQ", _read_exact(f, 16))
    if version > 1:
        while _read_cstring(f) != "":
            pass
    name = _read_cstring(f)
    description = _read_cstring(f)
    author = _read_cstring(f)
    _addon_version = struct.unpack("<i", _read_exact(f, 4))[0]

    entries: list[tuple[str, int, int]] = []
    while True:
        (num,) = struct.unpack("<I", _read_exact(f, 4))
        if num == 0:
            break
        path = _read_cstring(f)
        size, crc = struct.unpack("<qI", _read_exact(f, 12))
        if size < 0:
            raise GMAError(f"negative file size for {path!r} (corrupt file)")
        entries.append((path, size, crc))
    return GMAHeader(name, description, author, steamid, version), entries


def safe_relative(name: str) -> Path:
    parts = [p for p in name.replace("\\", "/").split("/") if p not in ("", ".")]
    if not parts or any(p == ".." for p in parts) or re.match(r"^[A-Za-z]:", parts[0]):
        raise GMAError(f"unsafe path inside GMA: {name!r}")
    return Path(*parts)


def extract_gma(gma_path: Path, dest: Path):
    mismatches = 0
    with open(gma_path, "rb") as f:
        header, entries = parse_gma_header(f)
        if not entries:
            raise GMAError("GMA contains no files")
        dest.mkdir(parents=True, exist_ok=True)
        root = Path(os.path.abspath(dest))
        for path, size, crc in entries:
            if CANCEL.is_set():
                raise Cancelled()
            out = Path(os.path.abspath(root / safe_relative(path)))
            if root != out and root not in out.parents:
                raise GMAError(f"unsafe path inside GMA: {path!r}")
            out.parent.mkdir(parents=True, exist_ok=True)
            remaining, running = size, 0
            with open(out, "wb") as o:
                while remaining > 0:
                    if CANCEL.is_set():
                        raise Cancelled()
                    chunk = f.read(min(1 << 20, remaining))
                    if not chunk:
                        raise GMAError(f"unexpected end of file while extracting {path!r}")
                    o.write(chunk)
                    running = zlib.crc32(chunk, running)
                    remaining -= len(chunk)
            if crc and (running & 0xFFFFFFFF) != crc:
                mismatches += 1
    return header, len(entries), mismatches


def decompress_legacy_bin(src: Path, dst: Path) -> None:
    dec = lzma.LZMADecompressor(format=lzma.FORMAT_AUTO)
    try:
        with open(src, "rb") as fi, open(dst, "wb") as fo:
            while not dec.eof:
                if CANCEL.is_set():
                    raise Cancelled()
                chunk = fi.read(1 << 20)
                if not chunk:
                    break
                fo.write(dec.decompress(chunk))
    except lzma.LZMAError as e:
        raise GMAError(f"LZMA decompression failed: {e}")
    with open(dst, "rb") as f:
        if f.read(4) != b"GMAD":
            raise GMAError("decompressed data is not a GMA file")


def prepare_gma(source: Path, work_dir: Path) -> Path:
    with open(source, "rb") as f:
        magic = f.read(4)
    if magic == b"GMAD":
        return source
    out = work_dir / (source.stem + ".decompressed.gma")
    decompress_legacy_bin(source, out)
    return out


def gmad_file_names() -> list[str]:
    if IS_WINDOWS:
        return ["gmad.exe"]
    if sys.platform == "darwin":
        return ["gmad_osx", "gmad"]
    return ["gmad_linux", "gmad"]


def _gmad_in_dir(d: Path) -> Path | None:
    for sub in ("", "win64", "linux64"):
        for name in gmad_file_names():
            p = (d / sub / name) if sub else (d / name)
            if p.is_file() and (IS_WINDOWS or os.access(p, os.X_OK)):
                return p.resolve()
    return None


def locate_gmad(arg_path: str | None, addons_dir) -> Path | None:
    if arg_path:
        p = Path(arg_path).expanduser()
        if p.is_dir():
            found = _gmad_in_dir(p)
            if found:
                return found
        elif p.is_file():
            return p.resolve()
        raise SystemExit(f"gmad path not found: {arg_path}")
    dirs: list[Path] = []
    if addons_dir:
        dirs.append(Path(addons_dir).parent.parent / "bin")
    dirs += [c.parent.parent / "bin" for c in addon_dir_candidates()]
    for d in dirs:
        found = _gmad_in_dir(d)
        if found:
            return found
    for name in gmad_file_names():
        w = shutil.which(name)
        if w:
            return Path(w).resolve()
    return None


def run_gmad(gmad: Path, gma: Path, out: Path, timeout: int = 900) -> None:
    out.mkdir(parents=True, exist_ok=True)
    cmd = [str(gmad), "extract", "-file", str(gma.resolve()), "-out", str(out.resolve())]
    try:
        proc = subprocess.Popen(
            cmd,
            cwd=str(gmad.parent),
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            encoding="utf-8",
            errors="replace",
            creationflags=POPEN_FLAGS,
            **({} if IS_WINDOWS else {"start_new_session": True}),
        )
    except OSError as e:
        raise GmadFailure(f"gmad could not be run: {e}")

    deadline = time.monotonic() + timeout
    stdout = stderr = ""
    while True:
        if CANCEL.is_set():
            kill_tree(proc)
            raise Cancelled()
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            kill_tree(proc)
            raise GmadFailure(f"gmad timed out after {timeout}s")
        try:
            stdout, stderr = proc.communicate(timeout=min(0.25, remaining))
            break
        except subprocess.TimeoutExpired:
            continue

    if proc.returncode != 0:
        tail = " | ".join(((stdout or "") + "\n" + (stderr or "")).strip().splitlines()[-3:])
        raise GmadFailure(f"gmad exited with code {proc.returncode}: {tail}")


def find_extracted_root(out: Path, entries) -> Path:
    candidates = [out]
    try:
        children = list(out.iterdir())
    except OSError:
        children = []
    if len(children) == 1 and children[0].is_dir():
        candidates.append(children[0])
    problem = "gmad extracted nothing"
    for root in candidates:
        missing = wrong = 0
        for path, size, _crc in entries:
            f = root / safe_relative(path)
            if not f.is_file():
                missing += 1
            elif f.stat().st_size != size:
                wrong += 1
        if not missing and not wrong:
            return root
        problem = f"{missing} file(s) missing and {wrong} with the wrong size after extraction"
    raise GmadFailure(problem)


def extract_with_gmad(gmad: Path, gma: Path, out: Path):
    with open(gma, "rb") as f:
        header, entries = parse_gma_header(f)
    if not entries:
        raise GMAError("GMA contains no files")
    for path, _size, _crc in entries:
        safe_relative(path)
    run_gmad(gmad, gma, out)
    return header, len(entries), find_extracted_root(out, entries)


WIN_RESERVED = {
    "con", "prn", "aux", "nul",
    *(f"com{i}" for i in range(1, 10)),
    *(f"lpt{i}" for i in range(1, 10)),
}


def sanitize_folder_name(name: str, max_len: int = 100) -> str:
    name = re.sub(r'[<>:"/\\|?*\x00-\x1f]', "", name)
    name = re.sub(r"\s+", " ", name).strip()
    name = name[:max_len].strip(" .")
    if name.lower().split(".")[0] in WIN_RESERVED:
        name = "_" + name
    return name


class InstallCoordinator:
    def __init__(self, manifest: dict, manifest_all: dict) -> None:
        self._lock = threading.Lock()
        self._in_flight: set[str] = set()
        self.manifest = manifest
        self.manifest_all = manifest_all

    @staticmethod
    def _key(path: Path) -> str:
        return os.path.normcase(os.path.abspath(path))

    def place_and_record(
        self,
        pid: str,
        root: Path,
        addons_dir: Path,
        base: str,
        updated_ts: int,
    ) -> str:
        backup: Path | None = None
        stale_to_delete: Path | None = None
        final: Path | None = None

        with self._lock:
            owned_name = manifest_folder(self.manifest.get(pid))
            candidates = [base, f"{base} [{pid}]"] + [f"{base} [{pid}] ({n})" for n in range(2, 1000)]

            for name in candidates:
                target = addons_dir / name
                tkey = self._key(target)
                if tkey in self._in_flight:
                    continue
                if not target.exists():
                    final = target
                    break
                if owned_name and owned_name.lower() == name.lower() and target.is_dir():
                    final = target
                    backup = addons_dir / f".tmp_gmod_old_{pid}"
                    break

            if final is None:
                raise GMAError(f"could not find a free folder name for '{base}'")

            final_key = self._key(final)
            self._in_flight.add(final_key)
            try:
                if backup is not None:
                    if backup.exists():
                        shutil.rmtree(backup, ignore_errors=True)
                    final.rename(backup)
                shutil.move(str(root), str(final))
            except BaseException:
                shutil.rmtree(final, ignore_errors=True)
                if backup is not None and backup.exists():
                    try:
                        backup.rename(final)
                    except OSError:
                        pass
                raise
            finally:
                self._in_flight.discard(final_key)

            if owned_name and owned_name.lower() != final.name.lower():
                cand_stale = addons_dir / owned_name
                if cand_stale.is_dir() and self._key(cand_stale) not in self._in_flight:
                    stale_to_delete = cand_stale

            self.manifest[pid] = {"folder": final.name, "updated": updated_ts}
            save_json(MANIFEST_FILE, self.manifest_all)

        if backup is not None:
            shutil.rmtree(backup, ignore_errors=True)
        if stale_to_delete is not None:
            shutil.rmtree(stale_to_delete, ignore_errors=True)

        return final.name


def _make_work_dir(addons_dir: Path, pid: str) -> Path:
    candidate = addons_dir / f".tmp_gmod_{pid}"
    try:
        if candidate.exists():
            shutil.rmtree(candidate, ignore_errors=True)
        candidate.mkdir(parents=True, exist_ok=True)
        return candidate
    except OSError:
        fallback = EXTRACT_TMP / pid
        if fallback.exists():
            shutil.rmtree(fallback, ignore_errors=True)
        fallback.mkdir(parents=True, exist_ok=True)
        return fallback


def install_item(
    pid: str,
    src_dir: Path,
    title: str | None,
    addons_dir: Path,
    coordinator: InstallCoordinator,
    gmad: Path | None = None,
    updated_ts: int = 0,
    log_cb=None,
) -> tuple[str, int, int, str]:
    candidates = [src_dir] if src_dir.is_file() else [p for p in src_dir.rglob("*") if p.is_file()]
    if not candidates:
        raise GMAError("download folder is empty")

    def rank(p: Path):
        ext = p.suffix.lower()
        return (0 if ext == ".gma" else 1 if ext == ".bin" else 2, -p.stat().st_size)

    candidates.sort(key=rank)

    work = _make_work_dir(addons_dir, pid)
    last_error: Exception = GMAError("no usable file found")
    try:
        for cand in candidates:
            if CANCEL.is_set():
                raise Cancelled()
            for sub in ("gmad_out", "out"):
                sp = work / sub
                if sp.exists():
                    shutil.rmtree(sp, ignore_errors=True)
            try:
                gma = prepare_gma(cand, work)
                root: Path | None = None
                method = "built-in"
                warnings = 0
                if gmad is not None:
                    try:
                        header, count, root = extract_with_gmad(gmad, gma, work / "gmad_out")
                        method = "gmad"
                    except GmadFailure as e:
                        msg = f"  gmad could not unpack {pid} ({e}); using the built-in extractor instead"
                        if log_cb:
                            log_cb(msg)
                        else:
                            print(msg)
                        shutil.rmtree(work / "gmad_out", ignore_errors=True)
                        root = None
                if root is None:
                    root = work / "out"
                    header, count, warnings = extract_gma(gma, root)
            except GMAError as e:
                last_error = e
                continue
            except OSError as e:
                last_error = GMAError(f"file error: {e}")
                continue

            if CANCEL.is_set():
                raise Cancelled()

            base = sanitize_folder_name(title or "") or sanitize_folder_name(header.name) or f"addon_{pid}"
            final_name = coordinator.place_and_record(pid, root, addons_dir, base, updated_ts)
            return final_name, count, warnings, method

        raise last_error
    finally:
        shutil.rmtree(work, ignore_errors=True)


# --------------------------------------------------------------------------- #
# CLI & Job Runner
# --------------------------------------------------------------------------- #
def choose_addons_dir(arg: str | None, config: dict, assume_yes: bool) -> Path:
    if arg:
        chosen = arg
    else:
        default = config.get("addons_dir") or next((str(p) for p in addon_dir_candidates() if p.is_dir()), "")
        while True:
            prompt = "\nPath to your garrysmod/addons folder"
            prompt += f" [{default}]: " if default else ": "
            try:
                chosen = input(prompt).strip().strip('"').strip("'") or default
            except EOFError:
                chosen = default
            if chosen:
                break
            print("  A path is required.")
    path = Path(chosen).expanduser()
    if not path.is_dir():
        if not ask_yes_no(f"'{path}' does not exist. Create it?", False, assume_yes):
            raise SystemExit("No addons folder available; aborting.")
        path.mkdir(parents=True, exist_ok=True)
    path = path.resolve()
    config["addons_dir"] = str(path)
    save_json(CONFIG_FILE, config)
    return path


def write_failed_file(entries: list[tuple[str, str, str]]) -> None:
    lines = [
        f"# Failed Garry's Mod Workshop downloads - {datetime.datetime.now():%Y-%m-%d %H:%M:%S}",
        "# Download these manually later (e.g. subscribe in Steam and copy the addon, or use a Workshop downloader).",
        "",
    ]
    for pid, title, reason in entries:
        lines.append(f"{ITEM_URL.format(pid)}  # {title or 'unknown title'} - {reason}")
    FAILED_FILE.write_text("\n".join(lines) + "\n", encoding="utf-8")


def alert(message_lines: list[str]) -> None:
    bar = "!" * 70
    print("\n" + bar)
    for line in message_lines:
        print("!!  " + line)
    print(bar + "\a")


def parse_args():
    ap = argparse.ArgumentParser(description="Download Garry's Mod Workshop items/collections and install them.")
    ap.add_argument("items", nargs="*", help="Workshop item/collection links or IDs")
    ap.add_argument("--file", help="Text file containing links/IDs")
    ap.add_argument("--addons-dir", help="Path to garrysmod/addons")
    ap.add_argument("--steamcmd", help="Path to steamcmd (file or folder)")
    ap.add_argument("--login", metavar="USERNAME", help="Sign in to this Steam account")
    ap.add_argument("--gmad", help="Path to gmad (file or GarrysMod/bin folder)")
    ap.add_argument("--no-gmad", action="store_true", help="Always use built-in extractor")
    ap.add_argument("--batch-size", type=int, default=BATCH_SIZE, help=f"Items per initial batch (1-50, default {BATCH_SIZE})")
    ap.add_argument("--retries", type=int, default=MIN_RETRY_ROUNDS, help=f"Retry rounds (min {MIN_RETRY_ROUNDS})")
    ap.add_argument("--workers", type=int, default=DEFAULT_UNPACK_WORKERS, help="Parallel unpack threads")
    ap.add_argument("--skip-installed", action="store_true", help="Skip already-installed up-to-date addons")
    ap.add_argument("--batch-timeout", type=int, default=DEFAULT_BATCH_TIMEOUT, help="Batch timeout in seconds")
    ap.add_argument("--delete-downloads", action="store_true", help="Delete SteamCMD cache after install")
    ap.add_argument("-y", "--yes", action="store_true", help="Accept prompts")
    ap.add_argument("--cli", action="store_true", help="Use terminal interface")
    ap.add_argument("--gui", action="store_true", help="Open graphical interface")
    return ap.parse_args()


def classify_items(ordered: list[str], details: dict[str, dict], problems: list[tuple[str, str]]):
    titles: dict[str, str] = {pid: (d.get("title") or "") for pid, d in details.items()}
    meta: dict[str, dict] = {}
    for pid, d in details.items():
        try:
            fsize = int(d.get("file_size") or 0)
        except (TypeError, ValueError):
            fsize = 0
        try:
            updated = int(d.get("time_updated") or 0)
        except (TypeError, ValueError):
            updated = 0
        meta[pid] = {"file_size": fsize, "time_updated": updated}

    to_download: list[str] = []
    skipped: list[str] = []
    problems = list(problems)
    for pid in ordered:
        d = details.get(pid)
        if d is not None:
            if d.get("result") != 1 or d.get("banned"):
                problems.append((pid, "unavailable (deleted, private or banned)"))
                continue
            try:
                app = int(d.get("consumer_app_id") or GMOD_APPID)
            except (TypeError, ValueError):
                app = GMOD_APPID
            if app != GMOD_APPID:
                skipped.append(pid)
                continue
        to_download.append(pid)
    return to_download, titles, problems, skipped, meta


def cancellable_sleep(seconds: float) -> None:
    end = time.time() + seconds
    while time.time() < end:
        if CANCEL.is_set():
            raise Cancelled()
        time.sleep(0.25)


def run_job(
    to_download: list[str],
    titles: dict[str, str],
    problems: list[tuple[str, str]],
    addons_dir,
    steamcmd: Path,
    rounds: int,
    timeout: int,
    delete_downloads: bool,
    gmad: Path | None = None,
    account: str | None = None,
    workers: int = DEFAULT_UNPACK_WORKERS,
    skip_installed: bool = False,
    updated_times: dict[str, int] | None = None,
    batch_size: int = BATCH_SIZE,
) -> dict:
    CANCEL.clear()
    addons_dir = Path(addons_dir)
    rounds = max(MIN_RETRY_ROUNDS, rounds)
    workers = max(1, min(16, workers))
    batch_size = max(1, min(50, batch_size))
    updated_times = updated_times or {}

    manifest_all = load_json(MANIFEST_FILE, {})
    manifest = manifest_all.setdefault(str(addons_dir), {})

    installed: list[tuple[str, str]] = []
    skipped_existing: list[tuple[str, str]] = []
    failed_entries: list[tuple[str, str, str]] = [(p, titles.get(p, ""), r) for p, r in problems]

    actual_download: list[str] = []
    if skip_installed:
        for pid in to_download:
            folder = manifest_folder(manifest.get(pid))
            local_upd = manifest_updated(manifest.get(pid))
            remote_upd = updated_times.get(pid, 0)
            if folder and (addons_dir / folder).is_dir():
                if local_upd > 0 and remote_upd > local_upd:
                    actual_download.append(pid)
                    HOOKS.item_status(pid, "Update available - queued")
                else:
                    skipped_existing.append((pid, folder))
                    HOOKS.item_status(pid, f"Already installed -> {folder}")
            else:
                actual_download.append(pid)
        if skipped_existing:
            print(f"Skipped {len(skipped_existing)} already-installed addon(s).")
    else:
        actual_download = list(to_download)

    n = len(actual_download)

    try:
        if n == 0:
            HOOKS.progress(1.0, "Finished (all addons already installed)")
        else:
            for pid in actual_download:
                HOOKS.item_status(pid, "Queued")
            HOOKS.progress(0.0, f"Downloading {n} item(s)...")

            print(f"Steam account: {account or 'anonymous'}  |  Initial batch size: {batch_size}")
            downloaded, failed, fail_reasons = run_batches(
                steamcmd,
                actual_download,
                titles,
                timeout,
                "Downloading",
                0,
                n,
                account=account,
                batch_size=batch_size,
            )

            for rnd in range(1, rounds + 1):
                if not failed:
                    break
                reasons_text = " ".join(fail_reasons.values()).lower()
                is_session_issue = any(
                    k in reasons_text
                    for k in ("rate limit", "no connection", "not logged on", "service unavailable")
                )
                retry_bs = batch_size if is_session_issue else (4 if (rnd == 1 and len(failed) > 20) else 1)
                mode_desc = (
                    f"session recovery batch of {retry_bs}"
                    if is_session_issue
                    else ("isolated 1-by-1 + validate" if retry_bs == 1 else f"mini-batches of {retry_bs} + validate")
                )
                print(f"\n=== Retry round {rnd}/{rounds}: {len(failed)} failed item(s) [{mode_desc}] ===")
                for pid in failed:
                    HOOKS.item_status(pid, f"Waiting to retry (round {rnd}/{rounds})")
                delay = min(15 * rnd, 60) if "rate limit" in reasons_text else min(5 * rnd, 30)
                cancellable_sleep(delay)
                ok, failed, rnd_reasons = run_batches(
                    steamcmd,
                    failed,
                    titles,
                    timeout,
                    f"Retry {rnd}/{rounds}",
                    len(downloaded),
                    n,
                    account=account,
                    batch_size=retry_bs,
                    validate=True,
                    clear_partial=True,
                )
                downloaded.update(ok)
                fail_reasons.update(rnd_reasons)

            for pid in failed:
                why = fail_reasons.get(pid, "Failed")
                HOOKS.item_status(pid, f"FAILED ({why}) - manual download needed")
                failed_entries.append((pid, titles.get(pid, ""), f"download failed after {rounds} retries ({why})"))

            todo = [p for p in actual_download if p in downloaded]
            print(f"\n=== Unpacking {len(todo)} addon(s) into {addons_dir} ({workers} thread(s)) ===")
            if gmad is not None:
                print(f"Using gmad: {gmad}")
            else:
                print("gmad not found - using built-in extractor.")

            if todo:
                coordinator = InstallCoordinator(manifest, manifest_all)
                print_lock = threading.Lock()
                unpack_done = 0
                unpack_total = len(todo)

                def unpack_one(pid: str) -> None:
                    nonlocal unpack_done
                    if CANCEL.is_set():
                        raise Cancelled()
                    HOOKS.item_status(pid, "Unpacking")
                    logs: list[str] = []
                    try:
                        folder, count, warnings, method = install_item(
                            pid,
                            downloaded[pid],
                            titles.get(pid),
                            addons_dir,
                            coordinator,
                            gmad,
                            updated_ts=updated_times.get(pid, 0),
                            log_cb=logs.append,
                        )
                    except Cancelled:
                        raise
                    except (GMAError, OSError) as e:
                        with print_lock:
                            for line in logs:
                                print(line)
                            failed_entries.append((pid, titles.get(pid, ""), f"downloaded but could not be unpacked: {e}"))
                            HOOKS.item_status(pid, f"Unpack failed: {e}")
                            print(f"  FAILED to unpack {pid} {titles.get(pid) or ''}: {e}")
                            unpack_done += 1
                            HOOKS.progress(
                                0.5 + 0.5 * unpack_done / unpack_total,
                                f"Unpacking {unpack_done}/{unpack_total}",
                            )
                        return

                    if delete_downloads:
                        dp = downloaded[pid]
                        if dp.is_file() or dp.is_symlink():
                            dp.unlink(missing_ok=True)
                        else:
                            shutil.rmtree(dp, ignore_errors=True)

                    with print_lock:
                        for line in logs:
                            print(line)
                        installed.append((pid, folder))
                        HOOKS.item_status(pid, f"Installed -> {folder}")
                        note = f"  (warning: {warnings} file checksum mismatch(es))" if warnings else ""
                        print(f"  OK  {pid} -> {folder}/  [{count} files, unpacked with {method}]{note}")
                        unpack_done += 1
                        HOOKS.progress(
                            0.5 + 0.5 * unpack_done / unpack_total,
                            f"Unpacking {unpack_done}/{unpack_total}",
                        )

                with ThreadPoolExecutor(max_workers=workers) as pool:
                    futures = [pool.submit(unpack_one, pid) for pid in todo]
                    pending = set(futures)
                    while pending:
                        done_set, pending = wait(pending, timeout=0.25, return_when=FIRST_COMPLETED)
                        for fut in done_set:
                            fut.result()
                        if CANCEL.is_set():
                            for f in list(pending):
                                f.cancel()
                            raise Cancelled()

            if delete_downloads and steamcmd.parent == DATA_DIR / "steamcmd":
                acf = steamcmd.parent / "steamapps" / "workshop" / f"appworkshop_{GMOD_APPID}.acf"
                if acf.is_file():
                    try:
                        acf.unlink()
                    except OSError:
                        pass
    except LoginFailed as e:
        message = (
            f"Steam rejected the login for '{account}': {e}\n"
            "Sign in again (the saved session may have expired) or switch to anonymous."
        )
        print("\n" + message)
        return {
            "installed": installed,
            "skipped_existing": skipped_existing,
            "failed_entries": failed_entries,
            "cancelled": False,
            "login_failed": message,
        }
    except Cancelled:
        print("\nCancelled by user.")
        return {
            "installed": installed,
            "skipped_existing": skipped_existing,
            "failed_entries": failed_entries,
            "cancelled": True,
            "login_failed": "",
        }
    finally:
        shutil.rmtree(EXTRACT_TMP, ignore_errors=True)

    HOOKS.progress(1.0, "Finished")

    print("\n================ SUMMARY ================")
    print(f"Items requested          : {len(to_download)}")
    if skipped_existing:
        print(f"Skipped (up to date)     : {len(skipped_existing)}")
    print(f"Newly installed          : {len(installed)}")
    print(f"Failed                   : {len(failed_entries)}")
    if failed_entries:
        write_failed_file(failed_entries)
        alert(
            [
                f"{len(failed_entries)} addon(s) could NOT be downloaded/installed automatically.",
                "Please download these MANUALLY later.",
                f"The list has been saved to: {FAILED_FILE}",
            ]
        )
    else:
        print("All addons downloaded and installed successfully.")
    return {
        "installed": installed,
        "skipped_existing": skipped_existing,
        "failed_entries": failed_entries,
        "cancelled": False,
        "login_failed": "",
    }


def cli_main() -> int:
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(errors="replace")

    args = parse_args()
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    config = load_json(CONFIG_FILE, {})

    raw_ids: list[str] = []
    for text in args.items:
        ids, bad = parse_ids(text)
        raw_ids += ids
        for b in bad:
            print(f"Ignored (not a Workshop link or ID): {b}")
    if args.file:
        try:
            content = Path(args.file).expanduser().read_text(encoding="utf-8", errors="replace")
        except OSError as e:
            raise SystemExit(f"Cannot read {args.file}: {e}")
        ids, bad = parse_ids(content)
        raw_ids += ids
        for b in bad:
            print(f"Ignored (not a Workshop link or ID): {b}")
    if not raw_ids:
        raw_ids = prompt_for_ids()
    raw_ids = dedupe(raw_ids)
    if not raw_ids:
        print("Nothing to download.")
        return 0

    print(f"\nLooking up {len(raw_ids)} entr{'y' if len(raw_ids) == 1 else 'ies'} on Steam...")
    ordered, details, problems, col_stats = resolve_items(raw_ids)
    to_download, titles, problems, skipped_other_game, meta = classify_items(ordered, details, problems)

    if col_stats:
        print(f"\nExpanded {len(col_stats)} collection(s) into individual addon entries:")
        for cid, ctitle, cnt in col_stats:
            print(f"  ◈ '{ctitle}' ({cid}) -> {cnt} item(s)")

    if skipped_other_game:
        print(f"\nSkipped {len(skipped_other_game)} item(s) that are not Garry's Mod addons:")
        for pid in skipped_other_game:
            print(f"  {pid} {titles.get(pid, '')}")
    if problems:
        print(f"\n{len(problems)} entr{'y' if len(problems) == 1 else 'ies'} cannot be downloaded:")
        for pid, reason in problems:
            print(f"  {pid} {titles.get(pid, '')} - {reason}")

    if not to_download:
        print("\nNo downloadable items.")
        if problems:
            write_failed_file([(p, titles.get(p, ""), r) for p, r in problems])
            alert([f"{len(problems)} item(s) need MANUAL download.", f"List saved to: {FAILED_FILE}"])
        return 1

    print(f"\nDownload list ({len(to_download)} item(s)):")
    for n, pid in enumerate(to_download[:40], 1):
        sz = format_size(meta.get(pid, {}).get("file_size", 0))
        print(f"  {n:>3}. {pid}  [{sz}]  {titles.get(pid) or ''}")
    if len(to_download) > 40:
        print(f"  ... and {len(to_download) - 40} more")

    addons_dir = choose_addons_dir(args.addons_dir, config, args.yes)
    batch_sz = max(1, min(50, args.batch_size))
    if not ask_yes_no(
        f"\nDownload {len(to_download)} item(s) in batches of {batch_sz} and install into '{addons_dir}'?",
        True,
        args.yes,
    ):
        print("Cancelled.")
        return 0

    gmad: Path | None = None
    if not args.no_gmad:
        gmad = locate_gmad(args.gmad, addons_dir)
        if gmad is None and not ask_yes_no(
            "gmad (GarrysMod/bin/gmad.exe) was not found next to your addons folder.\n"
            "Continue with the built-in extractor (same result)?",
            True,
            args.yes,
        ):
            raise SystemExit("Re-run with --gmad PATH to use gmad.")

    steamcmd = find_steamcmd(args.steamcmd, args.yes)
    account = cli_sign_in(steamcmd, args.login) if args.login else None
    updated_times = {pid: meta.get(pid, {}).get("time_updated", 0) for pid in to_download}
    result = run_job(
        to_download,
        titles,
        problems,
        addons_dir,
        steamcmd,
        args.retries,
        args.batch_timeout,
        args.delete_downloads,
        gmad,
        account,
        workers=args.workers,
        skip_installed=args.skip_installed,
        updated_times=updated_times,
        batch_size=batch_sz,
    )
    if result.get("login_failed"):
        return 2
    return 1 if result["failed_entries"] else 0


# --------------------------------------------------------------------------- #
# Modern Circular Cyberpunk UI (PySide6)
# --------------------------------------------------------------------------- #
def _ensure_pyside6() -> bool:
    try:
        import PySide6  # noqa: F401
        return True
    except ImportError:
        pass
    msg = "The modernized cyberpunk UI requires PySide6 (Qt 6).\nInstall PySide6 now via pip?"
    ok = False
    try:
        import tkinter as tk
        from tkinter import messagebox
        r = tk.Tk()
        r.withdraw()
        ok = messagebox.askyesno("Install PySide6", msg)
        r.destroy()
    except Exception:
        ok = ask_yes_no("PySide6 is required for the modern UI. Install it now?", True)
    if not ok:
        print("Install PySide6 with: pip install pyside6  (or run with --cli)")
        return False
    print("Installing PySide6...")
    res = subprocess.run([sys.executable, "-m", "pip", "install", "pyside6"])
    return res.returncode == 0


CYBER_QSS = """
QMainWindow, QDialog {
    background-color: #090610;
    color: #F7F1FF;
    font-family: "Segoe UI Variable", "Segoe UI", "Inter", sans-serif;
    font-size: 13px;
}
QWidget {
    color: #F7F1FF;
}
QFrame#CyberCard {
    background-color: #130D20;
    border: 1px solid #2F1C52;
    border-radius: 18px;
}
QFrame#CyberCardCyan {
    background-color: #130D20;
    border: 1px solid #1E425E;
    border-radius: 18px;
}
QFrame#HeaderBar {
    background-color: #110A1C;
    border: 1px solid #351C5B;
    border-radius: 20px;
}
QLabel#SectionTag {
    color: #FF4CA0;
    font-family: "Cascadia Mono", "Consolas", monospace;
    font-size: 11px;
    font-weight: bold;
    letter-spacing: 1px;
}
QLabel#CyanTag {
    color: #00F0FF;
    font-family: "Cascadia Mono", "Consolas", monospace;
    font-size: 11px;
    font-weight: bold;
    letter-spacing: 1px;
}
QLabel#TitleText {
    color: #FF2A85;
    font-family: "Cascadia Mono", "Consolas", monospace;
    font-size: 18px;
    font-weight: bold;
}
QLabel#SubText {
    color: #9F89BE;
    font-size: 12px;
}
QLabel#StatusCyan {
    color: #00F0FF;
    font-family: "Cascadia Mono", "Consolas", monospace;
    font-size: 12px;
}
QLabel#TelemetryPill {
    background-color: #1B1230;
    border: 1px solid #3C2468;
    border-radius: 12px;
    padding: 4px 10px;
    color: #CBB7EB;
    font-family: "Cascadia Mono", "Consolas", monospace;
    font-size: 11px;
}
QLineEdit, QTextEdit, QSpinBox {
    background-color: #0E0818;
    border: 1px solid #3A2264;
    border-radius: 16px;
    padding: 7px 14px;
    color: #F7F1FF;
    selection-background-color: #FF2A85;
    selection-color: #090610;
}
QTextEdit {
    border-radius: 14px;
    padding: 8px 12px;
}
QLineEdit:focus, QTextEdit:focus, QSpinBox:focus {
    border: 1px solid #FF2A85;
}
QSpinBox {
    padding: 5px 10px;
    border-radius: 14px;
}
QSpinBox::up-button, QSpinBox::down-button {
    width: 18px;
    border: none;
    background: transparent;
}
QComboBox {
    background-color: #180F2A;
    border: 1px solid #3D2469;
    border-radius: 15px;
    padding: 6px 12px;
    color: #F7F1FF;
}
QComboBox:hover, QComboBox:focus {
    border: 1px solid #FF2A85;
}
QComboBox:disabled {
    background-color: #100A1B;
    color: #5D4A78;
    border-color: #24163D;
}
QComboBox::drop-down {
    border: none;
    width: 22px;
}
QComboBox QAbstractItemView {
    background-color: #160E26;
    border: 1px solid #FF2A85;
    border-radius: 12px;
    selection-background-color: #FF2A85;
    selection-color: #090610;
    padding: 4px;
    outline: 0;
}
QPushButton {
    background-color: #1D1333;
    border: 1px solid #4A287A;
    border-radius: 17px;
    padding: 6px 14px;
    color: #F7F1FF;
    font-weight: 600;
}
QPushButton:hover {
    background-color: #2B1A4A;
    border-color: #FF2A85;
    color: #FF85C2;
}
QPushButton:pressed {
    background-color: #C81464;
    color: #FFFFFF;
}
QPushButton:disabled {
    background-color: #130D20;
    border-color: #26183E;
    color: #5B4777;
}
QPushButton#ChipBtn {
    background-color: #170F27;
    border: 1px solid #351E5C;
    border-radius: 13px;
    padding: 4px 11px;
    color: #CBB7EB;
    font-size: 11px;
    font-weight: 600;
}
QPushButton#ChipBtn:hover {
    border-color: #FF2A85;
    color: #FF82BD;
    background-color: #261442;
}
QPushButton#LinkChipBtn {
    background-color: #151029;
    border: 1px solid #284D70;
    border-radius: 13px;
    padding: 4px 12px;
    color: #00F0FF;
    font-size: 11px;
    font-weight: 700;
}
QPushButton#LinkChipBtn:hover {
    border-color: #00F0FF;
    background-color: #1A2442;
}
QPushButton#NeonBtn {
    background: qlineargradient(x1:0, y1:0, x2:1, y2:0, stop:0 #FF2A85, stop:1 #FF5CA8);
    border: none;
    border-radius: 19px;
    padding: 8px 18px;
    color: #090610;
    font-weight: 800;
}
QPushButton#NeonBtn:hover {
    background: qlineargradient(x1:0, y1:0, x2:1, y2:0, stop:0 #FF4B99, stop:1 #FF82BD);
}
QPushButton#NeonBtn:pressed {
    background: #C81464;
    color: #FFFFFF;
}
QPushButton#NeonBtn:disabled {
    background: #33162D;
    color: #795270;
}
QPushButton#AbortBtn {
    background-color: #2B1022;
    border: 1px solid #FF3B6B;
    border-radius: 18px;
    padding: 8px 16px;
    color: #FF739B;
    font-weight: 700;
}
QPushButton#AbortBtn:hover {
    background-color: #4A1534;
    color: #FFFFFF;
}
QPushButton#AbortBtn:disabled {
    background-color: #150E22;
    border-color: #2E1A30;
    color: #5D4258;
}
QPushButton#PillTab {
    background-color: #18102A;
    border: 1px solid #311D54;
    border-radius: 14px;
    padding: 5px 13px;
    color: #9F89BE;
    font-size: 12px;
    font-weight: 600;
}
QPushButton#PillTab:checked {
    background-color: #2F1246;
    border: 1px solid #FF2A85;
    color: #FF7BB9;
}
QTableWidget {
    background-color: #0D0716;
    alternate-background-color: #120B1F;
    border: 1px solid #2A1949;
    border-radius: 14px;
    gridline-color: #1E1236;
    selection-background-color: #411245;
    selection-color: #FF94C8;
    outline: 0;
}
QTableWidget::item {
    padding: 4px 8px;
}
QHeaderView::section {
    background-color: #170F29;
    color: #FF4CA0;
    border: none;
    border-bottom: 1px solid #351E5B;
    padding: 8px 10px;
    font-family: "Cascadia Mono", "Consolas", monospace;
    font-size: 11px;
    font-weight: bold;
}
QScrollBar:vertical {
    background: transparent;
    width: 10px;
    margin: 4px 2px 4px 2px;
}
QScrollBar::handle:vertical {
    background: #3F226D;
    border-radius: 4px;
    min-height: 28px;
}
QScrollBar::handle:vertical:hover {
    background: #FF2A85;
}
QScrollBar::add-line:vertical, QScrollBar::sub-line:vertical,
QScrollBar::add-page:vertical, QScrollBar::sub-page:vertical {
    background: none;
    height: 0px;
}
QScrollBar:horizontal {
    background: transparent;
    height: 10px;
    margin: 2px 4px;
}
QScrollBar::handle:horizontal {
    background: #3F226D;
    border-radius: 4px;
    min-width: 28px;
}
QScrollBar::handle:horizontal:hover {
    background: #FF2A85;
}
QScrollBar::add-line:horizontal, QScrollBar::sub-line:horizontal,
QScrollBar::add-page:horizontal, QScrollBar::sub-page:horizontal {
    background: none;
    width: 0px;
}
QMenu {
    background-color: #160E26;
    border: 1px solid #FF2A85;
    border-radius: 12px;
    padding: 6px;
}
QMenu::item {
    padding: 6px 18px;
    border-radius: 8px;
}
QMenu::item:selected {
    background-color: #FF2A85;
    color: #090610;
}
QSplitter::handle {
    background: #22143B;
    border-radius: 2px;
}
"""


def launch_gui() -> int:
    global HOOKS
    if not _ensure_pyside6():
        return 1

    from PySide6.QtCore import QObject, QRectF, QSize, Qt, QTimer, Signal
    from PySide6.QtGui import (
        QColor,
        QConicalGradient,
        QFont,
        QFontMetrics,
        QKeySequence,
        QPainter,
        QPainterPath,
        QPen,
        QPixmap,
        QShortcut,
        QTextCursor,
    )
    from PySide6.QtWidgets import (
        QAbstractItemView,
        QApplication,
        QCheckBox,
        QComboBox,
        QDialog,
        QFileDialog,
        QFrame,
        QGraphicsDropShadowEffect,
        QGridLayout,
        QHBoxLayout,
        QHeaderView,
        QLabel,
        QLineEdit,
        QMainWindow,
        QMenu,
        QMessageBox,
        QPushButton,
        QSpinBox,
        QSplitter,
        QStackedWidget,
        QStyle,
        QStyledItemDelegate,
        QStyleOptionViewItem,
        QTableWidget,
        QTableWidgetItem,
        QTextEdit,
        QVBoxLayout,
        QWidget,
    )

    def apply_dark_titlebar(widget: QWidget) -> None:
        if not IS_WINDOWS:
            return
        try:
            hwnd = int(widget.winId())
            dwm = ctypes.windll.dwmapi
            dark = ctypes.c_int(1)
            dwm.DwmSetWindowAttribute(hwnd, 20, ctypes.byref(dark), ctypes.sizeof(dark))
            cap = ctypes.c_int(0x00100609)
            dwm.DwmSetWindowAttribute(hwnd, 35, ctypes.byref(cap), ctypes.sizeof(cap))
            border = ctypes.c_int(0x00852AFF)
            dwm.DwmSetWindowAttribute(hwnd, 34, ctypes.byref(border), ctypes.sizeof(border))
        except Exception:
            pass

    def add_neon_glow(widget: QWidget, color: str = "#FF2A85", blur: int = 20) -> None:
        fx = QGraphicsDropShadowEffect(widget)
        c = QColor(color)
        c.setAlpha(150)
        fx.setColor(c)
        fx.setBlurRadius(blur)
        fx.setOffset(0, 0)
        widget.setGraphicsEffect(fx)

    class CircularProgressRing(QWidget):
        def __init__(self, size: int = 64, parent: QWidget | None = None) -> None:
            super().__init__(parent)
            self._value = 0.0
            self._indeterminate = False
            self._spin_angle = 0
            self.setFixedSize(size, size)
            self._timer = QTimer(self)
            self._timer.timeout.connect(self._tick)

        def set_progress(self, fraction: float) -> None:
            if self._indeterminate:
                self._indeterminate = False
                self._timer.stop()
            self._value = max(0.0, min(1.0, fraction))
            self.update()

        def set_indeterminate(self, active: bool) -> None:
            self._indeterminate = active
            if active:
                if not self._timer.isActive():
                    self._timer.start(25)
            else:
                self._timer.stop()
            self.update()

        def _tick(self) -> None:
            self._spin_angle = (self._spin_angle + 9) % 360
            self.update()

        def paintEvent(self, _event) -> None:
            p = QPainter(self)
            p.setRenderHint(QPainter.RenderHint.Antialiasing)
            s = min(self.width(), self.height())
            margin = 7
            rect = QRectF(margin, margin, s - 2 * margin, s - 2 * margin)

            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(QColor("#110A1E"))
            p.drawEllipse(rect)

            track_pen = QPen(QColor("#291748"), 5.5)
            track_pen.setCapStyle(Qt.PenCapStyle.RoundCap)
            p.setPen(track_pen)
            p.setBrush(Qt.BrushStyle.NoBrush)
            p.drawEllipse(rect)

            grad = QConicalGradient(rect.center(), 90)
            grad.setColorAt(0.0, QColor("#00F0FF"))
            grad.setColorAt(0.5, QColor("#FF2A85"))
            grad.setColorAt(1.0, QColor("#FF74B8"))
            arc_pen = QPen(grad, 5.5)
            arc_pen.setCapStyle(Qt.PenCapStyle.RoundCap)
            p.setPen(arc_pen)

            if self._indeterminate:
                p.drawArc(rect, (90 - self._spin_angle) * 16, -95 * 16)
                label = "..."
            else:
                span = int(-round(self._value * 360 * 16))
                if span != 0:
                    p.drawArc(rect, 90 * 16, span)
                label = f"{int(round(self._value * 100))}%"

            p.setPen(QColor("#F7F1FF" if not self._indeterminate else "#00F0FF"))
            f = QFont("Cascadia Mono" if IS_WINDOWS else "Monospace", 9, QFont.Weight.Bold)
            p.setFont(f)
            p.drawText(rect, Qt.AlignmentFlag.AlignCenter, label)

    class ToggleSwitch(QCheckBox):
        def __init__(self, text: str = "", parent: QWidget | None = None) -> None:
            super().__init__(text, parent)
            self.setCursor(Qt.CursorShape.PointingHandCursor)

        def sizeHint(self) -> QSize:
            sz = super().sizeHint()
            return QSize(sz.width() + 28, max(26, sz.height()))

        def hitButton(self, pos) -> bool:
            return self.rect().contains(pos)

        def paintEvent(self, _event) -> None:
            p = QPainter(self)
            p.setRenderHint(QPainter.RenderHint.Antialiasing)
            h = self.height()
            sw_w, sw_h = 38, 20
            y = (h - sw_h) / 2
            track = QRectF(0, y, sw_w, sw_h)

            checked = self.isChecked()
            p.setPen(QPen(QColor("#FF2A85" if checked else "#432874"), 1.2))
            p.setBrush(QColor("#FF2A85" if checked else "#170F27"))
            p.drawRoundedRect(track, sw_h / 2, sw_h / 2)

            knob_d = 14
            kx = (sw_w - knob_d - 3) if checked else 3
            ky = y + (sw_h - knob_d) / 2
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(QColor("#090610" if checked else "#B6A1D8"))
            p.drawEllipse(QRectF(kx, ky, knob_d, knob_d))

            p.setPen(QColor("#F7F1FF" if self.isEnabled() else "#655182"))
            p.setFont(self.font())
            p.drawText(
                QRectF(sw_w + 8, 0, self.width() - sw_w - 8, h),
                Qt.AlignmentFlag.AlignVCenter | Qt.AlignmentFlag.AlignLeft,
                self.text(),
            )

    class PillStatusDelegate(QStyledItemDelegate):
        @staticmethod
        def _style_for(text: str) -> tuple[QColor, QColor]:
            t = text.lower()
            if t.startswith(("installed", "already installed", "✓ in queue", "✓ installed")):
                return QColor("#39FF9C"), QColor(57, 255, 156, 30)
            if "collection" in t:
                return QColor("#FF5CA8"), QColor(255, 42, 133, 35)
            if t.startswith(("failed", "unpack failed", "unavailable", "login failed")) and "will retry" not in t:
                return QColor("#FF3B6B"), QColor(255, 59, 107, 38)
            if "will retry" in t or t.startswith(("waiting", "cancelled", "update available", "↑ update")):
                return QColor("#FFB800"), QColor(255, 184, 0, 32)
            if t.startswith(("downloading", "retry", "unpacking", "downloaded")):
                return QColor("#00F0FF"), QColor(0, 240, 255, 32)
            if t.startswith("skipped"):
                return QColor("#8D7AA8"), QColor(141, 122, 168, 28)
            return QColor("#C6B2E8"), QColor(198, 178, 232, 22)

        def paint(self, painter: QPainter, option: QStyleOptionViewItem, index) -> None:
            text = str(index.data() or "")
            if not text or text == "-":
                super().paint(painter, option, index)
                return

            painter.save()
            painter.setRenderHint(QPainter.RenderHint.Antialiasing)
            if option.state & QStyle.StateFlag.State_Selected:
                painter.fillRect(option.rect, QColor("#411245"))

            fg, bg = self._style_for(text)
            fm = QFontMetrics(option.font)
            max_w = option.rect.width() - 12
            elided = fm.elidedText(text, Qt.TextElideMode.ElideRight, max(30, max_w - 22))
            pill_w = min(max_w, fm.horizontalAdvance(elided) + 28)
            pill_h = min(22, option.rect.height() - 6)
            px = option.rect.x() + 6
            py = option.rect.y() + (option.rect.height() - pill_h) / 2
            pill = QRectF(px, py, pill_w, pill_h)

            painter.setPen(QPen(QColor(fg.red(), fg.green(), fg.blue(), 130), 1.0))
            painter.setBrush(bg)
            painter.drawRoundedRect(pill, pill_h / 2, pill_h / 2)

            dot_r = 3.2
            painter.setPen(Qt.PenStyle.NoPen)
            painter.setBrush(fg)
            painter.drawEllipse(QRectF(px + 9, py + pill_h / 2 - dot_r, dot_r * 2, dot_r * 2))

            painter.setPen(fg)
            painter.setFont(option.font)
            painter.drawText(
                QRectF(px + 20, py, pill_w - 24, pill_h),
                Qt.AlignmentFlag.AlignVCenter | Qt.AlignmentFlag.AlignLeft,
                elided,
            )
            painter.restore()

    class _BrowserSignals(QObject):
        results = Signal(int, object, object)
        error = Signal(int, str)
        thumb = Signal(int, str, bytes)
        thumb_fail = Signal(int)
        bundle = Signal(int, str, object)
        bundle_fail = Signal(int, str, str)
        comments_page = Signal(int, str, object)
        changelog = Signal(int, str, object)
        cache_req = Signal(str, object)
        reqs_queued = Signal(object, object, object, int, int, object, str)

    class _SimpleSignals(QObject):
        status = Signal(str)
        loaded = Signal(object)
        error = Signal(str)

    # ------------------------------------------------------------------ #
    # Full-Resolution Screenshot Lightbox
    # ------------------------------------------------------------------ #
    class ScreenshotLightbox(QDialog):
        def __init__(self, parent_win: QWidget, urls: list[str], start_idx: int = 0) -> None:
            super().__init__(parent_win)
            self.urls = [_upgrade_steam_img_url(u, 1280, 720) for u in urls]
            self.idx = max(0, min(len(self.urls) - 1, start_idx))
            self._alive = True
            self._pix_cache: dict[str, QPixmap] = {}
            self._sig = _SimpleSignals(self)
            self._sig.loaded.connect(self._on_img)
            self._sig.error.connect(lambda e: self.img_lbl.setText(f"Could not load image: {e}") if self._alive else None)

            self.setWindowTitle("CYBER//MEDIA — Screenshot Viewer")
            self.resize(960, 640)
            self.setStyleSheet(CYBER_QSS)
            apply_dark_titlebar(self)

            l = QVBoxLayout(self)
            l.setContentsMargins(14, 14, 14, 14)
            l.setSpacing(10)

            self.img_lbl = QLabel("Loading full resolution...")
            self.img_lbl.setAlignment(Qt.AlignmentFlag.AlignCenter)
            self.img_lbl.setStyleSheet("background-color: #0D0716; border: 1px solid #351E5B; border-radius: 16px;")
            l.addWidget(self.img_lbl, 1)

            bar = QHBoxLayout()
            self.btn_prev = QPushButton("◀ Prev")
            self.btn_prev.clicked.connect(lambda: self._step(-1))
            bar.addWidget(self.btn_prev)

            self.pos_lbl = QLabel("", objectName="CyanTag")
            self.pos_lbl.setAlignment(Qt.AlignmentFlag.AlignCenter)
            bar.addWidget(self.pos_lbl, 1)

            self.btn_next = QPushButton("Next ▶")
            self.btn_next.clicked.connect(lambda: self._step(1))
            bar.addWidget(self.btn_next)

            b_close = QPushButton("Close")
            b_close.clicked.connect(self.close)
            bar.addWidget(b_close)
            l.addLayout(bar)

            QShortcut(QKeySequence(Qt.Key.Key_Left), self).activated.connect(lambda: self._step(-1))
            QShortcut(QKeySequence(Qt.Key.Key_Right), self).activated.connect(lambda: self._step(1))
            QShortcut(QKeySequence(Qt.Key.Key_Escape), self).activated.connect(self.close)
            self._show_current()

        def closeEvent(self, event) -> None:
            self._alive = False
            super().closeEvent(event)

        def resizeEvent(self, event) -> None:
            super().resizeEvent(event)
            if self.urls:
                u = self.urls[self.idx]
                if u in self._pix_cache:
                    self._render_pix(self._pix_cache[u])

        def _step(self, delta: int) -> None:
            if not self.urls:
                return
            self.idx = (self.idx + delta) % len(self.urls)
            self._show_current()

        def _show_current(self) -> None:
            self.pos_lbl.setText(f"IMAGE {self.idx + 1} / {len(self.urls)}")
            self.btn_prev.setEnabled(len(self.urls) > 1)
            self.btn_next.setEnabled(len(self.urls) > 1)
            u = self.urls[self.idx]
            if u in self._pix_cache:
                self._render_pix(self._pix_cache[u])
                return
            self.img_lbl.setPixmap(QPixmap())
            self.img_lbl.setText("Loading full resolution...")

            def worker(target_u: str) -> None:
                try:
                    req = urllib.request.Request(target_u, headers=BROWSER_HEADERS)
                    with urllib.request.urlopen(req, timeout=15) as resp:
                        raw = resp.read()
                    if self._alive:
                        self._sig.loaded.emit((target_u, raw))
                except Exception as e:
                    if self._alive:
                        self._sig.error.emit(str(e))

            threading.Thread(target=worker, args=(u,), daemon=True).start()

        def _on_img(self, payload) -> None:
            if not self._alive:
                return
            u, raw = payload
            pix = QPixmap()
            if pix.loadFromData(raw):
                self._pix_cache[u] = pix
                if u == self.urls[self.idx]:
                    self._render_pix(pix)

        def _render_pix(self, pix: QPixmap) -> None:
            w = max(200, self.img_lbl.width() - 16)
            h = max(200, self.img_lbl.height() - 16)
            scaled = pix.scaled(w, h, Qt.AspectRatioMode.KeepAspectRatio, Qt.TransformationMode.SmoothTransformation)
            self.img_lbl.setText("")
            self.img_lbl.setPixmap(scaled)

    # ------------------------------------------------------------------ #
    # Collection & Requirements Modals
    # ------------------------------------------------------------------ #
    class CollectionInspectDialog(QDialog):
        def __init__(self, parent_win: QWidget, main_win: "MainWindow", col_id: str, col_title: str) -> None:
            super().__init__(parent_win)
            self.main_win = main_win
            self.col_id = col_id
            self._alive = True
            self.col_items: dict[str, dict] = {}
            self.meta: dict[str, dict] = {}
            self.titles: dict[str, str] = {}
            self.downloadable_ids: list[str] = []

            self.setWindowTitle(f"CYBER//COLLECTION — {col_title}")
            self.resize(860, 580)
            self.setStyleSheet(CYBER_QSS)
            apply_dark_titlebar(self)

            self.sig = _SimpleSignals(self)
            self.sig.status.connect(lambda s: self.status_lbl.setText(s) if self._alive else None)
            self.sig.error.connect(lambda e: self.status_lbl.setText(f"Failed: {e}") if self._alive else None)
            self.sig.loaded.connect(self._on_loaded)

            root_l = QVBoxLayout(self)
            root_l.setContentsMargins(14, 14, 14, 14)

            card = QFrame(objectName="CyberCardCyan")
            cl = QVBoxLayout(card)
            cl.setContentsMargins(16, 14, 16, 14)
            cl.setSpacing(10)
            cl.addWidget(QLabel(f"COLLECTION // {col_title}  ({col_id})", objectName="CyanTag"))

            self.table = QTableWidget(0, 4)
            self.table.setHorizontalHeaderLabels(["ID", "ADDON TITLE", "SIZE", "QUEUE"])
            self.table.setSelectionBehavior(QAbstractItemView.SelectionBehavior.SelectRows)
            self.table.setSelectionMode(QAbstractItemView.SelectionMode.ExtendedSelection)
            self.table.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
            self.table.verticalHeader().setVisible(False)
            self.table.setAlternatingRowColors(True)
            self.table.setItemDelegateForColumn(3, PillStatusDelegate(self.table))
            h = self.table.horizontalHeader()
            h.setSectionResizeMode(0, QHeaderView.ResizeMode.Fixed)
            h.setSectionResizeMode(1, QHeaderView.ResizeMode.Stretch)
            h.setSectionResizeMode(2, QHeaderView.ResizeMode.Fixed)
            h.setSectionResizeMode(3, QHeaderView.ResizeMode.Fixed)
            self.table.setColumnWidth(0, 110)
            self.table.setColumnWidth(2, 95)
            self.table.setColumnWidth(3, 130)
            self.table.doubleClicked.connect(lambda _idx: self._add_selected())
            cl.addWidget(self.table, 1)

            bar = QHBoxLayout()
            self.status_lbl = QLabel("Loading collection items...", objectName="StatusCyan")
            bar.addWidget(self.status_lbl, 1)

            self.btn_sel = QPushButton("+ Add Selected")
            self.btn_sel.setEnabled(False)
            self.btn_sel.clicked.connect(self._add_selected)
            bar.addWidget(self.btn_sel)

            self.btn_all = QPushButton("+ Add All to Queue", objectName="NeonBtn")
            self.btn_all.setEnabled(False)
            self.btn_all.clicked.connect(self._add_all)
            bar.addWidget(self.btn_all)

            btn_close = QPushButton("Close")
            btn_close.clicked.connect(self.close)
            bar.addWidget(btn_close)
            cl.addLayout(bar)
            root_l.addWidget(card)

            threading.Thread(target=self._worker, daemon=True).start()

        def closeEvent(self, event) -> None:
            self._alive = False
            super().closeEvent(event)

        def _worker(self) -> None:
            try:
                ordered, details, problems, _stats = resolve_items(
                    [self.col_id],
                    status_cb=lambda s: self.sig.status.emit(s) if self._alive else None,
                )
                payload = classify_items(ordered, details, problems)
                if self._alive:
                    self.sig.loaded.emit(payload)
            except BaseException as e:  # noqa: BLE001
                if self._alive:
                    self.sig.error.emit(str(e))

        def _on_loaded(self, payload) -> None:
            if not self._alive:
                return
            to_dl, titles, probs, _skipped, meta = payload
            self.meta = meta
            self.titles = titles
            self.downloadable_ids = to_dl
            self.table.setRowCount(0)

            for pid in to_dl:
                r = self.table.rowCount()
                self.table.insertRow(r)
                in_q = pid in self.main_win.items
                sz = format_size(meta.get(pid, {}).get("file_size", 0))
                it_id = QTableWidgetItem(pid)
                it_id.setData(Qt.ItemDataRole.UserRole, pid)
                self.table.setItem(r, 0, it_id)
                self.table.setItem(r, 1, QTableWidgetItem(titles.get(pid, "") or "(unknown)"))
                it_sz = QTableWidgetItem(sz)
                it_sz.setTextAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
                self.table.setItem(r, 2, it_sz)
                self.table.setItem(r, 3, QTableWidgetItem("✓ IN QUEUE" if in_q else "-"))
                self.table.setRowHeight(r, 32)
                self.col_items[pid] = {"downloadable": True, "row": r}

            for pid, reason in probs:
                if pid != self.col_id and pid not in self.col_items:
                    r = self.table.rowCount()
                    self.table.insertRow(r)
                    it_id = QTableWidgetItem(pid)
                    it_id.setData(Qt.ItemDataRole.UserRole, pid)
                    self.table.setItem(r, 0, it_id)
                    self.table.setItem(r, 1, QTableWidgetItem(titles.get(pid, "") or pid))
                    self.table.setItem(r, 2, QTableWidgetItem("-"))
                    self.table.setItem(r, 3, QTableWidgetItem(f"Failed ({reason})"))
                    self.table.setRowHeight(r, 32)
                    self.col_items[pid] = {"downloadable": False, "row": r}

            has_dl = bool(to_dl)
            self.btn_all.setEnabled(has_dl)
            self.btn_sel.setEnabled(has_dl)
            self.status_lbl.setText(f"{len(to_dl)} downloadable addon(s) in collection.")

        def _sync_states(self) -> None:
            for pid, info in self.col_items.items():
                if info["downloadable"]:
                    in_q = pid in self.main_win.items
                    self.table.item(info["row"], 3).setText("✓ IN QUEUE" if in_q else "-")

        def _add_ids(self, pids: list[str]) -> None:
            valid = [p for p in pids if self.col_items.get(p, {}).get("downloadable")]
            if not valid:
                return
            added = self.main_win.add_resolved_items(valid, self.titles, self.meta)
            self._sync_states()
            self.status_lbl.setText(f"Added {added} new addon(s) to queue.")
            if self.main_win.browser_win is not None:
                self.main_win.browser_win.sync_queue_badges()

        def _add_selected(self) -> None:
            rows = {idx.row() for idx in self.table.selectionModel().selectedRows()}
            pids = [self.table.item(r, 0).data(Qt.ItemDataRole.UserRole) for r in sorted(rows)]
            self._add_ids(pids)

        def _add_all(self) -> None:
            self._add_ids(self.downloadable_ids)

    class RequirementsDialog(QDialog):
        def __init__(self, parent_win: QWidget, main_win: "MainWindow", addon_item: dict, req_data: dict | None = None) -> None:
            super().__init__(parent_win)
            self.main_win = main_win
            self.addon = addon_item
            self._alive = True
            self.req_items: list[dict] = []

            self.setWindowTitle(f"CYBER//REQUIREMENTS — {addon_item['title']}")
            self.resize(840, 540)
            self.setStyleSheet(CYBER_QSS)
            apply_dark_titlebar(self)

            self.sig = _SimpleSignals(self)
            self.sig.loaded.connect(self._populate)
            self.sig.error.connect(lambda e: self.status_lbl.setText(f"Error: {e}") if self._alive else None)

            root_l = QVBoxLayout(self)
            root_l.setContentsMargins(14, 14, 14, 14)

            card = QFrame(objectName="CyberCard")
            cl = QVBoxLayout(card)
            cl.setContentsMargins(16, 14, 16, 14)
            cl.setSpacing(10)
            cl.addWidget(QLabel(f"REQUIRED ITEMS FOR // {addon_item['title']} ({addon_item['id']})", objectName="SectionTag"))

            self.table = QTableWidget(0, 5)
            self.table.setHorizontalHeaderLabels(["ID", "REQUIRED ADDON", "DEPTH", "SIZE", "QUEUE"])
            self.table.setSelectionBehavior(QAbstractItemView.SelectionBehavior.SelectRows)
            self.table.setSelectionMode(QAbstractItemView.SelectionMode.ExtendedSelection)
            self.table.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
            self.table.verticalHeader().setVisible(False)
            self.table.setAlternatingRowColors(True)
            self.table.setItemDelegateForColumn(4, PillStatusDelegate(self.table))
            h = self.table.horizontalHeader()
            h.setSectionResizeMode(0, QHeaderView.ResizeMode.Fixed)
            h.setSectionResizeMode(1, QHeaderView.ResizeMode.Stretch)
            h.setSectionResizeMode(2, QHeaderView.ResizeMode.Fixed)
            h.setSectionResizeMode(3, QHeaderView.ResizeMode.Fixed)
            h.setSectionResizeMode(4, QHeaderView.ResizeMode.Fixed)
            self.table.setColumnWidth(0, 105)
            self.table.setColumnWidth(2, 85)
            self.table.setColumnWidth(3, 90)
            self.table.setColumnWidth(4, 130)
            self.table.doubleClicked.connect(lambda _idx: self._add_selected(include_main=False))
            cl.addWidget(self.table, 1)

            self.dlc_lbl = QLabel("")
            self.dlc_lbl.setStyleSheet("color: #FFB800; font-family: 'Cascadia Mono', Consolas, monospace; font-size: 12px;")
            self.dlc_lbl.hide()
            cl.addWidget(self.dlc_lbl)

            bar = QHBoxLayout()
            self.status_lbl = QLabel("Scanning Workshop requirements...", objectName="StatusCyan")
            bar.addWidget(self.status_lbl, 1)

            self.btn_sel = QPushButton("+ Add Selected")
            self.btn_sel.setEnabled(False)
            self.btn_sel.clicked.connect(lambda: self._add_selected(include_main=False))
            bar.addWidget(self.btn_sel)

            self.btn_all = QPushButton("+ Add All + Main Addon", objectName="NeonBtn")
            self.btn_all.setEnabled(False)
            self.btn_all.clicked.connect(lambda: self._add_all(include_main=True))
            bar.addWidget(self.btn_all)

            btn_close = QPushButton("Close")
            btn_close.clicked.connect(self.close)
            bar.addWidget(btn_close)
            cl.addLayout(bar)
            root_l.addWidget(card)

            if req_data is not None and req_data.get("recursive"):
                self._populate(req_data)
            else:
                threading.Thread(target=self._worker, daemon=True).start()

        def closeEvent(self, event) -> None:
            self._alive = False
            super().closeEvent(event)

        def _worker(self) -> None:
            try:
                data = fetch_item_requirements(self.addon["id"], recursive=True)
                if self._alive:
                    self.sig.loaded.emit(data)
            except BaseException as e:  # noqa: BLE001
                if self._alive:
                    self.sig.error.emit(str(e))

        def _populate(self, data: dict) -> None:
            if not self._alive:
                return
            self.req_items = data.get("items", [])
            dlcs = data.get("dlcs", [])
            self.table.setRowCount(0)
            for it in self.req_items:
                r = self.table.rowCount()
                self.table.insertRow(r)
                pid = it["id"]
                in_q = pid in self.main_win.items
                it_id = QTableWidgetItem(pid)
                it_id.setData(Qt.ItemDataRole.UserRole, pid)
                self.table.setItem(r, 0, it_id)
                self.table.setItem(r, 1, QTableWidgetItem(it["title"]))
                it_d = QTableWidgetItem("Direct" if it.get("is_direct") else "Nested")
                it_d.setTextAlignment(Qt.AlignmentFlag.AlignCenter)
                self.table.setItem(r, 2, it_d)
                it_s = QTableWidgetItem(format_size(it["file_size"]))
                it_s.setTextAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
                self.table.setItem(r, 3, it_s)
                self.table.setItem(r, 4, QTableWidgetItem("✓ IN QUEUE" if in_q else "-"))
                self.table.setRowHeight(r, 32)

            if dlcs:
                self.dlc_lbl.setText("Required Game/DLC (manual in Steam): " + ", ".join(dlcs))
                self.dlc_lbl.show()
            if self.req_items:
                self.btn_all.setEnabled(True)
                self.btn_sel.setEnabled(True)
                note = " (partial due to Steam rate limit)" if data.get("rate_limited") else ""
                self.status_lbl.setText(f"Found {len(self.req_items)} Workshop requirement(s){note}.")
            else:
                self.status_lbl.setText("No Workshop addon requirements found.")

        def _sync_states(self) -> None:
            for r, it in enumerate(self.req_items):
                in_q = it["id"] in self.main_win.items
                self.table.item(r, 4).setText("✓ IN QUEUE" if in_q else "-")
            if self.main_win.browser_win is not None:
                self.main_win.browser_win.sync_queue_badges()

        def _queue_entries(self, entries: list[dict], include_main: bool) -> None:
            pids: list[str] = []
            titles: dict[str, str] = {}
            meta: dict[str, dict] = {}
            for it in entries:
                pid = it["id"]
                pids.append(pid)
                titles[pid] = it["title"]
                meta[pid] = {"file_size": it["file_size"], "time_updated": it["time_updated"]}
            if include_main:
                m_id = self.addon["id"]
                if m_id not in pids:
                    pids.append(m_id)
                titles[m_id] = self.addon["title"]
                meta[m_id] = {
                    "file_size": self.addon.get("file_size", 0),
                    "time_updated": self.addon.get("time_updated", 0),
                }
            added = self.main_win.add_resolved_items(pids, titles, meta)
            self._sync_states()
            self.status_lbl.setText(f"Queued {added} new item(s).")

        def _add_selected(self, include_main: bool) -> None:
            rows = {idx.row() for idx in self.table.selectionModel().selectedRows()}
            chosen = [self.req_items[r] for r in sorted(rows) if r < len(self.req_items)]
            if chosen:
                self._queue_entries(chosen, include_main=include_main)

        def _add_all(self, include_main: bool) -> None:
            self._queue_entries(self.req_items, include_main=include_main)

    # ------------------------------------------------------------------ #
    # Full In-App Steam Workshop Explorer Window
    # ------------------------------------------------------------------ #
    class WorkshopBrowserWindow(QDialog):
        SORT_MAP = {
            "Most Popular": "trend",
            "Most Subscribed": "totaluniquesubscribers",
            "Top Rated": "toprated",
            "Most Recent": "mostrecent",
            "Last Updated": "lastupdated",
            "Relevance (Text)": "textsearch",
        }
        DAYS_MAP = {
            "Today": 1,
            "1 Week": 7,
            "30 Days": 30,
            "3 Months": 90,
            "1 Year": 365,
            "All Time": -1,
        }
        TAGS = [
            "All Types", "Gamemode", "Map", "Weapon", "Vehicle",
            "NPC", "Entity", "Tool", "Effects", "Model", "ServerContent",
        ]
        STYLE_TAGS = [
            "All Tags", "Build", "Cartoon", "Comic", "Fun",
            "Movie", "Roleplay", "Scenic", "Realism", "Water",
        ]

        def __init__(self, main_win: "MainWindow") -> None:
            super().__init__(main_win)
            self.main_win = main_win
            self._alive = True
            self.cache: dict[tuple, dict] = {}
            self.thumb_cache: dict[str, QPixmap] = {}
            self.req_cache: dict[str, dict] = {}
            self.comments_cache: dict[tuple[str, int], dict] = {}
            self.changelog_cache: dict[str, list[dict]] = {}
            self.bookmarks: dict[str, dict] = self._load_bookmarks()

            self.current_items: list[dict] = []
            self.items_by_id: dict[str, dict] = {}
            self.current_page = 1
            self.max_page = 1
            self.request_id = 0
            self.thumb_req_id = 0
            self.bundle_req_id = 0
            self.comments_req_id = 0
            self.changelog_req_id = 0
            self.loading = False

            self.active_author_id = ""
            self.active_author_name = ""
            self.active_direct_ids: list[str] = []
            self.nav_history: list[dict] = []

            self.gallery_urls: list[str] = []
            self.gallery_idx = 0
            self.selected_item: dict | None = None
            self.desc_linked_ids: list[str] = []
            self.comments_start = 0
            self.comments_total = 0

            self.setWindowTitle("CYBER//BROWSE — Steam Workshop Explorer (App 4000)")
            self.resize(1280, 840)
            self.setMinimumSize(1000, 660)
            self.setStyleSheet(CYBER_QSS)
            apply_dark_titlebar(self)

            self.sig = _BrowserSignals(self)
            self.sig.results.connect(self._on_results)
            self.sig.error.connect(self._on_error)
            self.sig.thumb.connect(self._on_thumb)
            self.sig.thumb_fail.connect(self._on_thumb_fail)
            self.sig.bundle.connect(self._on_bundle)
            self.sig.bundle_fail.connect(self._on_bundle_fail)
            self.sig.comments_page.connect(self._on_comments_page)
            self.sig.changelog.connect(self._on_changelog)
            self.sig.cache_req.connect(self._on_cache_req)
            self.sig.reqs_queued.connect(self._on_reqs_queued)

            self._bundle_timer = QTimer(self)
            self._bundle_timer.setSingleShot(True)
            self._bundle_timer.timeout.connect(self._fire_bundle_fetch)
            self._pending_bundle_item: dict | None = None

            self._build_ui()
            self._sync_filter_states()
            self._fetch_page(1, push_history=False)

        def closeEvent(self, event) -> None:
            self._alive = False
            self._bundle_timer.stop()
            self.main_win.browser_win = None
            super().closeEvent(event)

        @staticmethod
        def _load_bookmarks() -> dict[str, dict]:
            raw = load_json(BOOKMARKS_FILE, {})
            return raw if isinstance(raw, dict) else {}

        def _save_bookmarks(self) -> None:
            save_json(BOOKMARKS_FILE, self.bookmarks)

        def _build_ui(self) -> None:
            root_l = QVBoxLayout(self)
            root_l.setContentsMargins(14, 14, 14, 14)
            root_l.setSpacing(10)

            # --- Top Search, Filters & Quick Discovery Bar ---
            c_top = QFrame(objectName="CyberCard")
            tl = QVBoxLayout(c_top)
            tl.setContentsMargins(16, 12, 16, 12)
            tl.setSpacing(8)

            row1 = QHBoxLayout()
            row1.setSpacing(8)
            self.btn_back = QPushButton("◀ Back")
            self.btn_back.setEnabled(False)
            self.btn_back.clicked.connect(self._on_back)
            row1.addWidget(self.btn_back)

            self.search_edit = QLineEdit()
            self.search_edit.setPlaceholderText("Search keywords OR paste any Steam Workshop URL / ID to open directly...")
            self.search_edit.returnPressed.connect(self._on_search_submit)
            row1.addWidget(self.search_edit, 1)

            self.btn_home = QPushButton("⌂ Home")
            self.btn_home.clicked.connect(self._on_home)
            row1.addWidget(self.btn_home)

            self.btn_bookmarks = QPushButton(f"★ Bookmarks ({len(self.bookmarks)})")
            self.btn_bookmarks.clicked.connect(self._on_show_bookmarks)
            row1.addWidget(self.btn_bookmarks)

            self.btn_search = QPushButton("◈ SEARCH", objectName="NeonBtn")
            add_neon_glow(self.btn_search, "#FF2A85", 18)
            self.btn_search.clicked.connect(self._on_search_submit)
            row1.addWidget(self.btn_search)
            tl.addLayout(row1)

            row2 = QHBoxLayout()
            row2.setSpacing(8)
            row2.addWidget(QLabel("Browse:", objectName="SubText"))
            self.type_combo = QComboBox()
            self.type_combo.addItems(["Workshop Home", "Addons", "Collections", "Author's Workshop", "Bookmarks"])
            self.type_combo.currentIndexChanged.connect(self._on_type_changed)
            row2.addWidget(self.type_combo)

            row2.addWidget(QLabel("Type:", objectName="SubText"))
            self.tag_combo = QComboBox()
            self.tag_combo.addItems(self.TAGS)
            self.tag_combo.currentIndexChanged.connect(lambda _i: self._fetch_page(1))
            row2.addWidget(self.tag_combo)

            row2.addWidget(QLabel("Tag:", objectName="SubText"))
            self.style_combo = QComboBox()
            self.style_combo.addItems(self.STYLE_TAGS)
            self.style_combo.currentIndexChanged.connect(lambda _i: self._fetch_page(1))
            row2.addWidget(self.style_combo)

            row2.addWidget(QLabel("Sort:", objectName="SubText"))
            self.sort_combo = QComboBox()
            self.sort_combo.addItems(list(self.SORT_MAP.keys()))
            self.sort_combo.currentIndexChanged.connect(self._on_sort_changed)
            row2.addWidget(self.sort_combo)

            row2.addWidget(QLabel("Window:", objectName="SubText"))
            self.days_combo = QComboBox()
            self.days_combo.addItems(list(self.DAYS_MAP.keys()))
            self.days_combo.setCurrentText("1 Week")
            self.days_combo.currentIndexChanged.connect(lambda _i: self._fetch_page(1))
            row2.addWidget(self.days_combo)
            row2.addStretch(1)

            self.spinner = CircularProgressRing(34)
            self.spinner.hide()
            row2.addWidget(self.spinner)
            tl.addLayout(row2)

            row3 = QHBoxLayout()
            row3.setSpacing(6)
            row3.addWidget(QLabel("Quick:", objectName="SubText"))
            quick_defs = [
                ("🔥 Popular", ("Addons", "All Types", "All Tags", "Most Popular", "1 Week")),
                ("⭐ Top Rated", ("Addons", "All Types", "All Tags", "Top Rated", "All Time")),
                ("🆕 Newest", ("Addons", "All Types", "All Tags", "Most Recent", "All Time")),
                ("🛠 Updated", ("Addons", "All Types", "All Tags", "Last Updated", "All Time")),
                ("🗺 Maps", ("Addons", "Map", "All Tags", "Most Popular", "30 Days")),
                ("🔫 Weapons", ("Addons", "Weapon", "All Tags", "Most Popular", "30 Days")),
                ("🚗 Vehicles", ("Addons", "Vehicle", "All Tags", "Most Popular", "30 Days")),
                ("👾 NPCs", ("Addons", "NPC", "All Tags", "Most Popular", "30 Days")),
                ("📦 Collections", ("Collections", "All Types", "All Tags", "Most Popular", "30 Days")),
            ]
            for label, preset in quick_defs:
                btn = QPushButton(label, objectName="ChipBtn")
                btn.clicked.connect(lambda _c=False, p=preset: self._apply_quick_preset(*p))
                row3.addWidget(btn)
            row3.addStretch(1)
            tl.addLayout(row3)
            root_l.addWidget(c_top)

            # --- Middle Split: Results Table (Left) + Full Workshop Item Page (Right) ---
            splitter = QSplitter(Qt.Orientation.Horizontal)

            c_res = QFrame(objectName="CyberCardCyan")
            rl = QVBoxLayout(c_res)
            rl.setContentsMargins(14, 12, 14, 12)
            rl.setSpacing(8)
            self.results_hdr = QLabel("RESULTS // DOUBLE-CLICK ADDON TO QUEUE OR COLLECTION TO INSPECT", objectName="CyanTag")
            rl.addWidget(self.results_hdr)

            self.table = QTableWidget(0, 6)
            self.table.setHorizontalHeaderLabels(["ID", "TITLE", "AUTHOR", "SIZE / ITEMS", "SUBS", "STATUS"])
            self.table.setSelectionBehavior(QAbstractItemView.SelectionBehavior.SelectRows)
            self.table.setSelectionMode(QAbstractItemView.SelectionMode.ExtendedSelection)
            self.table.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
            self.table.verticalHeader().setVisible(False)
            self.table.setAlternatingRowColors(True)
            self.table.setItemDelegateForColumn(5, PillStatusDelegate(self.table))
            h = self.table.horizontalHeader()
            h.setSectionResizeMode(0, QHeaderView.ResizeMode.Fixed)
            h.setSectionResizeMode(1, QHeaderView.ResizeMode.Stretch)
            h.setSectionResizeMode(2, QHeaderView.ResizeMode.Interactive)
            h.setSectionResizeMode(3, QHeaderView.ResizeMode.Fixed)
            h.setSectionResizeMode(4, QHeaderView.ResizeMode.Fixed)
            h.setSectionResizeMode(5, QHeaderView.ResizeMode.Fixed)
            self.table.setColumnWidth(0, 92)
            self.table.setColumnWidth(2, 115)
            self.table.setColumnWidth(3, 100)
            self.table.setColumnWidth(4, 78)
            self.table.setColumnWidth(5, 132)
            self.table.itemSelectionChanged.connect(self._on_select)
            self.table.doubleClicked.connect(self._on_double_click)
            self.table.setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
            self.table.customContextMenuRequested.connect(self._on_context_menu)
            rl.addWidget(self.table, 1)

            # Right Card: Full In-App Workshop Item View
            c_insp = QFrame(objectName="CyberCard")
            il = QVBoxLayout(c_insp)
            il.setContentsMargins(14, 12, 14, 12)
            il.setSpacing(7)

            insp_top = QHBoxLayout()
            insp_top.addWidget(QLabel("WORKSHOP ITEM PAGE", objectName="SectionTag"))
            insp_top.addStretch(1)
            self.btn_bookmark = QPushButton("☆ Save", objectName="ChipBtn")
            self.btn_bookmark.setEnabled(False)
            self.btn_bookmark.clicked.connect(self._on_toggle_bookmark)
            insp_top.addWidget(self.btn_bookmark)
            il.addLayout(insp_top)

            # Screenshot Carousel
            self.thumb_lbl = QLabel("Select an item to preview")
            self.thumb_lbl.setAlignment(Qt.AlignmentFlag.AlignCenter)
            self.thumb_lbl.setFixedHeight(160)
            self.thumb_lbl.setCursor(Qt.CursorShape.PointingHandCursor)
            self.thumb_lbl.setStyleSheet(
                "background-color: #0D0716; border: 1px solid #2A1949; border-radius: 14px; color: #7E68A1;"
            )
            self.thumb_lbl.mousePressEvent = lambda _e: self._on_zoom_screenshot()  # type: ignore[method-assign]
            il.addWidget(self.thumb_lbl)

            gal_bar = QHBoxLayout()
            gal_bar.setSpacing(6)
            self.btn_gal_prev = QPushButton("◀", objectName="ChipBtn")
            self.btn_gal_prev.setEnabled(False)
            self.btn_gal_prev.clicked.connect(lambda: self._step_gallery(-1))
            gal_bar.addWidget(self.btn_gal_prev)

            self.gal_lbl = QLabel("0 / 0", objectName="SubText")
            self.gal_lbl.setAlignment(Qt.AlignmentFlag.AlignCenter)
            gal_bar.addWidget(self.gal_lbl, 1)

            self.btn_gal_next = QPushButton("▶", objectName="ChipBtn")
            self.btn_gal_next.setEnabled(False)
            self.btn_gal_next.clicked.connect(lambda: self._step_gallery(1))
            gal_bar.addWidget(self.btn_gal_next)

            self.btn_gal_zoom = QPushButton("⤢ Zoom", objectName="ChipBtn")
            self.btn_gal_zoom.setEnabled(False)
            self.btn_gal_zoom.clicked.connect(self._on_zoom_screenshot)
            gal_bar.addWidget(self.btn_gal_zoom)
            il.addLayout(gal_bar)

            # Title + Clickable Author + Metadata
            self.insp_title = QLabel("Select an addon or collection")
            self.insp_title.setWordWrap(True)
            self.insp_title.setStyleSheet("color: #FF5CA8; font-size: 14px; font-weight: 700;")
            il.addWidget(self.insp_title)

            auth_row = QHBoxLayout()
            auth_row.setSpacing(6)
            self.btn_author = QPushButton("By: - ↗", objectName="ChipBtn")
            self.btn_author.setEnabled(False)
            self.btn_author.clicked.connect(self._on_browse_author)
            auth_row.addWidget(self.btn_author)
            self.insp_id_lbl = QLabel("ID: -", objectName="SubText")
            auth_row.addWidget(self.insp_id_lbl)
            auth_row.addStretch(1)
            il.addLayout(auth_row)

            self.insp_meta = QLabel("")
            self.insp_meta.setWordWrap(True)
            self.insp_meta.setStyleSheet("color: #00F0FF; font-family: 'Cascadia Mono', Consolas, monospace; font-size: 11px;")
            il.addWidget(self.insp_meta)

            # 4-Tab Pill Switcher (Overview | Requirements | Comments | Changelog)
            tabs = QHBoxLayout()
            tabs.setSpacing(5)
            self.insp_tabs: list[QPushButton] = []
            for idx, lbl in enumerate(("Overview", "Requirements", "Comments", "Changelog")):
                b = QPushButton(lbl, objectName="PillTab")
                b.setCheckable(True)
                b.setChecked(idx == 0)
                b.clicked.connect(lambda _c=False, i=idx: self._switch_insp_tab(i))
                tabs.addWidget(b)
                self.insp_tabs.append(b)
            il.addLayout(tabs)

            self.insp_stack = QStackedWidget()

            # Tab 0: Overview + Description Linked Addons
            tab_ov = QWidget()
            ov_l = QVBoxLayout(tab_ov)
            ov_l.setContentsMargins(0, 4, 0, 0)
            ov_l.setSpacing(6)
            self.desc_edit = QTextEdit()
            self.desc_edit.setReadOnly(True)
            ov_l.addWidget(self.desc_edit, 1)
            self.btn_desc_links = QPushButton("", objectName="LinkChipBtn")
            self.btn_desc_links.hide()
            self.btn_desc_links.clicked.connect(self._on_open_desc_links)
            ov_l.addWidget(self.btn_desc_links)
            self.insp_stack.addWidget(tab_ov)

            # Tab 1: Requirements
            tab_req = QWidget()
            rq_l = QVBoxLayout(tab_req)
            rq_l.setContentsMargins(0, 4, 0, 0)
            rq_l.setSpacing(6)
            self.req_status_lbl = QLabel("Select an addon to inspect requirements.", objectName="SubText")
            self.req_status_lbl.setWordWrap(True)
            rq_l.addWidget(self.req_status_lbl)
            self.req_text = QTextEdit()
            self.req_text.setReadOnly(True)
            rq_l.addWidget(self.req_text, 1)
            self.btn_insp_req = QPushButton("Pick / Inspect Nested Requirements...")
            self.btn_insp_req.setEnabled(False)
            self.btn_insp_req.clicked.connect(self._on_inspect_requirements)
            rq_l.addWidget(self.btn_insp_req)
            self.insp_stack.addWidget(tab_req)

            # Tab 2: Comments
            tab_cmt = QWidget()
            cm_l = QVBoxLayout(tab_cmt)
            cm_l.setContentsMargins(0, 4, 0, 0)
            cm_l.setSpacing(6)
            self.comments_edit = QTextEdit()
            self.comments_edit.setReadOnly(True)
            cm_l.addWidget(self.comments_edit, 1)
            cm_nav = QHBoxLayout()
            self.btn_cmt_newer = QPushButton("◀ Newer", objectName="ChipBtn")
            self.btn_cmt_newer.setEnabled(False)
            self.btn_cmt_newer.clicked.connect(lambda: self._load_comments_page(-15))
            cm_nav.addWidget(self.btn_cmt_newer)
            self.cmt_info_lbl = QLabel("", objectName="SubText")
            self.cmt_info_lbl.setAlignment(Qt.AlignmentFlag.AlignCenter)
            cm_nav.addWidget(self.cmt_info_lbl, 1)
            self.btn_cmt_older = QPushButton("Older ▶", objectName="ChipBtn")
            self.btn_cmt_older.setEnabled(False)
            self.btn_cmt_older.clicked.connect(lambda: self._load_comments_page(15))
            cm_nav.addWidget(self.btn_cmt_older)
            cm_l.addLayout(cm_nav)
            self.insp_stack.addWidget(tab_cmt)

            # Tab 3: Changelog
            tab_chg = QWidget()
            ch_l = QVBoxLayout(tab_chg)
            ch_l.setContentsMargins(0, 4, 0, 0)
            self.changelog_edit = QTextEdit()
            self.changelog_edit.setReadOnly(True)
            ch_l.addWidget(self.changelog_edit, 1)
            self.insp_stack.addWidget(tab_chg)

            il.addWidget(self.insp_stack, 1)

            # Action Buttons
            self.btn_add_sel = QPushButton("+ Add Selected to Queue", objectName="NeonBtn")
            self.btn_add_sel.setEnabled(False)
            self.btn_add_sel.clicked.connect(self._on_add_selected)
            il.addWidget(self.btn_add_sel)

            act_row = QHBoxLayout()
            act_row.setSpacing(6)
            self.btn_add_req = QPushButton("+ Add + Requirements")
            self.btn_add_req.setEnabled(False)
            self.btn_add_req.clicked.connect(self._on_add_with_requirements)
            act_row.addWidget(self.btn_add_req, 1)

            self.btn_insp_col = QPushButton("Inspect Collection...")
            self.btn_insp_col.setEnabled(False)
            self.btn_insp_col.clicked.connect(self._on_inspect_collection)
            act_row.addWidget(self.btn_insp_col, 1)
            il.addLayout(act_row)

            splitter.addWidget(c_res)
            splitter.addWidget(c_insp)
            splitter.setStretchFactor(0, 3)
            splitter.setStretchFactor(1, 2)
            root_l.addWidget(splitter, 1)

            # --- Bottom Pagination Bar ---
            bot = QHBoxLayout()
            bot.setSpacing(8)
            self.btn_prev = QPushButton("< Prev")
            self.btn_prev.setEnabled(False)
            self.btn_prev.clicked.connect(self._on_prev)
            bot.addWidget(self.btn_prev)

            bot.addWidget(QLabel("Page", objectName="SubText"))
            self.page_edit = QLineEdit("1")
            self.page_edit.setFixedWidth(54)
            self.page_edit.setAlignment(Qt.AlignmentFlag.AlignCenter)
            self.page_edit.returnPressed.connect(self._on_jump_page)
            bot.addWidget(self.page_edit)

            self.page_info_lbl = QLabel("/ 1", objectName="SubText")
            bot.addWidget(self.page_info_lbl)

            self.btn_go = QPushButton("Go")
            self.btn_go.clicked.connect(self._on_jump_page)
            bot.addWidget(self.btn_go)

            self.btn_next = QPushButton("Next >")
            self.btn_next.setEnabled(False)
            self.btn_next.clicked.connect(self._on_next)
            bot.addWidget(self.btn_next)

            self.status_lbl = QLabel("Loading Garry's Mod Workshop Home...", objectName="StatusCyan")
            bot.addWidget(self.status_lbl, 1)

            btn_close = QPushButton("Close")
            btn_close.clicked.connect(self.close)
            bot.addWidget(btn_close)
            root_l.addLayout(bot)

        # ------------------------------------------------------------ Navigation & Presets
        def _snapshot_state(self) -> dict:
            return {
                "mode": self.type_combo.currentText(),
                "query": self.search_edit.text().strip(),
                "tag": self.tag_combo.currentText(),
                "style": self.style_combo.currentText(),
                "sort": self.sort_combo.currentText(),
                "days": self.days_combo.currentText(),
                "page": self.current_page,
                "author_id": self.active_author_id,
                "author_name": self.active_author_name,
                "direct_ids": list(self.active_direct_ids),
            }

        def _push_history(self) -> None:
            snap = self._snapshot_state()
            if not self.nav_history or self.nav_history[-1] != snap:
                self.nav_history.append(snap)
                if len(self.nav_history) > 30:
                    self.nav_history.pop(0)
            self.btn_back.setEnabled(bool(self.nav_history))

        def _on_back(self) -> None:
            if not self.nav_history or self.loading:
                return
            snap = self.nav_history.pop()
            self.btn_back.setEnabled(bool(self.nav_history))
            for w in (self.type_combo, self.tag_combo, self.style_combo, self.sort_combo, self.days_combo):
                w.blockSignals(True)
            self.type_combo.setCurrentText(snap["mode"])
            self.tag_combo.setCurrentText(snap["tag"])
            self.style_combo.setCurrentText(snap["style"])
            self.sort_combo.setCurrentText(snap["sort"])
            self.days_combo.setCurrentText(snap["days"])
            for w in (self.type_combo, self.tag_combo, self.style_combo, self.sort_combo, self.days_combo):
                w.blockSignals(False)
            self.search_edit.setText(snap["query"])
            self.active_author_id = snap["author_id"]
            self.active_author_name = snap["author_name"]
            self.active_direct_ids = list(snap["direct_ids"])
            self._sync_filter_states()
            self._fetch_page(snap["page"], push_history=False)

        def _apply_quick_preset(self, mode: str, tag: str, style: str, sort: str, days: str) -> None:
            self._push_history()
            self.search_edit.clear()
            self.active_direct_ids = []
            for w in (self.type_combo, self.tag_combo, self.style_combo, self.sort_combo, self.days_combo):
                w.blockSignals(True)
            self.type_combo.setCurrentText(mode)
            self.tag_combo.setCurrentText(tag)
            self.style_combo.setCurrentText(style)
            self.sort_combo.setCurrentText(sort)
            self.days_combo.setCurrentText(days)
            for w in (self.type_combo, self.tag_combo, self.style_combo, self.sort_combo, self.days_combo):
                w.blockSignals(False)
            self._sync_filter_states()
            self._fetch_page(1, push_history=False)

        def _sync_filter_states(self) -> None:
            mode = self.type_combo.currentText()
            if mode in ("Workshop Home", "Author's Workshop", "Bookmarks"):
                self.tag_combo.setEnabled(False)
                self.style_combo.setEnabled(False)
                self.sort_combo.setEnabled(False)
                self.days_combo.setEnabled(False)
            else:
                is_col = (mode == "Collections")
                self.tag_combo.setEnabled(not is_col)
                self.style_combo.setEnabled(not is_col)
                self.sort_combo.setEnabled(True)
                sort_key = self.SORT_MAP.get(self.sort_combo.currentText(), "trend")
                self.days_combo.setEnabled(sort_key in ("trend", "toprated", "totaluniquesubscribers"))

        def _on_home(self) -> None:
            self._push_history()
            self.search_edit.clear()
            self.active_direct_ids = []
            self.type_combo.blockSignals(True)
            self.type_combo.setCurrentText("Workshop Home")
            self.type_combo.blockSignals(False)
            self._sync_filter_states()
            self._fetch_page(1, push_history=False)

        def _on_show_bookmarks(self) -> None:
            self._push_history()
            self.type_combo.blockSignals(True)
            self.type_combo.setCurrentText("Bookmarks")
            self.type_combo.blockSignals(False)
            self._sync_filter_states()
            self._fetch_page(1, push_history=False)

        def _on_type_changed(self) -> None:
            mode = self.type_combo.currentText()
            if mode == "Workshop Home":
                self.search_edit.clear()
                self.active_direct_ids = []
            elif mode in ("Addons", "Collections"):
                self.active_direct_ids = []
                if (
                    self.search_edit.text().strip()
                    and self.sort_combo.currentText() == "Most Popular"
                    and self.days_combo.currentText() == "1 Week"
                ):
                    self.sort_combo.blockSignals(True)
                    self.sort_combo.setCurrentText("Relevance (Text)")
                    self.sort_combo.blockSignals(False)
            self._sync_filter_states()
            self._fetch_page(1)

        def _on_sort_changed(self) -> None:
            self._sync_filter_states()
            self._fetch_page(1)

        def _on_search_submit(self) -> None:
            q_text = self.search_edit.text().strip()
            ids, bad = parse_ids(q_text)
            # If the user pasted Steam Workshop URL(s) or >=5-digit IDs, open them directly!
            if ids and not bad and all(len(i) >= 5 for i in ids):
                self._push_history()
                self.active_direct_ids = ids
                self._fetch_page(1, push_history=False)
                return

            self.active_direct_ids = []
            if q_text:
                if self.type_combo.currentText() in ("Workshop Home", "Author's Workshop", "Bookmarks"):
                    self.type_combo.blockSignals(True)
                    self.type_combo.setCurrentText("Addons")
                    self.type_combo.blockSignals(False)
                if self.sort_combo.currentText() == "Most Popular" and self.days_combo.currentText() == "1 Week":
                    self.sort_combo.blockSignals(True)
                    self.sort_combo.setCurrentText("Relevance (Text)")
                    self.sort_combo.blockSignals(False)
            elif self.type_combo.currentText() != "Workshop Home" and self.sort_combo.currentText() == "Relevance (Text)":
                self.sort_combo.blockSignals(True)
                self.sort_combo.setCurrentText("Most Popular")
                self.sort_combo.blockSignals(False)
            self._sync_filter_states()
            self._fetch_page(1)

        def _on_prev(self) -> None:
            if self.current_page > 1:
                self._fetch_page(self.current_page - 1, push_history=False)

        def _on_next(self) -> None:
            if self.current_page < self.max_page:
                self._fetch_page(self.current_page + 1, push_history=False)

        def _on_jump_page(self) -> None:
            if self.loading:
                return
            try:
                target = int(self.page_edit.text().strip())
            except ValueError:
                self.page_edit.setText(str(self.current_page))
                return
            self._fetch_page(max(1, min(self.max_page, target)), push_history=False)

        def _on_browse_author(self) -> None:
            if not self.selected_item:
                return
            cid = self.selected_item.get("creator_id", "")
            cname = self.selected_item.get("author", "") or cid
            if not cid or not cid.isdigit():
                QMessageBox.information(self, "Author unavailable", "Steam did not expose a creator SteamID for this item.")
                return
            self._push_history()
            self.active_author_id = cid
            self.active_author_name = cname
            self.active_direct_ids = []
            self.type_combo.blockSignals(True)
            self.type_combo.setCurrentText("Author's Workshop")
            self.type_combo.blockSignals(False)
            self._sync_filter_states()
            self._fetch_page(1, push_history=False)

        def _fetch_page(self, page: int, push_history: bool = False) -> None:
            if push_history and self.current_items:
                self._push_history()

            mode = self.type_combo.currentText()
            query = self.search_edit.text().strip()
            page = max(1, page)

            if self.active_direct_ids:
                key = ("DIRECT", tuple(self.active_direct_ids))
            elif mode == "Bookmarks":
                items = list(self.bookmarks.values())
                self._render_results({"items": items, "page": 1, "max_page": 1, "total_entries": len(items)}, header_label="BOOKMARKS // SAVED ITEMS")
                return
            elif mode == "Author's Workshop":
                if not self.active_author_id:
                    self._render_results({"items": [], "page": 1, "max_page": 1, "total_entries": 0})
                    return
                key = ("AUTHOR", self.active_author_id, page)
            elif mode == "Workshop Home":
                key = ("HOME", page)
            else:
                section = "collections" if mode == "Collections" else "readytouseitems"
                sort = self.SORT_MAP.get(self.sort_combo.currentText(), "trend")
                days = self.DAYS_MAP.get(self.days_combo.currentText(), 7)
                t_raw = self.tag_combo.currentText()
                s_raw = self.style_combo.currentText()
                tag = "" if (t_raw == "All Types" or section == "collections") else t_raw
                style_tag = "" if (s_raw == "All Tags" or section == "collections") else s_raw
                key = (query, section, sort, days, tag, style_tag, page)

            self.request_id += 1
            req_id = self.request_id

            if key in self.cache and key[0] != "DIRECT":
                self._render_results(self.cache[key])
                return

            self.loading = True
            self.spinner.show()
            self.spinner.set_indeterminate(True)
            for b in (self.btn_search, self.btn_home, self.btn_bookmarks, self.btn_prev, self.btn_next, self.btn_go):
                b.setEnabled(False)
            self.status_lbl.setStyleSheet("color: #00F0FF;")
            if self.active_direct_ids:
                self.status_lbl.setText(f"FETCHING // Opening {len(self.active_direct_ids)} Workshop link(s)...")
            elif mode == "Author's Workshop":
                self.status_lbl.setText(f"FETCHING // Loading workshop for {self.active_author_name} (page {page})...")
            elif mode == "Workshop Home" and page == 1:
                self.status_lbl.setText("FETCHING // Loading Steam Workshop Home...")
            elif mode == "Workshop Home":
                self.status_lbl.setText(f"FETCHING // Loading Popular Workshop (page {page})...")
            else:
                self.status_lbl.setText(f"FETCHING // Loading {mode.lower()} (page {page})...")

            def worker() -> None:
                try:
                    if self.active_direct_ids:
                        data = lookup_direct_items_for_browser(self.active_direct_ids)
                    elif mode == "Author's Workshop":
                        data = browse_author_workshop(self.active_author_id, page=page)
                    elif mode == "Workshop Home":
                        data = browse_workshop_home(page=page)
                    else:
                        data = browse_workshop(
                            query=query,
                            section=section,
                            sort=sort,
                            days=days,
                            tag=tag,
                            style_tag=style_tag,
                            page=page,
                        )
                    if self._alive:
                        self.sig.results.emit(req_id, key, data)
                except BaseException as e:  # noqa: BLE001
                    if self._alive:
                        self.sig.error.emit(req_id, str(e))

            threading.Thread(target=worker, daemon=True).start()

        def _on_results(self, req_id: int, key, data: dict) -> None:
            if not self._alive:
                return
            self.cache[key] = data
            if req_id == self.request_id:
                self._render_results(data)

        def _on_error(self, req_id: int, msg: str) -> None:
            if not self._alive or req_id != self.request_id:
                return
            self.loading = False
            self.spinner.set_indeterminate(False)
            self.spinner.hide()
            self.btn_search.setEnabled(True)
            self.btn_home.setEnabled(True)
            self.btn_bookmarks.setEnabled(True)
            self.btn_go.setEnabled(True)
            self.btn_prev.setEnabled(self.current_page > 1)
            self.btn_next.setEnabled(self.current_page < self.max_page)
            self.status_lbl.setStyleSheet("color: #FF3B6B;")
            self.status_lbl.setText(f"ERROR // {msg}")
            self.main_win._append_log(f"[BROWSE ERROR] {msg}\n")

        def _item_badge_text(self, it: dict) -> str:
            pid = it["id"]
            if it["is_collection"]:
                return "COLLECTION"
            if pid in self.main_win.items:
                return "✓ IN QUEUE"
            addons_dir = self.main_win.addons_edit.text().strip()
            if addons_dir:
                manifest_all = load_json(MANIFEST_FILE, {})
                manifest = manifest_all.get(str(Path(addons_dir).expanduser().resolve()), {})
                entry = manifest.get(pid)
                folder = manifest_folder(entry)
                if folder and (Path(addons_dir).expanduser() / folder).is_dir():
                    local_upd = manifest_updated(entry)
                    remote_upd = it.get("time_updated", 0)
                    if local_upd > 0 and remote_upd > local_upd:
                        return "↑ UPDATE AVAIL"
                    return "✓ INSTALLED"
            return "-"

        def _render_results(self, data: dict, header_label: str = "") -> None:
            self.loading = False
            self.spinner.set_indeterminate(False)
            self.spinner.hide()
            self.btn_search.setEnabled(True)
            self.btn_home.setEnabled(True)
            self.btn_bookmarks.setEnabled(True)
            self.btn_go.setEnabled(True)

            if header_label:
                self.results_hdr.setText(header_label)
            elif self.active_direct_ids:
                self.results_hdr.setText("DIRECT LINK LOOKUP // SELECT ITEM TO INSPECT OR ADD")
            elif self.type_combo.currentText() == "Author's Workshop":
                self.results_hdr.setText(f"CREATOR WORKSHOP // {self.active_author_name}")
            else:
                self.results_hdr.setText("RESULTS // DOUBLE-CLICK ADDON TO QUEUE OR COLLECTION TO INSPECT")

            self.table.setRowCount(0)
            self.current_items = list(data["items"])
            self.items_by_id = {it["id"]: it for it in self.current_items}
            self.current_page = data["page"]
            self.max_page = data["max_page"]
            total = data["total_entries"]

            for it in self.current_items:
                r = self.table.rowCount()
                self.table.insertRow(r)
                pid = it["id"]
                if it["is_collection"]:
                    sz_str = f"{it['col_items_count']} items" if it["col_items_count"] else "Collection"
                else:
                    sz_str = format_size(it["file_size"])
                state_str = self._item_badge_text(it)
                subs_str = f"{it['subscriptions']:,}" if it["subscriptions"] else "-"

                it_id = QTableWidgetItem(pid)
                it_id.setData(Qt.ItemDataRole.UserRole, pid)
                self.table.setItem(r, 0, it_id)
                self.table.setItem(r, 1, QTableWidgetItem(it["title"]))
                self.table.setItem(r, 2, QTableWidgetItem(it["author"] or "-"))

                it_sz = QTableWidgetItem(sz_str)
                it_sz.setTextAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
                self.table.setItem(r, 3, it_sz)

                it_sub = QTableWidgetItem(subs_str)
                it_sub.setTextAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
                self.table.setItem(r, 4, it_sub)

                self.table.setItem(r, 5, QTableWidgetItem(state_str))
                self.table.setRowHeight(r, 32)

            self.page_edit.setText(str(self.current_page))
            if self.type_combo.currentText() == "Workshop Home" and self.current_page == 1 and not self.active_direct_ids:
                self.page_info_lbl.setText(f"/ {self.max_page} (Home)")
            else:
                self.page_info_lbl.setText(f"/ {self.max_page} ({total:,} matches)")

            self.btn_prev.setEnabled(self.current_page > 1)
            self.btn_next.setEnabled(self.current_page < self.max_page)
            self.status_lbl.setStyleSheet("color: #00F0FF;")
            if self.current_items:
                self.status_lbl.setText(f"LOADED {len(self.current_items)} result(s) (page {self.current_page}).")
                if self.active_direct_ids:
                    self.table.selectRow(0)
            else:
                self.status_lbl.setText("No matching items found (try 'Relevance (Text)' or 'All Time').")
                for b in (self.btn_add_sel, self.btn_add_req, self.btn_insp_req, self.btn_insp_col, self.btn_bookmark):
                    b.setEnabled(False)

        def sync_queue_badges(self) -> None:
            for r in range(self.table.rowCount()):
                pid = self.table.item(r, 0).data(Qt.ItemDataRole.UserRole)
                it = self.items_by_id.get(pid)
                if it:
                    self.table.item(r, 5).setText(self._item_badge_text(it))

        def _selected_items(self) -> list[dict]:
            rows = sorted({idx.row() for idx in self.table.selectionModel().selectedRows()})
            out = []
            for r in rows:
                pid = self.table.item(r, 0).data(Qt.ItemDataRole.UserRole)
                if pid in self.items_by_id:
                    out.append(self.items_by_id[pid])
            return out

        # ------------------------------------------------------------ Inspector & Tabs
        def _switch_insp_tab(self, idx: int) -> None:
            self.insp_stack.setCurrentIndex(idx)
            for i, b in enumerate(self.insp_tabs):
                b.setChecked(i == idx)
            if not self.selected_item:
                return
            pid = self.selected_item["id"]
            if idx == 2:
                self._ensure_comments_loaded(pid)
            elif idx == 3:
                self._ensure_changelog_loaded(pid)

        def _on_select(self) -> None:
            self._bundle_timer.stop()
            sel = self._selected_items()
            if not sel:
                self.selected_item = None
                for b in (
                    self.btn_add_sel, self.btn_add_req, self.btn_insp_req,
                    self.btn_insp_col, self.btn_bookmark, self.btn_author,
                    self.btn_gal_prev, self.btn_gal_next, self.btn_gal_zoom,
                ):
                    b.setEnabled(False)
                self.btn_desc_links.hide()
                return

            self.btn_add_sel.setEnabled(True)
            first = sel[0]
            self.selected_item = first
            any_addon = any(not it["is_collection"] for it in sel)
            self.btn_add_req.setEnabled(any_addon)
            self.btn_insp_col.setEnabled(len(sel) == 1 and first["is_collection"])

            # Bookmark button state
            self.btn_bookmark.setEnabled(True)
            is_bm = first["id"] in self.bookmarks
            self.btn_bookmark.setText("★ Saved" if is_bm else "☆ Save")

            # Title, author & rich metadata
            self.insp_title.setText(first["title"])
            self.insp_id_lbl.setText(f"ID: {first['id']}")
            auth_name = first.get("author") or "-"
            self.btn_author.setText(f"By: {auth_name} ↗")
            self.btn_author.setEnabled(bool(first.get("creator_id") and str(first.get("creator_id")).isdigit()))

            kind_lbl = "Collection" if first["is_collection"] else f"Size: {format_size(first.get('file_size', 0))}"
            subs_lbl = f"Subs: {first['subscriptions']:,}" if first.get("subscriptions") else "Subs: -"
            favs_lbl = f"Favs: {first['favorited']:,}" if first.get("favorited") else ""
            upd_lbl = f"Upd: {format_timestamp(first.get('time_updated', 0))}" if first.get("time_updated") else ""
            tags_lbl = ", ".join(first.get("tags") or [])
            line1 = "  |  ".join(x for x in (kind_lbl, subs_lbl, favs_lbl, upd_lbl) if x)
            line2 = f"\nTags: {tags_lbl}" if tags_lbl else ""
            self.insp_meta.setText(line1 + line2)

            # Description & embedded Workshop links
            desc = first.get("description") or "(No description available from API.)"
            self.desc_edit.setPlainText(desc)
            linked_ids, _ = parse_ids(desc)
            self.desc_linked_ids = [i for i in dedupe(linked_ids) if i != first["id"] and len(i) >= 5]
            if self.desc_linked_ids:
                self.btn_desc_links.setText(f"◈ Open {len(self.desc_linked_ids)} Linked Workshop Item(s) from Description")
                self.btn_desc_links.show()
            else:
                self.btn_desc_links.hide()

            # Reset gallery to preview_url until full bundle loads
            self.gallery_urls = [first["preview_url"]] if first.get("preview_url") else []
            self.gallery_idx = 0
            self._update_gallery_display()

            # Reset/populate sub-tabs
            if first["is_collection"]:
                self.btn_insp_req.setEnabled(False)
                self.req_status_lbl.setText("Collections are expanded into individual addons when added or inspected.")
                self.req_text.clear()
                self.insp_tabs[1].setText("Requirements")
            else:
                self.btn_insp_req.setEnabled(True)
                self._schedule_bundle_fetch(first)

            if self.insp_stack.currentIndex() == 2:
                self._ensure_comments_loaded(first["id"])
            elif self.insp_stack.currentIndex() == 3:
                self._ensure_changelog_loaded(first["id"])

        def _on_toggle_bookmark(self) -> None:
            if not self.selected_item:
                return
            it = self.selected_item
            pid = it["id"]
            if pid in self.bookmarks:
                self.bookmarks.pop(pid, None)
                self.btn_bookmark.setText("☆ Save")
            else:
                self.bookmarks[pid] = {
                    "id": pid,
                    "title": it["title"],
                    "author": it.get("author", ""),
                    "creator_id": it.get("creator_id", ""),
                    "preview_url": it.get("preview_url", ""),
                    "is_collection": it.get("is_collection", False),
                    "col_items_count": it.get("col_items_count", 0),
                    "file_size": it.get("file_size", 0),
                    "subscriptions": it.get("subscriptions", 0),
                    "favorited": it.get("favorited", 0),
                    "time_updated": it.get("time_updated", 0),
                    "tags": it.get("tags", []),
                    "description": it.get("description", ""),
                }
                self.btn_bookmark.setText("★ Saved")
            self._save_bookmarks()
            self.btn_bookmarks.setText(f"★ Bookmarks ({len(self.bookmarks)})")
            if self.type_combo.currentText() == "Bookmarks":
                items = list(self.bookmarks.values())
                self._render_results({"items": items, "page": 1, "max_page": 1, "total_entries": len(items)}, header_label="BOOKMARKS // SAVED ITEMS")

        def _on_open_desc_links(self) -> None:
            if not self.desc_linked_ids:
                return
            self._push_history()
            self.active_direct_ids = list(self.desc_linked_ids)
            self._fetch_page(1, push_history=False)

        # ------------------------------------------------------------ Gallery Carousel
        def _step_gallery(self, delta: int) -> None:
            if not self.gallery_urls:
                return
            self.gallery_idx = (self.gallery_idx + delta) % len(self.gallery_urls)
            self._update_gallery_display()

        def _update_gallery_display(self) -> None:
            total = len(self.gallery_urls)
            self.btn_gal_prev.setEnabled(total > 1)
            self.btn_gal_next.setEnabled(total > 1)
            self.btn_gal_zoom.setEnabled(total > 0)
            if total == 0:
                self.gal_lbl.setText("0 / 0")
                self.thumb_lbl.setPixmap(QPixmap())
                self.thumb_lbl.setText("(No screenshots)")
                return
            self.gal_lbl.setText(f"{self.gallery_idx + 1} / {total}")
            self._load_thumb(self.gallery_urls[self.gallery_idx])

        def _on_zoom_screenshot(self) -> None:
            if self.gallery_urls:
                ScreenshotLightbox(self, self.gallery_urls, self.gallery_idx).show()

        def _load_thumb(self, url: str) -> None:
            if url in self.thumb_cache:
                self.thumb_lbl.setText("")
                self.thumb_lbl.setPixmap(self.thumb_cache[url])
                return

            self.thumb_req_id += 1
            t_id = self.thumb_req_id
            self.thumb_lbl.setPixmap(QPixmap())
            self.thumb_lbl.setText("Loading preview...")

            def worker() -> None:
                try:
                    req = urllib.request.Request(url, headers=BROWSER_HEADERS)
                    with urllib.request.urlopen(req, timeout=10) as resp:
                        raw = resp.read()
                    if self._alive:
                        self.sig.thumb.emit(t_id, url, raw)
                except Exception:
                    if self._alive:
                        self.sig.thumb_fail.emit(t_id)

            threading.Thread(target=worker, daemon=True).start()

        def _on_thumb(self, t_id: int, url: str, raw: bytes) -> None:
            if not self._alive:
                return
            src = QPixmap()
            if not src.loadFromData(raw):
                if t_id == self.thumb_req_id:
                    self.thumb_lbl.setText("(Preview unavailable)")
                return
            scaled = src.scaled(340, 152, Qt.AspectRatioMode.KeepAspectRatio, Qt.TransformationMode.SmoothTransformation)
            rounded = QPixmap(scaled.size())
            rounded.fill(Qt.GlobalColor.transparent)
            p = QPainter(rounded)
            p.setRenderHint(QPainter.RenderHint.Antialiasing)
            path = QPainterPath()
            path.addRoundedRect(QRectF(0, 0, scaled.width(), scaled.height()), 12, 12)
            p.setClipPath(path)
            p.drawPixmap(0, 0, scaled)
            p.end()

            if len(self.thumb_cache) > 120:
                self.thumb_cache.clear()
            self.thumb_cache[url] = rounded
            if t_id == self.thumb_req_id:
                self.thumb_lbl.setText("")
                self.thumb_lbl.setPixmap(rounded)

        def _on_thumb_fail(self, t_id: int) -> None:
            if self._alive and t_id == self.thumb_req_id:
                self.thumb_lbl.setPixmap(QPixmap())
                self.thumb_lbl.setText("(Preview unavailable)")

        # ------------------------------------------------------------ Bundle (Screenshots, Direct Reqs, Initial Comments)
        def _schedule_bundle_fetch(self, item: dict) -> None:
            pid = item["id"]
            if pid in _ITEM_BUNDLE_CACHE:
                self._apply_bundle(pid, _ITEM_BUNDLE_CACHE[pid])
                return
            cool = steam_cooldown_remaining()
            if cool > 0:
                self.req_status_lbl.setText(f"Steam cooldown (~{cool}s) — click Requirements modal or wait.")
                self.insp_tabs[1].setText("Requirements")
                return
            self._pending_bundle_item = item
            self.req_status_lbl.setText("Checking requirements & screenshots...")
            self.insp_tabs[1].setText("Requirements (...)")
            self._bundle_timer.start(650)

        def _fire_bundle_fetch(self) -> None:
            item = self._pending_bundle_item
            if not item or not self._alive:
                return
            pid = item["id"]
            if pid in _ITEM_BUNDLE_CACHE:
                self._apply_bundle(pid, _ITEM_BUNDLE_CACHE[pid])
                return
            self.bundle_req_id += 1
            r_id = self.bundle_req_id
            prev = item.get("preview_url", "")

            def worker() -> None:
                try:
                    data = fetch_item_inspector_bundle(pid, fallback_preview=prev)
                    if self._alive:
                        self.sig.bundle.emit(r_id, pid, data)
                except ApiError as e:
                    if self._alive:
                        self.sig.bundle_fail.emit(r_id, pid, str(e))
                except Exception:
                    if self._alive:
                        self.sig.bundle_fail.emit(r_id, pid, "Could not fetch page details")

            threading.Thread(target=worker, daemon=True).start()

        def _on_bundle(self, r_id: int, pid: str, bundle: dict) -> None:
            if not self._alive or r_id != self.bundle_req_id:
                return
            if not self.selected_item or self.selected_item["id"] != pid:
                return
            self._apply_bundle(pid, bundle)

        def _on_bundle_fail(self, r_id: int, _pid: str, err_msg: str) -> None:
            if self._alive and r_id == self.bundle_req_id:
                self.req_status_lbl.setText(err_msg)
                self.insp_tabs[1].setText("Requirements")

        def _apply_bundle(self, pid: str, bundle: dict) -> None:
            req_data = bundle.get("req_data", {})
            if pid not in self.req_cache:
                self.req_cache[pid] = req_data

            # Update author if HTML gave display name
            if self.selected_item and self.selected_item["id"] == pid:
                if bundle.get("author_name") and not self.selected_item.get("author"):
                    self.selected_item["author"] = bundle["author_name"]
                    self.btn_author.setText(f"By: {bundle['author_name']} ↗")
                if bundle.get("creator_id") and not self.selected_item.get("creator_id"):
                    self.selected_item["creator_id"] = bundle["creator_id"]
                    self.btn_author.setEnabled(True)

            # Update screenshots gallery
            shots = bundle.get("screenshots", [])
            if shots:
                self.gallery_urls = list(shots)
                self.gallery_idx = 0
                self._update_gallery_display()

            # Update Requirements tab
            items = req_data.get("items", [])
            dlcs = req_data.get("dlcs", [])
            self.insp_tabs[1].setText(f"Requirements ({len(items)})")
            if not items and not dlcs:
                self.req_status_lbl.setText("No required addons or DLC listed on Steam.")
                self.req_text.setPlainText("")
            else:
                lines = []
                for req_it in items:
                    in_q = " [IN QUEUE]" if req_it["id"] in self.main_win.items else ""
                    lines.append(f"• {req_it['title']}  (ID {req_it['id']}, {format_size(req_it['file_size'])}){in_q}")
                if dlcs:
                    lines.append("\nRequired Game / DLC (manual in Steam):")
                    for d in dlcs:
                        lines.append(f"  ! {d}")
                self.req_status_lbl.setText(f"{len(items)} direct requirement(s) found (click '+ Add + Requirements' to include nested).")
                self.req_text.setPlainText("\n".join(lines))

            # Pre-populate page 0 of comments cache
            if (pid, 0) not in self.comments_cache and bundle.get("comments"):
                self.comments_cache[(pid, 0)] = {
                    "comments": bundle["comments"],
                    "total": bundle["total_comments"],
                    "start": 0,
                }
            if self.insp_stack.currentIndex() == 2:
                self._ensure_comments_loaded(pid)

        # ------------------------------------------------------------ Comments & Changelog Tabs
        def _ensure_comments_loaded(self, pid: str) -> None:
            self.comments_start = 0
            self._load_comments_page(0, absolute=True)

        def _load_comments_page(self, delta_or_pos: int, absolute: bool = False) -> None:
            if not self.selected_item:
                return
            pid = self.selected_item["id"]
            start = delta_or_pos if absolute else max(0, self.comments_start + delta_or_pos)
            self.comments_start = start

            if (pid, start) in self.comments_cache:
                self._render_comments(self.comments_cache[(pid, start)])
                return

            self.comments_req_id += 1
            c_id = self.comments_req_id
            creator_id = self.selected_item.get("creator_id", "")
            self.comments_edit.setPlainText("Loading comments...")
            self.btn_cmt_newer.setEnabled(False)
            self.btn_cmt_older.setEnabled(False)

            def worker() -> None:
                try:
                    data = fetch_item_comments(pid, creator_id, start=start, count=15)
                    if self._alive:
                        self.sig.comments_page.emit(c_id, pid, data)
                except Exception as e:
                    if self._alive:
                        self.sig.comments_page.emit(c_id, pid, {"error": str(e)})

            threading.Thread(target=worker, daemon=True).start()

        def _on_comments_page(self, c_id: int, pid: str, data: dict) -> None:
            if not self._alive or c_id != self.comments_req_id:
                return
            if not self.selected_item or self.selected_item["id"] != pid:
                return
            if "error" in data:
                self.comments_edit.setPlainText(f"Could not load comments: {data['error']}")
                return
            self.comments_cache[(pid, data.get("start", 0))] = data
            self._render_comments(data)

        def _render_comments(self, data: dict) -> None:
            comments = data.get("comments", [])
            total = data.get("total", len(comments))
            start = data.get("start", 0)
            self.comments_total = total
            if not comments:
                self.comments_edit.setPlainText("(No public comments found.)")
                self.cmt_info_lbl.setText("0 comments")
                self.btn_cmt_newer.setEnabled(start > 0)
                self.btn_cmt_older.setEnabled(False)
                return

            chunks = []
            for c in comments:
                ts = f"  •  {c['timestamp']}" if c["timestamp"] else ""
                chunks.append(f"[{c['author']}{ts}]\n{c['text']}")
            self.comments_edit.setPlainText("\n\n" + ("\n" + ("─" * 38) + "\n").join(chunks))
            end = min(total, start + len(comments))
            self.cmt_info_lbl.setText(f"{start + 1}-{end} of {total}")
            self.btn_cmt_newer.setEnabled(start > 0)
            self.btn_cmt_older.setEnabled(end < total)

        def _ensure_changelog_loaded(self, pid: str) -> None:
            if pid in self.changelog_cache:
                self._render_changelog(self.changelog_cache[pid])
                return
            self.changelog_req_id += 1
            l_id = self.changelog_req_id
            self.changelog_edit.setPlainText("Loading changelog...")

            def worker() -> None:
                try:
                    entries = fetch_item_changelog(pid)
                    if self._alive:
                        self.sig.changelog.emit(l_id, pid, entries)
                except Exception as e:
                    if self._alive:
                        self.sig.changelog.emit(l_id, pid, [{"headline": "Error", "notes": str(e)}])

            threading.Thread(target=worker, daemon=True).start()

        def _on_changelog(self, l_id: int, pid: str, entries: list) -> None:
            if not self._alive or l_id != self.changelog_req_id:
                return
            if not self.selected_item or self.selected_item["id"] != pid:
                return
            self.changelog_cache[pid] = entries
            self._render_changelog(entries)

        def _render_changelog(self, entries: list[dict]) -> None:
            if not entries:
                self.changelog_edit.setPlainText("(No changelog entries posted by the author.)")
                return
            blocks = [f"◆ {e['headline']}\n{e['notes']}" for e in entries]
            self.changelog_edit.setPlainText("\n\n" + ("\n" + ("─" * 38) + "\n").join(blocks))

        # ------------------------------------------------------------ Actions & Queueing
        def _on_double_click(self) -> None:
            sel = self._selected_items()
            if len(sel) == 1 and sel[0]["is_collection"]:
                self._on_inspect_collection()
            else:
                self._on_add_selected()

        def _on_context_menu(self, pos) -> None:
            sel = self._selected_items()
            if not sel:
                return
            menu = QMenu(self)
            menu.addAction("+ Add Selected to Queue", self._on_add_selected)
            menu.addAction("+ Add Selected + Requirements", self._on_add_with_requirements)
            menu.addAction("Inspect Requirements...", self._on_inspect_requirements)
            menu.addAction("Inspect Collection Items...", self._on_inspect_collection)
            if len(sel) == 1 and sel[0].get("creator_id"):
                menu.addAction(f"Browse Author's Workshop ({sel[0].get('author') or 'Creator'})", self._on_browse_author)
            menu.addSeparator()
            menu.addAction("Open on Steam in Web Browser", self._on_open_steam)
            menu.addAction("Copy Workshop ID(s)", lambda: self._copy_sel(False))
            menu.addAction("Copy Workshop URL(s)", lambda: self._copy_sel(True))
            menu.exec(self.table.viewport().mapToGlobal(pos))

        def _copy_sel(self, as_url: bool) -> None:
            sel = self._selected_items()
            if not sel:
                return
            text = "\n".join(ITEM_URL.format(it["id"]) if as_url else it["id"] for it in sel)
            QApplication.clipboard().setText(text)
            self.status_lbl.setText(f"COPIED {len(sel)} {'URL(s)' if as_url else 'ID(s)'} TO CLIPBOARD.")

        def _on_add_selected(self) -> None:
            sel = self._selected_items()
            if not sel:
                return
            addon_ids = [it["id"] for it in sel if not it["is_collection"]]
            col_ids = [it["id"] for it in sel if it["is_collection"]]
            titles = {it["id"]: it["title"] for it in sel if not it["is_collection"]}
            meta = {
                it["id"]: {"file_size": it["file_size"], "time_updated": it["time_updated"]}
                for it in sel
                if not it["is_collection"]
            }

            added = 0
            if addon_ids:
                added = self.main_win.add_resolved_items(addon_ids, titles, meta)
                self.sync_queue_badges()

            if col_ids:
                if self.main_win.running or self.main_win.looking_up:
                    QMessageBox.information(self, "Busy", "Main window is currently busy. Wait a moment before expanding collections.")
                else:
                    self.main_win.start_lookup(" ".join(col_ids))
                    self.status_lbl.setText(f"Expanding {len(col_ids)} collection(s) into separate entries...")
            elif addon_ids:
                self.status_lbl.setText(f"QUEUED // Added {added} new addon(s) to main queue.")

        def _on_add_with_requirements(self) -> None:
            sel = self._selected_items()
            addons = [it for it in sel if not it["is_collection"]]
            col_ids = [it["id"] for it in sel if it["is_collection"]]
            if not addons:
                self._on_add_selected()
                return

            self.btn_add_req.setEnabled(False)
            self.status_lbl.setStyleSheet("color: #00F0FF;")
            self.status_lbl.setText(f"RESOLVING REQUIREMENTS // Checking {len(addons)} addon(s)...")

            def worker() -> None:
                all_pids: list[str] = []
                titles: dict[str, str] = {}
                meta: dict[str, dict] = {}
                seen: set[str] = set()
                req_count = 0
                warn_msg = ""

                def push(pid: str, title: str, fsize: int, updated: int) -> None:
                    if pid not in seen:
                        seen.add(pid)
                        all_pids.append(pid)
                    titles[pid] = title
                    meta[pid] = {"file_size": fsize, "time_updated": updated}

                for it in addons:
                    pid = it["id"]
                    data = self.req_cache.get(pid)
                    if data is None or not data.get("recursive"):
                        try:
                            data = fetch_item_requirements(pid, recursive=True)
                            if self._alive:
                                self.sig.cache_req.emit(pid, data)
                        except RateLimitError as e:
                            warn_msg = str(e)
                            data = {"items": [], "dlcs": []}
                        except Exception:
                            data = {"items": [], "dlcs": []}
                    for req_it in data.get("items", []):
                        if req_it["id"] not in seen:
                            req_count += 1
                        push(req_it["id"], req_it["title"], req_it["file_size"], req_it["time_updated"])
                    push(pid, it["title"], it["file_size"], it["time_updated"])

                if self._alive:
                    self.sig.reqs_queued.emit(all_pids, titles, meta, len(addons), req_count, col_ids, warn_msg)

            threading.Thread(target=worker, daemon=True).start()

        def _on_cache_req(self, pid: str, data: dict) -> None:
            if self._alive:
                self.req_cache[pid] = data

        def _on_reqs_queued(self, all_pids, titles, meta, addon_cnt: int, req_cnt: int, col_ids, warn_msg: str) -> None:
            if not self._alive:
                return
            added = self.main_win.add_resolved_items(all_pids, titles, meta)
            self.sync_queue_badges()
            self.btn_add_req.setEnabled(any(not it["is_collection"] for it in self._selected_items()))
            if warn_msg:
                self.status_lbl.setStyleSheet("color: #FFB800;")
                self.status_lbl.setText(f"QUEUED {added} item(s) — {warn_msg}")
            else:
                self.status_lbl.setStyleSheet("color: #00F0FF;")
                self.status_lbl.setText(f"QUEUED // Added {added} item(s) ({addon_cnt} selected + {req_cnt} requirement(s)).")
            if col_ids and not self.main_win.running and not self.main_win.looking_up:
                self.main_win.start_lookup(" ".join(col_ids))

        def _on_inspect_requirements(self) -> None:
            sel = self._selected_items()
            if sel and not sel[0]["is_collection"]:
                it = sel[0]
                cached = self.req_cache.get(it["id"])
                RequirementsDialog(self, self.main_win, it, cached if (cached and cached.get("recursive")) else None).show()

        def _on_inspect_collection(self) -> None:
            sel = self._selected_items()
            if sel and sel[0]["is_collection"]:
                it = sel[0]
                CollectionInspectDialog(self, self.main_win, it["id"], it["title"]).show()

        def _on_open_steam(self) -> None:
            for it in self._selected_items()[:3]:
                webbrowser.open(ITEM_URL.format(it["id"]))

    # ------------------------------------------------------------------ #
    # Main Application Window
    # ------------------------------------------------------------------ #
    class UiBridge(QObject):
        log_line = Signal(str)
        item_status = Signal(str, str)
        progress = Signal(float, str)
        lookup_done = Signal(object)
        lookup_err = Signal(str)
        job_done = Signal(object)
        job_err = Signal(str)
        login_done = Signal(str, str, str)

    class QtHooks(Hooks):
        def __init__(self, bridge: UiBridge) -> None:
            self.bridge = bridge

        def item_status(self, pid: str, text: str) -> None:
            self.bridge.item_status.emit(pid, text)

        def progress(self, fraction: float, text: str) -> None:
            self.bridge.progress.emit(fraction, text)

    class QtLogWriter:
        def __init__(self, bridge: UiBridge) -> None:
            self.bridge = bridge

        def write(self, s: str) -> int:
            if s:
                self.bridge.log_line.emit(s.replace("\a", ""))
            return len(s) if s else 0

        def flush(self) -> None:
            pass

        def isatty(self) -> bool:
            return False

    class LoginDialog(QDialog):
        def __init__(self, parent_win: "MainWindow") -> None:
            super().__init__(parent_win)
            self.main_win = parent_win
            self._alive = True
            self.setWindowTitle("CYBER//AUTH — Sign in to Steam")
            self.setFixedWidth(450)
            self.setStyleSheet(CYBER_QSS)
            apply_dark_titlebar(self)

            root_l = QVBoxLayout(self)
            root_l.setContentsMargins(14, 14, 14, 14)

            card = QFrame(objectName="CyberCard")
            cl = QVBoxLayout(card)
            cl.setContentsMargins(18, 16, 18, 16)
            cl.setSpacing(10)
            cl.addWidget(QLabel("STEAMCMD CREDENTIAL LINK", objectName="SectionTag"))

            grid = QGridLayout()
            grid.setSpacing(8)
            current = parent_win.account_combo.currentText()
            self.user_edit = QLineEdit("" if current == ANONYMOUS_LABEL else current)
            self.pass_edit = QLineEdit()
            self.pass_edit.setEchoMode(QLineEdit.EchoMode.Password)
            self.code_edit = QLineEdit()
            self.code_edit.setPlaceholderText("Optional (only if Steam Guard asks)")

            grid.addWidget(QLabel("Steam username:"), 0, 0)
            grid.addWidget(self.user_edit, 0, 1)
            grid.addWidget(QLabel("Password:"), 1, 0)
            grid.addWidget(self.pass_edit, 1, 1)
            grid.addWidget(QLabel("Steam Guard code:"), 2, 0)
            grid.addWidget(self.code_edit, 2, 1)
            cl.addLayout(grid)

            note = QLabel(
                "Your password is passed to SteamCMD once to save a session; this app never stores it. "
                "Leave password blank to reuse a saved session.",
                objectName="SubText",
            )
            note.setWordWrap(True)
            cl.addWidget(note)

            self.msg_lbl = QLabel("")
            self.msg_lbl.setWordWrap(True)
            self.msg_lbl.setStyleSheet("color: #FF3B6B; font-size: 12px;")
            cl.addWidget(self.msg_lbl)

            btns = QHBoxLayout()
            btns.addStretch(1)
            self.btn_cancel = QPushButton("Cancel")
            self.btn_cancel.clicked.connect(self.close)
            btns.addWidget(self.btn_cancel)
            self.btn_signin = QPushButton("Sign in", objectName="NeonBtn")
            self.btn_signin.clicked.connect(self._on_signin)
            btns.addWidget(self.btn_signin)
            cl.addLayout(btns)
            root_l.addWidget(card)
            self.user_edit.setFocus()

        def closeEvent(self, event) -> None:
            self._alive = False
            self.main_win.login_dialog = None
            super().closeEvent(event)

        def _on_signin(self) -> None:
            if self.main_win.logging_in or self.main_win.running:
                return
            user = self.user_edit.text().strip()
            if not user:
                self.msg_lbl.setText("Enter your Steam username.")
                return
            password = self.pass_edit.text()
            code = self.code_edit.text().strip().replace(" ", "")
            steam_arg = self.main_win.steam_edit.text().strip().strip('"').strip("'") or None
            try:
                found = locate_steamcmd(steam_arg)
            except SystemExit as e:
                self.msg_lbl.setText(str(e.code))
                return
            if found is None:
                ans = QMessageBox.question(
                    self,
                    "SteamCMD not found",
                    "Signing in uses SteamCMD, which was not found.\nDownload it automatically (~3 MB)?",
                )
                if ans != QMessageBox.StandardButton.Yes:
                    return

            self.main_win.logging_in = True
            self.main_win._refresh_buttons()
            self.btn_signin.setEnabled(False)
            self.msg_lbl.setStyleSheet("color: #00F0FF; font-size: 12px;")
            self.msg_lbl.setText("Signing in... approve Steam Mobile Guard if prompted.")
            def worker() -> None:
                try:
                    scmd = find_steamcmd(steam_arg, assume_yes=True)
                    status, message = steam_login(scmd, user, password or None, code or None)
                    self.main_win.bridge.login_done.emit(user, status, message)
                except SystemExit as e:
                    self.main_win.bridge.login_done.emit(user, "failed", str(e.code))
                except BaseException as e:  # noqa: BLE001
                    traceback.print_exc()
                    self.main_win.bridge.login_done.emit(user, "failed", f"{type(e).__name__}: {e}")

            threading.Thread(target=worker, daemon=True).start()

    class MainWindow(QMainWindow):
        def __init__(self, orig_out, orig_err) -> None:
            global HOOKS
            super().__init__()
            self._orig_out = orig_out
            self._orig_err = orig_err
            self.items: dict[str, dict] = {}
            self.running = False
            self.looking_up = False
            self.logging_in = False
            self.login_dialog: LoginDialog | None = None
            self.browser_win: WorkshopBrowserWindow | None = None
            self.last_addons = ""
            self.run_started = 0.0
            self.config = load_json(CONFIG_FILE, {})
            self.accounts = [a for a in self.config.get("accounts", []) if isinstance(a, str) and a]

            self.bridge = UiBridge(self)
            self.bridge.log_line.connect(self._append_log)
            self.bridge.item_status.connect(self._set_item_status)
            self.bridge.progress.connect(self._on_progress)
            self.bridge.lookup_done.connect(self._on_lookup_done)
            self.bridge.lookup_err.connect(self._on_lookup_err)
            self.bridge.job_done.connect(self._on_job_done)
            self.bridge.job_err.connect(self._on_job_err)
            self.bridge.login_done.connect(self._on_login_done)

            HOOKS = QtHooks(self.bridge)
            sys.stdout = QtLogWriter(self.bridge)
            sys.stderr = QtLogWriter(self.bridge)

            self.setWindowTitle("CYBER//WORKSHOP — Garry's Mod Addon Downloader")
            self.resize(1120, 820)
            self.setMinimumSize(900, 640)
            self.setStyleSheet(CYBER_QSS)
            apply_dark_titlebar(self)

            self._build_ui()
            self._update_count()
            self._refresh_telemetry()

        def _build_ui(self) -> None:
            central = QWidget()
            self.setCentralWidget(central)
            outer = QVBoxLayout(central)
            outer.setContentsMargins(14, 14, 14, 14)
            outer.setSpacing(10)

            header = QFrame(objectName="HeaderBar")
            hl = QHBoxLayout(header)
            hl.setContentsMargins(18, 10, 14, 10)
            hl.setSpacing(10)

            hl.addWidget(QLabel("◈ CYBER//WORKSHOP", objectName="TitleText"))
            hl.addWidget(QLabel("[GMOD :: APP_4000]", objectName="CyanTag"))
            hl.addStretch(1)

            self.chip_scmd = QLabel("STEAMCMD", objectName="TelemetryPill")
            self.chip_gmad = QLabel("GMAD", objectName="TelemetryPill")
            self.chip_auth = QLabel("AUTH", objectName="TelemetryPill")
            for ch in (self.chip_scmd, self.chip_gmad, self.chip_auth):
                hl.addWidget(ch)

            self.btn_browse_ws = QPushButton("◈ Browse Workshop", objectName="NeonBtn")
            add_neon_glow(self.btn_browse_ws, "#FF2A85", 20)
            self.btn_browse_ws.clicked.connect(self._on_open_browser)
            hl.addWidget(self.btn_browse_ws)
            outer.addWidget(header)

            c_ingest = QFrame(objectName="CyberCard")
            il = QHBoxLayout(c_ingest)
            il.setContentsMargins(14, 10, 14, 10)
            il.setSpacing(10)

            self.link_edit = QLineEdit()
            self.link_edit.setPlaceholderText("Paste Steam Workshop item or collection URLs / IDs (Enter to add)...")
            self.link_edit.returnPressed.connect(self._on_add_links)
            il.addWidget(self.link_edit, 1)

            self.btn_add = QPushButton("+ Add Links")
            self.btn_add.clicked.connect(self._on_add_links)
            il.addWidget(self.btn_add)

            self.btn_file = QPushButton("Load .txt...")
            self.btn_file.clicked.connect(self._on_add_file)
            il.addWidget(self.btn_file)
            outer.addWidget(c_ingest)

            splitter = QSplitter(Qt.Orientation.Vertical)

            c_queue = QFrame(objectName="CyberCardCyan")
            ql = QVBoxLayout(c_queue)
            ql.setContentsMargins(14, 12, 14, 12)
            ql.setSpacing(8)

            qtop = QHBoxLayout()
            qtop.addWidget(QLabel("02 // DOWNLOAD QUEUE", objectName="CyanTag"))
            qtop.addStretch(1)
            self.count_lbl = QLabel("TOTAL:0  |  READY:0  |  DONE:0", objectName="CyanTag")
            qtop.addWidget(self.count_lbl)
            ql.addLayout(qtop)

            self.table = QTableWidget(0, 4)
            self.table.setHorizontalHeaderLabels(["ID", "ADDON TITLE", "SIZE", "STATUS"])
            self.table.setSelectionBehavior(QAbstractItemView.SelectionBehavior.SelectRows)
            self.table.setSelectionMode(QAbstractItemView.SelectionMode.ExtendedSelection)
            self.table.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
            self.table.verticalHeader().setVisible(False)
            self.table.setAlternatingRowColors(True)
            self.table.setItemDelegateForColumn(3, PillStatusDelegate(self.table))
            h = self.table.horizontalHeader()
            h.setSectionResizeMode(0, QHeaderView.ResizeMode.Fixed)
            h.setSectionResizeMode(1, QHeaderView.ResizeMode.Stretch)
            h.setSectionResizeMode(2, QHeaderView.ResizeMode.Fixed)
            h.setSectionResizeMode(3, QHeaderView.ResizeMode.Fixed)
            self.table.setColumnWidth(0, 110)
            self.table.setColumnWidth(2, 95)
            self.table.setColumnWidth(3, 330)
            self.table.doubleClicked.connect(self._on_double_click)
            self.table.setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
            self.table.customContextMenuRequested.connect(self._on_context_menu)
            ql.addWidget(self.table, 1)

            QShortcut(QKeySequence(Qt.Key.Key_Delete), self.table).activated.connect(self._on_remove)

            qbtns = QHBoxLayout()
            self.btn_remove = QPushButton("Remove Selected")
            self.btn_remove.clicked.connect(self._on_remove)
            qbtns.addWidget(self.btn_remove)

            self.btn_clear_done = QPushButton("Clear Done")
            self.btn_clear_done.clicked.connect(self._on_clear_done)
            qbtns.addWidget(self.btn_clear_done)

            self.btn_clear = QPushButton("Clear All")
            self.btn_clear.clicked.connect(self._on_clear)
            qbtns.addWidget(self.btn_clear)
            qbtns.addStretch(1)
            ql.addLayout(qbtns)

            c_lower = QFrame(objectName="CyberCard")
            ll = QVBoxLayout(c_lower)
            ll.setContentsMargins(14, 10, 14, 12)
            ll.setSpacing(8)

            tab_row = QHBoxLayout()
            self.tab_log_btn = QPushButton(">_ Telemetry Log", objectName="PillTab")
            self.tab_log_btn.setCheckable(True)
            self.tab_log_btn.setChecked(True)
            self.tab_cfg_btn = QPushButton("⚙ System Configuration", objectName="PillTab")
            self.tab_cfg_btn.setCheckable(True)
            self.tab_log_btn.clicked.connect(lambda: self._switch_tab(0))
            self.tab_cfg_btn.clicked.connect(lambda: self._switch_tab(1))
            tab_row.addWidget(self.tab_log_btn)
            tab_row.addWidget(self.tab_cfg_btn)
            tab_row.addStretch(1)
            ll.addLayout(tab_row)

            self.stack = QStackedWidget()
            self.log_edit = QTextEdit()
            self.log_edit.setReadOnly(True)
            self.log_edit.setStyleSheet("font-family: 'Cascadia Mono', Consolas, monospace; font-size: 12px;")
            self.stack.addWidget(self.log_edit)

            cfg_w = QWidget()
            cg = QGridLayout(cfg_w)
            cg.setContentsMargins(4, 4, 4, 4)
            cg.setSpacing(8)

            detected = next((str(p) for p in addon_dir_candidates() if p.is_dir()), "")
            self.addons_edit = QLineEdit(self.config.get("addons_dir") or detected)
            self.steam_edit = QLineEdit(self.config.get("steamcmd", ""))
            self.gmad_edit = QLineEdit(self.config.get("gmad", ""))

            cg.addWidget(QLabel("Addons folder:"), 0, 0)
            cg.addWidget(self.addons_edit, 0, 1)
            ab = QHBoxLayout()
            b_add = QPushButton("Browse...")
            b_add.clicked.connect(self._browse_addons)
            b_open = QPushButton("Open")
            b_open.clicked.connect(self._open_addons)
            ab.addWidget(b_add)
            ab.addWidget(b_open)
            cg.addLayout(ab, 0, 2)

            cg.addWidget(QLabel("SteamCMD (optional):"), 1, 0)
            cg.addWidget(self.steam_edit, 1, 1)
            b_sc = QPushButton("Browse...")
            b_sc.clicked.connect(self._browse_steamcmd)
            cg.addWidget(b_sc, 1, 2)

            cg.addWidget(QLabel("gmad (optional):"), 2, 0)
            cg.addWidget(self.gmad_edit, 2, 1)
            gb = QHBoxLayout()
            self.btn_browse_gmad = QPushButton("Browse...")
            self.btn_browse_gmad.clicked.connect(self._browse_gmad)
            self.chk_builtin = ToggleSwitch("Built-in only")
            self.chk_builtin.setChecked(bool(self.config.get("use_builtin", False)))
            self.chk_builtin.toggled.connect(self._sync_gmad_state)
            gb.addWidget(self.btn_browse_gmad)
            gb.addWidget(self.chk_builtin)
            cg.addLayout(gb, 2, 2)

            cg.addWidget(QLabel("Steam account:"), 3, 0)
            af = QHBoxLayout()
            self.account_combo = QComboBox()
            self._reload_accounts(self.config.get("account", ""))
            self.account_combo.currentIndexChanged.connect(lambda _i: self._refresh_telemetry())
            self.btn_signin = QPushButton("Sign in / Add...")
            self.btn_signin.clicked.connect(self._open_login)
            self.btn_forget = QPushButton("Forget")
            self.btn_forget.clicked.connect(self._on_forget_account)
            af.addWidget(self.account_combo, 1)
            af.addWidget(self.btn_signin)
            af.addWidget(self.btn_forget)
            cg.addLayout(af, 3, 1, 1, 2)

            opts = QHBoxLayout()
            opts.addWidget(QLabel("Batch size:"))
            self.spin_batch = QSpinBox()
            self.spin_batch.setRange(1, 50)
            self.spin_batch.setValue(int(self.config.get("batch_size", BATCH_SIZE)))
            opts.addWidget(self.spin_batch)

            opts.addWidget(QLabel("Retries:"))
            self.spin_retry = QSpinBox()
            self.spin_retry.setRange(MIN_RETRY_ROUNDS, 100)
            self.spin_retry.setValue(MIN_RETRY_ROUNDS)
            opts.addWidget(self.spin_retry)

            opts.addWidget(QLabel("Workers:"))
            self.spin_workers = QSpinBox()
            self.spin_workers.setRange(1, 16)
            self.spin_workers.setValue(int(self.config.get("workers", DEFAULT_UNPACK_WORKERS)))
            opts.addWidget(self.spin_workers)

            self.chk_skip = ToggleSwitch("Skip already installed")
            self.chk_skip.setChecked(bool(self.config.get("skip_installed", True)))
            opts.addWidget(self.chk_skip)

            self.chk_delete = ToggleSwitch("Delete SteamCMD cache")
            self.chk_delete.setChecked(bool(self.config.get("delete_downloads", False)))
            opts.addWidget(self.chk_delete)
            opts.addStretch(1)
            cg.addLayout(opts, 4, 0, 1, 3)

            self.stack.addWidget(cfg_w)
            ll.addWidget(self.stack, 1)

            splitter.addWidget(c_queue)
            splitter.addWidget(c_lower)
            splitter.setStretchFactor(0, 3)
            splitter.setStretchFactor(1, 1)
            outer.addWidget(splitter, 1)

            c_dock = QFrame(objectName="HeaderBar")
            dl = QHBoxLayout(c_dock)
            dl.setContentsMargins(16, 10, 16, 10)
            dl.setSpacing(14)

            self.ring = CircularProgressRing(64)
            add_neon_glow(self.ring, "#FF2A85", 18)
            dl.addWidget(self.ring)

            status_col = QVBoxLayout()
            status_col.setSpacing(3)
            status_col.addWidget(QLabel("PIPELINE TELEMETRY", objectName="SectionTag"))
            self.status_lbl = QLabel("SYSTEM READY // Awaiting Workshop links or browser input.", objectName="StatusCyan")
            status_col.addWidget(self.status_lbl)
            dl.addLayout(status_col, 1)

            self.btn_retry = QPushButton("Retry Failed")
            self.btn_retry.clicked.connect(self._on_retry_failed)
            dl.addWidget(self.btn_retry)

            self.btn_abort = QPushButton("■ ABORT", objectName="AbortBtn")
            self.btn_abort.setEnabled(False)
            self.btn_abort.clicked.connect(self._on_cancel)
            dl.addWidget(self.btn_abort)

            self.btn_start = QPushButton("▶ DOWNLOAD & INSTALL", objectName="NeonBtn")
            add_neon_glow(self.btn_start, "#FF2A85", 22)
            self.btn_start.clicked.connect(self._on_start)
            dl.addWidget(self.btn_start)

            outer.addWidget(c_dock)
            self._sync_gmad_state()

        def _switch_tab(self, idx: int) -> None:
            self.stack.setCurrentIndex(idx)
            self.tab_log_btn.setChecked(idx == 0)
            self.tab_cfg_btn.setChecked(idx == 1)

        def _sync_gmad_state(self) -> None:
            builtin = self.chk_builtin.isChecked()
            self.gmad_edit.setEnabled(not builtin)
            self.btn_browse_gmad.setEnabled(not builtin)
            self._refresh_telemetry()

        def _refresh_telemetry(self) -> None:
            try:
                scmd_ok = locate_steamcmd(self.steam_edit.text().strip().strip('"').strip("'") or None) is not None
            except SystemExit:
                scmd_ok = False
            self.chip_scmd.setText("STEAMCMD: OK" if scmd_ok else "STEAMCMD: AUTO")

            if self.chk_builtin.isChecked():
                self.chip_gmad.setText("UNPACK: BUILT-IN")
            else:
                try:
                    g_ok = (
                        locate_gmad(
                            self.gmad_edit.text().strip().strip('"').strip("'") or None,
                            self.addons_edit.text().strip() or None,
                        )
                        is not None
                    )
                except SystemExit:
                    g_ok = False
                self.chip_gmad.setText("GMAD: LINKED" if g_ok else "GMAD: FALLBACK")

            acct = self.account_combo.currentText()
            self.chip_auth.setText("AUTH: ANON" if acct == ANONYMOUS_LABEL else f"AUTH: {acct}")

        def _reload_accounts(self, selected: str = "") -> None:
            self.account_combo.blockSignals(True)
            self.account_combo.clear()
            self.account_combo.addItem(ANONYMOUS_LABEL)
            self.account_combo.addItems(self.accounts)
            self.account_combo.setCurrentText(selected if selected in self.accounts else ANONYMOUS_LABEL)
            self.account_combo.blockSignals(False)

        def _refresh_buttons(self) -> None:
            busy = self.running or self.looking_up or self.logging_in
            for b in (
                self.btn_add,
                self.btn_file,
                self.btn_remove,
                self.btn_clear_done,
                self.btn_clear,
                self.btn_start,
                self.btn_retry,
                self.btn_signin,
                self.btn_forget,
            ):
                b.setEnabled(not busy)
            self.btn_abort.setEnabled(self.running)

        def _update_count(self) -> None:
            ready = sum(1 for it in self.items.values() if it["downloadable"] and not it["installed"])
            done = sum(1 for it in self.items.values() if it["installed"])
            total_b = sum(it.get("file_size", 0) for it in self.items.values() if it["downloadable"] and not it["installed"])
            sz_txt = f" ({format_size(total_b)})" if total_b > 0 else ""
            self.count_lbl.setText(f"TOTAL:{len(self.items)}  |  READY:{ready}{sz_txt}  |  DONE:{done}")
            if self.browser_win is not None:
                self.browser_win.sync_queue_badges()

        def _append_log(self, text: str) -> None:
            doc = self.log_edit.document()
            if doc.blockCount() > 3000:
                cur = QTextCursor(doc)
                cur.movePosition(QTextCursor.MoveOperation.Start)
                cur.movePosition(QTextCursor.MoveOperation.Down, QTextCursor.MoveOperation.KeepAnchor, 500)
                cur.removeSelectedText()
            self.log_edit.moveCursor(QTextCursor.MoveOperation.End)
            self.log_edit.insertPlainText(text)
            self.log_edit.ensureCursorVisible()

        def _add_row(self, pid: str, title: str, status: str, downloadable: bool, reason: str = "", file_size: int = 0, time_updated: int = 0) -> bool:
            if pid in self.items:
                return False
            r = self.table.rowCount()
            self.table.insertRow(r)
            self.items[pid] = {
                "row": r,
                "title": title,
                "downloadable": downloadable,
                "installed": False,
                "reason": reason,
                "file_size": file_size,
                "time_updated": time_updated,
                "folder": "",
            }
            it_id = QTableWidgetItem(pid)
            it_id.setData(Qt.ItemDataRole.UserRole, pid)
            self.table.setItem(r, 0, it_id)
            self.table.setItem(r, 1, QTableWidgetItem(title or "(title unknown)"))
            it_sz = QTableWidgetItem(format_size(file_size))
            it_sz.setTextAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
            self.table.setItem(r, 2, it_sz)
            self.table.setItem(r, 3, QTableWidgetItem(status))
            self.table.setRowHeight(r, 32)
            return True

        def _rebuild_row_indices(self) -> None:
            for r in range(self.table.rowCount()):
                pid = self.table.item(r, 0).data(Qt.ItemDataRole.UserRole)
                if pid in self.items:
                    self.items[pid]["row"] = r

        def add_resolved_items(self, pids: list[str], titles: dict[str, str], meta: dict[str, dict]) -> int:
            added = 0
            for pid in pids:
                m = meta.get(pid, {})
                if self._add_row(
                    pid,
                    titles.get(pid, ""),
                    "Queued",
                    True,
                    file_size=m.get("file_size", 0),
                    time_updated=m.get("time_updated", 0),
                ):
                    added += 1
            self._update_count()
            if added:
                self.status_lbl.setText(f"QUEUED // Added {added} addon(s) from Workshop Browser.")
            return added

        def _set_item_status(self, pid: str, text: str) -> None:
            it = self.items.get(pid)
            if not it:
                return
            r = it["row"]
            if 0 <= r < self.table.rowCount():
                self.table.item(r, 3).setText(text)
            low = text.lower()
            if low.startswith(("installed -> ", "already installed -> ")):
                it["installed"] = True
                it["folder"] = text.split(" -> ", 1)[1].strip()
                self._update_count()

        def _on_open_browser(self) -> None:
            if self.browser_win is not None:
                self.browser_win.raise_()
                self.browser_win.activateWindow()
                return
            self.browser_win = WorkshopBrowserWindow(self)
            self.browser_win.show()

        def _on_add_links(self) -> None:
            text = self.link_edit.text()
            if self.start_lookup(text):
                self.link_edit.clear()

        def _on_add_file(self) -> None:
            path, _ = QFileDialog.getOpenFileName(self, "Select links/IDs file", "", "Text files (*.txt);;All files (*.*)")
            if not path:
                return
            try:
                content = Path(path).read_text(encoding="utf-8", errors="replace")
            except OSError as e:
                QMessageBox.critical(self, "Cannot read file", str(e))
                return
            self.start_lookup(content)

        def start_lookup(self, text: str) -> bool:
            if self.running or self.looking_up:
                return False
            ids, bad = parse_ids(text)
            for b in bad:
                print(f"Ignored (not a Workshop link or ID): {b}")
            ids = dedupe(ids)
            if not ids:
                QMessageBox.information(self, "Nothing to add", "No Workshop links or IDs were found.")
                return False
            new = [i for i in ids if i not in self.items]
            if not new:
                QMessageBox.information(self, "Already in list", "Those items are already in the queue.")
                return True

            self.looking_up = True
            self._refresh_buttons()
            self.ring.set_indeterminate(True)
            self.status_lbl.setText("QUERYING STEAM API // Resolving items & expanding collections...")

            def worker() -> None:
                try:
                    ordered, details, problems, col_stats = resolve_items(
                        new,
                        status_cb=lambda s: self.bridge.progress.emit(0.0, s),
                    )
                    payload = classify_items(ordered, details, problems)
                    self.bridge.lookup_done.emit((payload, col_stats))
                except BaseException as e:  # noqa: BLE001
                    traceback.print_exc()
                    self.bridge.lookup_err.emit(f"{type(e).__name__}: {e}")

            threading.Thread(target=worker, daemon=True).start()
            return True

        def _on_lookup_done(self, bundle) -> None:
            payload, col_stats = bundle
            to_dl, titles, probs, skipped, meta = payload
            added = 0
            for pid in to_dl:
                m = meta.get(pid, {})
                if self._add_row(pid, titles.get(pid, ""), "Queued", True, file_size=m.get("file_size", 0), time_updated=m.get("time_updated", 0)):
                    added += 1
            for pid, reason in probs:
                m = meta.get(pid, {})
                txt = reason[:1].upper() + reason[1:]
                if self._add_row(pid, titles.get(pid, ""), txt, False, reason, file_size=m.get("file_size", 0), time_updated=m.get("time_updated", 0)):
                    added += 1
            for pid in skipped:
                m = meta.get(pid, {})
                self._add_row(pid, titles.get(pid, ""), "Skipped - not a Garry's Mod addon", False, file_size=m.get("file_size", 0))
            for cid, ctitle, cnt in col_stats:
                self._append_log(f"◈ [COLLECTION EXPANDED] '{ctitle}' ({cid}) -> {cnt} separate item(s) added.\n")

            self.looking_up = False
            self.ring.set_indeterminate(False)
            self._refresh_buttons()
            self._update_count()
            note = f" (expanded {len(col_stats)} collection(s))" if col_stats else ""
            msg = f"INGEST COMPLETE // Added {added} separate item(s){note}."
            self.status_lbl.setText(msg)
            if self.browser_win is not None:
                self.browser_win.status_lbl.setText(msg)

        def _on_lookup_err(self, err: str) -> None:
            self.looking_up = False
            self.ring.set_indeterminate(False)
            self._refresh_buttons()
            self.status_lbl.setText("QUERY FAILED // Could not resolve links.")
            QMessageBox.critical(self, "Lookup failed", err)

        def _selected_pids(self) -> list[str]:
            rows = sorted({idx.row() for idx in self.table.selectionModel().selectedRows()})
            return [self.table.item(r, 0).data(Qt.ItemDataRole.UserRole) for r in rows]

        def _on_remove(self) -> None:
            if self.running:
                return
            rows = sorted({idx.row() for idx in self.table.selectionModel().selectedRows()}, reverse=True)
            for r in rows:
                pid = self.table.item(r, 0).data(Qt.ItemDataRole.UserRole)
                self.items.pop(pid, None)
                self.table.removeRow(r)
            self._rebuild_row_indices()
            self._update_count()

        def _on_clear_done(self) -> None:
            if self.running:
                return
            for r in range(self.table.rowCount() - 1, -1, -1):
                pid = self.table.item(r, 0).data(Qt.ItemDataRole.UserRole)
                if self.items.get(pid, {}).get("installed"):
                    self.items.pop(pid, None)
                    self.table.removeRow(r)
            self._rebuild_row_indices()
            self._update_count()

        def _on_clear(self) -> None:
            if self.running:
                return
            if self.items and QMessageBox.question(self, "Clear list", "Remove every item from the queue?") != QMessageBox.StandardButton.Yes:
                return
            self.items.clear()
            self.table.setRowCount(0)
            self.ring.set_progress(0.0)
            self._update_count()

        def _open_item_folder(self, pid: str) -> bool:
            it = self.items.get(pid)
            addons = self.addons_edit.text().strip().strip('"').strip("'")
            if it and it.get("folder") and addons:
                target = Path(addons) / it["folder"]
                if target.is_dir():
                    open_path(target)
                    return True
            return False

        def _on_double_click(self) -> None:
            pids = self._selected_pids()
            if pids and not self._open_item_folder(pids[0]):
                webbrowser.open(ITEM_URL.format(pids[0]))

        def _on_context_menu(self, pos) -> None:
            pids = self._selected_pids()
            if not pids:
                return
            menu = QMenu(self)
            menu.addAction("Open Installed Folder", lambda: self._open_item_folder(pids[0]))
            menu.addAction("Open on Steam Workshop", lambda: [webbrowser.open(ITEM_URL.format(p)) for p in pids[:5]])
            menu.addSeparator()
            menu.addAction("Copy Workshop ID(s)", lambda: self._copy_pids(pids, False))
            menu.addAction("Copy Workshop URL(s)", lambda: self._copy_pids(pids, True))
            menu.addSeparator()
            menu.addAction("Remove Selected", self._on_remove)
            menu.exec(self.table.viewport().mapToGlobal(pos))

        def _copy_pids(self, pids: list[str], as_url: bool) -> None:
            text = "\n".join(ITEM_URL.format(p) if as_url else p for p in pids)
            QApplication.clipboard().setText(text)
            self.status_lbl.setText(f"COPIED {len(pids)} {'URL(s)' if as_url else 'ID(s)'} TO CLIPBOARD.")

        def _browse_addons(self) -> None:
            d = QFileDialog.getExistingDirectory(self, "Select garrysmod/addons", self.addons_edit.text())
            if d:
                self.addons_edit.setText(d)
                self._refresh_telemetry()

        def _open_addons(self) -> None:
            p = Path(self.addons_edit.text().strip().strip('"').strip("'")).expanduser()
            if p.is_dir():
                open_path(p)
            else:
                QMessageBox.warning(self, "Addons folder", "Addons folder does not exist yet.")

        def _browse_steamcmd(self) -> None:
            f, _ = QFileDialog.getOpenFileName(self, "Select steamcmd executable")
            if f:
                self.steam_edit.setText(f)
                self._refresh_telemetry()

        def _browse_gmad(self) -> None:
            f, _ = QFileDialog.getOpenFileName(self, "Select gmad executable")
            if f:
                self.gmad_edit.setText(f)
                self._refresh_telemetry()

        def _open_login(self) -> None:
            if self.running or self.looking_up or self.logging_in:
                return
            if self.login_dialog is not None:
                self.login_dialog.raise_()
                return
            self.login_dialog = LoginDialog(self)
            self.login_dialog.show()

        def _on_login_done(self, user: str, status: str, message: str) -> None:
            self.logging_in = False
            self._refresh_buttons()
            if self.login_dialog is not None and self.login_dialog._alive:
                self.login_dialog.btn_signin.setEnabled(True)
            if status == "ok":
                if user not in self.accounts:
                    self.accounts.append(user)
                self.config["accounts"] = list(self.accounts)
                self.config["account"] = user
                save_json(CONFIG_FILE, self.config)
                self._reload_accounts(user)
                if self.login_dialog is not None:
                    self.login_dialog.close()
                self._refresh_telemetry()
                self.status_lbl.setText(f"AUTH LINKED // Signed in as {user}.")
                return
            self.status_lbl.setText("AUTH ERROR // Steam sign-in failed.")
            if self.login_dialog is not None and self.login_dialog._alive:
                self.login_dialog.msg_lbl.setStyleSheet("color: #FF3B6B; font-size: 12px;")
                self.login_dialog.msg_lbl.setText(message)
                if status in ("need_code", "bad_code"):
                    self.login_dialog.code_edit.setFocus()
            else:
                QMessageBox.critical(self, "Steam sign-in failed", message)

        def _on_forget_account(self) -> None:
            sel = self.account_combo.currentText()
            if sel == ANONYMOUS_LABEL or sel not in self.accounts:
                QMessageBox.information(self, "Forget account", "Select a saved Steam account first.")
                return
            if QMessageBox.question(self, "Forget account", f"Remove '{sel}' from this list?") != QMessageBox.StandardButton.Yes:
                return
            self.accounts.remove(sel)
            self.config["accounts"] = list(self.accounts)
            self.config["account"] = ""
            save_json(CONFIG_FILE, self.config)
            self._reload_accounts("")
            self._refresh_telemetry()

        def _on_retry_failed(self) -> None:
            if self.running or self.looking_up or self.logging_in:
                return
            retried = 0
            for pid, it in self.items.items():
                if not it["installed"] and it["downloadable"]:
                    self._set_item_status(pid, "Queued")
                    retried += 1
            if not retried:
                QMessageBox.information(self, "Retry Failed", "No failed or pending items to retry.")
                return
            self._on_start()

        def _on_start(self) -> None:
            if self.running or self.looking_up or self.logging_in:
                return
            todo = [pid for pid, it in self.items.items() if it["downloadable"] and not it["installed"]]
            if not todo:
                QMessageBox.information(self, "Nothing to download", "Add some Workshop items first.")
                return
            addons_text = self.addons_edit.text().strip().strip('"').strip("'")
            if not addons_text:
                self._switch_tab(1)
                QMessageBox.critical(self, "Addons folder", "Please choose your garrysmod/addons folder in Configuration.")
                return
            addons = Path(addons_text).expanduser()
            if not addons.is_dir():
                if QMessageBox.question(self, "Create folder?", f"'{addons}' does not exist.\nCreate it?") != QMessageBox.StandardButton.Yes:
                    return
                try:
                    addons.mkdir(parents=True, exist_ok=True)
                except OSError as e:
                    QMessageBox.critical(self, "Cannot create folder", str(e))
                    return
            addons = addons.resolve()

            steam_arg = self.steam_edit.text().strip().strip('"').strip("'") or None
            try:
                found = locate_steamcmd(steam_arg)
            except SystemExit as e:
                QMessageBox.critical(self, "SteamCMD", str(e.code))
                return
            if found is None and QMessageBox.question(
                self, "SteamCMD not found", "SteamCMD was not found.\nDownload it automatically (~3 MB)?"
            ) != QMessageBox.StandardButton.Yes:
                return

            gmad: Path | None = None
            gmad_arg = self.gmad_edit.text().strip().strip('"').strip("'") or None
            if not self.chk_builtin.isChecked():
                try:
                    gmad = locate_gmad(gmad_arg, addons)
                except SystemExit as e:
                    QMessageBox.critical(self, "gmad", str(e.code))
                    return
                if gmad is None and QMessageBox.question(
                    self, "gmad not found", "gmad was not found. Continue with the built-in extractor?"
                ) != QMessageBox.StandardButton.Yes:
                    return

            sel_acct = self.account_combo.currentText()
            account = sel_acct if sel_acct in self.accounts else None
            batch_size = self.spin_batch.value()
            rounds = self.spin_retry.value()
            workers = self.spin_workers.value()
            skip_inst = self.chk_skip.isChecked()
            del_cache = self.chk_delete.isChecked()

            self.config.update(
                {
                    "addons_dir": str(addons),
                    "steamcmd": steam_arg or "",
                    "gmad": gmad_arg or "",
                    "use_builtin": self.chk_builtin.isChecked(),
                    "account": account or "",
                    "accounts": list(self.accounts),
                    "batch_size": batch_size,
                    "workers": workers,
                    "skip_installed": skip_inst,
                    "delete_downloads": del_cache,
                }
            )
            save_json(CONFIG_FILE, self.config)

            titles = {pid: it["title"] for pid, it in self.items.items()}
            updated_times = {pid: it.get("time_updated", 0) for pid, it in self.items.items()}
            problems = [(pid, it["reason"]) for pid, it in self.items.items() if it["reason"]]
            self.last_addons = str(addons)
            self.run_started = time.monotonic()
            self.running = True
            self._switch_tab(0)
            self._refresh_buttons()
            self._refresh_telemetry()
            self.ring.set_progress(0.0)
            self.status_lbl.setText("INITIALIZING PIPELINE...")

            def worker() -> None:
                try:
                    scmd = find_steamcmd(steam_arg, assume_yes=True)
                    res = run_job(
                        todo,
                        titles,
                        problems,
                        addons,
                        scmd,
                        rounds,
                        DEFAULT_BATCH_TIMEOUT,
                        del_cache,
                        gmad,
                        account,
                        workers=workers,
                        skip_installed=skip_inst,
                        updated_times=updated_times,
                        batch_size=batch_size,
                    )
                    self.bridge.job_done.emit(res)
                except SystemExit as e:
                    self.bridge.job_err.emit(str(e.code))
                except BaseException as e:  # noqa: BLE001
                    traceback.print_exc()
                    self.bridge.job_err.emit(f"{type(e).__name__}: {e}")

            threading.Thread(target=worker, daemon=True).start()

        def _on_cancel(self) -> None:
            if self.running:
                CANCEL.set()
                self.btn_abort.setEnabled(False)
                self.status_lbl.setText("ABORTING // Terminating active workers...")

        def _on_progress(self, fraction: float, text: str) -> None:
            if self.looking_up:
                self.status_lbl.setText(text)
                return
            self.ring.set_progress(fraction)
            elapsed = format_duration(time.monotonic() - self.run_started) if self.run_started else "00:00"
            self.status_lbl.setText(f"{text}  |  ELAPSED {elapsed}")

        def _on_job_done(self, result: dict) -> None:
            self.running = False
            self._refresh_buttons()
            self._refresh_telemetry()
            self._update_count()
            elapsed = format_duration(time.monotonic() - self.run_started) if self.run_started else "00:00"
            if result.get("login_failed"):
                for pid, it in self.items.items():
                    if it["downloadable"] and not it["installed"]:
                        self._set_item_status(pid, "Login failed - sign in again")
                self.ring.set_progress(0.0)
                self.status_lbl.setText("AUTH REJECTED // Sign in again.")
                QMessageBox.critical(self, "Steam login failed", result["login_failed"])
                return
            if result["cancelled"]:
                for pid, it in self.items.items():
                    if it["downloadable"] and not it["installed"]:
                        self._set_item_status(pid, "Cancelled - press Download to resume")
                self.ring.set_progress(0.0)
                self.status_lbl.setText(f"ABORTED // Elapsed {elapsed}")
                return

            fails = result["failed_entries"]
            done = len(result["installed"])
            skipped_cnt = len(result.get("skipped_existing", []))
            self.ring.set_progress(1.0)
            if fails:
                self.status_lbl.setText(f"COMPLETE [{elapsed}] // Installed: {done}, Skipped: {skipped_cnt}, Failed: {len(fails)}")
                QApplication.beep()
                if QMessageBox.warning(
                    self,
                    "Manual download needed",
                    f"{len(fails)} addon(s) failed.\nSaved to: {FAILED_FILE}\n\nOpen the list now?",
                    QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No,
                ) == QMessageBox.StandardButton.Yes:
                    open_path(FAILED_FILE)
            else:
                self.status_lbl.setText(f"COMPLETE [{elapsed}] // Installed: {done}, Up-to-date skipped: {skipped_cnt}")
                QMessageBox.information(
                    self,
                    "Done",
                    f"Installed {done} addon(s) (skipped {skipped_cnt} already up to date) into:\n{self.last_addons}",
                )

        def _on_job_err(self, msg: str) -> None:
            self.running = False
            self.ring.set_progress(0.0)
            self._refresh_buttons()
            self.status_lbl.setText("HALTED // Error encountered.")
            QMessageBox.critical(self, "Error", msg)

        def closeEvent(self, event) -> None:
            if self.running:
                if QMessageBox.question(self, "Quit", "A download is running. Abort it and quit?") != QMessageBox.StandardButton.Yes:
                    event.ignore()
                    return
                CANCEL.set()
            sys.stdout = self._orig_out
            sys.stderr = self._orig_err
            super().closeEvent(event)

    orig_out, orig_err = sys.stdout, sys.stderr
    app = QApplication(sys.argv)
    app.setStyle("Fusion")
    win = MainWindow(orig_out, orig_err)
    win.show()
    try:
        return app.exec()
    finally:
        HOOKS = Hooks()
        sys.stdout = orig_out
        sys.stderr = orig_err


if __name__ == "__main__":
    try:
        _argv = sys.argv[1:]
        if "--cli" not in _argv and (not _argv or "--gui" in _argv):
            sys.exit(launch_gui())
        else:
            sys.exit(cli_main())
    except KeyboardInterrupt:
        print("\nInterrupted by user.")
        sys.exit(130)
