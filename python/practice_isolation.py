"""Chart measurements and the separate five-way practice-folder partition."""
from bisect import bisect_left
from collections import Counter, defaultdict
import json
from pathlib import Path


POLICY = json.loads((Path(__file__).resolve().parent / "resources" /
                     "practice_isolation.json").read_text(encoding="utf-8"))
REASONS = {
    1: "長い低密度区間", 4: "ソフラン",
    64: "判定保留",
}
REQUIRED_FEATURES = ("sparse_run_sec", "slow_simple_bars", "slow_busy_bars")
# Retain the existing analysis cache schema, including the optional CN metric.
FEATURES = ("sparse_run_sec", "hold_interference", "slow_simple_bars", "slow_busy_bars")


def hold_interference(presses, holds):
    """Ignore isolated taps under a single hold; never count its endpoints."""
    rows = sorted(set(presses))
    starts, ends = sorted(a for a, _, _ in holds), sorted(b for _, b, _ in holds)
    for a, b, _ in holds:
        if b - a < 0.125 - 1e-8:  # less than an eighth note
            continue
        left, right = bisect_left(rows, a + 1e-8), bisect_left(rows, b - 1e-8)
        if right - left >= 3:
            return 1
        for p in rows[left:right]:
            active = bisect_left(starts, p - 1e-8) - bisect_left(ends, p + 1e-8)
            new_hold = bisect_left(starts, p + 1e-8) > bisect_left(starts, p - 1e-8)
            if active >= 2 or new_hold:
                return 1
    return 0


def measure_slow_sections(presses, tempos):
    """Longest low-tempo section (fractional chart measures), easy and busy."""
    if len(presses) < 2:
        return 0.0, 0.0
    counts = Counter(presses)
    positions = sorted(counts)
    start, end = positions[0], positions[-1]
    # Retain the final BPM if a position contains redundant BPM messages.
    changes = sorted(dict(tempos).items())
    spans = []
    for i, (p, bpm) in enumerate(changes):
        a = max(start, p)
        b = min(end, changes[i + 1][0] if i + 1 < len(changes) else end)
        if b - a > 1e-8:
            left, right = bisect_left(positions, a), bisect_left(positions, b)
            spans.append((a, b, bpm, positions[left:right]))
    reference = max((bpm for a, b, bpm, hits in spans
                     if b-a >= 1-1e-8 and len(hits) >= 8), default=0.0)
    if not reference:
        return 0.0, 0.0
    longest = busy = 0.0
    first = last = None
    hits = []

    def finish():
        nonlocal longest, busy
        if not hits:
            return
        length = last - first
        longest = max(longest, length)
        # A quarter of a standard measure: sustained streams and repeated
        # chords count; a single isolated chord or a sparse count-in does not.
        for i, p in enumerate(hits):
            window = hits[i:bisect_left(hits, p + 0.25000001)]
            if len(window) >= 3 and sum(counts[x] for x in window) >= 4:
                busy = max(busy, length)
                break

    for a, b, bpm, rows in spans:
        if bpm <= reference * 0.8:
            if first is None:
                first = a
            last = b
            hits.extend(rows)
        else:
            finish()
            first, last, hits = None, None, []
    finish()
    return round(longest, 6), round(busy, 6)


def isolation_reasons(row):
    if row and row.get("error"):
        return 32
    if not row or any(row.get(key) is None for key in REQUIRED_FEATURES):
        return 16
    def number(name):
        return float(row.get(name) or 0)
    reasons = 0
    if number("sparse_run_sec") >= POLICY["low_density_seconds"]:
        reasons |= 1
    if (number("slow_simple_bars") >= POLICY["slow_easy_measures"] or
            number("slow_busy_bars") > 0):
        reasons |= 4
    if row.get("attr") not in (1, 2, 3, 4):
        reasons |= 64
    return reasons
