"""The Rust transliteration verifiers/check_strategy.rs must give the same verdicts as the reference
verifier verifiers/check_strategy.py, on stored strategies and on corrupted copies of them.

    python3 -m pytest tests            (needs pytest and rustc)
"""
import importlib.util
import lzma
import os
import shutil
import subprocess
import sys

import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
VERIFIERS = os.path.join(ROOT, "verifiers")
PYTHON = [sys.executable, "-I", os.path.join(VERIFIERS, "check_strategy.py")]
STORED = ["18-5-29", "19-4-28", "20-6-33", "22-4-31"]

pytestmark = pytest.mark.skipif(shutil.which("rustc") is None, reason="rustc is not installed")


@pytest.fixture(scope="module")
def rust(tmp_path_factory):
    out = str(tmp_path_factory.mktemp("verifier") / "check_strategy")
    subprocess.run(["rustc", "-O", "-o", out, os.path.join(VERIFIERS, "check_strategy.rs")], check=True, capture_output=True)
    return out


@pytest.fixture(scope="module")
def strategy(tmp_path_factory):
    """Path of an uncompressed copy of a stored strategy."""
    tmp = tmp_path_factory.mktemp("strategies")

    def get(name):
        path = tmp / (name + ".txt")
        if not path.exists():
            with lzma.open(os.path.join(ROOT, "data", "strategies", name + ".txt.xz"), "rb") as f:
                path.write_bytes(f.read())
        return str(path)
    return get


def mutate():
    spec = importlib.util.spec_from_file_location("mutate_strategy", os.path.join(VERIFIERS, "mutate_strategy.py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def both(rust, path, args):
    py = subprocess.run([*PYTHON, path, *args], check=False, capture_output=True, text=True)
    rs = subprocess.run([rust, path, *args], check=False, capture_output=True, text=True)
    return py, rs


@pytest.mark.parametrize("name", STORED)
def test_same_answer_on_stored_strategies(rust, strategy, name):
    py, rs = both(rust, strategy(name), name.split("-"))
    assert py.returncode == 0 and rs.returncode == 0
    # the line names the file, so the two are compared on the same path
    assert py.stdout == rs.stdout and rs.stdout.startswith("VALID:")


def test_wrong_claim_is_rejected(rust, strategy):
    n, i, b = STORED[0].split("-")
    py, rs = both(rust, strategy(STORED[0]), [n, i, str(int(b) - 1)])
    assert py.returncode == 1 and rs.returncode == 1 and rs.stdout.startswith("INVALID:")


@pytest.mark.parametrize("name,seed", [("18-5-29", 1), ("19-4-28", 2)])
def test_same_verdict_on_corrupted_strategies(rust, strategy, name, seed):
    table, wrong = mutate().compare(rust, strategy(name), *name.split("-"), trials=150, seed=seed)
    assert not wrong, wrong
    rejected = sum(count for (_, _, py, rs), count in table.items() if not py and not rs)
    accepted = sum(count for (_, _, py, rs), count in table.items() if py and rs)
    assert rejected >= 100 and accepted >= 1  # the corruptions bite, and harmless ones pass both
    for (kind, changed, py, rs), count in table.items():
        if kind in ("budget", "rank", "size", "mask bit", "high mask bit", "delete line", "mark solved") and changed:
            assert not py and not rs, (kind, count)


def test_same_verdict_with_32_elements(rust):
    """32 elements fill the verifiers' 32-bit masks; corrupt only the top of a strategy, where positions have 30 to 32."""
    path, args = os.path.join(ROOT, "tests", "strategy-32-5-47.txt"), ["32", "5", "47"]
    py, rs = both(rust, path, args)
    assert py.stdout == rs.stdout and rs.stdout.startswith("VALID:")
    table, wrong = mutate().compare(rust, path, *args, trials=120, seed=3, top=30)
    assert not wrong, wrong
    assert sum(count for (_, _, py, rs), count in table.items() if not py and not rs) >= 80


@pytest.mark.parametrize("change", ["carriage return", "extra field", "plus sign", "hex prefix", "second bar", "leading zeros"])
def test_translation_is_the_stricter_reader(rust, strategy, tmp_path, change):
    """check_strategy.rs must reject every line that Python would read differently from Rust."""
    with open(strategy(STORED[0])) as f:
        lines = f.read().split("\n")
    head, tail = lines[0].split("|")
    h = head.split()
    if change == "carriage return":
        lines[0] = head + "|\r" + tail
    elif change == "extra field":
        lines[0] = head + " 7 |" + tail
    elif change == "plus sign":
        lines[0] = " ".join(["+" + h[0]] + h[1:]) + " |" + tail
    elif change == "leading zeros":   # Python's int() refuses more than 4300 digits, zeros included
        lines[0] = " ".join(["0" * 4301 + h[0]] + h[1:]) + " |" + tail
    elif change == "hex prefix":
        lines[0] = " ".join(h[:4] + ["0x" + h[4]]) + " |" + tail
    else:
        lines[0] = lines[0] + " | 0"
    path = tmp_path / "changed.txt"
    path.write_text("\n".join(lines))
    rs = subprocess.run([rust, str(path), *STORED[0].split("-")], check=False, capture_output=True, text=True)
    assert rs.returncode == 1 and rs.stdout.startswith("INVALID:")


def test_rules_reproduce_the_table():
    r = subprocess.run([sys.executable, "-I", os.path.join(ROOT, "rules", "derive.py")], check=False, capture_output=True, text=True)
    assert r.returncode == 0, r.stdout
