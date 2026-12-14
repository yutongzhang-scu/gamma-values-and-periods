"""Check the paper inventory. With --lean also run the kernel-facing tests."""
import argparse
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TEX = ROOT / "paper/Gamma_Values_AMS.tex"
PROOFS = ROOT / "GammaPeriods"
PAPER_HASH = "8eff5ddd7c3400401edcee32d1b0da73fc183f785105f9aa2f59367573cfff4c"
LIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
TESTS = ["Audit", "Claims", "Examples", "Inputs", "Replay"]


def require(test, msg):
    if not test:
        raise SystemExit(msg)


def read(path):
    return path.read_text(encoding="utf-8")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inventory():
    require(digest(TEX) == PAPER_HASH, "Unexpected TeX edition or line endings")
    require(digest(ROOT / "paper/LICENSE") ==
            "2144e946ad78301629cec37da18a706904bfee0ff0161c6d607353f40a1bd824",
            "Unexpected paper license")
    names = []
    section = number = 0
    for line_no, line in enumerate(read(TEX).splitlines(), 1):
        if line.startswith(r"\section{"):
            section += 1
            number = 0
        env = re.match(r"\\begin\{(theorem|lemma|corollary|proposition)\}", line)
        if env:
            number += 1
            names.append((f"{env[1]}_{section}_{number}", line_no))
    require(section == 7 and len(names) == 12, "Unexpected paper inventory")
    return names


def check():
    names = inventory()
    source = read(PROOFS / "Claims.lean")
    declarations = [(m[1], source.count("\n", 0, m.start()) + 1)
                    for m in re.finditer(r"^theorem (\w+)", source, re.M)]
    require([n for n, _ in declarations] == [n for n, _ in names],
            "Mismatch between TeX environments and Lean declarations")
    for tag in ["#check", "#print axioms"]:
        keys = re.findall(r"^" + tag + r" GammaPeriods\.Claims\.(\w+)$",
                          read(ROOT / "Claims.lean"), re.M)
        require(keys == [n for n, _ in names], f"Mismatch in {tag} tests")
    for (key, row), (_, line) in zip(names, declarations):
        print(f"{key:20} TeX {row:3}   GammaPeriods/Claims.lean {line:3}")
    files = sorted(PROOFS.rglob("*.lean"), key=lambda f: f.relative_to(ROOT).as_posix())
    root_file = ROOT / "GammaPeriods.lean"
    require(read(root_file).splitlines() ==
            ["import " + ".".join(f.relative_to(ROOT).with_suffix("").parts) for f in files],
            "Root import list is incomplete or unsorted")
    require(f"if modules != {len(files)+1} " in read(ROOT / "Audit.lean"),
            "Update expected module count in Audit.lean")
    require(f"if modules.length != {len(files)+1} " in read(ROOT / "Replay.lean"),
            "Update expected module count in Replay.lean")
    bad = re.compile(r"\b(sorry|admit|axiom|sorryAx|native_decide|unsafe|implemented_by|extern|opaque)\b")
    for f in files + [root_file] + [ROOT / (t + ".lean") for t in TESTS]:
        for i, line in enumerate(read(f).splitlines(), 1):
            if f.name == "Audit.lean" and 'throwError "Unexpected axiom ' in line:
                continue
            require(not bad.search(line), f"Review prohibited token in {f.name} line {i}")
    packages = json.loads(read(ROOT / "lake-manifest.json"))["packages"]
    require([p["rev"] for p in packages if p["name"] == "mathlib"] == [LIB]
            and f'rev = "{LIB}"' in read(ROOT / "lakefile.toml"), "Wrong mathlib pin")
    require(read(ROOT / "lean-toolchain").strip() == "leanprover/lean4:v4.34.1",
            "Wrong Lean toolchain")
    print(f"PASS | {len(names)} numbered statements | {len(files)+1} modules including root")
    print("This inventory checks names and source locations. Review the types and inputs separately.")


def check_links():
    docs = [ROOT / name for name in (
        "README.md", "COVERAGE.md", "EXTERNAL_FACTS.md", "STATEMENTS.md",
        "paper/README.md", "verification/README.md",
    )]
    count = 0
    for doc in docs:
        for href in re.findall(r"\]\(([^)]+)\)", read(doc)):
            if href.startswith(("https://", "http://", "#")):
                continue
            path, _, ref = href.partition("#")
            file = (doc.parent / path).resolve()
            require(file.is_relative_to(ROOT) and file.is_file(), f"Missing {href} in {doc.name}")
            if ref.startswith("L"):
                match = re.fullmatch(r"L(\d+)(?:-L(\d+))?", ref)
                require(match, f"Malformed line number in {href}")
                start, end = int(match[1]), int(match[2] or match[1])
                require(1 <= start <= end <= len(read(file).splitlines()), f"Bad line in {href}")
            count += 1
    print(f"PASS | {count} local documentation links")


def release_files():
    for f in ROOT.iterdir():
        if f.is_file() and f.name != "SHA256SUMS.txt" and (
            f.suffix in {".md", ".toml", ".json", ".lean"} or
            f.name in {".gitignore", ".gitattributes", "lean-toolchain"}
        ):
            yield f
    for folder in [".github", "GammaPeriods", "paper", "scripts", "verification"]:
        for f in (ROOT / folder).rglob("*"):
            if f.is_file() and "__pycache__" not in f.parts and f.suffix not in {".pyc", ".log"}:
                yield f


def verify_manifest():
    records = read(ROOT / "SHA256SUMS.txt").splitlines()
    seen = set()
    for line in records:
        expected, name = line.split("  ", 1)
        target = (ROOT / name).resolve()
        require(target.is_relative_to(ROOT) and target.is_file() and name not in seen,
                f"Invalid manifest entry {name}")
        require(expected == digest(target), f"SHA-256 mismatch for {name}")
        seen.add(name)
    actual = {p.relative_to(ROOT).as_posix() for p in release_files()}
    require(actual == seen, f"Release inventory mismatch: {sorted(actual ^ seen)}")
    print(f"PASS | verified {len(seen)} release hashes")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="Build and run all five Lean checks")
    parser.add_argument("--hashes", action="store_true", help="Check the released snapshot")
    args = parser.parse_args()
    check()
    check_links()
    subprocess.run([sys.executable, str(ROOT / "scripts/statements.py")], cwd=ROOT, check=True)
    if args.hashes:
        verify_manifest()
    if args.lean:
        for cmd in [["lake", "build"]] + [["lake", "env", "lean", t + ".lean"] for t in TESTS]:
            print("+", *cmd, flush=True)
            subprocess.run(cmd, cwd=ROOT, check=True)
        print("PASS | build and Lean checks")


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", line_buffering=True)
    main()
