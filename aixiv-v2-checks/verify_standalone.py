#!/usr/bin/env python3
"""Standalone verification harness for the three aiXiv v2 Lean 4 formalizations.

Assembles an isolated standalone workspace matching each paper's supplement ZIP,
verifies SHA-256 integrity against the pinned proof commit 360d222, audits Lean
code for forbidden constructs, builds the module(s), runs statement checks and
axiom verification, and replays compiled modules with leanchecker.
"""

from __future__ import annotations

import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

EXPECTED_SHA256 = {
    "lean-toolchain": "3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71",
    "lakefile.toml": "ca8af4de51cd761e0081631deeb27beb1f429bfffac6c7daf154cc30fca32797",
    "lake-manifest.json": "d8fd509c485eefe7ba4536aa7f419147920bf6a4991b9598420d2bdb602341ac",
    "JspBounties/Erdos365.lean": "56d8881de010dd1cfedc569dd205e410356f062f853174a3a946cc250d94f33d",
    "JspBounties/Erdos939.lean": "8477ad339e665233229f84210541fdf3e2654f3fdca516d40e7d1bf916c42ccb",
    "JspBounties/Erdos885.lean": "652df654369c775e8afd8df238009a41ff5a2e2a1edce52f8da85a71ad4080d3",
    "JspBounties/Erdos348.lean": "f8d41785914e4ddfabce3f5227248e2f7cc8eefccb6c48499e3e9c2afb6884a9",
    "checks/Check365.lean": "fb56736aa7e1e7512489486a304aed800a5123489de85d5d1e97ebbc7e82c54a",
    "checks/Check939.lean": "47a4459b6c9868e687f23a3653d8d85ce6109ff560038bf9e3926ce4599dc884",
    "checks/Check885.lean": "d2a8b5ea2391a193fe9a93013d09bf8ba2fa75d2d7153d4b5be1e77b3edcd0d4",
    "checks/Check348.lean": "ca8b5a7b1513be003337e52cf0b327d870e38481e6f076127109c9ac924e4951",
}

PAPERS = {
    "2610.02673": {
        "modules": ["Erdos365", "Erdos939"],
        "checks": [
            (
                "Check365.lean",
                [
                    "'Paper365.paper_infinite_pairs' depends on axioms: [propext, Classical.choice, Quot.sound]",
                    "'Paper365.paper_golomb' depends on axioms: [propext, Classical.choice, Quot.sound]",
                ],
            ),
            (
                "Check939.lean",
                [
                    "'Paper939.paper_noncube_triples' depends on axioms: [propext, Classical.choice, Quot.sound]",
                ],
            ),
        ],
    },
    "2610.02674": {
        "modules": ["Erdos885"],
        "checks": [
            (
                "Check885.lean",
                [
                    "'Paper885.paper_two_numbers' depends on axioms: [propext, Classical.choice, Quot.sound]",
                ],
            ),
        ],
    },
    "2610.02675": {
        "modules": ["Erdos348"],
        "checks": [
            (
                "Check348.lean",
                [
                    "'Paper348.paper_classification' depends on axioms: [propext, Classical.choice, Quot.sound]",
                ],
            ),
        ],
    },
}


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def strip_lean_comments(text: str) -> str:
    """Remove Lean block comments /- ... -/ (nested) and line comments -- ..."""
    out = []
    i = 0
    n = len(text)
    depth = 0
    in_string = False
    while i < n:
        if depth > 0:
            if text[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif text[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
        elif in_string:
            if text[i] == "\\" and i + 1 < n:
                i += 2
            elif text[i] == '"':
                in_string = False
                i += 1
            else:
                i += 1
        else:
            if text[i : i + 2] == "/-":
                depth = 1
                i += 2
            elif text[i : i + 2] == "--":
                while i < n and text[i] != "\n":
                    i += 1
            elif text[i] == '"':
                in_string = True
                i += 1
            else:
                out.append(text[i])
                i += 1
    return "".join(out)


def static_audit(path: Path) -> None:
    code = strip_lean_comments(path.read_text(encoding="utf-8"))
    forbidden = [
        (r"\bsorry\b", "sorry"),
        (r"\badmit\b", "admit"),
        (r"\bnative_decide\b", "native_decide"),
        (r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b", "custom axiom declaration"),
    ]
    for pattern, label in forbidden:
        m = re.search(pattern, code)
        if m:
            raise AssertionError(f"Forbidden construct ({label}) found in {path}: {m.group(0)!r}")


def run_cmd(cmd: list[str], cwd: Path) -> str:
    print(f"+ {' '.join(cmd)}", flush=True)
    res = subprocess.run(
        cmd,
        cwd=str(cwd),
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        check=False,
    )
    print(res.stdout, end="", flush=True)
    if res.returncode != 0:
        raise RuntimeError(f"Command failed (exit {res.returncode}): {' '.join(cmd)}")
    return res.stdout


def verify_paper(repo_root: Path, paper_id: str) -> None:
    spec = PAPERS[paper_id]
    with tempfile.TemporaryDirectory(prefix=f"aixiv-{paper_id}-") as tmp:
        work = Path(tmp)
        (work / "JspBounties").mkdir()
        (work / "checks").mkdir()

        for cfg in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
            dst = work / cfg
            shutil.copy2(repo_root / cfg, dst)
            actual = sha256_file(dst)
            assert actual == EXPECTED_SHA256[cfg], f"SHA-256 mismatch for {cfg}: {actual}"

        for mod in spec["modules"]:
            rel = f"JspBounties/{mod}.lean"
            dst = work / rel
            shutil.copy2(repo_root / rel, dst)
            actual = sha256_file(dst)
            assert actual == EXPECTED_SHA256[rel], f"SHA-256 mismatch for {rel}: {actual}"
            static_audit(dst)

        for chk_name, _ in spec["checks"]:
            rel = f"checks/{chk_name}"
            dst = work / rel
            shutil.copy2(repo_root / "aixiv-v2-checks" / chk_name, dst)
            actual = sha256_file(dst)
            assert actual == EXPECTED_SHA256[rel], f"SHA-256 mismatch for {rel}: {actual}"
            static_audit(dst)

        print(f"SHA-256 integrity and static audit passed for aiXiv:{paper_id}", flush=True)

        run_cmd(["lake", "exe", "cache", "get"], cwd=work)

        targets = [f"+JspBounties.{mod}" for mod in spec["modules"]]
        run_cmd(["lake", "build", *targets], cwd=work)

        for chk_name, expected_lines in spec["checks"]:
            out = run_cmd(["lake", "env", "lean", "-j1", f"checks/{chk_name}"], cwd=work)
            if "sorryAx" in out or "Lean.ofReduceBool" in out or "Lean.trustCompiler" in out:
                raise AssertionError(f"Disallowed axiom detected in {chk_name} output")
            for line in expected_lines:
                if line not in out:
                    raise AssertionError(f"Missing expected axiom line in {chk_name}: {line}")

        for mod in spec["modules"]:
            run_cmd(["lake", "env", "leanchecker", f"JspBounties.{mod}"], cwd=work)

        print(f"ALL CHECKS PASSED for aiXiv:{paper_id}", flush=True)


def main() -> int:
    if len(sys.argv) != 2 or sys.argv[1] not in PAPERS:
        print(f"Usage: {sys.argv[0]} <{'|'.join(PAPERS.keys())}>", file=sys.stderr)
        return 2
    repo_root = Path(__file__).resolve().parent.parent
    verify_paper(repo_root, sys.argv[1])
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
