"""Reproduce the Lean and C++ checks. No network access or third-party Python packages."""

import argparse
import hashlib
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
MODULES = ("Packing", "Lower", "Bounds", "Sparse", "Exact", "Replay", "Grid")
CYCLE_SHA256 = "e06854f6281fcb41e851a852cd1c815e0b4dd0c8a809478e411c237b6f26e348"


def run(*args, **kwargs):
    return subprocess.run(args, check=True, **kwargs)


def build_lean(tmp):
    os.environ["LEAN_PATH"] = str(tmp)
    run("lean", "--version")
    for name in MODULES:
        result = run("lean", "-DwarningAsError=true", "-o", tmp / f"{name}.olean",
                     "-c", tmp / f"{name}.c", ROOT / "lean" / f"{name}.lean",
                     stdout=subprocess.PIPE, text=True)
        print(result.stdout, end="", flush=True)
        if "sorryAx" in result.stdout:
            raise ValueError(f"Incomplete proof in {name}")
    run("leanc", "-O3", "-o", tmp / "replay", tmp / "Exact.c", tmp / "Replay.c")
    run("leanc", "-O3", "-o", tmp / "grid", tmp / "Grid.c")


def cycle_check(tmp, supplied):
    compiler = os.environ.get("CXX", "c++")
    if supplied is None:
        cert = tmp / "cycle.bin"
        run(compiler, "-std=c++20", "-O3", ROOT / "cert/produce.cpp", "-o", tmp / "produce")
        with cert.open("wb") as stream:
            run(tmp / "produce", stdout=stream)
    else:
        cert = supplied

    digest = hashlib.sha256(cert.read_bytes()).hexdigest()
    print("Cycle certificate SHA-256:", digest, flush=True)
    if digest != CYCLE_SHA256:
        raise ValueError("Certificate differs from the published run")

    # The census independently reconstructs the required assignments.
    run(compiler, "-std=c++20", "-O3", ROOT / "cert/census.cpp", "-o", tmp / "census")
    run(tmp / "census", cert)

    # A deliberately invalid pivot at the first root must be rejected.
    with cert.open("rb") as stream:
        (tmp / "mutant").write_bytes(stream.read(30) + bytes([252, 253]))
    bad = subprocess.run([tmp / "replay", tmp / "mutant"], stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True)
    if bad.returncode == 0 or "refutation failed at root 0" not in bad.stdout:
        raise ValueError("Corruption test failed: " + bad.stdout)
    print("Corrupted first pivot rejected.", flush=True)
    run(tmp / "replay", cert)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, help="Reuse a downloaded cycle.bin")
    args = parser.parse_args()
    cert = args.certificate.resolve() if args.certificate else None
    os.chdir(ROOT / "lean")
    with TemporaryDirectory() as work:
        tmp = Path(work)
        build_lean(tmp)
        run(tmp / "grid")
        cycle_check(tmp, cert)
    print("Checks passed. See README.md for the scope of the formal proofs.")


if __name__ == "__main__":
    main()
