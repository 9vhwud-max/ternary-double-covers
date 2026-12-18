"""Check the single-file adapter in a pinned Mathlib environment.

This optional script is NOT part of the main, Std-only build.  See README.md.
It never changes the upstream problem file. The caller supplies Target.lean.
"""
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

TARGET_HASH = "ec90b5ff13a20dad27cfab79d78a06dd97a8acd79376c88f7fcdfc8a216f961c"
SOLUTION = Path(__file__).resolve().parent / "lean/proofs/proposition/Solution.lean"


def run():
    if len(sys.argv) not in (2, 3) or (len(sys.argv) == 3 and sys.argv[2] != "--narrow"):
        raise SystemExit("usage: python check.py PATH/TO/Target.lean [--narrow]")
    src = Path(sys.argv[1]).read_text(encoding="utf-8")
    if sha256(src.encode()).hexdigest() != TARGET_HASH:
        raise SystemExit("Target.lean does not match the pinned statement. Review the revision.")
    if "--narrow" in sys.argv:
        head, sep, tail = src.partition("\n")
        if head != "import Mathlib":
            raise SystemExit("unexpected header")
        src = "import Mathlib.Data.Finset.Card" + sep + tail
        print("Narrow import; original declaration unchanged.", flush=True)
    version = subprocess.check_output(["lean", "--version"], text=True)
    if "version 4.35.0," not in version:
        raise SystemExit("Use the upstream Lean 4.35.0 environment for this optional check.")
    print(version.strip(), flush=True)
    with TemporaryDirectory(prefix="ternary-check-") as space:
        root = Path(space)
        # Keep the caller's working directory to preserve elan and Lake resolution.
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(filter(None, [space, env.get("LEAN_PATH")]))
        for module, content in [("Target", src), ("Solution", SOLUTION.read_text(encoding="utf-8"))]:
            file = root / (module + ".lean")
            file.write_bytes(content.encode())
            subprocess.run(["lean", "-R", space, "-o", str(file.with_suffix(".olean")),
                            str(file)], env=env, check=True)
        report = subprocess.check_output(
            ["lean", "--stdin"], env=env, encoding="utf-8",
            input="import Solution\n#check wishpool_disproof\n#print axioms wishpool_disproof\n")
        print(report, end="")
        if "depends on axioms: [propext, Classical.choice, Quot.sound]" not in report:
            raise SystemExit("Review the axiom list.")


if __name__ == "__main__":
    run()
