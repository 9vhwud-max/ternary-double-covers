"""Memory-limited alternative to importing Ternary.olean at once.

Run "lake build +Ternary:deps" first. From the project root run
"python scripts/check_shards.py". This visits every #print axioms line
exactly once, and checks the examples separately. Only Lean issues the
answers. Lake's .ilean metadata routes commands without parsing proofs.
CI still checks the ordinary umbrella import and the original Check.lean.
"""

import json
import os
import re
import subprocess
import sys
from functools import lru_cache
from pathlib import Path

LIB = Path(".lake/build/lib/lean/Ternary").resolve()
ROOTS = re.findall(r"(?m)^import Ternary\.(\w+)",
                   Path("Ternary.lean").read_text(encoding="utf-8"))
owners = {}
sizes = {}


@lru_cache(None)
def closure(module):
    """Read only metadata of reachable imports, not unrelated build artifacts."""
    sizes[module] = (LIB / (module + ".olean")).stat().st_size
    meta = json.loads((LIB / (module + ".ilean")).read_bytes())
    if meta["module"] != "Ternary." + module:
        raise ValueError(module)
    owners.update({name: module for name in meta["decls"]})
    deps = (closure(r[0][8:]) for r in meta["directImports"]
            if r[0].startswith("Ternary."))
    return {module}.union(*deps)


def size(group):
    return sum(sizes[x] for x in group)


def batches(cap=470_000_000):
    """First-fit decreasing. An individual import is never split."""
    groups, visited = [], set()
    for module in sorted(ROOTS, key=lambda x: -size(closure(x))):
        if module in visited:
            continue
        deps = closure(module)
        for roots, group in groups:
            if size(group | deps) < cap:
                roots.append(module)
                group.update(deps)
                break
        else:
            groups.append(([module], deps.copy()))
        visited.update(deps)
    return groups


def lean(roots, commands):
    source = "".join("import Ternary." + k + "\n" for k in roots)
    source += "\n".join(commands) + "\n"
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=str(LIB.parent))
    run = subprocess.run(["lean", "--stdin"], capture_output=True,
                         input=source.encode("utf-8"), env=env)
    print("lean --stdin:", len(roots), "imports,", len(commands), "lines, exit",
          run.returncode, file=sys.stderr, flush=True)
    if run.stderr:
        sys.stderr.buffer.write(run.stderr)
    if run.returncode:
        sys.stderr.buffer.write(run.stdout)
        raise SystemExit(run.returncode)
    return run.stdout.decode("utf-8").splitlines()


def name(line):
    return line.split()[2].replace("«", "").replace("»", "")


def main():
    text = Path("Check.lean").read_text(encoding="utf-8").splitlines()
    if text.pop(0) != "import Ternary":
        raise ValueError("Unexpected Check.lean header")
    lines = [s for s in text if s.startswith("#print axioms ")]
    examples = [s for s in text if not s.startswith("#print axioms ")]
    groups = batches()
    missing = [s for s in lines if name(s) not in owners]
    if missing:
        raise ValueError(missing)
    # The examples use the early chapters, through FiberPairMatching.
    extra = lean(ROOTS[:ROOTS.index("FiberPairMatching") + 1], examples)
    if extra:
        raise ValueError(extra)
    done = {}
    for roots, group in groups:
        pick = [i for i, line in enumerate(lines)
                if i not in done and owners[name(line)] in group]
        got = lean(roots, [lines[i] for i in pick])
        if len(pick) != len(got):
            raise ValueError((len(pick), len(got)))
        for i, value in zip(pick, got):
            if not value.startswith("'" + name(lines[i]) + "' ") or "sorryAx" in value:
                raise ValueError((i, value))
            done[i] = value
    for i in range(len(lines)):
        print(done[i])


if __name__ == "__main__":
    main()
