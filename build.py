#!/usr/bin/env python3
"""Serial, read-only Mathlib-cache Lean 4.35.0 compiler & axiom/sorry auditor.
NEVER downloads or rebuilds Mathlib (preserves disk space & RAM).
Usage:
  python3 build.py                # compile all topo-ordered modules
  python3 build.py Foo/Bar.lean   # compile specific file(s)
  python3 build.py --audit        # compile all + check zero sorry/admit/axiom/native_decide/unsafe + Audit.lean
"""
import os, re, sys, time, subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PKG = "ZhukCSP"
LEAN = Path(os.environ.get("LEAN_BIN", str(Path.home() / ".elan/toolchains/leanprover--lean4---v4.35.0/bin/lean")))
MATHLIB = Path(os.environ.get("MATHLIB_ROOT", str(Path.home() / ".cache/lean-research/4.35.0/mathlib4")))
OUT_LIB = ROOT / "build" / "lib" / "lean"
OUT_LIB.mkdir(parents=True, exist_ok=True)

def make_env():
    libs = [OUT_LIB, MATHLIB / ".lake/build/lib/lean"]
    libs.extend(sorted(MATHLIB.glob(".lake/packages/*/.lake/build/lib/lean")))
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join(str(p) for p in libs if p.exists())
    return env

def discover_modules():
    src = ROOT / PKG
    if not src.exists():
        return []
    files = sorted(src.rglob("*.lean"))
    root_file = ROOT / f"{PKG}.lean"
    if root_file.exists():
        files.append(root_file)
    mod_to_file = {}
    for f in files:
        rel = f.relative_to(ROOT).with_suffix("")
        mod_to_file[".".join(rel.parts)] = f
    deps = {}
    imp_re = re.compile(rf"^\s*import\s+({PKG}(?:\.[A-Za-z0-9_']+)*)", re.M)
    for mod, f in mod_to_file.items():
        txt = f.read_text(encoding="utf-8")
        deps[mod] = [m for m in imp_re.findall(txt) if m in mod_to_file and m != mod]
    order, perm, temp = [], set(), set()
    def visit(m):
        if m in perm: return
        if m in temp: raise RuntimeError(f"Import cycle involving {m}")
        temp.add(m)
        for d in sorted(deps[m]): visit(d)
        temp.remove(m); perm.add(m); order.append(mod_to_file[m])
    for m in sorted(mod_to_file): visit(m)
    return order

def strip_comments(txt):
    out = []
    i, n, depth = 0, len(txt), 0
    while i < n:
        if depth == 0 and txt[i:i+2] == "--":
            j = txt.find("\n", i)
            i = n if j < 0 else j
        elif txt[i:i+2] == "/-":
            depth += 1; i += 2
        elif depth > 0 and txt[i:i+2] == "-/":
            depth -= 1; i += 2
        elif depth == 0:
            out.append(txt[i]); i += 1
        else:
            i += 1
    return "".join(out)

FORBIDDEN = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial)\b")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def check_umbrella(files):
    modules = {".".join(f.relative_to(ROOT).with_suffix("").parts): f for f in files}
    seen = set()
    pending = [PKG]
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        source = strip_comments(modules[name].read_text(encoding="utf-8"))
        pending.extend(re.findall(rf"^\s*import\s+({PKG}\.[\w.']+)", source, re.MULTILINE))
    return sorted(modules.keys() - seen)

def compile_file(f: Path, env: dict):
    rel = f.relative_to(ROOT).with_suffix("")
    mod = ".".join(rel.parts)
    olean = OUT_LIB / rel.with_suffix(".olean")
    olean.parent.mkdir(parents=True, exist_ok=True)
    t0 = time.time()
    cmd = [str(LEAN), "-DwarningAsError=true", f"--root={ROOT}", "-o", str(olean), str(f)]
    r = subprocess.run(cmd, cwd=ROOT, env=env, capture_output=True, text=True)
    dt = time.time() - t0
    if r.returncode != 0:
        print(f"FAIL {mod} ({dt:.2f}s):\n{r.stdout}\n{r.stderr}")
        return False
    warn = (r.stdout + r.stderr).strip()
    tag = "OK" if not warn else "OK (warn)"
    print(f"{tag:12s} {mod:48s} {dt:5.2f}s")
    if warn:
        for line in warn.splitlines()[:12]:
            print(f"    | {line}")
    return True

def main():
    started = time.monotonic()
    args = sys.argv[1:]
    audit = "--audit" in args
    targets = [ROOT / a for a in args if not a.startswith("-")]
    if not targets:
        targets = discover_modules()
    if not targets:
        print("No .lean files found yet.")
        return 0
    env = make_env()
    for f in targets:
        if not compile_file(f, env):
            return 1
    if audit:
        bad = 0
        modules = discover_modules()
        audit_file = ROOT / "Audit.lean"
        if not audit_file.exists():
            print("AUDIT FAIL: missing Audit.lean")
            return 2
        missing = check_umbrella(modules)
        if missing:
            print(f"AUDIT FAIL: umbrella misses {missing}")
            bad += 1
        audit_sources = modules + [audit_file]
        for f in audit_sources:
            code = strip_comments(f.read_text(encoding="utf-8"))
            code = re.sub(r"#print\s+axioms\b", "", code)
            hits = FORBIDDEN.findall(code)
            if hits:
                print(f"AUDIT FAIL {f.relative_to(ROOT)}: forbidden tokens {sorted(set(hits))}")
                bad += 1
        if audit_file.exists():
            r = subprocess.run([str(LEAN), "-DwarningAsError=true", f"--root={ROOT}", str(audit_file)], cwd=ROOT, env=env, capture_output=True, text=True)
            print("=== Audit.lean (#print axioms) ===")
            print(r.stdout.strip())
            if r.stderr.strip(): print(r.stderr.strip())
            if r.returncode != 0:
                bad += 1
            # Lean permits primes in identifiers and can wrap axiom lists across lines.
            entries = list(re.finditer(
                r"^'([^\n]+?)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
                r.stdout, re.MULTILINE))
            audit_source = strip_comments(audit_file.read_text(encoding="utf-8"))
            commands = re.findall(r"^\s*#print(?:\s+axioms|_private_axioms)\s+", audit_source, re.MULTILINE)
            enumerations = re.findall(r"^PUBLIC_THEOREMS (\d+)$", r.stdout, re.MULTILINE)
            public_count = int(enumerations[0]) if len(enumerations) == 1 else 0
            if not public_count or len(entries) != len(commands) + public_count:
                print(f"AUDIT FAIL: {len(entries)} reports, {len(commands)} explicit commands, {public_count} enumerated public theorems")
                bad += 1
            union = set()
            for entry in entries:
                names = {x.strip() for x in (entry.group(2) or "").split(",") if x.strip()}
                union.update(names)
                extra = names - ALLOWED_AXIOMS
                if extra:
                    print(f"AUDIT FAIL non-standard axioms: {extra} in {entry.group(1)}")
                    bad += 1
        if bad:
            print(f"AUDIT FAILED ({bad} issues)")
            return 2
        sources = [f.read_text(encoding="utf-8") for f in modules]
        named = sum(len(re.findall(r"\b(?:theorem|lemma)\s+[\w'«]", strip_comments(s))) for s in sources)
        loc = sum(len(s.splitlines()) for s in sources)
        print(f"AUDIT PASS: {len(modules)-1} library modules + umbrella, {named} named source theorems/lemmas, {loc} Lean lines.")
        print(f"{len(entries)} axiom reports, including all {public_count} public theorem constants. Axiom union: {sorted(union)}.")
        print(f"0 warnings, 0 forbidden tokens. Elapsed: {time.monotonic()-started:.2f} s.")
    return 0

if __name__ == "__main__":
    sys.exit(main())
