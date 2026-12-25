"""Check the formulas that 65 needs beyond the 168 of ledger.tsv.

usage: python3 replay65.py [-j WORKERS] [--hash] [GROUP or NAME ...]

For each row of ledger65.tsv: write the formula, compare its hash with the ledger, solve it with CaDiCaL.
  unsatisfiable rows   the certificate is replayed with es7.py
  satisfiable rows     (controls) the model is tested against every clause of the file

Groups: new control second second-control bound44
Without an argument, all groups except bound44 are checked. The 62 formulas of bound44 need Lean to be written, and
solving all of them takes days, so ask for single ones by name, for example S23_3.
--hash only writes the formulas and compares the hashes.
"""
import argparse, hashlib, json, os, pathlib, shutil, subprocess, sys, tempfile, threading
from concurrent.futures import ThreadPoolExecutor

here = pathlib.Path(__file__).resolve().parent
env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")


def rows():
    lines = (here / "ledger65.tsv").read_text().splitlines()
    return [dict(zip(lines[0].split("\t"), l.split("\t"))) for l in lines[1:]]


def build(generators, d):
    """Compile what is needed into the directory d, so that nothing is written into this folder."""
    if "two_sides" in generators:
        subprocess.run(["c++", "-std=c++17", "-O2", here / "new/two_sides.cpp", "-o", d / "two_sides"], check=True)
    if "write44" in generators:
        shutil.copytree(here / "bound44", d / "lean", ignore=shutil.ignore_patterns(".lake"))
        subprocess.run(["lake", "build"], cwd=d / "lean", check=True, stdout=subprocess.DEVNULL)


def write(row, d, cnf):
    params = row["parameters"].split()
    cmd = {"one_side": [sys.executable, here / "new/one_side.py", cnf, *params],
           "two_sides": [d / "two_sides", *params, cnf],
           "second": [sys.executable, here / "second/second.py", *params, cnf],
           "write44": [d / "lean/.lake/build/bin/write44", *params, cnf]}[row["generator"]]
    subprocess.run(cmd, check=True, env=env, stderr=subprocess.DEVNULL)


def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while b := f.read(1 << 22):
            h.update(b)
    return h.hexdigest()


def model_holds(cnf, output):
    """Does the assignment printed by the solver satisfy every clause?"""
    true = {int(x) for l in output.splitlines() if l[:2] == "v " for x in l[2:].split()} - {0}
    if any(-x in true for x in true):
        return False
    with open(cnf) as f:
        head = f.readline().split()
        count = 0
        for line in f:
            clause = line.split()
            if clause[-1] != "0" or not any(int(x) in true for x in clause[:-1]):
                return False
            count += 1
    return count == int(head[3])


def check(row, d, only_hash=False):
    """Returns (good, text)."""
    with tempfile.TemporaryDirectory(dir=d) as t:
        cnf, lrat = pathlib.Path(t, "f.cnf"), pathlib.Path(t, "f.lrat")
        write(row, d, cnf)
        want = row["sha256"]
        if sha(cnf) != want:
            return False, "the formula differs from the ledger"
        if only_hash:
            return True, "equal hash"
        p = subprocess.run(["cadical", "--seed=0", "-q", "--lrat", "--no-binary", cnf, lrat], capture_output=True, text=True)
        verdict = {10: "satisfiable", 20: "unsatisfiable"}.get(p.returncode, "no answer")
        if verdict != row["expected"]:
            return False, f"the solver says: {verdict}"
        if verdict == "satisfiable":
            good = model_holds(cnf, p.stdout)
            return good, "satisfiable, the model satisfies every clause" if good else "the model is wrong"
        r = subprocess.run([sys.executable, "-I", here / "es7.py", "replay", cnf, lrat], capture_output=True, text=True)
        r = json.loads(r.stdout) if r.returncode == 0 else {}
        if r.get("unsat_verified") is not True or r.get("cnf_sha256") != want:
            return False, "certificate rejected"
        return True, f"unsatisfiable, certificate accepted, {r['derived_clauses']} steps"


if __name__ == "__main__":
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument("-j", type=int, default=2)
    a.add_argument("--hash", action="store_true")
    a.add_argument("what", nargs="*")
    a = a.parse_args()
    every = rows()
    unknown = [w for w in a.what if not any(w in (r["group"], r["name"]) for r in every)]
    if unknown:
        sys.exit(f"not in ledger65.tsv: {' '.join(unknown)}")
    todo = [r for r in every if (r["group"] in a.what or r["name"] in a.what if a.what else r["group"] != "bound44")]
    lock, bad = threading.Lock(), 0
    with tempfile.TemporaryDirectory() as d, ThreadPoolExecutor(a.j) as pool:
        d = pathlib.Path(d)
        build({r["generator"] for r in todo}, d)

        def one(r):
            global bad
            good, text = check(r, d, a.hash)
            with lock:
                bad += not good
                print(r["group"], r["name"], text if good else f"FAILED: {text}", flush=True)
        list(pool.map(one, todo))
    print(f"{len(todo) - bad} of {len(todo)} rows as recorded.")
    sys.exit(bad > 0)
