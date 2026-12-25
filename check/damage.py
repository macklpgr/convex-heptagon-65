"""Does the replay program reject damaged proofs?

usage: python3 damage.py [--rows N] NAME ...     (names of unsatisfiable rows of ledger65.tsv; default M2a)

The formula is written and solved. The certificate is accepted once. Then N times (default 5) each, one random step
on which the end of the proof depends is damaged in memory and the whole proof is replayed:
  drop a clause     the step is taken out
  flip a literal    one literal of the clause derived in the step changes its sign
  drop a hint       one of the clauses named as reasons is taken out
  drop an input     one clause of the formula that the proof uses is replaced by the clause "1 or not 1", which says nothing
Also the last step is cut off, and one literal of the formula file is flipped, which must change the hash.
A flipped literal can by chance give a step that is still correct. Then the replay may accept it, and rightly so.
Such a case is counted and shown, not hidden.
"""
import argparse, pathlib, random, subprocess, sys, tempfile
import replay65
from es7 import replay


def parse(line):
    x = list(map(int, line.split()))
    cut = x.index(0, 1)
    return x[0], x[1:cut], x[cut + 1:-1]


def show(name, clause, hints):
    return " ".join(map(str, [name, *clause, 0, *hints, 0])) + "\n"


def accepted(cnf, proof):
    try:
        replay(cnf, proof)
        return True
    except ValueError:
        return False


def used(proof, inputs):
    """Line numbers of the steps, and numbers of the input clauses, that the empty clause depends on."""
    line_of = {int(l.split(None, 1)[0]): n for n, l in enumerate(proof) if l.split(None, 2)[1] != "d"}
    last = next(n for n, l in enumerate(proof) if l.split(None, 2)[1] == "0")
    need, seen, steps, given = [last], {last}, [], set()
    while need:
        n = need.pop()
        if n != last: steps.append(n)
        for h in parse(proof[n])[2]:
            if h <= inputs: given.add(h)
            elif line_of[h] not in seen:
                seen.add(line_of[h])
                need.append(line_of[h])
    return last, sorted(steps), sorted(given)


if __name__ == "__main__":
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument("--rows", type=int, default=5)
    a.add_argument("names", nargs="*", default=["M2a"])
    a = a.parse_args()
    rng, bad = random.Random(65), 0
    for row in replay65.rows():
        if row["name"] not in a.names: continue
        with tempfile.TemporaryDirectory() as d:
            d = pathlib.Path(d)
            replay65.build({row["generator"]}, d)
            f, l = d / "f.cnf", d / "f.lrat"
            replay65.write(row, d, f)
            same = replay65.sha(f) == row["sha256"]
            subprocess.run(["cadical", "--seed=0", "-q", "--lrat", "--no-binary", f, l], stdout=subprocess.DEVNULL)
            cnf, proof = f.read_text().splitlines(True), l.read_text().splitlines(True)
            inputs = len(cnf) - 1
            last, steps, given = used(proof, inputs)
            good = same and accepted(cnf, proof)
            print(row["name"], "undamaged:", "equal hash, accepted" if good else "PROBLEM", flush=True)
            bad += not good
            cut = not accepted(cnf, proof[:last])
            print(row["name"], "last step cut off:", "rejected" if cut else "ACCEPTED", flush=True)
            bad += not cut

            def drop(n): return cnf, proof[:n] + proof[n + 1:]

            def flip(n):
                name, clause, hints = parse(proof[n])
                i = rng.randrange(len(clause))
                clause[i] = -clause[i]
                return cnf, proof[:n] + [show(name, clause, hints)] + proof[n + 1:]

            def hint(n):
                name, clause, hints = parse(proof[n])
                hints.pop(rng.randrange(len(hints)))
                return cnf, proof[:n] + [show(name, clause, hints)] + proof[n + 1:]

            def without(k):
                # The numbers of the other clauses must not move.
                return cnf[:k] + ["1 -1 0\n"] + cnf[k + 1:], proof
            for text, change, pool in (("drop a clause", drop, steps), ("flip a literal", flip, steps),
                                       ("drop a hint", hint, steps), ("drop an input", without, given)):
                count = sum(not accepted(*change(rng.choice(pool))) for _ in range(a.rows))
                print(row["name"], f"{text}: {count} of {a.rows} rejected", flush=True)
                bad += count < a.rows
            k = rng.randrange(1, len(cnf))
            x = cnf[k].split()
            x[0] = str(-int(x[0]))
            f.write_text("".join(cnf[:k] + [" ".join(x) + "\n"] + cnf[k + 1:]))
            differs = replay65.sha(f) != row["sha256"]
            print(row["name"], "literal flipped in the formula:", "hash differs" if differs else "SAME HASH", flush=True)
            bad += not differs
    print("Everything was rejected." if not bad else f"{bad} kinds of damage were not always rejected, see above.")
    sys.exit(bad > 0)
