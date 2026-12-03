"""Read-only analysis of public claim files; no proof or submission is produced."""
import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

PIN = "34103919f7f802709de792b07e81ce8341d39e84"
P = 52435875175126190479447740508185965837690552500527637822603658699938581184513

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("starter", type=Path)
    p.add_argument("frontier", type=Path, help="Extracted public 323893 submission")
    a = p.parse_args()
    starter = a.starter.resolve()
    assert subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=starter, text=True).strip() == PIN
    sys.path.insert(0, str(starter))
    from midnight_sha256_v5.counts import ResourceClaim
    from midnight_sha256_v5.scoring import SingleScore
    claim = json.loads((a.frontier / "claim.json").read_text())
    score = SingleScore()
    for name, edits in [
        ("public frontier", {}),
        ("one fewer query", {"query_evaluations": 24}),
        ("one fewer multiplication", {"expression_multiplications": 20}),
        ("11 fewer multiplications", {"expression_multiplications": 10}),
        ("11 fewer multiplications + extra query", {"expression_multiplications": 10, "query_evaluations": 26}),
        ("1901 hypothetical rows", {"used_rows": 1901}),
    ]:
        c = ResourceClaim(profile_id=claim["profile_id"], metrics=claim["metrics"] | edits)
        print(f"{name:44s} rows={c.metrics.used_rows} proof={score.proof_bytes(c.metrics)} work={score.prover_work(c.metrics)} score={score.score(c)}")
    key = (a.frontier / "NegacyclicDirectKey.lean").read_text()
    constants = []
    for chunk in re.findall(r"private def constants\d+ : Array Nat := #\[(.*?)\]", key, re.S):
        constants.extend(map(int, re.findall(r"\d+", chunk)))
    rows = []
    for chunk in re.findall(r"private def instructions\d+ : Array Quad := #\[(.*?)\]", key, re.S):
        for quad in re.findall(r"⟨(\d+),(\d+),(\d+),(\d+)⟩", chunk):
            tag,b,d,k = (constants[int(i)] for i in quad)
            rows.append((-tag % P,b,d,k))
    assert len(rows) == 1998 and len(constants) == 180
    def same_kernel(a,b):
        a=tuple(x%P for x in a);b=tuple(x%P for x in b)
        return (any(a)==any(b)) and (a[0]*b[1]-a[1]*b[0])%P==0
    scale = 4777723820832771693904007658356686572979566044050055143748219512667023986907
    bad_spread = 0
    for w,b,d,k in rows:
        original=(k*scale*b,k*(d-w-4))
        no_k=(scale*b,d-w-4)
        bad_spread+=not same_kernel(original,no_k)
    print(f"fixed instruction rows={len(rows)} unique controls={len(set(rows))} constant pool={len(constants)}")
    print(f"rows where unconditionally dropping kc from spread-cut changes its linear kernel: {bad_spread}")
    print("Only the unchanged public claim has a board-verified layout. All edits are counterfactual scorer inputs.")
if __name__ == "__main__":
    main()
