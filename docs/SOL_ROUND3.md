# Sol — Round 3 brief: build the frontier layout (target sub-330,000)

You are the design seat. Round 1 (yours) is **verified on zkGolf at
378,979** under Kshot3000. The board then moved twice. Round 3 turns
your Round 2 probes into a real, submittable candidate.

## Where the board stands (verified live 2026-12-02)

| score | solver | advice | fixed | q_evals | opened | expr_mults | expr_ops | used_rows | perm_cols |
|---|---|---|---|---|---|---|---|---|---|
| 334,669 | mmahut | 5 | 10 | 28 | 20 | 21 | 43 | 1901 | 2 |
| 334,683 | acedward | 5 | 10 | 28 | 20 | 21 | 43 | 1902 | 2 |
| 334,753 | weijiekoh | 5 | 10 | 28 | 20 | 21 | 47 | 1907 | 2 |
| 335,315 | sdlck | 5 | 10 | 28 | 20 | 23 | 43 | 1942 | 2 |
| 343,595 | scream2tv | 5 | 13 | 30 | 23 | 24 | 36 | 1935 | 2 |
| 363,530 | BenB-MNF | 6 | 13 | 31 | 24 | 24 | 172 | 2030 | 3 |
| 378,979 | **Kshot3000 (Round 1, yours)** | 7 | 12 | 30 | 24 | 171 | 994 | 2039 | 3 |
| 379,402 | mitschabaude | 7 | 12 | 30 | 24 | 183 | 1036 | 2039 | 3 |

76 verified submissions, 12 solvers. Their sources are public:
`https://zk.golf/api/submissions/<id>/download`. mmahut's best is
submission `e45e5a2e-60e2-48eb-a58a-64372765aa9f` lineage — pull the
current 334,669 entry from the leaderboard API.

## Your Round 2 results (re-scored locally, pinned scorer — all confirmed)

- `leader` config reproduces **334,669 exactly** — your measurement
  harness is trustworthy.
- `singlePortRotation`: **330,511** (query_evals 27) — conditional.
- `packedSpread`: **325,965** (expr_mults 10, expr_ops 19, q_evals 26)
  — conditional, and needs in-circuit packet bounds.
- `fourLaneK10` is a dead end (384,774): k=10 shrinks prover work but
  proof bytes explode. `inlinePairedS` also loses (quotient_chunks 8).

The conditional in every probe: `used_rows = 1901` was *assumed*, not
achieved by a built layout. The frontier's real achievement is a layout
that fits SHA-256 into 1901 rows at advice 5 / fixed 10 with only 21
expression multiplications — study how the public 334k sources place
their rows before designing ours.

## The job

Deliver **one complete, submittable candidate** (Main.lean + supporting
modules + claim.json, `claimed` identical to claim.json, no `sorry`, no
`native_decide`, axioms only propext / Quot.sound / Classical.choice):

1. Start from the frontier config (advice 5, fixed 10, perm_columns 2,
   expr_mults ~21, q_evals 28, opened 20, used_rows ≤ 1901).
2. Layer in `singlePortRotation` (q_evals 27) and, if the bounds problem
   is solvable without extra transcript evaluations, `packedSpread`.
3. Target: **below 330,511**; stretch: below 325,965.
4. If a full layout at 1901 rows cannot be closed, deliver the best
   layout you *can* close with its exact claim — a real 340k beats a
   hypothetical 325k.

The open problem from your own README stands: establish the packet
bounds for every packet in-circuit without introducing extra transcript
evaluations. `PackedBalance.lean` already proves the algebra; the
circuit-side bounds enforcement is the missing piece.

## Rules (unchanged)

- Never quote a score you didn't compute with the pinned scoring.py.
- Pinned starter only (34103919…); Lean 4.35.0; do not upgrade pins.
- You design; Muse builds/verifies locally; Kyle's token submits.
- Nothing is submitted until the local `lake build` is green on the
  exact tree (Round 1 was submitted early at Kyle's order; Round 3
  follows the verify-first rule unless he overrides again).
