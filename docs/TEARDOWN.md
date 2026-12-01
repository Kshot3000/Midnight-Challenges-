# Teardown — baseline vs verified winners

All scores recomputed locally with the pinned `scoring.py` from each
submission's own `claim.json` — every one matches the leaderboard exactly.
Winner sources are public after verification:
`https://zk.golf/api/submissions/<id>/download`

| Metric | Baseline | mitschabaude #1 | rot256 | dewi-tim |
| --- | ---: | ---: | ---: | ---: |
| **Score** | **1,000,000** | **379,402** | **393,268** | **403,399** |
| domain_rows | 8192 | 2048 | 2048 | 2048 |
| k | 13 | 11 | 11 | 11 |
| planner | Simple | Simple | Simple | Simple |
| advice_columns | 8 | 7 | 6 | 6 |
| fixed_columns | 41 | 12 | 11 | 13 |
| quotient_chunks | 4 | 4 | 4 | 4 |
| lookup_arguments | 2 | 1 | 1 | 1 |
| lookup_helpers | 2 | 1 | 1 | 1 |
| lookup_tuple_cells | 13 | 9 | 9 | 9 |
| permutation_products | 3 | 1 | 1 | 1 |
| expression_ops | 335 | 1036 | 359 | 465 |
| query_evaluations | 85 | 30 | 38 | 40 |
| expression_multiplications | 148 | 183 | 148 | 199 |
| lookup_input_tuples | 3 | 2 | 2 | 2 |
| permutation_columns | 9 | 3 | 3 | 3 |
| opened_polynomials | 59 | 24 | 22 | 24 |
| instance_queries | 2 | 1 | 1 | 1 |
| blinding_factors | 8 | 7 | 7 | 7 |
| used_rows | 1911 | 2039 | 1809 | 1809 |

Submission IDs: #1 `a048b19b-2b0b-4d3e-9905-1afd3f3c69c8`,
rot256 best `3c47b732-1151-4a43-bb79-f68d296252f9`,
dewi-tim `e886df89-b274-4042-a569-a6fcfc751b47`.

## Reading

- Baseline wastes its domain: 1,911 used rows in an 8,192-row domain.
  #1 packs 2,039 used rows into 2,040 usable rows at k=11 — nearly full.
- Every winner replaces the stock synthesis with a custom spread-limb
  design (their `SpreadMath.lean`, `V3Synth.lean`/`V4Synth.lean`,
  `Config.lean`/`V3Config.lean`): one lookup argument, one permutation
  product, one instance query.
- #1's edge over rot256 is query_evaluations (30 vs 38) and opened
  polynomials are close (24 vs 22) — proof-size terms, not raw gate count.
- Next squeeze candidates: query_evaluations below 30, opened_polynomials
  below 22, used_rows headroom at k=11, fixed_columns below 11.
