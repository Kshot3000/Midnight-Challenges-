# Round 3 frontier review — research only, not a candidate

2026-12-03. No submission or replacement of Round 1. The challenge board
changed from 334,669 to **323,893** (mmahut, submission
`c2468fb3-fabc-4cad-ba6b-3612f86c6234`) during this work. The 334,669
reference is `2383e067-e65f-4a16-a9fd-04f81a66c474`; the older archive
ID in the Round 3 brief is not that exact entry. The public archives
are inputs to a read-only review, not our candidate.

## Reproduction

Use exact starter `34103919f7f802709de792b07e81ce8341d39e84`, Lean 4.35.0
and the supplied dependency lock. Extract the public submission archive
from https://zk.golf/api/submissions/c2468fb3-fabc-4cad-ba6b-3612f86c6234/download
into a separate directory called frontier (the directory containing its
claim.json). Then:

```sh
python starter/scoring.py frontier/claim.json
python starter/scoring.py submission/claim.json
python experiments/round2/score-probes.py starter
python experiments/round3/frontier-review.py starter frontier
```

Observed results in `observed.txt`: pinned scorer 323893 for the public
frontier, 334669 for the previous public frontier, 378979 for our
unchanged Round 1. The conditional Round 2 330511 and 325965 reproduce
from the saved configuration measurements, not a newly compiled full
circuit. The scripts do not attest proof validity.

## Design direction from exact source

The newer public layout's `NegacyclicDirectConfig.lean` has 5 advice,
10 fixed, 2 permutation columns, 25 query evaluations, 20 opened
polynomials, 21 multiplications, 4 quotient chunks, 2022 used rows.
Its key uses 3996 alternating slots in 1998 instruction rows and
only one bus-port rotation, with a fixed tag-dependent lookup map.
That is an actual layout, not the 1901-row premise of the earlier probe.

The pinned score shows that shaving one query at the same other counts
is much more valuable than a multiplication. Saving 11 multiplications
but adding one query loses relative to the current frontier. Shrinking
rows from 2022 to 1901 alone would also save less than a query.
These are explicitly counterfactual score inputs, not achieved counts.

An exact finite-field check of all 1998 fixed instruction rows
(163 distinct control tuples) shows that simply canceling the spread
cut's fixed `kc` factor changes the linear constraint kernel on 1463
rows. A zero fixed multiplier is an intentional disable, not an
invertible factor. Do not make that rewrite. The script compares
zero/nonzero status and determinant of the two coefficient vectors
over the BLS12-381 scalar field; it does not infer that a changed
constraint is satisfiable together with the remaining circuit.

Next implementation gate: construct our own alternating single-bus
schedule, prove plain/spread recurrences on every active slot, and
prove that the existing lookup and start/end conditions bound signed
packets before applying the Round 2 unpack lemma. For a radix R and
field modulus p require |plain| < R and
|plain + R*spread| < p, not merely that a field element has a
representative. Do not assume a packet bound from an honest witness.
Prove equality of the job's SHA-256 input/output semantics, actual
layout admissibility, and exact resources before writing claim.json.
Use public sources as references with attribution; do not file an
unchanged public entry as our own.

## Build status

Lean 4.35.0 was obtained. The pinned dependency cache attempt exhausted
the 20 GB workspace filesystem: 6867 cache entries decompressed, 2164
decompressions failed, with explicit ENOSPC. A narrowed import-cache
attempt still included almost the entire Mathlib import graph and was
stopped to avoid exhausting the filesystem again. Full candidate
`lake build` has NOT passed. There is no new submittable candidate,
no new `claimed` vector, and no candidate score. Round 1 remains the
known verified artifact. A machine with adequate space must build the
exact candidate after the layout and proofs are complete. Nothing was
submitted.
