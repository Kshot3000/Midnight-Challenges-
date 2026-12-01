# Midnight Challenges

My working repo for the zkGolf **Midnight SHA-256** challenge.

## The challenge

- **Challenge:** https://zk.golf/challenges/sha256-single-score
- **Pinned starter:** https://github.com/zksecurity/midnight-sha256-challenge/tree/34103919f7f802709de792b07e81ce8341d39e84
- **Announcement:** https://x.com/midnightfdn/status/2127715662923550794 — my reply: https://x.com/kshot9000/status/2127873506125705342

Build a Halo2 circuit for Midnight's midnight-zk that computes SHA-256 of a
**private 24-byte message** (digest published on instance column 1), prove it
sound and complete in Lean 4, and certify 18 resource counts. Score weights
modeled proof bytes and prover work equally against the stock circuit.
Lower is better.

## Scoreboard (verified locally, 2026-12-01)

| Entry | Score | Notes |
| --- | ---: | --- |
| Stock baseline (par) | 1,000,000 | `examples/baseline`, re-scored with pinned `scoring.py` — exact |
| Record — mitschabaude | 379,402 | k=11, domain 2048, advice 7, fixed 12, opened 24, query_evals 30 |
| rot256 | 393,268 | k=11, advice 6, fixed 11, expr_ops 359 |
| dewi-tim | 403,399 | k=11, advice 6, fixed 13 |

All winner claim.json files were re-scored with the pinned scoring code and
match the leaderboard exactly.

## How the winners did it (so far)

- Pack the circuit into **k = 11 (2,048 rows)** instead of the baseline's
  k = 13 (8,192 rows for only 1,911 used rows). Simple planner, same as baseline.
- Custom spread-limb SHA-256 synthesis (`SpreadMath` / `V3Synth` / `V4Synth`
  in their sources): **1 lookup argument** (baseline: 2), **1 permutation
  product** (baseline: 3), instance queries 2 → 1.
- Trade expression ops freely — they're cheap in the scoring formula
  (the record holder wins with expr_ops 1036 vs baseline 335).

See `docs/SCORING.md` for the exact formula and `docs/TEARDOWN.md` for the
metric-by-metric comparison.

## Rules of the challenge

- Fixed interface — the relation cannot be redefined: Input = unit,
  Output = 32 digest bytes, Witness = the 24-byte message.
- Allowed axioms only: `propext`, `Quot.sound`, `Classical.choice`.
  No `native_decide`.
- Pins: Lean 4.35.0, clean-midnight `17990cb9`, midnight-zk `1e39c120`.
- Submission: `Main.lean` + supporting `.lean` modules + `claim.json`
  (format `resource_claim`, profile `midnight_sha256_resources_v5`);
  `claimed` in Lean and claim.json must be identical.

## Status

- [x] Pinned starter cloned, Lean 4.35.0 toolchain installed
- [x] Baseline + winner claims re-scored locally (all exact)
- [x] Top verified submissions downloaded and studied
- [ ] Baseline `lake build` green locally (Mathlib cache done — 9,031 files;
  build in progress)
- [ ] First candidate beating 379,402
- [ ] Submission (needs my zkGolf API token — account step is mine alone)

## Layout

- `docs/SCORING.md` — exact scoring formula from the pinned repo, with levers
- `docs/TEARDOWN.md` — baseline vs winners, metric by metric
- `docs/SOL_PROMPT.md` — the brief given to Sol (verifier/builder seat)
- `submission/` — our candidate (Main.lean + modules + claim.json) when ready
