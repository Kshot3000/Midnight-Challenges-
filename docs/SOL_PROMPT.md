# Brief for Sol — Midnight SHA-256 challenge

> You are helping Kyle (Kshot3000) WIN the zkGolf "Midnight SHA-256"
> challenge. Work as the circuit-design / optimization seat. Muse is
> building and verifying locally on Kyle's machine — you design, analyze,
> and write Lean; Muse runs it and reports back exact build/score results.
> Do not submit anything yourself (submission needs Kyle's zkGolf API
> token, which is his alone).

## The challenge

- URL: https://zk.golf/challenges/sha256-single-score
- Pinned starter (use ONLY this pin):
  https://github.com/zksecurity/midnight-sha256-challenge/tree/34103919f7f802709de792b07e81ce8341d39e84
- Task: a Halo2 circuit in Midnight's midnight-zk that computes SHA-256 of a
  PRIVATE 24-byte message, digest published on instance column 1, proven
  sound + complete in Lean 4, with 18 certified resource counts.
- Fixed interface (cannot be redefined): Input = unit, Output = 32 digest
  bytes, Witness = the 24-byte message. Spec = Bytes(message) ∧
  SHA256.digest(message) = digest.
- You fill, in namespace `Solution.MidnightSHA256Pareto`: Config, configure,
  synthesize (returns the 32 digest cells), elaborated, k, planner — and
  prove soundness, completeness, mainCost, admitted, rowsHold, exportable,
  then assemble `checked`.
- Allowed axioms ONLY: propext, Quot.sound, Classical.choice. No native_decide.
- Pins: Lean 4.35.0, clean-midnight 17990cb9, midnight-zk 1e39c120.
  Do not upgrade any of them (verifier times out at 1200s if you do).
- Submission: Main.lean + any supporting .lean modules + claim.json,
  format resource_claim, profile_id "midnight_sha256_resources_v5".
  `claimed` in Lean and claim.json must be the SAME 18 counts.

## Exact scoring

See `docs/SCORING.md` in this repo — formula verified against the pinned
`scoring.py`. Domain_rows is the biggest lever; expression ops are cheap.

## Verified numbers (2026-12-01)

See `docs/TEARDOWN.md` — baseline 1,000,000 exact; record 379,402
(mitschabaude); rot256 393,268; dewi-tim 403,399. All winner claims
re-scored locally and exact. Winner sources are public after verification
(`https://zk.golf/api/submissions/<id>/download`) and Muse has them
downloaded and score-verified — ask for any file.

## Deliverables, in order

1. Teardown: baseline vs #1/#2/#3 mapped to the scoring formula.
2. At least 3 ranked optimization hypotheses with expected scores computed
   with the real formula, not guessed.
3. A complete candidate beating 379,402 if reachable — Main.lean
   (+ modules) and claim.json with identical 18 counts, proofs complete
   (no sorry, no extra axioms), predicted score shown.
4. If 379,402 isn't reachable yet: best provable candidate, its exact
   predicted score, and what blocks the next step.

Rules: never quote a score you didn't compute with the pinned scoring
logic; never claim a proof works unless the Lean is complete; the
relation/interface is fixed and out of bounds.
