# Scoring — Midnight SHA-256 (single score)

Source: `midnight_sha256_v5/scoring.py` at pin
`34103919f7f802709de792b07e81ce8341d39e84`. Verified by running it locally:
baseline claim = **1,000,000** exactly; `examples/min-degree` = 1,134,174;
`examples/rows-gate` = 1,004,325 (both teaching examples, both *worse*).

## Formula

```
score = floor( 500,000 × ( proof_bytes / 3,856 + prover_work / 116,218,745 ) )
```

### proof_bytes

```
proof_bytes = 32 × query_evaluations
  + commitment_bytes(advice_columns + lookup_arguments)
  + commitment_bytes(lookup_arguments + lookup_helpers
                     + permutation_products + additive_arguments)
  + 52 × (quotient_chunks + 2)

commitment_bytes(c) = 4 + 48c   (0 if c = 0)
```

### prover_work (dominant terms)

- FFT terms in `domain_rows n` (with `k = log2 n`) — **domain size is the
  single biggest lever**.
- MSM terms in `advice_columns × min(n, used_rows + blinding + 1)` and in `n`.
- `expression_multiplications × extended_domain`,
  where `extended = n << bit_length(quotient_chunks − 1)`.
- `n × (opened_polynomials + query_evaluations + instance_queries)`.
- Lookup/permutation algebra on the extended domain.

## Levers, ranked

1. **domain_rows** 8192 → 2048 (k 13 → 11) — every winner does this.
2. advice / fixed columns, permutation products & columns.
3. opened_polynomials, query_evaluations (also 32 pts of proof_bytes each),
   instance_queries.
4. Expression ops are cheap — spend them to buy the above down.
