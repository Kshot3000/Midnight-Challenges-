# Midnight SHA-256 configuration experiments

The modules measure alternative Halo2 configurations and prove three local algebraic facts. A submission needs an implemented SHA-256 layout, the fixed challenge interface, and the full checked proof. This archive contains the configuration evidence for our Round 2 report.

Use the [pinned challenge starter](https://github.com/zksecurity/midnight-sha256-challenge/tree/34103919f7f802709de792b07e81ce8341d39e84) with the `lean-toolchain` and dependency pins it specifies. Run the Lean commands from the starter checkout. Point `experiment_dir` to the absolute directory where the files are extracted.

```sh
lake build Challenge.MidnightSHA256Pareto.WorkResources
lake env lean -DautoImplicit=false "$experiment_dir/ConfigProbe.lean" > "$experiment_dir/rerun.json"
lake env lean -DautoImplicit=false "$experiment_dir/PackedBalance.lean"
python3 "$experiment_dir/score-probes.py" . "$experiment_dir/rerun.json"
```

Scoring requires the starter's Python dependencies. Run `score-probes.py` without the second argument to use the saved Lean measurements. The row counts passed to the scorer for the experiments are conditional. `PackedBalance.lean` checks the packed recurrence, the unpacking theorem under bounds, and the ambiguity of a packed field root without bounds. The missing circuit work is to establish the bounds for every packet without introducing extra transcript evaluations.
