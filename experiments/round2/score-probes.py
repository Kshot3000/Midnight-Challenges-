"""Score measured configurations with the exact scorer in a pinned starter checkout."""

import argparse
import json
from pathlib import Path
import subprocess
import sys

PIN = "34103919f7f802709de792b07e81ce8341d39e84"
DEFAULT_MEASUREMENTS = Path(__file__).with_name("compiled-measurements.json")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("starter", type=Path, help="The pinned starter checkout")
    parser.add_argument("measurements", type=Path, nargs="?", default=DEFAULT_MEASUREMENTS)
    args = parser.parse_args()
    starter = args.starter.resolve()
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=starter, text=True).strip()
    if revision != PIN:
        parser.error(f"Starter must be checked out at {PIN}")

    sys.path.insert(0, str(starter))
    from midnight_sha256_v5.counts import ResourceClaim
    from midnight_sha256_v5.scoring import SingleScore

    scorer = SingleScore()
    for measurement in json.loads(args.measurements.read_text(encoding="utf-8")):
        name = measurement.pop("name")
        accepted = measurement.pop("configuration_accepted")
        if not accepted:
            raise ValueError(f"Configuration validation failed for {name}")
        # Only the reference has a board-certified placement. For experiments,
        # this field supplies a conditional row count to the scoring function.
        used = 1014 if name == "fourLaneK10" else 1901
        claim = ResourceClaim(
            profile_id="midnight_sha256_resources_v5",
            metrics={**measurement, "used_rows": used},
        )
        print(
            f"{name:22} rows={used:4}  proof={scorer.proof_bytes(claim.metrics):4}  "
            f"work={scorer.prover_work(claim.metrics):10,}  score={scorer.score(claim):,}"
        )


if __name__ == "__main__":
    main()
