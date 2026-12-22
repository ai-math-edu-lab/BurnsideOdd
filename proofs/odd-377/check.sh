#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
lake exe cache get
lake build BurnsideOdd.Odd377
lake env lean proofs/odd-377/Axioms.lean
