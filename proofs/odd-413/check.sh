#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
lake exe cache get
lake build BurnsideOdd.Odd413
lake env lean proofs/odd-413/Axioms.lean
