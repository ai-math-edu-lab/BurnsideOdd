#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
lake exe cache get
lake build BurnsideOdd.Odd449
lake env lean proofs/odd-449/Axioms.lean
