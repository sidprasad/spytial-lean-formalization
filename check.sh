#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")"

echo "Fetching the Mathlib cache..."
lake exe cache get

echo "Building the spatial semantics and counterfactual proofs..."
lake build

echo "Checking the main theorems and their axioms..."
check_dir=$(mktemp -d "${TMPDIR:-/tmp}/spytial-check.XXXXXXXX")
trap 'rm -f "$check_dir/Check.lean" "$check_dir/axioms.log" && rmdir "$check_dir"' EXIT

cat > "$check_dir/Check.lean" <<'LEAN'
import GlobalCounterfactuals
open Spytial

#print axioms Spatial.default_diagram
#print axioms Spatial.atom_preservation
#print axioms Spatial.refinement
#print axioms Spatial.antimonotonicity
#print axioms Spatial.compose_refines_both
#print axioms Spatial.composition
#print axioms Spatial.unsatisfiability
#print axioms D_insert_hide
#print axioms modelsC.definedOn
#print axioms required_hide_conflict
#print axioms cyclic_iff_of_at_most_two
#print axioms cyclic_hide_conflict

#print axioms group_iff_tight
#print axioms Counterfactual.translate_iff
#print axioms Counterfactual.Global.cycleRequirements_rotate
#print axioms Counterfactual.Global.denotes_eq_requirements
#print axioms Counterfactual.quickXplain_correct
#print axioms Counterfactual.repair_iff_hits_every_iis
#print axioms Counterfactual.Global.recovery
#print axioms Counterfactual.Global.counterfactual_violates_each_iis
#print axioms Counterfactual.Global.counterfactual_preserves_uncontested
LEAN

lake -q lean "$check_dir/Check.lean" | tee "$check_dir/axioms.log"
if grep -Fq 'sorryAx' "$check_dir/axioms.log"; then
  echo "A checked theorem depends on an unfinished proof (sorryAx)." >&2
  exit 1
fi

echo "Build and theorem checks passed."
