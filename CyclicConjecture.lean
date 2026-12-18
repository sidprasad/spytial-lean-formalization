/-
# Opposite cyclic orders

The proof below is incomplete. No default target imports this module.
Check it separately with `lake build CyclicConjecture`.
-/

import Main

namespace Spytial

/-- Conjecture. Clockwise and counterclockwise order conflict on the same
selector if it induces a maximal path of at least three atoms. -/
theorem cyclic_cw_ccw_unsat (P : Program) (X : Selector₂)
    (hCW : .cyclic X .clockwise ∈ P)
    (hCCW : .cyclic X .counterclockwise ∈ P)
    (hNontriv : ∃ L ∈ maximalSimplePaths X, 2 < L.length) :
    denotes P = ∅ := by
  apply unsat_empty
  intro R hWF hSat
  obtain ⟨L, hLmem, hLlen⟩ := hNontriv
  have hCWsat := hSat (.cyclic X .clockwise) hCW
  have hCCWsat := hSat (.cyclic X .counterclockwise) hCCW
  simp only [modelsC] at hCWsat hCCWsat
  have hCW_L := hCWsat.2 L hLmem hLlen
  have hCCW_L := hCCWsat.2 L hLmem (by rwa [List.length_reverse])
  -- The two orders may choose different starting vertices. Comparing just the
  -- endpoints of the path can give the same relative positions in both orders.
  sorry

end Spytial
