import Coverage

/-!
# Spatial semantics

For a finite datum `A`, the spatial denotation ⟦P⟧ is `D A P`.
The inclusion theorems in `Main.lean` apply before taking maximal realizations.
Here, hiding can change the domain, so we compare realizations by extension.
-/

namespace Spytial.Spatial

/-- Every realization in `X` extends to one in `Y`. -/
def Refines (X Y : Set Realization) : Prop :=
  ∀ R' ∈ X, ∃ R ∈ Y, Restricts R' R

scoped infix:50 " ⊑ " => Refines

/-- The realizations in `X` with no proper extension in `X`. -/
def maximal (X : Set Realization) : Set Realization :=
  {R ∈ X | ∀ T ∈ X, Restricts R T → T = R}

/-- Default Diagram. The empty program has a realization and every atom has a box. -/
theorem default_diagram (A : Finset Atom) :
    D A ∅ = {R | R ∈ WF ∧ ∀ a, (∃ b, R a = some b) ↔ a ∈ A} ∧ (D A ∅).Nonempty :=
  ⟨D_empty A, D_empty_nonempty A⟩

/-- Atom Preservation. An atom in `A` has a box iff no hide rule selects it. -/
theorem atom_preservation {A : Finset Atom} {P : Program} {R : Realization} (h : R ∈ D A P) :
    {a | ∃ b, R a = some b} = (↑(A \ H P) : Set Atom) :=
  Set.ext (coverage_iff_maximal.mpr h).2

/-- Refinement. Each realization of `P ∪ {c}` extends to a realization of `P`. -/
theorem refinement (A : Finset Atom) (P : Program) (c : Constraint) :
    (D A (insert c P) ⊑ D A P) ∧
    (H P = H (insert c P) → D A (insert c P) = {R ∈ D A P | modelsC R c}) :=
  ⟨covered_refinement A (Finset.subset_insert c P),
    fun h => D_insert_of_same_visibility (congrArg (fun S => A \ S) h)⟩

/-- Antimonotonicity. Refinement extends from a single constraint to a set of constraints. -/
theorem antimonotonicity (A : Finset Atom) {P Q : Program} (h : P ⊆ Q) :
    (D A Q ⊑ D A P) ∧ (H P = H Q → D A Q ⊆ D A P) :=
  ⟨covered_refinement A h, D_subset_of_same_hidden A h⟩

/-- A composition refines both of its inputs, even when visibility changes. -/
theorem compose_refines_both (A : Finset Atom) (P Q : Program) :
    (D A (compose P Q) ⊑ D A P) ∧ (D A (compose P Q) ⊑ D A Q) :=
  ⟨(antimonotonicity A (show P ⊆ compose P Q from Finset.subset_union_left)).1,
    (antimonotonicity A (show Q ⊆ compose P Q from Finset.subset_union_right)).1⟩

/-- Composition. Take the maximal realizations among those satisfying both programs. -/
theorem composition (A : Finset Atom) (P Q : Program) :
    D A (compose P Q) =
      maximal {R | R ∈ WF ∧ OnDatum A R ∧ modelsP R P ∧ modelsP R Q} := by
  change maximal (denotesOn A (compose P Q)) = _
  rw [denotesOn_compose]
  apply congrArg maximal
  ext R
  simp only [denotesOn, denotes, Set.mem_inter_iff, Set.mem_setOf_eq]
  tauto

/-- Unsatisfiability. Requiring maximality preserves satisfiability on the fixed datum. -/
theorem unsatisfiability (A : Finset Atom) (P : Program) :
    D A P = ∅ ↔ ¬ ∃ R ∈ WF, OnDatum A R ∧ modelsP R P := by
  rw [D_eq_empty_iff, Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h ⟨R, hw, ha, hp⟩ => h R ⟨⟨hw, hp⟩, ha⟩,
    fun h R hr => h ⟨R, hr.1.1, hr.2, hr.1.2⟩⟩

end Spytial.Spatial
