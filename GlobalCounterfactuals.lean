import QuickXplain
import CyclicRotation
import GroupBounds
import Spatial

/-!
# Global positional counterfactuals

Every feasibility test may choose a new drawing and new cyclic rotations.
All retained comparisons from one fragment use the same rotation. The drawing
itself determines tight group boundaries.
-/

namespace Spytial.Counterfactual.Global

inductive Axis where
  | x | y
deriving DecidableEq

/-- Each requirement can be dropped independently when repairing a conflict. -/
inductive Requirement where
  | fact (r : Rel)
  | outsideGroup (members : Selector₁) (outsider : Atom)
  | cyclic (L : List Atom) (i j : Fin L.length) (axis : Axis)
deriving DecidableEq

/-- Each cyclic fragment has one rotation shared by all its pairs and both axes. -/
abbrev Offsets := List Atom → ℕ

def Holds (R : Realization) (k : Offsets) : Requirement → Prop
  | .fact r => holds R r
  | .outsideGroup S a => ∀ b, R a = some b → outside (tightBounds R S) b
  | .cyclic L i j axis =>
    k L < L.length ∧
      match axis with
      | .x => hrel R L i j (k L) i.isLt j.isLt
      | .y => vrel R L i j (k L) i.isLt j.isLt

def Realizes (A : Finset Atom) (B : Program) (P : Finset Requirement)
    (R : Realization) (k : Offsets) : Prop :=
  R ∈ D A B ∧ ∀ u ∈ P, Holds R k u

def Feasible (A : Finset Atom) (B : Program) (P : Finset Requirement) : Prop :=
  ∃ R k, Realizes A B P R k

def IsCounterfactual (A : Finset Atom) (B : Program) (P : Finset Requirement)
    (R : Realization) : Prop :=
  ¬ Feasible A B P ∧ ∃ M k, IsMaximumFeasible (Feasible A B) P M ∧ Realizes A B M R k

variable {A : Finset Atom} {B : Program} {P M I : Finset Requirement}
  {R : Realization} {k : Offsets}

theorem feasible_mono : Antimono (Feasible A B) :=
  fun _ _ sub ⟨R, k, hR, sat⟩ => ⟨R, k, hR, fun u hu => sat u (sub hu)⟩

theorem feasible_empty (background : (D A B).Nonempty) : Feasible A B ∅ := by
  obtain ⟨R, hR⟩ := background
  exact ⟨R, fun _ => 0, hR, by simp⟩

/-- At the chosen rotations, the drawing satisfies exactly the retained requirements. -/
theorem retained_iff_holds (best : IsMaximumFeasible (Feasible A B) P M)
    (drawing : Realizes A B M R k) {u : Requirement} (hu : u ∈ P) :
    u ∈ M ↔ Holds R k u := by
  refine ⟨drawing.2 u, fun h => ?_⟩
  by_contra missing
  exact best.isMFS.2.2 u hu missing
    ⟨R, k, drawing.1, (Finset.forall_mem_insert ..).mpr ⟨h, drawing.2⟩⟩

/-- Coverage. For any choice of rotations, the drawing violates a member of every IIS. -/
theorem counterfactual_violates_each_iis (cf : IsCounterfactual A B P R)
    (iis : IsIIS (Feasible A B) P I) (offsets : Offsets) :
    ∃ u ∈ I, ¬ Holds R offsets u := by
  obtain ⟨_, _, _, _, drawing⟩ := cf
  by_contra! allHold
  exact iis.2.1 ⟨R, offsets, drawing.1, allHold⟩

/-- Preservation. One choice of rotations satisfies all requirements that belong to no IIS. -/
theorem counterfactual_preserves_uncontested (cf : IsCounterfactual A B P R) :
    ∃ k : Offsets, ∀ u ∈ P, (∀ I, IsIIS (Feasible A B) P I → u ∉ I) → Holds R k u := by
  obtain ⟨_, M, k, best, drawing⟩ := cf
  exact ⟨k, fun u hu free => drawing.2 u (uncontested_kept feasible_mono best.isMFS hu free)⟩

/-- QuickXplain finds an IIS. Every leaf at the first successful budget gives
a minimum repair and a drawing of a maximum feasible subset. -/
theorem recovery [DecidablePred (Feasible A B)] (background : (D A B).Nonempty)
    (bad : ¬ Feasible A B P) :
    IsIIS (Feasible A B) P (quickXplain (Feasible A B) P) ∧
    ∃ n ≤ P.card,
      (∀ j < n, ¬ ∃ T, RepairLeaf (Feasible A B) (quickXplain (Feasible A B)) j P T) ∧
      (∃ M, RepairLeaf (Feasible A B) (quickXplain (Feasible A B)) n P M) ∧
      ∀ M, RepairLeaf (Feasible A B) (quickXplain (Feasible A B)) n P M →
        IsMinimumRepair (Feasible A B) P (P \ M) ∧
        ∃ R k, Realizes A B M R k ∧ IsCounterfactual A B P R := by
  have empty := feasible_empty background
  refine ⟨quickXplain_correct feasible_mono empty P bad, ?_⟩
  obtain ⟨n, hn, first, found, optimal⟩ := quickXplain_repair feasible_mono empty P
  refine ⟨n, hn, first, found, fun M leaf => ?_⟩
  obtain ⟨best, repair⟩ := optimal M leaf
  obtain ⟨R, k, drawing⟩ := best.2.1
  exact ⟨repair, R, k, drawing, bad, M, k, best, drawing⟩

/-! ## Positional requirements of a source program -/

private theorem all_biUnion {α β : Type} [DecidableEq β] {S : Finset α}
    {f : α → Finset β} {p : β → Prop} :
    (∀ u ∈ S.biUnion f, p u) ↔ ∀ a ∈ S, ∀ u ∈ f a, p u :=
  ⟨fun h a ha u hu => h u (Finset.mem_biUnion.mpr ⟨a, ha, hu⟩),
    fun h u hu => let ⟨a, ha, hu'⟩ := Finset.mem_biUnion.mp hu; h a ha u hu'⟩

/-- Each unordered pair contributes two requirements, one per axis. -/
def fragment (L : List Atom) : Finset Requirement :=
  Finset.univ.biUnion fun i : Fin L.length =>
    (Finset.univ.filter (i < ·)).biUnion fun j =>
      {.cyclic L i j .x, .cyclic L i j .y}

theorem fragment_iff {L : List Atom} (long : 2 < L.length) :
    (∀ u ∈ fragment L, Holds R k u) ↔
      k L < L.length ∧ allPairs_ok R L (k L) := by
  simp only [fragment, all_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, true_implies, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, Holds]
  constructor
  · intro h
    have valid := (h ⟨0, by omega⟩ ⟨1, by omega⟩ (show (0 : ℕ) < 1 by decide)).1.1
    refine ⟨valid, long.le, fun i j hij hj => ?_⟩
    have pair := h ⟨i, hij.trans hj⟩ ⟨j, hj⟩ hij
    exact ⟨pair.1.2, pair.2.2⟩
  · rintro ⟨valid, _, allPairs⟩ i j hij
    obtain ⟨x, y⟩ := allPairs i j hij j.isLt
    exact ⟨⟨valid, x⟩, valid, y⟩

/-- Cyclic shifts of a path contribute the same requirements. -/
noncomputable def cycleRequirements (L : List Atom) : Finset Requirement :=
  fragment (representative L)

theorem cycleRequirements_rotate (L : List Atom) (s : ℕ) :
    cycleRequirements (L.rotate s) = cycleRequirements L := by
  unfold cycleRequirements
  rw [representative_eq (List.IsRotated.forall L s)]

private theorem cycle_iff {L : List Atom} (long : 2 < L.length) :
    (∀ u ∈ cycleRequirements L, Holds R k u) ↔
      k (representative L) < (representative L).length ∧
      allPairs_ok R (representative L) (k (representative L)) :=
  fragment_iff (by rwa [(representative_rotated L).perm.length_eq])

/-- All displayed outsiders of a group of at least two members. -/
def exclusions (V S : Finset Atom) : Finset Requirement :=
  if 1 < S.card then (V \ S).image (.outsideGroup S) else ∅

/-- With every member visible, the group constraint reduces to excluding nonmembers. -/
theorem exclusions_iff (drawing : R ∈ D A B)
    {S : Selector₁} (visible : S ⊆ A \ H B) :
    (∀ u ∈ exclusions (A \ H B) S, Holds R k u) ↔ sat_group₁_core R S := by
  rw [group_iff_tight]
  have dom := (coverage_iff_maximal.mpr drawing).2
  constructor
  · intro kept
    constructor
    · intro a ha
      obtain ⟨b, hb⟩ := (dom a).mpr (visible ha)
      exact ⟨b, hb, tightBounds_encloses R S a ha b hb⟩
    · intro many a out b hb
      have big := Finset.one_lt_card_iff_nontrivial.mpr (Finset.nontrivial_coe.mp many)
      apply kept (.outsideGroup S a) _ b hb
      rw [exclusions, if_pos big]
      exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨(dom a).mp ⟨b, hb⟩, out⟩)
  · intro fits u hu
    unfold exclusions at hu
    split at hu
    · rename_i big
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      exact fits.2 (Finset.one_lt_card_iff_nontrivial.mp big).coe a (Finset.mem_sdiff.mp ha).2
    · exact absurd hu (Finset.notMem_empty _)

def membersAt (X : Selector₂) (k : Atom) : Selector₁ :=
  (X.filter (fun p => p.1 = k)).image Prod.snd

@[simp] theorem mem_membersAt {X : Selector₂} {a k : Atom} :
    a ∈ membersAt X k ↔ (k, a) ∈ X := by
  simp [membersAt, Finset.mem_image]

/-- Size and hiding are fixed by the background program. -/
def Positional : Constraint → Prop
  | .size .. | .hideatom .. => False
  | _ => True

private lemma members_subset {X : Selector₂} {k : Atom} :
    membersAt X k ⊆ X.image Prod.snd :=
  fun _ ha => Finset.mem_image_of_mem Prod.snd (mem_membersAt.mp ha)

private lemma definedOn_iff (drawing : R ∈ D A B) (S : Selector₁) :
    DefinedOn R S ↔ S ⊆ A \ H B := by
  have dom := (coverage_iff_maximal.mpr drawing).2
  exact ⟨fun h a ha => (dom a).mp (h a ha), fun h a ha => (dom a).mpr (h ha)⟩

-- Alignment is symmetric. Count the two orders of a pair only once.
private def canonical : Rel → Rel
  | .aligned_h a b => if a.id ≤ b.id then .aligned_h a b else .aligned_h b a
  | .aligned_v a b => if a.id ≤ b.id then .aligned_v a b else .aligned_v b a
  | r => r

private theorem canonical_iff (r : Rel) : holds R (canonical r) ↔ holds R r := by
  cases r with
  | left | above => rfl
  | aligned_h a b | aligned_v a b =>
    simp only [canonical]
    split
    · rfl
    · cases ha : R a <;> cases hb : R b <;>
        simp [holds, lift₂, ha, hb, aligned_h, aligned_v, eq_comm]

private def facts (X : Selector₂) (f : Atom → Atom → List Rel) : Finset Requirement :=
  X.biUnion fun p => (f p.1 p.2).toFinset.image (fun r => .fact (canonical r))

noncomputable def requirements (V : Finset Atom) : Constraint → Finset Requirement
  | .orientation X d => facts X (fun a b => orientationRels a b d)
  | .align X d => facts X (fun a b => alignRels a b d)
  | .cyclic X rot => (cyclicPaths X rot).toFinset.biUnion cycleRequirements
  | .group₁ S => exclusions V S
  | .group₂ X _ => (firstOf X).biUnion fun k => exclusions V (membersAt X k)
  | .size .. | .hideatom .. => ∅

private theorem facts_iff (X : Selector₂) (f : Atom → Atom → List Rel) :
    (∀ u ∈ facts X f, Holds R k u) ↔
    ∀ d ∈ pairConstraints X f, modelsDisjunction R d := by
  simp only [facts, all_biUnion, Finset.forall_mem_image, List.mem_toFinset, Holds, canonical_iff,
    pairConstraints, List.forall_mem_flatMap, Finset.mem_toList, conjuncts_iff]

private theorem keyed_iff (X : Selector₂) (edge : Bool) :
    modelsC R (.group₂ X edge) ↔ ∀ k ∈ firstOf X, sat_group₁_core R (membersAt X k) := by
  have eq (k : Atom) : (↑(membersAt X k) : Set Atom) = {a | (k, a) ∈ X} := by
    ext; simp
  simp only [modelsC, sat_group₂_core, sat_group₁_core, eq]
  constructor
  · exact fun ⟨fam, fits⟩ k hk => ⟨fam k, fits k hk⟩
  · intro h
    letI : Nonempty GroupBoundary := ⟨⟨0, 0, 0, 0⟩⟩
    choose! fam fits using h
    exact ⟨fam, fits⟩

/-- Given the input boxes, retaining all comparisons suffices to satisfy the rule. -/
theorem kept_constraint_satisfied {c : Constraint} (scope : Positional c)
    (inputs : requiredAtoms c ⊆ A \ H B)
    (drawing : Realizes A B M R k) (kept : requirements (A \ H B) c ⊆ M) :
    modelsC R c := by
  have dom := (definedOn_iff drawing.1 _).mpr inputs
  have h : ∀ u ∈ requirements (A \ H B) c, Holds R k u :=
    fun u hu => drawing.2 u (kept hu)
  cases c with
  | orientation X d =>
    exact translate_sound (us := pairConstraints X (fun a b => orientationRels a b d))
      rfl dom ((facts_iff _ _).mp h)
  | align X d =>
    exact translate_sound (us := pairConstraints X (fun a b => alignRels a b d))
      rfl dom ((facts_iff _ _).mp h)
  | cyclic X rot =>
    rw [cyclic_paths_iff]
    refine ⟨dom, fun L hL => ?_⟩
    apply (rotation_iff (representative_rotated L)).mp
    refine ⟨k (representative L), (cycle_iff (cyclic_path_long hL)).mp ?_⟩
    rw [requirements, all_biUnion] at h
    exact h L (List.mem_toFinset.mpr hL)
  | group₁ S => exact (exclusions_iff drawing.1 inputs).mp h
  | group₂ X edge =>
    rw [requirements, all_biUnion] at h
    exact (keyed_iff X edge).mpr fun a ha =>
      (exclusions_iff drawing.1 (members_subset.trans inputs)).mp (h a ha)
  | size | hideatom => cases (show False from scope)

/-- Choose one suitable offset for each fragment that the drawing satisfies. -/
private theorem exists_offsets (R : Realization) :
    ∃ k : Offsets, ∀ L : List Atom, (∃ j, j < L.length ∧ allPairs_ok R L j) →
      k L < L.length ∧ allPairs_ok R L (k L) := by
  classical
  refine ⟨fun L => if h : ∃ j, j < L.length ∧ allPairs_ok R L j then h.choose else 0, ?_⟩
  intro L h
  simpa only [dif_pos h] using h.choose_spec

/-- Only positional requirements can be dropped. The background fixes the domain. -/
noncomputable def translate (A : Finset Atom) (B P : Program) : Finset Requirement :=
  P.biUnion (requirements (A \ H B))

/-- Check the domain once, independently of which comparisons are retained. -/
theorem denotes_eq_requirements {Q : Program} (scope : ∀ c ∈ Q, Positional c) :
    D A (B ∪ Q) = {R | (∀ c ∈ Q, requiredAtoms c ⊆ A \ H B) ∧
      ∃ k, Realizes A B (translate A B Q) R k} := by
  have hidden : H B = H (B ∪ Q) := by
    apply Finset.Subset.antisymm (H_mono Finset.subset_union_left)
    intro a ha
    obtain ⟨S, hs, ha⟩ := mem_H_iff.mp ha
    rcases Finset.mem_union.mp hs with hs | hs
    · exact mem_H_iff.mpr ⟨S, hs, ha⟩
    · exact False.elim (scope _ hs)
  ext R
  constructor
  · intro hr
    have bg := D_subset_of_same_hidden A Finset.subset_union_left hidden hr
    have satQ : modelsP R Q := (antimonotonicity Finset.subset_union_right
      (D_subset_denotes _ _ hr)).2
    have inputs : ∀ c ∈ Q, requiredAtoms c ⊆ A \ H B := fun c hc =>
      (definedOn_iff bg _).mp (satQ c hc).definedOn
    obtain ⟨k, offsets⟩ := exists_offsets R
    refine ⟨inputs, k, bg, ?_⟩
    rw [translate, all_biUnion]
    intro c hc
    have sat := satQ c hc
    have pos := scope c hc
    cases c with
    | orientation X d =>
      rw [requirements, facts_iff]
      exact ((translate_iff (c := .orientation X d) (R := R) rfl).mpr sat).2
    | align X d =>
      rw [requirements, facts_iff]
      exact ((translate_iff (c := .align X d) (R := R) rfl).mpr sat).2
    | cyclic X rot =>
      rw [requirements, all_biUnion]
      have paths := ((cyclic_paths_iff R X rot).mp sat).2
      intro L hL
      have mem := List.mem_toFinset.mp hL
      have ok := (rotation_iff (representative_rotated L)).mpr (paths L mem)
      exact (cycle_iff (cyclic_path_long mem)).mpr (offsets _ ok)
    | group₁ S => exact (exclusions_iff bg (inputs _ hc)).mpr sat
    | group₂ X edge =>
      rw [requirements, all_biUnion]
      intro a ha
      exact (exclusions_iff bg (members_subset.trans (inputs _ hc))).mpr
        ((keyed_iff X edge).mp sat a ha)
    | size | hideatom => cases (show False from pos)
  · rintro ⟨inputs, k, draw⟩
    obtain ⟨⟨wf, sat⟩, covers⟩ := coverage_iff_maximal.mpr draw.1
    refine coverage_iff_maximal.mp ⟨⟨wf, ?_⟩, by simpa only [Covers, hidden] using covers⟩
    intro c hc
    rcases Finset.mem_union.mp hc with hc | hc
    · exact sat c hc
    · exact kept_constraint_satisfied (scope c hc) (inputs c hc) draw fun u hu =>
        Finset.mem_biUnion.mpr ⟨c, hc, hu⟩

theorem infeasible_iff_empty {Q : Program} (scope : ∀ c ∈ Q, Positional c) :
    ¬ ((∀ c ∈ Q, requiredAtoms c ⊆ A \ H B) ∧ Feasible A B (translate A B Q)) ↔
      D A (B ∪ Q) = ∅ := by
  rw [denotes_eq_requirements scope, Set.eq_empty_iff_forall_notMem]
  simp only [Feasible, Set.mem_setOf_eq, ← not_exists, exists_and_left]

end Spytial.Counterfactual.Global
