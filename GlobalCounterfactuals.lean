import QuickXplain
import CyclicRotation
import GroupBounds
import Spatial

/-!
# Global positional counterfactuals

For a fixed datum A and hard constraints B, the candidate drawings are D A B.
A subset of positional requirements is feasible if one drawing and one joint choice
realize it. Each feasibility test quantifies over the choices afresh.

A group exclusion leaves its side open. A cyclic comparison leaves its direction open,
but all the retained comparisons of one fragment use the same rotation.
-/

namespace Spytial.Counterfactual.Global

inductive Axis where
  | x | y
deriving DecidableEq

/-- One unit for both explanation and repair. Shifted copies of a cycle share one indexing. -/
inductive Requirement where
  | fact (r : Rel)
  | choice (alternatives : Disjunction)
  | outsideGroup (members : Selector₁) (outsider : Atom)
  | separateGroups (s t : Selector₁)
  | cyclic (L : List Atom) (i j : Fin L.length) (axis : Axis)
deriving DecidableEq

/-- One rotation per fragment and one enclosing boundary per member set. -/
structure Witness where
  rotation : List Atom → ℕ
  boundary : Selector₁ → GroupBoundary

def Witness.Valid (w : Witness) (R : Realization) : Prop :=
  ∀ S, Encloses R S (w.boundary S)

def Separated (g h : GroupBoundary) : Prop :=
  g.x_br < h.x_tl ∨ h.x_br < g.x_tl ∨ g.y_br < h.y_tl ∨ h.y_br < g.y_tl

def Holds (R : Realization) (w : Witness) : Requirement → Prop
  | .fact r => holds R r
  | .choice d => modelsDisjunction R d
  | .outsideGroup S a => ∀ b, R a = some b → outside (w.boundary S) b
  | .separateGroups S T => Separated (w.boundary S) (w.boundary T)
  | .cyclic L i j axis =>
    w.rotation L < L.length ∧
      match axis with
      | .x => hrel R L i j (w.rotation L) i.isLt j.isLt
      | .y => vrel R L i j (w.rotation L) i.isLt j.isLt

def Realizes (A : Finset Atom) (B : Program) (P : Finset Requirement)
    (R : Realization) (w : Witness) : Prop :=
  R ∈ D A B ∧ w.Valid R ∧ ∀ u ∈ P, Holds R w u

def Feasible (A : Finset Atom) (B : Program) (P : Finset Requirement) : Prop :=
  ∃ R w, Realizes A B P R w

def IsCounterfactual (A : Finset Atom) (B : Program) (P : Finset Requirement)
    (R : Realization) : Prop :=
  ¬ Feasible A B P ∧ ∃ M w, IsMaximumFeasible (Feasible A B) P M ∧ Realizes A B M R w

variable {A : Finset Atom} {B : Program} {P M I : Finset Requirement}
  {R : Realization} {w : Witness}

theorem feasible_mono : Antimono (Feasible A B) :=
  fun _ _ sub ⟨R, w, hR, hw, sat⟩ => ⟨R, w, hR, hw, fun u hu => sat u (sub hu)⟩

theorem feasible_empty (background : (D A B).Nonempty) : Feasible A B ∅ := by
  obtain ⟨R, hR⟩ := background
  exact ⟨R, ⟨fun _ => 0, tightBounds R⟩, hR, tightBounds_encloses R, by simp⟩

def Witness.Tight (w : Witness) (R : Realization) : Prop :=
  ∀ S, (memberBoxes R S).Nonempty → w.boundary S = tightBounds R S

/-- Tightening every nonempty group simultaneously preserves the drawing, its rotations,
and any subset of positional requirements, including separations between groups. -/
theorem Realizes.tighten (drawing : Realizes A B P R w) :
    ∃ v : Witness, v.Tight R ∧ v.rotation = w.rotation ∧ Realizes A B P R v := by
  let v : Witness := ⟨w.rotation, fun S =>
    if (memberBoxes R S).Nonempty then tightBounds R S else w.boundary S⟩
  have sub (S) : Within (v.boundary S) (w.boundary S) := by
    dsimp only [v]
    split
    · exact tightBounds_within ‹_› (drawing.2.1 S)
    · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  refine ⟨v, fun S ne => if_pos ne, rfl, drawing.1, ?_, ?_⟩
  · intro S
    dsimp only [v]
    split
    · exact tightBounds_encloses R S
    · exact drawing.2.1 S
  · intro u hu
    have h := drawing.2.2 u hu
    cases u with
    | fact | choice | cyclic => exact h
    | outsideGroup S a => exact fun b hb => (sub S).outside (h b hb)
    | separateGroups S T =>
      obtain ⟨sl, st, sr, sb⟩ := sub S
      obtain ⟨tl, tt, tr, tb⟩ := sub T
      rcases h with l | r | t | d
      · exact .inl ((sr.trans_lt l).trans_le tl)
      · exact .inr (.inl ((tr.trans_lt r).trans_le sl))
      · exact .inr (.inr (.inl ((sb.trans_lt t).trans_le tt)))
      · exact .inr (.inr (.inr ((tb.trans_lt d).trans_le st)))

theorem feasible_iff_tight :
    Feasible A B P ↔ ∃ R w, w.Tight R ∧ Realizes A B P R w := by
  constructor
  · rintro ⟨R, w, drawing⟩
    obtain ⟨v, tight, _, h⟩ := drawing.tighten
    exact ⟨R, v, tight, h⟩
  · exact fun ⟨R, v, _, h⟩ => ⟨R, v, h⟩

/-- Every witness for a maximum subset satisfies exactly the retained requirements.
For a cyclic comparison it matters which rotation the witness uses. -/
theorem retained_iff_holds (best : IsMaximumFeasible (Feasible A B) P M)
    (drawing : Realizes A B M R w) {u : Requirement} (hu : u ∈ P) :
    u ∈ M ↔ Holds R w u := by
  refine ⟨drawing.2.2 u, fun h => ?_⟩
  by_contra missing
  apply best.isMFS.2.2 u hu missing
  exact ⟨R, w, drawing.1, drawing.2.1,
    (Finset.forall_mem_insert ..).mpr ⟨h, drawing.2.2⟩⟩

/-- Coverage. No change of witness can satisfy a whole IIS in this drawing. -/
theorem counterfactual_violates_each_iis (cf : IsCounterfactual A B P R)
    (iis : IsIIS (Feasible A B) P I) (w : Witness) (hw : w.Valid R) :
    ∃ u ∈ I, ¬ Holds R w u := by
  obtain ⟨_, _, _, _, drawing⟩ := cf
  by_contra! allHold
  exact iis.2.1 ⟨R, w, drawing.1, hw, allHold⟩

/-- Preservation. One witness for the counterfactual retains every uncontested requirement. -/
theorem counterfactual_preserves_uncontested (cf : IsCounterfactual A B P R) :
    ∃ w : Witness, w.Valid R ∧ ∀ u ∈ P, (∀ I, IsIIS (Feasible A B) P I → u ∉ I) →
      Holds R w u := by
  obtain ⟨_, M, w, best, drawing⟩ := cf
  exact ⟨w, drawing.2.1, fun u hu free =>
    drawing.2.2 u (uncontested_kept feasible_mono best.isMFS hu free)⟩

/-- A lower bound can use different conflicts at different rotations. For each witness,
exhibit at least k disjoint sets of requirements that this witness cannot satisfy.
Only the count has to be uniform. -/
theorem witness_bound {k : ℕ}
    (clashes : ∀ w : Witness, ∃ C : Finset (Finset Requirement),
      k ≤ C.card ∧ (C : Set (Finset Requirement)).PairwiseDisjoint id ∧
      ∀ I ∈ C, I ⊆ P ∧ ∀ R ∈ D A B, w.Valid R → ¬ ∀ u ∈ I, Holds R w u) :
    ∀ E, IsRepair (Feasible A B) P E → k ≤ E.card := by
  rintro E ⟨_, R, w, drawing, valid, sat⟩
  obtain ⟨C, count, disjoint, bad⟩ := clashes w
  apply count.trans (card_le_of_disjoint_hits disjoint ?_)
  intro I hi
  by_contra! noHit
  obtain ⟨sub, clash⟩ := bad I hi
  exact clash R drawing valid fun u hu => sat u (Finset.mem_sdiff.mpr ⟨sub hu, noHit u hu⟩)

/-- Recovery reports a global IIS and a drawing with tight groups for a maximum subset.
The first successful budget works for every tie-breaking order. -/
theorem recovery [DecidablePred (Feasible A B)] (background : (D A B).Nonempty)
    (bad : ¬ Feasible A B P) :
    IsIIS (Feasible A B) P (quickXplain (Feasible A B) P) ∧
    ∃ k ≤ P.card,
      (∀ j < k, ¬ ∃ T, RepairLeaf (Feasible A B) (quickXplain (Feasible A B)) j P T) ∧
      (∃ M, RepairLeaf (Feasible A B) (quickXplain (Feasible A B)) k P M) ∧
      ∀ M, RepairLeaf (Feasible A B) (quickXplain (Feasible A B)) k P M →
        IsMinimumRepair (Feasible A B) P (P \ M) ∧
        ∃ R w, w.Tight R ∧ Realizes A B M R w ∧ IsCounterfactual A B P R := by
  have empty := feasible_empty background
  refine ⟨quickXplain_correct feasible_mono empty P bad, ?_⟩
  obtain ⟨k, hk, first, found, optimal⟩ := quickXplain_repair feasible_mono empty P
  refine ⟨k, hk, first, found, fun M leaf => ?_⟩
  obtain ⟨best, repair⟩ := optimal M leaf
  obtain ⟨R, w, tight, drawing⟩ := feasible_iff_tight.mp best.2.1
  exact ⟨repair, R, w, tight, drawing, bad, M, w, best, drawing⟩

/-! ## Positional requirements of a source program -/

private theorem all_biUnion {α β : Type} [DecidableEq β] {S : Finset α}
    {f : α → Finset β} {p : β → Prop} :
    (∀ u ∈ S.biUnion f, p u) ↔ ∀ a ∈ S, ∀ u ∈ f a, p u :=
  ⟨fun h a ha u hu => h u (Finset.mem_biUnion.mpr ⟨a, ha, hu⟩),
    fun h u hu => let ⟨a, ha, hu'⟩ := Finset.mem_biUnion.mp hu; h a ha u hu'⟩

/-- The two axes are scored separately. The indices visit each unordered pair once. -/
def fragment (L : List Atom) : Finset Requirement :=
  Finset.univ.biUnion fun i : Fin L.length =>
    (Finset.univ.filter (i < ·)).biUnion fun j =>
      {.cyclic L i j .x, .cyclic L i j .y}

theorem fragment_iff {L : List Atom} (long : 2 < L.length) :
    (∀ u ∈ fragment L, Holds R w u) ↔
      w.rotation L < L.length ∧ allPairs_ok R L (w.rotation L) := by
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

/-- Skipping over the start of a directed cycle does not create new requirements. -/
noncomputable def cycleRequirements (L : List Atom) : Finset Requirement :=
  fragment (representative L)

theorem cycleRequirements_rotate (L : List Atom) (s : ℕ) :
    cycleRequirements (L.rotate s) = cycleRequirements L := by
  unfold cycleRequirements
  rw [representative_eq (List.IsRotated.forall L s)]

private theorem cycle_iff {L : List Atom} (long : 2 < L.length) :
    (∀ u ∈ cycleRequirements L, Holds R w u) ↔
      w.rotation (representative L) < (representative L).length ∧
      allPairs_ok R (representative L) (w.rotation (representative L)) :=
  fragment_iff (by rwa [(representative_rotated L).perm.length_eq])

/-- All displayed outsiders of a group of at least two members. -/
def exclusions (V S : Finset Atom) : Finset Requirement :=
  if 1 < S.card then (V \ S).image (.outsideGroup S) else ∅

/-- Group membership stays fixed. Only exclusions are scored. -/
theorem exclusions_iff (drawing : R ∈ D A B) (valid : w.Valid R)
    {S : Selector₁} (visible : S ⊆ A \ H B) :
    (∀ u ∈ exclusions (A \ H B) S, Holds R w u) ↔ groupFits R S (w.boundary S) := by
  have dom := (coverage_iff_maximal.mpr drawing).2
  constructor
  · intro kept
    constructor
    · intro a ha
      obtain ⟨b, hb⟩ := (dom a).mpr (visible ha)
      exact ⟨b, hb, valid S a ha b hb⟩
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

/-- Core can separate two groups with a single requirement. This suffices for each
individual exclusion it replaces. The source semantics allows more overlapping boundaries. -/
theorem separateGroups_excludes {S T : Selector₁} {a : Atom} (valid : w.Valid R)
    (sep : Holds R w (.separateGroups S T)) (member : a ∈ T) :
    Holds R w (.outsideGroup S a) := by
  intro b hb
  obtain ⟨left, top, right, bottom⟩ := valid T a member b hb
  rcases sep with h | h | h | h
  · exact Or.inr (Or.inl (h.trans_le left))
  · exact Or.inl (right.trans_lt h)
  · exact Or.inr (Or.inr (Or.inr (h.trans_le top)))
  · exact Or.inr (Or.inr (Or.inl (bottom.trans_lt h)))

def membersAt (X : Selector₂) (k : Atom) : Selector₁ :=
  (X.filter (fun p => p.1 = k)).image Prod.snd

@[simp] theorem mem_membersAt {X : Selector₂} {a k : Atom} :
    a ∈ membersAt X k ↔ (k, a) ∈ X := by
  simp [membersAt, Finset.mem_image]

/-- Positional recovery starts after size and visibility have been fixed by B.
Group members must be visible. A group key need not be visible. -/
def Positional (V : Finset Atom) : Constraint → Prop
  | .group₁ S => S ⊆ V
  | .group₂ X _ => ∀ k ∈ firstOf X, membersAt X k ⊆ V
  | .size .. | .hideatom .. => False
  | _ => True

-- Reversing a pair does not give an alignment a second vote.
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
    (∀ u ∈ facts X f, Holds R w u) ↔
    ∀ d ∈ pairConstraints X f, modelsDisjunction R d := by
  simp only [facts, all_biUnion, Finset.forall_mem_image, List.mem_toFinset, Holds, canonical_iff,
    pairConstraints, List.forall_mem_flatMap, Finset.mem_toList, conjuncts_iff]

private theorem paths_iff (X : Selector₂) (rot : Rotation) :
    modelsC R (.cyclic X rot) ↔
      ∀ L ∈ cyclicPaths X rot, ∃ k, k < L.length ∧ allPairs_ok R L k := by
  cases rot <;> simp only [modelsC, sat_cyclic, sat_cyclic_cw, sat_cyclic_ccw, cyclicPaths,
    List.forall_mem_filter, List.forall_mem_map, decide_eq_true_eq]

private theorem path_long {X : Selector₂} {rot : Rotation} {L : List Atom}
    (h : L ∈ cyclicPaths X rot) : 2 < L.length := by
  cases rot <;> exact of_decide_eq_true (List.mem_filter.mp h).2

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

/-- When all requirements of a source rule are retained, its original meaning holds. -/
theorem kept_constraint_satisfied {c : Constraint} (scope : Positional (A \ H B) c)
    (drawing : Realizes A B M R w) (kept : requirements (A \ H B) c ⊆ M) :
    modelsC R c := by
  have h : ∀ u ∈ requirements (A \ H B) c, Holds R w u :=
    fun u hu => drawing.2.2 u (kept hu)
  cases c with
  | orientation X d =>
    exact translate_sound (us := pairConstraints X (fun a b => orientationRels a b d))
      rfl ((facts_iff _ _).mp h)
  | align X d =>
    exact translate_sound (us := pairConstraints X (fun a b => alignRels a b d))
      rfl ((facts_iff _ _).mp h)
  | cyclic X rot =>
    rw [paths_iff]
    intro L hL
    apply (rotation_iff (representative_rotated L)).mp
    refine ⟨w.rotation (representative L), (cycle_iff (path_long hL)).mp ?_⟩
    rw [requirements, all_biUnion] at h
    exact h L (List.mem_toFinset.mpr hL)
  | group₁ S =>
    exact ⟨w.boundary S, (exclusions_iff drawing.1 drawing.2.1 scope).mp h⟩
  | group₂ X edge =>
    rw [requirements, all_biUnion] at h
    apply (keyed_iff X edge).mpr
    intro k hk
    exact ⟨w.boundary (membersAt X k),
      (exclusions_iff drawing.1 drawing.2.1 (scope k hk)).mp (h k hk)⟩
  | size | hideatom => cases (show False from scope)

/-- A drawing can witness every full fragment and group it satisfies at once. Choose
a rotation once for each list and a boundary once for each member set. -/
private def Complete (R : Realization) (w : Witness) : Prop :=
  (∀ L : List Atom, (∃ k, k < L.length ∧ allPairs_ok R L k) →
    w.rotation L < L.length ∧ allPairs_ok R L (w.rotation L)) ∧
  (∀ S, sat_group₁_core R S → groupFits R S (w.boundary S))

private theorem exists_complete (R : Realization) : ∃ w : Witness, w.Valid R ∧ Complete R w := by
  have rot (L : List Atom) : ∃ k, (∃ j, j < L.length ∧ allPairs_ok R L j) →
      k < L.length ∧ allPairs_ok R L k := by
    by_cases h : ∃ j, j < L.length ∧ allPairs_ok R L j
    · obtain ⟨j, hj⟩ := h
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun he => (h he).elim⟩
  choose k hk using rot
  exact ⟨⟨k, tightBounds R⟩, tightBounds_encloses R, hk, fun _ => group_iff_tight.mp⟩

private theorem satisfies_requirements {c : Constraint} (scope : Positional (A \ H B) c)
    (drawing : R ∈ D A B) (valid : w.Valid R) (full : Complete R w) (sat : modelsC R c) :
    ∀ u ∈ requirements (A \ H B) c, Holds R w u := by
  cases c with
  | orientation X d =>
    rw [requirements, facts_iff]
    exact (translate_iff (c := .orientation X d) (R := R) rfl).mpr sat
  | align X d =>
    rw [requirements, facts_iff]
    exact (translate_iff (c := .align X d) (R := R) rfl).mpr sat
  | cyclic X rot =>
    rw [requirements, all_biUnion]
    intro L hL
    have mem := List.mem_toFinset.mp hL
    have rotated := (rotation_iff (representative_rotated L)).mpr ((paths_iff X rot).mp sat L mem)
    exact (cycle_iff (path_long mem)).mpr (full.1 _ rotated)
  | group₁ S =>
    exact (exclusions_iff drawing valid scope).mpr (full.2 S sat)
  | group₂ X edge =>
    rw [requirements, all_biUnion]
    intro k hk
    exact (exclusions_iff drawing valid (scope k hk)).mpr
      (full.2 _ ((keyed_iff X edge).mp sat k hk))
  | size | hideatom => cases (show False from scope)

/-- Translate the positional part P after fixing the visible atoms of the datum. -/
noncomputable def translate (A : Finset Atom) (B P : Program) : Finset Requirement :=
  P.biUnion (requirements (A \ H B))

/-- The translation into scored requirements preserves the maximal-realization semantics.
Groups use the individual outsider exclusions in the source semantics. -/
theorem denotes_eq_requirements {Q : Program} (scope : ∀ c ∈ Q, Positional (A \ H B) c) :
    D A (B ∪ Q) = {R | ∃ w, Realizes A B (translate A B Q) R w} := by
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
    obtain ⟨w, valid, full⟩ := exists_complete R
    refine ⟨w, bg, valid, ?_⟩
    rw [translate, all_biUnion]
    intro c hc
    exact satisfies_requirements (scope c hc) bg valid full
      ((D_subset_denotes _ _ hr).2 c (Finset.mem_union_right _ hc))
  · rintro ⟨w, draw⟩
    obtain ⟨⟨wf, sat⟩, covers⟩ := coverage_iff_maximal.mpr draw.1
    refine coverage_iff_maximal.mp ⟨⟨wf, ?_⟩, by simpa only [Covers, hidden] using covers⟩
    intro c hc
    rcases Finset.mem_union.mp hc with hc | hc
    · exact sat c hc
    · exact kept_constraint_satisfied (scope c hc) draw fun u hu =>
        Finset.mem_biUnion.mpr ⟨c, hc, hu⟩

theorem infeasible_iff_empty {Q : Program} (scope : ∀ c ∈ Q, Positional (A \ H B) c) :
    ¬ Feasible A B (translate A B Q) ↔ D A (B ∪ Q) = ∅ := by
  rw [denotes_eq_requirements scope, Set.eq_empty_iff_forall_notMem]
  simp [Feasible]

end Spytial.Counterfactual.Global
