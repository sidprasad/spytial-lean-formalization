import Main

/-!
# Atom coverage on a fixed datum

The datum supplies a finite set of atoms independently of all selectors. In a covered
drawing, an atom of the datum is absent iff some positive hide rule selects it.
For positive programs, these drawings are exactly the maximal satisfying partial
maps on the datum. Every well-formed solution on that datum can be completed
without moving a box.
For a positive starting program, each covered drawing of an extension is the
restriction of some covered drawing of the original program. With negative rules
in the starting program this can fail, as shown by `never_group_counterexample`.
-/

namespace Spytial

/-- Only positive hiding rules suppress default visibility. -/
def hiddenBy : QualifiedConstraint → Finset Atom
  | ⟨.hideatom S, .always⟩ => S
  | _ => ∅

def H (P : Program) : Finset Atom := P.biUnion hiddenBy

/-- A partial map with exactly the visible atoms as its domain. -/
def Covers (A : Finset Atom) (P : Program) (R : Realization) : Prop :=
  ∀ a, (∃ b, R a = some b) ↔ a ∈ A \ H P

/-- The covered denotation uses the same well-formedness and satisfaction as Main. -/
def D (A : Finset Atom) (P : Program) : Set Realization :=
  {R | R ∈ WF ∧ modelsP R P ∧ Covers A P R}

/-- Every box of R' occurs unchanged at the same atom in R. -/
def Restricts (R' R : Realization) : Prop :=
  ∀ a b, R' a = some b → R a = some b

def Positive (P : Program) : Prop := ∀ q ∈ P, q.holds = .always

/-- No boxes for atoms outside the datum. Missing atoms are allowed. -/
def OnDatum (A : Finset Atom) (R : Realization) : Prop :=
  ∀ a b, R a = some b → a ∈ A

/-- Maximal under extension of partial maps, using only the satisfaction rules in Main. -/
def MaximalOn (A : Finset Atom) (P : Program) (R : Realization) : Prop :=
  R ∈ denotes P ∧ OnDatum A R ∧
    ∀ T ∈ denotes P, OnDatum A T → Restricts R T → T = R

variable {A : Finset Atom} {P Q : Program} {R R' : Realization} {a : Atom}

lemma H_mono (h : P ⊆ Q) : H P ⊆ H Q :=
  Finset.biUnion_subset_biUnion_of_subset_left hiddenBy h

lemma mem_H_iff : a ∈ H P ↔ ∃ S, ⟨.hideatom S, .always⟩ ∈ P ∧ a ∈ S := by
  constructor
  · intro ha
    obtain ⟨⟨c, mode⟩, hq, hs⟩ := Finset.mem_biUnion.mp ha
    cases mode <;> cases c <;> simp [hiddenBy] at hs
    exact ⟨_, hq, hs⟩
  · rintro ⟨S, hq, hs⟩
    exact Finset.mem_biUnion.mpr ⟨_, hq, hs⟩

lemma H_subset_atoms (P : Program) : H P ⊆ atoms_of_program P := by
  intro a ha
  obtain ⟨_, hq, hs⟩ := mem_H_iff.mp ha
  exact Finset.mem_biUnion.mpr ⟨_, hq, hs⟩

theorem covered_visible_iff (h : R ∈ D A P) (a : Atom) :
    (∃ b, R a = some b) ↔ a ∈ A ∧ a ∉ H P :=
  (h.2.2 a).trans Finset.mem_sdiff

theorem covered_none_iff (h : R ∈ D A P) (a : Atom) :
    R a = none ↔ a ∉ A ∨ a ∈ H P := by
  rw [← not_iff_not]
  change R a ≠ none ↔ _
  rw [Option.ne_none_iff_exists', covered_visible_iff h]
  simp

/-- Every omission in the datum has a matching hide rule, and every match is omitted. -/
theorem omitted_iff_hidden (h : R ∈ D A P) (ha : a ∈ A) :
    R a = none ↔ ∃ S, ⟨.hideatom S, .always⟩ ∈ P ∧ a ∈ S := by
  simp only [covered_none_iff h, ha, not_true_eq_false, false_or, mem_H_iff]

/-- Compare any two successful drawings. Adding a hide rule changes visibility only
for atoms in its selector, even with overlapping hides or negative rules. -/
theorem hide_effect (h : R ∈ D A P) {S : Selector₁}
    (h' : R' ∈ D A (insert ⟨.hideatom S, .always⟩ P)) (a : Atom) :
    R' a = none ↔ R a = none ∨ a ∈ S := by
  rw [covered_none_iff h', covered_none_iff h]
  simp [H, hiddenBy, or_comm, or_left_comm]

/-- An isolated atom in the datum still gets a box. -/
theorem unmentioned_visible (h : R ∈ D A P) (ha : a ∈ A) (hu : a ∉ atoms_of_program P) :
    ∃ b, R a = some b :=
  (covered_visible_iff h a).mpr ⟨ha, fun hm => hu (H_subset_atoms P hm)⟩

theorem D_subset_denotes (A : Finset Atom) (P : Program) : D A P ⊆ denotes P :=
  fun _ h => ⟨h.1, h.2.1⟩

lemma onDatum_of_mem_D (h : R ∈ D A P) : OnDatum A R :=
  fun a b hb => ((covered_visible_iff h a).mp ⟨b, hb⟩).1

theorem D_unsat_iff (A : Finset Atom) (P : Program) :
    D A P = ∅ ↔ ∀ R ∈ WF, Covers A P R → ¬ modelsP R P := by
  rw [Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h R hw hc hs => h R ⟨hw, hs, hc⟩, fun h R hR => h R hR.1 hR.2.2 hR.2.1⟩

theorem D_empty (A : Finset Atom) :
    D A ∅ = {R | R ∈ WF ∧ ∀ a, (∃ b, R a = some b) ↔ a ∈ A} := by
  ext R
  simp [D, modelsP, Covers, H]

/-- Ordinary inclusion with fixed visibility allows both qualifiers. -/
theorem D_subset_of_same_visibility (h : P ⊆ Q) (he : A \ H P = A \ H Q) :
    D A Q ⊆ D A P := by
  intro R hR
  refine ⟨hR.1, fun q hq => hR.2.1 q (h hq), fun a => ?_⟩
  rw [he]
  exact hR.2.2 a

theorem D_subset_of_same_hidden (A : Finset Atom) (h : P ⊆ Q) (he : H P = H Q) :
    D A Q ⊆ D A P :=
  D_subset_of_same_visibility h (by rw [he])

/-! ## Extending a finite drawing

Bound all old right edges by one rational number. Place new unit boxes strictly to
its right, with their spacing determined by atom identifiers. Cap each old group
boundary at the same bound. This preserves its exact membership, even if the old
boundary extended arbitrarily far to the right.
-/

section Extension

variable {S : Finset Atom} {x : ℚ}

private def BoundedRight (R : Realization) (x : ℚ) : Prop :=
  ∀ a b, R a = some b → b.x_tl + b.width ≤ x

private lemma exists_bound (hdom : ∀ a b, R a = some b → a ∈ S) :
    ∃ x, BoundedRight R x := by
  let edge (a : Atom) := match R a with
    | some b => b.x_tl + b.width
    | none => 0
  obtain ⟨x, hx⟩ := (S.finite_toSet.image edge).bddAbove
  refine ⟨x, fun a b hb => hx ?_⟩
  exact ⟨a, hdom a b hb, by simp [edge, hb]⟩

private def fresh (x : ℚ) (a : Atom) : Box :=
  ⟨x + 1 + 2 * a.id, 0, 1, 1, by norm_num, by norm_num⟩

private lemma fresh_right (x : ℚ) (a : Atom) : x < (fresh x a).x_tl := by
  change x < x + 1 + 2 * (a.id : ℚ)
  linarith [Nat.cast_nonneg (α := ℚ) a.id]

private lemma fresh_leftOf {a b : Atom} (x : ℚ) (h : a.id < b.id) :
    leftOf (fresh x a) (fresh x b) := by
  have hd : (a.id : ℚ) + 1 ≤ b.id := by exact_mod_cast h
  simp only [leftOf, fresh]
  linarith

private def fill (R : Realization) (S : Finset Atom) (x : ℚ) : Realization :=
  fun a => match R a with
    | some b => some b
    | none => if a ∈ S then some (fresh x a) else none

private lemma fill_restricts (R : Realization) (S : Finset Atom) (x : ℚ) :
    Restricts R (fill R S x) := by
  intro a b hb
  simp [fill, hb]

private lemma fill_origin {b : Box} (hb : fill R S x a = some b) :
    R a = some b ∨ b = fresh x a := by
  cases h : R a with
  | some c => left; simpa [fill, h] using hb
  | none =>
    right
    by_cases ha : a ∈ S
    · simpa [fill, h, ha] using hb.symm
    · simp [fill, h, ha] at hb

private lemma fill_domain (hdom : ∀ a b, R a = some b → a ∈ S) (x : ℚ) (a : Atom) :
    (∃ b, fill R S x a = some b) ↔ a ∈ S := by
  cases h : R a with
  | some b => simp [fill, h, hdom a b h]
  | none => by_cases ha : a ∈ S <;> simp [fill, h, ha]

private lemma fill_WF (hw : R ∈ WF) (hx : BoundedRight R x) (S : Finset Atom) :
    fill R S x ∈ WF := by
  have sep : ∀ a c b d, a ≠ c → fill R S x a = some b → fill R S x c = some d →
      ¬ overlap b d := by
    intro a c b d hac hb hd ho
    rcases fill_origin hb with hb | rfl <;> rcases fill_origin hd with hd | rfl
    · exact hw.2.1 a c b d hac hb hd ho
    · exact (not_lt_of_ge ((hx a b hb).trans (fresh_right x c).le)) ho.1.2
    · exact (not_lt_of_ge ((hx c d hd).trans (fresh_right x a).le)) ho.1.1
    · have hne : a.id ≠ c.id := fun he => hac (congrArg Atom.mk he)
      rcases lt_or_gt_of_ne hne with h | h
      · exact (not_lt_of_ge (fresh_leftOf x h).le) ho.1.2
      · exact (not_lt_of_ge (fresh_leftOf x h).le) ho.1.1
  refine ⟨fun _ b _ => ⟨b.width_pos, b.height_pos⟩, sep, ?_⟩
  intro a c b hac hb hc
  apply sep a c b b hac hb hc
  simp [overlap, b.width_pos, b.height_pos]

private def cap (x : ℚ) (g : GroupBoundary) : GroupBoundary :=
  {g with x_br := min g.x_br x}

/-- Capping the right edge never cuts through a member or brings an old outsider
inside. Newly placed boxes are strictly to the right of the capped boundary. -/
private lemma fill_group (hx : BoundedRight R x) (S : Finset Atom)
    {M : Set Atom} {g : GroupBoundary} (h : groupFits R M g) :
    groupFits (fill R S x) M (cap x g) := by
  constructor
  · intro a ha
    obtain ⟨b, hb, hl, ht, hr, hd⟩ := h.1 a ha
    exact ⟨b, fill_restricts R S x a b hb, hl, ht, le_min hr (hx a b hb), hd⟩
  · intro hM a ha b hb
    rcases fill_origin hb with old | rfl
    · rcases h.2 hM a ha b old with left | right | vertical
      · exact .inl left
      · exact .inr (.inl (lt_of_le_of_lt (min_le_left _ _) right))
      · exact .inr (.inr vertical)
    · exact .inr (.inl (lt_of_le_of_lt (min_le_right _ _) (fresh_right x a)))

end Extension

/-! ## Preservation of positive constraints -/

private lemma Restricts.preserves_lift₁ (hr : Restricts R' R) {S : Selector₁} {p : Box → Prop}
    (h : lift₁ R' S p) : lift₁ R S p := by
  intro a ha
  obtain ⟨b, hb, hp⟩ := h ha
  exact ⟨b, hr a b hb, hp⟩

private lemma Restricts.preserves_lift₂ (hr : Restricts R' R) {X : Selector₂}
    {p : Box → Box → Prop} (h : lift₂ R' X p) : lift₂ R X p := by
  intro a c hac
  obtain ⟨b, d, hb, hd, hp⟩ := h hac
  exact ⟨b, d, hr a b hb, hr c d hd, hp⟩

private lemma Restricts.preserves_pairs (hr : Restricts R' R) {L : List Atom} {k : ℕ}
    (h : allPairs_ok R' L k) : allPairs_ok R L k := by
  refine ⟨h.1, ?_⟩
  intro i j hij hj
  obtain ⟨⟨b, d, hb, hd, hh⟩, ⟨u, v, hu, hv, hvrel⟩⟩ := h.2 i j hij hj
  exact ⟨⟨b, d, hr _ b hb, hr _ d hd, hh⟩, ⟨u, v, hr _ u hu, hr _ v hv, hvrel⟩⟩

/-- Keep the witnessing rotation for each eligible maximal path, in either direction. -/
private lemma Restricts.preserves_cyclic (hr : Restricts R' R) {X : Selector₂} {rot : Rotation}
    (h : sat_cyclic R' X rot) : sat_cyclic R X rot := by
  cases rot <;> simp only [sat_cyclic, sat_cyclic_cw, sat_cyclic_ccw] at h ⊢ <;>
    intro L hL hn <;>
    obtain ⟨k, hk, hp⟩ := h L hL hn <;>
    exact ⟨k, hk, hr.preserves_pairs hp⟩

private lemma fill_models {x : ℚ} (hx : BoundedRight R' x)
    (hdom : ∀ a b, R' a = some b → a ∈ A \ H P) (hp : Positive P) (h : modelsP R' P) :
    modelsP (fill R' (A \ H P) x) P := by
  let S := A \ H P
  have hr := fill_restricts R' S x
  rintro ⟨c, mode⟩ hq
  have hm : mode = .always := hp _ hq
  subst mode
  have hc : modelsC R' c := h _ hq
  change modelsC (fill R' S x) c
  cases c with
  | orientation X d => cases d <;> exact hr.preserves_lift₂ hc
  | align X d => cases d <;> exact hr.preserves_lift₂ hc
  | size w t T => exact hr.preserves_lift₁ hc
  | cyclic X rot => exact hr.preserves_cyclic hc
  | group₁ T =>
    obtain ⟨g, hg⟩ := hc
    exact ⟨cap x g, fill_group hx S hg⟩
  | group₂ X _ =>
    obtain ⟨fam, hf⟩ := hc
    exact ⟨fun k => cap x (fam k), fun k hk => fill_group hx S (hf k hk)⟩
  | hideatom T =>
    intro a ha
    have hh : a ∈ H P := Finset.mem_biUnion.mpr ⟨_, hq, ha⟩
    by_contra hn
    have hv := (fill_domain hdom x a).mp (Option.ne_none_iff_exists'.mp hn)
    exact (Finset.mem_sdiff.mp hv).2 hh

/-! ## Coverage from the original semantics -/

private lemma visible_of_models (h : R ∈ denotes P) (hd : OnDatum A R)
    (a : Atom) (b : Box) (hb : R a = some b) : a ∈ A \ H P := by
  refine Finset.mem_sdiff.mpr ⟨hd a b hb, ?_⟩
  intro ha
  obtain ⟨_, hq, hs⟩ := mem_H_iff.mp ha
  exact Option.noConfusion (hb.symm.trans (h.2 _ hq a hs))

/-- Complete any well-formed, satisfying partial map on the datum. No coverage
assumption is needed, and every existing box stays fixed. -/
theorem complete_coverage (hp : Positive P) (h : R ∈ denotes P) (hd : OnDatum A R) :
    ∃ T ∈ D A P, Restricts R T := by
  have hdom := visible_of_models h hd
  obtain ⟨x, hx⟩ := exists_bound hdom
  exact ⟨fill R (A \ H P) x,
    ⟨fill_WF h.1 hx _, fill_models hx hdom hp h.2, fill_domain hdom x⟩,
    fill_restricts R _ x⟩

/-- For positive programs, coverage is equivalent to maximality among the original
solutions on this datum. Maximality itself makes no reference to hide selectors. -/
theorem coverage_iff_maximal (hp : Positive P) : R ∈ D A P ↔ MaximalOn A P R := by
  constructor
  · intro h
    refine ⟨D_subset_denotes A P h, onDatum_of_mem_D h, ?_⟩
    intro T ht hd hr
    funext a
    cases ha : R a with
    | some b => exact hr a b ha
    | none =>
      cases hb : T a with
      | none => rfl
      | some b =>
        obtain ⟨_, hc⟩ := (h.2.2 a).mpr (visible_of_models ht hd a b hb)
        simp [ha] at hc
  · rintro ⟨h, hd, hmax⟩
    obtain ⟨T, ht, hr⟩ := complete_coverage hp h hd
    exact hmax T (D_subset_denotes A P ht) (onDatum_of_mem_D ht) hr ▸ ht

/-- Each datum atom has a positive-sized box in a maximal solution precisely when
no positive hide rule selects it. The premise uses only the original semantics. -/
theorem atom_coverage (hp : Positive P) (hm : MaximalOn A P R) (ha : a ∈ A) :
    (∃ b, R a = some b ∧ 0 < b.width ∧ 0 < b.height) ↔
      ∀ S, ⟨.hideatom S, .always⟩ ∈ P → a ∉ S := by
  have h := (coverage_iff_maximal hp).mpr hm
  simp only [Box.width_pos, Box.height_pos, and_true, covered_visible_iff h, ha, true_and,
    mem_H_iff, not_exists, not_and]

/-- Adding rules to a positive program preserves the surviving boxes of each covered
drawing in some covered drawing of the smaller program. Added rules may have either
qualifier. No well-scopedness assumption on selectors is needed. -/
theorem covered_refinement (A : Finset Atom) (hp : Positive P) (h : P ⊆ Q) :
    ∀ R' ∈ D A Q, ∃ R ∈ D A P, Restricts R' R := by
  intro R' hR
  exact complete_coverage hp (antimonotonicity h (D_subset_denotes A Q hR)) (onDatum_of_mem_D hR)

/-! ## The empty program and visibility examples -/

def blank : Realization := fun _ => none

lemma blank_WF : blank ∈ WF := by simp [WF, well_formed, blank]

/-- The empty program can draw every finite datum, including the empty datum. -/
theorem D_empty_nonempty (A : Finset Atom) : (D A ∅).Nonempty := by
  have hblank : blank ∈ denotes ∅ := denotes_empty.symm ▸ blank_WF
  obtain ⟨R, hR, _⟩ := complete_coverage (A := A)
    (by simp [Positive]) hblank (by simp [OnDatum, blank])
  exact ⟨R, hR⟩

theorem blank_not_default (h : A.Nonempty) : blank ∉ D A ∅ := by
  obtain ⟨a, ha⟩ := h
  intro hb
  rw [D_empty] at hb
  simpa [blank] using (hb.2 a).mpr ha

/-- With only a hide rule, all and only the default drawings of the remaining datum
are possible. In particular, every selector leaves a satisfiable program. -/
theorem D_hide (A : Finset Atom) (S : Selector₁) :
    D A {⟨.hideatom S, .always⟩} = D (A \ S) ∅ := by
  rw [D_empty]
  ext R
  constructor
  · intro h
    exact ⟨h.1, by simpa [Covers, H, hiddenBy] using h.2.2⟩
  · rintro ⟨hw, hd⟩
    refine ⟨hw, ?_, by simpa [Covers, H, hiddenBy] using hd⟩
    simp only [modelsP, Finset.mem_singleton, forall_eq, modelsQC_always, modelsC, sat_hide]
    intro a ha
    by_contra hn
    exact (Finset.mem_sdiff.mp ((hd a).mp (Option.ne_none_iff_exists'.mp hn))).2 ha

/-- Adding one hide rule can break ordinary inclusion even on a singleton datum. -/
theorem hide_singleton (a : Atom) :
    D {a} {⟨.hideatom {a}, .always⟩} = {blank} := by
  ext R
  constructor
  · intro hR
    show R = blank
    funext c
    apply (covered_none_iff hR c).mpr
    by_cases hc : c = a <;> simp [H, hiddenBy, hc]
  · rintro (rfl : R = blank)
    refine ⟨blank_WF, ?_, ?_⟩
    · simp [modelsP, modelsC, sat_hide, blank]
    · simp [Covers, H, hiddenBy, blank]

theorem hide_breaks_inclusion (a : Atom) :
    ¬ D {a} {⟨.hideatom {a}, .always⟩} ⊆ D {a} ∅ := by
  rw [hide_singleton]
  exact fun h => blank_not_default (Finset.singleton_nonempty a) (h (Set.mem_singleton blank))

/-- Hiding one of two atoms leaves a box for the unmentioned one. -/
theorem hide_one_of_two {a c : Atom} (hne : c ≠ a) :
    ∃ R ∈ D {a, c} {⟨.hideatom {a}, .always⟩}, R a = none ∧ ∃ b, R c = some b := by
  rw [D_hide]
  obtain ⟨R, hR⟩ := D_empty_nonempty ({a, c} \ {a})
  exact ⟨R, hR, (covered_none_iff hR a).mpr (by simp),
    (covered_visible_iff hR c).mpr (by simp [hne, H])⟩

/-- A positive size requirement and a positive hide rule cannot share an atom. -/
theorem size_hide_conflict {w t : PosRat} {S T : Selector₁}
    (hs : ⟨.size w t S, .always⟩ ∈ P) (hh : ⟨.hideatom T, .always⟩ ∈ P)
    (has : a ∈ S) (hat : a ∈ T) : D A P = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro R hR
  obtain ⟨b, hb, _⟩ := hR.2.1 _ hs has
  exact (covered_visible_iff hR a |>.mp ⟨b, hb⟩).2 (Finset.mem_biUnion.mpr ⟨_, hh, hat⟩)

/-- A negative group rule in the smaller program can defeat even restriction
refinement. The sole visible atom fits its own boundary. Hiding it makes the
positive group impossible, satisfying the negative rule. -/
theorem never_group_counterexample (a : Atom) :
    let P : Program := {⟨.group₁ {a}, .never⟩}
    let Q := P ∪ {⟨.hideatom {a}, .always⟩}
    P ⊆ Q ∧ D {a} P = ∅ ∧ blank ∈ D {a} Q ∧
      ¬ (∀ R' ∈ D {a} Q, ∃ R ∈ D {a} P, Restricts R' R) := by
  intro P Q
  have hempty : D {a} P = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro R hR
    obtain ⟨b, hb⟩ := (covered_visible_iff hR a).mpr (by simp [P, H, hiddenBy])
    have hn : ¬ sat_group₁_core R {a} :=
      hR.2.1 ⟨.group₁ {a}, .never⟩ (Finset.mem_singleton_self _)
    apply hn
    refine ⟨⟨b.x_tl, b.y_tl, b.x_tl + b.width, b.y_tl + b.height⟩, ?_, ?_⟩
    · intro c hc
      obtain rfl := Finset.mem_singleton.mp hc
      exact ⟨b, hb, by simp [contains]⟩
    · simp
  have hblank : blank ∈ D {a} Q := by
    have hg : ¬ sat_group₁_core blank {a} := by
      rintro ⟨g, h⟩
      simpa [blank] using h.1 a (Finset.mem_singleton_self _)
    refine ⟨blank_WF, ?_, ?_⟩
    · simp [Q, P, modelsP, modelsNegC, modelsC, hg, sat_hide, blank]
    · simp [Q, P, Covers, H, hiddenBy, blank]
  refine ⟨Finset.subset_union_left, hempty, hblank, ?_⟩
  intro href
  obtain ⟨R, hR, _⟩ := href blank hblank
  simp [hempty] at hR

end Spytial
