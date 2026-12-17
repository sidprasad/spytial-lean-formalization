import Counterfactuals

/-!
# Computing a conflict and its repair

QuickXplain takes an ordered list of candidates. Its feasibility oracle must give a correct
verdict on every call. A caller with an inconclusive check must abort diagnosis. The proofs
below are independent of which IIS is returned when several are available.
-/

namespace Spytial.Counterfactual

variable {α : Type*} [DecidableEq α] {Feas : Finset α → Prop}

section QuickXplain

/-- An irreducible conflict relative to a background B that cannot be deleted here. -/
private def Explains (Feas : Finset α → Prop) (B C I : Finset α) : Prop :=
  I ⊆ C ∧ ¬ Feas (B ∪ I) ∧ ∀ x ∈ I, Feas (B ∪ I.erase x)

/-- Shrink the right half with the entire left half present, then the left with
only the necessary right half. A caller may skip the background test if it knows B is feasible. -/
def shrink (Feas : Finset α → Prop) [DecidablePred Feas] (B : Finset α) (xs : List α)
    (checkBase : Bool) : Finset α :=
  if checkBase && !decide (Feas B) then ∅
  else if xs.length ≤ 1 then xs.toFinset
  else
    let left := xs.take (xs.length / 2)
    let right := xs.drop (xs.length / 2)
    let r := shrink Feas (B ∪ left.toFinset) right true
    let l := shrink Feas (B ∪ r) left (decide (r ≠ ∅))
    l ∪ r
termination_by xs.length
decreasing_by all_goals (simp; omega)

private theorem explains_union (mono : Antimono Feas) {B L R l r : Finset α}
    (hr : Explains Feas (B ∪ L) R r) (hl : Explains Feas (B ∪ r) L l) :
    Explains Feas B (L ∪ R) (l ∪ r) := by
  refine ⟨Finset.union_subset_union hl.1 hr.1, ?_, ?_⟩
  · simpa only [Finset.union_assoc, Finset.union_comm r l] using hl.2.1
  intro x hx
  rw [Finset.erase_union_distrib]
  rcases Finset.mem_union.mp hx with h | h
  · apply mono _ (hl.2.2 x h)
    rw [Finset.union_assoc, Finset.union_comm r]
    exact Finset.union_subset_union (subset_refl _)
      (Finset.union_subset_union (subset_refl _) (r.erase_subset x))
  · apply mono _ (hr.2.2 x h)
    rw [Finset.union_assoc]
    exact Finset.union_subset_union (subset_refl _)
      (Finset.union_subset_union ((l.erase_subset x).trans hl.1) (subset_refl _))

variable [DecidablePred Feas]

private theorem shrink_correct (mono : Antimono Feas) (B : Finset α) (xs : List α)
    (checkBase : Bool) (known : checkBase = false → Feas B) (bad : ¬ Feas (B ∪ xs.toFinset)) :
    Explains Feas B xs.toFinset (shrink Feas B xs checkBase) := by
  rw [shrink]
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    simpa [Explains] using h.2
  · rename_i h
    have base : Feas B := by
      cases checkBase
      · exact known rfl
      · simpa using h
    split
    · rename_i short
      refine ⟨subset_refl _, bad, ?_⟩
      intro x hx
      match xs with
      | [] => simp at hx
      | [a] => simp at hx; subst x; simpa using base
      | a :: b :: rest => simp at short
    · let left := xs.take (xs.length / 2)
      let right := xs.drop (xs.length / 2)
      let r := shrink Feas (B ∪ left.toFinset) right true
      have parts : left.toFinset ∪ right.toFinset = xs.toFinset := by
        rw [← List.toFinset_append, List.take_append_drop]
      have hr : Explains Feas (B ∪ left.toFinset) right.toFinset r :=
        shrink_correct mono _ right true (by simp) (by rwa [Finset.union_assoc, parts])
      have hl := shrink_correct mono (B ∪ r) left (decide (r ≠ ∅))
        (by simp; intro he; simpa [he] using base)
        (by rw [Finset.union_assoc, Finset.union_comm r, ← Finset.union_assoc]; exact hr.2.1)
      exact parts ▸ explains_union mono hr hl
termination_by xs.length
decreasing_by all_goals (simp; omega)

/-- Any proved-infeasible sublist suffices. In particular Core can use the prefix ending
at the first contradiction among the mandatory requirements. -/
theorem quickXplain_isIIS (mono : Antimono Feas) (empty : Feas ∅)
    {P : Finset α} {xs : List α} (sub : xs.toFinset ⊆ P) (bad : ¬ Feas xs.toFinset) :
    IsIIS Feas P (shrink Feas ∅ xs false) := by
  have h := shrink_correct mono ∅ xs false (fun _ => empty) (by simpa using bad)
  simp only [Explains, Finset.empty_union] at h
  exact ⟨h.1.trans sub, h.2⟩

/-- Supply QuickXplain as the conflict extractor for deletion-budget search. -/
noncomputable def quickXplain (Feas : Finset α → Prop) [DecidablePred Feas]
    (P : Finset α) : Finset α :=
  shrink Feas ∅ P.toList false

theorem quickXplain_correct (mono : Antimono Feas) (empty : Feas ∅)
    (P : Finset α) (bad : ¬ Feas P) : IsIIS Feas P (quickXplain Feas P) :=
  quickXplain_isIIS mono empty (xs := P.toList) (by simp) (by simpa using bad)

end QuickXplain

/-! ## Minimum repairs -/

/-- A repair is the set of requirements we drop. -/
def IsRepair (Feas : Finset α → Prop) (P E : Finset α) : Prop :=
  E ⊆ P ∧ Feas (P \ E)

def IsMinimumRepair (Feas : Finset α → Prop) (P E : Finset α) : Prop :=
  IsRepair Feas P E ∧ ∀ E', IsRepair Feas P E' → E.card ≤ E'.card

/-- Hitting every IIS is both necessary and sufficient for a repair. -/
theorem repair_iff_hits_every_iis (mono : Antimono Feas) {P E : Finset α} (sub : E ⊆ P) :
    IsRepair Feas P E ↔ ∀ I, IsIIS Feas P I → ∃ c ∈ I, c ∈ E := by
  constructor
  · intro repair I iis
    obtain ⟨c, hc, out⟩ := feasible_hits_every_iis mono repair.2 iis
    exact ⟨c, hc, Classical.byContradiction fun h => out (Finset.mem_sdiff.mpr ⟨iis.1 hc, h⟩)⟩
  · intro hits
    refine ⟨sub, ?_⟩
    by_contra bad
    obtain ⟨I, iis, inside⟩ := iis_within (P := P) Finset.sdiff_subset bad
    obtain ⟨c, hc, dropped⟩ := hits I iis
    exact (Finset.mem_sdiff.mp (inside hc)).2 dropped

/-- Complementation exchanges the two optimization problems, including ties. -/
theorem maximum_iff_minimum_repair {P M : Finset α} (sub : M ⊆ P) :
    IsMaximumFeasible Feas P M ↔ IsMinimumRepair Feas P (P \ M) := by
  have count := Finset.card_sdiff_add_card_eq_card sub
  constructor
  · intro best
    refine ⟨⟨Finset.sdiff_subset, ?_⟩, ?_⟩
    · rw [Finset.sdiff_sdiff_eq_self sub]
      exact best.2.1
    · intro E repair
      have hmax := best.2.2 _ Finset.sdiff_subset repair.2
      have total := Finset.card_sdiff_add_card_eq_card repair.1
      omega
  · intro best
    refine ⟨sub, ?_, ?_⟩
    · simpa only [Finset.sdiff_sdiff_eq_self sub] using best.1.2
    · intro S hs sat
      have hmin := best.2 (P \ S) ⟨Finset.sdiff_subset, by rwa [Finset.sdiff_sdiff_eq_self hs]⟩
      have total := Finset.card_sdiff_add_card_eq_card hs
      omega

/-- Every deletion is necessary for this repair. Some IIS is hit only by that deletion. -/
theorem IsMinimumRepair.unique_hit (mono : Antimono Feas) {P E : Finset α}
    (best : IsMinimumRepair Feas P E) {c : α} (hc : c ∈ E) :
    ∃ I, IsIIS Feas P I ∧ I ∩ E = {c} := by
  have h : ¬ IsRepair Feas P (E.erase c) :=
    fun h => (Finset.card_erase_lt_of_mem hc).not_ge (best.2 _ h)
  rw [repair_iff_hits_every_iis mono ((E.erase_subset _).trans best.1.1)] at h
  push_neg at h
  obtain ⟨I, hi, miss⟩ := h
  obtain ⟨x, hx, he⟩ := (repair_iff_hits_every_iis mono best.1.1).mp best.1 I hi
  have eq : ∀ y ∈ I, y ∈ E → y = c :=
    fun y hy hyE => Classical.byContradiction fun ne => miss y hy (Finset.mem_erase.mpr ⟨ne, hyE⟩)
  have : x = c := eq x hx he
  subst x
  exact ⟨I, hi, Finset.ext fun y => by
    rw [Finset.mem_inter, Finset.mem_singleton]
    exact ⟨fun h => eq y h.1 h.2, fun h => h.symm ▸ ⟨hx, hc⟩⟩⟩

/-- Disjoint conflicts need distinct deletions. This also works for conflicts
that only arise after a particular choice of rotations. -/
theorem card_le_of_disjoint_hits {C : Finset (Finset α)} {E : Finset α}
    (disjoint : (C : Set (Finset α)).PairwiseDisjoint id)
    (hit : ∀ I ∈ C, ∃ u ∈ I, u ∈ E) : C.card ≤ E.card := by
  have pick (I : ↥C) : ∃ u : ↥E, u.val ∈ I.val := by
    obtain ⟨u, hi, he⟩ := hit I.val I.property
    exact ⟨⟨u, he⟩, hi⟩
  choose f hf using pick
  have inj : Function.Injective f := by
    intro I J eq
    apply Subtype.ext
    by_contra ne
    have sep : Disjoint I.val J.val := disjoint I.property J.property ne
    exact Finset.disjoint_left.mp sep (hf I) (by rw [eq]; exact hf J)
  simpa using Fintype.card_le_of_injective f inj

theorem disjoint_iis_bound (mono : Antimono Feas) {P : Finset α} {C : Finset (Finset α)}
    (disjoint : (C : Set (Finset α)).PairwiseDisjoint id)
    (iis : ∀ I ∈ C, IsIIS Feas P I) :
    ∀ E, IsRepair Feas P E → C.card ≤ E.card :=
  fun _ repair => card_le_of_disjoint_hits disjoint fun I hI =>
    (repair_iff_hits_every_iis mono repair.1).mp repair I (iis I hI)

section Search

variable [DecidablePred Feas]

theorem quickXplain_valid (mono : Antimono Feas) (empty : Feas ∅) (P : Finset α)
    (bad : ¬ Feas P) : quickXplain Feas P ⊆ P ∧ ¬ Feas (quickXplain Feas P) :=
  let h := quickXplain_correct mono empty P bad
  ⟨h.1, h.2.1⟩

/-- Search may start at a certified lower bound. It may also try a proposed repair first.
Only failures at smaller budgets need the full conflict-directed search. -/
theorem optimal_of_first_budget (mono : Antimono Feas) (empty : Feas ∅)
    {P M : Finset α} {lo k : ℕ} (bound : ∀ E, IsRepair Feas P E → lo ≤ E.card)
    (sub : M ⊆ P) (sat : Feas M) (budget : (P \ M).card ≤ k)
    (first : ∀ j, lo ≤ j → j < k → ¬ ∃ T, RepairLeaf Feas (quickXplain Feas) j P T) :
    IsMinimumRepair Feas P (P \ M) := by
  refine ⟨⟨Finset.sdiff_subset, by rwa [Finset.sdiff_sdiff_eq_self sub]⟩, ?_⟩
  intro E repair
  by_contra! cheaper
  have count := Finset.card_sdiff_add_card_eq_card repair.1
  obtain ⟨T, leaf, _⟩ := repairLeaf_covers mono (quickXplain_valid mono empty)
    Finset.sdiff_subset repair.2 (k := E.card) (by omega)
  exact first _ (bound E repair) (cheaper.trans_le budget) ⟨T, leaf⟩

/-- QuickXplain discharges the conflict-extractor premise of the budget search. -/
theorem quickXplain_repair (mono : Antimono Feas) (empty : Feas ∅) (P : Finset α) :
    ∃ k ≤ P.card, (∀ j < k, ¬ ∃ T, RepairLeaf Feas (quickXplain Feas) j P T) ∧
      (∃ M, RepairLeaf Feas (quickXplain Feas) k P M) ∧
      ∀ M, RepairLeaf Feas (quickXplain Feas) k P M →
        IsMaximumFeasible Feas P M ∧ IsMinimumRepair Feas P (P \ M) := by
  classical
  have valid := quickXplain_valid mono empty
  obtain ⟨M, leaf, _⟩ := repairLeaf_covers mono valid (Finset.empty_subset P) empty
    (k := P.card) (by simp)
  have last : ∃ T, RepairLeaf Feas (quickXplain Feas) P.card P T := ⟨M, leaf⟩
  have found : ∃ k T, RepairLeaf Feas (quickXplain Feas) k P T := ⟨P.card, last⟩
  have first : ∀ j < Nat.find found, ¬ ∃ T, RepairLeaf Feas (quickXplain Feas) j P T :=
    fun _ hj => Nat.find_min found hj
  refine ⟨Nat.find found, Nat.find_min' found last, first, Nat.find_spec found, fun T ht => ?_⟩
  have best := first_repair_isMaximum mono valid ht first
  exact ⟨best, (maximum_iff_minimum_repair best.1).mp best⟩

end Search

end Spytial.Counterfactual
