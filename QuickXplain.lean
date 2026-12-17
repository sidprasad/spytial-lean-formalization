import Counterfactuals

/-!
# Computing a conflict and its repair

[Junker's QuickXplain](https://cdn.aaai.org/AAAI/2004/AAAI04-027.pdf) finds one irreducible
conflict given a conclusive feasibility test.
See [Rodler's correctness proof](https://doi.org/10.1007/s10462-022-10149-w).
-/

namespace Spytial.Counterfactual

variable {α : Type*} [DecidableEq α] {Feas : Finset α → Prop}

section QuickXplain

/-- `I` is a minimal subset of `C` that is infeasible together with the fixed background `B`. -/
private def Explains (Feas : Finset α → Prop) (B C I : Finset α) : Prop :=
  I ⊆ C ∧ ¬ Feas (B ∪ I) ∧ ∀ x ∈ I, Feas (B ∪ I.erase x)

/-- Hold the left half fixed while minimizing the right half, then hold the
remaining right half fixed while minimizing the left. Skip the test of `B` if known feasible. -/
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

/-- Starting from any infeasible sublist still yields an IIS of the original set. -/
theorem quickXplain_isIIS (mono : Antimono Feas) (empty : Feas ∅)
    {P : Finset α} {xs : List α} (sub : xs.toFinset ⊆ P) (bad : ¬ Feas xs.toFinset) :
    IsIIS Feas P (shrink Feas ∅ xs false) := by
  have h := shrink_correct mono ∅ xs false (fun _ => empty) (by simpa using bad)
  simp only [Explains, Finset.empty_union] at h
  exact ⟨h.1.trans sub, h.2⟩

/-- Run QuickXplain on the full set of requirements with an empty initial background. -/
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

/-- Keeping as many requirements as possible is equivalent to deleting as few as possible. -/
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

section Search

variable [DecidablePred Feas]

theorem quickXplain_valid (mono : Antimono Feas) (empty : Feas ∅) (P : Finset α)
    (bad : ¬ Feas P) : quickXplain Feas P ⊆ P ∧ ¬ Feas (quickXplain Feas P) :=
  let h := quickXplain_correct mono empty P bad
  ⟨h.1, h.2.1⟩

/-- With QuickXplain, every solution at the first successful budget gives a minimum repair. -/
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
