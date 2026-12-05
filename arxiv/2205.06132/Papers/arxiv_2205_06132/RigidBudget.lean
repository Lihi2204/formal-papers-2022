module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleni Batziou, Martin Bichler, Maximilian
   Fichtl, "Assignment Markets with Budget Constraints", arXiv:2205.06132,
   https://arxiv.org/abs/2205.06132. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06132.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rigid-Budget Equivalence (Repair of Lemma 5) and Core-Price Integrality

Two foundational theorems supporting the unconditional proof of Theorem 3 (`thm:mbsbm-compl`) in
`Complexity.lean`:

1. **Rigid-Budget Equivalence Lemma (sharp repair of Lemma 5, `lem:generality`)**: in any
   zero-reserve assignment market whose valuations are multiples of `K > max_i b^i` with pairwise
   distinct positive valuations per buyer, an assignment `μ` admits a core-supporting real price
   vector `p : Option S → ℝ` if and only if `μ` is budget-stable (`IsBudgetStable`), and in fact
   if and only if `(μ, M.budgetPrice μ)` is a core outcome.
2. **Difference-Constraint Integrality Theorem (`exists_int_coreOutcome_of_real`)**: for any
   finite assignment market `M` with integer valuations, budgets, and reserve prices, every
   real-price core outcome `(μ, p)` admits an integer price vector `pNat : Option S → ℕ`
   supporting the same assignment `μ` as a core outcome, with `pNat none = 0` and
   `pNat (some s) ≤ max (max_i b^i) (max_s r_s)` (in fact bounded by `b^i` if `μ i = some s` and
   equal to `r_s` if `s` is unassigned). This establishes `MBSBM ∈ NP` with polynomial-size
   integer certificates.

## Main definitions

* `Papers.arxiv_2205_06132.AssignmentMarket.IsBudgetStable`: combinatorial budget-stability.
* `Papers.arxiv_2205_06132.AssignmentMarket.budgetPrice`: canonical budget-equal pricing.

## Main results

* `Papers.arxiv_2205_06132.AssignmentMarket.exists_corePrice_iff_isBudgetStable`:
  existence of a core-supporting real price vector is equivalent to `IsBudgetStable`.
* `Papers.arxiv_2205_06132.AssignmentMarket.isCoreOutcome_budgetPrice_iff`:
  sharp repair of Lemma 5 showing `M.budgetPrice μ` suffices under rigid-budget valuations.
* `Papers.arxiv_2205_06132.AssignmentMarket.exists_int_coreOutcome_of_real`:
  every real-price core outcome of a finite integer market admits a bounded integer core price
  vector for the same assignment `μ`.
-/

public section

namespace Papers.arxiv_2205_06132

open scoped BigOperators

universe u v

namespace AssignmentMarket

variable {B : Type u} {S : Type v}

/-! ### Section 1: Rigid-Budget Equivalence Lemma (Sharp Repair of Lemma 5) -/

/-- Purely combinatorial **budget-stability** condition on an assignment `μ`: whenever bidder `i`
strictly prefers real item `s` to `μ(i)` in raw valuation (`v_i(μ(i)) < v_i(s)`), item `s` must be
assigned to some bidder `i'` with positive valuation `v_{i'}(s) > 0` and budget `b^{i'} ≥ b^i`. -/
@[expose] def IsBudgetStable (M : AssignmentMarket B S) (μ : B → Option S) : Prop :=
  IsAssignment μ ∧
    ∀ i : B, ∀ s : S, M.itemVal i (μ i) < M.val i s →
      ∃ i' : B, μ i' = some s ∧ 0 < M.val i' s ∧ M.budget i ≤ M.budget i'

/-- Canonical budget-equal price vector associated with an assignment `μ`: every real item
assigned to a buyer `i'` with positive valuation `v_{i'}(s) > 0` is priced at `b^{i'}`, and all
other items (including `none`) are priced at `0`. -/
noncomputable def budgetPrice (M : AssignmentMarket B S) (μ : B → Option S) : Option S → ℝ := by
  classical
  exact fun j =>
    match j with
    | none => 0
    | some s =>
        if h : ∃ i' : B, μ i' = some s ∧ 0 < M.val i' s then
          (M.budget (Classical.choose h) : ℝ)
        else 0

theorem budgetPrice_none (M : AssignmentMarket B S) (μ : B → Option S) :
    M.budgetPrice μ none = 0 := by
  classical
  rfl

theorem budgetPrice_some_of_assigned (M : AssignmentMarket B S) {μ : B → Option S}
    (hμ : IsAssignment μ) {i' : B} {s : S} (h : μ i' = some s) (hpos : 0 < M.val i' s) :
    M.budgetPrice μ (some s) = (M.budget i' : ℝ) := by
  classical
  have hex : ∃ i : B, μ i = some s ∧ 0 < M.val i s := ⟨i', h, hpos⟩
  simp only [budgetPrice, hex, ↓reduceDIte]
  have heq : Classical.choose hex = i' := hμ _ i' s (Classical.choose_spec hex).1 h
  rw [heq]

theorem budgetPrice_some_of_no_pos (M : AssignmentMarket B S) {μ : B → Option S} {s : S}
    (h : ∀ i' : B, μ i' = some s → M.val i' s = 0) :
    M.budgetPrice μ (some s) = 0 := by
  classical
  have hnot : ¬ ∃ i' : B, μ i' = some s ∧ 0 < M.val i' s := by
    rintro ⟨i', hi', hpos⟩
    exact absurd (h i' hi') (Nat.ne_of_gt hpos)
  simp only [budgetPrice, hnot, ↓reduceDIte]

theorem budgetPrice_nonneg (M : AssignmentMarket B S) (μ : B → Option S) (j : Option S) :
    0 ≤ M.budgetPrice μ j := by
  classical
  cases j with
  | none => simp [budgetPrice]
  | some s =>
    dsimp only [budgetPrice]
    split_ifs
    · exact Nat.cast_nonneg _
    · exact le_rfl

/-- Forward direction of the Rigid-Budget Equivalence Lemma: in a zero-reserve market where all
valuations are multiples of `K > max_i b^i`, every core-stable assignment (under arbitrary real
prices `p`) is budget-stable. -/
theorem isBudgetStable_of_isCoreOutcome (M : AssignmentMarket B S)
    (hr : ∀ s : S, M.reserve s = 0) {K : ℕ} (hK : ∀ i : B, M.budget i < K)
    (hdiv : ∀ i : B, ∀ s : S, K ∣ M.val i s)
    {μ : B → Option S} {p : Option S → ℝ} (hc : M.IsCoreOutcome μ p) :
    M.IsBudgetStable μ := by
  refine ⟨hc.isOutcome.isAssignment, fun i s hlt => ?_⟩
  have hdivμ : K ∣ M.itemVal i (μ i) := by
    cases h : μ i with
    | none => exact dvd_zero K
    | some s₀ => exact hdiv i s₀
  obtain ⟨a, ha⟩ := hdivμ
  obtain ⟨b, hb⟩ := hdiv i s
  have hgap : M.itemVal i (μ i) + K ≤ M.val i s := by
    rw [ha, hb] at hlt ⊢
    have hab : a < b := Nat.lt_of_mul_lt_mul_left hlt
    calc K * a + K = K * (a + 1) := by ring
      _ ≤ K * b := Nat.mul_le_mul_left K (Nat.succ_le_of_lt hab)
  have hp_ge : (M.budget i : ℝ) ≤ p (some s) := by
    by_contra hp_lt
    push Not at hp_lt
    have hnonneg : 0 ≤ p (μ i) := hc.isOutcome.isPriceVector.nonneg (μ i)
    have hK_real : (M.budget i : ℝ) < (K : ℝ) := Nat.cast_lt.mpr (hK i)
    have hgap_real : (M.itemVal i (μ i) : ℝ) + (K : ℝ) ≤ (M.val i s : ℝ) := by
      exact_mod_cast hgap
    have hutil_lt : M.utility i (μ i) p < M.utility i (some s) p := by
      rw [M.utility_lt_utility_iff_of_le (hc.isOutcome.budget_feasible i) (le_of_lt hp_lt)]
      simp only [itemVal_some]
      linarith
    exact hc.no_blocking i (some s) ⟨hutil_lt, hp_lt⟩
  have hp_pos : (M.reserve s : ℝ) < p (some s) := by
    rw [hr s, Nat.cast_zero]
    exact lt_of_lt_of_le (Nat.cast_pos.mpr (M.budget_pos i)) hp_ge
  obtain ⟨i', hi'⟩ := hc.isOutcome.exists_assigned_of_reserve_lt hp_pos
  have hbud_le : M.budget i ≤ M.budget i' := by
    have h1 : (M.budget i : ℝ) ≤ M.budget i' :=
      le_trans hp_ge (hi' ▸ hc.isOutcome.budget_feasible i')
    exact_mod_cast h1
  have hval_pos : 0 < M.val i' s := by
    have hir : p (some s) ≤ (M.val i' s : ℝ) := by
      simpa only [hi', itemVal_some] using hc.buyer_ir i'
    have hposR : (0 : ℝ) < (M.val i' s : ℝ) :=
      lt_of_lt_of_le (lt_of_lt_of_le (Nat.cast_pos.mpr (M.budget_pos i)) hp_ge) hir
    exact_mod_cast hposR
  exact ⟨i', hi', hval_pos, hbud_le⟩

/-- Reverse direction of the Rigid-Budget Equivalence Lemma: in a zero-reserve market where all
valuations are multiples of `K > max_i b^i` and each buyer's positive valuations are pairwise
distinct, every budget-stable assignment `μ` is core-stable at `M.budgetPrice μ`. -/
theorem isCoreOutcome_budgetPrice_of_isBudgetStable (M : AssignmentMarket B S)
    (hr : ∀ s : S, M.reserve s = 0) {K : ℕ} (hK : ∀ i : B, M.budget i < K)
    (hdiv : ∀ i : B, ∀ s : S, K ∣ M.val i s)
    (hdist : ∀ i : B, ∀ s₁ s₂ : S, 0 < M.val i s₁ → M.val i s₁ = M.val i s₂ → s₁ = s₂)
    {μ : B → Option S} (hbs : M.IsBudgetStable μ) :
    M.IsCoreOutcome μ (M.budgetPrice μ) := by
  have hOut : M.IsOutcome μ (M.budgetPrice μ) := by
    refine ⟨hbs.1, ⟨M.budgetPrice_none μ, fun s => ?_⟩, fun i => ?_, fun s hunm => ?_⟩
    · rw [hr s, Nat.cast_zero]; exact M.budgetPrice_nonneg μ (some s)
    · cases h : μ i with
      | none => rw [M.budgetPrice_none μ]; exact Nat.cast_nonneg _
      | some s =>
        by_cases hpos : 0 < M.val i s
        · rw [M.budgetPrice_some_of_assigned hbs.1 h hpos]
        · have hz : M.val i s = 0 := Nat.eq_zero_of_not_pos hpos
          rw [M.budgetPrice_some_of_no_pos fun i' hi' => by rw [hbs.1 i' i s hi' h]; exact hz]
          exact Nat.cast_nonneg _
    · rw [hr s, Nat.cast_zero]
      exact M.budgetPrice_some_of_no_pos fun i' hi' => False.elim (hunm i' hi')
  have hir : ∀ i : B, M.budgetPrice μ (μ i) ≤ (M.itemVal i (μ i) : ℝ) := by
    intro i
    cases h : μ i with
    | none => simp [M.budgetPrice_none μ]
    | some s =>
      by_cases hpos : 0 < M.val i s
      · rw [M.budgetPrice_some_of_assigned hbs.1 h hpos]
        obtain ⟨q, hq⟩ := hdiv i s
        have hqpos : 1 ≤ q := by
          rcases q with _ | q'
          · simp [hq] at hpos
          · omega
        have hKle : K ≤ M.val i s := by
          calc K = K * 1 := (mul_one K).symm
            _ ≤ K * q := Nat.mul_le_mul_left K hqpos
            _ = M.val i s := hq.symm
        have : M.budget i ≤ M.val i s := le_trans (le_of_lt (hK i)) hKle
        exact_mod_cast this
      · have hz : M.val i s = 0 := Nat.eq_zero_of_not_pos hpos
        rw [M.budgetPrice_some_of_no_pos fun i' hi' => by rw [hbs.1 i' i s hi' h]; exact hz]
        simp [hz]
  refine ⟨hOut, fun i j ⟨hutil, hlt⟩ => ?_⟩
  rw [M.utility_lt_utility_iff_of_le (hOut.budget_feasible i) (le_of_lt hlt)] at hutil
  cases j with
  | none =>
    simp only [itemVal_none, Nat.cast_zero, M.budgetPrice_none μ, sub_self] at hutil
    linarith [hir i]
  | some s =>
    simp only [itemVal_some] at hutil
    by_cases hsame : μ i = some s
    · rw [hsame] at hutil
      simp only [itemVal_some] at hutil
      linarith
    · by_cases hpos : 0 < M.val i s
      · have hne : M.val i s ≠ M.itemVal i (μ i) := by
          intro heq
          cases hμi : μ i with
          | none => simp [hμi] at heq; omega
          | some s₀ =>
            simp only [hμi, itemVal_some] at heq
            exact hsame (by rw [hμi, hdist i s s₀ hpos heq])
        rcases lt_or_gt_of_ne hne with hlt_v | hgt_v
        · have hdivμ : K ∣ M.itemVal i (μ i) := by
            cases h : μ i with
            | none => exact dvd_zero K
            | some s₀ => exact hdiv i s₀
          obtain ⟨a, ha⟩ := hdiv i s
          obtain ⟨b, hb⟩ := hdivμ
          have hgap : M.val i s + K ≤ M.itemVal i (μ i) := by
            rw [ha, hb] at hlt_v ⊢
            have hab : a < b := Nat.lt_of_mul_lt_mul_left hlt_v
            calc K * a + K = K * (a + 1) := by ring
              _ ≤ K * b := Nat.mul_le_mul_left K (Nat.succ_le_of_lt hab)
          have hgapR : (M.val i s : ℝ) + (K : ℝ) ≤ (M.itemVal i (μ i) : ℝ) := by
            exact_mod_cast hgap
          have hK_real : (M.budget i : ℝ) < (K : ℝ) := Nat.cast_lt.mpr (hK i)
          have hp_nonneg : 0 ≤ M.budgetPrice μ (some s) := M.budgetPrice_nonneg μ (some s)
          have hpμ_le : M.budgetPrice μ (μ i) ≤ M.budget i := hOut.budget_feasible i
          linarith
        · obtain ⟨i', hi', hpos', hble⟩ := hbs.2 i s hgt_v
          rw [M.budgetPrice_some_of_assigned hbs.1 hi' hpos'] at hlt
          have hbleR : (M.budget i : ℝ) ≤ (M.budget i' : ℝ) := Nat.cast_le.mpr hble
          linarith
      · have hz : M.val i s = 0 := Nat.eq_zero_of_not_pos hpos
        have hp_nonneg : 0 ≤ M.budgetPrice μ (some s) := M.budgetPrice_nonneg μ (some s)
        simp only [hz, Nat.cast_zero] at hutil
        linarith [hir i]

/-- **Sharp Repair of Lemma 5 (Rigid-Budget Equivalence Lemma)**: in a zero-reserve market whose
valuations are multiples of `K > max_i b^i` with distinct positive valuations per buyer, an
assignment `μ` can be supported as a core outcome by some real price vector `p` if and only if
`μ` is budget-stable. -/
theorem exists_corePrice_iff_isBudgetStable (M : AssignmentMarket B S)
    (hr : ∀ s : S, M.reserve s = 0) {K : ℕ} (hK : ∀ i : B, M.budget i < K)
    (hdiv : ∀ i : B, ∀ s : S, K ∣ M.val i s)
    (hdist : ∀ i : B, ∀ s₁ s₂ : S, 0 < M.val i s₁ → M.val i s₁ = M.val i s₂ → s₁ = s₂)
    (μ : B → Option S) :
    (∃ p : Option S → ℝ, M.IsCoreOutcome μ p) ↔ M.IsBudgetStable μ :=
  ⟨fun ⟨_, hc⟩ => M.isBudgetStable_of_isCoreOutcome hr hK hdiv hc,
   fun hbs => ⟨M.budgetPrice μ, M.isCoreOutcome_budgetPrice_of_isBudgetStable hr hK hdiv hdist hbs⟩⟩

/-- **Sharp Repair of Lemma 5 (Budget-Equal Pricing Sufficiency)**: under the same rigid-budget
hypotheses, an assignment `μ` admits a core-supporting real price vector if and only if it is
core-stable at the canonical budget-equal price vector `M.budgetPrice μ`. -/
theorem isCoreOutcome_budgetPrice_iff (M : AssignmentMarket B S)
    (hr : ∀ s : S, M.reserve s = 0) {K : ℕ} (hK : ∀ i : B, M.budget i < K)
    (hdiv : ∀ i : B, ∀ s : S, K ∣ M.val i s)
    (hdist : ∀ i : B, ∀ s₁ s₂ : S, 0 < M.val i s₁ → M.val i s₁ = M.val i s₂ → s₁ = s₂)
    (μ : B → Option S) :
    (∃ p : Option S → ℝ, M.IsCoreOutcome μ p) ↔ M.IsCoreOutcome μ (M.budgetPrice μ) :=
  ⟨fun ⟨_, hc⟩ => M.isCoreOutcome_budgetPrice_of_isBudgetStable hr hK hdiv hdist
      (M.isBudgetStable_of_isCoreOutcome hr hK hdiv hc),
   fun hc => ⟨M.budgetPrice μ, hc⟩⟩

/-! ### Section 2: Difference-Constraint Integrality Theorem -/

/-- Helper: folding `min` over a `Finset` produces a value bounded above by the initial value and
every mapped element, and bounded below by any common lower bound. -/
private theorem fold_min_le_init {α : Type*} (s : Finset α) (init : ℤ) (g : α → ℤ) :
    s.fold min init g ≤ init := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.fold_insert ha]
    exact le_trans (min_le_right _ _) ih

private theorem fold_min_le_of_mem {α : Type*} {s : Finset α} (init : ℤ) (g : α → ℤ)
    {x : α} (hx : x ∈ s) :
    s.fold min init g ≤ g x := by
  classical
  induction s using Finset.induction with
  | empty => exact False.elim (Finset.notMem_empty x hx)
  | insert a t ha ih =>
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hx with rfl | hxt
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (ih hxt)

private theorem le_fold_min_real {α : Type*} (s : Finset α) (init : ℤ) (g : α → ℤ) {c : ℝ}
    (hinit : c ≤ (init : ℝ)) (hg : ∀ x ∈ s, c ≤ (g x : ℝ)) :
    c ≤ ((s.fold min init g : ℤ) : ℝ) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hinit
  | insert a t ha ih =>
    rw [Finset.fold_insert ha]
    have ha' : c ≤ (g a : ℝ) := hg a (Finset.mem_insert_self a t)
    have ht' : c ≤ ((t.fold min init g : ℤ) : ℝ) :=
      ih fun x hx => hg x (Finset.mem_insert_of_mem hx)
    rw [Int.cast_min]
    exact le_min ha' ht'

/-- **Difference-Constraint Integrality Theorem**: for any finite assignment market `M` with
integer valuations, budgets, and reserve prices, if `(μ, p)` is a real-price core outcome, then
there exists an integer price vector `pNat : Option S → ℕ` supporting the *same* assignment `μ`
as a core outcome, with `pNat none = 0`, `M.reserve s ≤ pNat (some s)`, and
`pNat (some s) ≤ M.budget i` whenever `μ i = some s` (and `pNat (some s) = M.reserve s` when `s`
is unassigned). -/
theorem exists_int_coreOutcome_of_real [Finite B] [Finite S] (M : AssignmentMarket B S)
    {μ : B → Option S} {p : Option S → ℝ} (hc : M.IsCoreOutcome μ p) :
    ∃ pNat : Option S → ℕ,
      pNat none = 0 ∧
      (∀ s : S, M.reserve s ≤ pNat (some s)) ∧
      (∀ s : S, (∀ i : B, μ i ≠ some s) → pNat (some s) = M.reserve s) ∧
      (∀ i : B, ∀ s : S, μ i = some s → pNat (some s) ≤ M.budget i) ∧
      M.IsCoreOutcome μ (fun j => (pNat j : ℝ)) := by
  classical
  have : Fintype B := Fintype.ofFinite B
  have : Fintype S := Fintype.ofFinite S
  -- Initial integer upper bound `U : Option S → ℤ` satisfying `p v ≤ U v`.
  let U : Option S → ℤ := fun v =>
    match v with
    | none => 0
    | some s =>
      if h : ∃ i : B, μ i = some s then (M.budget (Classical.choose h) : ℤ) else (M.reserve s : ℤ)
  have hp_le_U : ∀ v : Option S, p v ≤ (U v : ℝ) := by
    intro v
    cases v with
    | none => simp [U, hc.isOutcome.isPriceVector.price_none]
    | some s =>
      dsimp only [U]
      split_ifs with hex
      · have hμc := Classical.choose_spec hex
        simpa only [hμc, Int.cast_natCast] using hc.isOutcome.budget_feasible (Classical.choose hex)
      · push Not at hex
        rw [hc.isOutcome.unsold_price s hex]
        simp
  -- One round of Bellman–Ford relaxation over all active core difference constraints.
  let relax : (Option S → ℤ) → (Option S → ℤ) := fun f v =>
    (Finset.univ : Finset (B × Option S)).fold min (f v) fun ij =>
      if μ ij.1 = v ∧ p ij.2 < (M.budget ij.1 : ℝ) then
        f ij.2 + (M.itemVal ij.1 v : ℤ) - (M.itemVal ij.1 ij.2 : ℤ)
      else f v
  have hrelax_le : ∀ f v, relax f v ≤ f v := fun f v => fold_min_le_init _ _ _
  have hrelax_step : ∀ f (i : B) (j : Option S), p j < (M.budget i : ℝ) →
      relax f (μ i) ≤ f j + (M.itemVal i (μ i) : ℤ) - (M.itemVal i j : ℤ) := by
    intro f i j hlt
    have h := fold_min_le_of_mem (s := (Finset.univ : Finset (B × Option S))) (f (μ i))
      (fun ij => if μ ij.1 = μ i ∧ p ij.2 < (M.budget ij.1 : ℝ) then
        f ij.2 + (M.itemVal ij.1 (μ i) : ℤ) - (M.itemVal ij.1 ij.2 : ℤ) else f (μ i))
      (Finset.mem_univ (i, j))
    simpa only [true_and, hlt, ↓reduceIte] using h
  have hrelax_sound : ∀ f : Option S → ℤ, (∀ w, p w ≤ (f w : ℝ)) →
      ∀ v, p v ≤ (relax f v : ℝ) := by
    intro f hf v
    refine le_fold_min_real _ _ _ (hf v) fun ij _ => ?_
    split_ifs with h
    · rcases h with ⟨hμi, hlt⟩
      have hcore := hc.val_sub_price_ge_of_lt_budget hlt
      rw [hμi] at hcore
      have hfj := hf ij.2
      push_cast
      linarith
    · exact hf v
  -- Iterate `relax` starting from `U`.
  let iter : ℕ → Option S → ℤ := fun k => relax^[k] U
  have hiter_ge : ∀ k v, p v ≤ (iter k v : ℝ) := by
    intro k
    induction k with
    | zero => exact hp_le_U
    | succ k ih =>
      intro v
      simpa only [iter, Function.iterate_succ_apply'] using hrelax_sound (iter k) ih v
  have hiter_nonneg : ∀ k v, 0 ≤ iter k v := by
    intro k v
    have h : (0 : ℝ) ≤ (iter k v : ℝ) :=
      le_trans (hc.isOutcome.isPriceVector.nonneg v) (hiter_ge k v)
    exact_mod_cast h
  have hiter_le_U : ∀ k v, iter k v ≤ U v := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro v
      have hstep : iter (k + 1) v ≤ iter k v := by
        simpa only [iter, Function.iterate_succ_apply'] using hrelax_le (iter k) v
      exact le_trans hstep (ih v)
  have hiter_anti : ∀ k v, iter (k + 1) v ≤ iter k v := fun k v => by
    simpa only [iter, Function.iterate_succ_apply'] using hrelax_le (iter k) v
  -- Monotone potential in `ℕ` guarantees a fixed point `iter (k + 1) = iter k`.
  let pot : ℕ → ℕ := fun k => ∑ v : Option S, (iter k v).toNat
  have hex_fix : ∃ k : ℕ, iter (k + 1) = iter k := by
    suffices ∀ m k : ℕ, pot k ≤ m → ∃ k' : ℕ, iter (k' + 1) = iter k' by
      exact this (pot 0) 0 le_rfl
    intro m
    induction m with
    | zero =>
      intro k hk
      by_cases hfix : iter (k + 1) = iter k
      · exact ⟨k, hfix⟩
      · exfalso
        have hex : ∃ v₀ : Option S, iter (k + 1) v₀ < iter k v₀ := by
          by_contra hall
          push Not at hall
          exact hfix (funext fun v => le_antisymm (hiter_anti k v) (hall v))
        obtain ⟨v₀, hv₀⟩ := hex
        have hlt : pot (k + 1) < pot k := by
          refine Finset.sum_lt_sum (fun v _ => ?_) ⟨v₀, Finset.mem_univ v₀, ?_⟩
          · have h1 := hiter_nonneg (k + 1) v
            have h2 := hiter_nonneg k v
            have h3 := hiter_anti k v
            omega
          · have h1 := hiter_nonneg (k + 1) v₀
            have h2 := hiter_nonneg k v₀
            omega
        omega
    | succ m ih =>
      intro k hk
      by_cases hfix : iter (k + 1) = iter k
      · exact ⟨k, hfix⟩
      · have hex : ∃ v₀ : Option S, iter (k + 1) v₀ < iter k v₀ := by
          by_contra hall
          push Not at hall
          exact hfix (funext fun v => le_antisymm (hiter_anti k v) (hall v))
        obtain ⟨v₀, hv₀⟩ := hex
        have hlt : pot (k + 1) < pot k := by
          refine Finset.sum_lt_sum (fun v _ => ?_) ⟨v₀, Finset.mem_univ v₀, ?_⟩
          · have h1 := hiter_nonneg (k + 1) v
            have h2 := hiter_nonneg k v
            have h3 := hiter_anti k v
            omega
          · have h1 := hiter_nonneg (k + 1) v₀
            have h2 := hiter_nonneg k v₀
            omega
        exact ih (k + 1) (by omega)
  obtain ⟨k, hfix⟩ := hex_fix
  let q : Option S → ℤ := iter k
  let pNat : Option S → ℕ := fun v => (q v).toNat
  have hpNat_cast : ∀ v : Option S, (pNat v : ℤ) = q v := fun v =>
    Int.toNat_of_nonneg (hiter_nonneg k v)
  have hpNat_real : ∀ v : Option S, (pNat v : ℝ) = (q v : ℝ) := fun v => by
    exact_mod_cast hpNat_cast v
  have hp_le_pNat : ∀ v : Option S, p v ≤ (pNat v : ℝ) := fun v => by
    rw [hpNat_real v]; exact hiter_ge k v
  have hpNat_none : pNat none = 0 := by
    have h1 : (0 : ℤ) ≤ q none := hiter_nonneg k none
    have h2 : q none ≤ 0 := hiter_le_U k none
    have hq0 : q none = 0 := le_antisymm h2 h1
    have := hpNat_cast none
    omega
  have hpNat_res : ∀ s : S, M.reserve s ≤ pNat (some s) := by
    intro s
    have h1 : (M.reserve s : ℝ) ≤ p (some s) := hc.isOutcome.isPriceVector.2 s
    have h2 : (M.reserve s : ℝ) ≤ (pNat (some s) : ℝ) := le_trans h1 (hp_le_pNat (some s))
    exact_mod_cast h2
  have hpNat_unsold : ∀ s : S, (∀ i : B, μ i ≠ some s) → pNat (some s) = M.reserve s := by
    intro s hunm
    have hge := hpNat_res s
    have hleU : q (some s) ≤ U (some s) := hiter_le_U k (some s)
    have hUeq : U (some s) = (M.reserve s : ℤ) := by
      have hnot : ¬ ∃ i : B, μ i = some s := by push Not; exact hunm
      simp only [U, hnot, ↓reduceDIte]
    have hcast := hpNat_cast (some s)
    omega
  have hpNat_bud : ∀ i : B, ∀ s : S, μ i = some s → pNat (some s) ≤ M.budget i := by
    intro i s hμi
    have hleU : q (some s) ≤ U (some s) := hiter_le_U k (some s)
    have hex : ∃ i' : B, μ i' = some s := ⟨i, hμi⟩
    have hUeq : U (some s) = (M.budget i : ℤ) := by
      simp only [U, hex, ↓reduceDIte]
      have heq : Classical.choose hex = i :=
        hc.isOutcome.isAssignment _ i s (Classical.choose_spec hex) hμi
      rw [heq]
    have hcast := hpNat_cast (some s)
    omega
  have hOut : M.IsOutcome μ (fun j => (pNat j : ℝ)) := by
    refine ⟨hc.isOutcome.isAssignment,
      ⟨by simp [hpNat_none], fun s => Nat.cast_le.mpr (hpNat_res s)⟩,
      fun i => ?_, fun s hunm => congrArg Nat.cast (hpNat_unsold s hunm)⟩
    cases h : μ i with
    | none => simp [hpNat_none]
    | some s => exact Nat.cast_le.mpr (hpNat_bud i s h)
  have hCore : M.IsCoreOutcome μ (fun j => (pNat j : ℝ)) := by
    refine ⟨hOut, fun i j ⟨hutil, hlt⟩ => ?_⟩
    have hpj_lt : p j < (M.budget i : ℝ) := lt_of_le_of_lt (hp_le_pNat j) hlt
    have hrelax_eq : relax q = q := by
      simpa only [q, iter, Function.iterate_succ_apply'] using hfix
    have hineq : q (μ i) ≤ q j + (M.itemVal i (μ i) : ℤ) - (M.itemVal i j : ℤ) := by
      have h := hrelax_step q i j hpj_lt
      rwa [hrelax_eq] at h
    rw [M.utility_lt_utility_iff_of_le (hOut.budget_feasible i) (le_of_lt hlt)] at hutil
    rw [hpNat_real (μ i), hpNat_real j] at hutil
    have hineqR : (q (μ i) : ℝ) ≤ (q j : ℝ) + (M.itemVal i (μ i) : ℝ) - (M.itemVal i j : ℝ) := by
      exact_mod_cast hineq
    linarith
  exact ⟨pNat, hpNat_none, hpNat_res, hpNat_unsold, hpNat_bud, hCore⟩

end AssignmentMarket

end Papers.arxiv_2205_06132
