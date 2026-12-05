module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Yuan, Shaojie Tang, "Worst-Case
   Adaptive Submodular Cover", arXiv:2210.13694, https://arxiv.org/abs/2210.13694. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2210_13694.Policy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Truncated Utilities, Virtual Slots, and Adversarial Simulation

This module formalizes:

* **Lemma 1 (`lem:aaa`, `main.tex:188-191`)** and **Lemma 2 (`lem:end`, `main.tex:194-197`,
  Appendix `main.tex:519-527`)**: truncating a utility function `f` at a constant cap `Q'`
  (`truncatedUtility`) preserves worst-case monotonicity, worst-case submodularity, and minimal
  dependency.
* **Definition 3 (`main.tex:250-251`)**, Equation (3) (`eq:cold`, `main.tex:261`), and
  **Lemma 3 (`lem:museum`, `main.tex:267-273`)**: the level-`l`-truncation `levelTruncationPMF`
  of a policy `π` over virtual time, its conditional expected utility `levelTruncationUtility`,
  and its per-slot marginal increment identity.
* Shared analytical tools for Sections 3 and 4: the discrete exponential recurrence
  (`exp_bound_of_step_ineq`) and the adversarial policy-simulation inequality
  (`adversarial_simulation_sum_ge`, `greedy_density_mul_cost_ge`, `eq:shuzhang`).
-/

public section

namespace Papers.arxiv_2210_13694

/-! ## Truncated Utility and Lemmas 1–2 (`lem:end`, `lem:aaa`) -/

/-- **Lemma 2 (`lem:end`, `main.tex:194-197`, Appendix `main.tex:519-527`)**: for any five real
constants `c₁, c₂, c₃, c₄, x` with `c₁ ≥ c₂`, `c₃ ≥ c₄`, `c₁ - c₂ ≥ c₃ - c₄`, and `c₂ ≤ c₄`,
`min c₁ x - min c₂ x ≥ min c₃ x - min c₄ x`. -/
theorem min_sub_min_ge_min_sub_min {c₁ c₂ c₃ c₄ x : ℝ}
    (h₁₂ : c₂ ≤ c₁) (h₃₄ : c₄ ≤ c₃) (hdiff : c₃ - c₄ ≤ c₁ - c₂) (h₂₄ : c₂ ≤ c₄) :
    min c₃ x - min c₄ x ≤ min c₁ x - min c₂ x := by
  rcases le_total x c₂ with hxc₂ | hc₂x
  · have hxc₁ : x ≤ c₁ := hxc₂.trans h₁₂
    have hxc₄ : x ≤ c₄ := hxc₂.trans h₂₄
    have hxc₃ : x ≤ c₃ := hxc₄.trans h₃₄
    simp only [min_eq_right hxc₁, min_eq_right hxc₂, min_eq_right hxc₃, min_eq_right hxc₄, sub_self,
      le_refl]
  · rcases le_total x c₄ with hxc₄ | hc₄x
    · have hxc₃ : x ≤ c₃ := hxc₄.trans h₃₄
      rw [min_eq_right hxc₃, min_eq_right hxc₄, sub_self, min_eq_left hc₂x]
      exact sub_nonneg.mpr (le_min h₁₂ hc₂x)
    · rcases le_total x c₃ with hxc₃ | hc₃x
      · rcases le_total x c₁ with hxc₁ | hc₁x
        · rw [min_eq_right hxc₃, min_eq_left hc₄x, min_eq_right hxc₁, min_eq_left hc₂x]
          linarith
        · rw [min_eq_right hxc₃, min_eq_left hc₄x, min_eq_left hc₁x, min_eq_left hc₂x]
          linarith
      · rcases le_total x c₁ with hxc₁ | hc₁x
        · rw [min_eq_left hc₃x, min_eq_left hc₄x, min_eq_right hxc₁, min_eq_left hc₂x]
          linarith
        · rw [min_eq_left hc₃x, min_eq_left hc₄x, min_eq_left hc₁x, min_eq_left hc₂x]
          exact hdiff

section TruncatedUtility

variable {E O : Type*} [Fintype E] [DecidableEq E] [Fintype O]

/-- The capped utility function `f̂(S, ϕ) = min(Q', f(S, ϕ))` (`main.tex:185`). -/
def truncatedUtility (Q' : ℝ) (f : Finset E → (E → O) → ℝ) (S : Finset E) (ϕ : E → O) : ℝ :=
  min Q' (f S ϕ)

/-- Under minimal dependency, the conditional expected utility of `truncatedUtility Q' f` equals
`min Q' (condExpectedUtility p f ψ)`. -/
theorem condExpectedUtility_truncatedUtility {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    (hmd : MinimalDependent p f) (Q' : ℝ) {ψ : PartialRealization E O} (hreal : Realizable p ψ) :
    condExpectedUtility p (truncatedUtility Q' f) ψ = min Q' (condExpectedUtility p f ψ) := by
  refine condExpectedUtility_eq_const hreal fun ϕ hsupp hcons ↦ ?_
  simp only [truncatedUtility, hmd.apply hreal hsupp hcons]

/-- Truncation preserves minimal dependency. -/
theorem truncatedUtility_minimalDependent {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    (hmd : MinimalDependent p f) (Q' : ℝ) :
    MinimalDependent p (truncatedUtility Q' f) := by
  rw [minimalDependent_iff]
  intro ψ hreal ϕ hsupp hcons
  rw [condExpectedUtility_truncatedUtility hmd Q' hreal, hmd.apply hreal hsupp hcons]
  rfl

/-- Truncation preserves worst-case monotonicity under minimal dependency. -/
theorem truncatedUtility_worstCaseMonotone {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    (hmono : WorstCaseMonotone p f) (hmd : MinimalDependent p f) (Q' : ℝ) :
    WorstCaseMonotone p (truncatedUtility Q' f) := by
  rw [worstCaseMonotone_iff]
  intro ψ hreal e _
  rw [le_worstCaseMarginal_iff hreal]
  intro o ho
  have hreal_ins : Realizable p (ψ.insert e o) := realizable_insert_of_mem_possibleStates ho
  rw [condExpectedUtility_truncatedUtility hmd Q' hreal_ins,
    condExpectedUtility_truncatedUtility hmd Q' hreal]
  have hle : condExpectedUtility p f ψ ≤ condExpectedUtility p f (ψ.insert e o) :=
    condExpectedUtility_le_insert_of_monotone hmono ho
  exact sub_nonneg.mpr (min_le_min_left Q' hle)

/-- Helper expressing `Δ_{wc}(e | ψ)` as `min_{o ∈ O(e, ψ)} f(ψ ∪ {(e, o)}) - f(ψ)`. -/
private theorem worstCaseMarginal_add_eq_min {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    {e : E} {ψ : PartialRealization E O} (hreal : Realizable p ψ) :
    worstCaseMarginal p f e ψ + condExpectedUtility p f ψ =
      ((possibleStates p e ψ).image fun o ↦ condExpectedUtility p f (ψ.insert e o)).min'
        ((possibleStates_nonempty hreal).image _) := by
  apply le_antisymm
  · rw [Finset.le_min'_iff]
    intro y hy
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hy
    linarith [worstCaseMarginal_le (f := f) ho]
  · obtain ⟨o, ho, hEq⟩ := exists_eq_worstCaseMarginal (f := f) (e := e) hreal
    rw [hEq, sub_add_cancel]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ ho)

/-- Helper expressing `Δ_{wc}^{f̂}(e | ψ)` via `min Q' (min_{o ∈ O(e, ψ)} f(ψ ∪ {(e, o)}))`
(`main.tex:205-206`). -/
private theorem worstCaseMarginal_truncatedUtility_eq {p : PMF (E → O)}
    {f : Finset E → (E → O) → ℝ} (hmd : MinimalDependent p f) (Q' : ℝ)
    {e : E} {ψ : PartialRealization E O} (hreal : Realizable p ψ) :
    worstCaseMarginal p (truncatedUtility Q' f) e ψ =
      min (worstCaseMarginal p f e ψ + condExpectedUtility p f ψ) Q' -
        min (condExpectedUtility p f ψ) Q' := by
  rw [worstCaseMarginal_add_eq_min hreal]
  set m := ((possibleStates p e ψ).image fun o ↦ condExpectedUtility p f (ψ.insert e o)).min'
    ((possibleStates_nonempty hreal).image _)
  apply le_antisymm
  · obtain ⟨o, ho, hm⟩ := Finset.mem_image.mp (Finset.min'_mem
      ((possibleStates p e ψ).image fun o ↦ condExpectedUtility p f (ψ.insert e o))
      ((possibleStates_nonempty hreal).image _))
    have hreal_ins : Realizable p (ψ.insert e o) := realizable_insert_of_mem_possibleStates ho
    have hle := worstCaseMarginal_le (f := truncatedUtility Q' f) ho
    rw [condExpectedUtility_truncatedUtility hmd Q' hreal_ins,
      condExpectedUtility_truncatedUtility hmd Q' hreal] at hle
    have hEq : condExpectedUtility p f (ψ.insert e o) = m := hm
    rw [hEq, min_comm Q' m, min_comm Q' (condExpectedUtility p f ψ)] at hle
    exact hle
  · rw [le_worstCaseMarginal_iff hreal]
    intro o ho
    have hreal_ins : Realizable p (ψ.insert e o) := realizable_insert_of_mem_possibleStates ho
    rw [condExpectedUtility_truncatedUtility hmd Q' hreal_ins,
      condExpectedUtility_truncatedUtility hmd Q' hreal,
      min_comm Q', min_comm Q']
    have hm_le : m ≤ condExpectedUtility p f (ψ.insert e o) :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ ho)
    exact sub_le_sub_right (min_le_min_right Q' hm_le) _

/-- Truncation preserves worst-case submodularity under worst-case monotonicity and minimal
dependency (`main.tex:200-215`). -/
theorem truncatedUtility_worstCaseSubmodular {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    (hmono : WorstCaseMonotone p f) (hsub : WorstCaseSubmodular p f)
    (hmd : MinimalDependent p f) (Q' : ℝ) :
    WorstCaseSubmodular p (truncatedUtility Q' f) := by
  rw [worstCaseSubmodular_iff]
  intro ψ ψ' hle hreal' e he'
  have hreal : Realizable p ψ := hreal'.mono hle
  rw [worstCaseMarginal_truncatedUtility_eq hmd Q' hreal',
    worstCaseMarginal_truncatedUtility_eq hmd Q' hreal]
  set c₁ := worstCaseMarginal p f e ψ + condExpectedUtility p f ψ
  set c₂ := condExpectedUtility p f ψ
  set c₃ := worstCaseMarginal p f e ψ' + condExpectedUtility p f ψ'
  set c₄ := condExpectedUtility p f ψ'
  have h₁₂ : c₂ ≤ c₁ := by
    have := worstCaseMarginal_nonneg_of_monotone hmono hreal e
    linarith
  have h₃₄ : c₄ ≤ c₃ := by
    have := worstCaseMarginal_nonneg_of_monotone hmono hreal' e
    linarith
  have hdiff : c₃ - c₄ ≤ c₁ - c₂ := by
    have := hsub.apply hle hreal' he'
    linarith
  have h₂₄ : c₂ ≤ c₄ := condExpectedUtility_mono hmono hle hreal'
  exact min_sub_min_ge_min_sub_min h₁₂ h₃₄ hdiff h₂₄

/-- **Lemma 1 (`lem:aaa`, `main.tex:188-191`)**: if `f` is worst-case monotone, worst-case
submodular, and minimal dependent with respect to `p`, then `f̂(S, ϕ) = min(Q', f(S, ϕ))` also
satisfies all three properties. -/
theorem truncatedUtility_preserves_properties {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    (hmono : WorstCaseMonotone p f) (hsub : WorstCaseSubmodular p f)
    (hmd : MinimalDependent p f) (Q' : ℝ) :
    WorstCaseMonotone p (truncatedUtility Q' f) ∧
      WorstCaseSubmodular p (truncatedUtility Q' f) ∧
      MinimalDependent p (truncatedUtility Q' f) :=
  ⟨truncatedUtility_worstCaseMonotone hmono hmd Q',
    truncatedUtility_worstCaseSubmodular hmono hsub hmd Q',
    truncatedUtility_minimalDependent hmd Q'⟩

end TruncatedUtility

/-! ## Virtual Slots and Level-`l`-Truncation (Definition 3, Lemma 3 `lem:museum`) -/

section LevelTruncation

variable {E O : Type*} [Fintype E] [DecidableEq E]

/-- The number `t[l, ϕ, π]` of items with positive probability of being selected by the
level-`l`-truncation `π_l` conditioned on `ϕ` (`main.tex:256`). -/
def levelTruncationSlotCount (c : E → ℕ) (π : Policy E O) (ϕ : E → O) (l : ℕ) : ℕ :=
  ((Finset.range (π.selectedList ϕ).length).filter fun i ↦ π.prefixCost c ϕ i < l).card

@[simp]
theorem levelTruncationSlotCount_zero (c : E → ℕ) (π : Policy E O) (ϕ : E → O) :
    levelTruncationSlotCount c π ϕ 0 = 0 := by
  simp only [levelTruncationSlotCount, Nat.not_lt_zero, Finset.filter_false, Finset.card_empty]

/-- The slot count `t[l, ϕ, π]` never exceeds the total number of items selected by `π`. -/
theorem levelTruncationSlotCount_le_length (c : E → ℕ) (π : Policy E O) (ϕ : E → O) (l : ℕ) :
    levelTruncationSlotCount c π ϕ l ≤ (π.selectedList ϕ).length := by
  calc levelTruncationSlotCount c π ϕ l
      ≤ (Finset.range (π.selectedList ϕ).length).card := Finset.card_filter_le _ _
    _ = (π.selectedList ϕ).length := Finset.card_range _

/-- Exact characterization of the filtered index set defining `t[l, ϕ, π]` as an initial segment
`Finset.range k`. -/
theorem filter_prefixCost_lt_eq_range {c : E → ℕ} (hc : ∀ e, 0 < c e)
    (π : Policy E O) (ϕ : E → O) (l : ℕ) :
    ((Finset.range (π.selectedList ϕ).length).filter fun i ↦ π.prefixCost c ϕ i < l) =
      Finset.range (levelTruncationSlotCount c π ϕ l) := by
  set m := (π.selectedList ϕ).length
  set S := (Finset.range m).filter fun i ↦ π.prefixCost c ϕ i < l
  have hdown : ∀ i j, j ∈ S → i < j → i ∈ S := by
    intro i j hj hij
    rw [Finset.mem_filter, Finset.mem_range] at hj ⊢
    refine ⟨lt_trans hij hj.1, ?_⟩
    exact lt_trans (π.prefixCost_strictMono hc ϕ hij (le_of_lt hj.1)) hj.2
  have hsub : S ⊆ Finset.range S.card := by
    intro j hj
    rw [Finset.mem_range]
    have hlt : Finset.range j ⊂ S := by
      rw [Finset.ssubset_iff_of_subset (fun i hi ↦ hdown i j hj (Finset.mem_range.mp hi))]
      exact ⟨j, hj, by simp⟩
    have hcard := Finset.card_lt_card hlt
    rwa [Finset.card_range] at hcard
  change S = Finset.range S.card
  exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range])

/-- For `i < (π.selectedList ϕ).length`, `prefixCost i < l` iff `i < t[l]`. -/
theorem prefixCost_lt_iff_lt_slotCount {c : E → ℕ} (hc : ∀ e, 0 < c e)
    (π : Policy E O) (ϕ : E → O) (l : ℕ) {i : ℕ} (hi : i < (π.selectedList ϕ).length) :
    π.prefixCost c ϕ i < l ↔ i < levelTruncationSlotCount c π ϕ l := by
  have hmem : i ∈ ((Finset.range (π.selectedList ϕ).length).filter fun j ↦
      π.prefixCost c ϕ j < l) ↔ i ∈ Finset.range (levelTruncationSlotCount c π ϕ l) := by
    rw [filter_prefixCost_lt_eq_range hc]
  simpa only [Finset.mem_filter, Finset.mem_range, hi, true_and] using hmem

/-- For any active virtual slot `1 ≤ l ≤ c(E(π, ϕ))`, `t[l]` lies in `[1, m]` and brackets `l`:
`c(dom(ψ_{t[l]-1})) < l ≤ c(dom(ψ_{t[l]}))`. -/
theorem levelTruncationSlotCount_bounds {c : E → ℕ} (hc : ∀ e, 0 < c e)
    (π : Policy E O) (ϕ : E → O) {l : ℕ} (hl1 : 1 ≤ l)
    (hl2 : l ≤ ∑ e ∈ π.selectedSet ϕ, c e) :
    1 ≤ levelTruncationSlotCount c π ϕ l ∧
      levelTruncationSlotCount c π ϕ l ≤ (π.selectedList ϕ).length ∧
      π.prefixCost c ϕ (levelTruncationSlotCount c π ϕ l - 1) < l ∧
      l ≤ π.prefixCost c ϕ (levelTruncationSlotCount c π ϕ l) := by
  have hm_pos : 0 < (π.selectedList ϕ).length := by
    by_contra hzero
    have hlen : (π.selectedList ϕ).length = 0 := by omega
    have hcost := π.prefixCost_length c ϕ
    rw [hlen, Policy.prefixCost_zero] at hcost
    omega
  have h0_lt : 0 < levelTruncationSlotCount c π ϕ l := by
    rw [← prefixCost_lt_iff_lt_slotCount hc π ϕ l hm_pos, Policy.prefixCost_zero]
    omega
  have hle_len := levelTruncationSlotCount_le_length c π ϕ l
  have hpred_lt : π.prefixCost c ϕ (levelTruncationSlotCount c π ϕ l - 1) < l := by
    rw [prefixCost_lt_iff_lt_slotCount hc π ϕ l (by omega)]
    omega
  have hle_cost : l ≤ π.prefixCost c ϕ (levelTruncationSlotCount c π ϕ l) := by
    by_cases hEq : levelTruncationSlotCount c π ϕ l = (π.selectedList ϕ).length
    · rw [hEq, π.prefixCost_length]
      exact hl2
    · have hlt : levelTruncationSlotCount c π ϕ l < (π.selectedList ϕ).length := by omega
      by_contra hnot
      have := (prefixCost_lt_iff_lt_slotCount hc π ϕ l hlt).mp (by omega)
      omega
  exact ⟨h0_lt, hle_len, hpred_lt, hle_cost⟩

/-- Uniqueness of the slot index: if `1 ≤ k ≤ m` and `C_{k-1} < l ≤ C_k`, then `t[l] = k`. -/
theorem levelTruncationSlotCount_eq_of_bounds {c : E → ℕ} (hc : ∀ e, 0 < c e)
    (π : Policy E O) (ϕ : E → O) {l k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ (π.selectedList ϕ).length)
    (hlo : π.prefixCost c ϕ (k - 1) < l) (hhi : l ≤ π.prefixCost c ϕ k) :
    levelTruncationSlotCount c π ϕ l = k := by
  have h1 : k - 1 < levelTruncationSlotCount c π ϕ l :=
    (prefixCost_lt_iff_lt_slotCount hc π ϕ l (by omega)).mp hlo
  have h2 : levelTruncationSlotCount c π ϕ l ≤ k := by
    by_contra hgt
    have hk_lt : k < (π.selectedList ϕ).length := by
      have := levelTruncationSlotCount_le_length c π ϕ l
      omega
    have := (prefixCost_lt_iff_lt_slotCount hc π ϕ l hk_lt).mpr (by omega)
    omega
  omega

/-- Consecutive active virtual slots `l - 1` and `l` either fall in the same item round
(`t[l] = t[l - 1]`) or cross an item boundary (`t[l] = t[l - 1] + 1` with
`l - 1 = C_{t[l] - 1}`). -/
theorem levelTruncationSlotCount_pred_cases {c : E → ℕ} (hc : ∀ e, 0 < c e)
    (π : Policy E O) (ϕ : E → O) {l : ℕ} (hl2 : 2 ≤ l)
    (hl_le : l ≤ ∑ e ∈ π.selectedSet ϕ, c e) :
    levelTruncationSlotCount c π ϕ l = levelTruncationSlotCount c π ϕ (l - 1) ∨
      (levelTruncationSlotCount c π ϕ l = levelTruncationSlotCount c π ϕ (l - 1) + 1 ∧
        l - 1 = π.prefixCost c ϕ (levelTruncationSlotCount c π ϕ l - 1)) := by
  obtain ⟨hk1, hk2, hlo, hhi⟩ := levelTruncationSlotCount_bounds hc π ϕ (by omega) hl_le
  set k := levelTruncationSlotCount c π ϕ l
  by_cases hlt : π.prefixCost c ϕ (k - 1) < l - 1
  · left
    exact (levelTruncationSlotCount_eq_of_bounds hc π ϕ hk1 hk2 hlt (by omega)).symm
  · right
    have hEq : l - 1 = π.prefixCost c ϕ (k - 1) := by omega
    have hk_gt : 2 ≤ k := by
      by_contra hk_le1
      have hk_eq1 : k = 1 := by omega
      rw [hk_eq1] at hEq
      simp only [Nat.sub_self, Policy.prefixCost_zero] at hEq
      omega
    have hlo' : π.prefixCost c ϕ (k - 1 - 1) < l - 1 := by
      rw [hEq]
      exact π.prefixCost_strictMono hc ϕ (by omega) (by omega)
    have hpred : levelTruncationSlotCount c π ϕ (l - 1) = k - 1 :=
      levelTruncationSlotCount_eq_of_bounds hc π ϕ (by omega) (by omega) hlo' (by omega)
    exact ⟨by omega, hEq⟩

/-- Helper constructing a two-point probability mass function placing mass `prob` on `S₂` and
mass `1 - prob` on `S₁` (with `S₂ ≠ S₁` and `prob ≤ 1`). -/
private noncomputable def twoPointPMF {S₁ S₂ : Finset E} (hne : S₂ ≠ S₁)
    (prob : ENNReal) (hprob : prob ≤ 1) : PMF (Finset E) :=
  ⟨fun S : Finset E ↦ if S = S₂ then prob else if S = S₁ then 1 - prob else 0, by
    have hsum : HasSum (fun S : Finset E ↦
        (if S = S₂ then prob else 0) + (if S = S₁ then 1 - prob else 0)) 1 := by
      have h := (hasSum_ite_eq S₂ prob).add (hasSum_ite_eq S₁ (1 - prob))
      rwa [add_tsub_cancel_of_le hprob] at h
    refine hsum.congr_fun fun S ↦ ?_
    by_cases h2 : S = S₂
    · subst h2; simp only [↓reduceIte, hne, add_zero]
    · by_cases h1 : S = S₁
      · subst h1; simp only [h2, ↓reduceIte, zero_add]
      · simp only [h2, h1, ↓reduceIte, add_zero]⟩

/-- **Definition 3 (`main.tex:250-251`)**: the randomized level-`l`-truncation `π_l` conditioned
on a realization `ϕ`, represented as a genuine `PMF (Finset E)`. For `1 ≤ l ≤ c(E(π, ϕ))`, it
selects the first `t[l] - 1` items deterministically and adds the `t[l]`-th item independently
with probability `(l - c(dom(ψ_{t[l]-1}))) / c(e_{t[l]})`. -/
noncomputable def levelTruncationPMF (c : E → ℕ) (π : Policy E O) (l : ℕ) (ϕ : E → O) :
    PMF (Finset E) :=
  if l = 0 then
    PMF.pure ∅
  else if l ≤ ∑ e ∈ π.selectedSet ϕ, c e then
    let k := levelTruncationSlotCount c π ϕ l
    if hk : 0 < k ∧ k ≤ (π.selectedList ϕ).length then
      let S₁ := (π.prefixPartial ϕ (k - 1)).dom
      let S₂ := (π.prefixPartial ϕ k).dom
      if hne : S₂ ≠ S₁ then
        let num : ℕ := l - π.prefixCost c ϕ (k - 1)
        let den : ℕ := c ((π.selectedList ϕ)[k - 1]'(by omega))
        let prob : ENNReal := min 1 ((num : ENNReal) / (den : ENNReal))
        twoPointPMF hne prob (min_le_left _ _)
      else
        PMF.pure (π.selectedSet ϕ)
    else
      PMF.pure (π.selectedSet ϕ)
  else
    PMF.pure (π.selectedSet ϕ)

variable [Fintype O]

/-- The expected utility `h(π_l | ϕ)` of the level-`l`-truncation of `π` conditioned on `ϕ`
(Equation (3) `eq:cold`, `main.tex:261`), extended continuously to `l = 0` (`f(∅)`) and
`l > c(E(π, ϕ))` (`f(E(π, ϕ))`). -/
noncomputable def levelTruncationUtility (p : PMF (E → O)) (f : Finset E → (E → O) → ℝ)
    (c : E → ℕ) (π : Policy E O) (l : ℕ) (ϕ : E → O) : ℝ :=
  if l = 0 then
    condExpectedUtility p f ⊥
  else if l ≤ ∑ e ∈ π.selectedSet ϕ, c e then
    let k := levelTruncationSlotCount c π ϕ l
    if hk : 0 < k ∧ k ≤ (π.selectedList ϕ).length then
      condExpectedUtility p f (π.prefixPartial ϕ (k - 1)) +
        (((l : ℝ) - (π.prefixCost c ϕ (k - 1) : ℝ)) /
          (c ((π.selectedList ϕ)[k - 1]'(by omega)) : ℝ)) *
        (condExpectedUtility p f (π.prefixPartial ϕ k) -
          condExpectedUtility p f (π.prefixPartial ϕ (k - 1)))
    else
      condExpectedUtility p f (PartialRealization.restrict ϕ (π.selectedSet ϕ))
  else
    condExpectedUtility p f (PartialRealization.restrict ϕ (π.selectedSet ϕ))

@[simp]
theorem levelTruncationUtility_zero (p : PMF (E → O)) (f : Finset E → (E → O) → ℝ)
    (c : E → ℕ) (π : Policy E O) (ϕ : E → O) :
    levelTruncationUtility p f c π 0 ϕ = condExpectedUtility p f ⊥ := by
  simp only [levelTruncationUtility, ↓reduceIte]

/-- Closed-form formula for `levelTruncationUtility` on any active virtual slot
`1 ≤ l ≤ c(E(π, ϕ))`. -/
theorem levelTruncationUtility_active {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    {c : E → ℕ} (hc : ∀ e, 0 < c e) (π : Policy E O) (ϕ : E → O) {l : ℕ}
    (hl1 : 1 ≤ l) (hl2 : l ≤ ∑ e ∈ π.selectedSet ϕ, c e) :
    let k := levelTruncationSlotCount c π ϕ l
    have hk : k - 1 < (π.selectedList ϕ).length := by
      have hb := levelTruncationSlotCount_bounds hc π ϕ hl1 hl2
      omega
    levelTruncationUtility p f c π l ϕ =
      condExpectedUtility p f (π.prefixPartial ϕ (k - 1)) +
        (((l : ℝ) - (π.prefixCost c ϕ (k - 1) : ℝ)) /
          (c ((π.selectedList ϕ)[k - 1]'hk) : ℝ)) *
        (condExpectedUtility p f (π.prefixPartial ϕ k) -
          condExpectedUtility p f (π.prefixPartial ϕ (k - 1))) := by
  obtain ⟨hk1, hk2, _, _⟩ := levelTruncationSlotCount_bounds hc π ϕ hl1 hl2
  have hl0 : l ≠ 0 := by omega
  have hcond : 0 < levelTruncationSlotCount c π ϕ l ∧
      levelTruncationSlotCount c π ϕ l ≤ (π.selectedList ϕ).length := ⟨hk1, hk2⟩
  unfold levelTruncationUtility
  simp only [hl0, ↓reduceIte, hl2]
  split_ifs
  rfl

/-- For `l ≥ c(E(π, ϕ))`, every selected item has completed all its virtual slots, so
`h(π_l | ϕ) = f(ψ_m)` (which equals `f(E(π, ϕ), ϕ)` under minimal dependency). -/
theorem levelTruncationUtility_of_ge_cost {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    {c : E → ℕ} (hc : ∀ e, 0 < c e) (π : Policy E O) (ϕ : E → O) {l : ℕ}
    (hl : ∑ e ∈ π.selectedSet ϕ, c e ≤ l) :
    levelTruncationUtility p f c π l ϕ =
      condExpectedUtility p f (PartialRealization.restrict ϕ (π.selectedSet ϕ)) := by
  by_cases hl0 : l = 0
  · subst hl0
    have hsum0 : ∑ e ∈ π.selectedSet ϕ, c e = 0 := Nat.eq_zero_of_le_zero hl
    have hempty : π.selectedSet ϕ = ∅ := by
      ext e
      simp only [Finset.notMem_empty, iff_false]
      intro he
      have hpos : 0 < c e := hc e
      have hle := Finset.single_le_sum (f := c) (fun _ _ ↦ Nat.zero_le _) he
      omega
    rw [levelTruncationUtility_zero, hempty, PartialRealization.restrict_empty]
  · by_cases hEq : l = ∑ e ∈ π.selectedSet ϕ, c e
    · have hl1 : 1 ≤ l := by omega
      have hact := levelTruncationUtility_active (p := p) (f := f) hc π ϕ hl1 (le_of_eq hEq)
      dsimp only at hact
      rw [hact]
      have hm_pos : 0 < (π.selectedList ϕ).length := by
        obtain ⟨hk1, hk2, _, _⟩ := levelTruncationSlotCount_bounds hc π ϕ hl1 (le_of_eq hEq)
        omega
      have hk_eq : levelTruncationSlotCount c π ϕ l = (π.selectedList ϕ).length := by
        refine levelTruncationSlotCount_eq_of_bounds hc π ϕ hm_pos le_rfl ?_ ?_
        · rw [hEq, ← π.prefixCost_length]
          exact π.prefixCost_strictMono hc ϕ (by omega) le_rfl
        · rw [hEq, ← π.prefixCost_length]
      have hstep := π.prefixCost_succ c ϕ (k := levelTruncationSlotCount c π ϕ l - 1) (by omega)
      have hsub : levelTruncationSlotCount c π ϕ l - 1 + 1 = (π.selectedList ϕ).length := by omega
      rw [hsub, π.prefixCost_length] at hstep
      have hnum : (l : ℝ) - (π.prefixCost c ϕ (levelTruncationSlotCount c π ϕ l - 1) : ℝ) =
          (c ((π.selectedList ϕ)[levelTruncationSlotCount c π ϕ l - 1]'(by omega)) : ℝ) := by
        have hnat : l = π.prefixCost c ϕ (levelTruncationSlotCount c π ϕ l - 1) +
            c ((π.selectedList ϕ)[levelTruncationSlotCount c π ϕ l - 1]'(by omega)) :=
          hEq.trans hstep
        have hreal : (l : ℝ) =
            (π.prefixCost c ϕ (levelTruncationSlotCount c π ϕ l - 1) : ℝ) +
              (c ((π.selectedList ϕ)[levelTruncationSlotCount c π ϕ l - 1]'(by omega)) : ℝ) := by
          exact_mod_cast hnat
        linarith
      have hden_ne : (c ((π.selectedList ϕ)[levelTruncationSlotCount c π ϕ l - 1]'(by omega)) : ℝ)
          ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hc _))
      rw [hnum, div_self hden_ne, one_mul, add_sub_cancel, hk_eq, π.prefixPartial_length]
    · have hnot : ¬ l ≤ ∑ e ∈ π.selectedSet ϕ, c e := by omega
      unfold levelTruncationUtility
      simp only [hl0, ↓reduceIte, hnot]

/-- Bridge theorem confirming that Equation (3) (`levelTruncationUtility`) is literally the
expected utility `E[f(S, ϕ)]` of the randomized policy `levelTruncationPMF` under minimal
dependency (`main.tex:258-264`). -/
theorem levelTruncationUtility_eq_expected {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    {c : E → ℕ} (hc : ∀ e, 0 < c e) (hmd : MinimalDependent p f)
    (π : Policy E O) (l : ℕ) {ϕ : E → O} (hϕ : ϕ ∈ p.support) :
    levelTruncationUtility p f c π l ϕ =
      ∑ S : Finset E, (levelTruncationPMF c π l ϕ S).toReal * f S ϕ := by
  by_cases hl0 : l = 0
  · subst hl0
    rw [levelTruncationUtility_zero]
    have hpmf : levelTruncationPMF c π 0 ϕ = PMF.pure ∅ := by
      simp only [levelTruncationPMF, ↓reduceIte]
    rw [hpmf]
    have hsum : ∑ S : Finset E, ((PMF.pure (∅ : Finset E)) S).toReal * f S ϕ = f ∅ ϕ := by
      rw [Finset.sum_eq_single (∅ : Finset E)]
      · simp only [PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
      · intro S _ hne
        simp only [PMF.pure_apply_of_ne _ _ hne, ENNReal.toReal_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    have hEq := hmd.apply (realizable_bot p) hϕ (PartialRealization.consistent_bot ϕ)
    rwa [PartialRealization.dom_bot] at hEq
  · by_cases hl : l ≤ ∑ e ∈ π.selectedSet ϕ, c e
    · have hl1 : 1 ≤ l := by omega
      obtain ⟨hk1, hk2, hlo, hhi⟩ := levelTruncationSlotCount_bounds hc π ϕ hl1 hl
      set k := levelTruncationSlotCount c π ϕ l
      have hcond : 0 < k ∧ k ≤ (π.selectedList ϕ).length := ⟨hk1, hk2⟩
      have hk_pred : k - 1 < (π.selectedList ϕ).length := by omega
      set e_k := (π.selectedList ϕ)[k - 1]'hk_pred
      set num : ℕ := l - π.prefixCost c ϕ (k - 1)
      set den : ℕ := c e_k
      have hden_pos : 0 < den := hc e_k
      have hstep_cost : π.prefixCost c ϕ k = π.prefixCost c ϕ (k - 1) + den := by
        have := π.prefixCost_succ c ϕ hk_pred
        rwa [Nat.sub_add_cancel hk1] at this
      have hnum_le_den : num ≤ den := by omega
      have hprob_le : (num : ENNReal) / (den : ENNReal) ≤ 1 := by
        rw [ENNReal.div_le_iff_le_mul (Or.inl (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden_pos)))
          (Or.inl (ENNReal.natCast_ne_top den)), one_mul]
        exact_mod_cast hnum_le_den
      set prob : ENNReal := min 1 ((num : ENNReal) / (den : ENNReal))
      have hprob_eq : prob = (num : ENNReal) / (den : ENNReal) := min_eq_right hprob_le
      set S₁ := (π.prefixPartial ϕ (k - 1)).dom
      set S₂ := (π.prefixPartial ϕ k).dom
      have hne_sets : S₂ ≠ S₁ := by
        intro hEq
        have hnot := π.getElem_notMem_dom_prefixPartial ϕ hk_pred
        have hmem : e_k ∈ S₂ := by
          have hsuc := π.prefixPartial_succ ϕ hk_pred
          rw [Nat.sub_add_cancel hk1] at hsuc
          change e_k ∈ (π.prefixPartial ϕ k).dom
          rw [hsuc, PartialRealization.dom_insert]
          exact Finset.mem_insert_self _ _
        rw [hEq] at hmem
        exact hnot hmem
      have hpmf : levelTruncationPMF c π l ϕ = twoPointPMF hne_sets prob (min_le_left _ _) := by
        unfold levelTruncationPMF
        simp only [hl0, ↓reduceIte, hl]
        split_ifs with h1
        · rfl
        · exact absurd hcond h1
      rw [hpmf]
      have happly : ∀ S : Finset E,
          twoPointPMF hne_sets prob (min_le_left _ _) S =
            if S = S₂ then prob else if S = S₁ then 1 - prob else 0 := fun _ ↦ rfl
      have hsum :
          ∑ S : Finset E, (twoPointPMF hne_sets prob (min_le_left _ _) S).toReal * f S ϕ =
            prob.toReal * f S₂ ϕ + (1 - prob).toReal * f S₁ ϕ := by
        have hpair : ∑ S ∈ ({S₂, S₁} : Finset (Finset E)),
            (twoPointPMF hne_sets prob (min_le_left _ _) S).toReal * f S ϕ =
            prob.toReal * f S₂ ϕ + (1 - prob).toReal * f S₁ ϕ := by
          rw [Finset.sum_pair hne_sets, happly S₂, happly S₁]
          simp only [↓reduceIte, hne_sets.symm]
        rw [← hpair]
        refine (Finset.sum_subset (Finset.subset_univ _) fun S _ hnot ↦ ?_).symm
        have hS2 : S ≠ S₂ := fun h ↦ hnot (by simp [h])
        have hS1 : S ≠ S₁ := fun h ↦ hnot (by simp [h])
        rw [happly S]
        simp only [hS2, hS1, ↓reduceIte, ENNReal.toReal_zero, zero_mul]
      rw [hsum]
      have hprob_toReal : prob.toReal = ((l : ℝ) - (π.prefixCost c ϕ (k - 1) : ℝ)) / (den : ℝ) := by
        rw [hprob_eq, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
        have hnat_sub : (num : ℝ) = (l : ℝ) - (π.prefixCost c ϕ (k - 1) : ℝ) :=
          Nat.cast_sub (le_of_lt hlo)
        rw [hnat_sub]
      have h1m_toReal : (1 - prob).toReal = 1 - prob.toReal := by
        rw [ENNReal.toReal_sub_of_le (min_le_left _ _) ENNReal.one_ne_top, ENNReal.toReal_one]
      have hf1 : condExpectedUtility p f (π.prefixPartial ϕ (k - 1)) = f S₁ ϕ :=
        hmd.apply (realizable_of_consistent hϕ (π.prefixPartial_consistent ϕ (k - 1))) hϕ
          (π.prefixPartial_consistent ϕ (k - 1))
      have hf2 : condExpectedUtility p f (π.prefixPartial ϕ k) = f S₂ ϕ :=
        hmd.apply (realizable_of_consistent hϕ (π.prefixPartial_consistent ϕ k)) hϕ
          (π.prefixPartial_consistent ϕ k)
      have hact := levelTruncationUtility_active (p := p) (f := f) hc π ϕ hl1 hl
      dsimp only at hact
      rw [hact, hf1, hf2, h1m_toReal, hprob_toReal]
      ring
    · have hge : ∑ e ∈ π.selectedSet ϕ, c e ≤ l := by omega
      rw [levelTruncationUtility_of_ge_cost hc π ϕ hge]
      have hpmf : levelTruncationPMF c π l ϕ = PMF.pure (π.selectedSet ϕ) := by
        simp only [levelTruncationPMF, hl0, ↓reduceIte, hl]
      rw [hpmf]
      have hsum : ∑ S : Finset E, ((PMF.pure (π.selectedSet ϕ)) S).toReal * f S ϕ =
          f (π.selectedSet ϕ) ϕ := by
        rw [Finset.sum_eq_single (π.selectedSet ϕ)]
        · simp only [PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
        · intro S _ hne
          simp only [PMF.pure_apply_of_ne _ _ hne, ENNReal.toReal_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]
      have hEq := hmd.apply (realizable_restrict hϕ (π.selectedSet ϕ)) hϕ
        (PartialRealization.consistent_restrict ϕ (π.selectedSet ϕ))
      rwa [PartialRealization.dom_restrict] at hEq

/-- **Lemma 3 (`lem:museum`, `main.tex:267-273`)**: for any realization `ϕ`, policy `π`, and active
virtual slot `1 ≤ l ≤ c(E(π, ϕ))`,
`h(π_l | ϕ) - h(π_{l-1} | ϕ) = (1 / c(e_{t[l]})) * (f(ψ_{t[l]}) - f(ψ_{t[l]-1}))`. -/
theorem levelTruncationUtility_sub_pred {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    {c : E → ℕ} (hc : ∀ e, 0 < c e) (π : Policy E O) (ϕ : E → O) {l : ℕ}
    (hl1 : 1 ≤ l) (hl2 : l ≤ ∑ e ∈ π.selectedSet ϕ, c e) :
    let k := levelTruncationSlotCount c π ϕ l
    have hk : k - 1 < (π.selectedList ϕ).length := by
      have hb := levelTruncationSlotCount_bounds hc π ϕ hl1 hl2
      omega
    levelTruncationUtility p f c π l ϕ - levelTruncationUtility p f c π (l - 1) ϕ =
      (1 / (c ((π.selectedList ϕ)[k - 1]'hk) : ℝ)) *
        (condExpectedUtility p f (π.prefixPartial ϕ k) -
          condExpectedUtility p f (π.prefixPartial ϕ (k - 1))) := by
  obtain ⟨hk1, hk2, hlo, hhi⟩ := levelTruncationSlotCount_bounds hc π ϕ hl1 hl2
  set k := levelTruncationSlotCount c π ϕ l
  have hk_pred : k - 1 < (π.selectedList ϕ).length := by omega
  have hact_l := levelTruncationUtility_active (p := p) (f := f) hc π ϕ hl1 hl2
  dsimp only at hact_l
  by_cases hl_eq1 : l = 1
  · subst hl_eq1
    have hk_eq1 : levelTruncationSlotCount c π ϕ 1 = 1 := by
      refine levelTruncationSlotCount_eq_of_bounds hc π ϕ le_rfl (by omega) ?_ ?_
      · simp only [Nat.sub_self, Policy.prefixCost_zero, Nat.zero_lt_one]
      · rw [π.prefixCost_succ c ϕ (by omega), Policy.prefixCost_zero, zero_add]
        exact hc _
    rw [hact_l, Nat.sub_self, levelTruncationUtility_zero]
    have hcost0 : π.prefixCost c ϕ (levelTruncationSlotCount c π ϕ 1 - 1) = 0 := by
      rw [hk_eq1, Nat.sub_self, Policy.prefixCost_zero]
    have hpart0 : π.prefixPartial ϕ (levelTruncationSlotCount c π ϕ 1 - 1) = ⊥ := by
      rw [hk_eq1, Nat.sub_self, Policy.prefixPartial_zero]
    simp only [hcost0, hpart0, Nat.cast_one, Nat.cast_zero, sub_zero, add_sub_cancel_left]
  · have hl_ge2 : 2 ≤ l := by omega
    have hact_prev := levelTruncationUtility_active (p := p) (f := f) hc π ϕ (l := l - 1)
      (by omega) (by omega)
    dsimp only at hact_prev
    rw [hact_l, hact_prev]
    rcases levelTruncationSlotCount_pred_cases hc π ϕ hl_ge2 hl2 with hsame | ⟨hsucc, hbound⟩
    · have hl_cast : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
        simpa only [Nat.cast_one] using Nat.cast_sub (R := ℝ) hl1
      simp only [← hsame, hl_cast]
      ring
    · set k' := levelTruncationSlotCount c π ϕ (l - 1)
      have hk_eq : k = k' + 1 := hsucc
      have hk'_pos : 1 ≤ k' := (levelTruncationSlotCount_bounds hc π ϕ (by omega) (by omega)).1
      have hstep_prev := π.prefixCost_succ c ϕ (k := k' - 1) (by omega)
      rw [Nat.sub_add_cancel hk'_pos] at hstep_prev
      have hbound' : l - 1 = π.prefixCost c ϕ k' := by
        have h1 : levelTruncationSlotCount c π ϕ l - 1 = k' := by omega
        rwa [h1] at hbound
      have hprev_frac : (((l - 1 : ℕ) : ℝ) - (π.prefixCost c ϕ (k' - 1) : ℝ)) /
          (c ((π.selectedList ϕ)[k' - 1]'(by omega)) : ℝ) = 1 := by
        have hnat : l - 1 = π.prefixCost c ϕ (k' - 1) +
            c ((π.selectedList ϕ)[k' - 1]'(by omega)) := hbound'.trans hstep_prev
        have hreal : ((l - 1 : ℕ) : ℝ) =
            (π.prefixCost c ϕ (k' - 1) : ℝ) +
              (c ((π.selectedList ϕ)[k' - 1]'(by omega)) : ℝ) := by
          exact_mod_cast hnat
        have hden_ne : (c ((π.selectedList ϕ)[k' - 1]'(by omega)) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hc _))
        rw [show ((l - 1 : ℕ) : ℝ) - (π.prefixCost c ϕ (k' - 1) : ℝ) =
            (c ((π.selectedList ϕ)[k' - 1]'(by omega)) : ℝ) by linarith, div_self hden_ne]
      have hcur_num : (l : ℝ) - (π.prefixCost c ϕ (k - 1) : ℝ) = 1 := by
        have hbound_k : l - 1 = π.prefixCost c ϕ (k - 1) := hbound
        have hnat : l = π.prefixCost c ϕ (k - 1) + 1 := by omega
        have hreal : (l : ℝ) = (π.prefixCost c ϕ (k - 1) : ℝ) + 1 := by exact_mod_cast hnat
        linarith
      have hprev_val :
          condExpectedUtility p f (π.prefixPartial ϕ (k' - 1)) +
            (((l - 1 : ℕ) : ℝ) - (π.prefixCost c ϕ (k' - 1) : ℝ)) /
              (c ((π.selectedList ϕ)[k' - 1]'(by omega)) : ℝ) *
            (condExpectedUtility p f (π.prefixPartial ϕ k') -
              condExpectedUtility p f (π.prefixPartial ϕ (k' - 1))) =
          condExpectedUtility p f (π.prefixPartial ϕ (k - 1)) := by
        rw [hprev_frac, one_mul, add_sub_cancel, hk_eq, Nat.add_sub_cancel]
      rw [hprev_val, hcur_num, add_sub_cancel_left]

/-- For an active slot `1 ≤ l ≤ c(E(π, ϕ))` and worst-case monotone `f`, the previous-slot
truncated utility satisfies `f(ψ_{t[l]-1}) ≤ h(π_{l-1} | ϕ)` (last inequality in `main.tex:340`). -/
theorem condExpectedUtility_prefix_le_levelTruncationUtility_pred {p : PMF (E → O)}
    {f : Finset E → (E → O) → ℝ} (hmono : WorstCaseMonotone p f)
    {c : E → ℕ} (hc : ∀ e, 0 < c e) (π : Policy E O) {ϕ : E → O} (hϕ : ϕ ∈ p.support) {l : ℕ}
    (hl1 : 1 ≤ l) (hl2 : l ≤ ∑ e ∈ π.selectedSet ϕ, c e) :
    condExpectedUtility p f (π.prefixPartial ϕ (levelTruncationSlotCount c π ϕ l - 1)) ≤
      levelTruncationUtility p f c π (l - 1) ϕ := by
  by_cases hl_eq1 : l = 1
  · subst hl_eq1
    have hk_eq1 : levelTruncationSlotCount c π ϕ 1 = 1 := by
      obtain ⟨hk1, hk2, _, _⟩ := levelTruncationSlotCount_bounds hc π ϕ le_rfl hl2
      refine levelTruncationSlotCount_eq_of_bounds hc π ϕ le_rfl (by omega) ?_ ?_
      · simp only [Nat.sub_self, Policy.prefixCost_zero, Nat.zero_lt_one]
      · rw [π.prefixCost_succ c ϕ (by omega), Policy.prefixCost_zero, zero_add]
        exact hc _
    rw [hk_eq1, Nat.sub_self, Policy.prefixPartial_zero, levelTruncationUtility_zero]
  · have hl_ge2 : 2 ≤ l := by omega
    have hact_prev := levelTruncationUtility_active (p := p) (f := f) hc π ϕ (l := l - 1)
      (by omega) (by omega)
    dsimp only at hact_prev
    rw [hact_prev]
    rcases levelTruncationSlotCount_pred_cases hc π ϕ hl_ge2 hl2 with hsame | ⟨hsucc, hbound⟩
    · set k := levelTruncationSlotCount c π ϕ (l - 1)
      obtain ⟨hk1, hk2, hlo', _⟩ := levelTruncationSlotCount_bounds hc π ϕ (l := l - 1)
        (by omega) (by omega)
      rw [hsame]
      have hnum_nonneg : 0 ≤ ((l - 1 : ℕ) : ℝ) - (π.prefixCost c ϕ (k - 1) : ℝ) := by
        have : (π.prefixCost c ϕ (k - 1) : ℝ) ≤ ((l - 1 : ℕ) : ℝ) := by exact_mod_cast le_of_lt hlo'
        linarith
      have hden_nonneg : 0 ≤ (c ((π.selectedList ϕ)[k - 1]'(by omega)) : ℝ) := by positivity
      have hdiff_nonneg : 0 ≤ condExpectedUtility p f (π.prefixPartial ϕ k) -
          condExpectedUtility p f (π.prefixPartial ϕ (k - 1)) := by
        refine sub_nonneg.mpr (condExpectedUtility_mono hmono (π.prefixPartial_mono ϕ (by omega))
          (realizable_of_consistent hϕ (π.prefixPartial_consistent ϕ k)))
      have hterm : 0 ≤ (((l - 1 : ℕ) : ℝ) - (π.prefixCost c ϕ (k - 1) : ℝ)) /
          (c ((π.selectedList ϕ)[k - 1]'(by omega)) : ℝ) *
          (condExpectedUtility p f (π.prefixPartial ϕ k) -
            condExpectedUtility p f (π.prefixPartial ϕ (k - 1))) :=
        mul_nonneg (div_nonneg hnum_nonneg hden_nonneg) hdiff_nonneg
      linarith
    · set k' := levelTruncationSlotCount c π ϕ (l - 1)
      obtain ⟨hk'_pos, hk'_le, _, _⟩ :=
        levelTruncationSlotCount_bounds hc π ϕ (l := l - 1) (by omega) (by omega)
      have hstep_prev := π.prefixCost_succ c ϕ (k := k' - 1) (by omega)
      rw [Nat.sub_add_cancel hk'_pos] at hstep_prev
      have hbound' : l - 1 = π.prefixCost c ϕ k' := by
        have h1 : levelTruncationSlotCount c π ϕ l - 1 = k' := by omega
        rwa [h1] at hbound
      have hprev_frac : (((l - 1 : ℕ) : ℝ) - (π.prefixCost c ϕ (k' - 1) : ℝ)) /
          (c ((π.selectedList ϕ)[k' - 1]'(by omega)) : ℝ) = 1 := by
        have hnat : l - 1 = π.prefixCost c ϕ (k' - 1) +
            c ((π.selectedList ϕ)[k' - 1]'(by omega)) := hbound'.trans hstep_prev
        have hreal : ((l - 1 : ℕ) : ℝ) =
            (π.prefixCost c ϕ (k' - 1) : ℝ) +
              (c ((π.selectedList ϕ)[k' - 1]'(by omega)) : ℝ) := by
          exact_mod_cast hnat
        have hden_ne : (c ((π.selectedList ϕ)[k' - 1]'(by omega)) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hc _))
        rw [show ((l - 1 : ℕ) : ℝ) - (π.prefixCost c ϕ (k' - 1) : ℝ) =
            (c ((π.selectedList ϕ)[k' - 1]'(by omega)) : ℝ) by linarith, div_self hden_ne]
      rw [hprev_frac, one_mul, add_sub_cancel, hsucc, Nat.add_sub_cancel]

/-- For worst-case monotone `f`, `h(π_l | ϕ)` is monotone in `l`. -/
theorem levelTruncationUtility_mono {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    (hmono : WorstCaseMonotone p f) {c : E → ℕ} (hc : ∀ e, 0 < c e)
    (π : Policy E O) {ϕ : E → O} (hϕ : ϕ ∈ p.support) {l₁ l₂ : ℕ} (hle : l₁ ≤ l₂) :
    levelTruncationUtility p f c π l₁ ϕ ≤ levelTruncationUtility p f c π l₂ ϕ := by
  have hstep : ∀ l : ℕ,
      levelTruncationUtility p f c π l ϕ ≤ levelTruncationUtility p f c π (l + 1) ϕ := by
    intro l
    by_cases hact : l + 1 ≤ ∑ e ∈ π.selectedSet ϕ, c e
    · have hsub := levelTruncationUtility_sub_pred (p := p) (f := f) hc π ϕ (l := l + 1)
        (Nat.succ_pos l) hact
      dsimp only at hsub
      rw [Nat.add_sub_cancel] at hsub
      have hdiff_nonneg : 0 ≤
          condExpectedUtility p f (π.prefixPartial ϕ (levelTruncationSlotCount c π ϕ (l + 1))) -
          condExpectedUtility p f
            (π.prefixPartial ϕ (levelTruncationSlotCount c π ϕ (l + 1) - 1)) :=
        sub_nonneg.mpr (condExpectedUtility_mono hmono (π.prefixPartial_mono ϕ (by omega))
          (realizable_of_consistent hϕ (π.prefixPartial_consistent ϕ _)))
      have hb := levelTruncationSlotCount_bounds hc π ϕ (l := l + 1) (Nat.succ_pos l) hact
      have hpos : 0 ≤ (1 / (c ((π.selectedList ϕ)[levelTruncationSlotCount c π ϕ (l + 1) - 1]'(by
          omega)) : ℝ)) := by positivity
      linarith [mul_nonneg hpos hdiff_nonneg]
    · have hge1 : ∑ e ∈ π.selectedSet ϕ, c e ≤ l := by omega
      have hge2 : ∑ e ∈ π.selectedSet ϕ, c e ≤ l + 1 := by omega
      rw [levelTruncationUtility_of_ge_cost hc π ϕ hge1,
        levelTruncationUtility_of_ge_cost hc π ϕ hge2]
  induction hle with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hstep _)

end LevelTruncation

/-! ## Discrete Exponential Recurrence and Adversarial Policy Simulation -/

/-- Discrete exponential recurrence used in Theorem 1 (`eq:last`, `main.tex:327`) and Theorem 3
(`eq:last-1`, `main.tex:457`): if `h 0 ≥ 0`, `V ≥ 0`, `C ≥ 1`, and
`h (l + 1) - h l ≥ (V - h l) / C` for all `l < L`, then `h L ≥ (1 - exp(-L / C)) * V`. -/
theorem exp_bound_of_step_ineq {h : ℕ → ℝ} {V C : ℝ} {L : ℕ}
    (h0 : 0 ≤ h 0) (hV : 0 ≤ V) (hC : 1 ≤ C)
    (hstep : ∀ l < L, (V - h l) / C ≤ h (l + 1) - h l) :
    (1 - Real.exp (-(L : ℝ) / C)) * V ≤ h L := by
  have hC_pos : 0 < C := by linarith
  have h1m_nonneg : 0 ≤ 1 - 1 / C := by
    rw [sub_nonneg, div_le_one hC_pos]
    exact hC
  have hrec : ∀ k ≤ L, V - h k ≤ (1 - 1 / C) ^ k * (V - h 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [pow_zero, one_mul, le_refl]
    | succ m ih =>
      intro hm
      have hstep_m := hstep m (by omega)
      have h1 : V - h (m + 1) ≤ (1 - 1 / C) * (V - h m) := by
        have : (1 - 1 / C) * (V - h m) = (V - h m) - (V - h m) / C := by ring
        linarith
      calc V - h (m + 1)
          ≤ (1 - 1 / C) * (V - h m) := h1
        _ ≤ (1 - 1 / C) * ((1 - 1 / C) ^ m * (V - h 0)) :=
            mul_le_mul_of_nonneg_left (ih (by omega)) h1m_nonneg
        _ = (1 - 1 / C) ^ (m + 1) * (V - h 0) := by ring
  have hpow_le : (1 - 1 / C) ^ L ≤ Real.exp (-(L : ℝ) / C) := by
    have hbase : 1 - 1 / C ≤ Real.exp (-1 / C) := by
      have h1 := Real.add_one_le_exp (-1 / C)
      have h2 : 1 - 1 / C = -1 / C + 1 := by ring
      linarith
    calc (1 - 1 / C) ^ L
        ≤ (Real.exp (-1 / C)) ^ L := pow_le_pow_left₀ h1m_nonneg hbase L
      _ = Real.exp ((L : ℝ) * (-1 / C)) := (Real.exp_nat_mul (-1 / C) L).symm
      _ = Real.exp (-(L : ℝ) / C) := by ring_nf
  have hL := hrec L le_rfl
  have hr0 : (1 - 1 / C) ^ L * (V - h 0) ≤ (1 - 1 / C) ^ L * V :=
    mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg h1m_nonneg L)
  have hexp : (1 - 1 / C) ^ L * V ≤ Real.exp (-(L : ℝ) / C) * V :=
    mul_le_mul_of_nonneg_right hpow_le hV
  linarith

section AdversarialSimulation

variable {E O : Type*} [Fintype E] [DecidableEq E] [Fintype O]

/-- Inductive construction of the adversarial realization `ϕ*` by simulating policy `π_opt` on top
of a realizable partial realization `ψ` (`main.tex:310-315`): at each step `i`, item `e*_i` is
assigned a state minimizing its marginal utility on `ψ ∪ ψ*_{i-1}`. -/
private theorem adversarial_simulation_aux {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    (π_opt : Policy E O) (ψ : PartialRealization E O) :
    ∀ (fuel : ℕ) (ψ_s : PartialRealization E O),
      Fintype.card E - ψ_s.dom.card ≤ fuel →
      Realizable p (ψ.union ψ_s) →
      PartialRealization.Compatible ψ ψ_s →
      ∃ (ϕ_star : E → O),
        ϕ_star ∈ p.support ∧
        (ψ.union ψ_s).Consistent ϕ_star ∧
        (let L := π_opt.runListAux ϕ_star fuel ψ_s
         condExpectedUtility p f (ψ.union (PartialRealization.restrict ϕ_star
            (ψ_s.dom ∪ L.toFinset))) - condExpectedUtility p f (ψ.union ψ_s) =
          ∑ i : Fin L.length,
            worstCaseMarginal p f (L[i.1]'i.2)
              (ψ.union (PartialRealization.restrict ϕ_star (ψ_s.dom ∪ (L.take i.1).toFinset))))
  | 0, ψ_s, hfuel, hreal, hcompat => by
    obtain ⟨ϕ_star, hsupp, hcons⟩ := realizable_iff.mp hreal
    refine ⟨ϕ_star, hsupp, hcons, ?_⟩
    have hcons_s : ψ_s.Consistent ϕ_star :=
      ((PartialRealization.consistent_union_iff hcompat).mp hcons).2
    dsimp only
    simp only [Policy.runListAux_zero, List.toFinset_nil, Finset.union_empty,
      PartialRealization.restrict_dom_eq_self hcons_s, sub_self]
    exact (Finset.sum_eq_zero fun i _ ↦
      absurd i.2 (by simp only [Policy.runListAux_zero, List.length_nil, Nat.not_lt_zero,
        not_false_eq_true])).symm
  | fuel + 1, ψ_s, hfuel, hreal, hcompat => by
    cases hnext : π_opt.next ψ_s with
    | none =>
      obtain ⟨ϕ_star, hsupp, hcons⟩ := realizable_iff.mp hreal
      refine ⟨ϕ_star, hsupp, hcons, ?_⟩
      have hcons_s : ψ_s.Consistent ϕ_star :=
        ((PartialRealization.consistent_union_iff hcompat).mp hcons).2
      have hnil : π_opt.runListAux ϕ_star (fuel + 1) ψ_s = [] :=
        π_opt.runListAux_succ_none ϕ_star fuel hnext
      dsimp only
      simp only [hnil, List.toFinset_nil, Finset.union_empty,
        PartialRealization.restrict_dom_eq_self hcons_s, sub_self]
      exact (Finset.sum_eq_zero fun i _ ↦
        absurd i.2 (by simp only [hnil, List.length_nil, Nat.not_lt_zero,
          not_false_eq_true])).symm
    | some e =>
      by_cases he : e ∈ ψ_s.dom
      · obtain ⟨ϕ_star, hsupp, hcons⟩ := realizable_iff.mp hreal
        refine ⟨ϕ_star, hsupp, hcons, ?_⟩
        have hcons_s : ψ_s.Consistent ϕ_star :=
          ((PartialRealization.consistent_union_iff hcompat).mp hcons).2
        have hnil : π_opt.runListAux ϕ_star (fuel + 1) ψ_s = [] :=
          π_opt.runListAux_succ_some_mem ϕ_star fuel hnext he
        dsimp only
        simp only [hnil, List.toFinset_nil, Finset.union_empty,
          PartialRealization.restrict_dom_eq_self hcons_s, sub_self]
        exact (Finset.sum_eq_zero fun i _ ↦
          absurd i.2 (by simp only [hnil, List.length_nil, Nat.not_lt_zero,
            not_false_eq_true])).symm
      · obtain ⟨o_star, ho_star, hmarg_eq⟩ := exists_eq_worstCaseMarginal (f := f) (e := e) hreal
        have hreal_ins : Realizable p ((ψ.union ψ_s).insert e o_star) :=
          realizable_insert_of_mem_possibleStates ho_star
        have hψ_compat : ψ.toFun e = none ∨ ψ.toFun e = some o_star := by
          obtain ⟨ϕ₀, _, hcons₀, hϕ₀e⟩ := mem_possibleStates_iff.mp ho_star
          cases hψe : ψ.toFun e with
          | none => exact Or.inl rfl
          | some o₀ =>
            have hEq : o₀ = o_star :=
              (((PartialRealization.consistent_union_iff hcompat).mp hcons₀).1.apply hψe).symm.trans
                hϕ₀e
            exact Or.inr (hEq ▸ rfl)
        have hunion_eq : ψ.union (ψ_s.insert e o_star) = (ψ.union ψ_s).insert e o_star :=
          PartialRealization.union_insert_right hψ_compat
        have hreal' : Realizable p (ψ.union (ψ_s.insert e o_star)) := hunion_eq ▸ hreal_ins
        have hcompat' : PartialRealization.Compatible ψ (ψ_s.insert e o_star) := by
          obtain ⟨ϕ₀, _, hcons₀⟩ := realizable_iff.mp hreal_ins
          have hcons_u₀ : (ψ.union ψ_s).Consistent ϕ₀ := by
            refine hcons₀.mono (PartialRealization.le_iff.mpr fun y oy hy ↦ ?_)
            by_cases hye : y = e
            · subst hye
              rw [PartialRealization.union_toFun] at hy
              cases hψy : ψ.toFun y with
              | none =>
                have hnone_s : ψ_s.toFun y = none := PartialRealization.notMem_dom_iff.mp he
                rw [hψy, hnone_s, Option.none_or] at hy
                cases hy
              | some oy' =>
                rw [hψy, Option.some_or] at hy
                cases hy
                rcases hψ_compat with hnone | hsome
                · rw [hnone] at hψy; cases hψy
                · rw [hsome] at hψy; cases hψy
                  exact PartialRealization.insert_toFun_self _ _ _
            · rw [PartialRealization.insert_toFun_ne _ hye]
              exact hy
          have hcons_s₀ : (ψ_s.insert e o_star).Consistent ϕ₀ :=
            (PartialRealization.consistent_insert_of_notMem_dom he).mpr
              ⟨((PartialRealization.consistent_union_iff hcompat).mp hcons_u₀).2,
                hcons₀.apply (PartialRealization.insert_toFun_self _ _ _)⟩
          have hcons_ψ₀ : ψ.Consistent ϕ₀ :=
            ((PartialRealization.consistent_union_iff hcompat).mp hcons_u₀).1
          exact PartialRealization.compatible_of_consistent hcons_ψ₀ hcons_s₀
        have hfuel' : Fintype.card E - (ψ_s.insert e o_star).dom.card ≤ fuel := by
          rw [PartialRealization.dom_insert, Finset.card_insert_of_notMem he]
          omega
        obtain ⟨ϕ_star, hsupp, hcons', ih⟩ :=
          adversarial_simulation_aux π_opt ψ fuel (ψ_s.insert e o_star) hfuel' hreal' hcompat'
        have hcons_ins : (ψ_s.insert e o_star).Consistent ϕ_star :=
          ((PartialRealization.consistent_union_iff hcompat').mp hcons').2
        have hϕe : ϕ_star e = o_star :=
          hcons_ins.apply (PartialRealization.insert_toFun_self ψ_s e o_star)
        have hcons_s : ψ_s.Consistent ϕ_star :=
          ((PartialRealization.consistent_insert_of_notMem_dom he).mp hcons_ins).1
        have hcons_u : (ψ.union ψ_s).Consistent ϕ_star :=
          (PartialRealization.consistent_union_iff hcompat).mpr
            ⟨((PartialRealization.consistent_union_iff hcompat').mp hcons').1, hcons_s⟩
        refine ⟨ϕ_star, hsupp, hcons_u, ?_⟩
        set L_tail := π_opt.runListAux ϕ_star fuel (ψ_s.insert e o_star)
        have hL_eq : π_opt.runListAux ϕ_star (fuel + 1) ψ_s = e :: L_tail := by
          rw [π_opt.runListAux_succ_some_notMem ϕ_star fuel hnext he, hϕe]
        have hset_full :
            ψ_s.dom ∪ (e :: L_tail).toFinset = (ψ_s.insert e o_star).dom ∪ L_tail.toFinset := by
          rw [List.toFinset_cons, PartialRealization.dom_insert]
          ext x
          simp only [Finset.mem_union, Finset.mem_insert]
          tauto
        have hsum_split :
            (∑ i : Fin (e :: L_tail).length,
              worstCaseMarginal p f ((e :: L_tail)[i.1]'i.2)
                (ψ.union (PartialRealization.restrict ϕ_star
                  (ψ_s.dom ∪ ((e :: L_tail).take i.1).toFinset)))) =
            worstCaseMarginal p f e (ψ.union ψ_s) +
            ∑ i : Fin L_tail.length,
              worstCaseMarginal p f (L_tail[i.1]'i.2)
                (ψ.union (PartialRealization.restrict ϕ_star
                  ((ψ_s.insert e o_star).dom ∪ (L_tail.take i.1).toFinset))) := by
          change (∑ i : Fin (L_tail.length + 1),
              worstCaseMarginal p f ((e :: L_tail)[i.1]'i.2)
                (ψ.union (PartialRealization.restrict ϕ_star
                  (ψ_s.dom ∪ ((e :: L_tail).take i.1).toFinset)))) = _
          rw [Fin.sum_univ_succ]
          congr 1
          · simp only [Fin.val_zero, List.getElem_cons_zero, List.take_zero, List.toFinset_nil,
              Finset.union_empty, PartialRealization.restrict_dom_eq_self hcons_s]
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hset_i :
                ψ_s.dom ∪ ((e :: L_tail).take (i.1 + 1)).toFinset =
                  (ψ_s.insert e o_star).dom ∪ (L_tail.take i.1).toFinset := by
              rw [List.take_succ_cons, List.toFinset_cons, PartialRealization.dom_insert]
              ext x
              simp only [Finset.mem_union, Finset.mem_insert]
              tauto
            simp only [Fin.val_succ, List.getElem_cons_succ, hset_i]
        dsimp only
        rw [hL_eq, hset_full, hsum_split]
        dsimp only [L_tail] at ih
        rw [hunion_eq] at ih
        linarith

/-- **Adversarial simulation inequality (`eq:shuzhang`, `main.tex:310-342`)**: for any realizable
partial realization `ψ` and any policy `π_opt`, there exists `ϕ* ∈ U⁺` consistent with `ψ` such
that `f_{wc}(π_opt) - f(ψ) ≤ ∑_{i} Δ_{wc}(e*_i | ψ)`, where `e*_i` ranges over
`π_opt.selectedList ϕ*`. -/
theorem adversarial_simulation_sum_ge {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    (hmono : WorstCaseMonotone p f) (hsub : WorstCaseSubmodular p f)
    (hmd : MinimalDependent p f)
    {ψ : PartialRealization E O} (hreal : Realizable p ψ) (π_opt : Policy E O) :
    ∃ ϕ_star ∈ p.support,
      ψ.Consistent ϕ_star ∧
      worstCaseUtility p f π_opt - condExpectedUtility p f ψ ≤
        ∑ i : Fin (π_opt.selectedList ϕ_star).length,
          worstCaseMarginal p f ((π_opt.selectedList ϕ_star)[i.1]'i.2) ψ := by
  have hreal_bot : Realizable p (ψ.union ⊥) := by
    rwa [PartialRealization.union_bot]
  obtain ⟨ϕ_star, hsupp, hcons_u, htele⟩ :=
    adversarial_simulation_aux (f := f) π_opt ψ (Fintype.card E) ⊥ (by simp) hreal_bot
      (PartialRealization.compatible_bot ψ)
  rw [PartialRealization.union_bot] at hcons_u htele
  refine ⟨ϕ_star, hsupp, hcons_u, ?_⟩
  set L := π_opt.selectedList ϕ_star
  have htele' :
      condExpectedUtility p f
          (ψ.union (PartialRealization.restrict ϕ_star (π_opt.selectedSet ϕ_star))) -
          condExpectedUtility p f ψ =
        ∑ i : Fin L.length,
          worstCaseMarginal p f (L[i.1]'i.2)
            (ψ.union (PartialRealization.restrict ϕ_star (L.take i.1).toFinset)) := by
    dsimp only at htele
    rw [PartialRealization.dom_bot, Finset.empty_union] at htele
    rw [π_opt.selectedSet_eq_toFinset]
    have hL_eq : π_opt.runListAux ϕ_star (Fintype.card E) ⊥ = L :=
      (π_opt.selectedList_eq_runListAux ϕ_star).symm
    revert htele
    rw [hL_eq]
    intro htele
    simpa only [PartialRealization.dom_bot, Finset.empty_union] using htele
  have hsum_le :
      ∑ i : Fin L.length,
        worstCaseMarginal p f (L[i.1]'i.2)
          (ψ.union (PartialRealization.restrict ϕ_star (L.take i.1).toFinset)) ≤
      ∑ i : Fin L.length, worstCaseMarginal p f (L[i.1]'i.2) ψ := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle_i : ψ ≤ ψ.union (PartialRealization.restrict ϕ_star (L.take i.1).toFinset) :=
      PartialRealization.le_union_left _ _
    have hcompat_i : PartialRealization.Compatible ψ
        (PartialRealization.restrict ϕ_star (L.take i.1).toFinset) :=
      PartialRealization.compatible_of_consistent hcons_u
        (PartialRealization.consistent_restrict _ _)
    have hreal_i : Realizable p
        (ψ.union (PartialRealization.restrict ϕ_star (L.take i.1).toFinset)) :=
      realizable_of_consistent hsupp ((PartialRealization.consistent_union_iff hcompat_i).mpr
        ⟨hcons_u, PartialRealization.consistent_restrict _ _⟩)
    exact worstCaseMarginal_le_of_le hmono hsub hle_i hreal_i _
  have hcompat_end : PartialRealization.Compatible ψ
      (PartialRealization.restrict ϕ_star (π_opt.selectedSet ϕ_star)) :=
    PartialRealization.compatible_of_consistent hcons_u (PartialRealization.consistent_restrict _ _)
  have hreal_end : Realizable p
      (ψ.union (PartialRealization.restrict ϕ_star (π_opt.selectedSet ϕ_star))) :=
    realizable_of_consistent hsupp ((PartialRealization.consistent_union_iff hcompat_end).mpr
      ⟨hcons_u, PartialRealization.consistent_restrict _ _⟩)
  have hmono_end :
      condExpectedUtility p f (PartialRealization.restrict ϕ_star (π_opt.selectedSet ϕ_star)) ≤
        condExpectedUtility p f
          (ψ.union (PartialRealization.restrict ϕ_star (π_opt.selectedSet ϕ_star))) :=
    condExpectedUtility_mono hmono (PartialRealization.le_union_right_of_compatible hcompat_end)
      hreal_end
  have hmd_end :
      condExpectedUtility p f (PartialRealization.restrict ϕ_star (π_opt.selectedSet ϕ_star)) =
        f (π_opt.selectedSet ϕ_star) ϕ_star := by
    have h := hmd.apply (realizable_restrict hsupp (π_opt.selectedSet ϕ_star)) hsupp
      (PartialRealization.consistent_restrict ϕ_star (π_opt.selectedSet ϕ_star))
    rwa [PartialRealization.dom_restrict] at h
  have hwc_le : worstCaseUtility p f π_opt ≤ f (π_opt.selectedSet ϕ_star) ϕ_star :=
    worstCaseUtility_le hsupp
  linarith

/-- **Greedy benefit-to-cost ratio comparison (`eq:shuzhang`, `main.tex:337-340`)**: if `e_g`
maximizes `Δ_{wc}(e | ψ) / c(e)` over all unselected items `e ∈ E \ dom(ψ)` (or over all `e ∈ E`),
then `f_{wc}(π_opt) - f(ψ) ≤ c_{wc}(π_opt) * (Δ_{wc}(e_g | ψ) / c(e_g))`. -/
theorem greedy_density_mul_cost_ge {p : PMF (E → O)} {f : Finset E → (E → O) → ℝ}
    {c : E → ℕ} (hc : ∀ e, 0 < c e)
    (hmono : WorstCaseMonotone p f) (hsub : WorstCaseSubmodular p f)
    (hmd : MinimalDependent p f)
    {ψ : PartialRealization E O} (hreal : Realizable p ψ)
    {e_g : E}
    (hmax : ∀ e : E, e ∉ ψ.dom →
      worstCaseMarginal p f e ψ / (c e : ℝ) ≤ worstCaseMarginal p f e_g ψ / (c e_g : ℝ))
    (π_opt : Policy E O) :
    worstCaseUtility p f π_opt - condExpectedUtility p f ψ ≤
      (worstCaseCost p c π_opt : ℝ) * (worstCaseMarginal p f e_g ψ / (c e_g : ℝ)) := by
  obtain ⟨ϕ_star, hsupp, _, hsum_ge⟩ := adversarial_simulation_sum_ge hmono hsub hmd hreal π_opt
  set L := π_opt.selectedList ϕ_star
  set ρ := worstCaseMarginal p f e_g ψ / (c e_g : ℝ)
  have hρ_nonneg : 0 ≤ ρ :=
    div_nonneg (worstCaseMarginal_nonneg_of_monotone hmono hreal e_g) (Nat.cast_nonneg _)
  have hterm_le : ∀ i : Fin L.length,
      worstCaseMarginal p f (L[i.1]'i.2) ψ ≤ (c (L[i.1]'i.2) : ℝ) * ρ := by
    intro i
    set e := L[i.1]'i.2
    have hc_pos : (0 : ℝ) < (c e : ℝ) := Nat.cast_pos.mpr (hc e)
    by_cases he : e ∈ ψ.dom
    · rw [worstCaseMarginal_of_mem_dom hreal he]
      exact mul_nonneg (le_of_lt hc_pos) hρ_nonneg
    · exact (div_le_iff₀ hc_pos).mp (hmax e he) |>.trans_eq (mul_comm ρ _)
  have hsum_cost :
      ∑ i : Fin L.length, (c (L[i.1]'i.2) : ℝ) =
        ((∑ e ∈ π_opt.selectedSet ϕ_star, c e : ℕ) : ℝ) := by
    exact_mod_cast π_opt.sum_cost_selectedList c ϕ_star
  have hcost_le : ((∑ e ∈ π_opt.selectedSet ϕ_star, c e : ℕ) : ℝ) ≤
      (worstCaseCost p c π_opt : ℝ) :=
    Nat.cast_le.mpr (sum_cost_le_worstCaseCost hsupp)
  calc worstCaseUtility p f π_opt - condExpectedUtility p f ψ
      ≤ ∑ i : Fin L.length, worstCaseMarginal p f (L[i.1]'i.2) ψ := hsum_ge
    _ ≤ ∑ i : Fin L.length, (c (L[i.1]'i.2) : ℝ) * ρ := Finset.sum_le_sum fun i _ ↦ hterm_le i
    _ = (∑ i : Fin L.length, (c (L[i.1]'i.2) : ℝ)) * ρ := (Finset.sum_mul _ _ _).symm
    _ = ((∑ e ∈ π_opt.selectedSet ϕ_star, c e : ℕ) : ℝ) * ρ := by rw [hsum_cost]
    _ ≤ (worstCaseCost p c π_opt : ℝ) * ρ := mul_le_mul_of_nonneg_right hcost_le hρ_nonneg

end AdversarialSimulation

end Papers.arxiv_2210_13694
