module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Jon Ryu, Alankrita Bhatt, "On Confidence
   Sequences for Bounded Random Processes via Universal Gambling Strategies", arXiv:2207.12382v3,
   https://arxiv.org/abs/2207.12382, DOI: https://doi.org/10.1109/tit.2024.3448461. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12382.Gambling

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Achievable Wealth Characterization and Mixture-Wealth Achievability

This module formalizes the characterization of wealth functions achievable by causal simplex
betting strategies and the achievability of mixture wealths under standard Lean axioms:

- **Explicit causal strategy reconstruction**: scaled coordinate basis odds `basisOddsVec` and
  measurable simplex strategy `wealthToBetting` reconstructed from a potential family `Ψ`.
- **Achievable wealth characterization**: forward achievability under initial normalization
  `Ψ 0 Fin.elim0 ≤ 1`, consistency (A1), and convexity (A2); exact converse equality on `M^t`; and
  an explicit counterexample refuting the forward claim when `Ψ 0 Fin.elim0 ≤ 1` is omitted.
- **Mixture-wealth achievability**: parameter integrability and joint measurability of
  `mixtureGamblingWealth`, and achievability of `w₀ * ∫ θ, Ψ θ t x ∂π` by a single causal betting
  strategy.

## Main declarations

- `Papers.arxiv_2207_12382.basisOddsVec`,
  `Papers.arxiv_2207_12382.wealthToBetting`,
  `Papers.arxiv_2207_12382.gamblingWealth_wealthToBetting_ge`
- `Papers.arxiv_2207_12382.exists_causalStrategy_wealth_ge`,
  `Papers.arxiv_2207_12382.exists_measurable_causalStrategy_wealth_ge`,
  `Papers.arxiv_2207_12382.achievable_wealth_eq_init_and_consistency_and_convexity`,
  `Papers.arxiv_2207_12382.not_exists_causalStrategy_wealth_ge_without_init_le_one`
- `Papers.arxiv_2207_12382.mixtureGamblingWealth`,
  `Papers.arxiv_2207_12382.exists_causalStrategy_wealth_ge_mixture`,
  `Papers.arxiv_2207_12382.exists_measurable_causalStrategy_wealth_ge_mixture`

## Source correspondence

From `arXiv:2207.12382v3` (`main_text.tex` and `appendix.tex`):

- Theorem 5 (`main_text.tex:294–318`, `appendix.tex:103–149`):
  `Papers.arxiv_2207_12382.basisOddsVec`,
  `Papers.arxiv_2207_12382.wealthToBetting`,
  `Papers.arxiv_2207_12382.gamblingWealth_wealthToBetting_ge`,
  `Papers.arxiv_2207_12382.exists_causalStrategy_wealth_ge`,
  `Papers.arxiv_2207_12382.exists_measurable_causalStrategy_wealth_ge`,
  `Papers.arxiv_2207_12382.achievable_wealth_eq_init_and_consistency_and_convexity`,
  `Papers.arxiv_2207_12382.not_exists_causalStrategy_wealth_ge_without_init_le_one`.
- Corollary 6 (`main_text.tex:326–339`):
  `Papers.arxiv_2207_12382.mixtureGamblingWealth`,
  `Papers.arxiv_2207_12382.exists_causalStrategy_wealth_ge_mixture`,
  `Papers.arxiv_2207_12382.exists_measurable_causalStrategy_wealth_ge_mixture`.
-/

public section

namespace Papers.arxiv_2207_12382

open Filter Function Set Topology MeasureTheory ProbabilityTheory Convexity
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

/-! ### Achievable wealth characterization and the mixture method -/

section AchievableWealth

/-- The `j`-th scaled coordinate basis odds vector `o_j e_j` (`Pi.single j (o j)`). -/
def basisOddsVec {K : ℕ} (o : Fin K → ℝ) (j : Fin K) : Fin K → ℝ := Pi.single j (o j)

theorem basisOddsVec_def {K : ℕ} (o : Fin K → ℝ) (j : Fin K) :
    basisOddsVec o j = Pi.single j (o j) := by rfl

@[simp, grind =]
theorem basisOddsVec_apply {K : ℕ} (o : Fin K → ℝ) (j k : Fin K) :
    basisOddsVec o j k = if k = j then o j else 0 := by simp [basisOddsVec, Pi.single_apply]

theorem basisOddsVec_self {K : ℕ} (o : Fin K → ℝ) (j : Fin K) : basisOddsVec o j j = o j := by simp

theorem basisOddsVec_of_ne {K : ℕ} (o : Fin K → ℝ) {j k : Fin K} (hjk : k ≠ j) :
    basisOddsVec o j k = 0 := by simp [hjk]

/-- Explicit causal betting strategy reconstructed from a wealth potential family `Ψ` and basis
odds `o`, normalized across slack and `Ψ t x = 0` so that it always maps into
`StdSimplex ℝ (Fin K)` and preserves measurability. -/
noncomputable def wealthToBetting {K : ℕ} [NeZero K] (o : Fin K → ℝ)
    (Ψ : (t : ℕ) → (Fin t → Fin K → ℝ) → ℝ) (t : ℕ) (x : Fin t → Fin K → ℝ) :
    StdSimplex ℝ (Fin K) where
  weights := Finsupp.equivFunOnFinite.symm fun j ↦
    let raw := fun k : Fin K ↦
      max 0 ((1 / o k) * Ψ (t + 1) (Fin.snoc x (basisOddsVec o k)) / Ψ t x)
    let S := ∑ k : Fin K, raw k
    if S ≤ 1 then raw j + (1 - S) / (K : ℝ) else raw j / S
  nonneg j := by
    change 0 ≤ (⇑(Finsupp.equivFunOnFinite.symm _) : Fin K → ℝ) j
    rw [Finsupp.coe_equivFunOnFinite_symm]
    dsimp only
    have hraw : 0 ≤ max 0 ((1 / o j) * Ψ (t + 1) (Fin.snoc x (basisOddsVec o j)) / Ψ t x) :=
      le_max_left 0 _
    split_ifs with hS
    · exact add_nonneg hraw (div_nonneg (sub_nonneg.mpr hS) (Nat.cast_nonneg K))
    · exact div_nonneg hraw (by linarith)
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    change (∑ i : Fin K, (⇑(Finsupp.equivFunOnFinite.symm _) : Fin K → ℝ) i) = 1
    rw [Finsupp.coe_equivFunOnFinite_symm]
    dsimp only
    set raw : Fin K → ℝ := fun k ↦
      max 0 ((1 / o k) * Ψ (t + 1) (Fin.snoc x (basisOddsVec o k)) / Ψ t x)
    set S := ∑ k : Fin K, raw k
    split_ifs with hS
    · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
      rw [mul_div_cancel₀ _ hK_ne]; linarith
    · rw [← Finset.sum_div]; exact div_self (by linarith)

theorem wealthToBetting_def {K : ℕ} [NeZero K] (o : Fin K → ℝ)
    (Ψ : (t : ℕ) → (Fin t → Fin K → ℝ) → ℝ) (t : ℕ) (x : Fin t → Fin K → ℝ) (j : Fin K) :
    (wealthToBetting o Ψ t x).weights j =
      let raw := fun k : Fin K ↦
        max 0 ((1 / o k) * Ψ (t + 1) (Fin.snoc x (basisOddsVec o k)) / Ψ t x)
      let S := ∑ k : Fin K, raw k
      if S ≤ 1 then raw j + (1 - S) / (K : ℝ) else raw j / S :=
  congrFun (Finsupp.coe_equivFunOnFinite_symm _) j

@[simp, grind =]
theorem wealthToBetting_weights_apply {K : ℕ} [NeZero K] (o : Fin K → ℝ)
    (Ψ : (t : ℕ) → (Fin t → Fin K → ℝ) → ℝ) (t : ℕ) (x : Fin t → Fin K → ℝ) (j : Fin K) :
    (wealthToBetting o Ψ t x).weights j =
      let raw := fun k : Fin K ↦
        max 0 ((1 / o k) * Ψ (t + 1) (Fin.snoc x (basisOddsVec o k)) / Ψ t x)
      let S := ∑ k : Fin K, raw k
      if S ≤ 1 then raw j + (1 - S) / (K : ℝ) else raw j / S :=
  wealthToBetting_def o Ψ t x j

/-- Measurability of `wealthToBetting o Ψ s` whenever every `Ψ t` is measurable. -/
theorem measurable_wealthToBetting {K : ℕ} [NeZero K] (o : Fin K → ℝ)
    {Ψ : (t : ℕ) → (Fin t → Fin K → ℝ) → ℝ} (hΨ : ∀ t, Measurable (Ψ t)) (s : ℕ) :
    Measurable (wealthToBetting o Ψ s) := by
  rw [StdSimplex.measurable_iff_toFun_comp_weights]
  refine Measurable.of_eval fun j ↦ ?_
  simp_rw [wealthToBetting_def]
  have hsnoc (k : Fin K) : Measurable fun x : Fin s → Fin K → ℝ ↦
      (Fin.snoc x (basisOddsVec o k) : Fin (s + 1) → Fin K → ℝ) := by
    refine Measurable.of_eval fun i ↦ ?_
    cases i using Fin.lastCases with
    | last => simp
    | cast r => simpa using measurable_pi_apply r
  let raw : (Fin s → Fin K → ℝ) → Fin K → ℝ := fun x k ↦
    max 0 ((1 / o k) * Ψ (s + 1) (Fin.snoc x (basisOddsVec o k)) / Ψ s x)
  have hraw (k : Fin K) : Measurable fun x : Fin s → Fin K → ℝ ↦ raw x k :=
    measurable_const.max ((measurable_const.mul ((hΨ (s + 1)).comp (hsnoc k))).div (hΨ s))
  have hS : Measurable fun x : Fin s → Fin K → ℝ ↦ ∑ k : Fin K, raw x k :=
    Finset.measurable_sum Finset.univ fun k _ ↦ hraw k
  exact Measurable.ite (measurableSet_le hS measurable_const)
    ((hraw j).add ((measurable_const.sub hS).div_const (K : ℝ))) ((hraw j).div hS)

/-- Lower bound on the weights of `wealthToBetting` whenever `0 < Ψ t x` and the basis-odds step
consistency inequality holds at `(t, x)`. -/
theorem le_wealthToBetting_weights {K : ℕ} [NeZero K] {o : Fin K → ℝ}
    (ho_pos : ∀ k, 0 < o k) {Ψ : (t : ℕ) → (Fin t → Fin K → ℝ) → ℝ}
    {t : ℕ} {x : Fin t → Fin K → ℝ} (hΨ_pos : 0 < Ψ t x)
    (hΨ_succ_nn : ∀ k, 0 ≤ Ψ (t + 1) (Fin.snoc x (basisOddsVec o k)))
    (hA1_x : ∑ k : Fin K, (1 / o k) * Ψ (t + 1) (Fin.snoc x (basisOddsVec o k)) ≤ Ψ t x)
    (j : Fin K) :
    (1 / o j) * Ψ (t + 1) (Fin.snoc x (basisOddsVec o j)) / Ψ t x ≤
      (wealthToBetting o Ψ t x).weights j := by
  rw [wealthToBetting_def]
  dsimp only
  have hraw_eq (k : Fin K) :
      max 0 ((1 / o k) * Ψ (t + 1) (Fin.snoc x (basisOddsVec o k)) / Ψ t x) =
        (1 / o k) * Ψ (t + 1) (Fin.snoc x (basisOddsVec o k)) / Ψ t x :=
    max_eq_right (div_nonneg (mul_nonneg (one_div_nonneg.mpr (ho_pos k).le) (hΨ_succ_nn k))
      hΨ_pos.le)
  have hS_le : (∑ k : Fin K,
      max 0 ((1 / o k) * Ψ (t + 1) (Fin.snoc x (basisOddsVec o k)) / Ψ t x)) ≤ 1 := by
    simp_rw [hraw_eq, ← Finset.sum_div]; exact (div_le_one hΨ_pos).mpr hA1_x
  split_ifs
  · rw [hraw_eq j]
    exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hS_le) (Nat.cast_nonneg K))

/-- Explicit cumulative wealth lower bound achieved by `wealthToBetting o Ψ` under initial
normalization `Ψ 0 Fin.elim0 ≤ 1`, basis-odds step consistency, and coordinatewise convexity. -/
theorem gamblingWealth_wealthToBetting_ge {K : ℕ} [NeZero K]
    {M : Set (Fin K → ℝ)} (hM_nonneg : ∀ v ∈ M, ∀ j, 0 ≤ v j)
    {o : Fin K → ℝ} (ho_pos : ∀ j, 0 < o j) (ho_mem : ∀ j, basisOddsVec o j ∈ M)
    {Ψ : (t : ℕ) → (Fin t → Fin K → ℝ) → ℝ}
    (hΨ_nonneg : ∀ t (x : Fin t → Fin K → ℝ), (∀ i, x i ∈ M) → 0 ≤ Ψ t x)
    (hΨ_init : Ψ 0 Fin.elim0 ≤ 1)
    (hA1 : ∀ t (x : Fin t → Fin K → ℝ), (∀ i, x i ∈ M) →
      ∑ j : Fin K, (1 / o j) * Ψ (t + 1) (Fin.snoc x (basisOddsVec o j)) ≤ Ψ t x)
    (hA2 : ∀ t (x : Fin (t + 1) → Fin K → ℝ), (∀ i, x i ∈ M) →
      Ψ (t + 1) x ≤ ∑ j : Fin K,
        (x (Fin.last t) j / o j) * Ψ (t + 1) (Fin.snoc (Fin.init x) (basisOddsVec o j)))
    {w₀ : ℝ} (hw₀ : 0 ≤ w₀) :
    ∀ t (x : Fin t → Fin K → ℝ), (∀ i, x i ∈ M) →
      w₀ * Ψ t x ≤ gamblingWealth (wealthToBetting o Ψ) w₀ t x := by
  suffices h1 : ∀ t (x : Fin t → Fin K → ℝ), (∀ i, x i ∈ M) →
      Ψ t x ≤ gamblingWealth (wealthToBetting o Ψ) 1 t x by
    intro t x hx; rw [gamblingWealth_eq_mul_one]; exact mul_le_mul_of_nonneg_left (h1 t x hx) hw₀
  intro t; induction t with
  | zero => intro x _; rw [Subsingleton.elim x Fin.elim0, gamblingWealth_zero]; exact hΨ_init
  | succ t ih =>
    intro x hx
    let x₀ : Fin t → Fin K → ℝ := Fin.init x
    let v : Fin K → ℝ := x (Fin.last t)
    have hx₀ : ∀ i, x₀ i ∈ M := fun i ↦ hx i.castSucc
    have hv_mem : v ∈ M := hx (Fin.last t)
    have hsnoc_mem (j : Fin K) :
        ∀ i, (Fin.snoc x₀ (basisOddsVec o j) : Fin (t + 1) → Fin K → ℝ) i ∈ M := fun i ↦ by
      cases i using Fin.lastCases with
      | last => simpa using ho_mem j
      | cast r => simpa using hx₀ r
    by_cases hpos : 0 < Ψ t x₀
    · have hbet (j : Fin K) := le_wealthToBetting_weights ho_pos hpos
        (fun k ↦ hΨ_nonneg (t + 1) _ (hsnoc_mem k)) (hA1 t x₀ hx₀) j
      have hsum_le :
          (∑ j : Fin K, (v j / o j) * Ψ (t + 1) (Fin.snoc x₀ (basisOddsVec o j))) ≤
            Ψ t x₀ * ∑ j : Fin K, (wealthToBetting o Ψ t x₀).weights j * v j := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hmul := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hbet j) (hM_nonneg v hv_mem j)) hpos.le
        have hlhs : Ψ t x₀ *
            ((1 / o j) * Ψ (t + 1) (Fin.snoc x₀ (basisOddsVec o j)) / Ψ t x₀ * v j) =
            (v j / o j) * Ψ (t + 1) (Fin.snoc x₀ (basisOddsVec o j)) := by
          field_simp [hpos.ne', (ho_pos j).ne']
        linarith
      have hgain_nn : 0 ≤ ∑ j : Fin K, (wealthToBetting o Ψ t x₀).weights j * v j :=
        Finset.sum_nonneg fun j _ ↦
          mul_nonneg ((wealthToBetting o Ψ t x₀).weights_nonneg j) (hM_nonneg v hv_mem j)
      calc Ψ (t + 1) x
          ≤ ∑ j : Fin K, (v j / o j) * Ψ (t + 1) (Fin.snoc x₀ (basisOddsVec o j)) := hA2 t x hx
        _ ≤ Ψ t x₀ * ∑ j : Fin K, (wealthToBetting o Ψ t x₀).weights j * v j := hsum_le
        _ ≤ gamblingWealth (wealthToBetting o Ψ) 1 t x₀ *
              ∑ j : Fin K, (wealthToBetting o Ψ t x₀).weights j * v j :=
            mul_le_mul_of_nonneg_right (ih x₀ hx₀) hgain_nn
        _ = gamblingWealth (wealthToBetting o Ψ) 1 (t + 1) x :=
            (gamblingWealth_succ_init_last (wealthToBetting o Ψ) 1 t x).symm
    · have hΨ0 : Ψ t x₀ = 0 := le_antisymm (not_lt.mp hpos) (hΨ_nonneg t x₀ hx₀)
      have hA1_0 := hΨ0 ▸ hA1 t x₀ hx₀
      have hterm_nn (j : Fin K) :
          0 ≤ (1 / o j) * Ψ (t + 1) (Fin.snoc x₀ (basisOddsVec o j)) :=
        mul_nonneg (one_div_nonneg.mpr (ho_pos j).le) (hΨ_nonneg (t + 1) _ (hsnoc_mem j))
      have hall_zero (j : Fin K) : Ψ (t + 1) (Fin.snoc x₀ (basisOddsVec o j)) = 0 := by
        have hsum_zero := le_antisymm hA1_0 (Finset.sum_nonneg fun k _ ↦ hterm_nn k)
        have hj0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hterm_nn k)).mp hsum_zero j
          (Finset.mem_univ j)
        exact (mul_eq_zero.mp hj0).resolve_left (one_div_ne_zero (ho_pos j).ne')
      exact (show Ψ (t + 1) x ≤ 0 by simpa [x₀, hall_zero] using hA2 t x hx).trans
        (gamblingWealth_nonneg (wealthToBetting o Ψ) zero_le_one fun i j ↦ hM_nonneg (x i) (hx i) j)

/-- **Achievable wealth characterization (forward direction)**: for `1 ≤ K`, a nonnegative market
set `M` containing the scaled basis vectors `basisOddsVec o j` (`o j > 0`), and a nonnegative
potential family `Ψ` satisfying initial normalization `Ψ 0 Fin.elim0 ≤ 1`, basis-odds step
consistency, and coordinatewise convexity, there exists a causal betting strategy `b` guaranteeing
`w₀ * Ψ t x ≤ gamblingWealth b w₀ t x` on `M^t`. -/
theorem exists_causalStrategy_wealth_ge {K : ℕ} (hK : 1 ≤ K)
    {M : Set (Fin K → ℝ)} (hM_nonneg : ∀ v ∈ M, ∀ j, 0 ≤ v j)
    {o : Fin K → ℝ} (ho_pos : ∀ j, 0 < o j) (ho_mem : ∀ j, basisOddsVec o j ∈ M)
    {Ψ : (t : ℕ) → (Fin t → Fin K → ℝ) → ℝ}
    (hΨ_nonneg : ∀ t (x : Fin t → Fin K → ℝ), (∀ i, x i ∈ M) → 0 ≤ Ψ t x)
    (hΨ_init : Ψ 0 Fin.elim0 ≤ 1)
    (hA1 : ∀ t (x : Fin t → Fin K → ℝ), (∀ i, x i ∈ M) →
      ∑ j : Fin K, (1 / o j) * Ψ (t + 1) (Fin.snoc x (basisOddsVec o j)) ≤ Ψ t x)
    (hA2 : ∀ t (x : Fin (t + 1) → Fin K → ℝ), (∀ i, x i ∈ M) →
      Ψ (t + 1) x ≤ ∑ j : Fin K,
        (x (Fin.last t) j / o j) * Ψ (t + 1) (Fin.snoc (Fin.init x) (basisOddsVec o j)))
    {w₀ : ℝ} (hw₀ : 0 ≤ w₀) :
    ∃ b : (s : ℕ) → (Fin s → Fin K → ℝ) → StdSimplex ℝ (Fin K),
      ∀ t (x : Fin t → Fin K → ℝ), (∀ i, x i ∈ M) →
        w₀ * Ψ t x ≤ gamblingWealth b w₀ t x := by
  have : NeZero K := ⟨by omega⟩
  exact ⟨wealthToBetting o Ψ,
    gamblingWealth_wealthToBetting_ge hM_nonneg ho_pos ho_mem hΨ_nonneg hΨ_init hA1 hA2 hw₀⟩

/-- Measurable forward direction of the achievable wealth characterization: when each `Ψ t` is
measurable, the causal strategy `b` can be chosen with `∀ s, Measurable (b s)`. -/
theorem exists_measurable_causalStrategy_wealth_ge {K : ℕ} (hK : 1 ≤ K)
    {M : Set (Fin K → ℝ)} (hM_nonneg : ∀ v ∈ M, ∀ j, 0 ≤ v j)
    {o : Fin K → ℝ} (ho_pos : ∀ j, 0 < o j) (ho_mem : ∀ j, basisOddsVec o j ∈ M)
    {Ψ : (t : ℕ) → (Fin t → Fin K → ℝ) → ℝ} (hΨ_meas : ∀ t, Measurable (Ψ t))
    (hΨ_nonneg : ∀ t (x : Fin t → Fin K → ℝ), (∀ i, x i ∈ M) → 0 ≤ Ψ t x)
    (hΨ_init : Ψ 0 Fin.elim0 ≤ 1)
    (hA1 : ∀ t (x : Fin t → Fin K → ℝ), (∀ i, x i ∈ M) →
      ∑ j : Fin K, (1 / o j) * Ψ (t + 1) (Fin.snoc x (basisOddsVec o j)) ≤ Ψ t x)
    (hA2 : ∀ t (x : Fin (t + 1) → Fin K → ℝ), (∀ i, x i ∈ M) →
      Ψ (t + 1) x ≤ ∑ j : Fin K,
        (x (Fin.last t) j / o j) * Ψ (t + 1) (Fin.snoc (Fin.init x) (basisOddsVec o j)))
    {w₀ : ℝ} (hw₀ : 0 ≤ w₀) :
    ∃ b : (s : ℕ) → (Fin s → Fin K → ℝ) → StdSimplex ℝ (Fin K),
      (∀ s, Measurable (b s)) ∧
        ∀ t (x : Fin t → Fin K → ℝ), (∀ i, x i ∈ M) →
          w₀ * Ψ t x ≤ gamblingWealth b w₀ t x := by
  have : NeZero K := ⟨by omega⟩
  exact ⟨wealthToBetting o Ψ, measurable_wealthToBetting o hΨ_meas,
    gamblingWealth_wealthToBetting_ge hM_nonneg ho_pos ho_mem hΨ_nonneg hΨ_init hA1 hA2 hw₀⟩

/-- **Achievable wealth characterization (converse direction)**: if `0 < w₀`, `o j > 0`,
`basisOddsVec o j ∈ M` for all `j`, and `gamblingWealth b w₀ t x = w₀ * Ψ t x` on `M^t`, then
`Ψ 0 Fin.elim0 = 1` and both basis-odds step consistency and coordinatewise convexity hold with
equality on `M`. -/
theorem achievable_wealth_eq_init_and_consistency_and_convexity {K : ℕ}
    {M : Set (Fin K → ℝ)} {o : Fin K → ℝ} (ho_pos : ∀ j, 0 < o j)
    (ho_mem : ∀ j, basisOddsVec o j ∈ M)
    {b : (s : ℕ) → (Fin s → Fin K → ℝ) → StdSimplex ℝ (Fin K)}
    {w₀ : ℝ} (hw₀ : 0 < w₀) {Ψ : (t : ℕ) → (Fin t → Fin K → ℝ) → ℝ}
    (h_eq : ∀ t (x : Fin t → Fin K → ℝ), (∀ i, x i ∈ M) →
      gamblingWealth b w₀ t x = w₀ * Ψ t x) :
    Ψ 0 Fin.elim0 = 1 ∧
      (∀ t (x : Fin t → Fin K → ℝ), (∀ i, x i ∈ M) →
        ∑ j : Fin K, (1 / o j) * Ψ (t + 1) (Fin.snoc x (basisOddsVec o j)) = Ψ t x) ∧
      (∀ t (x : Fin (t + 1) → Fin K → ℝ), (∀ i, x i ∈ M) →
        ∑ j : Fin K,
          (x (Fin.last t) j / o j) * Ψ (t + 1) (Fin.snoc (Fin.init x) (basisOddsVec o j)) =
          Ψ (t + 1) x) := by
  have hΨ_one : ∀ t (x : Fin t → Fin K → ℝ), (∀ i, x i ∈ M) →
      Ψ t x = gamblingWealth b 1 t x := fun t x hx ↦ by
    have h := h_eq t x hx
    rw [gamblingWealth_eq_mul_one] at h
    exact (mul_left_cancel₀ hw₀.ne' h).symm
  have hsnoc_step : ∀ t (x : Fin t → Fin K → ℝ), (∀ i, x i ∈ M) → ∀ j : Fin K,
      (1 / o j) * Ψ (t + 1) (Fin.snoc x (basisOddsVec o j)) = Ψ t x * (b t x).weights j := by
    intro t x hx j
    have hmem : ∀ i, (Fin.snoc x (basisOddsVec o j) : Fin (t + 1) → Fin K → ℝ) i ∈ M := fun i ↦ by
      cases i using Fin.lastCases with
      | last => simpa using ho_mem j
      | cast r => simpa using hx r
    rw [hΨ_one (t + 1) _ hmem, gamblingWealth_snoc, ← hΨ_one t x hx]
    have hsum : (∑ k : Fin K, (b t x).weights k * basisOddsVec o j k) =
        (b t x).weights j * o j := by
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
        (fun hj ↦ absurd (Finset.mem_univ j) hj), basisOddsVec_self]
    rw [hsum]; field_simp [(ho_pos j).ne']
  refine ⟨by rw [hΨ_one 0 Fin.elim0 (fun i ↦ Fin.elim0 i), gamblingWealth_zero], fun t x hx ↦ ?_,
    fun t x hx ↦ ?_⟩
  · simp_rw [hsnoc_step t x hx, ← Finset.mul_sum]; rw [(b t x).total_of_fintype, mul_one]
  · have hx₀ : ∀ i, Fin.init x i ∈ M := fun i ↦ hx i.castSucc
    have hterm (j : Fin K) :
        (x (Fin.last t) j / o j) * Ψ (t + 1) (Fin.snoc (Fin.init x) (basisOddsVec o j)) =
          Ψ t (Fin.init x) * ((b t (Fin.init x)).weights j * x (Fin.last t) j) := by
      rw [div_eq_mul_one_div, mul_assoc, hsnoc_step t (Fin.init x) hx₀ j]; ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, hΨ_one t (Fin.init x) hx₀, ← gamblingWealth_succ_init_last b 1 t x,
      ← hΨ_one (t + 1) x hx]

/-- Necessity of the initial normalization `Ψ 0 Fin.elim0 ≤ 1` in the forward achievable-wealth
characterization: on `K = 2`, `o = ![2, 2]`, `M = {![2, 0], ![0, 2]}`, `w₀ = 1`, the constant
potential `Ψ := 2` is nonnegative and satisfies basis-odds step consistency and coordinatewise
convexity with equality on `M`, yet no causal betting strategy achieves
`w₀ * Ψ t x ≤ gamblingWealth b w₀ t x` even for `t ≥ 1`. -/
theorem not_exists_causalStrategy_wealth_ge_without_init_le_one :
    let o : Fin 2 → ℝ := ![2, 2]
    let M : Set (Fin 2 → ℝ) := {![2, 0], ![0, 2]}
    let w₀ : ℝ := 1
    let Ψ : (t : ℕ) → (Fin t → Fin 2 → ℝ) → ℝ := fun _ _ ↦ 2
    2 ≤ 2 ∧ (∀ v ∈ M, ∀ j : Fin 2, 0 ≤ v j) ∧ (∀ j : Fin 2, 0 < o j) ∧
      (∀ j : Fin 2, basisOddsVec o j ∈ M) ∧
      (∀ t (x : Fin t → Fin 2 → ℝ), (∀ i, x i ∈ M) → 0 ≤ Ψ t x) ∧
      (∀ t (x : Fin t → Fin 2 → ℝ), (∀ i, x i ∈ M) →
        ∑ j : Fin 2, (1 / o j) * Ψ (t + 1) (Fin.snoc x (basisOddsVec o j)) = Ψ t x) ∧
      (∀ t (x : Fin (t + 1) → Fin 2 → ℝ), (∀ i, x i ∈ M) → ∑ j : Fin 2,
        (x (Fin.last t) j / o j) * Ψ (t + 1) (Fin.snoc (Fin.init x) (basisOddsVec o j)) =
          Ψ (t + 1) x) ∧ 0 < w₀ ∧
      (¬ ∃ b : (s : ℕ) → (Fin s → Fin 2 → ℝ) → StdSimplex ℝ (Fin 2),
        ∀ t ≥ 1, ∀ (x : Fin t → Fin 2 → ℝ), (∀ i, x i ∈ M) →
          w₀ * Ψ t x ≤ gamblingWealth b w₀ t x) ∧
      (¬ ∃ b : (s : ℕ) → (Fin s → Fin 2 → ℝ) → StdSimplex ℝ (Fin 2),
        ∀ t (x : Fin t → Fin 2 → ℝ), (∀ i, x i ∈ M) →
          w₀ * Ψ t x ≤ gamblingWealth b w₀ t x) := by
  intro o M w₀ Ψ
  have hv_nn : ∀ v ∈ M, ∀ j : Fin 2, 0 ≤ v j := fun v hv j ↦ by
    rcases hv with rfl | rfl <;> fin_cases j <;> norm_num
  have ho_mem : ∀ j : Fin 2, basisOddsVec o j ∈ M := fun j ↦ by
    fin_cases j
    · exact Or.inl (by ext k; fin_cases k <;> simp [o])
    · exact Or.inr (by ext k; fin_cases k <;> simp [o])
  have hA2 : ∀ t (x : Fin (t + 1) → Fin 2 → ℝ), (∀ i, x i ∈ M) → ∑ j : Fin 2,
      (x (Fin.last t) j / o j) * Ψ (t + 1) (Fin.snoc (Fin.init x) (basisOddsVec o j)) =
        Ψ (t + 1) x := fun t x hx ↦ by
    rcases Set.mem_insert_iff.mp (hx (Fin.last t)) with hlast | hlast
    · simp [Fin.sum_univ_two, hlast, o, Ψ]
    · simp [Fin.sum_univ_two, Set.mem_singleton_iff.mp hlast, o, Ψ]
  have hno_ge1 : ¬ ∃ b : (s : ℕ) → (Fin s → Fin 2 → ℝ) → StdSimplex ℝ (Fin 2),
      ∀ t ≥ 1, ∀ (x : Fin t → Fin 2 → ℝ), (∀ i, x i ∈ M) →
        w₀ * Ψ t x ≤ gamblingWealth b w₀ t x := by
    rintro ⟨b, hb⟩
    have h0 := hb 1 le_rfl (Fin.snoc Fin.elim0 ![2, 0]) fun i ↦ by fin_cases i; exact Or.inl rfl
    have h1 := hb 1 le_rfl (Fin.snoc Fin.elim0 ![0, 2]) fun i ↦ by fin_cases i; exact Or.inr rfl
    simp only [gamblingWealth_snoc, gamblingWealth_zero, Fin.sum_univ_two, w₀, Ψ,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    linarith [(b 0 Fin.elim0).total_fin_two]
  exact ⟨le_rfl, hv_nn, fun j ↦ by fin_cases j <;> norm_num [o], ho_mem,
    fun _ _ _ ↦ by norm_num [Ψ], fun _ _ _ ↦ by simp [Fin.sum_univ_two, o, Ψ]; norm_num,
    hA2, by norm_num [w₀], hno_ge1, fun ⟨b, hb⟩ ↦ hno_ge1 ⟨b, fun t _ x hx ↦ hb t x hx⟩⟩

section Mixture

variable {Θ : Type*} [MeasurableSpace Θ] (π : Measure Θ)

/-- Mixture cumulative wealth `∫ θ, gamblingWealth (b θ) w₀ t x ∂π` obtained by averaging a
parameterized family of causal betting strategies against a prior measure `π`. -/
noncomputable def mixtureGamblingWealth {K : ℕ}
    (b : Θ → (s : ℕ) → (Fin s → Fin K → ℝ) → StdSimplex ℝ (Fin K))
    (w₀ : ℝ) (t : ℕ) (x : Fin t → Fin K → ℝ) : ℝ :=
  ∫ θ, gamblingWealth (b θ) w₀ t x ∂π

theorem mixtureGamblingWealth_def {K : ℕ}
    (b : Θ → (s : ℕ) → (Fin s → Fin K → ℝ) → StdSimplex ℝ (Fin K))
    (w₀ : ℝ) (t : ℕ) (x : Fin t → Fin K → ℝ) :
    mixtureGamblingWealth π b w₀ t x = ∫ θ, gamblingWealth (b θ) w₀ t x ∂π := by rfl

@[simp, grind =]
theorem mixtureGamblingWealth_zero [IsProbabilityMeasure π] {K : ℕ}
    (b : Θ → (s : ℕ) → (Fin s → Fin K → ℝ) → StdSimplex ℝ (Fin K)) (w₀ : ℝ)
    (x : Fin 0 → Fin K → ℝ) : mixtureGamblingWealth π b w₀ 0 x = w₀ := by
  simp [mixtureGamblingWealth]

/-- Parameter integrability of `θ ↦ gamblingWealth (b θ) w₀ t x` on any finite measure space `π`
whenever `θ ↦ b θ s y` is measurable for each `(s, y)`. -/
theorem integrable_gamblingWealth_param [IsFiniteMeasure π] {K : ℕ}
    {b : Θ → (s : ℕ) → (Fin s → Fin K → ℝ) → StdSimplex ℝ (Fin K)}
    (hb_meas : ∀ s y, Measurable fun θ ↦ b θ s y) (w₀ : ℝ) (t : ℕ) (x : Fin t → Fin K → ℝ) :
    Integrable (fun θ ↦ gamblingWealth (b θ) w₀ t x) π := by
  have hf_meas : Measurable fun θ ↦ gamblingWealth (b θ) w₀ t x := by
    simp_rw [gamblingWealth_def]
    exact measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ ↦
      Finset.measurable_sum Finset.univ fun j _ ↦ ((measurable_pi_apply j).comp
        (StdSimplex.measurable_toFun_comp_weights.comp (hb_meas i.val _))).mul measurable_const)
  refine Integrable.of_bound hf_meas.aestronglyMeasurable
    (|w₀| * ∏ i : Fin t, ∑ j : Fin K, |x i j|) (Filter.Eventually.of_forall fun θ ↦ ?_)
  rw [Real.norm_eq_abs, gamblingWealth_def, abs_mul, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_)
    (abs_nonneg w₀)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg ((b θ _ _).weights_nonneg j)]
  exact mul_le_of_le_one_left (abs_nonneg _) ((b θ _ _).weights_apply_le_one j)

/-- Joint measurability of `(θ, x) ↦ b θ s x` implies measurability of
`x ↦ mixtureGamblingWealth π b w₀ t x` for any `SFinite` measure `π`. -/
theorem measurable_mixtureGamblingWealth [SFinite π] {K : ℕ}
    {b : Θ → (s : ℕ) → (Fin s → Fin K → ℝ) → StdSimplex ℝ (Fin K)}
    (hb_meas : ∀ s, Measurable (Function.uncurry fun θ x ↦ b θ s x)) (w₀ : ℝ) (t : ℕ) :
    Measurable (mixtureGamblingWealth π b w₀ t) := by
  have hjoint : Measurable (Function.uncurry fun θ (x : Fin t → Fin K → ℝ) ↦
      gamblingWealth (b θ) w₀ t x) := by
    have hjoint_eq : Function.uncurry (fun θ (x : Fin t → Fin K → ℝ) ↦
        gamblingWealth (b θ) w₀ t x) =
        fun p : Θ × (Fin t → Fin K → ℝ) ↦ w₀ * ∏ i : Fin t, ∑ j : Fin K,
          (b p.1 i.val (fun r : Fin i.val ↦ p.2 ⟨r.val, r.isLt.trans i.isLt⟩)).weights j *
            p.2 i j := by
      ext ⟨θ, x⟩; exact gamblingWealth_def (b θ) w₀ t x
    rw [hjoint_eq]
    refine measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ ↦ ?_)
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    have hpre : Measurable fun p : Θ × (Fin t → Fin K → ℝ) ↦
        (p.1, fun r : Fin i.val ↦ p.2 ⟨r.val, r.isLt.trans i.isLt⟩) :=
      measurable_fst.prodMk (Measurable.of_eval fun _ ↦
        (measurable_pi_apply _).comp measurable_snd)
    have hbj : Measurable fun p : Θ × (Fin t → Fin K → ℝ) ↦
        (b p.1 i.val (fun r : Fin i.val ↦ p.2 ⟨r.val, r.isLt.trans i.isLt⟩)).weights j :=
      (measurable_pi_apply j).comp
        (StdSimplex.measurable_toFun_comp_weights.comp ((hb_meas i.val).comp hpre))
    exact hbj.mul ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd))
  exact (hjoint.stronglyMeasurable.integral_prod_left (μ := π)).measurable

private lemma mixture_wealth_ge_lemma [IsProbabilityMeasure π] {K : ℕ} [NeZero K]
    {M : Set (Fin K → ℝ)} (hM_nonneg : ∀ v ∈ M, ∀ j, 0 ≤ v j)
    {o : Fin K → ℝ} (ho_pos : ∀ j, 0 < o j) (ho_mem : ∀ j, basisOddsVec o j ∈ M)
    {b : Θ → (s : ℕ) → (Fin s → Fin K → ℝ) → StdSimplex ℝ (Fin K)}
    (hb_meas : ∀ s y, Measurable fun θ ↦ b θ s y)
    {Ψ : Θ → (t : ℕ) → (Fin t → Fin K → ℝ) → ℝ} {w₀ : ℝ} (hw₀ : 0 ≤ w₀)
    (hΨ_le : ∀ θ t (x : Fin t → Fin K → ℝ), (∀ i, x i ∈ M) →
      w₀ * Ψ θ t x ≤ gamblingWealth (b θ) w₀ t x) :
    ∀ t (x : Fin t → Fin K → ℝ), (∀ i, x i ∈ M) → w₀ * (∫ θ, Ψ θ t x ∂π) ≤
      gamblingWealth (wealthToBetting o (mixtureGamblingWealth π b 1)) w₀ t x := by
  let Φ : (t : ℕ) → (Fin t → Fin K → ℝ) → ℝ := mixtureGamblingWealth π b 1
  have hconv (θ : Θ) := achievable_wealth_eq_init_and_consistency_and_convexity ho_pos ho_mem
    zero_lt_one (b := b θ) (Ψ := gamblingWealth (b θ) 1) (fun _ _ _ ↦ (one_mul _).symm)
  have hΦ_nn : ∀ t (x : Fin t → Fin K → ℝ), (∀ i, x i ∈ M) → 0 ≤ Φ t x := fun t x hx ↦
    integral_nonneg fun θ ↦
      gamblingWealth_nonneg (b θ) zero_le_one fun i j ↦ hM_nonneg (x i) (hx i) j
  have hlin {t : ℕ} (c : Fin K → ℝ) (y : Fin t → Fin K → ℝ) :
      (∑ j : Fin K, c j * Φ (t + 1) (Fin.snoc y (basisOddsVec o j))) =
        ∫ θ, ∑ j : Fin K, c j *
          gamblingWealth (b θ) 1 (t + 1) (Fin.snoc y (basisOddsVec o j)) ∂π := by
    rw [integral_finsetSum Finset.univ fun j _ ↦
      (integrable_gamblingWealth_param π hb_meas 1 (t + 1) _).const_mul (c j)]
    exact Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm
  have hΦ_A1 : ∀ t (x : Fin t → Fin K → ℝ), (∀ i, x i ∈ M) →
      ∑ j : Fin K, (1 / o j) * Φ (t + 1) (Fin.snoc x (basisOddsVec o j)) ≤ Φ t x := fun t x hx ↦ by
    rw [hlin (fun j ↦ 1 / o j) x]
    exact (integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ (hconv θ).2.1 t x hx)).le
  have hΦ_A2 : ∀ t (x : Fin (t + 1) → Fin K → ℝ), (∀ i, x i ∈ M) →
      Φ (t + 1) x ≤ ∑ j : Fin K,
        (x (Fin.last t) j / o j) * Φ (t + 1) (Fin.snoc (Fin.init x) (basisOddsVec o j)) :=
    fun t x hx ↦ by
      rw [hlin (fun j ↦ x (Fin.last t) j / o j) (Fin.init x)]
      exact (integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ (hconv θ).2.2 t x hx)).symm.le
  have hdom := gamblingWealth_wealthToBetting_ge hM_nonneg ho_pos ho_mem hΦ_nn
    (mixtureGamblingWealth_zero π b 1 Fin.elim0).le hΦ_A1 hΦ_A2 hw₀
  intro t x hx
  by_cases hInt : Integrable (fun θ ↦ Ψ θ t x) π
  · calc w₀ * ∫ θ, Ψ θ t x ∂π
        = ∫ θ, w₀ * Ψ θ t x ∂π := (integral_const_mul w₀ _).symm
      _ ≤ ∫ θ, gamblingWealth (b θ) w₀ t x ∂π :=
          integral_mono (hInt.const_mul w₀) (integrable_gamblingWealth_param π hb_meas w₀ t x)
            fun θ ↦ hΨ_le θ t x hx
      _ = w₀ * Φ t x := by
          simp only [Φ, mixtureGamblingWealth_def, gamblingWealth_eq_mul_one _ w₀,
            integral_const_mul]
      _ ≤ gamblingWealth (wealthToBetting o Φ) w₀ t x := hdom t x hx
  · rw [integral_undef hInt, mul_zero]
    exact gamblingWealth_nonneg (wealthToBetting o Φ) hw₀ fun i j ↦ hM_nonneg (x i) (hx i) j

/-- **Mixture wealth achievability**: for any probability measure `π` on parameter space `Θ`,
parameterized causal strategies `b θ` measurable in `θ`, and arbitrary lower-bound functions `Ψ θ`
satisfying `w₀ * Ψ θ t x ≤ gamblingWealth (b θ) w₀ t x` on `M^t` (requiring no measurability or
integrability hypothesis on `Ψ`), there exists a single causal betting strategy `b_mix`
guaranteeing `w₀ * (∫ θ, Ψ θ t x ∂π) ≤ gamblingWealth b_mix w₀ t x` on `M^t`. -/
theorem exists_causalStrategy_wealth_ge_mixture [IsProbabilityMeasure π] {K : ℕ} (hK : 1 ≤ K)
    {M : Set (Fin K → ℝ)} (hM_nonneg : ∀ v ∈ M, ∀ j, 0 ≤ v j)
    {o : Fin K → ℝ} (ho_pos : ∀ j, 0 < o j) (ho_mem : ∀ j, basisOddsVec o j ∈ M)
    {b : Θ → (s : ℕ) → (Fin s → Fin K → ℝ) → StdSimplex ℝ (Fin K)}
    (hb_meas : ∀ s x, Measurable fun θ ↦ b θ s x)
    {Ψ : Θ → (t : ℕ) → (Fin t → Fin K → ℝ) → ℝ} {w₀ : ℝ} (hw₀ : 0 ≤ w₀)
    (hΨ_le : ∀ θ t (x : Fin t → Fin K → ℝ), (∀ i, x i ∈ M) →
      w₀ * Ψ θ t x ≤ gamblingWealth (b θ) w₀ t x) :
    ∃ b_mix : (s : ℕ) → (Fin s → Fin K → ℝ) → StdSimplex ℝ (Fin K),
      ∀ t (x : Fin t → Fin K → ℝ), (∀ i, x i ∈ M) →
        w₀ * (∫ θ, Ψ θ t x ∂π) ≤ gamblingWealth b_mix w₀ t x := by
  have : NeZero K := ⟨by omega⟩
  exact ⟨wealthToBetting o (mixtureGamblingWealth π b 1),
    mixture_wealth_ge_lemma π hM_nonneg ho_pos ho_mem hb_meas hw₀ hΨ_le⟩

/-- Jointly measurable mixture wealth achievability: when `(θ, x) ↦ b θ s x` is jointly measurable
for every `s`, the mixture strategy `b_mix` also satisfies `∀ s, Measurable (b_mix s)`. -/
theorem exists_measurable_causalStrategy_wealth_ge_mixture [IsProbabilityMeasure π] {K : ℕ}
    (hK : 1 ≤ K) {M : Set (Fin K → ℝ)} (hM_nonneg : ∀ v ∈ M, ∀ j, 0 ≤ v j)
    {o : Fin K → ℝ} (ho_pos : ∀ j, 0 < o j) (ho_mem : ∀ j, basisOddsVec o j ∈ M)
    {b : Θ → (s : ℕ) → (Fin s → Fin K → ℝ) → StdSimplex ℝ (Fin K)}
    (hb_meas : ∀ s, Measurable (Function.uncurry fun θ x ↦ b θ s x))
    {Ψ : Θ → (t : ℕ) → (Fin t → Fin K → ℝ) → ℝ} {w₀ : ℝ} (hw₀ : 0 ≤ w₀)
    (hΨ_le : ∀ θ t (x : Fin t → Fin K → ℝ), (∀ i, x i ∈ M) →
      w₀ * Ψ θ t x ≤ gamblingWealth (b θ) w₀ t x) :
    ∃ b_mix : (s : ℕ) → (Fin s → Fin K → ℝ) → StdSimplex ℝ (Fin K),
      (∀ s, Measurable (b_mix s)) ∧ ∀ t (x : Fin t → Fin K → ℝ), (∀ i, x i ∈ M) →
        w₀ * (∫ θ, Ψ θ t x ∂π) ≤ gamblingWealth b_mix w₀ t x := by
  have : NeZero K := ⟨by omega⟩
  have hb_pt : ∀ s x, Measurable fun θ ↦ b θ s x := fun s x ↦
    (hb_meas s).comp (measurable_id.prodMk measurable_const)
  exact ⟨wealthToBetting o (mixtureGamblingWealth π b 1),
    measurable_wealthToBetting o (measurable_mixtureGamblingWealth π hb_meas 1),
    mixture_wealth_ge_lemma π hM_nonneg ho_pos ho_mem hb_pt hw₀ hΨ_le⟩

end Mixture

end AchievableWealth

end Papers.arxiv_2207_12382
