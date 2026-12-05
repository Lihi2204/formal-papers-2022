module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Jon Ryu, Alankrita Bhatt, "On Confidence
   Sequences for Bounded Random Processes via Universal Gambling Strategies", arXiv:2207.12382,
   https://arxiv.org/abs/2207.12382, DOI: https://doi.org/10.1109/tit.2024.3448461. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12382.Gambling
public import Papers.arxiv_2207_12382.KTPotential

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Mixture Portfolios, Sequence `k`-Statistics, and Exact Dynamic Programming

This module formalizes sequence `k`-statistics, exact `π`-mixture portfolio wealth, Cover's
odds-free universal-portfolio causal betting strategy, and the discrete `{0, 1}` reduction to the
asymmetric Krichevsky–Trofimov potential under standard Lean axioms:

- **Sequence `k`-statistics and dynamic programming**: `seqKStat`, natural-power representation
  `seqKStat_eq_sum_pow`, `O(t^2)` dynamic-programming recurrences `seqKStat_snoc_zero`,
  `seqKStat_snoc_succ`, and `seqKStat_snoc_last`, moment identities `sum_seqKStat_eq_one` and
  `sum_mul_seqKStat_eq_sum`, and counterexample `not_forall_sum_seqKStat_eq_natCast`.
- **Exact `π`-mixture wealth and Cover's causal strategy**: mixed Beta-type prior moments
  `priorBetaMoment`, strict positivity `priorBetaMoment_pos`, mixture wealth
  `mixturePortfolioWealth`, exact algebraic decomposition `mixturePortfolioWealth_eq_sum`, Cover's
  measurable odds-free simplex strategy `upCausalStrategy`, pathwise telescoping identity
  `gamblingWealth_upCausalStrategy_constBettor`, and `exists_causalStrategy_mixturePortfolioWealth`.
- **Discrete `{0, 1}` reduction**: Kronecker collapse `seqKStat_eq_ite_of_eq_zero_or_one`, single
  summand reduction `sum_priorBetaMoment_mul_seqKStat_of_eq_zero_or_one`, and Jeffreys-prior
  equivalence `mixturePortfolioWealth_betaMeasure_half_eq_asymmetricKTPotential`.

## Main declarations

- `Papers.arxiv_2207_12382.seqKStat`,
  `Papers.arxiv_2207_12382.seqKStat_eq_sum_pow`,
  `Papers.arxiv_2207_12382.seqKStat_snoc_zero`,
  `Papers.arxiv_2207_12382.seqKStat_snoc_succ`,
  `Papers.arxiv_2207_12382.seqKStat_snoc_last`,
  `Papers.arxiv_2207_12382.sum_seqKStat_eq_one`,
  `Papers.arxiv_2207_12382.sum_mul_seqKStat_eq_sum`,
  `Papers.arxiv_2207_12382.not_forall_sum_seqKStat_eq_natCast`
- `Papers.arxiv_2207_12382.priorBetaMoment`,
  `Papers.arxiv_2207_12382.priorBetaMoment_pos`,
  `Papers.arxiv_2207_12382.mixturePortfolioWealth`,
  `Papers.arxiv_2207_12382.constBettorWealth_eq_sum_seqKStat`,
  `Papers.arxiv_2207_12382.mixturePortfolioWealth_eq_sum`,
  `Papers.arxiv_2207_12382.upCausalStrategy`,
  `Papers.arxiv_2207_12382.measurable_upCausalStrategy`,
  `Papers.arxiv_2207_12382.gamblingWealth_upCausalStrategy_constBettor`,
  `Papers.arxiv_2207_12382.exists_causalStrategy_mixturePortfolioWealth`
- `Papers.arxiv_2207_12382.seqKStat_eq_ite_of_eq_zero_or_one`,
  `Papers.arxiv_2207_12382.sum_priorBetaMoment_mul_seqKStat_of_eq_zero_or_one`,
  `Papers.arxiv_2207_12382.mixturePortfolioWealth_betaMeasure_half_eq_asymmetricKTPotential`

## Source correspondence

From `arXiv:2207.12382` (`main_text.tex` and `appendix.tex`):

- `\label{thm:exact_up}`, `\eqref{eq:up_wealth_expression}`, `\eqref{eq:mixture_wealth_individual}`,
  `\eqref{eq:seq_k_statistics}`, `\eqref{eq:up_recursive_update}`, `\eqref{eq:wealth_const_betting}`
  (`main_text.tex:618–672`):
  `Papers.arxiv_2207_12382.seqKStat`,
  `Papers.arxiv_2207_12382.seqKStat_eq_sum_pow`,
  `Papers.arxiv_2207_12382.seqKStat_snoc_zero`,
  `Papers.arxiv_2207_12382.seqKStat_snoc_succ`,
  `Papers.arxiv_2207_12382.seqKStat_snoc_last`,
  `Papers.arxiv_2207_12382.priorBetaMoment`,
  `Papers.arxiv_2207_12382.priorBetaMoment_pos`,
  `Papers.arxiv_2207_12382.mixturePortfolioWealth`,
  `Papers.arxiv_2207_12382.constBettorWealth_eq_sum_seqKStat`,
  `Papers.arxiv_2207_12382.mixturePortfolioWealth_eq_sum`,
  `Papers.arxiv_2207_12382.upCausalStrategy`,
  `Papers.arxiv_2207_12382.measurable_upCausalStrategy`,
  `Papers.arxiv_2207_12382.gamblingWealth_upCausalStrategy_constBettor`,
  `Papers.arxiv_2207_12382.exists_causalStrategy_mixturePortfolioWealth`.
- `\label{rem:discrete}` (`main_text.tex:769–785`):
  `Papers.arxiv_2207_12382.seqKStat_eq_ite_of_eq_zero_or_one`,
  `Papers.arxiv_2207_12382.sum_priorBetaMoment_mul_seqKStat_of_eq_zero_or_one`,
  `Papers.arxiv_2207_12382.mixturePortfolioWealth_betaMeasure_half_eq_asymmetricKTPotential`.
- `\label{lem:identity}` (`appendix.tex:187–217`):
  `Papers.arxiv_2207_12382.sum_seqKStat_eq_one`,
  `Papers.arxiv_2207_12382.sum_mul_seqKStat_eq_sum`,
  `Papers.arxiv_2207_12382.not_forall_sum_seqKStat_eq_natCast`.

## Formalization Notes

- In `arXiv:2207.12382` (`appendix.tex:196`), the first displayed identity
  writes `∑_{k=0}^t y^t(k) = t`, whereas expanding `∏_{i=1}^t (y_i + (1 - y_i)) = 1^t = 1` gives
  `∑_{k=0}^t y^t(k) = 1` (used as `= 1` at `appendix.tex:215`). Refuted at `t = 2, y = ![0, 0]` in
  `Papers.arxiv_2207_12382.not_forall_sum_seqKStat_eq_natCast` and proved as `= 1` in
  `Papers.arxiv_2207_12382.sum_seqKStat_eq_one`.
-/

public section

namespace Papers.arxiv_2207_12382

open Filter Function MeasureTheory ProbabilityTheory Set Convexity
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

/-! ### Sequence `k`-statistics, dynamic programming, and generating identities -/

/-- Sequence `k`-statistic `y^t(k)` summing `∏ i, (y_i)^{z_i} (1 - y_i)^{1 - z_i}` over binary
masks `z : Fin t → Bool` of Hamming weight `k`. -/
noncomputable def seqKStat {t : ℕ} (y : Fin t → ℝ) (k : ℕ) : ℝ :=
  ∑ z ∈ (Finset.univ : Finset (Fin t → Bool)).filter
    (fun z ↦ (Finset.univ.filter (fun i ↦ z i = true)).card = k),
    ∏ i : Fin t, if z i then y i else 1 - y i

theorem seqKStat_def {t : ℕ} (y : Fin t → ℝ) (k : ℕ) :
    seqKStat y k = ∑ z ∈ (Finset.univ : Finset (Fin t → Bool)).filter
      (fun z ↦ (Finset.univ.filter (fun i ↦ z i = true)).card = k),
      ∏ i : Fin t, if z i then y i else 1 - y i := by rfl

@[simp, grind =]
theorem seqKStat_zero_zero (y : Fin 0 → ℝ) : seqKStat y 0 = 1 := by
  rw [seqKStat_def]; simp

/-- `seqKStat y k` vanishes whenever `t < k`. -/
theorem seqKStat_eq_zero_of_gt {t : ℕ} (y : Fin t → ℝ) {k : ℕ} (hk : t < k) :
    seqKStat y k = 0 := by
  rw [seqKStat_def]; refine Finset.sum_eq_zero fun z hz ↦ ?_
  have hcard : (Finset.univ.filter (fun i : Fin t ↦ z i = true)).card ≤ t :=
    (Finset.card_filter_le _ _).trans_eq (by simp)
  exact absurd (Finset.mem_filter.mp hz).2 (by omega)

/-- Nonnegativity of `seqKStat y k` when `∀ i, y i ∈ Set.Icc 0 1`. -/
theorem seqKStat_nonneg {t : ℕ} {y : Fin t → ℝ} (hy : ∀ i, y i ∈ Set.Icc 0 1) (k : ℕ) :
    0 ≤ seqKStat y k := by
  rw [seqKStat_def]; refine Finset.sum_nonneg fun z _ ↦ Finset.prod_nonneg fun i _ ↦ ?_
  cases z i <;> [exact sub_nonneg.mpr (hy i).2; exact (hy i).1]

/-- Natural-power product representation of `seqKStat`. -/
theorem seqKStat_eq_sum_pow {t : ℕ} (y : Fin t → ℝ) (k : ℕ) :
    seqKStat y k = ∑ z ∈ (Finset.univ : Finset (Fin t → Bool)).filter
      (fun z ↦ (Finset.univ.filter (fun i ↦ z i = true)).card = k),
      ∏ i : Fin t, (y i) ^ (if z i then 1 else 0 : ℕ) *
        (1 - y i) ^ (1 - (if z i then 1 else 0 : ℕ)) := by
  rw [seqKStat_def]
  exact Finset.sum_congr rfl fun z _ ↦ Finset.prod_congr rfl fun i _ ↦ by cases z i <;> simp

private abbrev piFinSnocBoolEquiv (t : ℕ) : ((Fin t → Bool) × Bool) ≃ (Fin (t + 1) → Bool) :=
  { toFun := fun p ↦ Fin.snoc p.1 p.2
    invFun := fun z ↦ (Fin.init z, z (Fin.last t))
    left_inv := fun ⟨_, _⟩ ↦ by simp
    right_inv := Fin.snoc_init_self }

private lemma prod_snoc_bool {t : ℕ} (y : Fin t → ℝ) (yt : ℝ) (z : Fin t → Bool) (b : Bool) :
    (∏ i : Fin (t + 1), if (Fin.snoc z b : Fin (t + 1) → Bool) i then
      (Fin.snoc y yt : Fin (t + 1) → ℝ) i else 1 - (Fin.snoc y yt : Fin (t + 1) → ℝ) i) =
      (if b then yt else 1 - yt) * ∏ i : Fin t, if z i then y i else 1 - y i := by
  rw [Fin.prod_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_comm]

private lemma seqKStat_snoc_aux {t : ℕ} (y : Fin t → ℝ) (yt : ℝ) (k : ℕ) :
    seqKStat (Fin.snoc y yt) k = yt * (∑ z : Fin t → Bool,
      if (Finset.univ.filter (fun i ↦ z i = true)).card + 1 = k
      then (∏ i : Fin t, if z i then y i else 1 - y i) else 0) + (1 - yt) * seqKStat y k := by
  rw [seqKStat_def, Finset.sum_filter, ← (piFinSnocBoolEquiv t).sum_comp, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool, piFinSnocBoolEquiv, Equiv.coe_fn_mk, Finset.card_filter,
    Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, prod_snoc_bool]
  simp only [↓reduceIte, Bool.false_eq_true, add_zero]
  rw [Finset.sum_add_distrib, seqKStat_def, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun z _ ↦ ?_ <;>
    [skip; simp only [Finset.card_filter]] <;> split_ifs <;> ring

/-- Dynamic-programming recurrence for `seqKStat` at `k = 0`. -/
theorem seqKStat_snoc_zero {t : ℕ} (y : Fin t → ℝ) (yt : ℝ) :
    seqKStat (Fin.snoc y yt) 0 = (1 - yt) * seqKStat y 0 := by
  rw [seqKStat_snoc_aux]; simp

/-- Dynamic-programming recurrence for `seqKStat` at `k + 1`. -/
theorem seqKStat_snoc_succ {t : ℕ} (y : Fin t → ℝ) (yt : ℝ) (k : ℕ) :
    seqKStat (Fin.snoc y yt) (k + 1) = yt * seqKStat y k + (1 - yt) * seqKStat y (k + 1) := by
  rw [seqKStat_snoc_aux]; congr 1; rw [seqKStat_def, Finset.sum_filter]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Nat.add_right_cancel_iff]

/-- Dynamic-programming boundary recurrence for `seqKStat` at `k = t + 1`. -/
theorem seqKStat_snoc_last {t : ℕ} (y : Fin t → ℝ) (yt : ℝ) :
    seqKStat (Fin.snoc y yt) (t + 1) = yt * seqKStat y t := by
  rw [seqKStat_snoc_succ, seqKStat_eq_zero_of_gt y (Nat.lt_succ_self t), mul_zero, add_zero]

private lemma sum_mul_seqKStat_snoc {t : ℕ} (f : ℕ → ℝ) (y : Fin t → ℝ) (yt : ℝ) :
    ∑ k ∈ Finset.range (t + 2), f k * seqKStat (Fin.snoc y yt) k =
      yt * (∑ k ∈ Finset.range (t + 1), f (k + 1) * seqKStat y k) +
        (1 - yt) * (∑ k ∈ Finset.range (t + 1), f k * seqKStat y k) := by
  rw [Finset.sum_range_succ' _ (t + 1), seqKStat_snoc_zero]
  simp_rw [seqKStat_snoc_succ, mul_add, mul_left_comm _ yt, mul_left_comm _ (1 - yt),
    Finset.sum_add_distrib, ← Finset.mul_sum]
  have h2 : (∑ k ∈ Finset.range (t + 1), f (k + 1) * seqKStat y (k + 1)) + f 0 * seqKStat y 0 =
      ∑ k ∈ Finset.range (t + 1), f k * seqKStat y k := by
    rw [← Finset.sum_range_succ' (fun k ↦ f k * seqKStat y k), Finset.sum_range_succ,
      seqKStat_eq_zero_of_gt y (Nat.lt_succ_self t), mul_zero, add_zero]
  linear_combination (1 - yt) * h2

/-- **Zeroth-moment identity for sequence `k`-statistics**: `∑_{k=0}^t seqKStat y k = 1`. -/
theorem sum_seqKStat_eq_one {t : ℕ} (y : Fin t → ℝ) :
    ∑ k ∈ Finset.range (t + 1), seqKStat y k = 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := sum_mul_seqKStat_snoc (fun _ ↦ 1) (Fin.init y) (y (Fin.last t))
    simp only [one_mul, Fin.snoc_init_self, ih (Fin.init y)] at h; linarith

/-- **First-moment identity for sequence `k`-statistics**:
`∑_{k=0}^t k * seqKStat y k = ∑ i, y i`. -/
theorem sum_mul_seqKStat_eq_sum {t : ℕ} (y : Fin t → ℝ) :
    ∑ k ∈ Finset.range (t + 1), (k : ℝ) * seqKStat y k = ∑ i : Fin t, y i := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := sum_mul_seqKStat_snoc (fun k ↦ (k : ℝ)) (Fin.init y) (y (Fin.last t))
    simp only [Fin.snoc_init_self] at h; rw [h, ih (Fin.init y), Fin.sum_univ_castSucc]
    simp_rw [Nat.cast_add_one, add_mul, one_mul, Finset.sum_add_distrib, ih (Fin.init y),
      sum_seqKStat_eq_one]; dsimp only [Fin.init]; ring

/-- Concrete witness at `t = 2, y = ![0, 0]` showing `∑_{k=0}^2 seqKStat y k = 1 ≠ 2`. -/
theorem sum_seqKStat_ne_natCast_two :
    ∑ k ∈ Finset.range (2 + 1), seqKStat (![0, 0] : Fin 2 → ℝ) k ≠ (2 : ℝ) := by
  rw [sum_seqKStat_eq_one]; norm_num

/-- Disproof of the unnormalized zeroth-moment formula `∀ t y, ∑_{k=0}^t seqKStat y k = t`. -/
theorem not_forall_sum_seqKStat_eq_natCast :
    ¬ ∀ (t : ℕ) (y : Fin t → ℝ), ∑ k ∈ Finset.range (t + 1), seqKStat y k = (t : ℝ) :=
  fun h ↦ sum_seqKStat_ne_natCast_two (h 2 ![0, 0])

/-! ### Exact mixture portfolio wealth, Cover's causal strategy, and discrete reduction -/

/-- Mixed Beta-type moment `ψ_t^π(k) = ∫ b, b^k (1 - b)^{t - k} ∂π` of a prior measure `π`. -/
noncomputable def priorBetaMoment (π : Measure ℝ) (t k : ℕ) : ℝ :=
  ∫ b, b ^ k * (1 - b) ^ (t - k) ∂π

theorem priorBetaMoment_def (π : Measure ℝ) (t k : ℕ) :
    priorBetaMoment π t k = ∫ b, b ^ k * (1 - b) ^ (t - k) ∂π := by rfl

@[simp, grind =]
theorem priorBetaMoment_zero_zero (π : Measure ℝ) [IsProbabilityMeasure π] :
    priorBetaMoment π 0 0 = 1 := by simp [priorBetaMoment_def]

private lemma integrable_pow_mul_one_sub_pow (π : Measure ℝ) [IsProbabilityMeasure π]
    (hπ : ∀ᵐ b ∂π, b ∈ Set.Icc (0 : ℝ) 1) (k m : ℕ) :
    Integrable (fun b : ℝ ↦ b ^ k * (1 - b) ^ m) π :=
  Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (hπ.mono fun b hb ↦ by
    have h1b : 0 ≤ 1 - b := sub_nonneg.mpr hb.2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hb.1 k) (pow_nonneg h1b m))]
    exact (mul_le_of_le_one_right (pow_nonneg hb.1 k)
      (pow_le_one₀ h1b (sub_le_self 1 hb.1))).trans (pow_le_one₀ hb.1 hb.2))

/-- Nonnegativity of `priorBetaMoment π t k` when `π` is concentrated on `[0, 1]`. -/
theorem priorBetaMoment_nonneg (π : Measure ℝ) (hπ : ∀ᵐ b ∂π, b ∈ Set.Icc (0 : ℝ) 1) (t k : ℕ) :
    0 ≤ priorBetaMoment π t k :=
  priorBetaMoment_def π t k ▸ integral_nonneg_of_ae (hπ.mono fun _ hb ↦
    mul_nonneg (pow_nonneg hb.1 k) (pow_nonneg (sub_nonneg.mpr hb.2) (t - k)))

/-- Strict positivity of `priorBetaMoment π t k` for any probability measure `π` concentrated on
`(0, 1)`. -/
theorem priorBetaMoment_pos (π : Measure ℝ) [IsProbabilityMeasure π]
    (hπ : ∀ᵐ b ∂π, b ∈ Set.Ioo (0 : ℝ) 1) (t k : ℕ) : 0 < priorBetaMoment π t k := by
  have hint := integrable_pow_mul_one_sub_pow π (hπ.mono fun _ hb ↦ ⟨hb.1.le, hb.2.le⟩) k (t - k)
  have hpos : ∀ᵐ b ∂π, 0 < b ^ k * (1 - b) ^ (t - k) :=
    hπ.mono fun _ hb ↦ mul_pos (pow_pos hb.1 k) (pow_pos (sub_pos.mpr hb.2) (t - k))
  have hnn : 0 ≤ᵐ[π] fun b : ℝ ↦ b ^ k * (1 - b) ^ (t - k) := hpos.mono fun _ h ↦ h.le
  rw [priorBetaMoment_def]; refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) fun h0 ↦ ?_
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp h0.symm
  have hae_false : ∀ᵐ _b ∂π, False := by
    filter_upwards [hpos, hae0] with _ hp hz; simp only [Pi.zero_apply] at hz; linarith
  have hπ0 : π Set.univ = 0 := by simpa using ae_iff.mp hae_false
  exact zero_ne_one (hπ0.symm.trans measure_univ)

/-- Exact `π`-mixture cumulative wealth `∫ b, constBettorWealth w₀ b o₁ o₂ c ∂π` for a continuous
two-horse race. -/
noncomputable def mixturePortfolioWealth (π : Measure ℝ) (w₀ o₁ o₂ : ℝ) {t : ℕ} (c : Fin t → ℝ) :
    ℝ := ∫ b, constBettorWealth w₀ b o₁ o₂ c ∂π

theorem mixturePortfolioWealth_def (π : Measure ℝ) (w₀ o₁ o₂ : ℝ) {t : ℕ} (c : Fin t → ℝ) :
    mixturePortfolioWealth π w₀ o₁ o₂ c = ∫ b, constBettorWealth w₀ b o₁ o₂ c ∂π := by rfl

@[simp, grind =]
theorem mixturePortfolioWealth_zero (π : Measure ℝ) [IsProbabilityMeasure π] (w₀ o₁ o₂ : ℝ)
    (c : Fin 0 → ℝ) : mixturePortfolioWealth π w₀ o₁ o₂ c = w₀ := by
  simp [mixturePortfolioWealth_def]

/-- Expansion of `constBettorWealth` as a linear combination of sequence `k`-statistics
`seqKStat c k`. -/
theorem constBettorWealth_eq_sum_seqKStat (w₀ b o₁ o₂ : ℝ) {t : ℕ} (c : Fin t → ℝ) :
    constBettorWealth w₀ b o₁ o₂ c = w₀ * ∑ k ∈ Finset.range (t + 1),
      (o₁ * b) ^ k * (o₂ * (1 - b)) ^ (t - k) * seqKStat c k := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := sum_mul_seqKStat_snoc (fun k ↦ (o₁ * b) ^ k * (o₂ * (1 - b)) ^ (t + 1 - k))
      (Fin.init c) (c (Fin.last t))
    simp only [Fin.snoc_init_self] at h
    conv_lhs => rw [← Fin.snoc_init_self c, constBettorWealth_snoc, ih (Fin.init c)]
    rw [h]
    have hs1 : ∑ k ∈ Finset.range (t + 1), (o₁ * b) ^ (k + 1) *
        (o₂ * (1 - b)) ^ (t + 1 - (k + 1)) * seqKStat (Fin.init c) k =
        (o₁ * b) * ∑ k ∈ Finset.range (t + 1),
          (o₁ * b) ^ k * (o₂ * (1 - b)) ^ (t - k) * seqKStat (Fin.init c) k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Nat.succ_sub_succ_eq_sub, pow_succ']; ring
    have hs2 : ∑ k ∈ Finset.range (t + 1), (o₁ * b) ^ k * (o₂ * (1 - b)) ^ (t + 1 - k) *
        seqKStat (Fin.init c) k = (o₂ * (1 - b)) * ∑ k ∈ Finset.range (t + 1),
          (o₁ * b) ^ k * (o₂ * (1 - b)) ^ (t - k) * seqKStat (Fin.init c) k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k hk ↦ by
        rw [Nat.succ_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), pow_succ']; ring
    rw [hs1, hs2]; ring

/-- **Exact algebraic decomposition of `π`-mixture wealth** into prior moments `priorBetaMoment`
and sequence `k`-statistics `seqKStat`. -/
theorem mixturePortfolioWealth_eq_sum (π : Measure ℝ) [IsProbabilityMeasure π]
    (hπ : ∀ᵐ b ∂π, b ∈ Set.Icc (0 : ℝ) 1) (w₀ o₁ o₂ : ℝ) {t : ℕ} (c : Fin t → ℝ) :
    mixturePortfolioWealth π w₀ o₁ o₂ c = w₀ * ∑ k ∈ Finset.range (t + 1),
      o₁ ^ k * o₂ ^ (t - k) * priorBetaMoment π t k * seqKStat c k := by
  rw [mixturePortfolioWealth_def]; simp_rw [constBettorWealth_eq_sum_seqKStat w₀ _ o₁ o₂ c]
  rw [integral_const_mul]; congr 1
  have hrew (b : ℝ) (k : ℕ) : (o₁ * b) ^ k * (o₂ * (1 - b)) ^ (t - k) * seqKStat c k =
      (o₁ ^ k * o₂ ^ (t - k) * seqKStat c k) * (b ^ k * (1 - b) ^ (t - k)) := by
    rw [mul_pow, mul_pow]; ring
  simp_rw [hrew]; rw [integral_finsetSum (Finset.range (t + 1)) fun k _ ↦
    (integrable_pow_mul_one_sub_pow π hπ k (t - k)).const_mul _]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul, priorBetaMoment_def]; ring

/-- Cover's odds-free universal-portfolio causal betting strategy induced by a prior measure `π`. -/
noncomputable def upCausalStrategy (π : Measure ℝ) (s : ℕ) (x : Fin s → Fin 2 → ℝ) :
    StdSimplex ℝ (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm <|
    let D := ∫ b, (∏ r : Fin s, (b * x r 0 + (1 - b) * x r 1)) ∂π
    let N := ∫ b, b * (∏ r : Fin s, (b * x r 0 + (1 - b) * x r 1)) ∂π
    let p₀ := if 0 < D then min 1 (max 0 (N / D)) else 1 / 2
    ![p₀, 1 - p₀]
  nonneg j := by
    change 0 ≤ (⇑(Finsupp.equivFunOnFinite.symm _) : Fin 2 → ℝ) j
    rw [Finsupp.coe_equivFunOnFinite_symm]; fin_cases j <;> dsimp only <;> split_ifs
    · exact le_min zero_le_one (le_max_left 0 _)
    · norm_num
    · exact sub_nonneg.mpr (min_le_left 1 _)
    · norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    change (∑ i : Fin 2, (⇑(Finsupp.equivFunOnFinite.symm _) : Fin 2 → ℝ) i) = 1
    rw [Finsupp.coe_equivFunOnFinite_symm, Fin.sum_univ_two]; simp

theorem upCausalStrategy_def (π : Measure ℝ) (s : ℕ) (x : Fin s → Fin 2 → ℝ) (j : Fin 2) :
    (upCausalStrategy π s x).weights j =
      let D := ∫ b, (∏ r : Fin s, (b * x r 0 + (1 - b) * x r 1)) ∂π
      let N := ∫ b, b * (∏ r : Fin s, (b * x r 0 + (1 - b) * x r 1)) ∂π
      let p₀ := if 0 < D then min 1 (max 0 (N / D)) else 1 / 2
      (![p₀, 1 - p₀] : Fin 2 → ℝ) j := congrFun (Finsupp.coe_equivFunOnFinite_symm _) j

/-- Measurability of `upCausalStrategy π s` at every horizon `s` for any `SFinite` prior `π`. -/
theorem measurable_upCausalStrategy (π : Measure ℝ) [SFinite π] (s : ℕ) :
    Measurable (upCausalStrategy π s) := by
  rw [StdSimplex.measurable_iff_toFun_comp_weights]
  have hprod : Measurable fun p : ℝ × (Fin s → Fin 2 → ℝ) ↦
      ∏ r : Fin s, (p.1 * p.2 r 0 + (1 - p.1) * p.2 r 1) := by fun_prop
  have hD : Measurable fun x : Fin s → Fin 2 → ℝ ↦
      ∫ b, (∏ r : Fin s, (b * x r 0 + (1 - b) * x r 1)) ∂π :=
    (hprod.stronglyMeasurable.integral_prod_left (μ := π)).measurable
  have hN : Measurable fun x : Fin s → Fin 2 → ℝ ↦
      ∫ b, b * (∏ r : Fin s, (b * x r 0 + (1 - b) * x r 1)) ∂π :=
    (((measurable_fst.mul hprod).stronglyMeasurable).integral_prod_left (μ := π)).measurable
  let p₀ : (Fin s → Fin 2 → ℝ) → ℝ := fun x ↦
    if 0 < ∫ b, (∏ r : Fin s, (b * x r 0 + (1 - b) * x r 1)) ∂π then
      min 1 (max 0 ((∫ b, b * (∏ r : Fin s, (b * x r 0 + (1 - b) * x r 1)) ∂π) /
        ∫ b, (∏ r : Fin s, (b * x r 0 + (1 - b) * x r 1)) ∂π)) else 1 / 2
  have hp₀ : Measurable p₀ := Measurable.ite (measurableSet_lt measurable_const hD)
    (measurable_const.min (measurable_const.max (hN.div hD))) measurable_const
  refine Measurable.of_eval fun j ↦ ?_; simp_rw [upCausalStrategy_def]
  fin_cases j <;> [exact hp₀; exact measurable_const.fun_sub hp₀]

private lemma integrable_upProd (π : Measure ℝ) [IsProbabilityMeasure π]
    (hπ : ∀ᵐ b ∂π, b ∈ Set.Icc (0 : ℝ) 1) {s : ℕ} (x : Fin s → Fin 2 → ℝ) :
    Integrable (fun b : ℝ ↦ ∏ r : Fin s, (b * x r 0 + (1 - b) * x r 1)) π ∧
      Integrable (fun b : ℝ ↦ b * ∏ r : Fin s, (b * x r 0 + (1 - b) * x r 1)) π := by
  let B : ℝ := ∏ r : Fin s, (|x r 0| + |x r 1|)
  have hbd : ∀ᵐ b ∂π, |∏ r : Fin s, (b * x r 0 + (1 - b) * x r 1)| ≤ B := hπ.mono fun b hb ↦ by
    rw [Finset.abs_prod]; refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun r _ ↦ ?_
    have htr := abs_add_le (b * x r 0) ((1 - b) * x r 1)
    rw [abs_mul, abs_mul, abs_of_nonneg hb.1, abs_of_nonneg (sub_nonneg.mpr hb.2)] at htr
    nlinarith [hb.1, hb.2, abs_nonneg (x r 0), abs_nonneg (x r 1)]
  refine ⟨Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) B
      (hbd.mono fun _ h ↦ by rwa [Real.norm_eq_abs]),
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) B
      ((hπ.and hbd).mono fun b ⟨hb, h⟩ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hb.2).trans h)⟩

/-- Exact telescoping identity for `upCausalStrategy π` on nonnegative two-horse odds histories. -/
theorem gamblingWealth_upCausalStrategy (π : Measure ℝ) [IsProbabilityMeasure π]
    (hπ : ∀ᵐ b ∂π, b ∈ Set.Icc (0 : ℝ) 1) (w₀ : ℝ) {t : ℕ}
    {x : Fin t → Fin 2 → ℝ} (hx : ∀ i j, 0 ≤ x i j) :
    gamblingWealth (upCausalStrategy π) w₀ t x =
      w₀ * ∫ b, (∏ i : Fin t, (b * x i 0 + (1 - b) * x i 1)) ∂π := by
  induction t with
  | zero => simp
  | succ t ih =>
    let x₀ := Fin.init x; let v := x (Fin.last t)
    have hx₀ : ∀ i j, 0 ≤ x₀ i j := fun i j ↦ hx i.castSucc j
    rw [(Fin.snoc_init_self x).symm, gamblingWealth_snoc, ih hx₀, mul_assoc]; congr 1
    let L : ℝ → ℝ := fun b ↦ ∏ r : Fin t, (b * x₀ r 0 + (1 - b) * x₀ r 1)
    obtain ⟨hL_int, hbL_int⟩ : Integrable L π ∧ Integrable (fun b ↦ b * L b) π :=
      integrable_upProd π hπ x₀
    set D := ∫ b, L b ∂π; set N := ∫ b, b * L b ∂π
    have hL_nn : ∀ᵐ b ∂π, 0 ≤ L b := hπ.mono fun b hb ↦ Finset.prod_nonneg fun r _ ↦
      add_nonneg (mul_nonneg hb.1 (hx₀ r 0)) (mul_nonneg (sub_nonneg.mpr hb.2) (hx₀ r 1))
    have hN_nn : 0 ≤ N := integral_nonneg_of_ae
      ((hπ.and hL_nn).mono fun b ⟨hb, hL⟩ ↦ mul_nonneg hb.1 hL)
    have hN_le_D : N ≤ D := integral_mono_ae hbL_int hL_int
      ((hπ.and hL_nn).mono fun b ⟨hb, hL⟩ ↦ mul_le_of_le_one_left hL hb.2)
    have hsub_int : Integrable (fun b ↦ L b - b * L b) π := hL_int.sub hbL_int
    have hstep : ∫ b, (∏ i : Fin (t + 1), (b * (Fin.snoc x₀ v : Fin (t + 1) → Fin 2 → ℝ) i 0 +
        (1 - b) * (Fin.snoc x₀ v : Fin (t + 1) → Fin 2 → ℝ) i 1)) ∂π =
        N * v 0 + (D - N) * v 1 := by
      rw [show (fun b : ℝ ↦ ∏ i : Fin (t + 1),
            (b * (Fin.snoc x₀ v : Fin (t + 1) → Fin 2 → ℝ) i 0 +
              (1 - b) * (Fin.snoc x₀ v : Fin (t + 1) → Fin 2 → ℝ) i 1)) =
          fun b ↦ (b * L b) * v 0 + (L b - b * L b) * v 1 by
        ext b; rw [Fin.prod_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; ring,
        integral_add (hbL_int.mul_const (v 0)) (hsub_int.mul_const (v 1)),
        integral_mul_const, integral_mul_const, integral_sub hL_int hbL_int]
    rw [hstep, Fin.sum_univ_two, upCausalStrategy_def, upCausalStrategy_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    change D * ((if 0 < D then min 1 (max 0 (N / D)) else 1 / 2) * v 0 +
      (1 - if 0 < D then min 1 (max 0 (N / D)) else 1 / 2) * v 1) = N * v 0 + (D - N) * v 1
    by_cases hD_pos : 0 < D
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hD_pos h, max_eq_right (div_nonneg hN_nn hD_pos.le),
        min_eq_right ((div_le_one hD_pos).mpr hN_le_D)]; field_simp [hD_pos.ne']
    · have hD0 : D = 0 := le_antisymm (not_lt.mp hD_pos) (hN_nn.trans hN_le_D)
      simp [hD0, le_antisymm (hN_le_D.trans_eq hD0) hN_nn]

/-- Exact pathwise equality between `gamblingWealth (upCausalStrategy π)` and
`mixturePortfolioWealth`. -/
theorem gamblingWealth_upCausalStrategy_constBettor (π : Measure ℝ) [IsProbabilityMeasure π]
    (hπ : ∀ᵐ b ∂π, b ∈ Set.Icc (0 : ℝ) 1) (w₀ : ℝ) {o₁ o₂ : ℝ} (ho₁ : 0 ≤ o₁) (ho₂ : 0 ≤ o₂)
    {t : ℕ} {c : Fin t → ℝ} (hc : ∀ i, c i ∈ Set.Icc 0 1) :
    gamblingWealth (upCausalStrategy π) w₀ t (fun i ↦ ![o₁ * c i, o₂ * (1 - c i)]) =
      mixturePortfolioWealth π w₀ o₁ o₂ c := by
  have hx (i : Fin t) (j : Fin 2) : 0 ≤ (![o₁ * c i, o₂ * (1 - c i)] : Fin 2 → ℝ) j := by
    fin_cases j; exacts [mul_nonneg ho₁ (hc i).1, mul_nonneg ho₂ (sub_nonneg.mpr (hc i).2)]
  rw [gamblingWealth_upCausalStrategy π hπ w₀ hx, mixturePortfolioWealth_def, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b ↦ ?_)
  dsimp only; rw [constBettorWealth_def]
  congr 1; exact Finset.prod_congr rfl fun i _ ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- **Exact achievability of `π`-mixture wealth**: there exists an odds-free measurable causal
simplex strategy whose cumulative wealth equals `mixturePortfolioWealth π w₀ o₁ o₂ c` on every
`[0, 1]^t` sequence. -/
theorem exists_causalStrategy_mixturePortfolioWealth (π : Measure ℝ) [IsProbabilityMeasure π]
    (hπ : ∀ᵐ b ∂π, b ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ b_up : (s : ℕ) → (Fin s → Fin 2 → ℝ) → StdSimplex ℝ (Fin 2), (∀ s, Measurable (b_up s)) ∧
      ∀ (w₀ : ℝ) {o₁ o₂ : ℝ}, 0 ≤ o₁ → 0 ≤ o₂ → ∀ {t : ℕ} {c : Fin t → ℝ},
        (∀ i, c i ∈ Set.Icc 0 1) →
          gamblingWealth b_up w₀ t (fun i ↦ ![o₁ * c i, o₂ * (1 - c i)]) =
            mixturePortfolioWealth π w₀ o₁ o₂ c :=
  ⟨upCausalStrategy π, measurable_upCausalStrategy π, fun w₀ _ _ ho₁ ho₂ _ _ hc ↦
    gamblingWealth_upCausalStrategy_constBettor π (hπ.mono fun _ hb ↦ ⟨hb.1.le, hb.2.le⟩)
      w₀ ho₁ ho₂ hc⟩

/-- For binary sequences `∀ i, c i = 0 ∨ c i = 1`, the count of ones equals `∑ i, c i`. -/
theorem card_filter_eq_one_eq_sum {t : ℕ} {c : Fin t → ℝ} (hc : ∀ i, c i = 0 ∨ c i = 1) :
    ((Finset.univ.filter (fun i ↦ c i = 1)).card : ℝ) = ∑ i : Fin t, c i := by
  rw [Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rcases hc i with h | h <;> simp [h]

/-- **Discrete `{0, 1}` collapse of `seqKStat`** to the Kronecker indicator of the count of
ones. -/
theorem seqKStat_eq_ite_of_eq_zero_or_one {t : ℕ} {c : Fin t → ℝ}
    (hc : ∀ i, c i = 0 ∨ c i = 1) (k : ℕ) :
    seqKStat c k = if k = (Finset.univ.filter (fun i ↦ c i = 1)).card then 1 else 0 := by
  rw [seqKStat_def]; let z₀ : Fin t → Bool := fun i ↦ decide (c i = 1)
  have hz₀ : (Finset.univ.filter (fun i ↦ z₀ i = true)).card =
      (Finset.univ.filter (fun i ↦ c i = 1)).card := by simp [z₀]
  have hne0 (z : Fin t → Bool) (hne : z ≠ z₀) :
      (∏ i : Fin t, if z i then c i else 1 - c i) = 0 := by
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ z₀ i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by rcases hc i with h | h <;> cases hzi : z i <;> simp_all [z₀])
  split_ifs with hk
  · rw [Finset.sum_eq_single z₀ (fun z _ h ↦ hne0 z h)
      (fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ z₀, hz₀.trans hk.symm⟩) hnot)]
    exact Finset.prod_eq_one fun i _ ↦ by rcases hc i with h | h <;> simp [z₀, h]
  · exact Finset.sum_eq_zero fun z hz ↦ hne0 z fun hzz ↦
      hk (hz₀.symm.trans (hzz ▸ (Finset.mem_filter.mp hz).2)).symm

/-- **Discrete `{0, 1}` reduction of the `π`-mixture sum** to a single term indexed by the count
of ones. -/
theorem sum_priorBetaMoment_mul_seqKStat_of_eq_zero_or_one (π : Measure ℝ) (o₁ o₂ : ℝ)
    {t : ℕ} {c : Fin t → ℝ} (hc : ∀ i, c i = 0 ∨ c i = 1) :
    (∑ k ∈ Finset.range (t + 1), o₁ ^ k * o₂ ^ (t - k) * priorBetaMoment π t k * seqKStat c k) =
      o₁ ^ (Finset.univ.filter (fun i ↦ c i = 1)).card *
        o₂ ^ (t - (Finset.univ.filter (fun i ↦ c i = 1)).card) *
        priorBetaMoment π t (Finset.univ.filter (fun i ↦ c i = 1)).card := by
  let S := (Finset.univ.filter (fun i ↦ c i = 1)).card
  have hS_lt : S < t + 1 := Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (by simp))
  simp_rw [seqKStat_eq_ite_of_eq_zero_or_one hc]
  rw [Finset.sum_eq_single S
      (fun _ _ hk ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, mul_zero])
    (fun hnot ↦ absurd (Finset.mem_range.mpr hS_lt) hnot)]; simp [S]

/-- **Discrete `{0, 1}` equivalence with `asymmetricKTPotential`** under the Jeffreys prior
`Beta(1 / 2, 1 / 2)`. -/
theorem mixturePortfolioWealth_betaMeasure_half_eq_asymmetricKTPotential (w₀ o₁ o₂ : ℝ)
    {t : ℕ} {c : Fin t → ℝ} (hc : ∀ i, c i = 0 ∨ c i = 1) :
    mixturePortfolioWealth (betaMeasure (1 / 2) (1 / 2)) w₀ o₁ o₂ c =
      w₀ * asymmetricKTPotential t (∑ i, c i) o₁ o₂ := by
  let μ := betaMeasure (1 / 2) (1 / 2)
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasureBeta (by norm_num) (by norm_num)
  rw [mixturePortfolioWealth_eq_sum μ (TauCeti.Probability.ae_mem_Icc_betaMeasure (1 / 2) (1 / 2)),
    sum_priorBetaMoment_mul_seqKStat_of_eq_zero_or_one μ o₁ o₂ hc,
    ← card_filter_eq_one_eq_sum hc, asymmetricKTPotential_def]
  set S := (Finset.univ.filter (fun i ↦ c i = 1)).card
  have hS_le : S ≤ t := (Finset.card_filter_le _ _).trans_eq (by simp)
  have hsub : ((t - S : ℕ) : ℝ) = (t : ℝ) - (S : ℝ) := Nat.cast_sub hS_le
  have hmom : priorBetaMoment μ t S = ktBetaRatio t (S : ℝ) := by
    rw [priorBetaMoment_def, ← integral_rpow_mul_one_sub_rpow_betaMeasure_half
      ⟨Nat.cast_nonneg S, by exact_mod_cast hS_le⟩, ← hsub]
    exact integral_congr_ae ((TauCeti.Probability.ae_mem_Icc_betaMeasure (1 / 2) (1 / 2)).mono
      fun _ _ ↦ by dsimp only; rw [Real.rpow_natCast, Real.rpow_natCast])
  rw [hmom, ← hsub, Real.rpow_natCast, Real.rpow_natCast]

end Papers.arxiv_2207_12382
