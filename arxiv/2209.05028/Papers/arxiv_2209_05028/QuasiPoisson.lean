module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Lifshits, Gilles Mordant, "Extrema
   of multinomial assignment process", arXiv:2209.05028, https://arxiv.org/abs/2209.05028.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05028.Defs
public import Papers.arxiv_2209_05028.BinomialAndGreedy
public import Papers.arxiv_2209_05028.QuasiGaussian

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Quasi-Poissonian Regime for Maximum Multinomial Assignment (Theorem 5 and Remark 6)

This module formalizes under standard Lean axioms Theorem 5 and Remark 6
of Mikhail Lifshits and Gilles Mordant, *Extrema of multinomial assignment process*
(`arXiv:2209.05028v1`):

1. **Asymptotic and row-prefix helpers**:
   power-decay and floor-truncation limits (`tendsto_one_div_natCast_nhds_zero`,
   `tendsto_rpow_neg_natCast_nhds_zero`, `tendsto_rpow_pos_natCast_atTop`,
   `eventually_floor_mul_bounds_four`, `sup'_castLE_eq_prefixSup`,
   `tendsto_floor_rpow_mul_matrixCellProb_div`).
2. **Quasi-Poissonian regime (Theorem 5  and Remark 6)**:
   when $m_n p_n / \log n \to 0$ (`\eqref{Poisson}`) while $m_n p_n n^\delta \to \infty$ for
   every $\delta > 0$ (`\eqref{delta}`), exponential Chebyshev tails, Binomial-to-Poisson
   point-mass approximation (`Step 1`), Stirling factorial bounds, negative association, and the
   greedy method yield $\mathbb{E}[\max_\sigma \sum_{i=1}^n X_{i, \sigma(i)}] \sim
   \frac{n \log n}{\log((\log n) / (m_n p_n))}$. Under $\log(m_n p_n) \ll \log \log n$
   (Remark 6), this simplifies to $\frac{n \log n}{\log \log n}$, accompanied by the concrete
   non-vacuity witness `witness_quasiPoisson_and_remark6`.

## Main declarations

* `tendsto_integral_maxAssignment_div_quasiPoisson`
* `HasMultinomialMatrixLaw.tendsto_integral_maxAssignment_div_quasiPoisson`
* `tendsto_integral_maxAssignment_div_quasiPoisson_constIntensity`
* `HasMultinomialMatrixLaw.tendsto_integral_maxAssignment_div_quasiPoisson_constIntensity`
* `witness_quasiPoisson_and_remark6`

## Source correspondence

- `main.tex`, Section 1.1 (, `\eqref{Poisson}`,
  `\eqref{delta}`, Remark 6, lines 229–258) and Section 2 (lines 828–946):
  `tendsto_integral_maxAssignment_div_quasiPoisson`,
  `HasMultinomialMatrixLaw.tendsto_integral_maxAssignment_div_quasiPoisson`,
  `tendsto_integral_maxAssignment_div_quasiPoisson_constIntensity`,
  `HasMultinomialMatrixLaw.tendsto_integral_maxAssignment_div_quasiPoisson_constIntensity`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace Papers.arxiv_2209_05028

/-! ### Shared asymptotic helpers for quasi-Poisson and sparse regimes -/

section SparseAsymptoticHelpers

private def cellMean (m : ℕ → ℕ) (n : ℕ) : ℝ := (m n : ℝ) * (matrixCellProb n : ℝ)

private def quasiPoissonScale (m : ℕ → ℕ) (n : ℕ) : ℝ :=
  Real.log (n : ℝ) / Real.log (Real.log (n : ℝ) / cellMean m n)

private lemma cellMean_nonneg (m : ℕ → ℕ) (n : ℕ) : 0 ≤ cellMean m n :=
  mul_nonneg (Nat.cast_nonneg _) (matrixCellProb n).2.1

private lemma tendsto_log_div_id_atTop : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
  simpa [Real.rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero

lemma tendsto_one_div_natCast_nhds_zero :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  simpa only [Function.comp_def] using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

lemma tendsto_rpow_neg_natCast_nhds_zero {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-s)) atTop (𝓝 0) := by
  simpa only [Function.comp_def] using
    (tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop

lemma tendsto_rpow_pos_natCast_atTop {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ s) atTop atTop := by
  simpa only [Function.comp_def] using (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop

lemma eventually_floor_mul_bounds_four {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ ⌊δ * (n : ℝ)⌋₊ ∧ ⌊δ * (n : ℝ)⌋₊ ≤ n ∧
      (δ / 2) * (n : ℝ) ≤ (⌊δ * (n : ℝ)⌋₊ : ℝ) ∧
      (1 - δ) * (n : ℝ) ≤ ((n - ⌊δ * (n : ℝ)⌋₊ + 1 : ℕ) : ℝ) := by
  filter_upwards [eventually_ge_atTop (Nat.ceil (2 / δ) + 1)] with n hn
  have hnr_ge : 2 / δ ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (2 / δ) ≤ n))
  have h1 : (1 : ℝ) ≤ δ * (n : ℝ) := by have := (div_le_iff₀ hδ).mp hnr_ge; linarith
  have h2 : (1 : ℝ) ≤ (δ / 2) * (n : ℝ) := by have := (div_le_iff₀ hδ).mp hnr_ge; linarith
  have hv_le_n : ⌊δ * (n : ℝ)⌋₊ ≤ n := Nat.cast_le.mp
    ((Nat.floor_le (by positivity)).trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hδ1.le))
  refine ⟨Nat.le_floor (by simpa using h1), hv_le_n, ?_, ?_⟩
  · linarith [Nat.sub_one_lt_floor (δ * (n : ℝ))]
  · have hsub : ((n - ⌊δ * (n : ℝ)⌋₊ + 1 : ℕ) : ℝ) = (n : ℝ) - (⌊δ * (n : ℝ)⌋₊ : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hv_le_n]; ring
    have hv_le : (⌊δ * (n : ℝ)⌋₊ : ℝ) ≤ δ * (n : ℝ) := Nat.floor_le (by positivity)
    linarith

lemma sup'_castLE_eq_prefixSup {n v : ℕ} (hv1 : 1 ≤ v) (hvn : v ≤ n)
    (huniv_v : (Finset.univ : Finset (Fin v)).Nonempty) (X : Fin n → Fin n → ℕ) :
    Finset.univ.sup' huniv_v (fun j ↦ (X ⟨0, by omega⟩ (Fin.castLE hvn j) : ℝ)) =
      (prefixSup n v X : ℝ) := by
  rw [prefixSup_eq_sup' hv1 hvn, cast_finset_sup_nat]
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]; intro j _
    exact Finset.le_sup' (fun c ↦ (X ⟨0, by omega⟩ c : ℝ)) (mem_rowPrefixFinset_iff.mpr j.2)
  · rw [Finset.sup'_le_iff]; intro c hc
    exact Finset.le_sup' (fun j : Fin v ↦ (X ⟨0, by omega⟩ (Fin.castLE hvn j) : ℝ))
      (Finset.mem_univ ⟨c.1, mem_rowPrefixFinset_iff.mp hc⟩)

lemma tendsto_floor_rpow_mul_matrixCellProb_div {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ ↦
      (⌊(n : ℝ) ^ s⌋₊ : ℝ) * (matrixCellProb n : ℝ) / (1 * (n : ℝ) ^ (-(2 - s))))
      atTop (𝓝 1) := by
  have hlow : Tendsto (fun n : ℕ ↦ 1 - (n : ℝ) ^ (-s)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_rpow_neg_natCast_nhds_zero hs)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnr_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hfl := Nat.sub_one_lt_floor ((n : ℝ) ^ s)
    have hident : ((n : ℝ) ^ s - 1) * ((n : ℝ) ^ 2)⁻¹ / (1 * (n : ℝ) ^ (-(2 - s))) =
        1 - (n : ℝ) ^ (-s) := by
      rw [show (n : ℝ) ^ (-(2 - s)) = ((n : ℝ) ^ 2)⁻¹ * (n : ℝ) ^ s by
        rw [show -(2 - s) = (-2 : ℝ) + s by ring, Real.rpow_add hnr_pos,
          Real.rpow_neg hnr_pos.le, ← Real.rpow_natCast (n : ℝ) 2]; norm_num,
        Real.rpow_neg hnr_pos.le s]
      have hn2 : ((n : ℝ) ^ 2)⁻¹ ≠ 0 := by positivity
      have hns : (n : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos hnr_pos s).ne'
      field_simp [hn2, hns]
    rw [coe_matrixCellProb_of_one_le hn, ← hident]; gcongr
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnr_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hfl : (⌊(n : ℝ) ^ s⌋₊ : ℝ) ≤ (n : ℝ) ^ s := Nat.floor_le (by positivity)
    have hident : (n : ℝ) ^ s * ((n : ℝ) ^ 2)⁻¹ / (1 * (n : ℝ) ^ (-(2 - s))) = 1 := by
      rw [show (n : ℝ) ^ (-(2 - s)) = ((n : ℝ) ^ 2)⁻¹ * (n : ℝ) ^ s by
        rw [show -(2 - s) = (-2 : ℝ) + s by ring, Real.rpow_add hnr_pos,
          Real.rpow_neg hnr_pos.le, ← Real.rpow_natCast (n : ℝ) 2]; norm_num]
      have hn2 : ((n : ℝ) ^ 2)⁻¹ ≠ 0 := by positivity
      have hns : (n : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos hnr_pos s).ne'
      field_simp [hn2, hns]
    rw [coe_matrixCellProb_of_one_le hn]
    calc (⌊(n : ℝ) ^ s⌋₊ : ℝ) * ((n : ℝ) ^ 2)⁻¹ / (1 * (n : ℝ) ^ (-(2 - s)))
        ≤ (n : ℝ) ^ s * ((n : ℝ) ^ 2)⁻¹ / (1 * (n : ℝ) ^ (-(2 - s))) := by gcongr
      _ = 1 := hident

private lemma eventually_cellMean_pos_of_delta {m : ℕ → ℕ}
    (hDelta : ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦ cellMean m n * (n : ℝ) ^ δ) atTop atTop) :
    ∀ᶠ n : ℕ in atTop, 0 < cellMean m n := by
  filter_upwards [eventually_ge_atTop 1, (hDelta 1 zero_lt_one).eventually_gt_atTop 0]
    with n hn hpos
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  exact pos_of_mul_pos_left (by simpa using hpos : 0 < cellMean m n * (n : ℝ)) hnr.le

private lemma tendsto_log_div_cellMean_atTop {m : ℕ → ℕ}
    (hPoisson : Tendsto (fun n : ℕ ↦ cellMean m n / Real.log (n : ℝ)) atTop (𝓝 0))
    (hDelta : ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦ cellMean m n * (n : ℝ) ^ δ) atTop atTop) :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / cellMean m n) atTop atTop := by
  have hinv : Tendsto (fun n : ℕ ↦ (cellMean m n / Real.log (n : ℝ))⁻¹) atTop atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hPoisson, ?_⟩)
    filter_upwards [eventually_ge_atTop 2, eventually_cellMean_pos_of_delta hDelta] with n hn hlam
    exact div_pos hlam (Real.log_pos (by exact_mod_cast hn))
  exact hinv.congr fun n ↦ inv_div _ _

private lemma tendsto_scale_log_div_cellMean_atTop {m : ℕ → ℕ}
    (hPoisson : Tendsto (fun n : ℕ ↦ cellMean m n / Real.log (n : ℝ)) atTop (𝓝 0))
    (hDelta : ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦ cellMean m n * (n : ℝ) ^ δ) atTop atTop)
    {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun n : ℕ ↦ β * Real.log (n : ℝ) / cellMean m n) atTop atTop := by
  simpa [mul_div_assoc] using (tendsto_log_div_cellMean_atTop hPoisson hDelta).const_mul_atTop hβ

private lemma tendsto_y_div_log_y_atTop {α : Type*} {l : Filter α} {y : α → ℝ}
    (hy : Tendsto y l atTop) : Tendsto (fun n ↦ y n / Real.log (y n)) l atTop := by
  have hsub : Tendsto (fun x : ℝ ↦ (Real.log x / x)⁻¹) atTop atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨tendsto_log_div_id_atTop, ?_⟩)
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_pos (Real.log_pos hx) (zero_lt_one.trans hx)
  exact (hsub.comp hy).congr fun n ↦ inv_div _ _

private lemma tendsto_log_y_div_log_y_eq_one {α : Type*} {l : Filter α} {y : α → ℝ}
    (hy : Tendsto y l atTop) :
    Tendsto (fun n ↦ Real.log (y n / Real.log (y n)) / Real.log (y n)) l (𝓝 1) := by
  have hlogy : Tendsto (fun n ↦ Real.log (y n)) l atTop := Real.tendsto_log_atTop.comp hy
  have hsub : Tendsto (fun n ↦ 1 - Real.log (Real.log (y n)) / Real.log (y n)) l (𝓝 1) := by
    simpa only [Function.comp_def, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_log_div_id_atTop.comp hlogy)
  refine hsub.congr' ?_
  filter_upwards [hy.eventually_gt_atTop 1, hlogy.eventually_gt_atTop 0] with n hyn hly
  rw [Real.log_div (zero_lt_one.trans hyn).ne' hly.ne', sub_div, div_self hly.ne']

private lemma tendsto_log_y_div_log_n_zero {m : ℕ → ℕ}
    (hPoisson : Tendsto (fun n : ℕ ↦ cellMean m n / Real.log (n : ℝ)) atTop (𝓝 0))
    (hDelta : ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦ cellMean m n * (n : ℝ) ^ δ) atTop atTop)
    {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun n : ℕ ↦ Real.log (β * Real.log (n : ℝ) / cellMean m n) / Real.log (n : ℝ))
      atTop (𝓝 0) := by
  have hy := tendsto_scale_log_div_cellMean_atTop hPoisson hDelta hβ
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ := ε / 3; have hδ : 0 < δ := by dsimp [δ]; linarith
  have hlog_pow : Tendsto (fun n : ℕ ↦ β * Real.log (n : ℝ) / (n : ℝ) ^ δ) atTop (𝓝 0) := by
    simpa [mul_div_assoc, Function.comp_def] using
      (((isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).const_mul β)
  have hev : ∀ᶠ n : ℕ in atTop,
      dist (Real.log (β * Real.log (n : ℝ) / cellMean m n) / Real.log (n : ℝ)) 0 < ε := by
    filter_upwards [eventually_ge_atTop 2, hy.eventually_ge_atTop 1,
      (hDelta δ hδ).eventually_ge_atTop 1,
      (tendsto_order.mp hlog_pow).2 1 zero_lt_one] with n hn hy1 hd1 hlp1
    have hnr_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hpow_pos : 0 < (n : ℝ) ^ δ := Real.rpow_pos_of_pos hnr_pos δ
    have hlam_pos : 0 < cellMean m n := pos_of_mul_pos_left (zero_lt_one.trans_le hd1) hpow_pos.le
    have hinv_le : (cellMean m n)⁻¹ ≤ (n : ℝ) ^ δ := by
      rw [inv_le_comm₀ hlam_pos hpow_pos]
      calc ((n : ℝ) ^ δ)⁻¹ = (1 : ℝ) / (n : ℝ) ^ δ := (one_div _).symm
        _ ≤ (cellMean m n * (n : ℝ) ^ δ) / (n : ℝ) ^ δ :=
            div_le_div_of_nonneg_right hd1 hpow_pos.le
        _ = cellMean m n := mul_div_cancel_right₀ _ hpow_pos.ne'
    have h2 : β * Real.log (n : ℝ) ≤ (n : ℝ) ^ δ :=
      ((div_lt_iff₀ hpow_pos).mp hlp1).le.trans_eq (one_mul _)
    have hy_le : β * Real.log (n : ℝ) / cellMean m n ≤ (n : ℝ) ^ (2 * δ) := by
      calc β * Real.log (n : ℝ) / cellMean m n = (β * Real.log (n : ℝ)) * (cellMean m n)⁻¹ :=
            div_eq_mul_inv _ _
        _ ≤ (n : ℝ) ^ δ * (n : ℝ) ^ δ := mul_le_mul h2 hinv_le (by positivity) hpow_pos.le
        _ = (n : ℝ) ^ (2 * δ) := by rw [← Real.rpow_add hnr_pos, two_mul]
    have hlogy_le : Real.log (β * Real.log (n : ℝ) / cellMean m n) ≤ (2 * δ) * Real.log (n : ℝ) :=
      (Real.log_le_log (zero_lt_one.trans_le hy1) hy_le).trans_eq (Real.log_rpow hnr_pos (2 * δ))
    have hlt_eps : (2 * δ) * Real.log (n : ℝ) < ε * Real.log (n : ℝ) :=
      mul_lt_mul_of_pos_right (by dsimp [δ]; linarith) hlog_pos
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.log_nonneg hy1) hlog_pos.le),
      div_lt_iff₀ hlog_pos]
    exact hlogy_le.trans_lt hlt_eps
  exact eventually_atTop.mp hev

private lemma tendsto_log_scale_div_log_y_eq_one {m : ℕ → ℕ}
    (hPoisson : Tendsto (fun n : ℕ ↦ cellMean m n / Real.log (n : ℝ)) atTop (𝓝 0))
    (hDelta : ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦ cellMean m n * (n : ℝ) ^ δ) atTop atTop)
    {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ) / cellMean m n) /
      Real.log (β * Real.log (n : ℝ) / cellMean m n)) atTop (𝓝 1) := by
  have hx := tendsto_log_div_cellMean_atTop hPoisson hDelta
  have hlogx : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ) / cellMean m n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hx
  have hdenom : Tendsto (fun n : ℕ ↦
      1 + Real.log β / Real.log (Real.log (n : ℝ) / cellMean m n)) atTop (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop hlogx)
  have hquot : Tendsto (fun n : ℕ ↦
      1 / (1 + Real.log β / Real.log (Real.log (n : ℝ) / cellMean m n))) atTop (𝓝 1) := by
    have h0 := (tendsto_const_nhds (x := (1 : ℝ))).div hdenom one_ne_zero
    rw [div_one] at h0; exact h0
  refine hquot.congr' ?_
  filter_upwards [hx.eventually_gt_atTop 1, hlogx.eventually_gt_atTop 0] with n hxn hlx
  have hx0 : Real.log (n : ℝ) / cellMean m n ≠ 0 := (zero_lt_one.trans hxn).ne'
  have hrew : β * Real.log (n : ℝ) / cellMean m n = β * (Real.log (n : ℝ) / cellMean m n) := by ring
  rw [hrew, Real.log_mul hβ.ne' hx0]; field_simp [hlx.ne']; ring

private lemma eventually_quasiPoissonScale_ge_one {m : ℕ → ℕ}
    (hPoisson : Tendsto (fun n : ℕ ↦ cellMean m n / Real.log (n : ℝ)) atTop (𝓝 0))
    (hDelta : ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦ cellMean m n * (n : ℝ) ^ δ) atTop atTop) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ quasiPoissonScale m n := by
  have hy0 := tendsto_log_y_div_log_n_zero hPoisson hDelta zero_lt_one
  have hx := tendsto_log_div_cellMean_atTop hPoisson hDelta
  filter_upwards [eventually_ge_atTop 2, hx.eventually_gt_atTop 1,
    (tendsto_order.mp hy0).2 (1 / 2) (by norm_num)] with n hn hx1 hyhalf
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hlogx : 0 < Real.log (Real.log (n : ℝ) / cellMean m n) := Real.log_pos hx1
  simp only [one_mul] at hyhalf; rw [quasiPoissonScale, one_le_div hlogx]
  have hle : Real.log (Real.log (n : ℝ) / cellMean m n) ≤ (1 / 2) * Real.log (n : ℝ) :=
    ((div_lt_iff₀ hlogn).mp hyhalf).le
  linarith

end SparseAsymptoticHelpers

/-! ### Quasi-Poissonian regime (Theorem 5 and Remark 6) -/

section QuasiPoissonRegime

private lemma eventually_integral_prefixSup_le_quasiPoisson {m : ℕ → ℕ}
    (hPoisson : Tendsto (fun n : ℕ ↦ cellMean m n / Real.log (n : ℝ)) atTop (𝓝 0))
    (hDelta : ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦ cellMean m n * (n : ℝ) ^ δ) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∫ X, (prefixSup n n X : ℝ) ∂multinomialMatrixMeasure (m n) n ≤
        (1 + ε) * quasiPoissonScale m n := by
  let β : ℝ := 1 + ε / 2; have hβ : 1 < β := by dsimp [β]; linarith
  have hβ0 : 0 < β := zero_lt_one.trans hβ; let β' : ℝ := (1 + β) / 2
  have hβ'1 : 1 < β' := by dsimp [β', β]; linarith
  have hβ'β : β' < β := by dsimp [β', β]; linarith
  let y : ℕ → ℝ := fun n ↦ β * Real.log (n : ℝ) / cellMean m n
  let r : ℕ → ℝ := fun n ↦ y n / Real.log (y n); let t : ℕ → ℝ := fun n ↦ r n * cellMean m n
  let γ : ℕ → ℝ := fun n ↦ Real.log (r n)
  have hy_top : Tendsto y atTop atTop := tendsto_scale_log_div_cellMean_atTop hPoisson hDelta hβ0
  have hr_top : Tendsto r atTop atTop := tendsto_y_div_log_y_atTop hy_top
  have hγ_top : Tendsto γ atTop atTop := Real.tendsto_log_atTop.comp hr_top
  have hfactor : Tendsto
      (fun n : ℕ ↦ (γ n / Real.log (y n)) * (1 - 1 / γ n + 1 / (r n * γ n))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / γ n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hγ_top
    have h2 : Tendsto (fun n : ℕ ↦ 1 / (r n * γ n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hr_top.atTop_mul_atTop₀ hγ_top)
    simpa only [sub_zero, add_zero, mul_one] using (tendsto_log_y_div_log_y_eq_one hy_top).mul
      (((tendsto_const_nhds (x := (1 : ℝ))).sub h1).add h2)
  have hratio_t : Tendsto (fun n : ℕ ↦ t n / quasiPoissonScale m n) atTop (𝓝 β) := by
    have hlim : Tendsto (fun n : ℕ ↦ β * (Real.log (Real.log (n : ℝ) / cellMean m n) /
        Real.log (β * Real.log (n : ℝ) / cellMean m n))) atTop (𝓝 β) := by
      convert (tendsto_log_scale_div_log_y_eq_one hPoisson hDelta hβ0).const_mul β using 1; ring
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 2, eventually_cellMean_pos_of_delta hDelta,
      hy_top.eventually_gt_atTop 1,
      (tendsto_log_div_cellMean_atTop hPoisson hDelta).eventually_gt_atTop 1]
      with n hn hlam hy1 hx1
    have hlogn : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
    have hlogy : Real.log (y n) ≠ 0 := (Real.log_pos hy1).ne'
    have hlogx : Real.log (Real.log (n : ℝ) / cellMean m n) ≠ 0 := (Real.log_pos hx1).ne'
    dsimp [t, r, y, quasiPoissonScale]; field_simp [hlam.ne', hlogn, hlogy, hlogx]
  have herr_tendsto :
      Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 - β') / γ n) / quasiPoissonScale m n) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - β')) atTop (𝓝 0) := by
      simpa only [show -(β' - 1) = 1 - β' by ring] using
        tendsto_rpow_neg_natCast_nhds_zero (by linarith : 0 < β' - 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow ?_ ?_
    · filter_upwards [hγ_top.eventually_ge_atTop 1,
        eventually_quasiPoissonScale_ge_one hPoisson hDelta] with n hγ1 hq1
      exact div_nonneg (div_nonneg (by positivity) (by linarith)) (by linarith)
    · filter_upwards [hγ_top.eventually_ge_atTop 1,
        eventually_quasiPoissonScale_ge_one hPoisson hDelta] with n hγ1 hq1
      calc ((n : ℝ) ^ (1 - β') / γ n) / quasiPoissonScale m n
          ≤ ((n : ℝ) ^ (1 - β') / 1) / 1 := div_le_div₀ (by positivity)
            (div_le_div_of_nonneg_left (by positivity) zero_lt_one hγ1) zero_lt_one hq1
        _ = (n : ℝ) ^ (1 - β') := by simp
  have hsum_lim : Tendsto (fun n : ℕ ↦ (t n + (n : ℝ) ^ (1 - β') / γ n) / quasiPoissonScale m n)
      atTop (𝓝 β) := by simpa only [add_div, add_zero] using hratio_t.add herr_tendsto
  filter_upwards [eventually_ge_atTop 2, eventually_cellMean_pos_of_delta hDelta,
    hy_top.eventually_gt_atTop 1, hr_top.eventually_gt_atTop 1, hγ_top.eventually_ge_atTop 1,
    eventually_quasiPoissonScale_ge_one hPoisson hDelta,
    (tendsto_order.mp hfactor).1 (β' / β) ((div_lt_one hβ0).mpr hβ'β),
    (tendsto_order.mp hsum_lim).2 (1 + ε) (by dsimp [β]; linarith)]
    with n hn hlam hy1 hr1 hγ1 hq1 hfac hsum_lt
  have hnr_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hlogy : 0 < Real.log (y n) := Real.log_pos hy1
  have hr_pos : 0 < r n := zero_lt_one.trans hr1; have hγ_pos : 0 < γ n := by linarith
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have htail (u : ℝ) (hu : 0 < u) :
      (multinomialMatrixMeasure (m n) n).real {X | t n + u ≤ (prefixSup n n X : ℝ)} ≤
        (n : ℝ) ^ (1 - β') * Real.exp (-γ n * u) := by
    have hset_eq : {X : Fin n → Fin n → ℕ | t n + u ≤ (prefixSup n n X : ℝ)} =
        {X | t n + u ≤ Finset.univ.sup' huniv (fun j ↦ (X ⟨0, by omega⟩ j : ℝ))} := by
      ext X; simp only [Set.mem_ofPred_eq]
      rw [prefixSup_eq_sup' (by omega) le_rfl, cast_finset_sup_nat]
      have hset : rowPrefixFinset n n = Finset.univ := by ext j; simp
      simp [hset]
    rw [hset_eq]
    have hunion := measureReal_sup'_ge_le_mul_binomial huniv
      (fun j ↦ hasLaw_eval_multinomialMatrixMeasure (m n) ⟨0, by omega⟩ j) (t n + u)
    have hbin := binomial_real_ge_le_exp_poisson (m n) (matrixCellProb n) hγ_pos.le (t n + u)
    have hexp_γ : Real.exp (γ n) = r n := Real.exp_log hr_pos
    have hr_def : r n * Real.log (y n) = y n := div_mul_cancel₀ _ hlogy.ne'
    have hy_def : y n * cellMean m n = β * Real.log (n : ℝ) := div_mul_cancel₀ _ hlam.ne'
    have hexp_ident : cellMean m n * (r n * γ n - r n + 1) =
        (β * Real.log (n : ℝ)) * ((γ n / Real.log (y n)) * (1 - 1 / γ n + 1 / (r n * γ n))) := by
      calc cellMean m n * (r n * γ n - r n + 1) = (cellMean m n * r n * Real.log (y n)) *
              ((γ n / Real.log (y n)) * (1 - 1 / γ n + 1 / (r n * γ n))) := by
            field_simp [hlogy.ne', hr_pos.ne', hγ_pos.ne']
        _ = (β * Real.log (n : ℝ)) *
              ((γ n / Real.log (y n)) * (1 - 1 / γ n + 1 / (r n * γ n))) := by
            congr 1
            calc cellMean m n * r n * Real.log (y n)
                = cellMean m n * (r n * Real.log (y n)) := by ring
              _ = y n * cellMean m n := by rw [hr_def]; ring
              _ = β * Real.log (n : ℝ) := hy_def
    have hcoeff_ge : β' * Real.log (n : ℝ) ≤ cellMean m n * (r n * γ n - r n + 1) := by
      rw [hexp_ident]
      have hmul : β' ≤ β * ((γ n / Real.log (y n)) * (1 - 1 / γ n + 1 / (r n * γ n))) := by
        have := (div_le_iff₀ hβ0).mp hfac.le; linarith
      calc β' * Real.log (n : ℝ)
          ≤ (β * ((γ n / Real.log (y n)) * (1 - 1 / γ n + 1 / (r n * γ n)))) * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_right hmul hlogn.le
        _ = (β * Real.log (n : ℝ)) * ((γ n / Real.log (y n)) * (1 - 1 / γ n + 1 / (r n * γ n))) :=
            by ring
    have hexp_le :
        Real.exp ((m n : ℝ) * (matrixCellProb n : ℝ) * (Real.exp (γ n) - 1) - γ n * (t n + u)) ≤
          Real.exp (-β' * Real.log (n : ℝ)) * Real.exp (-γ n * u) := by
      rw [hexp_γ, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      change cellMean m n * (r n - 1) - γ n * (r n * cellMean m n + u) ≤ _; linarith
    calc (multinomialMatrixMeasure (m n) n).real
          {X | t n + u ≤ Finset.univ.sup' huniv (fun j ↦ (X ⟨0, by omega⟩ j : ℝ))}
        ≤ (n : ℝ) * Bin(m n, matrixCellProb n).real {k : ℕ | t n + u ≤ (k : ℝ)} := hunion
      _ ≤ (n : ℝ) * (Real.exp (-β' * Real.log (n : ℝ)) * Real.exp (-γ n * u)) :=
          mul_le_mul_of_nonneg_left (hbin.trans hexp_le) hnr_pos.le
      _ = (n : ℝ) ^ (1 - β') * Real.exp (-γ n * u) := by
          rw [← mul_assoc]; congr 1
          rw [Real.rpow_def_of_pos hnr_pos, sub_eq_add_neg, mul_add, Real.exp_add, mul_one,
            Real.exp_log hnr_pos, mul_comm (Real.log (n : ℝ)) (-β')]
  exact (integral_le_add_div_of_tail_le_exp (integrable_multinomialMatrixMeasure (m n) n _)
    (by positivity) hγ_pos htail).trans ((div_le_iff₀ (by linarith)).mp hsum_lt.le)

private lemma tendsto_binomial_poisson_params_of_quasiPoisson {m : ℕ → ℕ} {k : ℕ → ℕ}
    (hPoisson : Tendsto (fun n : ℕ ↦ cellMean m n / Real.log (n : ℝ)) atTop (𝓝 0))
    (hDelta : ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦ cellMean m n * (n : ℝ) ^ δ) atTop atTop)
    (hk_le_logn : ∀ᶠ n : ℕ in atTop, (k n : ℝ) ≤ Real.log (n : ℝ)) :
    Tendsto (fun n : ℕ ↦ (matrixCellProb n : ℝ) ^ 2 * (m n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (matrixCellProb n : ℝ) * (k n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ ((k n : ℝ) ^ 2) / (m n : ℝ)) atTop (𝓝 0) := by
  refine ⟨?_, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hPoisson
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hnr_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlog_le_n2 : Real.log (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h1 : Real.log (n : ℝ) ≤ (n : ℝ) := (Real.log_le_self hnr_pos.le).trans (by linarith)
      have h2 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      nlinarith
    rw [coe_matrixCellProb_of_one_le (by omega)]
    calc (((n : ℝ) ^ 2)⁻¹) ^ 2 * (m n : ℝ) = cellMean m n / (n : ℝ) ^ 2 := by
          rw [cellMean, coe_matrixCellProb_of_one_le (by omega)]; ring
      _ ≤ cellMean m n / Real.log (n : ℝ) :=
          div_le_div_of_nonneg_left (cellMean_nonneg m n) hlog_pos hlog_le_n2
  · have hlog_sq : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
        simpa only [Function.comp_def] using
          tendsto_log_div_id_atTop.comp tendsto_natCast_atTop_atTop
      simpa only [sq, div_mul_div_comm, mul_one, mul_zero] using
        h1.mul tendsto_one_div_natCast_nhds_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog_sq
      (Eventually.of_forall fun n ↦ mul_nonneg (matrixCellProb n).2.1 (Nat.cast_nonneg _)) ?_
    filter_upwards [eventually_ge_atTop 2, hk_le_logn] with n hn hkl
    rw [coe_matrixCellProb_of_one_le (by omega), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hkl (by positivity)
  · have hlog2_n : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
      have hhalf : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
        simpa only [Function.comp_def] using
          (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp
            tendsto_natCast_atTop_atTop
      have hsq : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) *
          (Real.log (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
        simpa only [mul_zero] using hhalf.mul hhalf
      refine hsq.congr' ?_; filter_upwards [eventually_ge_atTop 1] with n hn
      have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [div_mul_div_comm, ← sq, ← Real.rpow_add hnr]; norm_num
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog2_n
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 2, hk_le_logn,
      (hDelta 1 zero_lt_one).eventually_ge_atTop 1] with n hn hkl hd1
    have hnr_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h1 : (1 : ℝ) ≤ (m n : ℝ) * (matrixCellProb n : ℝ) * (n : ℝ) := by
      dsimp [cellMean] at hd1; simpa using hd1
    have h2 : cellMean m n * (n : ℝ) = (m n : ℝ) / (n : ℝ) := by
      rw [cellMean, coe_matrixCellProb_of_one_le (by omega)]; field_simp [hnr_pos.ne']
    dsimp only [cellMean] at h2; rw [h2, one_le_div hnr_pos] at h1
    exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (Nat.cast_nonneg _) hkl 2) hnr_pos h1

private lemma exp_neg_le_half_poissonPmf {l r : ℝ} {k : ℕ} (hk : 1 ≤ k) (hl : 0 < l)
    (hr : 1 < r) (hk_le : (k : ℝ) ≤ r * l) :
    Real.exp (-(Real.log (2 * Real.exp 1 * (k : ℝ)) + l + (r * l) * Real.log r)) ≤
      (1 / 2) * poissonPmf l k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hlogr_pos : 0 < Real.log r := Real.log_pos hr
  have hpow_ge : (Real.exp 1 / r) ^ k ≤ l ^ k / ((k : ℝ) / Real.exp 1) ^ k := by
    rw [← div_pow]; refine pow_le_pow_left₀ (by positivity) ?_ k
    calc Real.exp 1 / r = (l * Real.exp 1) / (r * l) := by field_simp [hl.ne', hr_pos.ne']
      _ ≤ (l * Real.exp 1) / (k : ℝ) := div_le_div_of_nonneg_left (by positivity) hk_pos hk_le
      _ = l / ((k : ℝ) / Real.exp 1) := by field_simp
  have h1 : (1 / 2) * (Real.exp (-l) * ((Real.exp 1 / r) ^ k) / (Real.exp 1 * (k : ℝ))) ≤
      (1 / 2) * poissonPmf l k := by
    rw [poissonPmf_def]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc Real.exp (-l) * ((Real.exp 1 / r) ^ k) / (Real.exp 1 * (k : ℝ))
        ≤ Real.exp (-l) * (l ^ k / ((k : ℝ) / Real.exp 1) ^ k) / (Real.exp 1 * (k : ℝ)) := by
          gcongr
      _ = Real.exp (-l) * l ^ k / (Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) := by ring
      _ ≤ Real.exp (-l) * l ^ k / (k.factorial : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos _))
            (factorial_le_exp_mul_self_mul_pow_div_exp hk)
  have h2 : Real.exp (-(Real.log (2 * Real.exp 1 * (k : ℝ)) + l + (r * l) * Real.log r)) ≤
      (1 / 2) * (Real.exp (-l) * ((Real.exp 1 / r) ^ k) / (Real.exp 1 * (k : ℝ))) := by
    have hexp_pow : (Real.exp 1 / r) ^ k = Real.exp ((k : ℝ) * (1 - Real.log r)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity),
        Real.log_div (Real.exp_pos 1).ne' hr_pos.ne', Real.log_exp, mul_comm]
    have hinv_eq : (1 / 2 : ℝ) / (Real.exp 1 * (k : ℝ)) =
        Real.exp (-Real.log (2 * Real.exp 1 * (k : ℝ))) := by
      rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
    have hprod_eq : (1 / 2 : ℝ) * (Real.exp (-l) *
        Real.exp ((k : ℝ) * (1 - Real.log r)) / (Real.exp 1 * (k : ℝ))) =
        ((1 / 2 : ℝ) / (Real.exp 1 * (k : ℝ))) *
          (Real.exp (-l) * Real.exp ((k : ℝ) * (1 - Real.log r))) := by ring
    rw [hexp_pow, hprod_eq, hinv_eq, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hk_logr : (k : ℝ) * Real.log r ≤ (r * l) * Real.log r :=
      mul_le_mul_of_nonneg_right hk_le hlogr_pos.le
    nlinarith
  exact h2.trans h1

private lemma eventually_le_integral_prefixSup_quasiPoisson {m : ℕ → ℕ}
    (hPoisson : Tendsto (fun n : ℕ ↦ cellMean m n / Real.log (n : ℝ)) atTop (𝓝 0))
    (hDelta : ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦ cellMean m n * (n : ℝ) ^ δ) atTop atTop)
    {v : ℕ → ℕ} (hv_bounds : ∀ᶠ n : ℕ in atTop, 1 ≤ v n ∧ v n ≤ n)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hv_ge : ∀ᶠ n : ℕ in atTop, c₀ * (n : ℝ) ≤ (v n : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (1 - ε) * quasiPoissonScale m n ≤
        ∫ X, (prefixSup n (v n) X : ℝ) ∂multinomialMatrixMeasure (m n) n := by
  let β : ℝ := max (1 - ε / 2) (1 / 2)
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hβ1 : β < 1 := max_lt (by linarith) (by norm_num)
  have h1ε_lt_β : 1 - ε < β := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  let β' : ℝ := (β + 1) / 2; have hββ' : β < β' := by dsimp [β']; linarith
  have hβ'1 : β' < 1 := by dsimp [β']; linarith
  let y : ℕ → ℝ := fun n ↦ β * Real.log (n : ℝ) / cellMean m n
  let r : ℕ → ℝ := fun n ↦ y n / Real.log (y n); let k : ℕ → ℕ := fun n ↦ ⌊r n * cellMean m n⌋₊
  have hy_top : Tendsto y atTop atTop := tendsto_scale_log_div_cellMean_atTop hPoisson hDelta hβ0
  have hr_top : Tendsto r atTop atTop := tendsto_y_div_log_y_atTop hy_top
  have hlogy_div_logn := tendsto_log_y_div_log_n_zero hPoisson hDelta hβ0
  have hrc_top : Tendsto (fun n : ℕ ↦ r n * cellMean m n) atTop atTop := by
    have hinv : Tendsto (fun n : ℕ ↦ β * (Real.log (y n) / Real.log (n : ℝ))⁻¹) atTop atTop := by
      refine (tendsto_inv_nhdsGT_zero.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hlogy_div_logn, ?_⟩)).const_mul_atTop hβ0
      filter_upwards [eventually_ge_atTop 2, hy_top.eventually_gt_atTop 1] with n hn hy1
      exact div_pos (Real.log_pos hy1) (Real.log_pos (by exact_mod_cast hn))
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 2, eventually_cellMean_pos_of_delta hDelta,
      hy_top.eventually_gt_atTop 1] with n hn hlam hy1
    have hlogn : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
    have hlogy : Real.log (y n) ≠ 0 := (Real.log_pos hy1).ne'
    dsimp [r, y]; field_simp [hlam.ne', hlogn, hlogy]
  have hk_top : Tendsto k atTop atTop := by
    rw [tendsto_atTop]; intro B
    filter_upwards [hrc_top.eventually_ge_atTop (B : ℝ)] with n hn; exact Nat.le_floor hn
  have hk_div_rc : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (r n * cellMean m n)) atTop (𝓝 1) := by
    have hsub : Tendsto (fun n : ℕ ↦ 1 - (r n * cellMean m n)⁻¹) atTop (𝓝 1) := by
      simpa only [Function.comp_def, sub_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp hrc_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub tendsto_const_nhds ?_ ?_
    · filter_upwards [hrc_top.eventually_gt_atTop 0] with n hrc
      rw [le_div_iff₀ hrc, sub_mul, one_mul, inv_mul_cancel₀ hrc.ne']
      exact (Nat.sub_one_lt_floor (r n * cellMean m n)).le
    · filter_upwards [hrc_top.eventually_gt_atTop 0] with n hrc
      exact (div_le_one hrc).mpr (Nat.floor_le hrc.le)
  have hrc_div_q :
      Tendsto (fun n : ℕ ↦ (r n * cellMean m n) / quasiPoissonScale m n) atTop (𝓝 β) := by
    have hlim : Tendsto (fun n : ℕ ↦ β * (Real.log (Real.log (n : ℝ) / cellMean m n) /
        Real.log (β * Real.log (n : ℝ) / cellMean m n))) atTop (𝓝 β) := by
      convert (tendsto_log_scale_div_log_y_eq_one hPoisson hDelta hβ0).const_mul β using 1; ring
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 2, eventually_cellMean_pos_of_delta hDelta,
      hy_top.eventually_gt_atTop 1,
      (tendsto_log_div_cellMean_atTop hPoisson hDelta).eventually_gt_atTop 1]
      with n hn hlam hy1 hx1
    have hlogn : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
    have hlogy : Real.log (y n) ≠ 0 := (Real.log_pos hy1).ne'
    have hlogx : Real.log (Real.log (n : ℝ) / cellMean m n) ≠ 0 := (Real.log_pos hx1).ne'
    dsimp [r, y, quasiPoissonScale]; field_simp [hlam.ne', hlogn, hlogy, hlogx]
  have hk_div_q : Tendsto (fun n : ℕ ↦ (k n : ℝ) / quasiPoissonScale m n) atTop (𝓝 β) := by
    have hmul : Tendsto (fun n : ℕ ↦ ((k n : ℝ) / (r n * cellMean m n)) *
        ((r n * cellMean m n) / quasiPoissonScale m n)) atTop (𝓝 β) := by
      simpa only [one_mul] using hk_div_rc.mul hrc_div_q
    refine hmul.congr' ?_
    filter_upwards [hrc_top.eventually_gt_atTop 0] with n hrc; exact div_mul_div_cancel₀ hrc.ne'
  have hk_le_logn : ∀ᶠ n : ℕ in atTop, (k n : ℝ) ≤ Real.log (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 2, eventually_cellMean_pos_of_delta hDelta,
      hy_top.eventually_gt_atTop (Real.exp 1)] with n hn hlam hy_exp
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hlogy1 : 1 ≤ Real.log (y n) := by simpa using Real.log_le_log (Real.exp_pos 1) hy_exp.le
    calc (k n : ℝ) ≤ r n * cellMean m n := Nat.floor_le (by positivity)
      _ = β * Real.log (n : ℝ) / Real.log (y n) := by
          dsimp [r, y]; field_simp [hlam.ne', (zero_lt_one.trans_le hlogy1).ne']
      _ ≤ 1 * Real.log (n : ℝ) / 1 := div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_right hβ1.le hlogn.le) zero_lt_one hlogy1
      _ = Real.log (n : ℝ) := by ring
  obtain ⟨hp2m, hpk, hk2m⟩ :=
    tendsto_binomial_poisson_params_of_quasiPoisson hPoisson hDelta hk_le_logn
  have hpois_equiv := tendsto_binomial_real_singleton_div_poissonPmf hp2m hpk hk2m
    ((eventually_cellMean_pos_of_delta hDelta).mono fun _ h ↦ Or.inl h)
  have hexp_term : Tendsto (fun n : ℕ ↦ (Real.log (2 * Real.exp 1 * (k n : ℝ)) + cellMean m n +
        (r n * cellMean m n) * Real.log (r n)) / Real.log (n : ℝ)) atTop (𝓝 β) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.log (2 * Real.exp 1 * (k n : ℝ)) / Real.log (n : ℝ))
        atTop (𝓝 0) := by
      have hlog_log :
          Tendsto (fun n : ℕ ↦ Real.log (2 * Real.exp 1 * Real.log (n : ℝ)) / Real.log (n : ℝ))
            atTop (𝓝 0) := by
        have h0 : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
            atTop (𝓝 0) := by
          simpa only [Function.comp_def] using tendsto_log_div_id_atTop.comp
            (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
        have hconst : Tendsto (fun n : ℕ ↦ Real.log (2 * Real.exp 1) / Real.log (n : ℝ))
            atTop (𝓝 0) := by
          simpa only [Function.comp_def] using tendsto_const_nhds.div_atTop
            (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
        refine (by simpa only [add_zero] using hconst.add h0 :
          Tendsto (fun n : ℕ ↦ Real.log (2 * Real.exp 1) / Real.log (n : ℝ) +
            Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0)).congr' ?_
        filter_upwards [eventually_ge_atTop 2] with n hn
        have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
        rw [Real.log_mul (by positivity) hlogn.ne', add_div]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog_log ?_ ?_
      · filter_upwards [eventually_ge_atTop 2, hk_top.eventually_ge_atTop 1] with n hn hk1
        have hk_pos : (1 : ℝ) ≤ (k n : ℝ) := by exact_mod_cast hk1
        exact div_nonneg (Real.log_nonneg (by nlinarith [Real.one_le_exp zero_le_one]))
          (Real.log_pos (by exact_mod_cast hn)).le
      · filter_upwards [eventually_ge_atTop 2, hk_top.eventually_ge_atTop 1, hk_le_logn]
          with n hn hk1 hkl
        have hk_pos : (0 : ℝ) < (k n : ℝ) := by exact_mod_cast hk1
        exact div_le_div_of_nonneg_right
          (Real.log_le_log (by positivity) (by gcongr)) (Real.log_pos (by exact_mod_cast hn)).le
    have h3 : Tendsto (fun n : ℕ ↦ ((r n * cellMean m n) * Real.log (r n)) / Real.log (n : ℝ))
        atTop (𝓝 β) := by
      have hmul : Tendsto (fun n : ℕ ↦ β * (Real.log (r n) / Real.log (y n))) atTop (𝓝 β) := by
        simpa only [mul_one] using (tendsto_log_y_div_log_y_eq_one hy_top).const_mul β
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 2, eventually_cellMean_pos_of_delta hDelta,
        hy_top.eventually_gt_atTop 1] with n hn hlam hy1
      have hlogn : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
      have hlogy : Real.log (y n) ≠ 0 := (Real.log_pos hy1).ne'
      dsimp [r, y]; field_simp [hlam.ne', hlogn, hlogy]
    simpa only [add_div, zero_add] using (h1.add hPoisson).add h3
  have hprod_lim : Tendsto (fun n : ℕ ↦ ((k n : ℝ) / quasiPoissonScale m n) *
        (1 - Real.exp (-(v n : ℝ) * Bin(m n, matrixCellProb n).real (Set.Ici (k n)))))
        atTop (𝓝 β) := by
    have h2 : Tendsto (fun n : ℕ ↦
        1 - Real.exp (-(v n : ℝ) * Bin(m n, matrixCellProb n).real (Set.Ici (k n))))
        atTop (𝓝 1) := by
      have hexp0 : Tendsto (fun n : ℕ ↦
          Real.exp (-(v n : ℝ) * Bin(m n, matrixCellProb n).real (Set.Ici (k n))))
          atTop (𝓝 0) := by
        have harg : Tendsto (fun n : ℕ ↦
            -(v n : ℝ) * Bin(m n, matrixCellProb n).real (Set.Ici (k n))) atTop atBot := by
          have hpos_arg : Tendsto (fun n : ℕ ↦ c₀ * (n : ℝ) ^ (1 - β')) atTop atTop :=
            (tendsto_rpow_pos_natCast_atTop (by linarith : 0 < 1 - β')).const_mul_atTop hc₀
          refine tendsto_atBot_mono' atTop ?_ (tendsto_neg_atTop_atBot.comp hpos_arg)
          filter_upwards [eventually_ge_atTop 2, eventually_cellMean_pos_of_delta hDelta,
            hy_top.eventually_gt_atTop 1, hr_top.eventually_gt_atTop 1,
            hk_top.eventually_ge_atTop 1, hv_ge,
            (tendsto_order.mp hpois_equiv).1 (1 / 2) (by norm_num),
            (tendsto_order.mp hexp_term).2 β' hββ']
            with n hn hlam hy1 hr1 hk1 hv_lo hbin_lo hexp_hi
          have hnr_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
          have hpois_pos : 0 < poissonPmf (cellMean m n) (k n) := poissonPmf_pos (Or.inl hlam)
          have hpois_ge := exp_neg_le_half_poissonPmf hk1 hlam hr1 (Nat.floor_le (by positivity))
          have hbin_ge : (n : ℝ) ^ (-β') ≤ Bin(m n, matrixCellProb n).real (Set.Ici (k n)) := by
            have h1 : (1 / 2) * poissonPmf (cellMean m n) (k n) ≤
                Bin(m n, matrixCellProb n).real {k n} := (le_div_iff₀ hpois_pos).mp hbin_lo.le
            have h2 : Bin(m n, matrixCellProb n).real {k n} ≤
                Bin(m n, matrixCellProb n).real (Set.Ici (k n)) :=
              measureReal_mono (Set.singleton_subset_iff.mpr (Set.mem_Ici.mpr le_rfl))
            have h3 : (n : ℝ) ^ (-β') ≤
                Real.exp (-(Real.log (2 * Real.exp 1 * (k n : ℝ)) + cellMean m n +
                  (r n * cellMean m n) * Real.log (r n))) := by
              rw [Real.rpow_def_of_pos hnr_pos, mul_comm (Real.log (n : ℝ)) (-β')]
              refine Real.exp_le_exp.mpr ?_; have hle := (div_le_iff₀ hlogn).mp hexp_hi.le; linarith
            exact h3.trans (hpois_ge.trans (h1.trans h2))
          have hprod_ge : c₀ * (n : ℝ) ^ (1 - β') ≤
              (v n : ℝ) * Bin(m n, matrixCellProb n).real (Set.Ici (k n)) := by
            calc c₀ * (n : ℝ) ^ (1 - β') = (c₀ * (n : ℝ)) * (n : ℝ) ^ (-β') := by
                  rw [mul_assoc]; congr 1
                  rw [sub_eq_add_neg, Real.rpow_add hnr_pos, Real.rpow_one]
              _ ≤ (v n : ℝ) * Bin(m n, matrixCellProb n).real (Set.Ici (k n)) :=
                  mul_le_mul hv_lo hbin_ge (by positivity) (Nat.cast_nonneg _)
          change -(v n : ℝ) * Bin(m n, matrixCellProb n).real (Set.Ici (k n)) ≤
            -(c₀ * (n : ℝ) ^ (1 - β'))
          linarith
        simpa only [Function.comp_def] using Real.tendsto_exp_atBot.comp harg
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp0
    simpa only [mul_one] using hk_div_q.mul h2
  filter_upwards [eventually_ge_atTop 2, hv_bounds,
    eventually_quasiPoissonScale_ge_one hPoisson hDelta,
    (tendsto_order.mp hprod_lim).1 (1 - ε) h1ε_lt_β]
    with n hn ⟨hv1, hvn⟩ hq1 hprod_gt
  have huniv_v : (Finset.univ : Finset (Fin (v n))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let Y : Fin (v n) → (Fin n → Fin n → ℕ) → ℕ := fun j X ↦ X ⟨0, by omega⟩ (Fin.castLE hvn j)
  have hna : IsNegAssociated Y (multinomialMatrixMeasure (m n) n) :=
    IsNegAssociated.reindex (isNegAssociated_row_multinomialMatrixMeasure (m n) ⟨0, by omega⟩)
      (Fin.castLE_injective hvn)
  have hlaw (j : Fin (v n)) :
      HasLaw (Y j) Bin(m n, matrixCellProb n) (multinomialMatrixMeasure (m n) n) :=
    hasLaw_eval_multinomialMatrixMeasure (m n) ⟨0, by omega⟩ (Fin.castLE hvn j)
  have hlow := le_integral_sup_of_isNegAssociated_binomial huniv_v hna hlaw
    (Nat.cast_nonneg (k n)) le_rfl
  dsimp only [Y] at hlow
  simp_rw [sup'_castLE_eq_prefixSup hv1 hvn huniv_v] at hlow
  calc (1 - ε) * quasiPoissonScale m n ≤ ((k n : ℝ) / quasiPoissonScale m n *
          (1 - Real.exp (-(v n : ℝ) * Bin(m n, matrixCellProb n).real (Set.Ici (k n))))) *
          quasiPoissonScale m n := mul_le_mul_of_nonneg_right hprod_gt.le (by linarith)
    _ = (k n : ℝ) *
          (1 - Real.exp (-(v n : ℝ) * Bin(m n, matrixCellProb n).real (Set.Ici (k n)))) := by
        field_simp [(by linarith : quasiPoissonScale m n ≠ 0)]
    _ ≤ ∫ X, (prefixSup n (v n) X : ℝ) ∂multinomialMatrixMeasure (m n) n := hlow

/-- **Theorem 5** for `multinomialMatrixMeasure`: in the quasi-Poissonian
regime $m_n p_n / \log n \to 0$ (`\eqref{Poisson}`) and $m_n p_n n^\delta \to \infty$ for every
$\delta > 0$ (`\eqref{delta}`),
$\lim_{n \to \infty} \frac{\mathbb{E}[\max_\sigma \sum_{i=1}^n X_{i, \sigma(i)}]}
{n \log n / \log((\log n) / (m_n p_n))} = 1$. -/
theorem tendsto_integral_maxAssignment_div_quasiPoisson {m : ℕ → ℕ}
    (hPoisson : Tendsto (fun n : ℕ ↦ (m n : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ))
      atTop (𝓝 0))
    (hDelta : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n : ℕ ↦ (m n : ℝ) * (matrixCellProb n : ℝ) * (n : ℝ) ^ δ) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (∫ X, maxAssignment X ∂multinomialMatrixMeasure (m n) n) /
        ((n : ℝ) * Real.log (n : ℝ) /
          Real.log (Real.log (n : ℝ) / ((m n : ℝ) * (matrixCellProb n : ℝ)))))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let η : ℝ := min (ε / 2) (1 / 2)
  have hη : 0 < η := lt_min (half_pos hε) (by norm_num)
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let δ : ℝ := η / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδ1 : δ < 1 := by dsimp [δ]; linarith
  let v : ℕ → ℕ := fun n ↦ ⌊δ * (n : ℝ)⌋₊
  have hv_all := eventually_floor_mul_bounds_four hδ hδ1
  have hev : ∀ᶠ n : ℕ in atTop,
      dist ((∫ X, maxAssignment X ∂multinomialMatrixMeasure (m n) n) /
        ((n : ℝ) * quasiPoissonScale m n)) 1 < ε := by
    filter_upwards [eventually_ge_atTop 2, hv_all,
      eventually_quasiPoissonScale_ge_one hPoisson hDelta,
      eventually_integral_prefixSup_le_quasiPoisson hPoisson hDelta hη,
      eventually_le_integral_prefixSup_quasiPoisson hPoisson hDelta
        (hv_all.mono fun _ h ↦ ⟨h.1, h.2.1⟩) (half_pos hδ)
        (hv_all.mono fun _ h ↦ h.2.2.1) (show 0 < η / 4 by linarith)]
      with n hn ⟨hv1, hvn, _, hnv_ge⟩ hq1 hup hlow
    have hnr_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hq_pos : 0 < quasiPoissonScale m n := by linarith
    have hdenom_pos : 0 < (n : ℝ) * quasiPoissonScale m n := mul_pos hnr_pos hq_pos
    have hub : (∫ X, maxAssignment X ∂multinomialMatrixMeasure (m n) n) /
        ((n : ℝ) * quasiPoissonScale m n) ≤ 1 + η := by
      rw [div_le_iff₀ hdenom_pos]
      calc ∫ X, maxAssignment X ∂multinomialMatrixMeasure (m n) n
          ≤ (n : ℝ) * ∫ X, (prefixSup n n X : ℝ) ∂multinomialMatrixMeasure (m n) n :=
            integral_maxAssignment_le_mul_integral_prefixSup (m n) (by omega)
        _ ≤ (n : ℝ) * ((1 + η) * quasiPoissonScale m n) :=
            mul_le_mul_of_nonneg_left hup hnr_pos.le
        _ = (1 + η) * ((n : ℝ) * quasiPoissonScale m n) := by ring
    have hlb : 1 - η ≤ (∫ X, maxAssignment X ∂multinomialMatrixMeasure (m n) n) /
        ((n : ℝ) * quasiPoissonScale m n) := by
      rw [le_div_iff₀ hdenom_pos]
      have hcoef : 1 - η ≤ (1 - δ) * (1 - η / 4) := by dsimp [δ]; nlinarith
      calc (1 - η) * ((n : ℝ) * quasiPoissonScale m n)
          ≤ ((1 - δ) * (1 - η / 4)) * ((n : ℝ) * quasiPoissonScale m n) :=
            mul_le_mul_of_nonneg_right hcoef hdenom_pos.le
        _ = ((1 - δ) * (n : ℝ)) * ((1 - η / 4) * quasiPoissonScale m n) := by ring
        _ ≤ ((n - v n + 1 : ℕ) : ℝ) *
              (∫ X, (prefixSup n (v n) X : ℝ) ∂multinomialMatrixMeasure (m n) n) :=
            mul_le_mul hnv_ge hlow (mul_nonneg (by linarith) hq_pos.le) (Nat.cast_nonneg _)
        _ ≤ ∫ X, maxAssignment X ∂multinomialMatrixMeasure (m n) n :=
            mul_integral_prefixSup_le_integral_maxAssignment (m n) hv1 hvn
    rw [Real.dist_eq, abs_lt]
    have hη_le : η ≤ ε / 2 := min_le_left _ _
    exact ⟨by linarith, by linarith⟩
  dsimp only [quasiPoissonScale, cellMean] at hev
  exact eventually_atTop.mp (hev.mono fun n hn ↦ by simpa only [mul_div_assoc] using hn)

/-- **Theorem 5** for general random matrices `X n` satisfying
`HasMultinomialMatrixLaw (m n) n (X n) (P n)`. -/
theorem HasMultinomialMatrixLaw.tendsto_integral_maxAssignment_div_quasiPoisson {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X : ∀ n, Ω n → Fin n → Fin n → ℕ} {m : ℕ → ℕ}
    (hX : ∀ n, HasMultinomialMatrixLaw (m n) n (X n) (P n))
    (hPoisson : Tendsto (fun n : ℕ ↦ (m n : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ))
      atTop (𝓝 0))
    (hDelta : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n : ℕ ↦ (m n : ℝ) * (matrixCellProb n : ℝ) * (n : ℝ) ^ δ) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (∫ ω, maxAssignment (X n ω) ∂P n) /
        ((n : ℝ) * Real.log (n : ℝ) /
          Real.log (Real.log (n : ℝ) / ((m n : ℝ) * (matrixCellProb n : ℝ)))))
      atTop (𝓝 1) :=
  (Papers.arxiv_2209_05028.tendsto_integral_maxAssignment_div_quasiPoisson hPoisson hDelta).congr
    fun n ↦ by rw [(hX n).integral_eq maxAssignment]

/-- **Remark 6**: in the quasi-Poissonian regime, if additionally
$\log(m_n p_n) / \log \log n \to 0$, then
$\lim_{n \to \infty} \frac{\mathbb{E}[\max_\sigma \sum_{i=1}^n X_{i, \sigma(i)}]}
{n \log n / \log \log n} = 1$. -/
theorem tendsto_integral_maxAssignment_div_quasiPoisson_constIntensity {m : ℕ → ℕ}
    (hPoisson : Tendsto (fun n : ℕ ↦ (m n : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ))
      atTop (𝓝 0))
    (hDelta : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n : ℕ ↦ (m n : ℝ) * (matrixCellProb n : ℝ) * (n : ℝ) ^ δ) atTop atTop)
    (hLog : Tendsto (fun n : ℕ ↦
      Real.log ((m n : ℝ) * (matrixCellProb n : ℝ)) / Real.log (Real.log (n : ℝ)))
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (∫ X, maxAssignment X ∂multinomialMatrixMeasure (m n) n) /
        ((n : ℝ) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))))
      atTop (𝓝 1) := by
  have hT5 := tendsto_integral_maxAssignment_div_quasiPoisson (m := m) hPoisson hDelta
  have hloglog_top : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hratio : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) /
        Real.log (Real.log (n : ℝ) / ((m n : ℝ) * (matrixCellProb n : ℝ)))) atTop (𝓝 1) := by
    have hdenom : Tendsto (fun n : ℕ ↦
        1 - Real.log ((m n : ℝ) * (matrixCellProb n : ℝ)) / Real.log (Real.log (n : ℝ)))
        atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hLog
    have hquot : Tendsto (fun n : ℕ ↦
        1 / (1 - Real.log ((m n : ℝ) * (matrixCellProb n : ℝ)) / Real.log (Real.log (n : ℝ))))
        atTop (𝓝 1) := by
      have h0 := (tendsto_const_nhds (x := (1 : ℝ))).div hdenom one_ne_zero
      rw [div_one] at h0; exact h0
    refine hquot.congr' ?_
    filter_upwards [eventually_ge_atTop 2, eventually_cellMean_pos_of_delta hDelta,
      (tendsto_log_div_cellMean_atTop hPoisson hDelta).eventually_gt_atTop 1,
      hloglog_top.eventually_gt_atTop 0] with n hn hlam hx1 hll
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hlogx : Real.log (Real.log (n : ℝ) / cellMean m n) ≠ 0 := (Real.log_pos hx1).ne'
    change 1 / (1 - Real.log (cellMean m n) / Real.log (Real.log (n : ℝ))) =
      Real.log (Real.log (n : ℝ)) / Real.log (Real.log (n : ℝ) / cellMean m n)
    rw [Real.log_div hlogn.ne' hlam.ne'] at hlogx ⊢; field_simp [hll.ne', hlogx]
  have hprod : Tendsto (fun n : ℕ ↦
      ((∫ X, maxAssignment X ∂multinomialMatrixMeasure (m n) n) /
        ((n : ℝ) * Real.log (n : ℝ) /
          Real.log (Real.log (n : ℝ) / ((m n : ℝ) * (matrixCellProb n : ℝ))))) *
      (Real.log (Real.log (n : ℝ)) /
        Real.log (Real.log (n : ℝ) / ((m n : ℝ) * (matrixCellProb n : ℝ))))) atTop (𝓝 1) := by
    simpa only [mul_one] using hT5.mul hratio
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_log_div_cellMean_atTop hPoisson hDelta).eventually_gt_atTop 1,
    hloglog_top.eventually_gt_atTop 0] with n hn hx1 hll
  have hnr0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hlogn0 : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
  have hlogx0 : Real.log (Real.log (n : ℝ) / cellMean m n) ≠ 0 := (Real.log_pos hx1).ne'
  change (∫ X, maxAssignment X ∂multinomialMatrixMeasure (m n) n) /
      ((n : ℝ) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ) / cellMean m n)) *
    (Real.log (Real.log (n : ℝ)) / Real.log (Real.log (n : ℝ) / cellMean m n)) = _
  field_simp [hnr0, hlogn0, hlogx0, hll.ne']

/-- **Remark 6** for general random matrices `X n` satisfying
`HasMultinomialMatrixLaw (m n) n (X n) (P n)`. -/
theorem HasMultinomialMatrixLaw.tendsto_integral_maxAssignment_div_quasiPoisson_constIntensity
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {X : ∀ n, Ω n → Fin n → Fin n → ℕ} {m : ℕ → ℕ}
    (hX : ∀ n, HasMultinomialMatrixLaw (m n) n (X n) (P n))
    (hPoisson : Tendsto (fun n : ℕ ↦ (m n : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ))
      atTop (𝓝 0))
    (hDelta : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n : ℕ ↦ (m n : ℝ) * (matrixCellProb n : ℝ) * (n : ℝ) ^ δ) atTop atTop)
    (hLog : Tendsto (fun n : ℕ ↦
      Real.log ((m n : ℝ) * (matrixCellProb n : ℝ)) / Real.log (Real.log (n : ℝ)))
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (∫ ω, maxAssignment (X n ω) ∂P n) /
        ((n : ℝ) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))))
      atTop (𝓝 1) :=
  (Papers.arxiv_2209_05028.tendsto_integral_maxAssignment_div_quasiPoisson_constIntensity
    hPoisson hDelta hLog).congr fun n ↦ by rw [(hX n).integral_eq maxAssignment]

/-- Concrete non-vacuity witness for Theorem 5 and Remark 6: taking $m_n = n^2$ gives
$m_n p_n = 1$ for all $n \ge 1$, satisfying `\eqref{Poisson}`, `\eqref{delta}`, and
$\log(m_n p_n) / \log \log n \to 0$, and yielding both quasi-Poissonian limits. -/
theorem witness_quasiPoisson_and_remark6 :
    Tendsto (fun n : ℕ ↦ ((n ^ 2 : ℕ) : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ))
      atTop (𝓝 0) ∧
      (∀ δ : ℝ, 0 < δ →
        Tendsto (fun n : ℕ ↦ ((n ^ 2 : ℕ) : ℝ) * (matrixCellProb n : ℝ) * (n : ℝ) ^ δ)
          atTop atTop) ∧
      Tendsto (fun n : ℕ ↦
        Real.log (((n ^ 2 : ℕ) : ℝ) * (matrixCellProb n : ℝ)) / Real.log (Real.log (n : ℝ)))
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦
        (∫ X, maxAssignment X ∂multinomialMatrixMeasure (n ^ 2) n) /
          ((n : ℝ) * Real.log (n : ℝ) /
            Real.log (Real.log (n : ℝ) / (((n ^ 2 : ℕ) : ℝ) * (matrixCellProb n : ℝ)))))
        atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦
        (∫ X, maxAssignment X ∂multinomialMatrixMeasure (n ^ 2) n) /
          ((n : ℝ) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))))
        atTop (𝓝 1) := by
  have hev_one : ∀ᶠ n : ℕ in atTop, ((n ^ 2 : ℕ) : ℝ) * (matrixCellProb n : ℝ) = 1 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnr_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [coe_matrixCellProb_of_one_le hn, Nat.cast_pow]; field_simp [hnr_pos.ne']
  have hPoisson :
      Tendsto (fun n : ℕ ↦ ((n ^ 2 : ℕ) : ℝ) * (matrixCellProb n : ℝ) / Real.log (n : ℝ))
        atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def] using tendsto_const_nhds.div_atTop
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    refine h1.congr' (hev_one.mono fun n hn ↦ ?_); dsimp only; rw [hn]
  have hDelta : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n : ℕ ↦ ((n ^ 2 : ℕ) : ℝ) * (matrixCellProb n : ℝ) * (n : ℝ) ^ δ)
        atTop atTop := by
    intro δ hδ
    refine (tendsto_rpow_pos_natCast_atTop hδ).congr' (hev_one.mono fun n hn ↦ ?_)
    dsimp only; rw [hn, one_mul]
  have hLog : Tendsto (fun n : ℕ ↦
      Real.log (((n ^ 2 : ℕ) : ℝ) * (matrixCellProb n : ℝ)) / Real.log (Real.log (n : ℝ)))
      atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' (hev_one.mono fun n hn ↦ ?_)
    dsimp only; rw [hn, Real.log_one, zero_div]
  exact ⟨hPoisson, hDelta, hLog,
    tendsto_integral_maxAssignment_div_quasiPoisson hPoisson hDelta,
    tendsto_integral_maxAssignment_div_quasiPoisson_constIntensity hPoisson hDelta hLog⟩

end QuasiPoissonRegime

end Papers.arxiv_2209_05028

end

end
