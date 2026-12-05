module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukang Sun, Peter Richtárik, "Improved
   Stein Variational Gradient Descent with Importance Weights", arXiv:2210.00462 (v1),
   https://arxiv.org/abs/2210.00462. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00462.Defs
public import Papers.arxiv_2210_00462.ContinuityPDE
public import Papers.arxiv_2210_00462.AppendixCalculus
public import Papers.arxiv_2210_00462.ContinuousFlow
public import Papers.arxiv_2210_00462.GaussianWitnesses

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Stein Functional Inequalities and Exponential Convergence of $1$-SVGD

Lemma 1 (`steinLogSobolev_imp_steinPoincare`), Theorem 2 (`oneSVGD_renyiTwo_exp_decay`),
Corollary 1 (`oneSVGD_renyiAlpha_exp_decay`), and an explicit non-equilibrium 1D Gaussian
$1$-SVGD continuity-equation witness (`oneSVGD_noneq_witness`) for *Improved Stein Variational
Gradient Descent with Importance Weights* (`arXiv:2210.00462v1`, Lukang Sun and Peter
Richtárik), proved under standard Lean axioms.

## Source correspondence

* `iclr2023_conference.tex:284-315` (`\label{lem:1}`, `\label{thm:flowone}`,
  `\label{eq:exponential2}`, `\label{cor:renyicor}`, `\label{eq:exponentialalpha}`).
* `iclr2023_conference.tex:581-659`: proofs of Lemma 1, Theorem 2, and Corollary 1.
-/

public section
namespace Papers.arxiv_2210_00462
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

private abbrev Ed (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Lemma 1: Stein Log-Sobolev Implies Stein Poincaré -/

section SteinLogSobolevToPoincare

private lemma abs_le_uIcc_zero {t u : ℝ} (ht : t ∈ uIcc (0 : ℝ) u) : |t| ≤ |u| :=
  abs_le.2 <| by
    rcases Set.mem_uIcc.mp ht with ⟨_, _⟩ | ⟨_, _⟩ <;>
      constructor <;> linarith [abs_nonneg u, le_abs_self u, neg_abs_le u]

private lemma abs_log1p_err {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |(1 + u) * Real.log (1 + u) - u - u ^ 2 / 2| ≤ 2 * |u| ^ 3 := by
  let r : ℝ → ℝ := fun t ↦ (1 + t) * Real.log (1 + t) - t - t ^ 2 / 2
  have h1p : ∀ t ∈ uIcc (0 : ℝ) u, 0 < 1 + t := fun t ht ↦ by
    linarith [abs_le.mp ((abs_le_uIcc_zero ht).trans hu)]
  have hd : ∀ t ∈ uIcc (0 : ℝ) u, HasDerivWithinAt r (Real.log (1 + t) - t) (uIcc 0 u) t :=
    fun t ht ↦ (((((hasDerivAt_id t).const_add 1).mul (((hasDerivAt_id t).const_add 1).log
      (h1p t ht).ne')).sub (hasDerivAt_id t)).sub (((hasDerivAt_id t).pow 2).div_const 2)
      ).hasDerivWithinAt.congr_deriv (by simp; field_simp [(h1p t ht).ne']; ring)
  have hbd : ∀ t ∈ uIcc (0 : ℝ) u, ‖Real.log (1 + t) - t‖ ≤ 2 * |u| ^ 2 := fun t ht ↦ by
    have htu := abs_le_uIcc_zero ht; have h1t := h1p t ht
    have h3 : (1 + t) * (t - Real.log (1 + t)) ≤ t ^ 2 := (mul_le_mul_of_nonneg_left (by
      linarith [Real.log_inv (1 + t) ▸ Real.log_le_sub_one_of_pos (inv_pos.mpr h1t)] :
        t - Real.log (1 + t) ≤ t + ((1 + t)⁻¹ - 1)) h1t.le).trans_eq (by
      field_simp [h1t.ne']; ring)
    rw [Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (by linarith [Real.log_le_sub_one_of_pos h1t])]
    nlinarith [(abs_le.mp (htu.trans hu)).1, sq_abs t, pow_le_pow_left₀ (abs_nonneg t) htu 2]
  exact (((convex_uIcc (0 : ℝ) u).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd
    left_mem_uIcc right_mem_uIcc).trans_eq' (by simp [r, Real.norm_eq_abs])).trans_eq
    (by rw [Real.norm_eq_abs, sub_zero]; ring)

private lemma dm_le_smul {d : ℕ} {ρ π : Ed d → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ x, ρ x ≤ C * π x) : densityMeasure ρ ≤ ENNReal.ofReal C • densityMeasure π :=
  Measure.le_iff.2 fun s hs ↦ by
    simp only [densityMeasure_def, withDensity_apply _ hs, smul_apply, smul_eq_mul,
      ← lintegral_indicator hs, ← lintegral_const_mul' (ENNReal.ofReal C) _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun x ↦ by
      by_cases hx : x ∈ s <;>
        [simp [hx, ← ENNReal.ofReal_mul hC, ENNReal.ofReal_le_ofReal (hle x)]; simp [hx]]

private lemma densityMeasure_ne_of_ne {d : ℕ} {ρ π : Ed d → ℝ} (hρ : IsSmoothProbDensity ρ)
    (hπ : IsSmoothProbDensity π) {x₀ : Ed d} (hne : ρ x₀ ≠ π x₀) :
    densityMeasure ρ ≠ densityMeasure π := fun heq ↦ by
  have := hπ.isProbabilityMeasure
  have hae : ∀ᵐ x ∂(volume : Measure (Ed d)), ρ x - π x = 0 := by
    filter_upwards [(densityMeasure_def π ▸ absolutelyContinuous_withDensity_ofReal
        hπ.measurable.aemeasurable (ae_of_all _ hπ.pos)).ae_eq
        (Measure.rnDeriv_self (densityMeasure π)),
      rnDeriv_densityMeasure hρ.measurable hπ.measurable hπ.pos] with x hx1 hx2
    rw [heq] at hx2; exact sub_eq_zero.2 ((div_eq_one_iff_eq (hπ.pos x).ne').1
      ((ENNReal.ofReal_eq_ofReal_iff (div_pos (hρ.pos x) (hπ.pos x)).le zero_le_one).1
        (by simpa [ENNReal.ofReal_one] using hx2.symm.trans hx1)))
  exact ((isOpen_ne.preimage (hρ.continuous.sub hπ.continuous)).measure_pos volume
    ⟨x₀, sub_ne_zero.2 hne⟩).ne' (ae_iff.1 hae)

private lemma slsi_imp_spi_bdd {d : ℕ} {k : Ed d → Ed d → ℝ} {π : Ed d → ℝ} {lam : ℝ}
    (hπ : IsSmoothProbDensity π) (hπ_mom : TauCeti.HasFiniteMoment 2 (densityMeasure π))
    (hLSI : SteinLogSobolev k π lam) {g : Ed d → ℝ} (hg : IsSteinPoincareTest k π g) {M : ℝ}
    (hM : 0 ≤ M) (hbd : ∀ x, |g x| ≤ M) :
    ∫ x, g x ^ 2 ∂(densityMeasure π) ≤ (1 / lam) * ∫ x, ∫ y, k x y *
      ⟪gradient g x, gradient g y⟫_ℝ ∂(densityMeasure π) ∂(densityMeasure π) := by
  let μπ := densityMeasure π; have := hπ.isProbabilityMeasure; have hπ_nn := fun x ↦ (hπ.pos x).le
  let I := ∫ x, ∫ y, k x y * ⟪gradient g x, gradient g y⟫_ℝ ∂μπ ∂μπ
  rcases (steinLogSobolev_def k π lam).mp hLSI with ⟨hlam, hLSI_ineq⟩
  rcases (isSteinPoincareTest_def k π g).mp hg with ⟨hg_diff, hg_sq, hg_mean, hg_prod⟩
  by_cases hg_zero : ∀ x, g x = 0
  · simp [hg_zero, fun x ↦ show gradient g x = 0 by rw [show g = fun _ ↦ (0 : ℝ) from
      funext hg_zero, (hasGradientAt_const x (0 : ℝ)).gradient]]
  push Not at hg_zero; obtain ⟨x₀, hx₀⟩ := hg_zero
  let eps : ℕ → ℝ := fun n ↦ (2 * (M + 1) * ((n : ℝ) + 1))⁻¹
  let u : ℕ → Ed d → ℝ := fun n x ↦ 1 + eps n * g x
  let ρn : ℕ → Ed d → ℝ := fun n x ↦ π x * u n x
  have heps : ∀ n, 0 < eps n := fun n ↦ inv_pos.mpr (by positivity)
  have heps_bd : ∀ n x, |eps n * g x| ≤ 1 / 2 := fun n x ↦ by
    rw [abs_mul, abs_of_pos (heps n), show eps n = (2 * (M + 1) * ((n : ℝ) + 1))⁻¹ from rfl,
      inv_mul_eq_div, div_le_iff₀ (by positivity)]; nlinarith [hbd x, n.cast_nonneg (α := ℝ)]
  have hfac : ∀ n x, 1 / 2 ≤ u n x ∧ u n x ≤ 3 / 2 := fun n x ↦
    ⟨by linarith [(abs_le.mp (heps_bd n x)).1], by linarith [(abs_le.mp (heps_bd n x)).2]⟩
  have hfac_pos : ∀ n x, 0 < u n x := fun n x ↦ by linarith [(hfac n x).1]
  have hg_pi_int : Integrable (fun x ↦ π x * g x) := (hπ.integrable.const_mul M).mono'
    (hπ.measurable.mul hg_diff.continuous.measurable).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hπ.pos x)]; nlinarith [hbd x, hπ_nn x])
  have hpg0 : ∫ x, π x * g x = 0 := by
    simpa [integral_densityMeasure hπ.measurable hπ_nn, smul_eq_mul] using hg_mean
  let F : ℕ → Ed d → ℝ := fun n x ↦ π x * ((u n x * Real.log (u n x) - eps n * g x) / eps n ^ 2)
  have hineq_n : ∀ n, ∫ x, F n x ≤ (1 / (2 * lam)) * I := fun n ↦ by
    have hρn_prob : IsSmoothProbDensity (ρn n) := (isSmoothProbDensity_def _).2
      ⟨hπ.contDiff.mul (contDiff_const.add (contDiff_const.mul hg_diff)),
        fun x ↦ mul_pos (hπ.pos x) (hfac_pos n x), by
          rw [show ρn n = fun x ↦ π x + eps n * (π x * g x) from funext fun x ↦ by
              dsimp [ρn, u]; ring, integral_add hπ.integrable (hg_pi_int.const_mul _),
            integral_const_mul, hpg0, mul_zero, add_zero, hπ.integral_eq_one]⟩
    have := hρn_prob.isProbabilityMeasure
    have hρn_le : ∀ x, ρn n x ≤ (3 / 2) * π x := fun x ↦ by nlinarith [(hfac n x).2, hπ_nn x]
    have hρn_log : Integrable (fun x ↦ Real.log (ρn n x / π x) * ρn n x) :=
      (hπ.integrable.const_mul (Real.log 2 * (3 / 2))).mono' ((hρn_prob.measurable.div
        hπ.measurable).log.mul hρn_prob.measurable).aestronglyMeasurable (ae_of_all _ fun x ↦ by
          have hlog2 : |Real.log (u n x)| ≤ Real.log 2 := abs_le.2 ⟨Real.log_inv (2 : ℝ) ▸
            Real.log_le_log (by norm_num) (by linarith [(hfac n x).1]),
            Real.log_le_log (hfac_pos n x) (by linarith [(hfac n x).2])⟩
          rw [Real.norm_eq_abs, abs_mul, show ρn n x / π x = u n x by
            dsimp [ρn]; field_simp [(hπ.pos x).ne'], abs_of_pos (hρn_prob.pos x)]
          nlinarith [hρn_le x, (hρn_prob.pos x).le, Real.log_nonneg one_le_two])
    have hgrad_ratio : ∀ x, logRatioGrad (ρn n) π x = (eps n / u n x) • gradient g x := fun x ↦ by
      rw [logRatioGrad_def, show (fun y ↦ Real.log (ρn n y / π y)) = (Real.log ∘
        fun t ↦ 1 + eps n * t) ∘ g from funext fun y ↦ by
          dsimp [ρn, u]; field_simp [(hπ.pos y).ne'],
        ((Real.hasDerivAt_log (hfac_pos n x).ne').comp (g x) (((hasDerivAt_id' (g x)).const_mul
          (eps n)).const_add 1)).comp_hasGradientAt
          (hg_diff.differentiable one_ne_zero x).hasGradientAt |>.gradient]
      congr 1; dsimp [u]; ring
    have hρn_prod : Integrable (fun p : Ed d × Ed d ↦ k p.1 p.2 * ⟪logRatioGrad (ρn n) π p.1,
        logRatioGrad (ρn n) π p.2⟫_ℝ) ((densityMeasure (ρn n)).prod (densityMeasure (ρn n))) := by
      let uc : Ed d → ℝ := fun x ↦ eps n / u n x
      have huc : Continuous uc := continuous_const.div (continuous_const.add
        (continuous_const.mul hg_diff.continuous)) fun x ↦ (hfac_pos n x).ne'
      have hbd_c : ∀ z, ‖uc z‖ ≤ 2 * eps n := fun z ↦ by
        rw [Real.norm_of_nonneg (div_nonneg (heps n).le (hfac_pos n z).le),
          div_le_iff₀ (hfac_pos n z)]; nlinarith [(hfac n z).1, heps n]
      have hm : AEStronglyMeasurable (fun p : Ed d × Ed d ↦ uc p.1 * uc p.2) (μπ.prod μπ) :=
        ((huc.comp continuous_fst).mul (huc.comp continuous_snd)).aestronglyMeasurable
      refine ((Integrable.smul_measure (hg_prod.bdd_mul (c := 4 * eps n ^ 2) hm (ae_of_all _
          fun p ↦ (norm_mul _ _).trans_le ((mul_le_mul (hbd_c p.1) (hbd_c p.2) (norm_nonneg _)
            (by positivity)).trans_eq (by ring))))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)).mono_measure (by
            simpa [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul] using
              Measure.prod_mono (dm_le_smul (by norm_num : (0 : ℝ) ≤ 3 / 2) hρn_le)
                (dm_le_smul (by norm_num : (0 : ℝ) ≤ 3 / 2) hρn_le))).congr (ae_of_all _ fun p ↦
        by dsimp only; rw [hgrad_ratio p.1, hgrad_ratio p.2, real_inner_smul_left,
            real_inner_smul_right]; ring)
    have hfisher_eq : steinFisherInfo k (ρn n) π = eps n ^ 2 * I := by
      rw [steinFisherInfo_def, integral_densityMeasure hρn_prob.measurable
        fun _ ↦ (hρn_prob.pos _).le]; dsimp only [I, μπ]
      rw [integral_densityMeasure hπ.measurable hπ_nn, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only [ρn]; rw [smul_eq_mul, smul_eq_mul, integral_densityMeasure hρn_prob.measurable
          (fun y ↦ (hρn_prob.pos y).le), integral_densityMeasure hπ.measurable hπ_nn,
          ← integral_const_mul, ← mul_assoc, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun y ↦ by
          dsimp only [ρn]; rw [smul_eq_mul, smul_eq_mul, hgrad_ratio x, hgrad_ratio y,
            real_inner_smul_left, real_inner_smul_right]
          field_simp [(hfac_pos n x).ne', (hfac_pos n y).ne']))
    have hkl_pos : 0 < InformationTheory.klDiv (densityMeasure (ρn n)) μπ := by
      rw [pos_iff_ne_zero, ← InformationTheory.renyiDiv_one, ne_eq,
        InformationTheory.renyiDiv_eq_zero_iff one_ne_zero]
      exact densityMeasure_ne_of_ne hρn_prob hπ (x₀ := x₀) fun heq ↦ hx₀ ((mul_eq_zero.1
        (by dsimp [ρn, u] at heq; nlinarith [hπ.pos x₀])).resolve_left (heps n).ne')
    have hmom : TauCeti.HasFiniteMoment 2 (densityMeasure (ρn n)) := by
      have hm := (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
        (by norm_num) (by norm_num) (0 : Ed d) μπ).mp hπ_mom
      refine (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (by norm_num) (by norm_num)
        (0 : Ed d) _).mpr (lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top
          (r := 3 / 2)) hm.lt_top)).ne
      simpa [lintegral_smul_measure] using
        lintegral_mono' (dm_le_smul (by norm_num : (0 : ℝ) ≤ 3 / 2) hρn_le) fun _ ↦ le_rfl
    have hlsi_n := hLSI_ineq (ρn n)
      ((isSteinRegular_def k (ρn n) π).2 ⟨hρn_prob, hmom, hρn_log, hρn_prod⟩)
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlsi_n
    rw [ENNReal.toReal_ofReal (ENNReal.ofReal_pos.1 (lt_of_lt_of_le hkl_pos hlsi_n)).le,
      klDiv_densityMeasure_eq hρn_prob hπ, ← sub_zero (∫ x, Real.log (ρn n x / π x) * ρn n x),
      ← mul_zero (eps n), ← hpg0, ← integral_const_mul,
      ← integral_sub hρn_log (hg_pi_int.const_mul (eps n)), hfisher_eq] at htoReal
    refine ((div_le_div_of_nonneg_right htoReal (sq_pos_of_pos (heps n)).le).trans_eq' (by
      rw [← integral_div]; exact integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp [F, ρn, u]; field_simp [(hπ.pos x).ne']))).trans_eq (by field_simp [(heps n).ne'])
  have hle_lim := le_of_tendsto (tendsto_integral_of_dominated_convergence (F := F)
    (fun x ↦ π x * g x ^ 2) (fun n ↦ let hc := continuous_const.add (continuous_const.mul
      hg_diff.continuous); (hπ.continuous.mul (((hc.mul (hc.log fun x ↦ (hfac_pos n x).ne')).sub
        (continuous_const.mul hg_diff.continuous)).div_const (eps n ^ 2))).aestronglyMeasurable)
    (by simpa [smul_eq_mul] using (integrable_densityMeasure_iff hπ.measurable hπ_nn).1 hg_sq)
    (fun n ↦ ae_of_all _ fun x ↦ by
      have h1u := hfac_pos n x
      have hb1 : 0 ≤ u n x * Real.log (u n x) - eps n * g x := by
        have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)) h1u.le
        rw [Real.log_inv, mul_sub, mul_inv_cancel₀ h1u.ne', mul_one, mul_neg] at h
        dsimp [u] at h ⊢; linarith
      have hb2 : u n x * Real.log (u n x) - eps n * g x ≤ (eps n * g x) ^ 2 := by
        have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h1u) h1u.le
        dsimp [u] at this ⊢; nlinarith
      rw [Real.norm_of_nonneg (mul_nonneg (hπ_nn x) (div_nonneg hb1 (sq_nonneg _)))]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (sq_pos_of_pos (heps n))).2
        (hb2.trans_eq (by ring))) (hπ_nn x))
    (ae_of_all _ fun x ↦ Tendsto.const_mul (π x) <| tendsto_iff_norm_sub_tendsto_zero.2 <|
      squeeze_zero (g := fun n ↦ 2 * |eps n| * |g x| ^ 3) (fun _ ↦ norm_nonneg _) (fun n ↦ by
        rw [Real.norm_eq_abs, show (u n x * Real.log (u n x) - eps n * g x) / eps n ^ 2 -
          g x ^ 2 / 2 = (u n x * Real.log (u n x) - eps n * g x - (eps n * g x) ^ 2 / 2) /
          eps n ^ 2 by field_simp [(heps n).ne'], abs_div, abs_of_pos (sq_pos_of_pos (heps n))]
        exact (div_le_div_of_nonneg_right (abs_log1p_err (heps_bd n x)) (sq_nonneg _)).trans_eq
          (by rw [abs_mul, mul_pow, ← sq_abs (eps n)]
              field_simp [(abs_pos.mpr (heps n).ne').ne']))
        (by simpa [eps, mul_inv, mul_comm, one_div] using
          ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul
            (2 * (M + 1))⁻¹).abs.const_mul 2).mul_const (|g x| ^ 3))))
    (Filter.Eventually.of_forall hineq_n)
  rw [show ∫ x, π x * (g x ^ 2 / 2) = (1 / 2) * ∫ x, g x ^ 2 ∂μπ from by
    rw [integral_densityMeasure hπ.measurable hπ_nn, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [smul_eq_mul]; ring),
    show (1 / (2 * lam) : ℝ) = (1 / 2) * (1 / lam) by ring, mul_assoc] at hle_lim; linarith

private noncomputable def sTrunc' (n : ℕ) (s : ℝ) : ℝ := max (min (1 - (|s| - n)) 1) 0
private lemma cont_sTrunc' (n : ℕ) : Continuous (sTrunc' n) := by
  change Continuous (fun s : ℝ ↦ max (min (1 - (|s| - (n : ℝ))) 1) 0); fun_prop
private lemma sTrunc'_bd (n : ℕ) (s : ℝ) : 0 ≤ sTrunc' n s ∧ sTrunc' n s ≤ 1 :=
  ⟨le_max_right _ _, max_le (min_le_right _ _) zero_le_one⟩
private lemma sTrunc'_eq_one {n : ℕ} {s : ℝ} (hs : |s| ≤ n) : sTrunc' n s = 1 := by
  dsimp [sTrunc']; rw [min_eq_right (by linarith), max_eq_left zero_le_one]
private noncomputable def sTrunc (n : ℕ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, sTrunc' n s
private lemma hasDerivAt_sTrunc (n : ℕ) (t : ℝ) : HasDerivAt (sTrunc n) (sTrunc' n t) t :=
  intervalIntegral.integral_hasDerivAt_right ((cont_sTrunc' n).intervalIntegrable 0 t)
    ((cont_sTrunc' n).stronglyMeasurableAtFilter _ _) (cont_sTrunc' n).continuousAt
private lemma abs_sTrunc_le_abs (n : ℕ) (t : ℝ) : |sTrunc n t| ≤ |t| := by
  simpa [sTrunc, Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
    (C := (1 : ℝ)) (a := 0) (b := t) (f := sTrunc' n) fun s _ ↦ by
      rw [Real.norm_of_nonneg (sTrunc'_bd n s).1]; exact (sTrunc'_bd n s).2
private lemma abs_sTrunc_le_add_one (n : ℕ) (t : ℝ) : |sTrunc n t| ≤ (n : ℝ) + 1 := by
  wlog ht0 : 0 ≤ t generalizing t
  · have h := intervalIntegral.integral_comp_neg (sTrunc' n) (a := (0 : ℝ)) (b := t)
    rw [neg_zero, show (fun s ↦ sTrunc' n (-s)) = sTrunc' n from funext fun s ↦ by
      simp [sTrunc'], intervalIntegral.integral_symm 0 (-t)] at h
    simpa [sTrunc, show ∫ s in (0 : ℝ)..t, sTrunc' n s = -∫ s in (0 : ℝ)..(-t), sTrunc' n s
      by linarith] using this (-t) (by linarith)
  rcases le_total t ((n : ℝ) + 1) with hle | hge
  · exact (abs_sTrunc_le_abs n t).trans (by rwa [abs_of_nonneg ht0])
  · rw [sTrunc, ← intervalIntegral.integral_add_adjacent_intervals ((cont_sTrunc' n
        |>.intervalIntegrable 0 ((n : ℝ) + 1))) ((cont_sTrunc' n).intervalIntegrable _ t),
      intervalIntegral.integral_of_le hge, setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
        have : (n : ℝ) + 1 ≤ |s| := (le_abs_self s).trans' (by linarith [hs.1])
        dsimp [sTrunc']; rw [min_eq_left (by linarith), max_eq_right (by linarith)], add_zero]
    exact (abs_sTrunc_le_abs n ((n : ℝ) + 1)).trans (by rw [abs_of_nonneg (by positivity)])

/-- **Lemma 1** (`\label{lem:1}`, `iclr2023_conference.tex:292-294, 581-609`):
if $\pi \in \mathcal{P}_2(\mathbb{R}^d)$ satisfies the Stein log-Sobolev inequality with constant
$\lambda > 0$, then $\pi$ satisfies the Stein Poincaré inequality with the same constant
$\lambda > 0$. -/
theorem steinLogSobolev_imp_steinPoincare {d : ℕ}
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {π : EuclideanSpace ℝ (Fin d) → ℝ} {lam : ℝ}
    (hπ : IsSmoothProbDensity π) (hπ_mom : TauCeti.HasFiniteMoment 2 (densityMeasure π))
    (hLSI : SteinLogSobolev k π lam) : SteinPoincare k π lam := by
  have := hπ.isProbabilityMeasure; let μπ := densityMeasure π
  rw [steinPoincare_def]; refine ⟨(steinLogSobolev_def k π lam |>.mp hLSI).1, fun g hg ↦ ?_⟩
  rcases (isSteinPoincareTest_def k π g).mp hg with ⟨hg_diff, hg_sq, hg_mean, hg_prod⟩
  let K : (Ed d → ℝ) → Ed d × Ed d → ℝ := fun f p ↦ k p.1 p.2 * ⟪gradient f p.1, gradient f p.2⟫_ℝ
  have hg_l1 : Integrable g μπ := ((memLp_two_iff_integrable_sq
    hg_diff.continuous.aestronglyMeasurable).mpr hg_sq).integrable one_le_two
  have htr_c1 : ∀ n, ContDiff ℝ 1 (sTrunc n) := fun n ↦ contDiff_one_iff_deriv.2
    ⟨fun t ↦ (hasDerivAt_sTrunc n t).differentiableAt, by
      rw [show deriv (sTrunc n) = sTrunc' n from funext fun t ↦ (hasDerivAt_sTrunc n t).deriv]
      exact cont_sTrunc' n⟩
  let mn : ℕ → ℝ := fun n ↦ ∫ x, sTrunc n (g x) ∂μπ
  let gn : ℕ → Ed d → ℝ := fun n x ↦ sTrunc n (g x) - mn n
  have htr_int : ∀ n, Integrable (fun x ↦ sTrunc n (g x)) μπ := fun n ↦ Integrable.of_bound
    ((htr_c1 n).continuous.comp hg_diff.continuous).aestronglyMeasurable ((n : ℝ) + 1)
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using abs_sTrunc_le_add_one n (g x))
  have hgn_diff : ∀ n, ContDiff ℝ 1 (gn n) := fun n ↦ ((htr_c1 n).comp hg_diff).sub contDiff_const
  have hgn_bd : ∀ n x, |gn n x| ≤ 2 * ((n : ℝ) + 1) := fun n x ↦ by
    have hmn : |mn n| ≤ (n : ℝ) + 1 := ((norm_integral_le_integral_norm _).trans (integral_mono
      (htr_int n).norm (integrable_const _) fun y ↦ by
        simpa [Real.norm_eq_abs] using abs_sTrunc_le_add_one n (g y))).trans_eq (by simp)
    linarith [abs_sub (sTrunc n (g x)) (mn n), abs_sTrunc_le_add_one n (g x)]
  have hgn_grad : ∀ n x, gradient (gn n) x = sTrunc' n (g x) • gradient g x := fun n x ↦
    ((hasDerivAt_sTrunc n (g x)).sub_const (mn n) |>.comp_hasGradientAt
      (hg_diff.differentiable one_ne_zero x).hasGradientAt).gradient
  have hK_eq : ∀ n p, K (gn n) p = (sTrunc' n (g p.1) * sTrunc' n (g p.2)) * K g p := fun n p ↦ by
    dsimp only [K]; rw [hgn_grad n p.1, hgn_grad n p.2, real_inner_smul_left,
      real_inner_smul_right]; ring
  have hK_bd : ∀ n (p : Ed d × Ed d), ‖sTrunc' n (g p.1) * sTrunc' n (g p.2)‖ ≤ 1 := fun n p ↦ by
    have h1 := sTrunc'_bd n (g p.1); have h2 := sTrunc'_bd n (g p.2)
    rw [Real.norm_of_nonneg (mul_nonneg h1.1 h2.1)]
    exact (mul_le_of_le_one_left h2.1 h1.2).trans h2.2
  have hgn_prod : ∀ n, Integrable (K (gn n)) (μπ.prod μπ) := fun n ↦
    (hg_prod.bdd_mul (c := 1) (((cont_sTrunc' n).comp (hg_diff.continuous.comp
      continuous_fst)).mul ((cont_sTrunc' n).comp (hg_diff.continuous.comp
      continuous_snd))).aestronglyMeasurable (ae_of_all _ (hK_bd n))).congr
      (ae_of_all _ fun p ↦ (hK_eq n p).symm)
  have htr_lim : ∀ x, Tendsto (fun n ↦ sTrunc n (g x)) atTop (𝓝 (g x)) := fun x ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge |g x|
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    dsimp [sTrunc]; rw [intervalIntegral.integral_congr fun s hs ↦ sTrunc'_eq_one
      ((abs_le_uIcc_zero hs).trans (hN.trans (by exact_mod_cast hn)))]; simp
  have hmn_lim : Tendsto mn atTop (𝓝 0) := by
    simpa [mn, hg_mean, μπ] using tendsto_integral_of_dominated_convergence (fun x ↦ |g x|)
      (fun n ↦ ((htr_c1 n).continuous.comp hg_diff.continuous).aestronglyMeasurable) hg_l1.abs
      (fun n ↦ ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using abs_sTrunc_le_abs n (g x))
      (ae_of_all _ htr_lim)
  have hLHS_lim : Tendsto (fun n ↦ ∫ x, gn n x ^ 2 ∂μπ) atTop (𝓝 (∫ x, g x ^ 2 ∂μπ)) := by
    let M₀ : ℝ := ∫ x, |g x| ∂μπ
    refine tendsto_integral_of_dominated_convergence (fun x ↦ 2 * g x ^ 2 + 2 * M₀ ^ 2)
      (fun n ↦ ((hgn_diff n).continuous.pow 2).aestronglyMeasurable)
      ((hg_sq.const_mul 2).add (integrable_const _)) (fun n ↦ ae_of_all _ fun x ↦ by
        have hmn_le : |mn n| ≤ M₀ := (norm_integral_le_integral_norm _).trans (integral_mono
          (htr_int n).norm hg_l1.abs fun y ↦ by
            simpa [Real.norm_eq_abs] using abs_sTrunc_le_abs n (g y))
        rw [Real.norm_eq_abs, abs_pow]
        have h1 := (abs_sub _ _).trans (add_le_add (abs_sTrunc_le_abs n (g x)) hmn_le)
        nlinarith [pow_le_pow_left₀ (abs_nonneg _) h1 2, sq_nonneg (|g x| - M₀), sq_abs (g x)])
      (ae_of_all _ fun x ↦ by simpa [gn] using ((htr_lim x).sub hmn_lim).pow 2)
  have hRHS_lim : Tendsto (fun n ↦ (1 / lam) * ∫ p, K (gn n) p ∂(μπ.prod μπ)) atTop
      (𝓝 ((1 / lam) * ∫ x, ∫ y, K g (x, y) ∂μπ ∂μπ)) := by
    rw [← integral_prod _ hg_prod]
    refine Tendsto.const_mul (1 / lam) (tendsto_integral_of_dominated_convergence
      (fun p ↦ ‖K g p‖) (fun n ↦ (hgn_prod n).aestronglyMeasurable) hg_prod.norm
      (fun n ↦ ae_of_all _ fun p ↦ by
        rw [hK_eq n p, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hK_bd n p))
      (ae_of_all _ fun p ↦ by
        obtain ⟨N₁, hN₁⟩ := exists_nat_ge |g p.1|; obtain ⟨N₂, hN₂⟩ := exists_nat_ge |g p.2|
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨max N₁ N₂, fun n hn ↦ ?_⟩)
        dsimp only [K]; rw [hgn_grad n p.1, hgn_grad n p.2,
          sTrunc'_eq_one (hN₁.trans (by exact_mod_cast (le_max_left N₁ N₂).trans hn)),
          sTrunc'_eq_one (hN₂.trans (by exact_mod_cast (le_max_right N₁ N₂).trans hn)),
          one_smul, one_smul]))
  exact le_of_tendsto_of_tendsto' hLHS_lim hRHS_lim fun n ↦
    (slsi_imp_spi_bdd hπ hπ_mom hLSI ((isSteinPoincareTest_def k π (gn n)).mpr ⟨hgn_diff n,
      Integrable.of_bound ((hgn_diff n).continuous.pow 2).aestronglyMeasurable
        ((2 * ((n : ℝ) + 1)) ^ 2) (ae_of_all _ fun x ↦ by
          simpa [Real.norm_eq_abs, abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (hgn_bd n x) 2),
      by dsimp [gn]; rw [integral_sub (htr_int n) (integrable_const _)]; simp [mn],
      hgn_prod n⟩) (by positivity : 0 ≤ 2 * ((n : ℝ) + 1)) (hgn_bd n)).trans_eq
      (by rw [integral_prod _ (hgn_prod n)])

/-- Joint instantiation of Lemma 1 (`steinLogSobolev_imp_steinPoincare`) on the 1D Gaussian
Stein-LSI witness `(steinPoincareKernel1D, stdGaussian1D, 1 / 2)`. -/
theorem steinPoincare_stdGaussian1D_half_of_logSobolev :
    SteinPoincare steinPoincareKernel1D stdGaussian1D (1 / 2) :=
  steinLogSobolev_imp_steinPoincare isSmoothProbDensity_stdGaussian1D
    hasFiniteMoment_two_stdGaussian1D steinLogSobolev_stdGaussian1D

end SteinLogSobolevToPoincare

/-! ### Theorem 2 & Corollary 1: Exponential Convergence of $1$-SVGD in Rényi Divergence -/

section OneSVGDExponentialDecay

private lemma gradient_ratio_sub_one {d : ℕ} {ρ π : Ed d → ℝ} (hρ : IsSmoothProbDensity ρ)
    (hπ : IsSmoothProbDensity π) (x : Ed d) :
    gradient (fun y ↦ ρ y / π y - 1) x = (ρ x / π x) • logRatioGrad ρ π x := by
  have hg : HasGradientAt (fun y ↦ ρ y / π y) (gradient (fun y ↦ ρ y / π y) x) x :=
    ((hρ.contDiff.div hπ.contDiff fun y ↦ (hπ.pos y).ne').differentiable
      one_ne_zero x).hasGradientAt
  have hrp := div_pos (hρ.pos x) (hπ.pos x)
  have hlog : gradient (fun y ↦ Real.log (ρ y / π y)) x =
      (ρ x / π x)⁻¹ • gradient (fun y ↦ ρ y / π y) x :=
    ((Real.hasDerivAt_log hrp.ne').comp_hasGradientAt (g := fun y ↦ ρ y / π y) hg).gradient
  have hsub : gradient (fun y ↦ ρ y / π y - 1) x = gradient (fun y ↦ ρ y / π y) x := by
    rw [show (fun y ↦ ρ y / π y - 1) = (fun y ↦ ρ y / π y) - fun _ ↦ (1 : ℝ) from rfl,
      TauCeti.gradient_sub hg.differentiableAt (differentiableAt_const 1),
      (hasGradientAt_const x (1 : ℝ)).gradient, sub_zero]
  rw [logRatioGrad_def, hlog, hsub, smul_smul, mul_inv_cancel₀ hrp.ne', one_smul]

private lemma integrable_prod_grad_ratio_sub_one {d : ℕ} {k : Ed d → Ed d → ℝ} {ρ π : Ed d → ℝ}
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π)
    (hk_prod : Integrable (fun p : Ed d × Ed d ↦ k p.1 p.2 * ⟪logRatioGrad ρ π p.1,
      logRatioGrad ρ π p.2⟫_ℝ) ((densityMeasure ρ).prod (densityMeasure ρ))) :
    Integrable (fun p : Ed d × Ed d ↦ k p.1 p.2 * ⟪gradient (fun y ↦ ρ y / π y - 1) p.1,
      gradient (fun y ↦ ρ y / π y - 1) p.2⟫_ℝ) ((densityMeasure π).prod (densityMeasure π)) := by
  let μπ := densityMeasure π; let μρ := densityMeasure ρ
  have := sigmaFinite_densityMeasure π; have := sigmaFinite_densityMeasure ρ
  have hac1 : μπ ≪ μρ := densityMeasure_ac_of_pos hρ.measurable hρ.pos
  let r : Ed d → ℝ := fun x ↦ ρ x / π x; have hπ_nn := fun x ↦ (hπ.pos x).le
  let G : Ed d × Ed d → ℝ := fun p ↦ k p.1 p.2 * ⟪logRatioGrad ρ π p.1, logRatioGrad ρ π p.2⟫_ℝ
  have hρ_nn := fun x ↦ (hρ.pos x).le
  rw [show (fun p ↦ k p.1 p.2 * ⟪gradient (fun y ↦ ρ y / π y - 1) p.1, gradient (fun y ↦ ρ y /
      π y - 1) p.2⟫_ℝ) = fun p ↦ r p.1 * r p.2 * G p from funext fun p ↦ by
    dsimp [G, r]; rw [gradient_ratio_sub_one hρ hπ p.1, gradient_ratio_sub_one hρ hπ p.2,
      real_inner_smul_left, real_inner_smul_right]; ring]
  have h_aesm : AEStronglyMeasurable (fun p : Ed d × Ed d ↦ r p.1 * r p.2 * G p) (μπ.prod μπ) :=
    (((hρ.measurable.div hπ.measurable).comp measurable_fst).mul ((hρ.measurable.div
      hπ.measurable).comp measurable_snd)).aestronglyMeasurable.mul
      (hk_prod.aestronglyMeasurable.mono_ac (hac1.prod hac1))
  rcases (integrable_prod_iff hk_prod.aestronglyMeasurable).1 hk_prod with ⟨h_ae, h_int⟩
  refine (integrable_prod_iff h_aesm).2 ⟨?_, ?_⟩
  · filter_upwards [hac1 h_ae] with x hx
    exact (integrable_densityMeasure_iff hπ.measurable hπ_nn).2 <|
      (((integrable_densityMeasure_iff hρ.measurable hρ_nn).1 hx).const_mul (r x)).congr
        (ae_of_all _ fun y ↦ by
          dsimp only [r, G]; simp only [smul_eq_mul]; field_simp [(hπ.pos y).ne'])
  · rw [show (fun x ↦ ∫ y, ‖r x * r y * G (x, y)‖ ∂μπ) = fun x ↦ r x * ∫ y, ‖G (x, y)‖ ∂μρ from
      funext fun x ↦ by
        rw [integral_densityMeasure hπ.measurable hπ_nn, integral_densityMeasure hρ.measurable
          hρ_nn, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun y ↦ by
          dsimp only [r]; rw [smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, Real.norm_of_nonneg
            (div_pos (hρ.pos x) (hπ.pos x)).le, Real.norm_of_nonneg (div_pos (hρ.pos y)
            (hπ.pos y)).le]; field_simp [(hπ.pos y).ne']),
      integrable_densityMeasure_iff hπ.measurable hπ_nn]
    exact ((integrable_densityMeasure_iff hρ.measurable hρ_nn).1 h_int).congr (ae_of_all _ fun x ↦
      by dsimp only [r, G, μρ]; simp only [smul_eq_mul]; field_simp [(hπ.pos x).ne'])

private lemma steinFisherInfo_eq_grad_ratio_sub_one {d : ℕ} {k : Ed d → Ed d → ℝ}
    {ρ π : Ed d → ℝ} (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π) :
    steinFisherInfo k ρ π = ∫ x, ∫ y, k x y * ⟪gradient (fun z ↦ ρ z / π z - 1) x,
      gradient (fun z ↦ ρ z / π z - 1) y⟫_ℝ ∂(densityMeasure π) ∂(densityMeasure π) := by
  rw [steinFisherInfo_def, integral_densityMeasure hρ.measurable (fun x ↦ (hρ.pos x).le),
    integral_densityMeasure hπ.measurable (fun x ↦ (hπ.pos x).le)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [smul_eq_mul, smul_eq_mul, integral_densityMeasure hρ.measurable
      (fun y ↦ (hρ.pos y).le), integral_densityMeasure hπ.measurable (fun y ↦ (hπ.pos y).le),
      ← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by
      dsimp only; rw [smul_eq_mul, smul_eq_mul, gradient_ratio_sub_one hρ hπ x,
        gradient_ratio_sub_one hρ hπ y, real_inner_smul_left, real_inner_smul_right]
      field_simp [(hρ.pos x).ne', (hρ.pos y).ne', (hπ.pos x).ne', (hπ.pos y).ne']))

private lemma isSteinPoincareTest_ratio_sub_one {d : ℕ} {k : Ed d → Ed d → ℝ} {ρ π : Ed d → ℝ}
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π)
    (hF_int : Integrable (fun x ↦ (ρ x / π x) * ρ x))
    (hk_prod : Integrable (fun p : Ed d × Ed d ↦ k p.1 p.2 * ⟪logRatioGrad ρ π p.1,
      logRatioGrad ρ π p.2⟫_ℝ) ((densityMeasure ρ).prod (densityMeasure ρ))) :
    IsSteinPoincareTest k π (fun x ↦ ρ x / π x - 1) ∧
      Real.exp (InformationTheory.renyiDiv 2 (densityMeasure ρ) (densityMeasure π)).toReal - 1 =
        ∫ x, (ρ x / π x - 1) ^ 2 ∂(densityMeasure π) := by
  let g : Ed d → ℝ := fun x ↦ ρ x / π x - 1
  have hsq : ∀ x, π x * g x ^ 2 = (ρ x / π x) * ρ x - 2 * ρ x + π x := fun x ↦ by
    dsimp [g]; field_simp [(hπ.pos x).ne']; ring
  have hexp := exp_mul_renyiDiv_densityMeasure hρ hπ (by norm_num : (-1 : ℝ) < 1) one_ne_zero
    (by simpa using hF_int)
  rw [one_mul, ← (by norm_num : (2 : ℝ≥0∞) = ENNReal.ofReal (1 + 1))] at hexp
  simp only [Real.rpow_one] at hexp
  have hπg2 : Integrable (fun x ↦ π x * g x ^ 2) :=
    ((hF_int.sub (hρ.integrable.const_mul 2)).add hπ.integrable).congr
      (ae_of_all _ fun x ↦ (hsq x).symm)
  refine ⟨(isSteinPoincareTest_def k π g).mpr ⟨(hρ.contDiff.div hπ.contDiff fun x ↦
    (hπ.pos x).ne').sub contDiff_const, (integrable_densityMeasure_iff hπ.measurable fun x ↦
      (hπ.pos x).le).2 (by simpa [smul_eq_mul] using hπg2), by
    rw [integral_densityMeasure hπ.measurable (fun x ↦ (hπ.pos x).le), show (fun x ↦ π x • g x) =
      fun x ↦ ρ x - π x from funext fun x ↦ by rw [smul_eq_mul]; dsimp [g]; field_simp
        [(hπ.pos x).ne'], integral_sub hρ.integrable hπ.integrable, hρ.integral_eq_one,
      hπ.integral_eq_one, sub_self], integrable_prod_grad_ratio_sub_one hρ hπ hk_prod⟩, ?_⟩
  rw [hexp, integral_densityMeasure hπ.measurable (fun x ↦ (hπ.pos x).le),
    show (∫ x, π x • g x ^ 2) = ∫ x, (ρ x / π x * ρ x - 2 * ρ x) + π x from
      integral_congr_ae (ae_of_all _ fun x ↦ by simp [g, smul_eq_mul, hsq x]),
    integral_add (f := fun x ↦ ρ x / π x * ρ x - 2 * ρ x) (hF_int.sub (hρ.integrable.const_mul 2))
      hπ.integrable, integral_sub (g := fun x ↦ 2 * ρ x) hF_int (hρ.integrable.const_mul 2),
    integral_const_mul, hρ.integral_eq_one, hπ.integral_eq_one]; ring

/-- **Theorem 2** (`\label{thm:flowone}`, `\label{eq:exponential2}`,
`iclr2023_conference.tex:298-304, 610-648`): if $\pi$ satisfies the Stein Poincaré inequality with
constant $\lambda > 0$, then along the $1$-SVGD continuity equation on $[0, T]$, the $2$-Rényi
divergence satisfies both
$D_2(\rho_t \mid \pi) \le \log\bigl(1 + (e^{D_2(\rho_0 \mid \pi)} - 1)e^{-2\lambda t}\bigr)$
and $D_2(\rho_t \mid \pi) \le C D_2(\rho_0 \mid \pi) e^{-2\lambda t}$ with
$C = (e^{D_2(\rho_0 \mid \pi)} - 1) / D_2(\rho_0 \mid \pi)$. -/
theorem oneSVGD_renyiTwo_exp_decay {d : ℕ}
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {π : EuclideanSpace ℝ (Fin d) → ℝ}
    {a b T t lam : ℝ} (ht : t ∈ Icc 0 T) (hsub : Icc 0 T ⊆ Ioo a b)
    (hρ_prob : ∀ s ∈ Ioo a b, IsSmoothProbDensity (ρ s)) (hπ : IsSmoothProbDensity π)
    (hce : TauCeti.IsContinuityEquation (fun s ↦ densityMeasure (ρ s))
      (fun s ↦ betaSVGDFlow k 1 (ρ s) π) a b)
    (hρ_diff : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ioo a b ×ˢ univ))
    (hv_diff : ContDiffOn ℝ 1 (Function.uncurry fun s ↦ betaSVGDFlow k 1 (ρ s) π)
      (Ioo a b ×ˢ univ))
    (hSPI : SteinPoincare k π lam)
    (hF_int : ∀ t₀ ∈ Icc 0 T, Integrable (fun x ↦ (ρ t₀ x / π x) * ρ t₀ x))
    (hdom : ∀ t₀ ∈ Icc 0 T, ∃ (s : Set ℝ) (B : EuclideanSpace ℝ (Fin d) → ℝ),
      s ∈ 𝓝 t₀ ∧ s ⊆ Ioo a b ∧ Integrable B ∧
      ∀ x, ∀ u ∈ s, |2 * (ρ u x / π x) * deriv (fun r ↦ ρ r x) u| ≤ B x)
    (hvec_int : ∀ t₀ ∈ Icc 0 T, Integrable (fun x ↦
      ((ρ t₀ x / π x) * ρ t₀ x) • betaSVGDFlow k 1 (ρ t₀) π x))
    (hdiv_int : ∀ t₀ ∈ Icc 0 T, Integrable (eucDiv (fun x ↦
      ((ρ t₀ x / π x) * ρ t₀ x) • betaSVGDFlow k 1 (ρ t₀) π x)))
    (hk_int : ∀ t₀ ∈ Icc 0 T, ∀ x, Integrable (fun y ↦ k x y • logRatioGrad (ρ t₀) π y)
      (densityMeasure (ρ t₀)))
    (hk_prod : ∀ t₀ ∈ Icc 0 T,
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        k p.1 p.2 * ⟪logRatioGrad (ρ t₀) π p.1, logRatioGrad (ρ t₀) π p.2⟫_ℝ)
        ((densityMeasure (ρ t₀)).prod (densityMeasure (ρ t₀)))) :
    let D0 := (InformationTheory.renyiDiv 2 (densityMeasure (ρ 0)) (densityMeasure π)).toReal
    let C := (Real.exp D0 - 1) / D0
    (InformationTheory.renyiDiv 2 (densityMeasure (ρ t)) (densityMeasure π)).toReal ≤
      Real.log (1 + (Real.exp D0 - 1) * Real.exp (-2 * lam * t)) ∧
    (InformationTheory.renyiDiv 2 (densityMeasure (ρ t)) (densityMeasure π)).toReal ≤
      C * D0 * Real.exp (-2 * lam * t) := by
  intro D0 C; have htwo_eq : (2 : ℝ≥0∞) = ENNReal.ofReal (1 + 1) := by norm_num
  have hlam : 0 < lam := (steinPoincare_def k π lam |>.mp hSPI).1
  let D : ℝ → ℝ := fun s ↦
    (InformationTheory.renyiDiv 2 (densityMeasure (ρ s)) (densityMeasure π)).toReal
  let H : ℝ → ℝ := fun s ↦ Real.exp (2 * lam * s) * (Real.exp (D s) - 1)
  have hH_deriv : ∀ s ∈ Icc 0 T, HasDerivAt H (2 * Real.exp (2 * lam * s) *
      (lam * (Real.exp (D s) - 1) - steinFisherInfo k (ρ s) π)) s := fun s hs ↦ by
    have hd := hasDerivAt_exp_mul_renyiDiv_betaSVGDFlow (hsub hs) (by norm_num : (-1 : ℝ) < 1)
      one_ne_zero hρ_prob hπ hce hρ_diff hv_diff (by simpa using hF_int s hs)
      (by simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hdom s hs) (by simpa using hvec_int s hs)
      (by simpa using hdiv_int s hs) (hk_int s hs) (hk_prod s hs)
    have hds : HasDerivAt (fun u ↦ Real.exp (D u) - 1) (-2 * steinFisherInfo k (ρ s) π) s := by
      convert hd.sub_const 1 using 1 <;> [ext u; skip] <;> [simp [D, htwo_eq]; ring]
    exact (((hasDerivAt_id s).const_mul (2 * lam)).exp.mul hds).congr_deriv (by simp; ring)
  have hsub_t : Icc 0 t ⊆ Icc 0 T := fun _ hs ↦ ⟨hs.1, hs.2.trans ht.2⟩
  have hH_anti : AntitoneOn H (Icc 0 t) := antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
    (fun s hs ↦ (hH_deriv s (hsub_t hs)).continuousAt.continuousWithinAt)
    (fun s hs ↦
      (hH_deriv s (hsub_t (interior_subset hs))).differentiableAt.differentiableWithinAt)
    fun s hs ↦ by
      have hsT := hsub_t (interior_subset hs); have hρs := hρ_prob s (hsub hsT)
      obtain ⟨htest, hexp_eq⟩ := isSteinPoincareTest_ratio_sub_one hρs hπ (hF_int s hsT)
        (hk_prod s hsT)
      have hspi := (steinPoincare_def k π lam |>.mp hSPI).2 _ htest
      rw [← hexp_eq, ← steinFisherInfo_eq_grad_ratio_sub_one hρs hπ] at hspi
      rw [(hH_deriv s hsT).deriv]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.2 ((mul_le_mul_of_nonneg_left hspi hlam.le).trans_eq
          (by field_simp [hlam.ne'])))
  have hmul := mul_le_mul_of_nonneg_right ((hH_anti (left_mem_Icc.2 ht.1)
    (right_mem_Icc.2 ht.1) ht.1).trans_eq (show H 0 = Real.exp D0 - 1 by simp [H, D, D0]))
    (Real.exp_pos (-2 * lam * t)).le
  rw [show H t * Real.exp (-2 * lam * t) = Real.exp (D t) - 1 by
    dsimp [H]; rw [mul_right_comm, ← Real.exp_add]; simp] at hmul
  have h1_pos : 0 < 1 + (Real.exp D0 - 1) * Real.exp (-2 * lam * t) := by
    have : 0 ≤ Real.exp D0 - 1 := sub_nonneg.2 (Real.one_le_exp ENNReal.toReal_nonneg); positivity
  have hlog1 : D t ≤ Real.log (1 + (Real.exp D0 - 1) * Real.exp (-2 * lam * t)) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _)
      (by linarith [hmul] : Real.exp (D t) ≤ 1 + (Real.exp D0 - 1) * Real.exp (-2 * lam * t))
  refine ⟨hlog1, hlog1.trans <| (by simpa using Real.log_le_sub_one_of_pos h1_pos :
      Real.log (1 + (Real.exp D0 - 1) * Real.exp (-2 * lam * t)) ≤
        (Real.exp D0 - 1) * Real.exp (-2 * lam * t)).trans_eq ?_⟩
  by_cases hD0z : D0 = 0 <;> [simp [C, hD0z]; (dsimp [C]; field_simp [hD0z])]

/-- **Corollary 1** (`\label{cor:renyicor}`, `\label{eq:exponentialalpha}`,
`iclr2023_conference.tex:308-314, 649-659`): under the hypotheses of Theorem 2, for every
$\alpha \in (0, 2]$,
$D_\alpha(\rho_t \mid \pi) \le \frac{e^{D_2(\rho_0 \mid \pi)} - 1}{D_\alpha(\rho_0 \mid \pi)}
D_\alpha(\rho_0 \mid \pi) e^{-2\lambda t}$. -/
theorem oneSVGD_renyiAlpha_exp_decay {d : ℕ}
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {π : EuclideanSpace ℝ (Fin d) → ℝ}
    {a b T t lam α : ℝ} (hα₀ : 0 < α) (hα₂ : α ≤ 2)
    (ht : t ∈ Icc 0 T) (hsub : Icc 0 T ⊆ Ioo a b)
    (hρ_prob : ∀ s ∈ Ioo a b, IsSmoothProbDensity (ρ s)) (hπ : IsSmoothProbDensity π)
    (hce : TauCeti.IsContinuityEquation (fun s ↦ densityMeasure (ρ s))
      (fun s ↦ betaSVGDFlow k 1 (ρ s) π) a b)
    (hρ_diff : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ioo a b ×ˢ univ))
    (hv_diff : ContDiffOn ℝ 1 (Function.uncurry fun s ↦ betaSVGDFlow k 1 (ρ s) π)
      (Ioo a b ×ˢ univ))
    (hSPI : SteinPoincare k π lam)
    (hF_int : ∀ t₀ ∈ Icc 0 T, Integrable (fun x ↦ (ρ t₀ x / π x) * ρ t₀ x))
    (hdom : ∀ t₀ ∈ Icc 0 T, ∃ (s : Set ℝ) (B : EuclideanSpace ℝ (Fin d) → ℝ),
      s ∈ 𝓝 t₀ ∧ s ⊆ Ioo a b ∧ Integrable B ∧
      ∀ x, ∀ u ∈ s, |2 * (ρ u x / π x) * deriv (fun r ↦ ρ r x) u| ≤ B x)
    (hvec_int : ∀ t₀ ∈ Icc 0 T, Integrable (fun x ↦
      ((ρ t₀ x / π x) * ρ t₀ x) • betaSVGDFlow k 1 (ρ t₀) π x))
    (hdiv_int : ∀ t₀ ∈ Icc 0 T, Integrable (eucDiv (fun x ↦
      ((ρ t₀ x / π x) * ρ t₀ x) • betaSVGDFlow k 1 (ρ t₀) π x)))
    (hk_int : ∀ t₀ ∈ Icc 0 T, ∀ x, Integrable (fun y ↦ k x y • logRatioGrad (ρ t₀) π y)
      (densityMeasure (ρ t₀)))
    (hk_prod : ∀ t₀ ∈ Icc 0 T,
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        k p.1 p.2 * ⟪logRatioGrad (ρ t₀) π p.1, logRatioGrad (ρ t₀) π p.2⟫_ℝ)
        ((densityMeasure (ρ t₀)).prod (densityMeasure (ρ t₀)))) :
    let Dα0 := (InformationTheory.renyiDiv (ENNReal.ofReal α)
      (densityMeasure (ρ 0)) (densityMeasure π)).toReal
    let D20 := (InformationTheory.renyiDiv 2 (densityMeasure (ρ 0)) (densityMeasure π)).toReal
    (InformationTheory.renyiDiv (ENNReal.ofReal α) (densityMeasure (ρ t))
      (densityMeasure π)).toReal ≤
      ((Real.exp D20 - 1) / Dα0) * Dα0 * Real.exp (-2 * lam * t) := by
  intro Dα0 D20; have h0_mem : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 (ht.1.trans ht.2)
  have := (hρ_prob t (hsub ht)).isProbabilityMeasure
  have := (hρ_prob 0 (hsub h0_mem)).isProbabilityMeasure; have := hπ.isProbabilityMeasure
  have hα_le2 : ENNReal.ofReal α ≤ 2 :=
    (show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num) ▸ ENNReal.ofReal_le_ofReal hα₂
  have h2_ne_top : ∀ s ∈ Icc 0 T, InformationTheory.renyiDiv 2 (densityMeasure (ρ s))
      (densityMeasure π) ≠ ∞ := fun s hs ↦ by
    simpa [← show (2 : ℝ≥0∞) = ENNReal.ofReal (1 + 1) by norm_num] using
      renyiDiv_densityMeasure_ne_top (hρ_prob s (hsub hs)) hπ (β := 1) (by norm_num)
        one_ne_zero (by simpa using hF_int s hs)
  refine ((ENNReal.toReal_mono (h2_ne_top t ht) (InformationTheory.renyiDiv_le_renyiDiv
    hα_le2)).trans (oneSVGD_renyiTwo_exp_decay ht hsub hρ_prob hπ hce hρ_diff hv_diff hSPI hF_int
      hdom hvec_int hdiv_int hk_int hk_prod).2).trans_eq ?_
  change ((Real.exp D20 - 1) / D20) * D20 * Real.exp (-2 * lam * t) =
    ((Real.exp D20 - 1) / Dα0) * Dα0 * Real.exp (-2 * lam * t)
  have hnum : ((Real.exp D20 - 1) / D20) * D20 = Real.exp D20 - 1 := by
    by_cases h : D20 = 0 <;> [simp [h]; field_simp [h]]
  rw [hnum]; by_cases hDα0z : Dα0 = 0
  · have hmeas_eq := (InformationTheory.renyiDiv_eq_zero_iff (ENNReal.ofReal_pos.2 hα₀).ne').1 <|
      ((ENNReal.toReal_eq_zero_iff _).1 hDα0z).resolve_right (ne_top_of_le_ne_top
        (h2_ne_top 0 h0_mem) (InformationTheory.renyiDiv_le_renyiDiv hα_le2))
    have hD20z : D20 = 0 := by dsimp [D20]; rw [hmeas_eq, InformationTheory.renyiDiv_self]; simp
    simp [hDα0z, hD20z]
  · field_simp [hDα0z]

end OneSVGDExponentialDecay

/-! ### Non-Equilibrium Explicit 1-SVGD Flow Witness -/

section OneSVGDNoneqWitness

/-- Non-equilibrium 1D Gaussian perturbation density solving the $1$-SVGD continuity equation
for `steinPoincareKernel1D` and `stdGaussian1D`:
$\rho_t(x) = \pi(x)\bigl(1 + \tfrac{1}{2} e^{-t} x_0 e^{-x_0^2 / 2}\bigr)$. -/
noncomputable def oneSVGDNoneqDensity (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  stdGaussian1D x * (1 + (1 / 2 : ℝ) * Real.exp (-t) * (x 0 * Real.exp (-(x 0) ^ 2 / 2)))

/-- Definitional unfolding of `oneSVGDNoneqDensity`. -/
theorem oneSVGDNoneqDensity_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    oneSVGDNoneqDensity t x =
      stdGaussian1D x *
        (1 + (1 / 2 : ℝ) * Real.exp (-t) * (x 0 * Real.exp (-(x 0) ^ 2 / 2))) := (rfl)

/-- Coordinate evaluation of `oneSVGDNoneqDensity`. -/
@[simp] theorem oneSVGDNoneqDensity_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    oneSVGDNoneqDensity t x = ProbabilityTheory.gaussianPDFReal 0 1 (x 0) *
      (1 + (1 / 2 : ℝ) * Real.exp (-t) * (x 0 * Real.exp (-(x 0) ^ 2 / 2))) := by
  rw [oneSVGDNoneqDensity_def, stdGaussian1D_apply]

local notation "φ₀" => ProbabilityTheory.gaussianPDFReal 0 1
local notation "E1" => EuclideanSpace ℝ (Fin 1)
local notation "e₀" => EuclideanSpace.basisFun (Fin 1) ℝ 0
private noncomputable abbrev proj0 : E1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
private noncomputable def lineToEuc1 (t : ℝ) : E1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
@[simp] private lemma lineToEuc1_apply (t : ℝ) (i : Fin 1) : lineToEuc1 t i = t := rfl
private lemma cont_lineToEuc1 : Continuous lineToEuc1 :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ ↦ continuous_id)
private noncomputable def euc1Equiv : E1 ≃ᵐ ℝ :=
  ⟨⟨fun x ↦ x 0, lineToEuc1, fun x ↦ by ext i; fin_cases i; rfl, fun _ ↦ rfl⟩,
    proj0.continuous.measurable, cont_lineToEuc1.measurable⟩
private lemma mp_euc1 : MeasurePreserving euc1Equiv volume volume :=
  TauCeti.volume_preserving_euclideanSpace_proj (ι := Fin 1) (0 : Fin 1)
private lemma int_euc1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E1 → F) :
    ∫ x : E1, f x = ∫ t : ℝ, f (lineToEuc1 t) := (mp_euc1.symm.integral_comp' f).symm
private lemma int_euc1_iff {F : Type*} [NormedAddCommGroup F] (f : E1 → F) :
    Integrable f (volume : Measure E1) ↔ Integrable (fun t : ℝ ↦ f (lineToEuc1 t)) volume :=
  (mp_euc1.symm.integrable_comp_emb euc1Equiv.symm.measurableEmbedding (g := f)).symm
private lemma norm_e₀ : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.norm_eq_one 0
private lemma div_proj0 {h : ℝ → ℝ} {h' : ℝ} {x : E1} (hh : HasDerivAt h h' (x 0)) :
    eucDiv (fun y : E1 ↦ h (y 0) • e₀) x = h' := by
  have hf : HasFDerivAt (fun y : E1 ↦ h (y 0) • e₀) ((h' • proj0).smulRight e₀) x :=
    (hh.comp_hasFDerivAt x proj0.hasFDerivAt).smul_const e₀
  rw [← trace_jacobianMatrix, Matrix.trace, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Matrix.diag_apply, jacobianMatrix_apply, hf.fderiv]
  simp [EuclideanSpace.basisFun_apply]
private lemma int_pi_norm_le {F : Type*} [NormedAddCommGroup F] {f : E1 → F} (C : ℝ)
    (hm : AEStronglyMeasurable f volume) (hbd : ∀ x, ‖f x‖ ≤ C * stdGaussian1D x) : Integrable f :=
  (isSmoothProbDensity_stdGaussian1D.integrable.const_mul C).mono' hm (ae_of_all _ hbd)
private noncomputable def g₀ (z : ℝ) : ℝ := z * Real.exp (-z ^ 2 / 2)
private noncomputable def g₀' (z : ℝ) : ℝ := (1 - z ^ 2) * Real.exp (-z ^ 2 / 2)
private noncomputable def f₀ (t z : ℝ) : ℝ := 1 + (1 / 2 : ℝ) * Real.exp (-t) * g₀ z
private noncomputable def kG (z w : ℝ) : ℝ :=
  stdGaussianCDF1D (min z w) * (1 - stdGaussianCDF1D (max z w))
private lemma cdf_bd (x : ℝ) : 0 < stdGaussianCDF1D x ∧ stdGaussianCDF1D x < 1 :=
  ⟨stdGaussianCDF1D_def x ▸ TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x,
    stdGaussianCDF1D_def x ▸ TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x⟩
private lemma cont_cdf : Continuous stdGaussianCDF1D :=
  continuous_iff_continuousAt.2 fun z ↦ (hasDerivAt_stdGaussianCDF1D z).continuousAt
private lemma cont_φ₀ : Continuous φ₀ := continuous_iff_continuousAt.2 fun z ↦
  (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 z).continuousAt
private lemma kG_bd (z w : ℝ) : 0 ≤ kG z w ∧ kG z w ≤ 1 :=
  ⟨mul_nonneg (cdf_bd _).1.le (by linarith [(cdf_bd (max z w)).2]), by
    dsimp [kG]; nlinarith [cdf_bd (min z w), cdf_bd (max z w)]⟩
private lemma spk_mul_pi (x y : E1) :
    steinPoincareKernel1D x y * stdGaussian1D y = kG (x 0) (y 0) / stdGaussian1D x := by
  rw [steinPoincareKernel1D_def]; change kG (x 0) (y 0) / _ * _ = _
  rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (stdGaussian1D_pos y).ne']
private lemma dhalf_sq (z : ℝ) : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / 2) (-z) z :=
  (((hasDerivAt_id z).pow 2).neg.div_const 2).congr_deriv (by simp; ring)
private lemma dg₀ (z : ℝ) : HasDerivAt g₀ (g₀' z) z :=
  ((hasDerivAt_id z).mul (dhalf_sq z).exp).congr_deriv (by simp [g₀']; ring)
private lemma cont_g₀ : Continuous g₀ := continuous_iff_continuousAt.2 (dg₀ · |>.continuousAt)
private lemma cont_g₀' : Continuous g₀' := by
  change Continuous (fun z : ℝ ↦ (1 - z ^ 2) * Real.exp (-z ^ 2 / 2)); fun_prop
private lemma cont_spk : Continuous (fun p : E1 × E1 ↦ steinPoincareKernel1D p.1 p.2) := by
  simp_rw [steinPoincareKernel1D_def]; have := cont_cdf; have := proj0.continuous
  have := isSmoothProbDensity_stdGaussian1D.continuous
  exact Continuous.div (by fun_prop) (by fun_prop)
    fun p ↦ (mul_pos (stdGaussian1D_pos p.1) (stdGaussian1D_pos p.2)).ne'
private lemma sq_exp_le (z : ℝ) : z ^ 2 * Real.exp (-z ^ 2) ≤ Real.exp (-1) :=
  (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (z ^ 2 - 1)] :
    z ^ 2 ≤ Real.exp (z ^ 2 - 1)) (Real.exp_pos (-z ^ 2)).le).trans_eq
    (by rw [← Real.exp_add, show z ^ 2 - 1 + -z ^ 2 = -1 by ring])
private lemma sq_g₀_le (z : ℝ) : g₀ z ^ 2 ≤ Real.exp (-1) := by
  rw [g₀, mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (-z ^ 2 / 2) = -z ^ 2 by ring]
  exact sq_exp_le z
private lemma abs_g₀_le1 (z : ℝ) : |g₀ z| ≤ 1 := by
  nlinarith [abs_nonneg (g₀ z), sq_abs (g₀ z),
    (sq_g₀_le z).trans (Real.exp_le_one_iff.2 (by norm_num))]
private lemma f₀_bd {t : ℝ} (ht : -1 < t) (z : ℝ) : 1 / 10 ≤ f₀ t z ∧ f₀ t z ≤ 2 := by
  have : |(1 / 2 : ℝ) * Real.exp (-t) * g₀ z| < 9 / 10 := by
    rw [← sq_lt_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow, mul_pow, ← Real.exp_nat_mul,
      show (2 : ℕ) * -t = -2 * t by ring]
    have := (Real.exp_add (-2 * t) (-1)).symm ▸ Real.exp_lt_exp.2 (by linarith : -2 * t + -1 < 1)
    nlinarith [sq_g₀_le z, Real.exp_pos (-2 * t), Real.exp_one_lt_d9]
  have := abs_lt.1 this; exact ⟨by dsimp [f₀]; linarith, by dsimp [f₀]; linarith⟩
private lemma f₀_pos {t : ℝ} (ht : -1 < t) (z : ℝ) : 0 < f₀ t z := by linarith [(f₀_bd ht z).1]
private lemma noneq_eq (t : ℝ) (x : E1) :
    oneSVGDNoneqDensity t x = stdGaussian1D x * f₀ t (x 0) := rfl
private lemma noneq_div (t : ℝ) (x : E1) :
    oneSVGDNoneqDensity t x / stdGaussian1D x = f₀ t (x 0) :=
  (noneq_eq t x).symm ▸ mul_div_cancel_left₀ _ (stdGaussian1D_pos x).ne'
private lemma contDiff_f₀ : ContDiff ℝ 1 (fun p : ℝ × E1 ↦ f₀ p.1 (p.2 0)) :=
  contDiff_const.add ((contDiff_const.mul (Real.contDiff_exp.comp contDiff_fst.neg)).mul
    ((proj0.contDiff.comp contDiff_snd).mul (Real.contDiff_exp.comp
      ((((proj0.contDiff.comp contDiff_snd).pow 2).neg).div_const 2))))
private lemma int_g₀' : Integrable g₀' := by
  refine ((ProbabilityTheory.integrable_gaussianPDFReal 0 2).const_mul (5 * Real.sqrt
    (4 * Real.pi))).mono' cont_g₀'.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  have h24 : z ^ 2 * Real.exp (-z ^ 2 / 4) ≤ 4 := by
    have h := (sq_exp_le (z / 2)).trans (Real.exp_le_one_iff.2 (by norm_num))
    rw [show -(z / 2) ^ 2 = -z ^ 2 / 4 by ring] at h; linarith
  have hpdf : 5 * Real.sqrt (4 * Real.pi) * ProbabilityTheory.gaussianPDFReal 0 2 z =
      5 * Real.exp (-z ^ 2 / 4) := by
    rw [ProbabilityTheory.gaussianPDFReal_def]; simp only [NNReal.coe_ofNat, sub_zero]
    rw [show (2 * Real.pi * 2 : ℝ) = 4 * Real.pi by ring]
    field_simp [(Real.sqrt_pos.2 (by positivity : 0 < 4 * Real.pi)).ne']; ring_nf
  rw [Real.norm_eq_abs, hpdf, g₀', abs_mul, abs_of_pos (Real.exp_pos _), show Real.exp
    (-z ^ 2 / 2) = Real.exp (-z ^ 2 / 4) * Real.exp (-z ^ 2 / 4) by rw [← Real.exp_add]; ring_nf]
  have h1z : |1 - z ^ 2| ≤ 1 + z ^ 2 :=
    (abs_sub 1 (z ^ 2)).trans_eq (by simp [abs_of_nonneg (sq_nonneg z)])
  nlinarith [mul_le_mul_of_nonneg_right h1z (Real.exp_pos (-z ^ 2 / 4)).le,
    Real.exp_le_one_iff.2 (by linarith [sq_nonneg z] : -z ^ 2 / 4 ≤ 0), Real.exp_pos (-z ^ 2 / 4)]
private lemma int_φ₀_g₀ : Integrable (fun z ↦ φ₀ z * g₀ z) :=
  (ProbabilityTheory.integrable_gaussianPDFReal 0 1).mono' (cont_φ₀.measurable.mul
    cont_g₀.measurable).aestronglyMeasurable (ae_of_all _ fun z ↦ by
      have hp := ProbabilityTheory.gaussianPDFReal_nonneg 0 1 z
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
      exact mul_le_of_le_one_right hp (abs_g₀_le1 z))
private lemma integ_φ₀_g₀ : ∫ z, φ₀ z * g₀ z = 0 := by
  have hneg := integral_comp_neg_Ioi (0 : ℝ) (fun z ↦ φ₀ z * g₀ z)
  simp_rw [fun z ↦ show φ₀ (-z) * g₀ (-z) = -(φ₀ z * g₀ z) by
    rw [TauCeti.Probability.gaussianPDFReal_zero_neg]; simp only [g₀, neg_sq]; ring,
    integral_neg, neg_zero] at hneg
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)), setIntegral_union
    (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi int_φ₀_g₀.integrableOn
    int_φ₀_g₀.integrableOn, ← hneg, neg_add_cancel]
private lemma d_φ₀_exp (w : ℝ) : HasDerivAt (fun s ↦ φ₀ s * Real.exp (-s ^ 2 / 2))
    (-2 * φ₀ w * g₀ w) w := ((TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 w).mul
  (dhalf_sq w).exp).congr_deriv (by simp only [NNReal.coe_one, sub_zero, div_one, g₀]; ring)
private lemma integ_Ioi_φ₀_g₀ (z : ℝ) :
    ∫ w in Ioi z, φ₀ w * g₀ w = (1 / 2) * φ₀ z * Real.exp (-z ^ 2 / 2) := by
  let F : ℝ → ℝ := fun w ↦ -(1 / 2) * (φ₀ w * Real.exp (-w ^ 2 / 2))
  have hF0 : Tendsto F atTop (𝓝 0) := by
    rw [show F = fun w ↦ -(1 / 2) * (√(2 * Real.pi))⁻¹ * Real.exp (-(w ^ 2)) from funext
      fun w ↦ by dsimp [F]; rw [TauCeti.Probability.gaussianPDFReal_zero_one, mul_assoc,
        mul_assoc, ← Real.exp_add]; ring_nf]
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_pow_atTop two_ne_zero))).const_mul (-(1 / 2) * (√(2 * Real.pi))⁻¹)
  have hc : Continuous (fun w ↦ φ₀ w * g₀ w) := cont_φ₀.mul cont_g₀
  exact (tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi z int_φ₀_g₀.integrableOn
    tendsto_id) ((hF0.sub_const (F z)).congr fun b ↦
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ ↦ ((d_φ₀_exp w).const_mul
        (-(1 / 2))).congr_deriv (by ring)) (hc.intervalIntegrable z b)).symm)).trans
    (by dsimp [F]; ring)
private lemma ibp_cdf_g₀' (c a b : ℝ) : ∫ w in a..b, (stdGaussianCDF1D w - c) * g₀' w =
    (stdGaussianCDF1D b - c) * g₀ b - (stdGaussianCDF1D a - c) * g₀ a -
      ∫ w in a..b, φ₀ w * g₀ w := by
  simpa using intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun w _ ↦ (hasDerivAt_stdGaussianCDF1D w).sub_const c) (fun w _ ↦ dg₀ w)
    (cont_φ₀.intervalIntegrable a b) (cont_g₀'.intervalIntegrable a b)
private lemma tendsto_cdf_sub_mul_g₀ {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Tendsto (fun w ↦ (stdGaussianCDF1D w - c) * g₀ w) (cocompact ℝ) (𝓝 0) := by
  have hg₀ : Tendsto g₀ (cocompact ℝ) (𝓝 0) := by
    simpa only [mul_zero] using
      (TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.const_mul
        (Real.sqrt (2 * Real.pi))).congr fun z ↦ by
          rw [TauCeti.Probability.gaussianPDFReal_zero_one, g₀]
          field_simp [(Real.sqrt_pos.2 (by positivity : 0 < 2 * Real.pi)).ne']
  refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun w ↦ ?_) (by simpa [Real.norm_eq_abs] using hg₀.norm))
  rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _)
    (abs_le.2 ⟨by linarith [(cdf_bd w).1], by linarith [(cdf_bd w).2]⟩)
private lemma integ_kG_g₀' (z : ℝ) :
    ∫ w, kG z w * g₀' w = (1 / 2) * φ₀ z * Real.exp (-z ^ 2 / 2) := by
  let Φ := stdGaussianCDF1D
  have hint_k : Integrable (fun w ↦ kG z w * g₀' w) := int_g₀'.abs.mono' (((cont_cdf.comp
    (continuous_const.min continuous_id)).mul (continuous_const.sub (cont_cdf.comp
    (continuous_const.max continuous_id)))).mul cont_g₀').aestronglyMeasurable
    (ae_of_all _ fun w ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kG_bd z w).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (kG_bd z w).2)
  have hIic : ∫ w in Iic z, kG z w * g₀' w =
      (1 - Φ z) * (Φ z * g₀ z - ∫ w in Iic z, φ₀ w * g₀ w) := by
    have h1 : Tendsto (fun a ↦ Φ z * g₀ z - Φ a * g₀ a) atBot (𝓝 (Φ z * g₀ z)) := by
      simpa using tendsto_const_nhds.sub
        ((tendsto_cdf_sub_mul_g₀ le_rfl zero_le_one).mono_left atBot_le_cocompact)
    have h2 : Tendsto (fun a ↦ ∫ w in a..z, φ₀ w * g₀ w) atBot
        (𝓝 (∫ w in Iic z, φ₀ w * g₀ w)) := by
      simpa only [id_eq] using
        intervalIntegral_tendsto_integral_Iic z int_φ₀_g₀.integrableOn tendsto_id
    refine tendsto_nhds_unique (by simpa only [id_eq] using
      intervalIntegral_tendsto_integral_Iic z hint_k.integrableOn tendsto_id)
      (((h1.sub h2).const_mul (1 - Φ z)).congr' (eventually_atBot.2 ⟨z, fun a haz ↦ by
        have hibp : ∫ w in a..z, Φ w * g₀' w = Φ z * g₀ z - Φ a * g₀ a -
            ∫ w in a..z, φ₀ w * g₀ w := by simpa using ibp_cdf_g₀' 0 a z
        rw [← hibp, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le haz,
          intervalIntegral.integral_of_le haz]
        exact setIntegral_congr_fun measurableSet_Ioc fun w hw ↦ by
          simp [kG, Φ, min_eq_right hw.2, max_eq_left hw.2]; ring⟩))
  have hIoi : ∫ w in Ioi z, kG z w * g₀' w =
      (-Φ z) * (-(Φ z - 1) * g₀ z - ∫ w in Ioi z, φ₀ w * g₀ w) := by
    have h1 : Tendsto (fun b ↦ (Φ b - 1) * g₀ b - (Φ z - 1) * g₀ z) atTop
        (𝓝 (-(Φ z - 1) * g₀ z)) := by
      simpa only [zero_sub, neg_mul] using ((tendsto_cdf_sub_mul_g₀ zero_le_one le_rfl).mono_left
        atTop_le_cocompact).sub_const ((Φ z - 1) * g₀ z)
    have h2 : Tendsto (fun b ↦ ∫ w in z..b, φ₀ w * g₀ w) atTop
        (𝓝 (∫ w in Ioi z, φ₀ w * g₀ w)) := by
      simpa only [id_eq] using
        intervalIntegral_tendsto_integral_Ioi z int_φ₀_g₀.integrableOn tendsto_id
    refine tendsto_nhds_unique (by simpa only [id_eq] using
      intervalIntegral_tendsto_integral_Ioi z hint_k.integrableOn tendsto_id)
      (((h1.sub h2).const_mul (-Φ z)).congr' (eventually_atTop.2 ⟨z, fun b hzb ↦ by
        rw [← ibp_cdf_g₀' 1 z b, ← intervalIntegral.integral_const_mul,
          intervalIntegral.integral_of_le hzb, intervalIntegral.integral_of_le hzb]
        exact setIntegral_congr_fun measurableSet_Ioc fun w hw ↦ by
          simp [kG, Φ, min_eq_left hw.1.le, max_eq_right hw.1.le]; ring⟩))
  have hsum : (∫ w in Iic z, φ₀ w * g₀ w) + ∫ w in Ioi z, φ₀ w * g₀ w = 0 := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi int_φ₀_g₀.integrableOn
      int_φ₀_g₀.integrableOn, Iic_union_Ioi, setIntegral_univ]; exact integ_φ₀_g₀
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := z), setIntegral_union (Iic_disjoint_Ioi le_rfl)
    measurableSet_Ioi hint_k.integrableOn hint_k.integrableOn, hIic, hIoi,
    show ∫ w in Iic z, φ₀ w * g₀ w = -(∫ w in Ioi z, φ₀ w * g₀ w) by linarith [hsum],
    integ_Ioi_φ₀_g₀ z]; ring
private lemma noneq_lrg_pos {t : ℝ} {y : E1} (hy : 0 < oneSVGDNoneqDensity t y) :
    logRatioGrad (oneSVGDNoneqDensity t) stdGaussian1D y =
      (((1 / 2 : ℝ) * Real.exp (-t) * g₀' (y 0)) / f₀ t (y 0)) • e₀ := by
  have hfac : 0 < f₀ t (y 0) :=
    (mul_pos_iff_of_pos_left (stdGaussian1D_pos y)).1 (noneq_eq t y ▸ hy)
  have hgp : HasGradientAt (fun z : E1 ↦ f₀ t (z 0))
      (((1 / 2 : ℝ) * Real.exp (-t) * g₀' (y 0)) • e₀) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (((((dg₀ (y 0)).const_mul ((1 / 2 : ℝ) * Real.exp (-t))).const_add 1).hasFDerivAt).comp
      y proj0.hasFDerivAt).congr_fderiv ?_
    ext z; simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
      EuclideanSpace.basisFun_apply, mul_comm]
  have hlog : gradient (fun z : E1 ↦ Real.log (f₀ t (z 0))) y =
      (f₀ t (y 0))⁻¹ • (((1 / 2 : ℝ) * Real.exp (-t) * g₀' (y 0)) • e₀) :=
    ((Real.hasDerivAt_log hfac.ne').comp_hasGradientAt (g := fun z : E1 ↦ f₀ t (z 0))
      hgp).gradient
  rw [logRatioGrad_def, show (fun z ↦ Real.log (oneSVGDNoneqDensity t z / stdGaussian1D z)) =
    fun z ↦ Real.log (f₀ t (z 0)) from funext fun z ↦ congrArg Real.log (noneq_div t z),
    hlog, smul_smul, inv_mul_eq_div]
private lemma noneq_prod_grad (t : ℝ) (x y : E1) :
    (ENNReal.ofReal (oneSVGDNoneqDensity t y)).toReal •
        (steinPoincareKernel1D x y • logRatioGrad (oneSVGDNoneqDensity t) stdGaussian1D y) =
      (if 0 < oneSVGDNoneqDensity t y then steinPoincareKernel1D x y * stdGaussian1D y *
        ((1 / 2 : ℝ) * Real.exp (-t) * g₀' (y 0)) else 0) • e₀ := by
  by_cases hy : 0 < oneSVGDNoneqDensity t y
  · rw [ite_eq_left_iff.2 fun h ↦ absurd hy h, ENNReal.toReal_ofReal hy.le, noneq_lrg_pos hy,
      smul_smul, smul_smul, noneq_eq]; congr 1
    field_simp [((mul_pos_iff_of_pos_left (stdGaussian1D_pos y)).1 (noneq_eq t y ▸ hy)).ne']
  · rw [ite_eq_right_iff.2 fun h ↦ absurd h hy, ENNReal.ofReal_of_nonpos (not_lt.1 hy),
      ENNReal.toReal_zero, zero_smul, zero_smul]
private lemma noneq_prob {t : ℝ} (ht : -1 < t) : IsSmoothProbDensity (oneSVGDNoneqDensity t) :=
  (isSmoothProbDensity_def _).2 ⟨isSmoothProbDensity_stdGaussian1D.contDiff.mul
    (contDiff_f₀.comp (contDiff_const.prodMk contDiff_id)),
    fun y ↦ mul_pos (stdGaussian1D_pos y) (f₀_pos ht (y 0)), by
      rw [int_euc1, show (fun w : ℝ ↦ oneSVGDNoneqDensity t (lineToEuc1 w)) = fun w ↦
          φ₀ w + ((1 / 2 : ℝ) * Real.exp (-t)) * (φ₀ w * g₀ w) from funext fun w ↦ by
            simp [lineToEuc1_apply, g₀]; ring, integral_add
          (ProbabilityTheory.integrable_gaussianPDFReal 0 1) (int_φ₀_g₀.const_mul _),
        integral_const_mul, integ_φ₀_g₀, mul_zero, add_zero,
        ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero]⟩
private lemma noneq_grad_cont {t : ℝ} (ht : -1 < t) :
    Continuous (logRatioGrad (oneSVGDNoneqDensity t) stdGaussian1D) := by
  rw [show logRatioGrad (oneSVGDNoneqDensity t) stdGaussian1D = fun y ↦ (((1 / 2 : ℝ) *
    Real.exp (-t) * g₀' (y 0)) / f₀ t (y 0)) • e₀ from funext fun y ↦ noneq_lrg_pos
    ((noneq_prob ht).pos y)]
  exact ((continuous_const.mul (cont_g₀'.comp proj0.continuous)).div (contDiff_f₀.continuous.comp
    (continuous_const.prodMk continuous_id)) fun y ↦ (f₀_pos ht (y 0)).ne').smul continuous_const
private lemma noneq_flow {t : ℝ} (ht : -1 < t) (x : E1) :
    betaSVGDFlow steinPoincareKernel1D 1 (oneSVGDNoneqDensity t) stdGaussian1D x =
      -((1 / 4 : ℝ) * Real.exp (-t) * Real.exp (-(x 0) ^ 2 / 2) / f₀ t (x 0)) • e₀ := by
  have hρ := noneq_prob ht
  have hite : ∀ y, (if 0 < oneSVGDNoneqDensity t y then steinPoincareKernel1D x y *
      stdGaussian1D y * ((1 / 2 : ℝ) * Real.exp (-t) * g₀' (y 0)) else 0) =
      steinPoincareKernel1D x y * stdGaussian1D y * ((1 / 2 : ℝ) * Real.exp (-t) * g₀' (y 0)) :=
    fun y ↦ ite_eq_left_iff.2 fun h ↦ absurd (hρ.pos y) h
  rw [betaSVGDFlow_def, kernelizedWassersteinGrad_def, densityMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hρ.measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [noneq_prod_grad t x, hite, integral_smul_const, int_euc1, show ∀ w : ℝ,
      steinPoincareKernel1D x (lineToEuc1 w) * stdGaussian1D (lineToEuc1 w) * ((1 / 2 : ℝ) *
      Real.exp (-t) * g₀' (lineToEuc1 w 0)) = (((1 / 2 : ℝ) * Real.exp (-t)) / stdGaussian1D x) *
      (kG (x 0) w * g₀' w) from fun w ↦ by rw [spk_mul_pi, lineToEuc1_apply]; ring,
    integral_const_mul, integ_kG_g₀' (x 0), Real.rpow_one, noneq_eq, smul_smul, neg_smul,
    stdGaussian1D_apply x]
  congr 1; field_simp [(ProbabilityTheory.gaussianPDFReal_pos 0 1 (x 0) one_ne_zero).ne',
    (f₀_pos ht (x 0)).ne']; ring_nf
private lemma noneq_dt (u : ℝ) (x : E1) : HasDerivAt (fun r ↦ oneSVGDNoneqDensity r x)
    (-(1 / 2) * Real.exp (-u) * φ₀ (x 0) * g₀ (x 0)) u :=
  (((((hasDerivAt_neg u).exp).const_mul ((1 / 2 : ℝ) * g₀ (x 0))).const_add 1).const_mul
    (stdGaussian1D x) |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by
      simp only [oneSVGDNoneqDensity_apply, stdGaussian1D_apply, g₀]; ring)).congr_deriv
    (by simp [stdGaussian1D_apply]; ring)
private lemma noneq_sq_flow {t₀ : ℝ} (ht₀ : -1 < t₀) :
    (fun x ↦ ((oneSVGDNoneqDensity t₀ x / stdGaussian1D x) * oneSVGDNoneqDensity t₀ x) •
      betaSVGDFlow steinPoincareKernel1D 1 (oneSVGDNoneqDensity t₀) stdGaussian1D x) =
    fun x ↦ (-(1 / 4 : ℝ) * Real.exp (-t₀) * (f₀ t₀ (x 0) * (φ₀ (x 0) * Real.exp
      (-(x 0) ^ 2 / 2)))) • e₀ := funext fun x ↦ by
  rw [noneq_flow ht₀ x, smul_smul, noneq_div, noneq_eq, stdGaussian1D_apply]; congr 1
  field_simp [(f₀_pos ht₀ (x 0)).ne']
private lemma noneq_hk_int {t₀ : ℝ} (ht₀ : -1 < t₀) (x : E1) :
    Integrable (fun y ↦ steinPoincareKernel1D x y • logRatioGrad (oneSVGDNoneqDensity t₀)
      stdGaussian1D y) (densityMeasure (oneSVGDNoneqDensity t₀)) := by
  have hρt := noneq_prob ht₀
  have hc_nn : 0 ≤ (1 / 2 : ℝ) * Real.exp (-t₀) / stdGaussian1D x :=
    div_nonneg (by positivity) (stdGaussian1D_pos x).le
  rw [integrable_densityMeasure_iff hρt.measurable (fun y ↦ (hρt.pos y).le), int_euc1_iff]
  refine (int_g₀'.abs.const_mul ((1 / 2 : ℝ) * Real.exp (-t₀) / stdGaussian1D x)).mono'
    ((hρt.continuous.comp cont_lineToEuc1).smul (((cont_spk.comp (continuous_const.prodMk
      continuous_id)).comp cont_lineToEuc1).smul ((noneq_grad_cont ht₀).comp
        cont_lineToEuc1))).aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
  rw [show oneSVGDNoneqDensity t₀ (lineToEuc1 w) • (steinPoincareKernel1D x (lineToEuc1 w) •
      logRatioGrad (oneSVGDNoneqDensity t₀) stdGaussian1D (lineToEuc1 w)) = (kG (x 0) w *
      ((1 / 2 : ℝ) * Real.exp (-t₀) / stdGaussian1D x) * g₀' w) • e₀ by
        rw [smul_smul, noneq_lrg_pos (hρt.pos _), smul_smul, noneq_eq, lineToEuc1_apply]
        congr 1; field_simp [(f₀_pos ht₀ w).ne']
        rw [show stdGaussian1D (lineToEuc1 w) * steinPoincareKernel1D x (lineToEuc1 w) =
          kG (x 0) w / stdGaussian1D x by rw [mul_comm, spk_mul_pi, lineToEuc1_apply]]; ring,
    norm_smul, norm_e₀, mul_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (mul_nonneg (kG_bd (x 0) w).1 hc_nn)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hc_nn (kG_bd (x 0) w).2) (abs_nonneg _)
private lemma noneq_hk_prod {t₀ : ℝ} (ht₀ : -1 < t₀) :
    Integrable (fun p : E1 × E1 ↦ steinPoincareKernel1D p.1 p.2 * ⟪logRatioGrad
      (oneSVGDNoneqDensity t₀) stdGaussian1D p.1, logRatioGrad (oneSVGDNoneqDensity t₀)
      stdGaussian1D p.2⟫_ℝ) ((densityMeasure (oneSVGDNoneqDensity t₀)).prod
      (densityMeasure (oneSVGDNoneqDensity t₀))) := by
  have hρt := noneq_prob ht₀; have hπ := isSmoothProbDensity_stdGaussian1D
  have := sigmaFinite_densityMeasure (oneSVGDNoneqDensity t₀)
  let c := (1 / 2 : ℝ) * Real.exp (-t₀)
  let g1 : E1 → ℝ := fun y ↦ (stdGaussian1D y)⁻¹ * (c * |g₀' (y 0)| / f₀ t₀ (y 0))
  have hg1_int : Integrable g1 (densityMeasure (oneSVGDNoneqDensity t₀)) := by
    rw [integrable_densityMeasure_iff hρt.measurable (fun y ↦ (hρt.pos y).le), int_euc1_iff]
    exact (int_g₀'.abs.const_mul c).congr (ae_of_all _ fun w ↦ by
      dsimp only [g1, smul_eq_mul]; rw [noneq_eq, lineToEuc1_apply]
      field_simp [(hπ.pos _).ne', (f₀_pos ht₀ w).ne']
      exact (mul_div_cancel_right₀ _ (hπ.pos _).ne').symm)
  refine (hg1_int.mul_prod hg1_int).mono' (cont_spk.mul (((noneq_grad_cont ht₀).comp
    continuous_fst).inner ((noneq_grad_cont ht₀).comp continuous_snd))).aestronglyMeasurable
    (ae_of_all _ fun p ↦ ?_)
  have hnn : ∀ y, 0 ≤ g1 y := fun y ↦ mul_nonneg (inv_nonneg.2 (hπ.pos _).le)
    (div_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) (f₀_pos ht₀ (y 0)).le)
  rw [Real.norm_eq_abs, noneq_lrg_pos (hρt.pos p.1), noneq_lrg_pos (hρt.pos p.2),
    real_inner_smul_left, real_inner_smul_right,
    show ⟪e₀, e₀⟫_ℝ = 1 by rw [real_inner_self_eq_norm_sq, norm_e₀, one_pow], mul_one,
    steinPoincareKernel1D_def]
  have hpt : |kG (p.1 0) (p.2 0) / (stdGaussian1D p.1 * stdGaussian1D p.2) * ((c * g₀' (p.1 0) /
      f₀ t₀ (p.1 0)) * (c * g₀' (p.2 0) / f₀ t₀ (p.2 0)))| =
      kG (p.1 0) (p.2 0) * (g1 p.1 * g1 p.2) := by
    simp only [abs_mul, abs_div, abs_of_nonneg (kG_bd (p.1 0) (p.2 0)).1, abs_of_pos
      (mul_pos (hπ.pos p.1) (hπ.pos p.2)), abs_of_pos (by positivity : 0 < c),
      abs_of_pos (f₀_pos ht₀ (p.1 0)), abs_of_pos (f₀_pos ht₀ (p.2 0))]; dsimp [g1]; ring
  exact hpt.symm ▸
    mul_le_of_le_one_left (mul_nonneg (hnn p.1) (hnn p.2)) (kG_bd (p.1 0) (p.2 0)).2
private lemma noneq_div_int {t₀ : ℝ} (ht₀ : -1 < t₀) : Integrable (eucDiv (fun x ↦
    ((oneSVGDNoneqDensity t₀ x / stdGaussian1D x) * oneSVGDNoneqDensity t₀ x) • betaSVGDFlow
      steinPoincareKernel1D 1 (oneSVGDNoneqDensity t₀) stdGaussian1D x)) := by
  have hπ := isSmoothProbDensity_stdGaussian1D; let c := (1 / 2 : ℝ) * Real.exp (-t₀)
  have hd : ∀ z : ℝ, HasDerivAt (fun w ↦ -(1 / 4 : ℝ) * Real.exp (-t₀) * (f₀ t₀ w * (φ₀ w *
      Real.exp (-w ^ 2 / 2)))) (-(1 / 4 : ℝ) * Real.exp (-t₀) * φ₀ z * (-2 * g₀ z + c *
      (1 - 3 * z ^ 2) * Real.exp (-z ^ 2))) z := fun z ↦ by
    refine (((((dg₀ z).const_mul c).const_add 1).mul (d_φ₀_exp z)).const_mul _).congr_deriv ?_
    simp only [g₀, g₀', c]
    linear_combination (-(1 / 4 : ℝ) * Real.exp (-t₀) * c * φ₀ z * (1 - 3 * z ^ 2)) *
      ((Real.exp_add (-z ^ 2 / 2) (-z ^ 2 / 2)).symm ▸ by ring_nf :
        Real.exp (-z ^ 2 / 2) * Real.exp (-z ^ 2 / 2) = Real.exp (-z ^ 2))
  rw [show eucDiv (fun x ↦ ((oneSVGDNoneqDensity t₀ x / stdGaussian1D x) *
      oneSVGDNoneqDensity t₀ x) • betaSVGDFlow steinPoincareKernel1D 1 (oneSVGDNoneqDensity t₀)
        stdGaussian1D x) = fun x ↦ -(1 / 4 : ℝ) * Real.exp (-t₀) * stdGaussian1D x *
      (-2 * g₀ (x 0) + c * (1 - 3 * (x 0) ^ 2) * Real.exp (-(x 0) ^ 2)) from funext fun x ↦ by
        rw [noneq_sq_flow ht₀, div_proj0 (hd (x 0)), ← stdGaussian1D_apply]]
  refine int_pi_norm_le ((1 / 4 : ℝ) * Real.exp (-t₀) * (2 + 4 * c))
    (Continuous.aestronglyMeasurable (by
      have := hπ.continuous; have := cont_g₀; have := proj0.continuous; fun_prop)) fun x ↦ ?_
  have h13 : |(1 - 3 * (x 0) ^ 2) * Real.exp (-(x 0) ^ 2)| ≤ 4 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have := Real.exp_le_one_iff.2 (by linarith [sq_nonneg (x 0)] : -(x 0) ^ 2 ≤ 0)
    have := (sq_exp_le (x 0)).trans (Real.exp_le_one_iff.2 (by norm_num))
    nlinarith [(abs_sub 1 (3 * (x 0) ^ 2)).trans (by
      rw [abs_one, abs_of_nonneg (by positivity : 0 ≤ 3 * (x 0) ^ 2)]),
      (Real.exp_pos (-(x 0) ^ 2)).le]
  have hbd : |-2 * g₀ (x 0) + c * (1 - 3 * (x 0) ^ 2) * Real.exp (-(x 0) ^ 2)| ≤ 2 + 4 * c :=
    (abs_add_le _ _).trans (by
      rw [abs_mul, abs_neg, abs_of_pos two_pos, mul_assoc, abs_mul,
        abs_of_pos (by positivity : 0 < c)]
      nlinarith [abs_g₀_le1 (x 0), h13, show (0 : ℝ) ≤ c by positivity])
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity :
    (0 : ℝ) < 1 / 4), abs_of_pos (Real.exp_pos _), abs_of_pos (hπ.pos x)]
  exact (mul_le_mul_of_nonneg_left hbd (mul_nonneg (by positivity)
    (hπ.pos x).le)).trans_eq (by ring)

/-- **Explicit non-equilibrium 1-SVGD flow witness**: for any $T > 0$,
`oneSVGDNoneqDensity` on $(-1, T + 1)$ solves the $1$-SVGD continuity equation for
`steinPoincareKernel1D` and `stdGaussian1D` in closed form, has $\rho_0 \neq \pi$ and
$D_2(\rho_0 \mid \pi) > 0$, and jointly instantiates Theorem 1 ($\beta = 1$), Theorem 2, and
Corollary 1 ($0 < \alpha \le 2$). -/
theorem oneSVGD_noneq_witness {T : ℝ} (hT : 0 < T) :
    let ρ := oneSVGDNoneqDensity
    let π := stdGaussian1D
    let k := steinPoincareKernel1D
    let D0 := (InformationTheory.renyiDiv 2 (densityMeasure (ρ 0)) (densityMeasure π)).toReal
    ρ 0 ≠ π ∧ 0 < D0 ∧
    (∀ t ∈ Ioo (-1 : ℝ) (T + 1), ∀ x,
      betaSVGDFlow k 1 (ρ t) π x =
        -((1 / 4 : ℝ) * Real.exp (-t) * Real.exp (-(x 0) ^ 2 / 2) /
          (1 + (1 / 2 : ℝ) * Real.exp (-t) * (x 0 * Real.exp (-(x 0) ^ 2 / 2)))) •
          EuclideanSpace.basisFun (Fin 1) ℝ 0) ∧
    TauCeti.IsContinuityEquation (fun t ↦ densityMeasure (ρ t))
      (fun t ↦ betaSVGDFlow k 1 (ρ t) π) (-1) (T + 1) ∧
    (∀ t ∈ Icc 0 T,
      (InformationTheory.renyiDiv 2 (densityMeasure (ρ t)) (densityMeasure π)).toReal ≤
        Real.log (1 + (Real.exp D0 - 1) * Real.exp (-2 * t)) ∧
      (InformationTheory.renyiDiv 2 (densityMeasure (ρ t)) (densityMeasure π)).toReal ≤
        ((Real.exp D0 - 1) / D0) * D0 * Real.exp (-2 * t)) ∧
    (∀ α : ℝ, 0 < α → α ≤ 2 → ∀ t ∈ Icc 0 T,
      let Dα0 := (InformationTheory.renyiDiv (ENNReal.ofReal α)
        (densityMeasure (ρ 0)) (densityMeasure π)).toReal
      (InformationTheory.renyiDiv (ENNReal.ofReal α)
        (densityMeasure (ρ t)) (densityMeasure π)).toReal ≤
        ((Real.exp D0 - 1) / Dα0) * Dα0 * Real.exp (-2 * t)) ∧
    ((∃ t₀ ∈ Icc 0 T, IsMinOn (fun t ↦ steinFisherInfo k (ρ t) π) (Icc 0 T) t₀ ∧
      steinFisherInfo k (ρ t₀) π ≤
        (1 / T) * ∫ t in (0 : ℝ)..T, steinFisherInfo k (ρ t) π) ∧
      (1 / T) * ∫ t in (0 : ℝ)..T, steinFisherInfo k (ρ t) π ≤ Real.exp D0 / (2 * T)) := by
  intro ρ π k D0; have h0_mem : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  have hsub : Icc 0 T ⊆ Ioo (-1 : ℝ) (T + 1) := fun _ h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩
  have hρ_prob : ∀ s ∈ Ioo (-1 : ℝ) (T + 1), IsSmoothProbDensity (ρ s) := fun _ h ↦ noneq_prob h.1
  have hπ := isSmoothProbDensity_stdGaussian1D; have hp0_c := proj0.continuous
  have hv_closed : ∀ t ∈ Ioo (-1 : ℝ) (T + 1), ∀ x, betaSVGDFlow k 1 (ρ t) π x = -((1 / 4 : ℝ) *
      Real.exp (-t) * Real.exp (-(x 0) ^ 2 / 2) / (1 + (1 / 2 : ℝ) * Real.exp (-t) *
        (x 0 * Real.exp (-(x 0) ^ 2 / 2)))) • e₀ := fun _ ht x ↦ noneq_flow ht.1 x
  have hρ_meas : Measurable (Function.uncurry ρ) :=
    ((hπ.continuous.comp continuous_snd).mul contDiff_f₀.continuous).measurable
  have hv_meas : Measurable (Function.uncurry fun t ↦ betaSVGDFlow k 1 (ρ t) π) := by
    let G : (ℝ × E1) × E1 → E1 := fun q ↦ (if 0 < ρ q.1.1 q.2 then k q.1.2 q.2 * π q.2 *
      ((1 / 2 : ℝ) * Real.exp (-q.1.1) * g₀' (q.2 0)) else 0) • e₀
    have hG_sm : StronglyMeasurable G := ((Measurable.ite (measurableSet_lt measurable_const
        (hρ_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
      (((cont_spk.measurable.comp ((measurable_snd.comp measurable_fst).prodMk
        measurable_snd)).mul (hπ.measurable.comp measurable_snd)).mul ((measurable_const.mul
        (Real.continuous_exp.measurable.comp (measurable_fst.comp measurable_fst).neg)).mul
        (cont_g₀'.measurable.comp (hp0_c.measurable.comp measurable_snd))))
      measurable_const).smul measurable_const).stronglyMeasurable
    rw [show (Function.uncurry fun t ↦ betaSVGDFlow k 1 (ρ t) π) = fun p ↦ -((π p.2 /
        ρ p.1 p.2) ^ (1 : ℝ) • ∫ y, G (p, y)) from funext fun ⟨t, x⟩ ↦ by
      have hρt_m : Measurable (ρ t) := hρ_meas.comp measurable_prodMk_left
      rw [Function.uncurry_apply_pair, betaSVGDFlow_def, kernelizedWassersteinGrad_def,
        densityMeasure_def, integral_withDensity_eq_integral_toReal_smul hρt_m.ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      congr 2; exact integral_congr_ae (ae_of_all _ fun y ↦ noneq_prod_grad t x y)]
    exact ((((hπ.measurable.comp measurable_snd).div hρ_meas).pow_const
      1).stronglyMeasurable.smul hG_sm.integral_prod_right').neg.measurable
  have hρ_diff : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ioo (-1 : ℝ) (T + 1) ×ˢ univ) :=
    ((hπ.contDiff.comp contDiff_snd).mul contDiff_f₀).contDiffOn
  have hv_diff : ContDiffOn ℝ 1 (Function.uncurry fun s ↦ betaSVGDFlow k 1 (ρ s) π)
      (Ioo (-1 : ℝ) (T + 1) ×ˢ univ) :=
    (((((contDiff_const.mul (Real.contDiff_exp.comp contDiff_fst.neg)).mul (Real.contDiff_exp.comp
      ((ContDiff.neg ((proj0.contDiff.comp contDiff_snd).pow 2)).div_const 2))).contDiffOn).div
      contDiff_f₀.contDiffOn fun p (hp : p ∈ Ioo (-1 : ℝ) (T + 1) ×ˢ univ) ↦
        (f₀_pos hp.1.1 (p.2 0)).ne').neg.smul contDiffOn_const).congr fun p hp ↦
      hv_closed p.1 hp.1 p.2
  have hpde : ∀ t ∈ Ioo (-1 : ℝ) (T + 1), ∀ x, deriv (fun s ↦ ρ s x) t +
      eucDiv (fun y ↦ ρ t y • betaSVGDFlow k 1 (ρ t) π y) x = 0 := fun t ht x ↦ by
    rw [show (fun y ↦ ρ t y • betaSVGDFlow k 1 (ρ t) π y) = fun y ↦ (-(1 / 4 : ℝ) *
        Real.exp (-t) * (φ₀ (y 0) * Real.exp (-(y 0) ^ 2 / 2))) • e₀ from funext fun y ↦ by
          rw [hv_closed t ht y, smul_smul]; congr 1; dsimp only [ρ]; rw [noneq_eq,
            stdGaussian1D_apply]; change φ₀ (y 0) * f₀ t (y 0) * -(1 / 4 * Real.exp (-t) *
              Real.exp (-(y 0) ^ 2 / 2) / f₀ t (y 0)) = _; field_simp [(f₀_pos ht.1 (y 0)).ne'],
      div_proj0 ((d_φ₀_exp (x 0)).const_mul _), (noneq_dt t x).deriv]; ring
  have hv_int : IntegrableOn (fun p : ℝ × E1 ↦ ‖betaSVGDFlow k 1 (ρ p.1) π p.2‖ * ρ p.1 p.2)
      (Ioo (-1 : ℝ) (T + 1) ×ˢ univ) := by
    have hdom_p : IntegrableOn (fun p : ℝ × E1 ↦ ((1 / 4 : ℝ) * Real.exp (-p.1)) * π p.2)
        (Ioo (-1 : ℝ) (T + 1) ×ˢ univ) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact ((Continuous.continuousOn (by fun_prop) : ContinuousOn
        (fun p : ℝ ↦ (1 / 4 : ℝ) * Real.exp (-p)) _).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self).mul_prod hπ.integrable.integrableOn
    refine hdom_p.mono' ((hv_meas.norm.mul hρ_meas).aestronglyMeasurable).restrict
      (ae_restrict_of_forall_mem (measurableSet_Ioo.prod MeasurableSet.univ) fun p hp ↦ ?_)
    have hfp := f₀_pos hp.1.1 (p.2 0)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) ((hρ_prob p.1 hp.1).pos p.2).le),
      hv_closed p.1 hp.1 p.2, norm_smul, norm_e₀, mul_one, Real.norm_eq_abs, abs_neg,
      show 1 + 1 / 2 * Real.exp (-p.1) * (p.2 0 * Real.exp (-(p.2 0) ^ 2 / 2)) = f₀ p.1 (p.2 0)
        from rfl, abs_of_pos (div_pos (by positivity) hfp),
      show 1 / 4 * Real.exp (-p.1) * Real.exp (-(p.2 0) ^ 2 / 2) / f₀ p.1 (p.2 0) * ρ p.1 p.2 =
        1 / 4 * Real.exp (-p.1) * π p.2 * Real.exp (-(p.2 0) ^ 2 / 2) by
        dsimp only [ρ, π]; rw [noneq_eq]; field_simp [hfp.ne']]
    exact mul_le_of_le_one_right (mul_nonneg (by positivity) (hπ.pos p.2).le)
      (Real.exp_le_one_iff.2 (by linarith [sq_nonneg (p.2 0)]))
  have hce := isContinuityEquation_of_pde hρ_meas hv_meas hρ_prob hρ_diff hv_diff hv_int hpde
  have hF_int : ∀ t₀ ∈ Icc 0 T, Integrable (fun x ↦ (ρ t₀ x / π x) * ρ t₀ x) := fun t₀ ht₀ ↦
    int_pi_norm_le 4 (((hρ_prob t₀ (hsub ht₀)).measurable.div hπ.measurable).mul
      (hρ_prob t₀ (hsub ht₀)).measurable).aestronglyMeasurable fun x ↦ by
        have hbd := f₀_bd (hsub ht₀).1 (x 0)
        rw [show (ρ t₀ x / π x) * ρ t₀ x = f₀ t₀ (x 0) ^ 2 * π x by
          dsimp only [ρ, π]; rw [noneq_div, noneq_eq]; ring,
          Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hπ.pos x).le)]
        exact mul_le_mul_of_nonneg_right (by nlinarith [hbd.1, hbd.2]) (hπ.pos x).le
  have hdom : ∀ t₀ ∈ Icc 0 T, ∃ (s : Set ℝ) (B : E1 → ℝ), s ∈ 𝓝 t₀ ∧ s ⊆ Ioo (-1) (T + 1) ∧
      Integrable B volume ∧ ∀ x, ∀ u ∈ s, |2 * (ρ u x / π x) * deriv (fun r ↦ ρ r x) u| ≤ B x :=
    fun t₀ ht₀ ↦ ⟨Ioo (-1 : ℝ) (T + 1), fun x ↦ 2 * Real.exp 1 * π x, isOpen_Ioo.mem_nhds
      (hsub ht₀), Subset.rfl, hπ.integrable.const_mul _, fun x u hu ↦ by
        rw [(noneq_dt u x).deriv, noneq_div, ← stdGaussian1D_apply x, show 2 * f₀ u (x 0) *
          (-(1 / 2) * Real.exp (-u) * π x * g₀ (x 0)) = -(f₀ u (x 0) * Real.exp (-u) * g₀ (x 0) *
          π x) by ring, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos (f₀_pos hu.1 (x 0)),
          abs_of_pos (Real.exp_pos _), abs_of_pos (hπ.pos x)]
        have := (f₀_bd hu.1 (x 0)).2; have := Real.exp_le_exp.2 (by linarith [hu.1] : -u ≤ 1)
        have := abs_g₀_le1 (x 0); have := (f₀_pos hu.1 (x 0)).le; have := (hπ.pos x).le
        exact (show f₀ u (x 0) * Real.exp (-u) * |g₀ (x 0)| * π x ≤ 2 * Real.exp 1 * 1 * π x by
          gcongr).trans_eq (by ring)⟩
  have hvec_int : ∀ t₀ ∈ Icc 0 T, Integrable (fun x ↦
      ((ρ t₀ x / π x) * ρ t₀ x) • betaSVGDFlow k 1 (ρ t₀) π x) := fun t₀ ht₀ ↦ by
    dsimp only [ρ, π]; rw [noneq_sq_flow (hsub ht₀).1]
    refine int_pi_norm_le ((1 / 2 : ℝ) * Real.exp 1) ((Continuous.smul (continuous_const.mul
      ((contDiff_f₀.continuous.comp (continuous_const.prodMk continuous_id)).mul ((cont_φ₀.comp
        hp0_c).mul (Real.continuous_exp.comp (((hp0_c.pow 2).neg).div_const 2)))))
      continuous_const).aestronglyMeasurable) fun x ↦ ?_
    have := (f₀_bd (hsub ht₀).1 (x 0)).2; have hfp := (f₀_pos (hsub ht₀).1 (x 0)).le
    have := Real.exp_le_exp.2 (by linarith [ht₀.1] : -t₀ ≤ 1); have hpx := (hπ.pos x).le
    have := Real.exp_le_one_iff.2 (by linarith [sq_nonneg (x 0)] : -(x 0) ^ 2 / 2 ≤ 0)
    rw [norm_smul, norm_e₀, mul_one, Real.norm_eq_abs, ← stdGaussian1D_apply x, abs_mul, abs_mul,
      abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / 4), abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (mul_nonneg hfp (mul_nonneg hpx (Real.exp_pos _).le))]
    exact (show 1 / 4 * Real.exp (-t₀) * (f₀ t₀ (x 0) * (π x * Real.exp (-(x 0) ^ 2 / 2))) ≤
      1 / 4 * Real.exp 1 * (2 * (π x * 1)) by gcongr).trans_eq (by ring)
  have hne_pt : ρ 0 (lineToEuc1 1) ≠ π (lineToEuc1 1) := fun heq ↦ by
    dsimp only [ρ, π] at heq; rw [noneq_eq, lineToEuc1_apply, mul_eq_left₀ (hπ.pos _).ne'] at heq
    simp only [f₀, g₀, neg_zero, Real.exp_zero, mul_one, one_mul] at heq
    linarith [Real.exp_pos (-(1 : ℝ) ^ 2 / 2)]
  have hD0_pos : 0 < D0 := by
    have := (hρ_prob 0 (hsub h0_mem)).isProbabilityMeasure; have := hπ.isProbabilityMeasure
    refine ENNReal.toReal_pos ((InformationTheory.renyiDiv_eq_zero_iff (by norm_num)).not.2
      (densityMeasure_ne_of_ne (hρ_prob 0 (hsub h0_mem)) hπ hne_pt)) ?_
    simpa only [← show (2 : ℝ≥0∞) = ENNReal.ofReal (1 + 1) by norm_num, Real.rpow_one] using
      renyiDiv_densityMeasure_ne_top (hρ_prob 0 (hsub h0_mem)) hπ (by norm_num : (-1 : ℝ) < 1)
        one_ne_zero (by simpa only [Real.rpow_one] using hF_int 0 h0_mem)
  have hI_eq : ∀ s ∈ Ioo (-1 : ℝ) (T + 1), steinFisherInfo k (ρ s) π = Real.exp (-s) ^ 2 *
      steinFisherInfo k (ρ 0) π := fun s hs ↦ by
    have hgrad_s : ∀ z, gradient (fun y ↦ ρ s y / π y - 1) z =
        Real.exp (-s) • gradient (fun y ↦ ρ 0 y / π y - 1) z := fun z ↦ by
      rw [show (fun y ↦ ρ s y / π y - 1) = Real.exp (-s) • fun y ↦ ρ 0 y / π y - 1 from
        funext fun y ↦ by
          dsimp only [ρ, π, Pi.smul_apply, smul_eq_mul]; rw [noneq_div, noneq_div]
          dsimp [f₀]; rw [neg_zero, Real.exp_zero]; ring,
        TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial]
    rw [steinFisherInfo_eq_grad_ratio_sub_one (hρ_prob s hs) hπ,
      steinFisherInfo_eq_grad_ratio_sub_one (hρ_prob 0 (hsub h0_mem)) hπ,
      integral_congr_ae (ae_of_all _ fun x ↦ by
        rw [integral_congr_ae (ae_of_all _ fun y ↦ show k x y *
          ⟪gradient (fun z ↦ ρ s z / π z - 1) x, gradient (fun z ↦ ρ s z / π z - 1) y⟫_ℝ =
          Real.exp (-s) ^ 2 * (k x y * ⟪gradient (fun z ↦ ρ 0 z / π z - 1) x,
            gradient (fun z ↦ ρ 0 z / π z - 1) y⟫_ℝ) by
            rw [hgrad_s x, hgrad_s y, real_inner_smul_left, real_inner_smul_right]; ring),
          integral_const_mul]), integral_const_mul]
  have hI0_nonneg : 0 ≤ steinFisherInfo k (ρ 0) π := by
    have hspi := (steinPoincare_def k π 1).mp steinPoincare_stdGaussian1D |>.2 _
      (isSteinPoincareTest_ratio_sub_one (hρ_prob 0 (hsub h0_mem)) hπ (hF_int 0 h0_mem)
        (noneq_hk_prod (hsub h0_mem).1)).1
    rw [one_div, inv_one, one_mul,
      ← steinFisherInfo_eq_grad_ratio_sub_one (hρ_prob 0 (hsub h0_mem)) hπ] at hspi
    exact (integral_nonneg fun z ↦ sq_nonneg _).trans hspi
  let hk1 := fun t₀ (ht₀ : t₀ ∈ Icc 0 T) ↦ noneq_hk_int (hsub ht₀).1
  let hk2 := fun t₀ (ht₀ : t₀ ∈ Icc 0 T) ↦ noneq_hk_prod (hsub ht₀).1
  let hdv := fun t₀ (ht₀ : t₀ ∈ Icc 0 T) ↦ noneq_div_int (hsub ht₀).1
  have hthm1 := betaSVGDFlow_steinFisher_rate (β := 1) hT hsub (by norm_num : (-1 : ℝ) < 1)
    hρ_prob hπ hce hρ_diff hv_diff ((Continuous.continuousOn (by fun_prop)).congr fun s hs ↦
      hI_eq s (hsub hs)) (fun s hs ↦ by rw [hI_eq s (hsub hs)]; positivity) hk1 hk2
    (fun _ t₀ ht₀ ↦ by simpa only [Real.rpow_one] using hF_int t₀ ht₀) (fun _ t₀ ht₀ ↦ by
      simpa only [Real.rpow_one, show (1 : ℝ) + 1 = 2 by norm_num] using hdom t₀ ht₀)
    (fun _ t₀ ht₀ ↦ by simpa only [Real.rpow_one] using hvec_int t₀ ht₀)
    (fun _ t₀ ht₀ ↦ by simpa only [Real.rpow_one] using hdv t₀ ht₀) (fun h ↦ absurd h one_ne_zero)
    (fun h ↦ absurd h one_ne_zero) (fun h ↦ absurd h one_ne_zero) (fun h ↦ absurd h one_ne_zero)
  refine ⟨fun heq ↦ hne_pt (congrFun heq _), hD0_pos, hv_closed, hce, fun t ht ↦ ?_,
    fun α hα₀ hα₂ t ht ↦ ?_, hthm1.1, ?_⟩
  · simpa only [mul_one] using oneSVGD_renyiTwo_exp_decay ht hsub hρ_prob hπ hce hρ_diff hv_diff
      steinPoincare_stdGaussian1D hF_int hdom hvec_int hdv hk1 hk2
  · simpa only [mul_one] using oneSVGD_renyiAlpha_exp_decay hα₀ hα₂ ht hsub hρ_prob hπ hce
      hρ_diff hv_diff steinPoincare_stdGaussian1D hF_int hdom hvec_int hdv hk1 hk2
  · have hrate := hthm1.2.2.1 one_pos
    rwa [one_mul, mul_one, show (ENNReal.ofReal (1 + 1) : ℝ≥0∞) = 2 by norm_num,
      show T * (1 + 1) = 2 * T by ring] at hrate

end OneSVGDNoneqWitness

end Papers.arxiv_2210_00462
