module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Klyuev, Sanjay Raman,
   "Multiplication Kernels for the Analytic Langlands Program in Genus Zero", arXiv:2212.06932,
   https://arxiv.org/abs/2212.06932. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_06932.TwistedKernel1D
public import Papers.arxiv_2212_06932.TwistedKernelOps
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.Analysis.Complex.Conformal.NormalFamilies

/-!
# Full Diagonal Proposition B.8 and Pointwise Proposition B.9 / Corollary B.10 Witness

Extends Proposition B.8 for invertible diagonal matrices `A = Matrix.diagonal a` (`∀ i, a i ≠ 0`)
to all parameters `s : Fin n → ℂ` with `∀ i, s i ∉ 2ℤ` (including `Re s_i ≤ -2`), and constructs
an unconditional non-degenerate `n = 2` joint-hypothesis witness for pointwise Proposition B.9
and Corollary B.10 from Appendix B of Klyuev and Raman,
*Multiplication Kernels for the Analytic Langlands Program in Genus Zero*, `arXiv:2212.06932`:

* `twistedQuadDist_diagonal_eq_diagPos`: agreement of `twistedQuadDist (Matrix.diagonal a) s` with
  `twistedQuadDistDiagPos a s hs_re` on `∀ i, -2 < (s i).re`.
* `propB8_fourier_diag` and `hasDistIntegral_twistedQuadDist_diag`: full diagonal Fourier
  representation and distributional integral evaluation for all `s_i ∈ ℂ \ 2ℤ`.
* `propB8_diag_nonvacuous_witness_neg_re`: non-vacuity witness with `Re s_i < -2` at `n = 2`.
* `diagonalCLM` and `prop_diffOpOnFourier_cor_B10_nonvacuous_witness_n2`: unconditional `n = 2`
  joint-hypothesis witness verifying all hypotheses and conclusions of
  `prop_diffOpOnFourier_param_rep_fderiv` and `cor_diff_distIntegral_param_fderiv`.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2212_06932

open MeasureTheory Filter Topology SchwartzMap TemperedDistribution
open Function (HasTemperateGrowth)
open scoped Real InnerProductSpace FourierTransform ComplexConjugate ENNReal ContDiff LineDeriv

private abbrev Vec (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev SSp (n : ℕ) := 𝓢(EuclideanSpace ℂ (Fin n), ℂ)
private noncomputable abbrev mulS {n : ℕ} (P : Vec n → ℂ) := SchwartzMap.smulLeftCLM ℂ P
private noncomputable abbrev eVec {n : ℕ} (i : Fin n) (c : ℂ) : Vec n := EuclideanSpace.single i c

private lemma mulS_apply {n : ℕ} {P : Vec n → ℂ} (hP : P.HasTemperateGrowth) (f : SSp n)
    (x : Vec n) : mulS P f x = P x * f x := by
  rw [SchwartzMap.smulLeftCLM_apply_apply hP, smul_eq_mul]

private lemma htg_proj {n : ℕ} (i : Fin n) : (fun x : Vec n => x i).HasTemperateGrowth :=
  ((EuclideanSpace.proj i : Vec n →L[ℂ] ℂ).restrictScalars ℝ).hasTemperateGrowth

private lemma integrable_poly_mul_schwartz_vec {n : ℕ} {f : Vec n → ℂ} {C : ℝ} {N : ℕ}
    (hf_m : AEStronglyMeasurable f volume) (hf_b : ∀ y : Vec n, ‖f y‖ ≤ C * (1 + ‖y‖) ^ N)
    (h : SSp n) : Integrable (fun y : Vec n => f y * h y) volume := by
  let C' : ℝ := max C 0
  let w : Vec n → ℂ := fun y => ((1 + ‖y‖ ^ 2 : ℝ) : ℂ) ^ N
  have hw : w.HasTemperateGrowth := by
    have h1 : (fun y : Vec n => ((1 + ‖y‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth := by
      rw [show (fun y : Vec n => ((1 + ‖y‖ ^ 2 : ℝ) : ℂ)) =
          fun y => (1 : ℂ) + ∑ i : Fin n, (((y i).re : ℂ) ^ 2 + ((y i).im : ℂ) ^ 2) by
        ext y; rw [EuclideanSpace.norm_sq_eq]; push_cast; congr 1
        exact Finset.sum_congr rfl fun i _ => by
          rw [← Complex.ofReal_pow ‖y i‖ 2, Complex.sq_norm, Complex.normSq_apply]; push_cast; ring]
      exact (HasTemperateGrowth.const 1).add (HasTemperateGrowth.sum fun i _ =>
        ((Complex.ofRealCLM.comp Complex.reCLM).hasTemperateGrowth.comp (htg_proj i) |>.pow 2).add
          ((Complex.ofRealCLM.comp Complex.imCLM).hasTemperateGrowth.comp (htg_proj i) |>.pow 2))
    exact h1.pow N
  have hint : Integrable (SchwartzMap.smulLeftCLM ℂ w h : Vec n → ℂ) volume :=
    (SchwartzMap.smulLeftCLM ℂ w h).integrable
  refine (hint.norm.const_mul (C' * 2 ^ N)).mono'
    (hf_m.mul h.continuous.aestronglyMeasurable) (Filter.Eventually.of_forall fun y => ?_)
  have hw_norm : ‖(SchwartzMap.smulLeftCLM ℂ w h : Vec n → ℂ) y‖ =
      (1 + ‖y‖ ^ 2) ^ N * ‖h y‖ := by
    rw [SchwartzMap.smulLeftCLM_apply_apply hw, smul_eq_mul, norm_mul]
    congr 1
    dsimp [w]
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1 : (1 + ‖y‖) ^ N ≤ 2 ^ N * (1 + ‖y‖ ^ 2) ^ N := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (‖y‖ - 1)]) N
  have h2 : ‖f y‖ ≤ C' * 2 ^ N * (1 + ‖y‖ ^ 2) ^ N :=
    ((hf_b y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))).trans
      ((mul_le_mul_of_nonneg_left h1 (le_max_right _ _)).trans_eq (by ring))
  calc ‖f y * h y‖ = ‖f y‖ * ‖h y‖ := norm_mul _ _
    _ ≤ C' * 2 ^ N * (1 + ‖y‖ ^ 2) ^ N * ‖h y‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg (h y))
    _ = C' * 2 ^ N * ‖(SchwartzMap.smulLeftCLM ℂ w h : Vec n → ℂ) y‖ := by rw [hw_norm]; ring

private lemma integrable_prod_norm_cpow_mul_schwartz_vec {n : ℕ} {s : Fin n → ℂ}
    (hs : ∀ i, -2 < (s i).re) (ψ : SSp n) :
    Integrable (fun x : Vec n => (∏ i : Fin n, (‖x i‖ : ℂ) ^ (s i)) * ψ x) volume := by
  refine ((isRepresentedBy_twistedQuadDistDiagPos (fun _ => 0) s hs).integrable_mul ψ).congr
    (Filter.Eventually.of_forall fun x => ?_)
  simp [quadExpE_apply]

/-! ### Part 1: Full Diagonal Proposition B.8 Across All `s_i ∈ ℂ \ 2ℤ` -/

section FullDiagonalPropB8

/-- On the locally integrable region `∀ i, -2 < (s i).re`, the diagonal twisted quadratic
distribution `twistedQuadDist (Matrix.diagonal a) s` coincides with
`twistedQuadDistDiagPos a s hs_re`. -/
theorem twistedQuadDist_diagonal_eq_diagPos {n : ℕ} (a s : Fin n → ℂ)
    (hs_re : ∀ i, -2 < (s i).re) :
    twistedQuadDist (Matrix.diagonal a) s = twistedQuadDistDiagPos a s hs_re := by
  ext h
  rw [twistedQuadDist_eq_integral (Matrix.diagonal a) hs_re h,
    twistedQuadDistDiagPos_eq_integral a s hs_re h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  ring

private lemma ae_coord_ne_zero {n : ℕ} (i : Fin n) :
    ∀ᵐ x : Vec n ∂volume, x i ≠ 0 := by
  let S : Submodule ℝ (Vec n) :=
    LinearMap.ker ((EuclideanSpace.proj i : Vec n →L[ℂ] ℂ).toLinearMap.restrictScalars ℝ)
  have hne : S ≠ ⊤ := by
    intro htop
    have hmem : eVec i (1 : ℂ) ∈ S := htop ▸ Submodule.mem_top
    simp [S] at hmem
  have hzero : (volume : Measure (Vec n)) (S : Set (Vec n)) = 0 :=
    MeasureTheory.Measure.addHaar_submodule volume S hne
  rw [ae_iff, show {x : Vec n | ¬x i ≠ 0} = (S : Set (Vec n)) from by ext x; simp [S]]
  exact hzero

private lemma integrable_twistedKernelRepDiag_mul_schwartz {n : ℕ} {a s : Fin n → ℂ}
    (ha : ∀ i, a i ≠ 0) (hs : ∀ i, ∀ k : ℤ, s i ≠ 2 * (k : ℂ)) (h : SSp n) :
    Integrable (fun y : Vec n => twistedKernelRepDiag a s y * h y) volume := by
  obtain ⟨C, N, _, hC⟩ := propB8_polyGrowth_diag ha hs
  exact integrable_poly_mul_schwartz_vec
    (propB8_smooth_y_diag ha hs).continuous.aestronglyMeasurable hC h

private lemma differentiableAt_coord_cpow_integral {n : ℕ} (i₀ : Fin n) {t : Fin n → ℂ}
    (ht : ∀ j, -2 < (t j).re) (ψ : SSp n) {z₀ : ℂ} (hz₀ : -1 < z₀.re) :
    DifferentiableAt ℂ (fun z : ℂ =>
      ∫ x : Vec n, (∏ j : Fin n, (‖x j‖ : ℂ) ^ (Function.update t i₀ z j)) * ψ x) z₀ := by
  let F : ℂ → Vec n → ℂ := fun z x =>
    ((‖x i₀‖ : ℂ) ^ z) * ((∏ j ∈ Finset.univ.erase i₀, (‖x j‖ : ℂ) ^ (t j)) * ψ x)
  let F' : ℂ → Vec n → ℂ := fun z x =>
    ((‖x i₀‖ : ℂ) ^ z) * Complex.log (‖x i₀‖ : ℂ) *
      ((∏ j ∈ Finset.univ.erase i₀, (‖x j‖ : ℂ) ^ (t j)) * ψ x)
  let a_lo : ℝ := z₀.re - 3 / 4
  let b_hi : ℝ := z₀.re + 3 / 2
  let t_lo : Fin n → ℂ := Function.update t i₀ (a_lo : ℂ)
  let t_hi : Fin n → ℂ := Function.update t i₀ (b_hi : ℂ)
  have ht_lo : ∀ j, -2 < (t_lo j).re := fun j => by
    by_cases hj : j = i₀
    · subst hj; simp [t_lo, a_lo]; linarith
    · simp [t_lo, hj, ht j]
  have ht_hi : ∀ j, -2 < (t_hi j).re := fun j => by
    by_cases hj : j = i₀
    · subst hj; simp [t_hi, b_hi]; linarith
    · simp [t_hi, hj, ht j]
  let bound : Vec n → ℝ := fun x =>
    4 * ‖(∏ j : Fin n, (‖x j‖ : ℂ) ^ (t_lo j)) * ψ x‖ +
      ‖(∏ j : Fin n, (‖x j‖ : ℂ) ^ (t_hi j)) * ψ x‖
  have hbound_int : Integrable bound volume :=
    ((integrable_prod_norm_cpow_mul_schwartz_vec ht_lo ψ).norm.const_mul 4).add
      (integrable_prod_norm_cpow_mul_schwartz_vec ht_hi ψ).norm
  have hG_meas : Measurable (fun x : Vec n =>
      (∏ j ∈ Finset.univ.erase i₀, (‖x j‖ : ℂ) ^ (t j)) * ψ x) :=
    (Finset.measurable_prod (Finset.univ.erase i₀) fun j _ =>
      (measurable_norm_cpow (t j)).comp (EuclideanSpace.proj j).continuous.measurable).mul
      ψ.continuous.measurable
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) volume := fun z =>
    (((measurable_norm_cpow z).comp
      (EuclideanSpace.proj i₀).continuous.measurable).mul hG_meas).aestronglyMeasurable
  have hF_int : Integrable (F z₀) volume := by
    refine (integrable_prod_norm_cpow_mul_schwartz_vec (s := Function.update t i₀ z₀) (fun j => by
      by_cases hj : j = i₀
      · subst hj; rw [Function.update_self]; linarith
      · rw [Function.update_of_ne hj]; exact ht j) ψ).congr
      (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [F]
    rw [← mul_assoc, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      Function.update_self]
    have hp : (∏ j ∈ Finset.univ.erase i₀, (‖x j‖ : ℂ) ^ (Function.update t i₀ z₀ j)) =
        ∏ j ∈ Finset.univ.erase i₀, (‖x j‖ : ℂ) ^ (t j) :=
      Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hp]
  have hF'_meas : AEStronglyMeasurable (F' z₀) volume :=
    ((((measurable_norm_cpow z₀).comp (EuclideanSpace.proj i₀).continuous.measurable).mul
      (Complex.measurable_log.comp (Complex.continuous_ofReal.measurable.comp
        (continuous_norm.comp (EuclideanSpace.proj i₀).continuous).measurable))).mul
      hG_meas).aestronglyMeasurable
  have hd : DifferentiableAt ℂ (fun z : ℂ => ∫ x : Vec n, F z x) z₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds z₀ (by norm_num : (0 : ℝ) < 1 / 2))
      (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas ?_ hbound_int ?_).2.differentiableAt
    · filter_upwards [ae_coord_ne_zero i₀] with x hx z hz
      have hr : 0 < ‖x i₀‖ := norm_pos_iff.mpr hx
      have hdist : |z.re - z₀.re| < 1 / 2 :=
        (Complex.abs_re_le_norm (z - z₀)).trans_lt
          (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
      have hcp_log : ‖(‖x i₀‖ : ℂ) ^ z * Complex.log (‖x i₀‖ : ℂ)‖ ≤
          4 * ‖x i₀‖ ^ a_lo + ‖x i₀‖ ^ b_hi := by
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr,
          ← Complex.ofReal_log hr.le, Complex.norm_real, Real.norm_eq_abs]
        by_cases hr1 : ‖x i₀‖ ≤ 1
        · have hlog : |Real.log ‖x i₀‖| ≤ 4 * ‖x i₀‖ ^ (-(1 / 4 : ℝ)) := by
            rw [abs_of_nonpos (Real.log_nonpos hr.le hr1)]
            have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hr (-(1 / 4 : ℝ)))
            rw [Real.log_rpow hr] at h2; linarith
          have hpow : ‖x i₀‖ ^ z.re ≤ ‖x i₀‖ ^ (z₀.re - 1 / 2) :=
            Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith [(abs_lt.mp hdist).1])
          have hmul : ‖x i₀‖ ^ z.re * |Real.log ‖x i₀‖| ≤ 4 * ‖x i₀‖ ^ a_lo := by
            refine (mul_le_mul hpow hlog (abs_nonneg _) (Real.rpow_nonneg hr.le _)).trans_eq ?_
            rw [show a_lo = (z₀.re - 1 / 2) + (-(1 / 4 : ℝ)) by dsimp [a_lo]; ring,
              Real.rpow_add hr]; ring
          linarith [Real.rpow_nonneg hr.le b_hi]
        · push Not at hr1
          have hlog : |Real.log ‖x i₀‖| ≤ ‖x i₀‖ := by
            rw [abs_of_nonneg (Real.log_nonneg hr1.le)]; linarith [Real.log_le_sub_one_of_pos hr]
          have hpow : ‖x i₀‖ ^ z.re ≤ ‖x i₀‖ ^ (z₀.re + 1 / 2) :=
            Real.rpow_le_rpow_of_exponent_le hr1.le (by linarith [(abs_lt.mp hdist).2])
          have hmul : ‖x i₀‖ ^ z.re * |Real.log ‖x i₀‖| ≤ ‖x i₀‖ ^ b_hi := by
            refine (mul_le_mul hpow hlog (abs_nonneg _) (Real.rpow_nonneg hr.le _)).trans_eq ?_
            rw [show b_hi = z₀.re + 1 / 2 + 1 by dsimp [b_hi]; ring]
            simp only [Real.rpow_add hr, Real.rpow_one]
          linarith [Real.rpow_nonneg hr.le a_lo]
      have hterm : ∀ (r : ℝ) (u : Fin n → ℂ),
          (∀ j ∈ Finset.univ.erase i₀, u j = t j) → u i₀ = (r : ℂ) →
          ‖(∏ j : Fin n, (‖x j‖ : ℂ) ^ (u j)) * ψ x‖ =
            ‖x i₀‖ ^ r * ‖(∏ j ∈ Finset.univ.erase i₀, (‖x j‖ : ℂ) ^ (t j)) * ψ x‖ :=
        fun r u huj hui => by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), mul_assoc, norm_mul, hui,
            Complex.norm_cpow_eq_rpow_re_of_pos hr, Complex.ofReal_re]
          have hp : (∏ j ∈ Finset.univ.erase i₀, (‖x j‖ : ℂ) ^ (u j)) =
              ∏ j ∈ Finset.univ.erase i₀, (‖x j‖ : ℂ) ^ (t j) :=
            Finset.prod_congr rfl fun j hj => by rw [huj j hj]
          rw [hp]
      dsimp only [F', bound]
      rw [hterm a_lo t_lo
          (fun j hj => by dsimp [t_lo]; rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
          (by dsimp [t_lo]; rw [Function.update_self]),
        hterm b_hi t_hi
          (fun j hj => by dsimp [t_hi]; rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
          (by dsimp [t_hi]; rw [Function.update_self]),
        norm_mul]
      calc ‖(‖x i₀‖ : ℂ) ^ z * Complex.log (‖x i₀‖ : ℂ)‖ *
            ‖(∏ j ∈ Finset.univ.erase i₀, (‖x j‖ : ℂ) ^ (t j)) * ψ x‖
          ≤ (4 * ‖x i₀‖ ^ a_lo + ‖x i₀‖ ^ b_hi) *
              ‖(∏ j ∈ Finset.univ.erase i₀, (‖x j‖ : ℂ) ^ (t j)) * ψ x‖ :=
            mul_le_mul_of_nonneg_right hcp_log (norm_nonneg _)
        _ = 4 * (‖x i₀‖ ^ a_lo * ‖(∏ j ∈ Finset.univ.erase i₀, (‖x j‖ : ℂ) ^ (t j)) * ψ x‖) +
              ‖x i₀‖ ^ b_hi * ‖(∏ j ∈ Finset.univ.erase i₀, (‖x j‖ : ℂ) ^ (t j)) * ψ x‖ := by
            ring
    · filter_upwards [ae_coord_ne_zero i₀] with x hx z _
      have hx0 : (‖x i₀‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hx).ne'
      simpa [F, F', mul_assoc] using ((hasDerivAt_id z).const_cpow (Or.inl hx0)).mul_const
        ((∏ j ∈ Finset.univ.erase i₀, (‖x j‖ : ℂ) ^ (t j)) * ψ x)
  refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z =>
    integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
  dsimp only [F]
  rw [← mul_assoc, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self]
  have hp : (∏ j ∈ Finset.univ.erase i₀, (‖x j‖ : ℂ) ^ (Function.update t i₀ z j)) =
      ∏ j ∈ Finset.univ.erase i₀, (‖x j‖ : ℂ) ^ (t j) :=
    Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hp]

private lemma differentiableOn_fourier_twistedQuadDist_update {n : ℕ}
    (a s : Fin n → ℂ) (i₀ : Fin n) (h : SSp n) :
    DifferentiableOn ℂ
      (fun z : ℂ =>
        complexBilinFourierDist n (twistedQuadDist (Matrix.diagonal a) (Function.update s i₀ z)) h)
      {z : ℂ | ∀ k : ℤ, z ≠ 2 * (k : ℂ)} := by
  intro z₀ hz₀
  let φ : SSp n := mulS (quadExpE (Matrix.diagonal a)) (complexBilinFourierSchwartz n h)
  let m : ℕ := max (Nat.floor (max 0 ((1 - z₀.re) / 2)) + 1)
    (Finset.univ.sup fun j => Nat.floor (max 0 (-(s j).re / 2)) + 1)
  have hm_z₀ : -1 < z₀.re + 2 * (m : ℝ) := by
    have h1 := Nat.lt_floor_add_one (max 0 ((1 - z₀.re) / 2))
    have h2 : (1 - z₀.re) / 2 ≤ max 0 ((1 - z₀.re) / 2) := le_max_right _ _
    have h3 : (Nat.floor (max 0 ((1 - z₀.re) / 2)) + 1 : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast le_max_left _ _
    linarith
  have hm_s : ∀ j : Fin n, -2 < (s j).re + 2 * (m : ℝ) := fun j => by
    have h1 := Nat.lt_floor_add_one (max 0 (-(s j).re / 2))
    have h2 : -(s j).re / 2 ≤ max 0 (-(s j).re / 2) := le_max_right _ _
    have h3 : (Nat.floor (max 0 (-(s j).re / 2)) + 1 : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (Finset.le_sup (f := fun k => Nat.floor (max 0 (-(s k).re / 2)) + 1)
        (Finset.mem_univ j)).trans (le_max_right _ _)
    linarith
  have hm_ball : ∀ z ∈ Metric.ball z₀ (1 / 2), ∀ j : Fin n,
      -2 < (Function.update s i₀ z j).re + 2 * (m : ℝ) := fun z hz j => by
    by_cases hj : j = i₀
    · subst hj
      have hd : |z.re - z₀.re| < 1 / 2 :=
        (Complex.abs_re_le_norm (z - z₀)).trans_lt
          (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
      rw [Function.update_self]; linarith [(abs_lt.mp hd).1]
    · rw [Function.update_of_ne hj]; exact hm_s j
  have hI_diff : DifferentiableAt ℂ (fun z : ℂ =>
      ∫ x : Vec n, (∏ j : Fin n, (‖x j‖ : ℂ) ^
        (Function.update (fun k => s k + 2 * (m : ℂ)) i₀ (z + 2 * (m : ℂ)) j)) *
        (prodCoordLaplacian m φ) x) z₀ :=
    (differentiableAt_coord_cpow_integral i₀ (fun j => by simpa using hm_s j)
      (prodCoordLaplacian m φ) (by simpa using hm_z₀)).comp z₀
      (differentiableAt_id.add (differentiableAt_const _))
  have hpref_diff : DifferentiableAt ℂ
      (fun z : ℂ => ∏ j : Fin n, rieszShiftCoeff (Function.update s i₀ z j) m) z₀ := by
    have heq : (fun z : ℂ => ∏ j : Fin n, rieszShiftCoeff (Function.update s i₀ z j) m) =
        fun z : ℂ => rieszShiftCoeff z m *
          ∏ j ∈ Finset.univ.erase i₀, rieszShiftCoeff (s j) m := funext fun z => by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self]
      congr 1; exact Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [heq]
    have hsh : DifferentiableAt ℂ (fun z : ℂ => rieszShiftCoeff z m) z₀ := by
      rw [rieszShiftCoeff_def]
      exact (by fun_prop : DifferentiableAt ℂ (fun z : ℂ =>
        ∏ k ∈ Finset.range m, (z + 2 * ((k : ℂ) + 1)) ^ 2) z₀).inv
        (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero 2 fun h0 =>
          hz₀ (-((k : ℤ) + 1)) (by push_cast; linear_combination h0))
    exact hsh.mul_const _
  refine (hpref_diff.mul hI_diff).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ (by norm_num : (0 : ℝ) < 1 / 2))
      fun z hz => ?_) |>.differentiableWithinAt
  rw [complexBilinFourierDist_apply, twistedQuadDist_apply,
    rieszDistProd_eq_shift_integral (Function.update s i₀ z) (hm_ball z hz)]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only [φ]
  have hp : (∏ i : Fin n, (‖x i‖ : ℂ) ^ (Function.update s i₀ z i + 2 * (m : ℂ))) =
      ∏ j : Fin n, (‖x j‖ : ℂ) ^
        (Function.update (fun k => s k + 2 * (m : ℂ)) i₀ (z + 2 * (m : ℂ)) j) :=
    Finset.prod_congr rfl fun j _ => by
      by_cases hj : j = i₀
      · subst hj; simp
      · simp [hj]
  rw [hp]

private lemma twistedKernelRep1D_eq_pos {a ζ : ℂ} (ha : a ≠ 0) (hζ_re : 0 < ζ.re)
    (hζ : ∀ k : ℤ, ζ ≠ 2 * (k : ℂ)) (y : ℂ) :
    twistedKernelRep1D a ζ y =
      (((Real.pi / 2 : ℝ) * ‖a‖ : ℝ) : ℂ)⁻¹ * rieszFourierConstBilin ζ *
        twistedKernelRepPos1D a ζ y :=
  (propB8_fourier_1D ha hζ).eq_at_of_continuousAt (propDefineg_fourier_1D ha hζ_re hζ)
    (propB8_smooth_y_1D ha hζ).continuous.continuousAt
    ((continuous_const.mul (propDefineg_smooth_y_1D hζ_re hζ).continuous).continuousAt)

private lemma rieszDistC_iterate_step_local (s : ℂ) (m : ℕ) (f : 𝓢(ℂ, ℂ)) :
    rieszDistC s f =
      rieszShiftCoeff s m * rieszDistC (s + 2 * (m : ℂ)) (planarLaplacian^[m] f) := by
  induction m generalizing s f with
  | zero => simp
  | succ m ih =>
    rw [rieszDistC_step, ih (s + 2) (planarLaplacian f), rieszShiftCoeff_succ, mul_assoc,
      Function.iterate_succ_apply,
      show s + 2 + 2 * (m : ℂ) = s + 2 * ((m + 1 : ℕ) : ℂ) by push_cast; ring]

private lemma laplacian_iterate_quadExpEC_mul_fourier_local (a : ℂ) (m : ℕ) (h : 𝓢(ℂ, ℂ)) :
    planarLaplacian^[m] (SchwartzMap.smulLeftCLM ℂ (quadExpEC a) (complexBilinFourierSchwartzC h)) =
      SchwartzMap.smulLeftCLM ℂ (quadExpEC a)
        (complexBilinFourierSchwartzC ((twistedDiffOp1 a)^[m] h)) := by
  induction m generalizing h with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      laplacian_quadExpEC_mul_fourier, ih]

private lemma integral_twistedKernelRep1D_shift {a₀ z : ℂ} (ha₀ : a₀ ≠ 0)
    (hz : ∀ k : ℤ, z ≠ 2 * (k : ℂ)) (m : ℕ) (ψ : 𝓢(ℂ, ℂ)) :
    ∫ y₀ : ℂ, twistedKernelRep1D a₀ z y₀ * ψ y₀ =
      rieszShiftCoeff z m *
        ∫ y₀ : ℂ, twistedKernelRep1D a₀ (z + 2 * (m : ℂ)) y₀ *
          ((twistedDiffOp1 a₀)^[m] ψ) y₀ := by
  have hzm : ∀ k : ℤ, z + 2 * (m : ℂ) ≠ 2 * (k : ℂ) := fun k hk =>
    hz (k - (m : ℤ)) (by push_cast; linear_combination hk)
  rw [← (propB8_fourier_1D ha₀ hz).apply_eq ψ,
    ← (propB8_fourier_1D ha₀ hzm).apply_eq ((twistedDiffOp1 a₀)^[m] ψ),
    complexBilinFourierDistC_apply, complexBilinFourierDistC_apply,
    twistedQuadDistC_apply, twistedQuadDistC_apply,
    ← laplacian_iterate_quadExpEC_mul_fourier_local,
    ← rieszDistC_iterate_step_local z m]

private noncomputable def coordTwistedDiffOp1 {n : ℕ} (a : Fin n → ℂ) (i : Fin n) :
    SSp n →L[ℂ] SSp n :=
  (((‖a i‖ ^ 2 : ℝ) : ℂ) • coordLaplacian i) -
    (8 * Complex.I) •
      ((mulS (fun w : Vec n =>
          (((a i).re * (w i).im - (a i).im * (w i).re : ℝ) : ℂ))).comp
          (LineDeriv.lineDerivOpCLM ℂ (SSp n) (eVec i 1)) +
        (mulS (fun w : Vec n =>
          (((a i).re * (w i).re + (a i).im * (w i).im : ℝ) : ℂ))).comp
          (LineDeriv.lineDerivOpCLM ℂ (SSp n) (eVec i Complex.I))) -
    (16 : ℂ) • mulS (fun w : Vec n => ((‖w i‖ ^ 2 : ℝ) : ℂ))

private lemma htg_coordLin1 {n : ℕ} (a : Fin n → ℂ) (i : Fin n) :
    (fun w : Vec n => (((a i).re * (w i).im - (a i).im * (w i).re : ℝ) : ℂ)).HasTemperateGrowth :=
  (by fun_prop : (fun u : ℂ => (((a i).re * u.im - (a i).im * u.re : ℝ) : ℂ)).HasTemperateGrowth
    ).comp (htg_proj i)

private lemma htg_coordLin2 {n : ℕ} (a : Fin n → ℂ) (i : Fin n) :
    (fun w : Vec n => (((a i).re * (w i).re + (a i).im * (w i).im : ℝ) : ℂ)).HasTemperateGrowth :=
  (by fun_prop : (fun u : ℂ => (((a i).re * u.re + (a i).im * u.im : ℝ) : ℂ)).HasTemperateGrowth
    ).comp (htg_proj i)

private lemma htg_coordNormSq {n : ℕ} (i : Fin n) :
    (fun w : Vec n => ((‖w i‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth :=
  (by
    rw [show (fun u : ℂ => ((‖u‖ ^ 2 : ℝ) : ℂ)) =
        fun u => ((u.re * u.re + u.im * u.im : ℝ) : ℂ) from
      funext fun u => by simp [Complex.sq_norm, Complex.normSq_apply]]
    fun_prop : (fun u : ℂ => ((‖u‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth).comp (htg_proj i)

private lemma coordTwistedDiffOp1_apply {n : ℕ} (a : Fin n → ℂ) (i : Fin n)
    (h : SSp n) (w : Vec n) :
    coordTwistedDiffOp1 a i h w =
      ((‖a i‖ ^ 2 : ℝ) : ℂ) * coordLaplacian i h w -
        8 * Complex.I *
          ((((a i).re * (w i).im - (a i).im * (w i).re : ℝ) : ℂ) *
              (∂_{eVec i 1} h) w +
            (((a i).re * (w i).re + (a i).im * (w i).im : ℝ) : ℂ) *
              (∂_{eVec i Complex.I} h) w) -
        16 * ((‖w i‖ ^ 2 : ℝ) : ℂ) * h w := by
  simp only [coordTwistedDiffOp1, sub_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    smul_eq_mul, LineDeriv.lineDerivOpCLM_apply,
    mulS_apply (htg_coordLin1 a i), mulS_apply (htg_coordLin2 a i), mulS_apply (htg_coordNormSq i)]
  ring

private abbrev SubVec {n : ℕ} (i : Fin n) := EuclideanSpace ℂ {j : Fin n // j ≠ i}

private noncomputable def coordSplitEquiv {n : ℕ} (i : Fin n) :
    WithLp 2 (ℂ × SubVec i) ≃ₗᵢ[ℝ] Vec n where
  toFun p := WithLp.toLp 2 fun j =>
    if hj : j = i then (WithLp.ofLp p).1 else (WithLp.ofLp p).2 ⟨j, hj⟩
  invFun x := WithLp.toLp 2 (x i, WithLp.toLp 2 fun j : {j : Fin n // j ≠ i} => x j.1)
  map_add' _ _ := by ext j; by_cases hj : j = i <;> simp [hj]
  map_smul' _ _ := by ext j; by_cases hj : j = i <;> simp [hj]
  left_inv _ := by apply WithLp.ofLp_injective 2; ext <;> [simp; (rename_i j; simp [j.2])]
  right_inv _ := by ext j; by_cases hj : j = i <;> simp [hj]
  norm_map' p := by
    rw [EuclideanSpace.norm_eq, WithLp.prod_norm_eq_of_L2, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    congr 1; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]; congr 1; · simp
    exact (Finset.sum_bij (fun (j : {j : Fin n // j ≠ i}) _ => j.1)
      (fun j _ => Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩) (fun _ _ _ _ h => Subtype.ext h)
      (fun j hj => ⟨⟨j, Finset.ne_of_mem_erase hj⟩, Finset.mem_univ _, rfl⟩)
      (fun j _ => by simp [j.2])).symm

private noncomputable def coordEmb {n : ℕ} (i : Fin n) : ℂ →ₗᵢ[ℝ] Vec n :=
  (coordSplitEquiv i).toLinearIsometry.comp
    { toLinearMap := (WithLp.linearEquiv 2 ℝ (ℂ × SubVec i)).symm.toLinearMap.comp
        (LinearMap.inl ℝ ℂ _)
      norm_map' := fun u => by
        change ‖WithLp.toLp 2 (u, (0 : SubVec i))‖ = ‖u‖; rw [WithLp.prod_norm_eq_of_L2]; simp }

private noncomputable def coordSliceSchwartz {n : ℕ} (i : Fin n) (f : SSp n) (y : SubVec i) :
    𝓢(ℂ, ℂ) := by
  let y0 := coordSplitEquiv i (WithLp.toLp 2 (0, y))
  have hfun (u : ℂ) : coordSplitEquiv i (WithLp.toLp 2 (u, y)) = coordEmb i u + y0 := by
    ext j; by_cases hj : j = i <;> simp [coordEmb, y0, coordSplitEquiv, hj]
  refine ⟨fun u => f (coordEmb i u + y0),
    f.smooth'.comp ((coordEmb i).toContinuousLinearMap.contDiff.add contDiff_const), fun k m => ?_⟩
  obtain ⟨C, hC⟩ := f.decay' k m; refine ⟨C, fun u => (mul_le_mul (pow_le_pow_left₀ (norm_nonneg u)
    (by rw [← hfun u, (coordSplitEquiv i).norm_map, WithLp.prod_norm_eq_of_L2]
        exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))) k)
    (by rw [show (fun v : ℂ => f (coordEmb i v + y0)) = (fun z => f (z + y0)) ∘
            (coordEmb i).toContinuousLinearMap from rfl,
          (coordEmb i).toContinuousLinearMap.iteratedFDeriv_comp_right (f := fun z => f (z + y0))
            (f.smooth'.comp (contDiff_id.add contDiff_const)) u (i := m) (by simp),
          show (coordEmb i).toContinuousLinearMap u = coordEmb i u from rfl,
          iteratedFDeriv_comp_add_right]
        exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
          (le_of_eq (by
            simp only [LinearIsometry.norm_toContinuousLinearMap, Finset.prod_const_one, mul_one]
            rfl)))
    (norm_nonneg _) (pow_nonneg (norm_nonneg _) k)).trans (hC (coordEmb i u + y0))⟩

private lemma coordSliceSchwartz_apply {n : ℕ} (i : Fin n) (f : SSp n) (y : SubVec i) (u : ℂ) :
    coordSliceSchwartz i f y u = f (coordSplitEquiv i (WithLp.toLp 2 (u, y))) := by
  change f (_ + _) = f _; congr 1; ext j
  by_cases hj : j = i <;> simp [coordEmb, coordSplitEquiv, hj]

private lemma lineDerivOp_coordSliceSchwartz {n : ℕ} (i : Fin n) (f : SSp n) (y : SubVec i)
    (c : ℂ) : ∂_{c} (coordSliceSchwartz i f y) = coordSliceSchwartz i (∂_{eVec i c} f) y := by
  ext u; rw [lineDerivOp_apply_eq_fderiv, coordSliceSchwartz_apply, lineDerivOp_apply_eq_fderiv]
  let φ : ℂ → Vec n := fun v => coordSplitEquiv i (WithLp.toLp 2 (v, y))
  have hφ : HasFDerivAt φ (coordEmb i).toContinuousLinearMap u :=
    (show φ = fun v => (coordEmb i).toContinuousLinearMap v +
        coordSplitEquiv i (WithLp.toLp 2 (0, y)) from funext fun v => by
      ext j; by_cases hj : j = i <;> simp [φ, coordEmb, coordSplitEquiv, hj]) ▸
      (coordEmb i).toContinuousLinearMap.hasFDerivAt.add_const _
  rw [show (coordSliceSchwartz i f y : ℂ → ℂ) = f ∘ φ from funext (coordSliceSchwartz_apply i f y),
    (f.differentiableAt.hasFDerivAt.comp u hφ).fderiv, ContinuousLinearMap.comp_apply,
    show (coordEmb i).toContinuousLinearMap c = eVec i c by
      ext j; by_cases hj : j = i <;> simp [coordEmb, coordSplitEquiv, eVec, EuclideanSpace.single,
        hj]]

private lemma coordSliceSchwartz_coordTwistedDiffOp1_iterate {n : ℕ} (a : Fin n → ℂ)
    (i : Fin n) (m : ℕ) (f : SSp n) (y : SubVec i) :
    coordSliceSchwartz i ((coordTwistedDiffOp1 a i)^[m] f) y =
      (twistedDiffOp1 (a i))^[m] (coordSliceSchwartz i f y) := by
  have h1 : ∀ φ : SSp n,
      coordSliceSchwartz i (coordTwistedDiffOp1 a i φ) y =
        twistedDiffOp1 (a i) (coordSliceSchwartz i φ y) := fun φ => by
    ext u
    rw [coordSliceSchwartz_apply, coordTwistedDiffOp1_apply, twistedDiffOp1_apply]
    have hx : (coordSplitEquiv i (WithLp.toLp 2 (u, y))) i = u := by simp [coordSplitEquiv]
    have hlap : coordLaplacian i φ (coordSplitEquiv i (WithLp.toLp 2 (u, y))) =
        planarLaplacian (coordSliceSchwartz i φ y) u := by
      rw [planarLaplacian_def, coordLaplacian_apply, add_apply, add_apply,
        lineDerivOp_coordSliceSchwartz, lineDerivOp_coordSliceSchwartz,
        lineDerivOp_coordSliceSchwartz, lineDerivOp_coordSliceSchwartz,
        coordSliceSchwartz_apply, coordSliceSchwartz_apply]
    have hd1 : (∂_{eVec i 1} φ) (coordSplitEquiv i (WithLp.toLp 2 (u, y))) =
        (∂_{(1 : ℂ)} (coordSliceSchwartz i φ y)) u := by
      rw [lineDerivOp_coordSliceSchwartz, coordSliceSchwartz_apply]
    have hdI : (∂_{eVec i Complex.I} φ) (coordSplitEquiv i (WithLp.toLp 2 (u, y))) =
        (∂_{Complex.I} (coordSliceSchwartz i φ y)) u := by
      rw [lineDerivOp_coordSliceSchwartz, coordSliceSchwartz_apply]
    simp only [hx, hlap, hd1, hdI, ← coordSliceSchwartz_apply]
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h1, ih]

private lemma integral_twistedKernelRepDiag_shift {n : ℕ} (a s : Fin n → ℂ)
    (ha : ∀ i, a i ≠ 0) (hs : ∀ i, ∀ k : ℤ, s i ≠ 2 * (k : ℂ))
    (i₀ : Fin n) (m : ℕ) (h : SSp n) :
    ∫ y : Vec n, twistedKernelRepDiag a s y * h y =
      rieszShiftCoeff (s i₀) m *
        ∫ y : Vec n,
          twistedKernelRepDiag a (Function.update s i₀ (s i₀ + 2 * (m : ℂ))) y *
            ((coordTwistedDiffOp1 a i₀)^[m] h) y := by
  let e := (MeasurableEquiv.toLp 2 (ℂ × SubVec i₀)).trans
    (coordSplitEquiv i₀).toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume := (coordSplitEquiv i₀).measurePreserving.comp
    (WithLp.volume_preserving_toLp (U := ℂ) (V := SubVec i₀))
  have hs' : ∀ j, ∀ k : ℤ,
      Function.update s i₀ (s i₀ + 2 * (m : ℂ)) j ≠ 2 * (k : ℂ) := fun j k hj => by
    by_cases hji : j = i₀
    · subst hji; rw [Function.update_self] at hj
      exact hs j (k - (m : ℤ)) (by push_cast; linear_combination hj)
    · rw [Function.update_of_ne hji] at hj; exact hs j k hj
  have hfac : ∀ (t : Fin n → ℂ) (g : SSp n) (y' : SubVec i₀),
      (∫ u : ℂ, twistedKernelRepDiag a t (e (u, y')) * g (e (u, y'))) =
        (∏ j : {j : Fin n // j ≠ i₀}, twistedKernelRep1D (a j.1) (t j.1) (y' j)) *
          ∫ u : ℂ, twistedKernelRep1D (a i₀) (t i₀) u * coordSliceSchwartz i₀ g y' u :=
    fun t g y' => by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      rw [twistedKernelRepDiag_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
        show e (u, y') i₀ = u by simp [e, coordSplitEquiv],
        show ∏ j ∈ Finset.univ.erase i₀, twistedKernelRep1D (a j) (t j) (e (u, y') j) =
          ∏ j : {j : Fin n // j ≠ i₀}, twistedKernelRep1D (a j.1) (t j.1) (y' j) from
        (Finset.prod_bij (fun (j : {j : Fin n // j ≠ i₀}) _ => j.1)
          (fun j _ => Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun j hj => ⟨⟨j, Finset.ne_of_mem_erase hj⟩,
            Finset.mem_univ _, rfl⟩) (fun j _ => by simp [e, coordSplitEquiv, j.2])).symm,
        coordSliceSchwartz_apply]
      change (twistedKernelRep1D (a i₀) (t i₀) u *
          ∏ j : {j : Fin n // j ≠ i₀}, twistedKernelRep1D (a j.1) (t j.1) (y' j)) *
          g (coordSplitEquiv i₀ (WithLp.toLp 2 (u, y'))) = _
      ring
  let hm := (coordTwistedDiffOp1 a i₀)^[m] h
  rw [← hmp.integral_comp e.measurableEmbedding, ← hmp.integral_comp e.measurableEmbedding]
  change ∫ p, _ ∂volume = rieszShiftCoeff (s i₀) m * ∫ p, _ ∂volume
  rw [Measure.volume_eq_prod, integral_prod_symm _ (by
      rw [← Measure.volume_eq_prod]; exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr
        (integrable_twistedKernelRepDiag_mul_schwartz ha hs h)),
    integral_prod_symm _ (by
      rw [← Measure.volume_eq_prod]; exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr
        (integrable_twistedKernelRepDiag_mul_schwartz ha hs' hm)),
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y' => ?_)
  dsimp only
  rw [hfac s h y', hfac (Function.update s i₀ (s i₀ + 2 * (m : ℂ))) hm y', Function.update_self,
    show (∏ j : {j : Fin n // j ≠ i₀},
        twistedKernelRep1D (a j.1) (Function.update s i₀ (s i₀ + 2 * (m : ℂ)) j.1) (y' j)) =
      ∏ j : {j : Fin n // j ≠ i₀}, twistedKernelRep1D (a j.1) (s j.1) (y' j) from
      Finset.prod_congr rfl fun j _ => by rw [Function.update_of_ne j.2],
    integral_twistedKernelRep1D_shift (ha i₀) (hs i₀) m (coordSliceSchwartz i₀ h y'),
    ← coordSliceSchwartz_coordTwistedDiffOp1_iterate a i₀ m h y']
  ring

private lemma twistedKernelRepPos1D_polyGrowth_uniform {a : ℂ}
    {K : Set ℂ} (hK : IsCompact K) (hK_pos : ∀ ζ ∈ K, 0 < ζ.re)
    (hK_ev : ∀ ζ ∈ K, ∀ k : ℤ, ζ ≠ 2 * (k : ℂ)) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ ζ ∈ K, ∀ y : ℂ,
      ‖twistedKernelRepPos1D a ζ y‖ ≤ C * (1 + ‖y‖) ^ N := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, 0, le_rfl, fun _ h => h.elim⟩
  obtain ⟨ζ_min, hζ_min_mem, hζ_min⟩ := hK.exists_isMinOn hKne Complex.continuous_re.continuousOn
  obtain ⟨ζ_max, _, hζ_max⟩ := hK.exists_isMaxOn hKne Complex.continuous_re.continuousOn
  let α : ℝ := ζ_min.re
  have hα : 0 < α := hK_pos ζ_min hζ_min_mem
  let B : ℝ := max ζ_max.re 0
  let m : ℕ := Nat.floor (B / 2) + 1
  have hm_lt : ∀ ζ ∈ K, ζ.re < 2 * (m : ℝ) := fun ζ hζ => by
    have h1 := Nat.lt_floor_add_one (B / 2)
    have h2 : ζ.re ≤ B := (hζ_max hζ).trans (le_max_left _ _)
    have hm_eq : (m : ℝ) = (Nat.floor (B / 2) : ℝ) + 1 := by push_cast [m]; rfl
    linarith
  have hfar_int : Integrable (fun x : ℂ =>
      (Metric.ball (0 : ℂ) 1)ᶜ.indicator (fun u => ‖u‖ ^ (-2 - α)) x) volume :=
    (integrable_indicator_iff measurableSet_ball.compl).mpr
      (integrableOn_compl_ball_norm_rpow (by linarith) zero_lt_one)
  let C_far : ℝ := ∫ x : ℂ, (Metric.ball (0 : ℂ) 1)ᶜ.indicator (fun u => ‖u‖ ^ (-2 - α)) x
  have hC_far0 : 0 ≤ C_far := integral_nonneg fun x =>
    Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) x
  have hsh_cont : ContinuousOn (fun ζ : ℂ => rieszShiftCoeff (-2 - ζ) m) K := fun ζ hζ => by
    have hd : DifferentiableAt ℂ (fun w : ℂ => rieszShiftCoeff (-2 - w) m) ζ := by
      rw [rieszShiftCoeff_def]
      exact (by fun_prop : DifferentiableAt ℂ (fun w : ℂ =>
        ∏ j ∈ Finset.range m, (-2 - w + 2 * ((j : ℂ) + 1)) ^ 2) ζ).inv
        (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero 2 fun h0 =>
          hK_ev ζ hζ (j : ℤ) (by push_cast; linear_combination -h0))
    exact hd.continuousAt.continuousWithinAt
  obtain ⟨C_sh, hC_sh⟩ := hK.exists_bound_of_continuousOn hsh_cont
  obtain ⟨N_H, C_H, hC_H⟩ := (hasTemperateGrowth_near_deriv m []).2 0
  let B_H : ℝ := 1 + ‖-a⁻¹‖ + 2
  let C_H' : ℝ := max C_H 0 * B_H ^ N_H
  let β : ℝ := -2 - B + 2 * (m : ℝ)
  have hβ : -2 < β := by
    have h1 := Nat.lt_floor_add_one (B / 2)
    have hm_eq : (m : ℝ) = (Nat.floor (B / 2) : ℝ) + 1 := by push_cast [m]; rfl
    dsimp [β]; linarith
  have hnear_int : Integrable (fun x : ℂ =>
      (Metric.closedBall (0 : ℂ) 2).indicator (fun u => ‖u‖ ^ β + (2 : ℝ) ^ (2 * m)) x) volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      ((integrableOn_closedBall_norm_rpow hβ 2).add
        (integrableOn_const measure_closedBall_lt_top.ne))
  let C_near : ℝ := ∫ x : ℂ,
    (Metric.closedBall (0 : ℂ) 2).indicator (fun u => ‖u‖ ^ β + (2 : ℝ) ^ (2 * m)) x
  have hC_near0 : 0 ≤ C_near := integral_nonneg fun x =>
    Set.indicator_nonneg (fun _ _ => by positivity) x
  refine ⟨C_far + max C_sh 0 * (C_near * C_H'), N_H, by positivity, fun ζ hζ y => ?_⟩
  rw [twistedKernelRepPos1D_eq_any_m a (hm_lt ζ hζ) y,
    twistedKernelRepPos1DWith_def cutoffNear0 m a ζ y]
  have hterm1 : ‖∫ x : ℂ, ((‖x‖ : ℂ) ^ (-2 - ζ)) * ((1 - cutoffNear0 x : ℝ) : ℂ) *
      quadExpEC (-a⁻¹) (x + y)‖ ≤ C_far := by
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hfar_int
        (Filter.Eventually.of_forall fun x => ?_))
    dsimp only
    by_cases hx : x ∈ Metric.ball (0 : ℂ) 1
    · have hx1 : ‖x‖ ≤ 1 := (by simpa [Metric.mem_ball, dist_zero_right] using hx : ‖x‖ < 1).le
      simp [cutoffNear0_eq_one_of_norm_le hx1,
        Set.indicator_of_notMem (show x ∉ (Metric.ball (0 : ℂ) 1)ᶜ from not_not.mpr hx)]
    · have hx1 : 1 ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
      have hx0 : x ≠ 0 := fun h0 => by rw [h0, norm_zero] at hx1; linarith
      rw [Set.indicator_of_mem hx, norm_mul, norm_mul, norm_quadExpEC, mul_one,
        Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.mpr hx0), Complex.norm_real,
        Real.norm_eq_abs, ← cutoffFar0_def]
      have hle : ‖x‖ ^ (-2 - ζ).re ≤ ‖x‖ ^ (-2 - α) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by
          simp only [Complex.sub_re, Complex.neg_re, Complex.re_ofNat]
          linarith [show α ≤ ζ.re from hζ_min hζ])
      exact (mul_le_mul hle (abs_cutoffFar0_le_one x) (abs_nonneg _)
        (Real.rpow_nonneg (norm_nonneg _) _)).trans_eq (mul_one _)
  have hterm2 : ‖rieszShiftCoeff (-2 - ζ) m *
      ∫ x : ℂ, ((‖x‖ : ℂ) ^ (-2 - ζ + 2 * (m : ℂ))) *
        (funLaplacian^[m] (fun u : ℂ => ((cutoffNear0 u : ℝ) : ℂ) * quadExpEC (-a⁻¹) (u + y))) x‖ ≤
      max C_sh 0 * (C_near * C_H') * (1 + ‖y‖) ^ N_H := by
    rw [norm_mul]
    have hsh1 : ‖rieszShiftCoeff (-2 - ζ) m‖ ≤ max C_sh 0 := (hC_sh ζ hζ).trans (le_max_left _ _)
    have hint2 : ‖∫ x : ℂ, ((‖x‖ : ℂ) ^ (-2 - ζ + 2 * (m : ℂ))) *
        (funLaplacian^[m]
          (fun u : ℂ => ((cutoffNear0 u : ℝ) : ℂ) * quadExpEC (-a⁻¹) (u + y))) x‖ ≤
        C_near * C_H' * (1 + ‖y‖) ^ N_H := by
      have hsupp : ∀ x : ℂ, x ∉ Metric.closedBall (0 : ℂ) 2 →
          funLaplacian^[m]
            (fun u : ℂ => ((cutoffNear0 u : ℝ) : ℂ) * quadExpEC (-a⁻¹) (u + y)) x = 0 :=
        fun x hx => by
          have hx2 : 2 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
          have h0 : (fun u : ℂ => ((cutoffNear0 u : ℝ) : ℂ) * quadExpEC (-a⁻¹) (u + y)) =ᶠ[𝓝 x] 0 :=
            Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hx2)
              fun u hu => by dsimp only; rw [cutoffNear0_eq_zero_of_le_norm (le_of_lt hu)]; simp
          exact image_eq_zero_of_notMem_tsupport fun hm =>
            (notMem_tsupport_iff_eventuallyEq.mpr h0)
              (tsupport_funLaplacian_iterate_subset m _ hm)
      have hdom : Integrable (fun x : ℂ => (Metric.closedBall (0 : ℂ) 2).indicator
          (fun x => (‖x‖ ^ β + (2 : ℝ) ^ (2 * m)) * (C_H' * (1 + ‖y‖) ^ N_H)) x) volume := by
        simpa [Set.indicator_mul_const] using hnear_int.mul_const (C_H' * (1 + ‖y‖) ^ N_H)
      refine (norm_integral_le_integral_norm _).trans
        ((integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hdom
          (Filter.Eventually.of_forall fun x => ?_)).trans_eq ?_)
      · dsimp only
        by_cases hx : x ∈ Metric.closedBall (0 : ℂ) 2
        · have hx2 : ‖x‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
          rw [Set.indicator_of_mem hx, norm_mul]
          have hH : ‖funLaplacian^[m]
              (fun u : ℂ => ((cutoffNear0 u : ℝ) : ℂ) * quadExpEC (-a⁻¹) (u + y)) x‖ ≤
              C_H' * (1 + ‖y‖) ^ N_H := by
            have hbd := hC_H (-a⁻¹, y, x)
            simp only [norm_iteratedFDeriv_zero, TauCeti.iteratedFDerivAlong_nil] at hbd
            have hp : 1 + ‖((-a⁻¹, y, x) : ℂ × ℂ × ℂ)‖ ≤ B_H * (1 + ‖y‖) := by
              rw [Prod.norm_def, Prod.norm_def]; dsimp [B_H]
              have hmax := max_le (by linarith [norm_nonneg y] : ‖-a⁻¹‖ ≤ ‖-a⁻¹‖ + 2 + ‖y‖)
                (max_le (by linarith [norm_nonneg (-a⁻¹)] : ‖y‖ ≤ ‖-a⁻¹‖ + 2 + ‖y‖)
                  (by linarith [norm_nonneg (-a⁻¹), norm_nonneg y] : ‖x‖ ≤ ‖-a⁻¹‖ + 2 + ‖y‖))
              nlinarith [norm_nonneg (-a⁻¹), norm_nonneg y]
            exact (hbd.trans (mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (by positivity) hp N_H)
              (by positivity) (le_max_right _ _))).trans_eq (by dsimp [C_H']; rw [mul_pow]; ring)
          have hcp : ‖(‖x‖ : ℂ) ^ (-2 - ζ + 2 * (m : ℂ))‖ ≤ ‖x‖ ^ β + (2 : ℝ) ^ (2 * m) := by
            by_cases hx0 : x = 0
            · subst hx0
              have hne : (-2 - ζ + 2 * (m : ℂ)) ≠ 0 := fun h0 =>
                hK_ev ζ hζ ((m : ℤ) - 1) (by push_cast; linear_combination -h0)
              rw [norm_zero, Complex.ofReal_zero, Complex.zero_cpow hne, norm_zero]
              positivity
            · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
              rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
              have hre_eq : (-2 - ζ + 2 * (m : ℂ)).re = -2 - ζ.re + 2 * (m : ℝ) := by simp
              rw [hre_eq]
              by_cases hx1 : ‖x‖ ≤ 1
              · have hle : ‖x‖ ^ (-2 - ζ.re + 2 * (m : ℝ)) ≤ ‖x‖ ^ β :=
                  Real.rpow_le_rpow_of_exponent_ge hxpos hx1
                    (by dsimp [β]; linarith [show ζ.re ≤
                      B from (hζ_max hζ).trans (le_max_left _ _)])
                linarith [pow_pos (by norm_num : (0 : ℝ) < 2) (2 * m)]
              · push Not at hx1
                have hle1 : ‖x‖ ^ (-2 - ζ.re + 2 * (m : ℝ)) ≤ ‖x‖ ^ (2 * (m : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith [hK_pos ζ hζ])
                have hle2 : ‖x‖ ^ (2 * (m : ℝ)) ≤ (2 : ℝ) ^ (2 * (m : ℝ)) :=
                  Real.rpow_le_rpow hxpos.le hx2 (by positivity)
                have hle3 : (2 : ℝ) ^ (2 * (m : ℝ)) = (2 : ℝ) ^ (2 * m) := by
                  rw [show (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
                linarith [Real.rpow_nonneg hxpos.le β]
          exact mul_le_mul hcp hH (norm_nonneg _) (by positivity)
        · simp only [Set.indicator_of_notMem hx, hsupp x hx, mul_zero, norm_zero, le_rfl]
      · dsimp only [C_near]
        rw [← integral_mul_const, ← integral_mul_const]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ Metric.closedBall (0 : ℂ) 2 <;> simp [hx, mul_assoc]
    exact (mul_le_mul hsh1 hint2 (norm_nonneg _) (le_max_right _ _)).trans_eq (by ring)
  have h1y : 1 ≤ (1 + ‖y‖) ^ N_H := one_le_pow₀ (by linarith [norm_nonneg y])
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ C_far + max C_sh 0 * (C_near * C_H') * (1 + ‖y‖) ^ N_H := add_le_add hterm1 hterm2
    _ ≤ C_far * (1 + ‖y‖) ^ N_H + max C_sh 0 * (C_near * C_H') * (1 + ‖y‖) ^ N_H :=
        add_le_add (le_mul_of_one_le_right hC_far0 h1y) le_rfl
    _ = (C_far + max C_sh 0 * (C_near * C_H')) * (1 + ‖y‖) ^ N_H := by ring

private lemma differentiableOn_integral_twistedKernelRepDiag_update {n : ℕ}
    {a : Fin n → ℂ} (ha : ∀ i, a i ≠ 0) (s : Fin n → ℂ)
    (hs : ∀ i, ∀ k : ℤ, s i ≠ 2 * (k : ℂ)) (i₀ : Fin n) (h : SSp n) :
    DifferentiableOn ℂ
      (fun z : ℂ => ∫ y : Vec n, twistedKernelRepDiag a (Function.update s i₀ z) y * h y)
      {z : ℂ | ∀ k : ℤ, z ≠ 2 * (k : ℂ)} := by
  intro z₀ hz₀
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := exists_closedBall_compl_evenInt hz₀
  let m : ℕ := Nat.floor (max 0 ((r₁ - z₀.re) / 2)) + 1
  have hm_pos : ∀ w ∈ Metric.closedBall z₀ r₁, 0 < (w + 2 * (m : ℂ)).re := fun w hw => by
    have hd : |w.re - z₀.re| ≤ r₁ :=
      (Complex.abs_re_le_norm (w - z₀)).trans
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using hw)
    have h1 := Nat.lt_floor_add_one (max 0 ((r₁ - z₀.re) / 2))
    have h2 : (r₁ - z₀.re) / 2 ≤ max 0 ((r₁ - z₀.re) / 2) := le_max_right _ _
    have hm_eq : (m : ℝ) = (Nat.floor (max 0 ((r₁ - z₀.re) / 2)) : ℝ) + 1 := by
      push_cast [m]; rfl
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re,
      Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero]
    linarith [(abs_le.mp hd).1]
  have hm_ev : ∀ w ∈ Metric.closedBall z₀ r₁, ∀ k : ℤ, w + 2 * (m : ℂ) ≠ 2 * (k : ℂ) :=
    fun w hw k hk => hr₁_sub hw (k - (m : ℤ)) (by push_cast; linear_combination hk)
  let h_m : SSp n := (coordTwistedDiffOp1 a i₀)^[m] h
  let P : Vec n → ℂ := fun y =>
    ∏ j ∈ Finset.univ.erase i₀, twistedKernelRep1D (a j) (s j) (y j)
  have hP_poly : ∃ (CP : ℝ) (NP : ℕ), 0 ≤ CP ∧ ∀ y : Vec n, ‖P y‖ ≤ CP * (1 + ‖y‖) ^ NP := by
    choose C N hC0 hC using fun j : Fin n => propB8_polyGrowth_1D (ha j) (hs j)
    refine ⟨∏ j ∈ Finset.univ.erase i₀, C j, ∑ j ∈ Finset.univ.erase i₀, N j,
      Finset.prod_nonneg fun j _ => hC0 j, fun y => ?_⟩
    rw [show P y = ∏ j ∈ Finset.univ.erase i₀, twistedKernelRep1D (a j) (s j) (y j) from rfl,
      norm_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    gcongr with j _
    exact (hC j (y j)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity)
        (add_le_add_right (PiLp.norm_apply_le y j) 1) (N j)) (hC0 j))
  obtain ⟨CP, NP, hCP0, hCP⟩ := hP_poly
  let K : Set ℂ := (fun w : ℂ => w + 2 * (m : ℂ)) '' Metric.closedBall z₀ r₁
  have hK : IsCompact K :=
    (isCompact_closedBall z₀ r₁).image (continuous_id.add continuous_const)
  obtain ⟨Cpos, Npos, hCpos0, hCpos⟩ := twistedKernelRepPos1D_polyGrowth_uniform (a := a i₀) hK
    (by rintro _ ⟨w, hw, rfl⟩; exact hm_pos w hw)
    (by rintro _ ⟨w, hw, rfl⟩; exact hm_ev w hw)
  let δ : ℝ := r₁ / 2
  have hδ : 0 < δ := half_pos hr₁
  let F : ℂ → Vec n → ℂ := fun w y =>
    P y * twistedKernelRepPos1D (a i₀) (w + 2 * (m : ℂ)) (y i₀) * h_m y
  let F' : ℂ → Vec n → ℂ := fun w y =>
    P y * deriv (fun z : ℂ => twistedKernelRepPos1D (a i₀) (z + 2 * (m : ℂ)) (y i₀)) w * h_m y
  let Ctot : ℝ := CP * (max 1 δ⁻¹ * Cpos)
  let Ntot : ℕ := NP + Npos
  let bound : Vec n → ℝ := fun y => Ctot * (1 + ‖y‖) ^ Ntot * ‖h_m y‖
  have hbound_int : Integrable bound volume := by
    have h1 : Integrable (fun y : Vec n => ((Ctot * (1 + ‖y‖) ^ Ntot : ℝ) : ℂ) * h_m y) volume :=
      integrable_poly_mul_schwartz_vec (by fun_prop) (fun y => by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]) h_m
    refine h1.norm.congr (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [bound]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hP_cont : Continuous P := by
    classical
    have hS : ∀ S : Finset (Fin n),
        Continuous (fun y : Vec n => ∏ j ∈ S, twistedKernelRep1D (a j) (s j) (y j)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert j S hj ih =>
        have heq : (fun y : Vec n => ∏ k ∈ insert j S, twistedKernelRep1D (a k) (s k) (y k)) =
            fun y => twistedKernelRep1D (a j) (s j) (y j) *
              ∏ k ∈ S, twistedKernelRep1D (a k) (s k) (y k) :=
          funext fun y => Finset.prod_insert hj
        rw [heq]
        exact ((propB8_smooth_y_1D (ha j) (hs j)).continuous.comp
          (EuclideanSpace.proj j).continuous).mul ih
    exact hS (Finset.univ.erase i₀)
  have hF_meas : ∀ᶠ w in 𝓝 z₀, AEStronglyMeasurable (F w) volume := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hδ) fun w hw => ?_
    have hwcb : w ∈ Metric.closedBall z₀ r₁ := Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by dsimp [δ]; linarith) hw)
    exact ((hP_cont.mul ((propDefineg_smooth_y_1D (hm_pos w hwcb)
      (hm_ev w hwcb)).continuous.comp (EuclideanSpace.proj i₀).continuous)).mul
      h_m.continuous).aestronglyMeasurable
  have hF_int : Integrable (F z₀) volume := by
    have hz₀cb : z₀ ∈ Metric.closedBall z₀ r₁ := Metric.mem_closedBall_self hr₁.le
    have hsm : AEStronglyMeasurable (F z₀) volume :=
      ((hP_cont.mul ((propDefineg_smooth_y_1D (hm_pos z₀ hz₀cb)
        (hm_ev z₀ hz₀cb)).continuous.comp (EuclideanSpace.proj i₀).continuous)).mul
        h_m.continuous).aestronglyMeasurable
    refine hbound_int.mono' hsm (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [F, bound]
    rw [norm_mul, norm_mul]
    have h1 := hCP y
    have h2 : ‖twistedKernelRepPos1D (a i₀) (z₀ + 2 * (m : ℂ)) (y i₀)‖ ≤
        max 1 δ⁻¹ * Cpos * (1 + ‖y‖) ^ Npos := by
      have hpos_bd := hCpos (z₀ + 2 * (m : ℂ)) ⟨z₀, hz₀cb, rfl⟩ (y i₀)
      have hle1 : Cpos ≤ max 1 δ⁻¹ * Cpos := le_mul_of_one_le_left hCpos0 (le_max_left _ _)
      have hle2 : (1 + ‖y i₀‖) ^ Npos ≤ (1 + ‖y‖) ^ Npos :=
        pow_le_pow_left₀ (by positivity) (add_le_add_right (PiLp.norm_apply_le y i₀) 1) Npos
      exact hpos_bd.trans (mul_le_mul hle1 hle2 (by positivity) (by positivity))
    calc ‖P y‖ * ‖twistedKernelRepPos1D (a i₀) (z₀ + 2 * (m : ℂ)) (y i₀)‖ * ‖h_m y‖
        ≤ (CP * (1 + ‖y‖) ^ NP) * (max 1 δ⁻¹ * Cpos * (1 + ‖y‖) ^ Npos) * ‖h_m y‖ := by
          gcongr
      _ = Ctot * (1 + ‖y‖) ^ Ntot * ‖h_m y‖ := by
          dsimp [Ctot, Ntot]; rw [pow_add]; ring
  have hholo_ball : ∀ y₀ : ℂ, DifferentiableOn ℂ
      (fun z : ℂ => twistedKernelRepPos1D (a i₀) (z + 2 * (m : ℂ)) y₀) (Metric.ball z₀ r₁) :=
    fun y₀ => (propDefineg_holo_s_1D (a i₀) y₀).comp
      (differentiable_id.add (differentiable_const _)).differentiableOn
      fun z hz =>
        have hzcb : z ∈ Metric.closedBall z₀ r₁ := Metric.ball_subset_closedBall hz
        ⟨hm_pos z hzcb, hm_ev z hzcb⟩
  have hF'_meas : AEStronglyMeasurable (F' z₀) volume := by
    let tk : ℕ → ℝ := fun k => ((k : ℝ) + 1)⁻¹ * δ
    have htk_pos : ∀ k : ℕ, 0 < tk k := fun k => by positivity
    have htk_lt : ∀ k : ℕ, tk k < r₁ := fun k => by
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hle1 : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have hle2 : tk k ≤ δ := by simpa [tk] using mul_le_of_le_one_left hδ.le hle1
      dsimp [δ] at hle2 ⊢; linarith
    have htk_tend : Tendsto tk atTop (𝓝 (0 : ℝ)) := by
      simpa [tk] using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const δ
    let q : ℕ → Vec n → ℂ := fun k y =>
      ((tk k : ℂ)⁻¹) * (twistedKernelRepPos1D (a i₀) (z₀ + (tk k : ℂ) + 2 * (m : ℂ)) (y i₀) -
        twistedKernelRepPos1D (a i₀) (z₀ + 2 * (m : ℂ)) (y i₀))
    have hq_meas : ∀ k : ℕ, AEStronglyMeasurable (q k) volume := fun k => by
      have hmem1 : z₀ + (tk k : ℂ) ∈ Metric.closedBall z₀ r₁ := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg (htk_pos k).le]
        exact (htk_lt k).le
      have hmem0 : z₀ ∈ Metric.closedBall z₀ r₁ := Metric.mem_closedBall_self hr₁.le
      have hc1 : Continuous (fun y₀ : ℂ =>
          twistedKernelRepPos1D (a i₀) (z₀ + (tk k : ℂ) + 2 * (m : ℂ)) y₀) :=
        propDefineg_smooth_y_1D (hm_pos _ hmem1) (hm_ev _ hmem1) |>.continuous
      have hc0 : Continuous (fun y₀ : ℂ =>
          twistedKernelRepPos1D (a i₀) (z₀ + 2 * (m : ℂ)) y₀) :=
        propDefineg_smooth_y_1D (hm_pos _ hmem0) (hm_ev _ hmem0) |>.continuous
      exact (continuous_const.mul ((hc1.sub hc0).comp
        (EuclideanSpace.proj i₀).continuous)).aestronglyMeasurable
    have hq_lim : ∀ y : Vec n, Tendsto (fun k => q k y) atTop
        (𝓝 (deriv (fun z : ℂ => twistedKernelRepPos1D (a i₀) (z + 2 * (m : ℂ)) (y i₀)) z₀)) :=
      fun y => by
        have hd : HasDerivAt (fun z : ℂ => twistedKernelRepPos1D (a i₀) (z + 2 * (m : ℂ)) (y i₀))
            (deriv (fun z : ℂ => twistedKernelRepPos1D (a i₀) (z + 2 * (m : ℂ)) (y i₀)) z₀) z₀ :=
          ((hholo_ball (y i₀) z₀ (Metric.mem_ball_self hr₁)).differentiableAt
            (Metric.ball_mem_nhds z₀ hr₁)).hasDerivAt
        have hsl := hd.tendsto_slope_zero.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun k : ℕ => (tk k : ℂ))
            (Complex.continuous_ofReal.continuousAt.tendsto.comp htk_tend)
            (Filter.Eventually.of_forall fun k =>
              Complex.ofReal_ne_zero.mpr (htk_pos k).ne'))
        refine hsl.congr fun k => ?_
        simp [q, add_assoc]
    have hd_meas : AEStronglyMeasurable
        (fun y : Vec n => deriv (fun z : ℂ => twistedKernelRepPos1D (a i₀) (z +
          2 * (m : ℂ)) (y i₀)) z₀)
        volume :=
      aestronglyMeasurable_of_tendsto_ae atTop hq_meas (Filter.Eventually.of_forall hq_lim)
    exact ((hP_cont.aestronglyMeasurable.mul hd_meas).mul
      h_m.continuous.aestronglyMeasurable)
  have hJ_diff : DifferentiableAt ℂ (fun w : ℂ => ∫ y : Vec n, F w y) z₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds z₀ hδ) hF_meas hF_int hF'_meas ?_ hbound_int ?_).2.differentiableAt
    · refine Filter.Eventually.of_forall fun y w hw => ?_
      have hw_ball : w ∈ Metric.ball z₀ δ := hw
      have hsub : Metric.closedBall w δ ⊆ Metric.ball z₀ r₁ := fun z hz => by
        rw [Metric.mem_closedBall, dist_eq_norm] at hz
        rw [Metric.mem_ball, dist_eq_norm] at hw_ball ⊢
        have htri : ‖z - z₀‖ ≤ ‖z - w‖ + ‖w - z₀‖ := by
          simpa using norm_add_le (z - w) (w - z₀)
        dsimp [δ] at htri hz hw_ball ⊢
        linarith
      have hder_bd : ‖deriv (fun z : ℂ =>
          twistedKernelRepPos1D (a i₀) (z + 2 * (m : ℂ)) (y i₀)) w‖ ≤
          (Cpos * (1 + ‖y i₀‖) ^ Npos) / δ :=
        TauCeti.norm_deriv_le_of_forall_mem_closedBall_norm_le (hholo_ball (y i₀)) hδ hsub
          fun z hz => hCpos (z + 2 * (m : ℂ))
            ⟨z, Metric.ball_subset_closedBall (hsub hz), rfl⟩ (y i₀)
      have hder_bd2 : ‖deriv (fun z : ℂ =>
          twistedKernelRepPos1D (a i₀) (z + 2 * (m : ℂ)) (y i₀)) w‖ ≤
          max 1 δ⁻¹ * Cpos * (1 + ‖y‖) ^ Npos := by
        rw [div_eq_mul_inv, mul_comm _ δ⁻¹, ← mul_assoc] at hder_bd
        have hle1 : δ⁻¹ ≤ max 1 δ⁻¹ := le_max_right _ _
        have hle2 : (1 + ‖y i₀‖) ^ Npos ≤ (1 + ‖y‖) ^ Npos :=
          pow_le_pow_left₀ (by positivity) (add_le_add_right (PiLp.norm_apply_le y i₀) 1) Npos
        exact hder_bd.trans (by gcongr)
      dsimp only [F', bound]
      rw [norm_mul, norm_mul]
      have h1 := hCP y
      calc ‖P y‖ * ‖deriv (fun z : ℂ =>
            twistedKernelRepPos1D (a i₀) (z + 2 * (m : ℂ)) (y i₀)) w‖ * ‖h_m y‖
          ≤ (CP * (1 + ‖y‖) ^ NP) * (max 1 δ⁻¹ * Cpos * (1 + ‖y‖) ^ Npos) * ‖h_m y‖ := by
            gcongr
        _ = Ctot * (1 + ‖y‖) ^ Ntot * ‖h_m y‖ := by
            dsimp [Ctot, Ntot]; rw [pow_add]; ring
    · refine Filter.Eventually.of_forall fun y w hw => ?_
      have hw_ball : w ∈ Metric.ball z₀ r₁ := Metric.ball_subset_ball (by dsimp [δ]; linarith) hw
      have hd := ((hholo_ball (y i₀) w hw_ball).differentiableAt
        (Metric.isOpen_ball.mem_nhds hw_ball)).hasDerivAt
      simpa [F, F', mul_assoc] using (hd.const_mul (P y)).mul_const (h_m y)
  have hsh_diff : DifferentiableAt ℂ (fun w : ℂ => rieszShiftCoeff w m) z₀ := by
    rw [rieszShiftCoeff_def]
    exact (by fun_prop : DifferentiableAt ℂ (fun w : ℂ =>
      ∏ k ∈ Finset.range m, (w + 2 * ((k : ℂ) + 1)) ^ 2) z₀).inv
      (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero 2 fun h0 =>
        hz₀ (-((k : ℤ) + 1)) (by push_cast; linear_combination h0))
  have hfc_diff : DifferentiableAt ℂ (fun w : ℂ => rieszFourierConstBilin (w +
    2 * (m : ℂ))) z₀ := by
    rw [rieszFourierConstBilin_def]
    have h2 : DifferentiableAt ℂ (fun w : ℂ => (2 : ℂ) ^ (-(w + 2 * (m : ℂ)) - 2)) z₀ :=
      (((differentiableAt_id.add (differentiableAt_const _)).neg.sub
        (differentiableAt_const _)).const_cpow (Or.inl two_ne_zero))
    have hg1 : DifferentiableAt ℂ (fun w : ℂ => Complex.Gamma ((w + 2 * (m : ℂ) + 2) / 2)) z₀ :=
      (Complex.differentiableAt_Gamma _ fun k hk => hz₀ (-((m : ℤ) + 1 + (k : ℤ)))
        (by push_cast; linear_combination 2 * hk)).comp z₀
        (((differentiableAt_id.add (differentiableAt_const _)).add
          (differentiableAt_const _)).div_const 2)
    have hg2 : DifferentiableAt ℂ (fun w : ℂ => Complex.Gamma (-(w + 2 * (m : ℂ)) / 2)) z₀ :=
      (Complex.differentiableAt_Gamma _ fun k hk => hz₀ ((k : ℤ) - (m : ℤ))
        (by push_cast; linear_combination -2 * hk)).comp z₀
        (((differentiableAt_id.add (differentiableAt_const _)).neg).div_const 2)
    exact ((h2.mul (differentiableAt_const _)).mul hg1).div hg2
      (Complex.Gamma_ne_zero fun k hk => hz₀ ((k : ℤ) - (m : ℤ))
        (by push_cast; linear_combination -2 * hk))
  have hprod_diff : DifferentiableAt ℂ (fun w : ℂ =>
      rieszShiftCoeff w m * (((Real.pi / 2 : ℝ) * ‖a i₀‖ : ℝ) : ℂ)⁻¹ *
        rieszFourierConstBilin (w + 2 * (m : ℂ)) * ∫ y : Vec n, F w y) z₀ :=
    ((hsh_diff.mul (differentiableAt_const _)).mul hfc_diff).mul hJ_diff
  refine (hprod_diff.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hr₁) fun w hw => ?_)).differentiableWithinAt
  have hwcb : w ∈ Metric.closedBall z₀ r₁ := Metric.ball_subset_closedBall hw
  have hsw : ∀ i, ∀ k : ℤ, Function.update s i₀ w i ≠ 2 * (k : ℂ) := fun i k hik => by
    by_cases hi : i = i₀
    · subst hi; rw [Function.update_self] at hik; exact hr₁_sub hwcb k hik
    · rw [Function.update_of_ne hi] at hik; exact hs i k hik
  rw [integral_twistedKernelRepDiag_shift a (Function.update s i₀ w) ha hsw i₀ m h]
  simp only [Function.update_self, Function.update_idem]
  have heq_int : (∫ y : Vec n,
      twistedKernelRepDiag a (Function.update s i₀ (w + 2 * (m : ℂ))) y * h_m y) =
      (((Real.pi / 2 : ℝ) * ‖a i₀‖ : ℝ) : ℂ)⁻¹ * rieszFourierConstBilin (w + 2 * (m : ℂ)) *
        ∫ y : Vec n, F w y := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [F, P]
    rw [twistedKernelRepDiag_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      Function.update_self, twistedKernelRep1D_eq_pos (ha i₀) (hm_pos w hwcb) (hm_ev w hwcb)]
    have hp : (∏ j ∈ Finset.univ.erase i₀,
        twistedKernelRep1D (a j) (Function.update s i₀ (w + 2 * (m : ℂ)) j) (y j)) =
        ∏ j ∈ Finset.univ.erase i₀, twistedKernelRep1D (a j) (s j) (y j) :=
      Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hp]; ring
  rw [heq_int]; ring

/-- Proposition B.8 for invertible diagonal `A = Matrix.diagonal a` across all
`s : Fin n → ℂ` with `∀ i, s i ∉ 2ℤ` (including `Re s_i ≤ -2`): the complex-bilinear Fourier
transform of `twistedQuadDist (Matrix.diagonal a) s` is represented by
`twistedKernelRepDiag a s`. -/
theorem propB8_fourier_diag {n : ℕ} {a s : Fin n → ℂ} (ha : ∀ i, a i ≠ 0)
    (hs : ∀ i, ∀ k : ℤ, s i ≠ 2 * (k : ℂ)) :
    IsRepresentedBy (complexBilinFourierDist n (twistedQuadDist (Matrix.diagonal a) s))
      (twistedKernelRepDiag a s) := by
  rw [isRepresentedBy_iff]
  refine ⟨(propB8_smooth_y_diag ha hs).continuous.locallyIntegrable, fun h =>
    ⟨integrable_twistedKernelRepDiag_mul_schwartz ha hs h, ?_⟩⟩
  let Ω : Set ℂ := {z : ℂ | ∀ k : ℤ, z ≠ 2 * (k : ℂ)}
  have hΩ_open : IsOpen Ω := by
    rw [show Ω = (fun z : ℂ => Complex.sin ((Real.pi : ℂ) * z / 2)) ⁻¹' {(0 : ℂ)}ᶜ by
      ext z; simp only [Ω, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff,
        Set.mem_singleton_iff, Complex.sin_eq_zero_iff, not_exists]
      exact ⟨fun h k hk => h k (mul_left_cancel₀ (a := (Real.pi : ℂ))
        (by exact_mod_cast Real.pi_ne_zero) (by linear_combination 2 * hk)),
        fun h k hk => h k (by rw [hk]; ring)⟩]
    exact isClosed_singleton.isOpen_compl.preimage
      (Complex.continuous_sin.comp ((continuous_const.mul continuous_id).div_const 2))
  have hΩ_pre : IsPreconnected Ω := by
    rw [show Ω = (Set.range (fun k : ℤ => 2 * (k : ℂ)))ᶜ by ext z; simp [Ω, eq_comm]]
    exact ((Set.countable_range _).isConnected_compl_of_one_lt_rank (by
      rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num)).isPreconnected
  have h1_mem : (1 : ℂ) ∈ Ω := fun k hk => by
    have hre := congrArg Complex.re hk
    simp only [Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.intCast_re,
      Complex.im_ofNat, Complex.intCast_im, mul_zero, sub_zero] at hre
    have hint : (1 : ℤ) = 2 * k := by
      exact_mod_cast (by push_cast; linarith : ((1 : ℤ) : ℝ) = ((2 * k : ℤ) : ℝ))
    omega
  have hind : ∀ k : ℕ, ∀ t : Fin n → ℂ,
      (∀ i, ∀ j : ℤ, t i ≠ 2 * (j : ℂ)) →
      (∀ i : Fin n, k ≤ i.1 → -2 < (t i).re) →
      complexBilinFourierDist n (twistedQuadDist (Matrix.diagonal a) t) h =
        ∫ y : Vec n, twistedKernelRepDiag a t y * h y := by
    intro k
    induction k with
    | zero =>
      intro t ht hpos
      have ht_re : ∀ i, -2 < (t i).re := fun i => hpos i (Nat.zero_le i.1)
      rw [twistedQuadDist_diagonal_eq_diagPos a t ht_re,
        (propB8_fourier_diag_pos ha ht_re ht).apply_eq h]
    | succ k ih =>
      intro t ht hpos
      by_cases hk : k < n
      · let i₀ : Fin n := ⟨k, hk⟩
        let f₁ : ℂ → ℂ := fun z =>
          complexBilinFourierDist n (twistedQuadDist (Matrix.diagonal a) (Function.update t i₀ z)) h
        let f₂ : ℂ → ℂ := fun z =>
          ∫ y : Vec n, twistedKernelRepDiag a (Function.update t i₀ z) y * h y
        have hf₁ : AnalyticOnNhd ℂ f₁ Ω :=
          (differentiableOn_fourier_twistedQuadDist_update a t i₀ h).analyticOnNhd hΩ_open
        have hf₂ : AnalyticOnNhd ℂ f₂ Ω :=
          (differentiableOn_integral_twistedKernelRepDiag_update ha t ht i₀ h).analyticOnNhd hΩ_open
        have hpos_open : IsOpen ({z : ℂ | 0 < z.re} ∩ Ω) :=
          (isOpen_lt continuous_const Complex.continuous_re).inter hΩ_open
        have h1_pos : (1 : ℂ) ∈ {z : ℂ | 0 < z.re} ∩ Ω := ⟨by simp, h1_mem⟩
        have hev : f₁ =ᶠ[𝓝 (1 : ℂ)] f₂ := by
          refine Filter.eventually_of_mem (hpos_open.mem_nhds h1_pos) fun z hz => ?_
          have hz_re : 0 < z.re := hz.1
          have htz : ∀ i, ∀ j : ℤ, Function.update t i₀ z i ≠ 2 * (j : ℂ) := fun i j hij => by
            by_cases hi : i = i₀
            · subst hi; rw [Function.update_self] at hij; exact hz.2 j hij
            · rw [Function.update_of_ne hi] at hij; exact ht i j hij
          have htz_re : ∀ i : Fin n, k ≤ i.1 → -2 < (Function.update t i₀ z i).re := fun i hi => by
            by_cases hii₀ : i = i₀
            · subst hii₀; rw [Function.update_self]; linarith
            · rw [Function.update_of_ne hii₀]
              have hne : i.1 ≠ k := fun heq => hii₀ (Fin.ext heq)
              exact hpos i (by omega)
          exact ih (Function.update t i₀ z) htz htz_re
        have heq := hf₁.eqOn_of_preconnected_of_eventuallyEq hf₂ hΩ_pre h1_mem hev
        have hti₀ : t i₀ ∈ Ω := ht i₀
        simpa [f₁, f₂, Function.update_eq_self] using heq hti₀
      · exact ih t ht fun i hi => absurd hi (by omega)
  exact hind n s hs fun i hi => absurd hi (by omega)

/-- Proposition B.8 for invertible diagonal `A = Matrix.diagonal a` across all
`s : Fin n → ℂ` with `∀ i, s i ∉ 2ℤ` (including `Re s_i ≤ -2`): distributional integral
evaluation `HasDistIntegral (twistedQuadDist (Matrix.diagonal a) s) (twistedKernelDiag a s)`. -/
theorem hasDistIntegral_twistedQuadDist_diag {n : ℕ} {a s : Fin n → ℂ} (ha : ∀ i, a i ≠ 0)
    (hs : ∀ i, ∀ k : ℤ, s i ≠ 2 * (k : ℂ)) :
    HasDistIntegral (twistedQuadDist (Matrix.diagonal a) s) (twistedKernelDiag a s) :=
  (hasDistIntegral_iff_complexBilin _ _).mpr
    ⟨twistedKernelRepDiag a s, propB8_fourier_diag ha hs,
      (propB8_smooth_y_diag ha hs).continuous.continuousAt, (twistedKernelDiag_def a s).symm⟩

/-- Non-vacuity witness for full diagonal Proposition B.8 in the negative half-plane `Re s_i < -2`
at `n = 2`, `a = (1, 1)`, `s = (-3, -3)`. -/
theorem propB8_diag_nonvacuous_witness_neg_re :
    (∀ _ : Fin 2, (1 : ℂ) ≠ 0) ∧
      (∀ _ : Fin 2, ∀ k : ℤ, (-3 : ℂ) ≠ 2 * (k : ℂ)) ∧
      (∀ _ : Fin 2, ((-3 : ℂ)).re < -2) ∧
      IsRepresentedBy
        (complexBilinFourierDist 2
          (twistedQuadDist (Matrix.diagonal (fun _ : Fin 2 => (1 : ℂ))) (fun _ => -3)))
        (twistedKernelRepDiag (fun _ : Fin 2 => (1 : ℂ)) (fun _ => -3)) ∧
      HasDistIntegral
        (twistedQuadDist (Matrix.diagonal (fun _ : Fin 2 => (1 : ℂ))) (fun _ => -3))
        (twistedKernelDiag (fun _ : Fin 2 => (1 : ℂ)) (fun _ => -3)) := by
  have ha : (1 : ℂ) ≠ 0 := one_ne_zero
  have hs : ∀ k : ℤ, (-3 : ℂ) ≠ 2 * (k : ℂ) := fun k hk => by
    have hre := congrArg Complex.re hk
    simp only [Complex.neg_re, Complex.re_ofNat, Complex.mul_re, Complex.intCast_re,
      Complex.im_ofNat, Complex.intCast_im, mul_zero, sub_zero] at hre
    have hint : (-3 : ℤ) = 2 * k := by
      exact_mod_cast (by push_cast; linarith : ((-3 : ℤ) : ℝ) = ((2 * k : ℤ) : ℝ))
    omega
  have hs_re : ((-3 : ℂ)).re < -2 := by norm_num
  exact ⟨fun _ => ha, fun _ => hs, fun _ => hs_re,
    propB8_fourier_diag (fun _ => ha) (fun _ => hs),
    hasDistIntegral_twistedQuadDist_diag (fun _ => ha) (fun _ => hs)⟩

end FullDiagonalPropB8

/-! ### Part 2: Joint-Hypothesis Non-Vacuity Witness for Pointwise Prop. B.9 & Cor. B.10 -/

section PointwisePropB9CorB10Witness

/-- `Matrix.diagonal` as a continuous `ℝ`-linear map
`(Fin n → ℂ) →L[ℝ] Matrix (Fin n) (Fin n) ℂ`. -/
noncomputable def diagonalCLM (n : ℕ) :
    (Fin n → ℂ) →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := Matrix.diagonal
       map_add' := fun x y => by ext i j; by_cases hij : i = j <;> simp [hij]
       map_smul' := fun r x => by
         ext i j
         by_cases hij : i = j <;> simp [hij, Complex.real_smul] } :
      (Fin n → ℂ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)

@[simp]
theorem diagonalCLM_apply {n : ℕ} (q : Fin n → ℂ) :
    diagonalCLM n q = Matrix.diagonal q := by rfl

private lemma one_ne_two_mul_int : ∀ k : ℤ, (1 : ℂ) ≠ 2 * (k : ℂ) := fun k hk => by
  have hre := congrArg Complex.re hk
  simp only [Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.intCast_re,
    Complex.im_ofNat, Complex.intCast_im, mul_zero, sub_zero] at hre
  have hint : (1 : ℤ) = 2 * k := by
    exact_mod_cast (by push_cast; linarith : ((1 : ℤ) : ℝ) = ((2 * k : ℤ) : ℝ))
  omega

private lemma continuous_fderiv_twistedKernelRep1D_one :
    Continuous (fun y₀ : ℂ =>
      fderiv ℝ (fun z : ℂ => twistedKernelRep1D z 1 y₀) 1 1) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  let R : ℝ := ‖y₀‖ + 1
  have hR : 0 < R := by positivity
  let S : Set ℂ := Metric.ball (0 : ℂ) R
  obtain ⟨C₂, N₂, hC₂0, hC₂⟩ :=
    propB8_iteratedFDeriv_a_polyGrowth_1D one_ne_zero one_ne_two_mul_int 2
  let M : ℝ := C₂ * (1 + R) ^ N₂
  have hM0 : 0 ≤ M := by positivity
  let t : ℕ → ℝ := fun n => ((n : ℝ) + 3)⁻¹
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n => by positivity
  have ht_lt : ∀ n : ℕ, t n < 1 / 2 := fun n => by
    dsimp [t]; rw [inv_lt_comm₀ (by positivity) (by norm_num)]; linarith
  have ht_tend : Tendsto t atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let F_seq : ℕ → ℂ → ℂ := fun n w =>
    ((t n : ℂ)⁻¹) * (twistedKernelRep1D (1 + (t n : ℂ)) 1 w - twistedKernelRep1D 1 1 w)
  have hF_cont : ∀ n : ℕ, ContinuousOn (F_seq n) S := fun n => by
    have hne : (1 + (t n : ℂ)) ≠ 0 := fun h0 => by
      have hre := congrArg Complex.re h0; simp at hre; linarith [ht_pos n]
    exact (continuous_const.mul
      ((propB8_smooth_y_1D hne one_ne_two_mul_int).continuous.sub
        (propB8_smooth_y_1D one_ne_zero one_ne_two_mul_int).continuous)).continuousOn
  have hunif : TendstoUniformlyOn F_seq
      (fun w => fderiv ℝ (fun z : ℂ => twistedKernelRep1D z 1 w) 1 1) atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (ht_tend.const_mul M) ε hε
    refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn w hw => ?_⟩
    have hwR : ‖w‖ < R := by simpa [S, Metric.mem_ball, dist_zero_right] using hw
    let G : ℂ → ℂ := fun z => twistedKernelRep1D z 1 w
    have hG_cd : ∀ u ∈ Set.Icc (0 : ℝ) (t n), ContDiffAt ℝ ∞ G (1 + (u : ℂ)) := fun u hu => by
      have hne : (1 + (u : ℂ)) ≠ 0 := fun h0 => by
        have hre := congrArg Complex.re h0; simp at hre; linarith [hu.1]
      exact propB8_smooth_a_1D hne one_ne_two_mul_int w
    let g : ℝ → ℂ := fun u => G (1 + (u : ℂ))
    let g' : ℝ → ℂ := fun u => fderiv ℝ G (1 + (u : ℂ)) 1
    have hg_deriv : ∀ u ∈ Set.Icc (0 : ℝ) (t n), HasDerivAt g (g' u) u := fun u hu => by
      have hl : HasDerivAt (fun x : ℝ => 1 + (x : ℂ)) (1 : ℂ) u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_add 1
      exact ((hG_cd u hu).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u hl
    have hg'_deriv : ∀ u ∈ Set.Icc (0 : ℝ) (t n),
        HasDerivAt g' (iteratedFDeriv ℝ 2 G (1 + (u : ℂ)) (fun _ => 1)) u := fun u hu => by
      have hfd1 : DifferentiableAt ℝ (fun z : ℂ => fderiv ℝ G z) (1 + (u : ℂ)) :=
        ((hG_cd u hu).fderiv_right (m := (1 : ℕ∞)) (by simp)).differentiableAt (by simp)
      have hfd_ev : DifferentiableAt ℝ (fun z : ℂ => fderiv ℝ G z 1) (1 + (u : ℂ)) :=
        hfd1.clm_apply (differentiableAt_const 1)
      have hl : HasDerivAt (fun x : ℝ => 1 + (x : ℂ)) (1 : ℂ) u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_add 1
      have hcomp := hfd_ev.hasFDerivAt.comp_hasDerivAt u hl
      have hiter : iteratedFDeriv ℝ 2 G (1 + (u : ℂ)) (fun _ => 1) =
          fderiv ℝ (fun z => iteratedFDeriv ℝ 1 G z (Fin.tail (fun _ : Fin 2 => (1 : ℂ))))
            (1 + (u : ℂ)) 1 :=
        ((hG_cd u hu).differentiableAt_iteratedFDeriv (m := 1)
          (by simp)).iteratedFDeriv_succ_apply_left' (m := fun _ : Fin 2 => (1 : ℂ))
      have hfn : (fun z => iteratedFDeriv ℝ 1 G z (Fin.tail (fun _ : Fin 2 => (1 : ℂ)))) =
          fun z : ℂ => fderiv ℝ G z 1 :=
        funext fun z => by rw [iteratedFDeriv_one_apply]; rfl
      rw [hfn] at hiter
      rw [hiter]
      exact hcomp
    have hg'_bd : ∀ u ∈ Set.Icc (0 : ℝ) (t n), ‖g' u - g' 0‖ ≤ M * t n := fun u hu => by
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
        (fun x hx => (hg'_deriv x (Set.Icc_subset_Icc_right hu.2 hx)).differentiableAt)
        (fun x hx => by
          rw [(hg'_deriv x (Set.Icc_subset_Icc_right hu.2 hx)).deriv]
          have hx_ball : (1 + (x : ℂ)) ∈ Metric.ball (1 : ℂ) (‖(1 : ℂ)‖ / 2) := by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
              Real.norm_of_nonneg hx.1, norm_one]
            exact (hx.2.trans hu.2).trans_lt (ht_lt n)
          have hle1 : ‖iteratedFDeriv ℝ 2 G (1 + (x : ℂ)) (fun _ => 1)‖ ≤
              ‖iteratedFDeriv ℝ 2 G (1 + (x : ℂ))‖ := by
            simpa using ContinuousMultilinearMap.le_opNorm
              (iteratedFDeriv ℝ 2 G (1 + (x : ℂ))) (fun _ => 1)
          have hle2 := hC₂ (1 + (x : ℂ)) hx_ball 2 le_rfl w
          have hle3 : C₂ * (1 + ‖w‖) ^ N₂ ≤ M :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
              (add_le_add_right hwR.le 1) N₂) hC₂0
          exact hle1.trans (hle2.trans hle3))
        (convex_Icc 0 u) ⟨le_rfl, hu.1⟩ ⟨hu.1, le_rfl⟩
      simp only [sub_zero, Real.norm_of_nonneg hu.1] at hmv
      exact hmv.trans (mul_le_mul_of_nonneg_left hu.2 hM0)
    have hsub_deriv : ∀ u ∈ Set.Icc (0 : ℝ) (t n),
        HasDerivAt (fun x : ℝ => g x - (x : ℂ) * g' 0) (g' u - g' 0) u := fun u hu => by
      have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) * g' 0) (g' 0) u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const (g' 0)
      exact (hg_deriv u hu).sub hlin
    have hmv2 := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (f := fun u : ℝ => g u - (u : ℂ) * g' 0)
      (fun u hu => (hsub_deriv u hu).differentiableAt)
      (fun u hu => by rw [(hsub_deriv u hu).deriv]; exact hg'_bd u hu)
      (convex_Icc 0 (t n)) ⟨le_rfl, (ht_pos n).le⟩ ⟨(ht_pos n).le, le_rfl⟩
    simp only [Complex.ofReal_zero, zero_mul, sub_zero, Real.norm_of_nonneg (ht_pos n).le] at hmv2
    have hdist_eq : dist ((fderiv ℝ (fun z : ℂ => twistedKernelRep1D z 1 w) 1) 1) (F_seq n w) =
        (t n)⁻¹ * ‖(g (t n) - (t n : ℂ) * g' 0) - g 0‖ := by
      rw [dist_comm, dist_eq_norm]
      have hne : (t n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ht_pos n).ne'
      have heq : F_seq n w - (fderiv ℝ (fun z : ℂ => twistedKernelRep1D z 1 w) 1) 1 =
          ((t n : ℂ)⁻¹) * ((g (t n) - (t n : ℂ) * g' 0) - g 0) := by
        dsimp only [F_seq, g, G, g']
        simp only [Complex.ofReal_zero, add_zero]
        field_simp [hne]; ring
      rw [heq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (ht_pos n).le]
    rw [hdist_eq]
    have hle_m : (t n)⁻¹ * ‖(g (t n) - (t n : ℂ) * g' 0) - g 0‖ ≤ M * t n := by
      calc (t n)⁻¹ * ‖(g (t n) - (t n : ℂ) * g' 0) - g 0‖
          ≤ (t n)⁻¹ * (M * t n * t n) :=
            mul_le_mul_of_nonneg_left hmv2 (inv_nonneg.mpr (ht_pos n).le)
        _ = M * t n := by field_simp [(ht_pos n).ne']
    have hlt_eps : M * t n < ε := by
      have h1 := hN₀ n hn
      rw [Real.dist_eq, mul_zero, sub_zero, abs_of_nonneg (mul_nonneg hM0 (ht_pos n).le)] at h1
      exact h1
    exact hle_m.trans_lt hlt_eps
  have hcont_on : ContinuousOn
      (fun w => fderiv ℝ (fun z : ℂ => twistedKernelRep1D z 1 w) 1 1) S :=
    hunif.continuousOn (Filter.Eventually.of_forall hF_cont).frequently
  have hy₀S : y₀ ∈ S := by rw [Metric.mem_ball, dist_zero_right]; dsimp [R]; linarith
  exact hcont_on.continuousAt (Metric.isOpen_ball.mem_nhds hy₀S)

/-- Unconditional non-degenerate `n = 2` joint-hypothesis witness for pointwise Proposition B.9
(`prop_diffOpOnFourier_param_rep_fderiv`) and Corollary B.10 (`cor_diff_distIntegral_param_fderiv`):
all hypotheses (`hA`, `hU`, `hrep`, `hdiff`, `hmeas`, `hbound`, `hcont0`) hold simultaneously on the
diagonal family `A = Matrix.diagonal`, `p = (1, 1)`, `v = (1, 0)`, `s = (1, 1)`,
`g q = twistedKernelRepDiag q s`, `U = Metric.ball p (1 / 2)`, yielding both the Fourier
representation and distributional integral identity. -/
theorem prop_diffOpOnFourier_cor_B10_nonvacuous_witness_n2 :
    let p : Fin 2 → ℂ := fun _ => 1
    let v : Fin 2 → ℂ := Pi.single 0 1
    let s : Fin 2 → ℂ := fun _ => 1
    let g : (Fin 2 → ℂ) → EuclideanSpace ℂ (Fin 2) → ℂ := fun q => twistedKernelRepDiag q s
    let U : Set (Fin 2 → ℂ) := Metric.ball p (1 / 2)
    IsOpen U ∧
      (∀ q ∈ U, ∀ i : Fin 2, q i ≠ 0) ∧
      v ≠ 0 ∧
      HasFDerivAt (Matrix.diagonal : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ)
        (diagonalCLM 2) p ∧
      U ∈ 𝓝 p ∧
      (∀ q ∈ U, IsRepresentedBy (complexBilinFourierDist 2 (twistedQuadDist (Matrix.diagonal q) s))
        (g q)) ∧
      (∀ y : EuclideanSpace ℂ (Fin 2), ∀ q ∈ U, DifferentiableAt ℝ (fun q' => g q' y) q) ∧
      AEStronglyMeasurable (fun y => fderiv ℝ (fun q' => g q' y) p v) volume ∧
      (∃ C : ℝ, ∃ k : ℕ, ∀ y : EuclideanSpace ℂ (Fin 2), ∀ q ∈ U,
        ‖fderiv ℝ (fun q' => g q' y) q v‖ ≤ C * (1 + ‖y‖ ^ 2) ^ k) ∧
      ContinuousAt (fun y => fderiv ℝ (fun q' => g q' y) p v) 0 ∧
      IsRepresentedBy (complexBilinFourierDist 2
          (polyMulDist (quadExpEDerivFactor (Matrix.diagonal v))
            (twistedQuadDist (Matrix.diagonal p) s)))
        (fun y => fderiv ℝ (fun q' => g q' y) p v) ∧
      HasDistIntegral (polyMulDist (quadExpEDerivFactor (Matrix.diagonal v))
          (twistedQuadDist (Matrix.diagonal p) s))
        (fderiv ℝ (fun q' => g q' 0) p v) ∧
      distIntegral (polyMulDist (quadExpEDerivFactor (Matrix.diagonal v))
          (twistedQuadDist (Matrix.diagonal p) s)) =
        fderiv ℝ (fun q' => g q' 0) p v := by
  intro p v s g U
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hU : U ∈ 𝓝 p := Metric.ball_mem_nhds p (by norm_num)
  have hv_ne : v ≠ 0 := by
    intro h0
    have h00 := congrFun h0 0
    simp [v] at h00
  have hq_ball : ∀ q ∈ U, ∀ i : Fin 2, q i ∈ Metric.ball (1 : ℂ) (1 / 2) := fun q hq i => by
    rw [Metric.mem_ball, dist_eq_norm] at hq ⊢
    exact (norm_le_pi_norm (q - p) i).trans_lt hq
  have hq_ne : ∀ q ∈ U, ∀ i : Fin 2, q i ≠ 0 := fun q hq i h0 => by
    have hb := hq_ball q hq i
    rw [Metric.mem_ball, dist_eq_norm, h0, zero_sub, norm_neg, norm_one] at hb
    linarith
  have hs : ∀ _ : Fin 2, ∀ k : ℤ, (1 : ℂ) ≠ 2 * (k : ℂ) := fun _ => one_ne_two_mul_int
  have hA : HasFDerivAt (Matrix.diagonal : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ)
      (diagonalCLM 2) p :=
    (diagonalCLM 2).hasFDerivAt
  have hrep : ∀ q ∈ U,
      IsRepresentedBy (complexBilinFourierDist 2 (twistedQuadDist (Matrix.diagonal q) s)) (g q) :=
    fun q hq => propB8_fourier_diag (hq_ne q hq) hs
  have hdiff : ∀ y : EuclideanSpace ℂ (Fin 2), ∀ q ∈ U, DifferentiableAt ℝ (fun q' => g q' y) q :=
    fun y q hq => (propB8_smooth_a_diag (hq_ne q hq) hs y).differentiableAt (by simp)
  have hfderiv_eq : ∀ q ∈ U, ∀ y : EuclideanSpace ℂ (Fin 2),
      fderiv ℝ (fun q' => g q' y) q v =
        fderiv ℝ (fun z : ℂ => twistedKernelRep1D z 1 (y 0)) (q 0) 1 *
          twistedKernelRep1D (q 1) 1 (y 1) := by
    intro q hq y
    let f₀ : (Fin 2 → ℂ) → ℂ := fun q' => twistedKernelRep1D (q' 0) 1 (y 0)
    let f₁ : (Fin 2 → ℂ) → ℂ := fun q' => twistedKernelRep1D (q' 1) 1 (y 1)
    have hg_eq : (fun q' : Fin 2 → ℂ => g q' y) = f₀ * f₁ :=
      funext fun q' => by simp [f₀, f₁, g, s, twistedKernelRepDiag_def, Fin.prod_univ_two]
    have hd0 : DifferentiableAt ℝ (fun z : ℂ => twistedKernelRep1D z 1 (y 0)) (q 0) :=
      (propB8_smooth_a_1D (hq_ne q hq 0) one_ne_two_mul_int (y 0)).differentiableAt (by simp)
    have hd1 : DifferentiableAt ℝ (fun z : ℂ => twistedKernelRep1D z 1 (y 1)) (q 1) :=
      (propB8_smooth_a_1D (hq_ne q hq 1) one_ne_two_mul_int (y 1)).differentiableAt (by simp)
    have hc0 : HasFDerivAt f₀
        ((fderiv ℝ (fun z : ℂ => twistedKernelRep1D z 1 (y 0)) (q 0)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) 0)) q :=
      HasFDerivAt.comp (g := fun z : ℂ => twistedKernelRep1D z 1 (y 0)) q hd0.hasFDerivAt
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) 0).hasFDerivAt
    have hc1 : HasFDerivAt f₁
        ((fderiv ℝ (fun z : ℂ => twistedKernelRep1D z 1 (y 1)) (q 1)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) 1)) q :=
      HasFDerivAt.comp (g := fun z : ℂ => twistedKernelRep1D z 1 (y 1)) q hd1.hasFDerivAt
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) 1).hasFDerivAt
    rw [hg_eq, (hc0.mul hc1).fderiv]
    simp [f₀, f₁, v]
    ring
  have hpU : p ∈ U := Metric.mem_ball_self (by norm_num)
  have hcont : Continuous (fun y : EuclideanSpace ℂ (Fin 2) => fderiv ℝ (fun q' => g q' y) p v)
    := by
    have heq : (fun y : EuclideanSpace ℂ (Fin 2) => fderiv ℝ (fun q' => g q' y) p v) =
        fun y => fderiv ℝ (fun z : ℂ => twistedKernelRep1D z 1 (y 0)) 1 1 *
          twistedKernelRep1D 1 1 (y 1) :=
      funext fun y => by simpa [p] using hfderiv_eq p hpU y
    rw [heq]
    exact (continuous_fderiv_twistedKernelRep1D_one.comp (EuclideanSpace.proj 0).continuous).mul
      ((propB8_smooth_y_1D one_ne_zero one_ne_two_mul_int).continuous.comp
        (EuclideanSpace.proj 1).continuous)
  have hmeas : AEStronglyMeasurable (fun y => fderiv ℝ (fun q' => g q' y) p v) volume :=
    hcont.aestronglyMeasurable
  have hcont0 : ContinuousAt (fun y => fderiv ℝ (fun q' => g q' y) p v) 0 :=
    hcont.continuousAt
  have hbound : ∃ C : ℝ, ∃ k : ℕ, ∀ y : EuclideanSpace ℂ (Fin 2), ∀ q ∈ U,
      ‖fderiv ℝ (fun q' => g q' y) q v‖ ≤ C * (1 + ‖y‖ ^ 2) ^ k := by
    obtain ⟨C₁, N₁, hC₁0, hC₁⟩ :=
      propB8_iteratedFDeriv_a_polyGrowth_1D one_ne_zero one_ne_two_mul_int 1
    refine ⟨C₁ * C₁ * 2 ^ (2 * N₁), 2 * N₁, fun y q hq => ?_⟩
    rw [hfderiv_eq q hq y, norm_mul]
    have hq0 : q 0 ∈ Metric.ball (1 : ℂ) (‖(1 : ℂ)‖ / 2) := by
      simpa [norm_one] using hq_ball q hq 0
    have hq1 : q 1 ∈ Metric.ball (1 : ℂ) (‖(1 : ℂ)‖ / 2) := by
      simpa [norm_one] using hq_ball q hq 1
    have hbd0 : ‖fderiv ℝ (fun z : ℂ => twistedKernelRep1D z 1 (y 0)) (q 0) 1‖ ≤
        C₁ * (1 + ‖y 0‖) ^ N₁ := by
      have h1 : ‖fderiv ℝ (fun z : ℂ => twistedKernelRep1D z 1 (y 0)) (q 0) 1‖ ≤
          ‖iteratedFDeriv ℝ 1 (fun z : ℂ => twistedKernelRep1D z 1 (y 0)) (q 0)‖ := by
        simpa [iteratedFDeriv_one_apply] using ContinuousMultilinearMap.le_opNorm
          (iteratedFDeriv ℝ 1 (fun z : ℂ => twistedKernelRep1D z 1 (y 0)) (q 0)) (fun _ => 1)
      exact h1.trans (hC₁ (q 0) hq0 1 le_rfl (y 0))
    have hbd1 : ‖twistedKernelRep1D (q 1) 1 (y 1)‖ ≤ C₁ * (1 + ‖y 1‖) ^ N₁ := by
      simpa [norm_iteratedFDeriv_zero] using hC₁ (q 1) hq1 0 (Nat.zero_le 1) (y 1)
    have hy0 : 1 + ‖y 0‖ ≤ 1 + ‖y‖ := add_le_add_right (PiLp.norm_apply_le y 0) 1
    have hy1 : 1 + ‖y 1‖ ≤ 1 + ‖y‖ := add_le_add_right (PiLp.norm_apply_le y 1) 1
    have hpow2 : (1 + ‖y‖) ^ (2 * N₁) ≤ 2 ^ (2 * N₁) * (1 + ‖y‖ ^ 2) ^ (2 * N₁) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (‖y‖ - 1)]) (2 * N₁)
    calc ‖fderiv ℝ (fun z : ℂ => twistedKernelRep1D z 1 (y 0)) (q 0) 1‖ *
          ‖twistedKernelRep1D (q 1) 1 (y 1)‖
        ≤ (C₁ * (1 + ‖y 0‖) ^ N₁) * (C₁ * (1 + ‖y 1‖) ^ N₁) :=
          mul_le_mul hbd0 hbd1 (norm_nonneg _) (by positivity)
      _ ≤ (C₁ * (1 + ‖y‖) ^ N₁) * (C₁ * (1 + ‖y‖) ^ N₁) := by gcongr
      _ = C₁ * C₁ * (1 + ‖y‖) ^ (2 * N₁) := by rw [two_mul, pow_add]; ring
      _ ≤ C₁ * C₁ * (2 ^ (2 * N₁) * (1 + ‖y‖ ^ 2) ^ (2 * N₁)) := by gcongr
      _ = C₁ * C₁ * 2 ^ (2 * N₁) * (1 + ‖y‖ ^ 2) ^ (2 * N₁) := by ring
  have hrep_fderiv := prop_diffOpOnFourier_param_rep_fderiv hA v s hU hrep hdiff hmeas hbound
  have hcor_B10 := cor_diff_distIntegral_param_fderiv hA v s hU hrep hdiff hmeas hbound hcont0
  simp only [diagonalCLM_apply] at hrep_fderiv hcor_B10
  exact ⟨hU_open, hq_ne, hv_ne, hA, hU, hrep, hdiff, hmeas, hbound, hcont0,
    hrep_fderiv, hcor_B10.1, hcor_B10.2⟩

end PointwisePropB9CorB10Witness

end Papers.arxiv_2212_06932
