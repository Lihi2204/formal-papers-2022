module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, "Error Guarantees for Least
   Squares Approximation with Noisy Samples in Domain Adaptation", arXiv:2204.04436,
   https://arxiv.org/abs/2204.04436. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2204_04436.PolynomialUnitInterval
public import Papers.arxiv_2204_04436.SplineAndBesovUnitInterval
public import Papers.arxiv_2204_04436.WeightedLeastSquaresNoise
public import TauCeti.Analysis.InnerProductSpace.L2.Pi
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Remark 3.3, Remark 4.6, and Mixed Sobolev Spaces on `(0, 1)^d`

This module formalizes Remark 3.3 (`\ref{r:L2wo}`), Remark 4.6 (Chebyshev and
Legendre–Chebyshev sampling), and the mixed Sobolev Hilbert spaces `H¹_mix((0, 1)^d)` and
`H²_mix((0, 1)^d)` from Felix Bartel, *Error Guarantees for Least Squares Approximation with
Noisy Samples in Domain Adaptation* (`arXiv:2204.04436v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_04436.remark33_oversampling_step`,
  `Papers.arxiv_2204_04436.remark33_in_subspace`,
  `Papers.arxiv_2204_04436.remark33_tendsto_zero_of_ratio_bounded`: Remark 3.3
  (`\ref{r:L2wo}`, `\eqref{eq:L2Linfty}`).
* `Papers.arxiv_2204_04436.chebConstDensity`, `Papers.arxiv_2204_04436.chebProbMeasure`,
  `Papers.arxiv_2204_04436.chebProbOrthonormal`,
  `Papers.arxiv_2204_04436.remark46_legendre_chebSampling`: Remark 4.6 Chebyshev and
  Legendre–Chebyshev sampling.
* `Papers.arxiv_2204_04436.unitOpenCube`, `Papers.arxiv_2204_04436.unitCubeMeasure`:
  open unit cube `(0, 1)^d` and product Lebesgue measure.
* `Papers.arxiv_2204_04436.SobolevH1MixUnit`, `Papers.arxiv_2204_04436.sobolevH1MixGramOp`,
  `Papers.arxiv_2204_04436.SobolevH2MixUnit`, `Papers.arxiv_2204_04436.sobolevH2MixGramOp`:
  weak mixed-derivative Hilbert spaces `H¹_mix((0, 1)^d)` and `H²_mix((0, 1)^d)` and their
  self-adjoint Gram operators `W = Id* ∘ Id`.

## Source correspondence

* `paper_expand.tex`: Remark `\ref{r:L2wo}` (lines 548–564),
  Remark 4.6 (lines 847–859), and Subsection 4.4 mixed Sobolev space definitions
  (lines 961–973).

## Formalization Notes

* Line 559 (Remark `\ref{r:L2wo}`): `e(f, V_m, L₂)_{L_∞} ≤ √(N(V_m)) e(f, V_m, L₂)_{L₂}` holds
  for `g ∈ V_m` (`eLpNorm_evalSpan_top_le`) rather than arbitrary `f ∉ V_m`.
-/

public section

namespace Papers.arxiv_2204_04436

open MeasureTheory Set Filter Topology
open scoped Distributions ENNReal InnerProductSpace Real

local instance instFactOneLeTwoENNRealCube : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

local instance instIsProbabilityMeasureUnitIntervalCube :
    IsProbabilityMeasure unitIntervalMeasure := by
  refine ⟨?_⟩
  rw [unitIntervalMeasure_def, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
    ENNReal.ofReal_one]

/-! ### Section 1: Remark 3.3 (`\ref{r:L2wo}`, `\eqref{eq:L2Linfty}`) -/

section Remark33

/-- Algebraic oversampling step of Remark 3.3 (`\ref{r:L2wo}`): whenever
`10 * R * (log m + t) ≤ n` with `1 ≤ m`, `0 < R`, `0 ≤ t`, `0 ≤ N`, `0 ≤ e₂`, and
`e_inf ≤ √N * e₂`, we have `√(t / n) * e_inf ≤ √(t / (10 * (log m + t)) * N / R) * e₂`. -/
theorem remark33_oversampling_step {m n : ℕ} {R t N e₂ e_inf : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (ht : 0 ≤ t) (hN : 0 ≤ N) (he2 : 0 ≤ e₂)
    (hle : 10 * R * (Real.log m + t) ≤ n) (hinf : e_inf ≤ Real.sqrt N * e₂) :
    Real.sqrt (t / (n : ℝ)) * e_inf ≤
      Real.sqrt (t / (10 * (Real.log m + t)) * N / R) * e₂ := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  have hlog : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  have hden : 0 < Real.log m + t := by linarith
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hle
  have hratio : t / (n : ℝ) * N ≤ t / (10 * (Real.log m + t)) * N / R := by
    calc t / (n : ℝ) * N
        ≤ t / (10 * R * (Real.log m + t)) * N := by gcongr
      _ = t / (10 * (Real.log m + t)) * N / R := by field_simp [hR.ne', hden.ne']
  calc Real.sqrt (t / (n : ℝ)) * e_inf
      ≤ Real.sqrt (t / (n : ℝ)) * (Real.sqrt N * e₂) :=
        mul_le_mul_of_nonneg_left hinf (Real.sqrt_nonneg _)
    _ = (Real.sqrt (t / (n : ℝ)) * Real.sqrt N) * e₂ := by ring
    _ = Real.sqrt (t / (n : ℝ) * N) * e₂ := by
        rw [Real.sqrt_mul (div_nonneg ht (Nat.cast_nonneg n))]
    _ ≤ Real.sqrt (t / (10 * (Real.log m + t)) * N / R) * e₂ :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hratio) he2

/-- Specialization of Remark 3.3 to `f ∈ V_m`: if `f =ᵐ evalSpan η c`, then both `bestL2Error`
and `bestL2LInfError` vanish, while `L_∞` norm on `V_m` is controlled via `eLpNorm_evalSpan_top_le`.
-/
theorem remark33_in_subspace {m : ℕ} {D 𝕜 : Type*} [MeasurableSpace D] {μ : Measure D}
    [RCLike 𝕜] (η : Fin m → D → 𝕜) {ηLp : Fin m → Lp 𝕜 2 μ} (hη : Orthonormal 𝕜 ηLp)
    (hae : ∀ k, (ηLp k : D → 𝕜) =ᵐ[μ] η k) (hbdd : BddAbove (Set.range (christoffel η)))
    (hm : ∀ k, AEStronglyMeasurable (η k) μ) (c : Fin m → 𝕜) {f : D → 𝕜} {fLp : Lp 𝕜 2 μ}
    (hf_ae : (fLp : D → 𝕜) =ᵐ[μ] f) (hf_span : f =ᵐ[μ] evalSpan η c) :
    bestL2Error ηLp fLp = 0 ∧ bestL2LInfError η ηLp f fLp = 0 ∧
      (eLpNorm (evalSpan η c) ∞ μ).toReal ≤
        Real.sqrt (christoffelSup η) * ‖∑ k : Fin m, c k • ηLp k‖ := by
  have hfLp_eq : fLp = ∑ k : Fin m, c k • ηLp k := by
    apply Lp.ext
    exact hf_ae.trans (hf_span.trans (sum_smul_lp_coeFn_ae η ηLp hae c).symm)
  have hmem : fLp ∈ Submodule.span 𝕜 (Set.range ηLp) := by
    rw [hfLp_eq]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hb2 : bestL2Error ηLp fLp = 0 := by
    rw [bestL2Error_apply, bestL2Approx_eq_self_of_mem hη hmem, sub_self, norm_zero]
  have hproj : (fun x ↦ f x - evalSpan η (bestL2Coeffs ηLp fLp) x) =ᵐ[μ] 0 := by
    have h1 := bestL2Approx_coeFn_ae η ηLp hae fLp
    rw [bestL2Approx_eq_self_of_mem hη hmem] at h1
    filter_upwards [hf_ae, h1] with x hfx hpx
    simp [← hfx, hpx]
  have hinf : bestL2LInfError η ηLp f fLp = 0 := by
    rw [bestL2LInfError_def, eLpNorm_congr_ae hproj, eLpNorm_zero, ENNReal.toReal_zero]
  exact ⟨hb2, hinf, eLpNorm_evalSpan_top_le η hη hbdd hm c⟩

/-- Asymptotic vanishing of the Remark 3.3 discretization factor as `n → ∞` (for fixed `t, N, e₂`)
and as `m → ∞` with `N / R ≤ C` bounded. -/
theorem remark33_tendsto_zero_of_ratio_bounded {t C : ℝ} (ht : 0 ≤ t) :
    (∀ N e₂ : ℝ, Tendsto (fun n : ℕ ↦ Real.sqrt (t / (n : ℝ)) * (Real.sqrt N * e₂))
      atTop (𝓝 0)) ∧
    (∀ (m : ℕ → ℕ) (R N : ℕ → ℝ),
      Tendsto (fun k ↦ (m k : ℝ)) atTop atTop →
      (∀ k, 0 < R k) → (∀ k, 0 ≤ N k) → (∀ k, N k / R k ≤ C) →
      Tendsto (fun k ↦ Real.sqrt (t / (10 * (Real.log (m k) + t)) * N k / R k))
        atTop (𝓝 0)) := by
  refine ⟨fun N e₂ ↦ ?_, fun m R N hm hR hN hNR ↦ ?_⟩
  · have h0 : Tendsto (fun n : ℕ ↦ t / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt (t / (n : ℝ))) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.tendsto 0 |>.comp h0
    simpa [Real.sqrt_zero] using hsq.mul_const (Real.sqrt N * e₂)
  · have hlog : Tendsto (fun k ↦ 10 * (Real.log (m k) + t)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num)
        ((Real.tendsto_log_atTop.comp hm).atTop_add tendsto_const_nhds)
    have hinv : Tendsto (fun k ↦ t / (10 * (Real.log (m k) + t)) * C) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop hlog).mul_const C
    have hsqz : Tendsto (fun k ↦ t / (10 * (Real.log (m k) + t)) * N k / R k) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
      · filter_upwards [hlog.eventually_ge_atTop 1] with k hk
        exact div_nonneg (mul_nonneg (div_nonneg ht (by linarith)) (hN k)) (hR k).le
      · filter_upwards [hlog.eventually_ge_atTop 1] with k hk
        have hdiv : 0 ≤ t / (10 * (Real.log (m k) + t)) := div_nonneg ht (by linarith)
        calc t / (10 * (Real.log (m k) + t)) * N k / R k
            = t / (10 * (Real.log (m k) + t)) * (N k / R k) := by ring
          _ ≤ t / (10 * (Real.log (m k) + t)) * C := mul_le_mul_of_nonneg_left (hNR k) hdiv
    simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsqz

end Remark33

/-! ### Section 2: Remark 4.6 (Chebyshev and Legendre–Chebyshev Sampling) -/

section Remark46

/-- Constant probability density `2 / π` with respect to `shiftedChebyshevMeasure`
(which has total mass `π / 2`). -/
noncomputable def chebConstDensity (_ : ℝ) : ℝ := 2 / Real.pi

theorem chebConstDensity_def : chebConstDensity = fun _ ↦ 2 / Real.pi := by rfl

@[simp]
theorem chebConstDensity_apply (x : ℝ) : chebConstDensity x = 2 / Real.pi := by rfl

theorem integral_chebConstDensity_eq_one :
    ∫ x, chebConstDensity x ∂shiftedChebyshevMeasure = 1 := by
  rw [chebConstDensity_def, integral_const, smul_eq_mul, Measure.real_def,
    shiftedChebyshevMeasure_univ, ENNReal.toReal_ofReal (by positivity)]
  field_simp [Real.pi_ne_zero]

theorem inv_chebConstDensity (x : ℝ) : 1 / chebConstDensity x = Real.pi / 2 := by
  rw [chebConstDensity_apply, one_div_div]

theorem chebChristoffel_div_chebConstDensity_le (m : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    christoffel (fun k : Fin m ↦ fun y ↦ (shiftedChebyshevOrthonormal k.1 y : ℂ)) x /
      chebConstDensity x ≤ 2 * (m : ℝ) := by
  have hbos : ∀ (k : Fin m) (y : ℝ), y ∈ Set.Icc (0 : ℝ) 1 →
      ‖(shiftedChebyshevOrthonormal k.1 y : ℂ)‖ ^ 2 ≤ 4 / Real.pi := fun k y hy ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_shiftedChebyshevOrthonormal_le k.1 hy) 2
    rwa [div_pow, Real.sq_sqrt Real.pi_pos.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at h1
  have hsum : christoffel (fun k : Fin m ↦ fun y ↦ (shiftedChebyshevOrthonormal k.1 y : ℂ)) x ≤
      (m : ℝ) * (4 / Real.pi) := by
    rw [christoffel_apply]
    exact (Finset.sum_le_sum fun k _ ↦ hbos k x hx).trans_eq (by simp)
  rw [chebConstDensity_apply, div_le_iff₀ (by positivity)]
  calc christoffel (fun k : Fin m ↦ fun y ↦ (shiftedChebyshevOrthonormal k.1 y : ℂ)) x
      ≤ (m : ℝ) * (4 / Real.pi) := hsum
    _ = 2 * (m : ℝ) * (2 / Real.pi) := by ring

/-- Probability-normalized shifted Chebyshev measure `(2 / π) • shiftedChebyshevMeasure` on
`(0, 1)`, so that `ϱ ≡ 1` is a probability density. -/
noncomputable def chebProbMeasure : Measure ℝ :=
  (ENNReal.ofReal (2 / Real.pi)) • shiftedChebyshevMeasure

theorem chebProbMeasure_def :
    chebProbMeasure = (ENNReal.ofReal (2 / Real.pi)) • shiftedChebyshevMeasure := by rfl

instance instIsProbabilityMeasureChebProb : IsProbabilityMeasure chebProbMeasure := by
  refine ⟨?_⟩
  rw [chebProbMeasure_def, smul_apply, shiftedChebyshevMeasure_univ, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity)]
  have heq : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [Real.pi_ne_zero]
  rw [heq, ENNReal.ofReal_one]

theorem integral_one_chebProbMeasure : ∫ _ : ℝ, (1 : ℝ) ∂chebProbMeasure = 1 := by
  simp

/-- Orthonormal shifted Chebyshev polynomials normalized for `chebProbMeasure` (`ϱ ≡ 1`),
satisfying `|chebProbOrthonormal k x| ≤ √2` on `[0, 1]`. -/
noncomputable def chebProbOrthonormal (k : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (Real.pi / 2) * shiftedChebyshevOrthonormal k x

theorem chebProbOrthonormal_def (k : ℕ) (x : ℝ) :
    chebProbOrthonormal k x = Real.sqrt (Real.pi / 2) * shiftedChebyshevOrthonormal k x := by rfl

@[simp]
theorem chebProbOrthonormal_apply (k : ℕ) (x : ℝ) :
    chebProbOrthonormal k x = Real.sqrt (Real.pi / 2) * shiftedChebyshevOrthonormal k x := by rfl

theorem abs_chebProbOrthonormal_le (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |chebProbOrthonormal k x| ≤ Real.sqrt 2 := by
  rw [chebProbOrthonormal_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h1 := mul_le_mul_of_nonneg_left (abs_shiftedChebyshevOrthonormal_le k hx)
    (Real.sqrt_nonneg (Real.pi / 2))
  have heq : Real.sqrt (Real.pi / 2) * (2 / Real.sqrt Real.pi) = Real.sqrt 2 := by
    rw [Real.sqrt_div Real.pi_pos.le]
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsqpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hsq2, hsqpi]
    rw [Real.sq_sqrt (by norm_num)]
  exact h1.trans_eq heq

theorem integral_chebProbOrthonormal_mul (m n : ℕ) :
    ∫ x, chebProbOrthonormal m x * chebProbOrthonormal n x ∂chebProbMeasure =
      if m = n then 1 else 0 := by
  have heq : (fun x ↦ chebProbOrthonormal m x * chebProbOrthonormal n x) =
      fun x ↦ (Real.pi / 2) * (shiftedChebyshevOrthonormal m x *
        shiftedChebyshevOrthonormal n x) := by
    ext x; dsimp only [chebProbOrthonormal]
    have hsq := Real.mul_self_sqrt (by positivity : 0 ≤ Real.pi / 2)
    calc Real.sqrt (Real.pi / 2) * shiftedChebyshevOrthonormal m x *
          (Real.sqrt (Real.pi / 2) * shiftedChebyshevOrthonormal n x)
        = (Real.sqrt (Real.pi / 2) * Real.sqrt (Real.pi / 2)) *
            (shiftedChebyshevOrthonormal m x * shiftedChebyshevOrthonormal n x) := by ring
      _ = (Real.pi / 2) * (shiftedChebyshevOrthonormal m x *
            shiftedChebyshevOrthonormal n x) := by rw [hsq]
  rw [heq, chebProbMeasure_def, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), integral_const_mul,
    integral_shiftedChebyshevOrthonormal_mul, smul_eq_mul]
  split_ifs
  · field_simp [Real.pi_ne_zero]
  · simp

private lemma ae_mem_Icc_chebProb : ∀ᵐ x ∂chebProbMeasure, x ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 : ∀ᵐ x ∂shiftedChebyshevMeasure, x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [shiftedChebyshevMeasure_def, ae_iff]
    change ((volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity _) (Set.Icc (0 : ℝ) 1)ᶜ = 0
    rw [withDensity_apply _ measurableSet_Icc.compl]
    have hd : (Set.Icc (0 : ℝ) 1)ᶜ ∩ Set.Ioo (0 : ℝ) 1 = ∅ :=
      Set.disjoint_iff_inter_eq_empty.mp
        (disjoint_compl_left.mono_right Set.Ioo_subset_Icc_self)
    simp [Measure.restrict_restrict measurableSet_Icc.compl, hd]
  rw [chebProbMeasure_def, ae_iff, smul_apply, smul_eq_mul, mul_eq_zero,
    or_iff_right (by positivity), ← ae_iff]
  exact h1

/-- `chebProbOrthonormal` lifted to `L₂(chebProbMeasure)`. -/
noncomputable def chebProbOrthonormalLp (k : ℕ) : Lp ℝ 2 chebProbMeasure :=
  (MemLp.of_bound
    (continuous_const.mul (continuous_shiftedChebyshevOrthonormal k)).aestronglyMeasurable
    (Real.sqrt 2) (by
      filter_upwards [ae_mem_Icc_chebProb] with x hx
      rw [Real.norm_eq_abs]; exact abs_chebProbOrthonormal_le k hx)).toLp
    (chebProbOrthonormal k)

theorem chebProbOrthonormalLp_coeFn (k : ℕ) :
    (chebProbOrthonormalLp k : ℝ → ℝ) =ᵐ[chebProbMeasure] chebProbOrthonormal k :=
  MemLp.coeFn_toLp _

theorem orthonormal_chebProbOrthonormalLp : Orthonormal ℝ chebProbOrthonormalLp := by
  rw [orthonormal_iff_ite]; intro m n; rw [L2.inner_def]
  have hae : (fun x ↦ ⟪(chebProbOrthonormalLp m : ℝ → ℝ) x,
      (chebProbOrthonormalLp n : ℝ → ℝ) x⟫_ℝ) =ᵐ[chebProbMeasure]
      fun x ↦ chebProbOrthonormal m x * chebProbOrthonormal n x := by
    filter_upwards [chebProbOrthonormalLp_coeFn m, chebProbOrthonormalLp_coeFn n] with x hm hn
    simp [hm, hn, mul_comm]
  rw [integral_congr_ae hae, integral_chebProbOrthonormal_mul]

theorem chebProbChristoffel_div_one_le (m : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    christoffel (fun k : Fin m ↦ fun y ↦ (chebProbOrthonormal k.1 y : ℂ)) x / 1 ≤
      2 * (m : ℝ) := by
  rw [div_one, christoffel_apply]
  have hterm : ∀ k : Fin m, ‖(chebProbOrthonormal k.1 x : ℂ)‖ ^ 2 ≤ 2 := fun k ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_chebProbOrthonormal_le k.1 hx) 2
    rwa [Real.sq_sqrt (by norm_num)] at h
  exact (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq (by simp; ring)

/-- Packaging Remark 4.6 for Legendre polynomials with Chebyshev sampling `ϱ_cheb`:
`∫ ϱ_cheb = 1`, `‖1 / ϱ_cheb‖_∞ ≤ π / 2`, and
`N(V_m, x) / ϱ_cheb(x) ≤ π / 2 + ∑_{k=1}^{m-1} (2 + 1 / k)` on `(0, 1)`. -/
theorem remark46_legendre_chebSampling :
    (∫ x in (0 : ℝ)..1, chebSamplingDensity x) = 1 ∧
    (∀ x : ℝ, 1 / chebSamplingDensity x ≤ Real.pi / 2) ∧
    (∀ {m : ℕ}, 1 ≤ m → ∀ {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 →
      legendreChristoffel m x / chebSamplingDensity x ≤
        Real.pi / 2 + ∑ k ∈ Finset.Ico 1 m, (2 + (k : ℝ)⁻¹)) :=
  ⟨integral_chebSamplingDensity_eq_one, inv_chebSamplingDensity_le,
    fun {_m} hm {_x} hx ↦ legendreChristoffel_div_chebSamplingDensity_le hm hx⟩

end Remark46

/-! ### Section 3: Open Unit Cube, Product Measure, and Tensor `L₂` Bases -/

section UnitCubeL2

/-- The `d`-dimensional open unit cube `(0, 1)^d` in `Fin d → ℝ`. -/
def unitOpenCube (d : ℕ) : TopologicalSpace.Opens (Fin d → ℝ) :=
  ⟨Set.univ.pi (fun _ ↦ Set.Ioo (0 : ℝ) 1),
    isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo⟩

@[simp]
theorem unitOpenCube_coe (d : ℕ) :
    (unitOpenCube d : Set (Fin d → ℝ)) = Set.univ.pi (fun _ ↦ Set.Ioo (0 : ℝ) 1) := by rfl

/-- Product Lebesgue measure on `(0, 1)^d`. -/
@[expose] noncomputable def unitCubeMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ : Fin d ↦ unitIntervalMeasure)

theorem unitCubeMeasure_def (d : ℕ) :
    unitCubeMeasure d = Measure.pi (fun _ : Fin d ↦ unitIntervalMeasure) := by rfl

theorem isProbabilityMeasure_unitCubeMeasure (d : ℕ) :
    IsProbabilityMeasure (unitCubeMeasure d) :=
  Measure.pi.instIsProbabilityMeasure _

instance instIsProbabilityMeasureUnitCube (d : ℕ) : IsProbabilityMeasure (unitCubeMeasure d) :=
  isProbabilityMeasure_unitCubeMeasure d

theorem unitCubeMeasure_eq_restrict (d : ℕ) :
    unitCubeMeasure d = (volume : Measure (Fin d → ℝ)).restrict (unitOpenCube d : Set _) := by
  rw [unitCubeMeasure_def, unitIntervalMeasure_def, unitOpenCube_coe, MeasureTheory.volume_pi,
    Measure.restrict_pi_pi]

private lemma aeEq_open_of_cube {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (h : f =ᵐ[unitCubeMeasure d] g) :
    f =ᵐ[(volume : Measure (Fin d → ℝ)).restrict (unitOpenCube d : Set _)] g := by
  rwa [← unitCubeMeasure_eq_restrict]

private lemma aeEq_cube_of_open {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (h : f =ᵐ[(volume : Measure (Fin d → ℝ)).restrict (unitOpenCube d : Set _)] g) :
    f =ᵐ[unitCubeMeasure d] g := by
  rwa [unitCubeMeasure_eq_restrict]

private lemma ae_mem_unitOpenCube (d : ℕ) :
    ∀ᵐ x ∂unitCubeMeasure d, x ∈ (unitOpenCube d : Set (Fin d → ℝ)) := by
  rw [unitCubeMeasure_eq_restrict]
  exact ae_restrict_mem (unitOpenCube d).isOpen.measurableSet

private lemma lp_cube_eq_of_ae_eq {d : ℕ} {u v : Lp ℝ 2 (unitCubeMeasure d)}
    (h : (u : (Fin d → ℝ) → ℝ) =ᵐ[unitCubeMeasure d] (v : (Fin d → ℝ) → ℝ)) : u = v := by
  apply ext_inner_right ℝ; intro w; rw [L2.inner_def, L2.inner_def]
  exact integral_congr_ae (by filter_upwards [h] with x hx; rw [hx])

private lemma locallyIntegrableOn_of_cube_L2 {d : ℕ} (w : Lp ℝ 2 (unitCubeMeasure d)) :
    LocallyIntegrableOn (w : (Fin d → ℝ) → ℝ) (unitOpenCube d : Set (Fin d → ℝ)) volume := by
  let f : (Fin d → ℝ) → ℝ := w
  have hint : IntegrableOn f (unitOpenCube d : Set (Fin d → ℝ)) volume := by
    rw [IntegrableOn, ← unitCubeMeasure_eq_restrict]
    exact (MeasureTheory.Lp.memLp w).integrable (by norm_num)
  exact hint.locallyIntegrableOn

private lemma cube_testIntegral_eq_inner {d : ℕ} (g : (Fin d → ℝ) → ℝ) (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) (hg_sub : tsupport g ⊆ (unitOpenCube d : Set (Fin d → ℝ))) :
    ∃ gLp : Lp ℝ 2 (unitCubeMeasure d), ∀ u : Lp ℝ 2 (unitCubeMeasure d),
      (∫ x, g x * (u : (Fin d → ℝ) → ℝ) x) = ⟪gLp, u⟫_ℝ := by
  obtain ⟨M, hM⟩ := hg_cont.norm.bddAbove_range_of_hasCompactSupport hg_supp.norm
  have h_eq : ∀ u : Lp ℝ 2 (unitCubeMeasure d),
      (∫ x, g x * (u : (Fin d → ℝ) → ℝ) x) =
        ∫ x, g x * (u : (Fin d → ℝ) → ℝ) x ∂unitCubeMeasure d := by
    intro u
    let v : (Fin d → ℝ) → ℝ := fun x ↦ (u : (Fin d → ℝ) → ℝ) x
    change (∫ x, g x * v x) = ∫ x, g x * v x ∂unitCubeMeasure d
    rw [unitCubeMeasure_eq_restrict]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hgx : g x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hg_sub h)
    simp [hgx]
  have hg_mem : MemLp g 2 (unitCubeMeasure d) := by
    refine MemLp.of_bound hg_cont.aestronglyMeasurable (max M 0) ?_
    filter_upwards with x
    exact (hM ⟨x, rfl⟩).trans (le_max_left M 0)
  refine ⟨hg_mem.toLp g, fun u ↦ ?_⟩
  rw [h_eq u, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg_mem.coeFn_toLp] with x hx
  simp [hx, mul_comm]

private lemma continuous_cube_testIntegral_L2 {d : ℕ} (g : (Fin d → ℝ) → ℝ)
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g)
    (hg_sub : tsupport g ⊆ (unitOpenCube d : Set (Fin d → ℝ))) :
    Continuous (fun u : Lp ℝ 2 (unitCubeMeasure d) ↦ ∫ x, g x * (u : (Fin d → ℝ) → ℝ) x) := by
  obtain ⟨gLp, hgLp⟩ := cube_testIntegral_eq_inner g hg_cont hg_supp hg_sub
  have hc : Continuous (fun u : Lp ℝ 2 (unitCubeMeasure d) ↦ ⟪gLp, u⟫_ℝ) :=
    continuous_const.inner continuous_id
  simpa only [hgLp] using hc

private noncomputable def testFunctionLineDeriv {d : ℕ} (φ : 𝓓(unitOpenCube d, ℝ))
    (v : Fin d → ℝ) : 𝓓(unitOpenCube d, ℝ) :=
  TestFunction.lineDerivCLM ℝ v φ

private lemma testFunctionLineDeriv_apply {d : ℕ} (φ : 𝓓(unitOpenCube d, ℝ))
    (v x : Fin d → ℝ) :
    (testFunctionLineDeriv φ v : (Fin d → ℝ) → ℝ) x =
      lineDeriv ℝ (φ : (Fin d → ℝ) → ℝ) x v :=
  TestFunction.lineDerivCLM_apply_of_le le_top

private lemma cube_lp_eq_of_forall_test_eq {d : ℕ} {w₁ w₂ : Lp ℝ 2 (unitCubeMeasure d)}
    (h : ∀ φ : 𝓓(unitOpenCube d, ℝ),
      (∫ x, (φ : (Fin d → ℝ) → ℝ) x * (w₁ : (Fin d → ℝ) → ℝ) x) =
        ∫ x, (φ : (Fin d → ℝ) → ℝ) x * (w₂ : (Fin d → ℝ) → ℝ) x) :
    w₁ = w₂ := by
  have hloc : LocallyIntegrableOn (fun x ↦ (w₁ : (Fin d → ℝ) → ℝ) x -
      (w₂ : (Fin d → ℝ) → ℝ) x) (unitOpenCube d : Set (Fin d → ℝ)) volume :=
    (locallyIntegrableOn_of_cube_L2 w₁).sub (locallyIntegrableOn_of_cube_L2 w₂)
  have hzero := (unitOpenCube d).isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    fun φ hφ hφc hφs ↦ by
      have hi1 : Integrable (fun x ↦ φ x * (w₁ : (Fin d → ℝ) → ℝ) x) volume := by
        simpa [smul_eq_mul] using
          TestFunction.integrable_smul (⟨φ, hφ, hφc, hφs⟩ : 𝓓(unitOpenCube d, ℝ))
            (locallyIntegrableOn_of_cube_L2 w₁)
      have hi2 : Integrable (fun x ↦ φ x * (w₂ : (Fin d → ℝ) → ℝ) x) volume := by
        simpa [smul_eq_mul] using
          TestFunction.integrable_smul (⟨φ, hφ, hφc, hφs⟩ : 𝓓(unitOpenCube d, ℝ))
            (locallyIntegrableOn_of_cube_L2 w₂)
      have heq := h ⟨φ, hφ, hφc, hφs⟩
      simp only [TestFunction.coe_mk] at heq
      have hsub : (fun x ↦ φ x • ((w₁ : (Fin d → ℝ) → ℝ) x - (w₂ : (Fin d → ℝ) → ℝ) x)) =
          fun x ↦ φ x * (w₁ : (Fin d → ℝ) → ℝ) x - φ x * (w₂ : (Fin d → ℝ) → ℝ) x := by
        ext x; simp [smul_eq_mul, mul_sub]
      rw [hsub, integral_sub hi1 hi2, heq, sub_self]
  refine lp_cube_eq_of_ae_eq (aeEq_cube_of_open ?_)
  rw [Filter.EventuallyEq, ae_restrict_iff' (unitOpenCube d).isOpen.measurableSet]
  filter_upwards [hzero] with x hx hxΩ
  exact sub_eq_zero.mp (hx hxΩ)

/-- Closed submodule of `PiLp 2 (fun _ : Fin d → Bool ↦ Lp ℝ 2 (unitCubeMeasure d))` defining
`H¹_mix((0, 1)^d)` with weak directional derivatives along coordinate directions `Pi.single j 1`. -/
noncomputable def sobolevH1MixSubmodule (d : ℕ) :
    Submodule ℝ (PiLp 2 (fun _ : Fin d → Bool ↦ Lp ℝ 2 (unitCubeMeasure d))) where
  carrier := {u | ∀ (α : Fin d → Bool) (j : Fin d), α j = false →
    TauCeti.HasWeakLineDerivOn volume (unitOpenCube d)
      (u α : (Fin d → ℝ) → ℝ) (u (Function.update α j true) : (Fin d → ℝ) → ℝ)
      (Pi.single j 1)}
  zero_mem' _α _j _ :=
    (TauCeti.hasWeakLineDerivOn_zero.congr_ae
      (aeEq_open_of_cube (Lp.coeFn_zero ℝ 2 (unitCubeMeasure d))).symm).congr_ae_deriv
      (aeEq_open_of_cube (Lp.coeFn_zero ℝ 2 (unitCubeMeasure d))).symm
  add_mem' {u v} hu hv α j hj :=
    (((hu α j hj).add (hv α j hj)).congr_ae
      (aeEq_open_of_cube (Lp.coeFn_add (u α) (v α))).symm).congr_ae_deriv
      (aeEq_open_of_cube (Lp.coeFn_add (u (Function.update α j true))
        (v (Function.update α j true)))).symm
  smul_mem' c u hu α j hj :=
    (((hu α j hj).const_smul c).congr_ae
      (aeEq_open_of_cube (Lp.coeFn_smul c (u α))).symm).congr_ae_deriv
      (aeEq_open_of_cube (Lp.coeFn_smul c (u (Function.update α j true)))).symm

/-- The mixed Sobolev Hilbert space `H¹_mix((0, 1)^d)` with inner product
`∑ α : Fin d → Bool, ⟪u α, v α⟫_{L₂((0, 1)^d)}`. -/
abbrev SobolevH1MixUnit (d : ℕ) := ↥(sobolevH1MixSubmodule d)

theorem mem_sobolevH1MixSubmodule_iff {d : ℕ}
    (u : PiLp 2 (fun _ : Fin d → Bool ↦ Lp ℝ 2 (unitCubeMeasure d))) :
    u ∈ sobolevH1MixSubmodule d ↔
      ∀ (α : Fin d → Bool) (j : Fin d), α j = false →
        TauCeti.HasWeakLineDerivOn volume (unitOpenCube d)
          (u α : (Fin d → ℝ) → ℝ) (u (Function.update α j true) : (Fin d → ℝ) → ℝ)
          (Pi.single j 1) := by rfl

theorem isClosed_sobolevH1MixSubmodule (d : ℕ) :
    IsClosed (sobolevH1MixSubmodule d :
      Set (PiLp 2 (fun _ : Fin d → Bool ↦ Lp ℝ 2 (unitCubeMeasure d)))) := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq u hseq hu_lim
  rw [SetLike.mem_coe, mem_sobolevH1MixSubmodule_iff]
  intro α j hj
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance, locallyIntegrableOn_of_cube_L2 (u α),
    locallyIntegrableOn_of_cube_L2 (u (Function.update α j true)), fun φ ↦ ?_⟩
  let ψ := testFunctionLineDeriv φ (Pi.single j 1)
  have hψ_eq : (ψ : (Fin d → ℝ) → ℝ) =
      fun x ↦ lineDeriv ℝ (φ : (Fin d → ℝ) → ℝ) x (Pi.single j 1) :=
    funext fun x ↦ testFunctionLineDeriv_apply φ (Pi.single j 1) x
  have hc1 := continuous_cube_testIntegral_L2 _ ψ.continuous ψ.hasCompactSupport ψ.tsupport_subset
  have hc2 := continuous_cube_testIntegral_L2 _ φ.continuous φ.hasCompactSupport φ.tsupport_subset
  have h1 := ((hc1.comp (PiLp.continuous_apply 2 _ α)).tendsto u).comp hu_lim
  have h2 := (((hc2.comp (PiLp.continuous_apply 2 _
    (Function.update α j true))).tendsto u).comp hu_lim).neg
  have heqn : ∀ n,
      (∫ x, (ψ : (Fin d → ℝ) → ℝ) x * (seq n α : (Fin d → ℝ) → ℝ) x) =
        -∫ x, (φ : (Fin d → ℝ) → ℝ) x *
          (seq n (Function.update α j true) : (Fin d → ℝ) → ℝ) x := fun n ↦ by
    rw [hψ_eq]
    simpa only [smul_eq_mul] using
      (hseq n α j hj).integral_lineDeriv_smul_eq_neg_integral_smul φ
  simpa only [Function.comp_def, hψ_eq, smul_eq_mul] using tendsto_nhds_unique h1
    (by simpa only [Function.comp_def, heqn] using h2)

local instance instCompleteSpaceSobolevH1MixUnit (d : ℕ) : CompleteSpace (SobolevH1MixUnit d) :=
  completeSpace_coe_iff_isComplete.mpr (isClosed_sobolevH1MixSubmodule d).isComplete

/-- Continuous linear inclusion `Id : H¹_mix((0, 1)^d) → L₂((0, 1)^d)`. -/
noncomputable def sobolevH1MixToL2 (d : ℕ) :
    SobolevH1MixUnit d →L[ℝ] Lp ℝ 2 (unitCubeMeasure d) :=
  (PiLp.proj 2 (fun _ : Fin d → Bool ↦ Lp ℝ 2 (unitCubeMeasure d)) (fun _ ↦ false)).comp
    (sobolevH1MixSubmodule d).subtypeL

@[simp]
theorem sobolevH1MixToL2_apply (d : ℕ) (u : SobolevH1MixUnit d) :
    sobolevH1MixToL2 d u = u.1 (fun _ ↦ false) := by rfl

theorem sobolevH1MixUnit_inner_eq (d : ℕ) (u v : SobolevH1MixUnit d) :
    ⟪u, v⟫_ℝ = ∑ α : Fin d → Bool, ⟪u.1 α, v.1 α⟫_ℝ := by
  change ⟪u.1, v.1⟫_ℝ = _
  exact PiLp.inner_apply u.1 v.1

private noncomputable def boolWeight {d : ℕ} (α : Fin d → Bool) : ℕ :=
  (Finset.univ.filter fun j ↦ α j = true).card

private lemma boolWeight_update_false {d : ℕ} {α : Fin d → Bool} {j : Fin d} (hj : α j = true) :
    boolWeight (Function.update α j false) + 1 = boolWeight α := by
  classical
  have hsub : Finset.univ.filter (fun i ↦ Function.update α j false i = true) =
      (Finset.univ.filter (fun i ↦ α i = true)).erase j := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [boolWeight, boolWeight, hsub, Finset.card_erase_add_one
    (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)]

private lemma bool_induction_step {d : ℕ} {P : (Fin d → Bool) → Prop}
    (h0 : P (fun _ ↦ false))
    (hstep : ∀ β : Fin d → Bool, ∀ j : Fin d, β j = false → P β →
      P (Function.update β j true)) :
    ∀ α : Fin d → Bool, P α := by
  intro α
  suffices h : ∀ n : ℕ, ∀ γ : Fin d → Bool, boolWeight γ = n → P γ from h (boolWeight α) α rfl
  intro n
  induction n with
  | zero =>
    intro γ hγ
    have hfalse : γ = fun _ ↦ false := by
      ext j; by_contra hne
      have hj : γ j = true := Bool.eq_true_of_not_eq_false hne
      have hpos : 0 < boolWeight γ :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      omega
    subst hfalse; exact h0
  | succ n ih =>
    intro γ hγ
    have hpos : (Finset.univ.filter fun j ↦ γ j = true).Nonempty :=
      Finset.card_pos.mp (by rw [← boolWeight, hγ]; omega)
    rcases hpos with ⟨j, hjmem⟩
    have hj : γ j = true := (Finset.mem_filter.mp hjmem).2
    let β : Fin d → Bool := Function.update γ j false
    have hβ_false : β j = false := Function.update_self j false γ
    have hβ_upd : Function.update β j true = γ := by
      ext i; by_cases hij : i = j <;> simp [β, hij, hj]
    have hPβ := ih β (by
      have := boolWeight_update_false hj
      change boolWeight β + 1 = boolWeight γ at this
      omega)
    rw [← hβ_upd]
    exact hstep β j hβ_false hPβ

theorem sobolevH1MixToL2_injective (d : ℕ) : Function.Injective (sobolevH1MixToL2 d) := by
  intro u v huv
  apply Subtype.ext
  ext1 α
  refine bool_induction_step (P := fun β ↦ u.1 β = v.1 β) huv (fun β j hβ hEq ↦ ?_) α
  have hu := u.2 β j hβ
  have hv := v.2 β j hβ
  rw [hEq] at hu
  exact lp_cube_eq_of_ae_eq (aeEq_cube_of_open (hu.ae_eq hv))

/-- Self-adjoint Gram operator `W = Id* ∘ Id : H¹_mix((0, 1)^d) →L[ℝ] H¹_mix((0, 1)^d)`. -/
noncomputable def sobolevH1MixGramOp (d : ℕ) : SobolevH1MixUnit d →L[ℝ] SobolevH1MixUnit d :=
  (sobolevH1MixToL2 d).adjoint.comp (sobolevH1MixToL2 d)

theorem sobolevH1MixGramOp_def (d : ℕ) :
    sobolevH1MixGramOp d = (sobolevH1MixToL2 d).adjoint.comp (sobolevH1MixToL2 d) := by rfl

theorem sobolevH1MixGramOp_inner (d : ℕ) (u v : SobolevH1MixUnit d) :
    ⟪sobolevH1MixGramOp d u, v⟫_ℝ = ⟪sobolevH1MixToL2 d u, sobolevH1MixToL2 d v⟫_ℝ := by
  rw [sobolevH1MixGramOp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left]

private lemma testFunctionLineDeriv2_coe {d : ℕ} (φ : 𝓓(unitOpenCube d, ℝ))
    (v : Fin d → ℝ) :
    (testFunctionLineDeriv (testFunctionLineDeriv φ v) v : (Fin d → ℝ) → ℝ) =
      fun x ↦ lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : (Fin d → ℝ) → ℝ) y v) x v := by
  ext x
  rw [testFunctionLineDeriv_apply]
  congr 1; funext y; exact testFunctionLineDeriv_apply φ v y

private lemma testFunctionLineDeriv2_apply {d : ℕ} (φ : 𝓓(unitOpenCube d, ℝ))
    (v x : Fin d → ℝ) :
    (testFunctionLineDeriv (testFunctionLineDeriv φ v) v : (Fin d → ℝ) → ℝ) x =
      lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : (Fin d → ℝ) → ℝ) y v) x v :=
  congrFun (testFunctionLineDeriv2_coe φ v) x

private lemma sobolevH2Mix_test_inner_eq {d : ℕ} (φ : 𝓓(unitOpenCube d, ℝ)) (j : Fin d) :
    ∃ g1 g2 : Lp ℝ 2 (unitCubeMeasure d),
      (∀ w : Lp ℝ 2 (unitCubeMeasure d),
        (∫ x, lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : (Fin d → ℝ) → ℝ) y (Pi.single j 1))
          x (Pi.single j 1) * (w : (Fin d → ℝ) → ℝ) x) = ⟪g1, w⟫_ℝ) ∧
      (∀ w : Lp ℝ 2 (unitCubeMeasure d),
        (∫ x, (φ : (Fin d → ℝ) → ℝ) x * (w : (Fin d → ℝ) → ℝ) x) = ⟪g2, w⟫_ℝ) := by
  let ψ := testFunctionLineDeriv (testFunctionLineDeriv φ (Pi.single j 1)) (Pi.single j 1)
  have hψ_apply (x : Fin d → ℝ) :
      (ψ : (Fin d → ℝ) → ℝ) x =
        lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : (Fin d → ℝ) → ℝ) y (Pi.single j 1)) x
          (Pi.single j 1) :=
    testFunctionLineDeriv2_apply φ (Pi.single j 1) x
  obtain ⟨g1, hg1⟩ := cube_testIntegral_eq_inner (ψ : (Fin d → ℝ) → ℝ) ψ.continuous
    ψ.hasCompactSupport ψ.tsupport_subset
  obtain ⟨g2, hg2⟩ := cube_testIntegral_eq_inner (φ : (Fin d → ℝ) → ℝ) φ.continuous
    φ.hasCompactSupport φ.tsupport_subset
  refine ⟨g1, g2, fun w ↦ ?_, hg2⟩
  simpa only [hψ_apply] using hg1 w

/-- Closed submodule of `PiLp 2 (fun _ : Fin d → Bool ↦ Lp ℝ 2 (unitCubeMeasure d))` defining
`H²_mix((0, 1)^d)` via the second-order distributional coordinate derivative identity. -/
noncomputable def sobolevH2MixSubmodule (d : ℕ) :
    Submodule ℝ (PiLp 2 (fun _ : Fin d → Bool ↦ Lp ℝ 2 (unitCubeMeasure d))) where
  carrier := {u | ∀ (α : Fin d → Bool) (j : Fin d), α j = false →
    ∀ φ : 𝓓(unitOpenCube d, ℝ),
      ∫ x, lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : (Fin d → ℝ) → ℝ) y (Pi.single j 1))
          x (Pi.single j 1) * (u α : (Fin d → ℝ) → ℝ) x =
        ∫ x, (φ : (Fin d → ℝ) → ℝ) x * (u (Function.update α j true) : (Fin d → ℝ) → ℝ) x}
  zero_mem' α j _ φ := by
    obtain ⟨g1, g2, hg1, hg2⟩ := sobolevH2Mix_test_inner_eq φ j
    rw [hg1, hg2]; simp
  add_mem' {u v} hu hv α j hj φ := by
    obtain ⟨g1, g2, hg1, hg2⟩ := sobolevH2Mix_test_inner_eq φ j
    rw [hg1, PiLp.add_apply, inner_add_right, ← hg1, ← hg1, hu α j hj φ, hv α j hj φ,
      hg2, hg2, ← inner_add_right, ← hg2]; rfl
  smul_mem' c u hu α j hj φ := by
    obtain ⟨g1, g2, hg1, hg2⟩ := sobolevH2Mix_test_inner_eq φ j
    rw [hg1, PiLp.smul_apply, inner_smul_right, ← hg1, hu α j hj φ, hg2,
      ← inner_smul_right, ← hg2]; rfl

/-- The mixed Sobolev Hilbert space `H²_mix((0, 1)^d)` with inner product
`∑ α : Fin d → Bool, ⟪u α, v α⟫_{L₂((0, 1)^d)}`. -/
abbrev SobolevH2MixUnit (d : ℕ) := ↥(sobolevH2MixSubmodule d)

theorem mem_sobolevH2MixSubmodule_iff {d : ℕ}
    (u : PiLp 2 (fun _ : Fin d → Bool ↦ Lp ℝ 2 (unitCubeMeasure d))) :
    u ∈ sobolevH2MixSubmodule d ↔
      ∀ (α : Fin d → Bool) (j : Fin d), α j = false →
        ∀ φ : 𝓓(unitOpenCube d, ℝ),
          ∫ x, lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : (Fin d → ℝ) → ℝ) y (Pi.single j 1))
              x (Pi.single j 1) * (u α : (Fin d → ℝ) → ℝ) x =
            ∫ x, (φ : (Fin d → ℝ) → ℝ) x *
              (u (Function.update α j true) : (Fin d → ℝ) → ℝ) x := by rfl

theorem isClosed_sobolevH2MixSubmodule (d : ℕ) :
    IsClosed (sobolevH2MixSubmodule d :
      Set (PiLp 2 (fun _ : Fin d → Bool ↦ Lp ℝ 2 (unitCubeMeasure d)))) := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq u hseq hu_lim
  rw [SetLike.mem_coe, mem_sobolevH2MixSubmodule_iff]
  intro α j hj φ
  let ψ := testFunctionLineDeriv (testFunctionLineDeriv φ (Pi.single j 1)) (Pi.single j 1)
  have hψ_apply (x : Fin d → ℝ) :
      (ψ : (Fin d → ℝ) → ℝ) x =
        lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : (Fin d → ℝ) → ℝ) y (Pi.single j 1)) x
          (Pi.single j 1) :=
    testFunctionLineDeriv2_apply φ (Pi.single j 1) x
  have hc1 := continuous_cube_testIntegral_L2 (ψ : (Fin d → ℝ) → ℝ) ψ.continuous
    ψ.hasCompactSupport ψ.tsupport_subset
  have hc2 := continuous_cube_testIntegral_L2 _ φ.continuous φ.hasCompactSupport φ.tsupport_subset
  have h1 := ((hc1.comp (PiLp.continuous_apply 2 _ α)).tendsto u).comp hu_lim
  have h2 := ((hc2.comp (PiLp.continuous_apply 2 _
    (Function.update α j true))).tendsto u).comp hu_lim
  have heqn : ∀ n,
      (∫ x, (ψ : (Fin d → ℝ) → ℝ) x * (seq n α : (Fin d → ℝ) → ℝ) x) =
        ∫ x, (φ : (Fin d → ℝ) → ℝ) x *
          (seq n (Function.update α j true) : (Fin d → ℝ) → ℝ) x := fun n ↦ by
    simpa only [hψ_apply] using hseq n α j hj φ
  simpa only [Function.comp_def, hψ_apply] using tendsto_nhds_unique h1
    (by simpa only [Function.comp_def, heqn] using h2)

local instance instCompleteSpaceSobolevH2MixUnit (d : ℕ) : CompleteSpace (SobolevH2MixUnit d) :=
  completeSpace_coe_iff_isComplete.mpr (isClosed_sobolevH2MixSubmodule d).isComplete

/-- Continuous linear inclusion `Id : H²_mix((0, 1)^d) → L₂((0, 1)^d)`. -/
noncomputable def sobolevH2MixToL2 (d : ℕ) :
    SobolevH2MixUnit d →L[ℝ] Lp ℝ 2 (unitCubeMeasure d) :=
  (PiLp.proj 2 (fun _ : Fin d → Bool ↦ Lp ℝ 2 (unitCubeMeasure d)) (fun _ ↦ false)).comp
    (sobolevH2MixSubmodule d).subtypeL

@[simp]
theorem sobolevH2MixToL2_apply (d : ℕ) (u : SobolevH2MixUnit d) :
    sobolevH2MixToL2 d u = u.1 (fun _ ↦ false) := by rfl

theorem sobolevH2MixUnit_inner_eq (d : ℕ) (u v : SobolevH2MixUnit d) :
    ⟪u, v⟫_ℝ = ∑ α : Fin d → Bool, ⟪u.1 α, v.1 α⟫_ℝ := by
  change ⟪u.1, v.1⟫_ℝ = _
  exact PiLp.inner_apply u.1 v.1

theorem sobolevH2MixToL2_injective (d : ℕ) : Function.Injective (sobolevH2MixToL2 d) := by
  intro u v huv
  apply Subtype.ext
  ext1 α
  refine bool_induction_step (P := fun β ↦ u.1 β = v.1 β) huv (fun β j hβ hEq ↦ ?_) α
  refine cube_lp_eq_of_forall_test_eq fun φ ↦ ?_
  have hu := u.2 β j hβ φ
  have hv := v.2 β j hβ φ
  rw [← hu, ← hv, hEq]

/-- Self-adjoint Gram operator `W = Id* ∘ Id : H²_mix((0, 1)^d) →L[ℝ] H²_mix((0, 1)^d)`. -/
noncomputable def sobolevH2MixGramOp (d : ℕ) : SobolevH2MixUnit d →L[ℝ] SobolevH2MixUnit d :=
  (sobolevH2MixToL2 d).adjoint.comp (sobolevH2MixToL2 d)

theorem sobolevH2MixGramOp_def (d : ℕ) :
    sobolevH2MixGramOp d = (sobolevH2MixToL2 d).adjoint.comp (sobolevH2MixToL2 d) := by rfl

theorem sobolevH2MixGramOp_inner (d : ℕ) (u v : SobolevH2MixUnit d) :
    ⟪sobolevH2MixGramOp d u, v⟫_ℝ = ⟪sobolevH2MixToL2 d u, sobolevH2MixToL2 d v⟫_ℝ := by
  rw [sobolevH2MixGramOp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left]

end UnitCubeL2

end Papers.arxiv_2204_04436
