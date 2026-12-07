module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hichem Hajaiej, Linjie Song, "Comment on the
   Uniqueness of the Ground State Solutions of a Fractional NLS with a Harmonic Potential",
   arXiv:2209.05389v1, https://arxiv.org/abs/2209.05389v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.FractionalSobolev.HarmonicGroundStates
public import TauCeti.Analysis.Distribution.Sobolev

import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Fractional Critical Exponent and Weighted Sobolev Space $W \subset H^s(\mathbb{R}^N)$

Develops the foundational analytical spaces and operators for the focusing fractional nonlinear
Schrödinger equation with harmonic trapping potential on $\mathbb{R}^N$:
$$(-\Delta)^s u + |x|^2 u = \lambda u + |u|^{q-2}u \quad \text{in } \mathbb{R}^N.$$

## Main declarations

* `criticalSobolevExp`, `IsSobolevSubcritical`, `IsL2SupercriticalSubcritical`: the fractional
  critical Sobolev exponent $2_s^* = \frac{2N}{N - 2s}$ ($2s < N$) or $+\infty$ ($N \le 2s$),
  and the $L^2$-supercritical / Sobolev-subcritical exponent regime $2 + 4s/N < q < 2_s^*$.
* `memHs_iff_memLp_rpow_mul_bochnerFourier`, `fracHalfLaplacian`, `fracDirichletForm`,
  `fracDirichletForm_self_eq_integral`: Fourier-Plancherel representation of $H^s(\mathbb{R}^N)$
  and the fractional gradient energy $\int_{\mathbb{R}^N} |(-\Delta)^{s/2} u|^2 \, dx$.
* `WeightedHs`, `WeightedHs.instNormedAddCommGroup`, `WeightedHs.instInnerProductSpace`,
  `WeightedHs.ofSchwartz`, `WeightedHs.gaussian`: the weighted fractional Sobolev Hilbert space
  $W = \{u \in H^s(\mathbb{R}^N) : \int_{\mathbb{R}^N} |x|^2 u^2 \, dx < +\infty\}$ and its
  Gaussian non-vacuity witness.

## Source correspondence

Corresponds to Section 2 setup (`arXiv:2209.05389v1`, lines 83–91):
* Exponent regime $0 < s \le 1$, $2 + 4s/N < q < 2_s^*$: `criticalSobolevExp`,
  `IsSobolevSubcritical`, `IsL2SupercriticalSubcritical`.
* Weighted space $W = \{u \in H^s(\mathbb{R}^N) : \int_{\mathbb{R}^N} |x|^2 u^2 < +\infty\}$:
  `WeightedHs`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Module Set TemperedDistribution TopologicalSpace
open scoped ComplexInnerProductSpace ContDiff ENNReal FourierTransform
  InnerProductSpace NNReal Real SchwartzMap Topology

namespace Papers.arxiv_2209_05389

/-! ### Fractional Critical Sobolev Exponent and Exponent Regimes -/

section Exponents

/-- The fractional critical Sobolev exponent `2_s^* = 2N / (N - 2s)` when `2s < N`, and `⊤`
when `N ≤ 2s`. -/
def criticalSobolevExp (N : ℕ) (s : ℝ) : ℝ≥0∞ :=
  if 2 * s < (N : ℝ) then ENNReal.ofReal (2 * (N : ℝ) / ((N : ℝ) - 2 * s)) else ⊤

theorem criticalSobolevExp_def (N : ℕ) (s : ℝ) :
    criticalSobolevExp N s =
      if 2 * s < (N : ℝ) then ENNReal.ofReal (2 * (N : ℝ) / ((N : ℝ) - 2 * s)) else ⊤ := by
  rfl

@[simp]
theorem criticalSobolevExp_of_lt {N : ℕ} {s : ℝ} (h : 2 * s < (N : ℝ)) :
    criticalSobolevExp N s = ENNReal.ofReal (2 * (N : ℝ) / ((N : ℝ) - 2 * s)) :=
  ite_eq_left h

@[simp]
theorem criticalSobolevExp_of_le {N : ℕ} {s : ℝ} (h : (N : ℝ) ≤ 2 * s) :
    criticalSobolevExp N s = ⊤ :=
  ite_eq_right (not_lt.mpr h)

/-- Sobolev-subcritical exponent condition `2 < q < 2_s^*`. -/
@[expose]
def IsSobolevSubcritical (N : ℕ) (s q : ℝ) : Prop :=
  2 < q ∧ ENNReal.ofReal q < criticalSobolevExp N s

/-- The `L²`-supercritical and Sobolev-subcritical exponent condition `2 + 4s / N < q < 2_s^*`. -/
@[expose]
def IsL2SupercriticalSubcritical (N : ℕ) (s q : ℝ) : Prop :=
  2 + 4 * s / (N : ℝ) < q ∧ ENNReal.ofReal q < criticalSobolevExp N s

theorem IsL2SupercriticalSubcritical.isSobolevSubcritical {N : ℕ} {s q : ℝ} (hN : 1 ≤ N)
    (hs : 0 < s) (hq : IsL2SupercriticalSubcritical N s q) :
    IsSobolevSubcritical N s q := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h4s : 0 < 4 * s / (N : ℝ) := div_pos (by positivity) hNpos
  exact ⟨by linarith [hq.1], hq.2⟩

/-- In every dimension `N ≥ 1` and for every `s > 0`, `2 + 4s / N < 2_s^*`, so the
`L²`-supercritical, Sobolev-subcritical regime `(2 + 4s / N, 2_s^*)` is nonempty. -/
theorem two_add_four_div_lt_criticalSobolevExp {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal (2 + 4 * s / (N : ℝ)) < criticalSobolevExp N s := by
  by_cases hlt : 2 * s < (N : ℝ)
  · rw [criticalSobolevExp_of_lt hlt]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hsub : 0 < (N : ℝ) - 2 * s := sub_pos.mpr hlt
    refine (ENNReal.ofReal_lt_ofReal_iff (div_pos (by positivity) hsub)).2 ?_
    rw [lt_div_iff₀ hsub]
    have hmul : (2 + 4 * s / (N : ℝ)) * ((N : ℝ) - 2 * s) =
        2 * (N : ℝ) - 8 * s ^ 2 / (N : ℝ) := by
      field_simp
      ring
    rw [hmul]
    have h8 : 0 < 8 * s ^ 2 / (N : ℝ) := div_pos (by positivity) hNpos
    linarith
  · rw [criticalSobolevExp_of_le (not_lt.mp hlt)]
    exact ENNReal.ofReal_lt_top

/-- For `2 < q < 2_s^*` and `s > 0`, the Pohožaev denominator `2N - (N - 2s)q` is strictly
positive in every dimension `N ≥ 1`. -/
theorem subcritical_denom_pos {N : ℕ} (hN : 1 ≤ N) {s q : ℝ}
    (hq : IsSobolevSubcritical N s q) :
    0 < 2 * (N : ℝ) - ((N : ℝ) - 2 * s) * q := by
  by_cases hlt : 2 * s < (N : ℝ)
  · have hq2 : ENNReal.ofReal q < ENNReal.ofReal (2 * (N : ℝ) / ((N : ℝ) - 2 * s)) := by
      simpa [criticalSobolevExp_of_lt hlt] using hq.2
    have hsub : 0 < (N : ℝ) - 2 * s := sub_pos.mpr hlt
    have hqlt : q < 2 * (N : ℝ) / ((N : ℝ) - 2 * s) :=
      (ENNReal.ofReal_lt_ofReal_iff (div_pos (by positivity) hsub)).1 hq2
    rw [lt_div_iff₀ hsub] at hqlt
    linarith [mul_comm q ((N : ℝ) - 2 * s)]
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hle : (N : ℝ) - 2 * s ≤ 0 := sub_nonpos.mpr (not_lt.mp hlt)
    have hqpos : 0 < q := by linarith [hq.1]
    have hnonpos : ((N : ℝ) - 2 * s) * q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hqpos.le
    linarith

/-- For `2 + 4s / N < q`, the numerator `(q - 2)N - 4s` is strictly positive. -/
theorem supercritical_numer_pos {N : ℕ} (hN : 1 ≤ N) {s q : ℝ}
    (hq : 2 + 4 * s / (N : ℝ) < q) :
    0 < (q - 2) * (N : ℝ) - 4 * s := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h1 : 4 * s / (N : ℝ) < q - 2 := by linarith
  rw [div_lt_iff₀ hNpos] at h1
  linarith

/-- Nontriviality of `EuclideanSpace ℝ (Fin N)` whenever `1 ≤ N`. -/
theorem nontrivial_euclideanSpace_of_one_le {N : ℕ} (hN : 1 ≤ N) :
    Nontrivial (EuclideanSpace ℝ (Fin N)) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  infer_instance

/-- Equivalence between `IsSobolevSubcritical N s q` and
`PaperLib.RealFracSobolev.IsHarmonicSobolevSubcritical (EuclideanSpace ℝ (Fin N)) s q` for
`1 ≤ N`. -/
theorem isSobolevSubcritical_iff_harmonic {N : ℕ} (hN : 1 ≤ N) {s q : ℝ} :
    IsSobolevSubcritical N s q ↔
      PaperLib.RealFracSobolev.IsHarmonicSobolevSubcritical (EuclideanSpace ℝ (Fin N)) s q := by
  constructor
  · intro hq
    refine ⟨hq.1, ?_⟩
    rw [finrank_euclideanSpace_fin]
    linarith [subcritical_denom_pos hN hq]
  · rintro ⟨hq2, hsub⟩
    rw [finrank_euclideanSpace_fin] at hsub
    refine ⟨hq2, ?_⟩
    by_cases hlt : 2 * s < (N : ℝ)
    · rw [criticalSobolevExp_of_lt hlt]
      have hden : 0 < (N : ℝ) - 2 * s := sub_pos.mpr hlt
      refine (ENNReal.ofReal_lt_ofReal_iff
        (div_pos (mul_pos two_pos (Nat.cast_pos.mpr (by omega))) hden)).mpr ?_
      rw [lt_div_iff₀ hden]
      linarith [mul_comm ((N : ℝ) - 2 * s) q]
    · rw [criticalSobolevExp_of_le (not_lt.mp hlt)]
      exact ENNReal.ofReal_lt_top

end Exponents

/-! ### Fourier-Plancherel Representation of $H^s(\mathbb{R}^N)$ and $(-\Delta)^{s/2}$ -/

section FractionalSobolev

variable {N : ℕ}

/-- Complexified `L²(ℝ^N; ℂ)` representative of a real `L²(ℝ^N; ℝ)` function. -/
@[expose]
def toComplexL2 (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin N))) :=
  Complex.ofRealCLM.compLpL 2 (volume : Measure (EuclideanSpace ℝ (Fin N))) u

@[simp]
theorem toComplexL2_zero :
    toComplexL2 (0 : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))) = 0 :=
  map_zero _

@[simp]
theorem toComplexL2_add (u v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    toComplexL2 (u + v) = toComplexL2 u + toComplexL2 v :=
  map_add _ u v

@[simp]
theorem toComplexL2_sub (u v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    toComplexL2 (u - v) = toComplexL2 u - toComplexL2 v :=
  map_sub _ u v

@[simp]
theorem toComplexL2_smul (c : ℝ) (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    toComplexL2 (c • u) = c • toComplexL2 u :=
  map_smul _ c u

theorem coeFn_toComplexL2_ae (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    (toComplexL2 u : EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[volume] fun x ↦ (u x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLp u

/-- Angular-frequency Bochner–Fourier transform `𝓕_B(u) ∈ L²(ℝ^N; ℂ)` of a real `L²` function. -/
@[expose]
def bochnerFourierReal (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin N))) :=
  Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin N)) ℂ (toComplexL2 u)

@[simp]
theorem bochnerFourierReal_zero :
    bochnerFourierReal (0 : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))) = 0 := by
  simp [bochnerFourierReal]

@[simp]
theorem bochnerFourierReal_add (u v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    bochnerFourierReal (u + v) = bochnerFourierReal u + bochnerFourierReal v := by
  simp [bochnerFourierReal]

@[simp]
theorem bochnerFourierReal_sub (u v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    bochnerFourierReal (u - v) = bochnerFourierReal u - bochnerFourierReal v := by
  simp [bochnerFourierReal]

@[simp]
theorem bochnerFourierReal_smul (c : ℝ)
    (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    bochnerFourierReal (c • u) = (c : ℂ) • bochnerFourierReal u := by
  dsimp only [bochnerFourierReal]
  rw [toComplexL2_smul]
  change (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin N)) ℂ) ((c : ℂ) • toComplexL2 u) = _
  exact (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin N)) ℂ).map_smul (c : ℂ) (toComplexL2 u)

/-- Membership of `u ∈ L²(ℝ^N; ℝ)` in the fractional Sobolev space `H^s(ℝ^N)`. -/
@[expose]
def MemHs (s : ℝ) (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))) : Prop :=
  u ∈ realSobolevSubmodule (EuclideanSpace ℝ (Fin N)) s 2

theorem memHs_iff (s : ℝ) (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    MemHs s u ↔ MemSobolev s 2 ((toComplexL2 u : Lp ℂ 2 volume) :
      𝓢'(EuclideanSpace ℝ (Fin N), ℂ)) :=
  mem_realSobolevSubmodule

private lemma bochnerFourierReal_ae_eq_dilate_fourier
    (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    (bochnerFourierReal u : EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[volume]
      fun ξ ↦ (((2 * Real.pi)⁻¹) ^ ((N : ℝ) / 2) : ℝ) •
        (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin N)) ℂ (toComplexL2 u))
          ((2 * Real.pi)⁻¹ • ξ) := by
  have hc : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by positivity
  have h := Lp.coeFn_dilateLinearIsometryEquiv (2 * Real.pi)⁻¹ hc
    (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin N)) ℂ (toComplexL2 u))
  simpa [bochnerFourierReal, Lp.bochnerPlancherelEquiv_def, LinearIsometryEquiv.trans_apply]
    using h

private lemma memSobolev_iff_integrable_bessel_bochnerFourier (s : ℝ)
    (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    MemHs s u ↔
      Integrable (fun ξ : EuclideanSpace ℝ (Fin N) ↦
        (1 + (2 * Real.pi)⁻¹ ^ 2 * ‖ξ‖ ^ 2) ^ s * ‖bochnerFourierReal u ξ‖ ^ 2) := by
  let E := EuclideanSpace ℝ (Fin N)
  have hc : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by positivity
  have hc_pos : 0 < (2 * Real.pi)⁻¹ := by positivity
  rw [memHs_iff, memSobolev_iff_exists_smulLeftCLM_fourier, Lp.fourier_toTemperedDistribution_eq]
  have htemp : (fun η : E ↦ (((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  have hcont : Continuous (fun η : E ↦ (((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) :=
    htemp.1.continuous
  have hmeas : AEStronglyMeasurable
      (fun η : E ↦ (((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) •
        (Lp.fourierTransformₗᵢ E ℂ (toComplexL2 u)) η) volume :=
    hcont.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)
  have hex : (∃ f' : Lp ℂ 2 volume,
      smulLeftCLM ℂ (fun η : E ↦ ((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ))
        (Lp.toTemperedDistribution (Lp.fourierTransformₗᵢ E ℂ (toComplexL2 u))) =
        Lp.toTemperedDistribution f') ↔
      MemLp (fun η : E ↦ (((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) •
        (Lp.fourierTransformₗᵢ E ℂ (toComplexL2 u)) η) 2 volume := by
    constructor
    · rintro ⟨f', hf'⟩
      have hloc : LocallyIntegrable
          (fun η : E ↦ (((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) •
            (Lp.fourierTransformₗᵢ E ℂ (toComplexL2 u)) η) volume :=
        ((Lp.memLp _).locallyIntegrable (by norm_num)).continuous_mul hcont
      have hae : (f' : E → ℂ) =ᵐ[volume]
          fun η : E ↦ (((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) •
            (Lp.fourierTransformₗᵢ E ℂ (toComplexL2 u)) η := by
        refine Lp.ae_eq_of_toTemperedDistribution_apply_eq f' hloc fun φ ↦ ?_
        have heval := congrArg (fun T : 𝓢'(E, ℂ) ↦ T φ) hf'.symm
        rwa [Lp.smulLeftCLM_toTemperedDistribution_apply htemp] at heval
      exact (Lp.memLp f').ae_eq hae
    · intro hmem
      refine ⟨hmem.toLp _, ?_⟩
      ext φ
      rw [Lp.smulLeftCLM_toTemperedDistribution_apply htemp, Lp.toTemperedDistribution_apply]
      refine integral_congr_ae ?_
      filter_upwards [hmem.coeFn_toLp] with η hη
      rw [hη]
  change (∃ f' : Lp ℂ 2 volume,
      smulLeftCLM ℂ (fun η : E ↦ ((1 + ‖η‖ ^ 2) ^ (s / 2) : ℝ))
        (Lp.toTemperedDistribution (Lp.fourierTransformₗᵢ E ℂ (toComplexL2 u))) =
        Lp.toTemperedDistribution f') ↔ _
  rw [hex, memLp_two_iff_integrable_sq_norm hmeas]
  have hdil : (fun ξ : E ↦
      (1 + (2 * Real.pi)⁻¹ ^ 2 * ‖ξ‖ ^ 2) ^ s * ‖bochnerFourierReal u ξ‖ ^ 2) =ᵐ[volume]
      fun ξ : E ↦
        (((2 * Real.pi)⁻¹) ^ (N : ℝ)) *
          ‖(((1 + ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) •
            (Lp.fourierTransformₗᵢ E ℂ (toComplexL2 u)) ((2 * Real.pi)⁻¹ • ξ)‖ ^ 2 := by
    filter_upwards [bochnerFourierReal_ae_eq_dilate_fourier u] with ξ hξ
    rw [hξ, norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), mul_pow, mul_pow, norm_smul,
      Real.norm_of_nonneg hc_pos.le, mul_pow]
    have hp1 : (((2 * Real.pi)⁻¹) ^ ((N : ℝ) / 2)) ^ 2 = ((2 * Real.pi)⁻¹) ^ (N : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hc_pos.le]
      congr 1
      ring
    have hp2 : ((1 + (2 * Real.pi)⁻¹ ^ 2 * ‖ξ‖ ^ 2) ^ (s / 2)) ^ 2 =
        (1 + (2 * Real.pi)⁻¹ ^ 2 * ‖ξ‖ ^ 2) ^ s := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      congr 1
      ring
    rw [hp1, hp2]
    ring
  rw [integrable_congr hdil]
  have hpow_ne : ((2 * Real.pi)⁻¹) ^ (N : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hc_pos _).ne'
  constructor
  · intro hint
    exact (hint.comp_smul hc).const_mul (((2 * Real.pi)⁻¹) ^ (N : ℝ))
  · intro hint
    have hsmul := (hint.comp_smul (show (2 * Real.pi : ℝ) ≠ 0 by positivity)).const_mul
      (((2 * Real.pi)⁻¹) ^ (N : ℝ))⁻¹
    refine hsmul.congr (.of_forall fun η ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul, inv_mul_cancel_left₀ hpow_ne]

/-- For `0 ≤ s`, `u ∈ H^s(ℝ^N)` if and only if `ξ ↦ ‖ξ‖^s (𝓕_B u)(ξ)` belongs to `L²(ℝ^N; ℂ)`. -/
theorem memHs_iff_memLp_rpow_mul_bochnerFourier {s : ℝ} (hs : 0 ≤ s)
    (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    MemHs s u ↔
      MemLp (fun ξ : EuclideanSpace ℝ (Fin N) ↦
        ((‖ξ‖ ^ s : ℝ) : ℂ) * bochnerFourierReal u ξ) 2 volume := by
  let E := EuclideanSpace ℝ (Fin N)
  have hpi : 0 < 2 * Real.pi := by positivity
  have hpi1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hmeas : AEStronglyMeasurable
      (fun ξ : E ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) * bochnerFourierReal u ξ) volume := by
    have hcont : Continuous (fun ξ : E ↦ ((‖ξ‖ ^ s : ℝ) : ℂ)) :=
      Complex.ofRealCLM.continuous.comp (continuous_norm.rpow_const fun _ ↦ Or.inr hs)
    exact hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
  rw [memSobolev_iff_integrable_bessel_bochnerFourier, memLp_two_iff_integrable_sq_norm hmeas]
  have hsq_eq : (fun ξ : E ↦ ‖((‖ξ‖ ^ s : ℝ) : ℂ) * bochnerFourierReal u ξ‖ ^ 2) =
      fun ξ : E ↦ ‖ξ‖ ^ (2 * s) * ‖bochnerFourierReal u ξ‖ ^ 2 := by
    ext ξ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg ξ) s),
      mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg ξ), Nat.cast_ofNat,
      mul_comm s 2]
  rw [hsq_eq]
  constructor
  · intro hint
    have hmeas2 : AEStronglyMeasurable
        (fun ξ : E ↦ ‖ξ‖ ^ (2 * s) * ‖bochnerFourierReal u ξ‖ ^ 2) volume := by
      rw [← hsq_eq]
      exact (hmeas.norm.pow 2).congr (.of_forall fun _ ↦ rfl)
    refine (hint.const_mul ((2 * Real.pi) ^ (2 * s))).mono' hmeas2 (.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : ‖ξ‖ ^ 2 ≤ (2 * Real.pi) ^ 2 * (1 + (2 * Real.pi)⁻¹ ^ 2 * ‖ξ‖ ^ 2) := by
      have : (2 * Real.pi) ^ 2 * (1 + (2 * Real.pi)⁻¹ ^ 2 * ‖ξ‖ ^ 2) =
          (2 * Real.pi) ^ 2 + ‖ξ‖ ^ 2 := by field_simp
      linarith [sq_nonneg (2 * Real.pi)]
    have h2 : ‖ξ‖ ^ (2 * s) ≤
        (2 * Real.pi) ^ (2 * s) * (1 + (2 * Real.pi)⁻¹ ^ 2 * ‖ξ‖ ^ 2) ^ s := by
      calc ‖ξ‖ ^ (2 * s) = (‖ξ‖ ^ 2) ^ s := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg ξ), Nat.cast_ofNat]
        _ ≤ ((2 * Real.pi) ^ 2 * (1 + (2 * Real.pi)⁻¹ ^ 2 * ‖ξ‖ ^ 2)) ^ s :=
            Real.rpow_le_rpow (sq_nonneg _) h1 hs
        _ = (2 * Real.pi) ^ (2 * s) * (1 + (2 * Real.pi)⁻¹ ^ 2 * ‖ξ‖ ^ 2) ^ s := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_natCast _ 2, ← Real.rpow_mul hpi.le, Nat.cast_ofNat]
    nlinarith [sq_nonneg ‖bochnerFourierReal u ξ‖]
  · intro hint
    have h0 : Integrable (fun ξ : E ↦ ‖bochnerFourierReal u ξ‖ ^ 2) :=
      (Lp.memLp (bochnerFourierReal u)).norm.integrable_sq
    have hsum : Integrable (fun ξ : E ↦
        (2 : ℝ) ^ s * (‖bochnerFourierReal u ξ‖ ^ 2 +
          ‖ξ‖ ^ (2 * s) * ‖bochnerFourierReal u ξ‖ ^ 2)) :=
      (h0.add hint).const_mul ((2 : ℝ) ^ s)
    refine hsum.mono' (by fun_prop) (.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hbase : 1 + (2 * Real.pi)⁻¹ ^ 2 * ‖ξ‖ ^ 2 ≤ 1 + ‖ξ‖ ^ 2 := by
      have hinv1 : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpi1
      have hinv2 : (2 * Real.pi)⁻¹ ^ 2 ≤ 1 := by nlinarith [inv_nonneg.mpr hpi.le]
      nlinarith [sq_nonneg ‖ξ‖]
    have hpow : (1 + (2 * Real.pi)⁻¹ ^ 2 * ‖ξ‖ ^ 2) ^ s ≤
        (2 : ℝ) ^ s * (1 + ‖ξ‖ ^ (2 * s)) := by
      have hmax : 1 + ‖ξ‖ ^ 2 ≤ 2 * max 1 (‖ξ‖ ^ 2) := by
        rcases le_total 1 (‖ξ‖ ^ 2) with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith
      calc (1 + (2 * Real.pi)⁻¹ ^ 2 * ‖ξ‖ ^ 2) ^ s
          ≤ (1 + ‖ξ‖ ^ 2) ^ s := Real.rpow_le_rpow (by positivity) hbase hs
        _ ≤ (2 * max 1 (‖ξ‖ ^ 2)) ^ s := Real.rpow_le_rpow (by positivity) hmax hs
        _ = (2 : ℝ) ^ s * (max 1 (‖ξ‖ ^ 2)) ^ s :=
            Real.mul_rpow zero_le_two (le_max_of_le_left zero_le_one)
        _ ≤ (2 : ℝ) ^ s * (1 + ‖ξ‖ ^ (2 * s)) := by
            gcongr
            rcases le_total 1 (‖ξ‖ ^ 2) with h | h
            · rw [max_eq_right h, ← Real.rpow_natCast _ 2,
                ← Real.rpow_mul (norm_nonneg ξ), Nat.cast_ofNat]
              linarith
            · rw [max_eq_left h, Real.one_rpow]
              linarith [Real.rpow_nonneg (norm_nonneg ξ) (2 * s)]
    calc (1 + (2 * Real.pi)⁻¹ ^ 2 * ‖ξ‖ ^ 2) ^ s * ‖bochnerFourierReal u ξ‖ ^ 2
        ≤ ((2 : ℝ) ^ s * (1 + ‖ξ‖ ^ (2 * s))) * ‖bochnerFourierReal u ξ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
      _ = (2 : ℝ) ^ s * (‖bochnerFourierReal u ξ‖ ^ 2 +
          ‖ξ‖ ^ (2 * s) * ‖bochnerFourierReal u ξ‖ ^ 2) := by ring

/-- The fractional half-Laplacian `(-Δ)^{s/2} u ∈ L²(ℝ^N; ℂ)` defined via the angular-frequency
Fourier multiplier `ξ ↦ ‖ξ‖^s`. -/
def fracHalfLaplacian (s : ℝ) (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin N))) :=
  have := Classical.propDecidable (MemLp (fun ξ : EuclideanSpace ℝ (Fin N) ↦
    ((‖ξ‖ ^ s : ℝ) : ℂ) * bochnerFourierReal u ξ) 2 volume)
  if h : MemLp (fun ξ : EuclideanSpace ℝ (Fin N) ↦
      ((‖ξ‖ ^ s : ℝ) : ℂ) * bochnerFourierReal u ξ) 2 volume then
    (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin N)) ℂ).symm (h.toLp _)
  else 0

theorem coeFn_bochner_fracHalfLaplacian_ae {s : ℝ} (hs : 0 ≤ s)
    {u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))} (hu : MemHs s u) :
    (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin N)) ℂ (fracHalfLaplacian s u) :
      EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[volume]
      fun ξ ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) * bochnerFourierReal u ξ := by
  have hmem := (memHs_iff_memLp_rpow_mul_bochnerFourier hs u).mp hu
  rw [fracHalfLaplacian, dite_eq_left hmem, LinearIsometryEquiv.apply_symm_apply]
  exact hmem.coeFn_toLp

theorem fracHalfLaplacian_zero (s : ℝ) :
    fracHalfLaplacian s (0 : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))) = 0 := by
  have hmem : MemLp (fun ξ : EuclideanSpace ℝ (Fin N) ↦
      ((‖ξ‖ ^ s : ℝ) : ℂ) * bochnerFourierReal 0 ξ) 2 volume := by
    refine (Lp.memLp (0 : Lp ℂ 2 volume)).ae_eq ?_
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))] with ξ hξ
    rw [hξ]
    simp [bochnerFourierReal_zero]
  rw [fracHalfLaplacian, dite_eq_left hmem]
  have hlp : hmem.toLp _ = 0 := by
    apply Lp.ext_iff.mpr
    filter_upwards [hmem.coeFn_toLp,
      Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))] with ξ h1 h2
    rw [h1, h2]
    simp [bochnerFourierReal_zero]
  rw [hlp, map_zero]

theorem fracHalfLaplacian_add {s : ℝ} (hs : 0 ≤ s)
    {u v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))}
    (hu : MemHs s u) (hv : MemHs s v) :
    fracHalfLaplacian s (u + v) = fracHalfLaplacian s u + fracHalfLaplacian s v := by
  have huv : MemHs s (u + v) := Submodule.add_mem _ hu hv
  apply (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin N)) ℂ).injective
  rw [map_add]
  apply Lp.ext_iff.mpr
  filter_upwards [coeFn_bochner_fracHalfLaplacian_ae hs huv,
    coeFn_bochner_fracHalfLaplacian_ae hs hu,
    coeFn_bochner_fracHalfLaplacian_ae hs hv,
    Lp.coeFn_add (Lp.bochnerPlancherelEquiv _ ℂ (fracHalfLaplacian s u))
      (Lp.bochnerPlancherelEquiv _ ℂ (fracHalfLaplacian s v)),
    Lp.coeFn_add (bochnerFourierReal u) (bochnerFourierReal v)] with ξ h1 h2 h3 h4 h5
  rw [h1, h4, Pi.add_apply, h2, h3, bochnerFourierReal_add, h5, Pi.add_apply]
  ring

theorem fracHalfLaplacian_smul {s : ℝ} (hs : 0 ≤ s) (c : ℝ)
    {u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))} (hu : MemHs s u) :
    fracHalfLaplacian s (c • u) = c • fracHalfLaplacian s u := by
  have hcu : MemHs s (c • u) := Submodule.smul_mem _ c hu
  apply (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin N)) ℂ).injective
  change (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin N)) ℂ) (fracHalfLaplacian s (c • u)) =
    (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin N)) ℂ) ((c : ℂ) • fracHalfLaplacian s u)
  rw [(Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin N)) ℂ).map_smul]
  apply Lp.ext_iff.mpr
  filter_upwards [coeFn_bochner_fracHalfLaplacian_ae hs hcu,
    coeFn_bochner_fracHalfLaplacian_ae hs hu,
    Lp.coeFn_smul (c : ℂ) (Lp.bochnerPlancherelEquiv _ ℂ (fracHalfLaplacian s u)),
    Lp.coeFn_smul (c : ℂ) (bochnerFourierReal u)] with ξ h1 h2 h3 h4
  rw [h1, h3, Pi.smul_apply, h2, bochnerFourierReal_smul, h4, Pi.smul_apply, smul_eq_mul]
  ring

/-- Fractional Dirichlet form `⟪(-Δ)^{s/2} u, (-Δ)^{s/2} v⟫_{L²}` for `u, v ∈ H^s(ℝ^N)`. -/
def fracDirichletForm (s : ℝ)
    (u v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))) : ℝ :=
  inner ℝ (fracHalfLaplacian s u) (fracHalfLaplacian s v)

theorem fracDirichletForm_symm (s : ℝ)
    (u v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    fracDirichletForm s u v = fracDirichletForm s v u :=
  real_inner_comm _ _

theorem fracDirichletForm_self_nonneg (s : ℝ)
    (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    0 ≤ fracDirichletForm s u u :=
  real_inner_self_nonneg

theorem fracDirichletForm_self_eq_norm_sq (s : ℝ)
    (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    fracDirichletForm s u u = ‖fracHalfLaplacian s u‖ ^ 2 :=
  real_inner_self_eq_norm_sq _

/-- Plancherel integral identity for the fractional gradient energy:
`∫_{\mathbb{R}^N} |(-Δ)^{s/2} u|^2 dx = ∫_{\mathbb{R}^N} ‖ξ‖^{2s} |𝓕_B u(ξ)|^2 dξ`. -/
theorem fracDirichletForm_self_eq_integral {s : ℝ} (hs : 0 ≤ s)
    {u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))} (hu : MemHs s u) :
    fracDirichletForm s u u =
      ∫ ξ : EuclideanSpace ℝ (Fin N), ‖ξ‖ ^ (2 * s) * ‖bochnerFourierReal u ξ‖ ^ 2 := by
  rw [fracDirichletForm_self_eq_norm_sq,
    ← (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin N)) ℂ).norm_map,
    ← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_bochner_fracHalfLaplacian_ae hs hu] with ξ hξ
  rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg ξ) s),
    mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg ξ), Nat.cast_ofNat,
    mul_comm s 2]

/-- Plancherel bilinear integral identity for the fractional Dirichlet form:
`⟪(-Δ)^{s/2} u, (-Δ)^{s/2} v⟫ = ∫_{\mathbb{R}^N} ‖ξ‖^{2s} ⟪𝓕_B u(ξ), 𝓕_B v(ξ)⟫_ℝ dξ`. -/
theorem fracDirichletForm_eq_integral {s : ℝ} (hs : 0 ≤ s)
    {u v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))}
    (hu : MemHs s u) (hv : MemHs s v) :
    fracDirichletForm s u v =
      ∫ ξ : EuclideanSpace ℝ (Fin N),
        ‖ξ‖ ^ (2 * s) * inner ℝ (bochnerFourierReal u ξ) (bochnerFourierReal v ξ) := by
  have hpol : fracDirichletForm s u v =
      (1 / 2) * (fracDirichletForm s (u + v) (u + v) -
        fracDirichletForm s u u - fracDirichletForm s v v) := by
    simp only [fracDirichletForm, fracHalfLaplacian_add hs hu hv, inner_add_left,
      inner_add_right, real_inner_comm]
    ring
  rw [hpol, fracDirichletForm_self_eq_integral hs (Submodule.add_mem _ hu hv),
    fracDirichletForm_self_eq_integral hs hu, fracDirichletForm_self_eq_integral hs hv]
  have hint_of : ∀ w : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N))), MemHs s w →
      Integrable (fun ξ : EuclideanSpace ℝ (Fin N) ↦
        ‖ξ‖ ^ (2 * s) * ‖bochnerFourierReal w ξ‖ ^ 2) volume := by
    intro w hw
    have hmem := ((memHs_iff_memLp_rpow_mul_bochnerFourier hs w).mp hw).integrable_norm_rpow
      two_pos.ne' ENNReal.ofNat_ne_top
    refine hmem.congr (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg ξ) s), mul_pow,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg ξ), Nat.cast_ofNat, mul_comm s 2]
  have hint_uv := hint_of (u + v) (Submodule.add_mem _ hu hv)
  have hint_u := hint_of u hu
  have hint_v := hint_of v hv
  have hsub1 :
      (∫ ξ : EuclideanSpace ℝ (Fin N), ‖ξ‖ ^ (2 * s) * ‖bochnerFourierReal (u + v) ξ‖ ^ 2) -
      (∫ ξ : EuclideanSpace ℝ (Fin N), ‖ξ‖ ^ (2 * s) * ‖bochnerFourierReal u ξ‖ ^ 2) =
      ∫ ξ : EuclideanSpace ℝ (Fin N),
        ‖ξ‖ ^ (2 * s) * ‖bochnerFourierReal (u + v) ξ‖ ^ 2 -
          ‖ξ‖ ^ (2 * s) * ‖bochnerFourierReal u ξ‖ ^ 2 :=
    (integral_sub hint_uv hint_u).symm
  have hsub2 :
      (∫ ξ : EuclideanSpace ℝ (Fin N),
        ‖ξ‖ ^ (2 * s) * ‖bochnerFourierReal (u + v) ξ‖ ^ 2 -
          ‖ξ‖ ^ (2 * s) * ‖bochnerFourierReal u ξ‖ ^ 2) -
      (∫ ξ : EuclideanSpace ℝ (Fin N), ‖ξ‖ ^ (2 * s) * ‖bochnerFourierReal v ξ‖ ^ 2) =
      ∫ ξ : EuclideanSpace ℝ (Fin N),
        (‖ξ‖ ^ (2 * s) * ‖bochnerFourierReal (u + v) ξ‖ ^ 2 -
          ‖ξ‖ ^ (2 * s) * ‖bochnerFourierReal u ξ‖ ^ 2) -
          ‖ξ‖ ^ (2 * s) * ‖bochnerFourierReal v ξ‖ ^ 2 :=
    (integral_sub (hint_uv.sub hint_u) hint_v).symm
  rw [hsub1, hsub2, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add (bochnerFourierReal u) (bochnerFourierReal v)] with ξ hξ
  rw [bochnerFourierReal_add, hξ, Pi.add_apply, norm_add_sq_real]
  ring

theorem fracDirichletForm_add_left {s : ℝ} (hs : 0 ≤ s)
    {u₁ u₂ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))}
    (hu₁ : MemHs s u₁) (hu₂ : MemHs s u₂)
    (v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    fracDirichletForm s (u₁ + u₂) v = fracDirichletForm s u₁ v + fracDirichletForm s u₂ v := by
  simp only [fracDirichletForm, fracHalfLaplacian_add hs hu₁ hu₂, inner_add_left]

theorem fracDirichletForm_smul_left {s : ℝ} (hs : 0 ≤ s) (c : ℝ)
    {u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))} (hu : MemHs s u)
    (v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    fracDirichletForm s (c • u) v = c * fracDirichletForm s u v := by
  simp only [fracDirichletForm, fracHalfLaplacian_smul hs c hu, inner_smul_left,
    RCLike.conj_to_real]

end FractionalSobolev

/-! ### Weighted Fractional Sobolev Hilbert Space $W$ -/

section WeightedSpace

/-- The weighted fractional Sobolev space
`W = {u ∈ H^s(ℝ^N) : ∫_{ℝ^N} |x|^2 u^2 dx < +∞}`. -/
@[ext]
structure WeightedHs (N : ℕ) (s : ℝ) where
  /-- Underlying real `L²(ℝ^N; ℝ)` function. -/
  val : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))
  /-- Membership in `H^s(ℝ^N)`. -/
  mem_sobolev : val ∈ realSobolevSubmodule (EuclideanSpace ℝ (Fin N)) s 2
  /-- Finiteness of the harmonic-potential second moment `∫ ‖x‖² u(x)² dx`. -/
  integrable_weight_sq :
    Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ 2 * (val x) ^ 2) volume

namespace WeightedHs

variable {N : ℕ} {s : ℝ}

/-- Harmonic potential energy `∫_{ℝ^N} ‖x‖² u(x)² dx`. -/
def potentialEnergy (u : WeightedHs N s) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin N), ‖x‖ ^ 2 * (u.val x) ^ 2

theorem potentialEnergy_def (u : WeightedHs N s) :
    u.potentialEnergy = ∫ x : EuclideanSpace ℝ (Fin N), ‖x‖ ^ 2 * (u.val x) ^ 2 := by
  rfl

/-- `L²(ℝ^N)` mass `∫_{ℝ^N} u(x)² dx`. -/
def mass (u : WeightedHs N s) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin N), (u.val x) ^ 2

theorem mass_def (u : WeightedHs N s) :
    u.mass = ∫ x : EuclideanSpace ℝ (Fin N), (u.val x) ^ 2 := by
  rfl

theorem mass_eq_norm_sq (u : WeightedHs N s) : u.mass = ‖u.val‖ ^ 2 := by
  rw [mass, ← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [Real.norm_eq_abs, sq_abs]

theorem mass_nonneg (u : WeightedHs N s) : 0 ≤ u.mass :=
  integral_nonneg fun _ ↦ sq_nonneg _

theorem potentialEnergy_nonneg (u : WeightedHs N s) : 0 ≤ u.potentialEnergy :=
  integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Fractional kinetic energy `∫_{ℝ^N} |(-Δ)^{s/2} u|^2 dx`. -/
def kineticEnergy (u : WeightedHs N s) : ℝ :=
  fracDirichletForm s u.val u.val

theorem kineticEnergy_def (u : WeightedHs N s) :
    u.kineticEnergy = fracDirichletForm s u.val u.val := by
  rfl

theorem kineticEnergy_nonneg (u : WeightedHs N s) : 0 ≤ u.kineticEnergy :=
  fracDirichletForm_self_nonneg s u.val

theorem integrable_weight_mul (u v : WeightedHs N s) :
    Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ 2 * (u.val x * v.val x)) volume := by
  have hsum : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      ‖x‖ ^ 2 * (u.val x) ^ 2 + ‖x‖ ^ 2 * (v.val x) ^ 2) volume :=
    u.integrable_weight_sq.add v.integrable_weight_sq
  have hmeas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ 2 * (u.val x * v.val x)) volume := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ 2) := by fun_prop
    exact hcont.aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable u.val).mul (Lp.aestronglyMeasurable v.val))
  refine hsum.mono' hmeas (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul]
  have hab : |u.val x| * |v.val x| ≤ (u.val x) ^ 2 + (v.val x) ^ 2 := by
    nlinarith [sq_nonneg (|u.val x| - |v.val x|), sq_abs (u.val x), sq_abs (v.val x)]
  have hmul := mul_le_mul_of_nonneg_left hab (sq_nonneg ‖x‖)
  linarith [mul_add (‖x‖ ^ 2) ((u.val x) ^ 2) ((v.val x) ^ 2)]

instance : Zero (WeightedHs N s) where
  zero :=
    { val := 0
      mem_sobolev := Submodule.zero_mem _
      integrable_weight_sq := by
        refine (integrable_zero _ _ volume).congr ?_
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))] with x hx
        rw [hx]
        simp }

instance : Add (WeightedHs N s) where
  add u v :=
    { val := u.val + v.val
      mem_sobolev := Submodule.add_mem _ u.mem_sobolev v.mem_sobolev
      integrable_weight_sq := by
        have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
            2 * (‖x‖ ^ 2 * (u.val x) ^ 2) + 2 * (‖x‖ ^ 2 * (v.val x) ^ 2)) volume :=
          (u.integrable_weight_sq.const_mul 2).add (v.integrable_weight_sq.const_mul 2)
        have hmeas : AEStronglyMeasurable
            (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ 2 * ((u.val + v.val) x) ^ 2) volume := by
          have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ 2) := by fun_prop
          exact hcont.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable _).pow 2)
        refine hdom.mono' hmeas ?_
        filter_upwards [Lp.coeFn_add u.val v.val] with x hx
        rw [Real.norm_of_nonneg (by positivity), hx, Pi.add_apply]
        nlinarith [sq_nonneg (u.val x - v.val x), sq_nonneg ‖x‖] }

instance : Neg (WeightedHs N s) where
  neg u :=
    { val := -u.val
      mem_sobolev := Submodule.neg_mem _ u.mem_sobolev
      integrable_weight_sq := by
        refine u.integrable_weight_sq.congr ?_
        filter_upwards [Lp.coeFn_neg u.val] with x hx
        rw [hx]
        simp }

instance : Sub (WeightedHs N s) where
  sub u v := u + -v

instance : SMul ℝ (WeightedHs N s) where
  smul c u :=
    { val := c • u.val
      mem_sobolev := Submodule.smul_mem _ c u.mem_sobolev
      integrable_weight_sq := by
        refine (u.integrable_weight_sq.const_mul (c ^ 2)).congr ?_
        filter_upwards [Lp.coeFn_smul c u.val] with x hx
        simp only [hx, Pi.smul_apply, smul_eq_mul]
        ring }

@[simp] theorem val_zero : (0 : WeightedHs N s).val = 0 := rfl
@[simp] theorem val_add (u v : WeightedHs N s) : (u + v).val = u.val + v.val := rfl
@[simp] theorem val_neg (u : WeightedHs N s) : (-u).val = -u.val := rfl
@[simp] theorem val_sub (u v : WeightedHs N s) : (u - v).val = u.val - v.val :=
  (sub_eq_add_neg u.val v.val).symm
@[simp] theorem val_smul (c : ℝ) (u : WeightedHs N s) : (c • u).val = c • u.val := rfl

instance : AddCommGroup (WeightedHs N s) where
  add_assoc a b c := by ext1; exact add_assoc a.val b.val c.val
  zero_add a := by ext1; exact zero_add a.val
  add_zero a := by ext1; exact add_zero a.val
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext1; exact neg_add_cancel a.val
  add_comm a b := by ext1; exact add_comm a.val b.val
  sub_eq_add_neg _ _ := rfl

instance : Module ℝ (WeightedHs N s) where
  one_smul a := by ext1; exact one_smul ℝ a.val
  mul_smul c d a := by ext1; exact mul_smul c d a.val
  smul_zero c := by ext1; exact smul_zero c
  smul_add c a b := by ext1; exact smul_add c a.val b.val
  add_smul c d a := by ext1; exact add_smul c d a.val
  zero_smul a := by ext1; exact zero_smul ℝ a.val

/-- Hilbert inner product on `WeightedHs N s`:
`⟪u, v⟫_W = ∫ (-Δ)^{s/2}u · (-Δ)^{s/2}v + ∫ ‖x‖² u v + ∫ u v`. -/
instance : Inner ℝ (WeightedHs N s) where
  inner u v :=
    fracDirichletForm s u.val v.val +
      (∫ x : EuclideanSpace ℝ (Fin N), ‖x‖ ^ 2 * (u.val x * v.val x)) +
      inner ℝ u.val v.val

theorem inner_eq (u v : WeightedHs N s) :
    ⟪u, v⟫_ℝ =
      fracDirichletForm s u.val v.val +
        (∫ x : EuclideanSpace ℝ (Fin N), ‖x‖ ^ 2 * (u.val x * v.val x)) +
        inner ℝ u.val v.val :=
  rfl

theorem inner_self_eq (u : WeightedHs N s) :
    ⟪u, u⟫_ℝ = u.kineticEnergy + u.potentialEnergy + u.mass := by
  rw [inner_eq, kineticEnergy, potentialEnergy, mass_eq_norm_sq, real_inner_self_eq_norm_sq]
  simp only [sq]

section HilbertStructure

theorem conj_inner_symm_aux (u v : WeightedHs N s) :
    starRingEnd ℝ ⟪v, u⟫_ℝ = ⟪u, v⟫_ℝ := by
  simp only [RCLike.conj_to_real, inner_eq, fracDirichletForm_symm, real_inner_comm]
  congr 2
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  ring

theorem re_inner_nonneg_aux (u : WeightedHs N s) :
    0 ≤ RCLike.re ⟪u, u⟫_ℝ := by
  rw [RCLike.re_to_real, inner_self_eq]
  linarith [u.kineticEnergy_nonneg, u.potentialEnergy_nonneg, u.mass_nonneg]

theorem add_left_aux (hs : 0 ≤ s) (u₁ u₂ v : WeightedHs N s) :
    ⟪u₁ + u₂, v⟫_ℝ = ⟪u₁, v⟫_ℝ + ⟪u₂, v⟫_ℝ := by
  simp only [inner_eq, val_add, fracDirichletForm_add_left hs u₁.mem_sobolev u₂.mem_sobolev,
    inner_add_left]
  have h1 := u₁.integrable_weight_mul v
  have h2 := u₂.integrable_weight_mul v
  have hint : (∫ x : EuclideanSpace ℝ (Fin N), ‖x‖ ^ 2 * ((u₁.val + u₂.val) x * v.val x)) =
      (∫ x : EuclideanSpace ℝ (Fin N), ‖x‖ ^ 2 * (u₁.val x * v.val x)) +
        ∫ x : EuclideanSpace ℝ (Fin N), ‖x‖ ^ 2 * (u₂.val x * v.val x) := by
    rw [← integral_add h1 h2]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add u₁.val u₂.val] with x hx
    rw [hx, Pi.add_apply]
    ring
  rw [hint]
  ring

theorem smul_left_aux (hs : 0 ≤ s) (c : ℝ) (u v : WeightedHs N s) :
    ⟪c • u, v⟫_ℝ = starRingEnd ℝ c * ⟪u, v⟫_ℝ := by
  simp only [inner_eq, val_smul, fracDirichletForm_smul_left hs c u.mem_sobolev,
    inner_smul_left, RCLike.conj_to_real]
  have hint : (∫ x : EuclideanSpace ℝ (Fin N), ‖x‖ ^ 2 * ((c • u.val) x * v.val x)) =
      c * ∫ x : EuclideanSpace ℝ (Fin N), ‖x‖ ^ 2 * (u.val x * v.val x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c u.val] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hint]
  ring

theorem definite_aux (u : WeightedHs N s) (h : ⟪u, u⟫_ℝ = 0) : u = 0 := by
  rw [inner_self_eq] at h
  have hm : u.mass = 0 := by
    linarith [u.kineticEnergy_nonneg, u.potentialEnergy_nonneg, u.mass_nonneg]
  rw [mass_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hm
  ext1
  exact hm

instance instNormedAddCommGroup [Fact (0 ≤ s)] : NormedAddCommGroup (WeightedHs N s) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (WeightedHs N s) _ _ _
    { inner := fun u v ↦ ⟪u, v⟫_ℝ
      conj_inner_symm := conj_inner_symm_aux
      re_inner_nonneg := re_inner_nonneg_aux
      add_left := add_left_aux Fact.out
      smul_left := fun u v c ↦ smul_left_aux Fact.out c u v
      definite := definite_aux }

instance instInnerProductSpace [Fact (0 ≤ s)] : InnerProductSpace ℝ (WeightedHs N s) :=
  InnerProductSpace.ofCore
    { inner := fun u v ↦ ⟪u, v⟫_ℝ
      conj_inner_symm := conj_inner_symm_aux
      re_inner_nonneg := re_inner_nonneg_aux
      add_left := add_left_aux Fact.out
      smul_left := fun u v c ↦ smul_left_aux Fact.out c u v }

theorem norm_sq_eq [Fact (0 ≤ s)] (u : WeightedHs N s) :
    ‖u‖ ^ 2 = u.kineticEnergy + u.potentialEnergy + u.mass := by
  rw [← real_inner_self_eq_norm_sq u, inner_self_eq]

/-- Every Schwartz function `f ∈ 𝓢(ℝ^N, ℝ)` belongs to `WeightedHs N s`. -/
def ofSchwartz (f : 𝓢(EuclideanSpace ℝ (Fin N), ℝ)) : WeightedHs N s where
  val := f.toLp 2 volume
  mem_sobolev := by
    rw [mem_realSobolevSubmodule]
    change MemSobolev s 2 ((toComplexL2 (f.toLp 2 volume) : Lp ℂ 2 volume) :
      𝓢'(EuclideanSpace ℝ (Fin N), ℂ))
    have hcomp : ((toComplexL2 (f.toLp 2 volume) : Lp ℂ 2 volume) :
        𝓢'(EuclideanSpace ℝ (Fin N), ℂ)) =
        ((SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) f :
          𝓢(EuclideanSpace ℝ (Fin N), ℂ)) : 𝓢'(EuclideanSpace ℝ (Fin N), ℂ)) := by
      rw [← Lp.toTemperedDistribution_toLp_eq (p := 2)]
      ext φ
      rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_toComplexL2_ae (f.toLp 2 volume),
        f.coeFn_toLp (p := 2) (μ := volume),
        (SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) f).coeFn_toLp
          (p := 2) (μ := volume)] with x hx1 hx2 hx3
      simp [hx1, hx2, hx3]
    rw [hcomp]
    exact SchwartzMap.memSobolev _
  integrable_weight_sq := by
    obtain ⟨C, _, hC⟩ := f.decay 0 0
    have hpow : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ 2 * ‖f x‖) volume :=
      f.integrable_pow_mul volume 2
    have hprod : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
        (‖x‖ ^ 2 * ‖f x‖) * ‖f x‖) volume :=
      hpow.mul_bdd f.continuous.norm.aestronglyMeasurable
        (.of_forall fun x ↦ by
          have hx := hC x
          simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hx
          simpa using hx)
    refine hprod.congr ?_
    filter_upwards [f.coeFn_toLp (p := 2) (μ := volume)] with x hx
    rw [hx, Real.norm_eq_abs]
    nlinarith [sq_abs (f x)]

theorem coeFn_ofSchwartz_ae (f : 𝓢(EuclideanSpace ℝ (Fin N), ℝ)) :
    ((ofSchwartz (s := s) f).val : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume] f :=
  f.coeFn_toLp (p := 2) (μ := volume)

/-- Standard real Gaussian `x ↦ exp (-‖x‖²)` as a Schwartz function on `ℝ^N`. -/
def gaussianSchwartz (N : ℕ) : 𝓢(EuclideanSpace ℝ (Fin N), ℝ) :=
  SchwartzMap.postcompCLM Complex.reCLM (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin N))
    (b := 1) (by norm_num))

@[simp]
theorem gaussianSchwartz_apply (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    gaussianSchwartz N x = Real.exp (-‖x‖ ^ 2) := by
  simp only [gaussianSchwartz, SchwartzMap.postcompCLM_apply, Complex.reCLM_apply,
    SchwartzMap.gaussian_apply]
  rw [neg_one_mul, ← Complex.ofReal_pow, ← Complex.ofReal_neg, Complex.exp_ofReal_re]

/-- Standard real Gaussian `x ↦ exp (-‖x‖²)` inside `WeightedHs N s`. -/
def gaussian (N : ℕ) (s : ℝ) : WeightedHs N s :=
  ofSchwartz (gaussianSchwartz N)

theorem coeFn_gaussian_ae (N : ℕ) (s : ℝ) :
    ((gaussian N s).val : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume]
      fun x ↦ Real.exp (-‖x‖ ^ 2) := by
  filter_upwards [coeFn_ofSchwartz_ae (s := s) (gaussianSchwartz N)] with x hx
  dsimp only [gaussian]
  rw [hx, gaussianSchwartz_apply]

/-- The Gaussian witness `gaussian N s` has strictly positive `L²` mass. -/
theorem mass_gaussian_pos (N : ℕ) (s : ℝ) : 0 < (gaussian N s).mass := by
  rw [mass]
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ ((gaussian N s).val x) ^ 2) volume :=
    (Lp.memLp (gaussian N s).val).integrable_sq
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _) hint]
  have hsupp : Function.support (fun x : EuclideanSpace ℝ (Fin N) ↦ ((gaussian N s).val x) ^ 2)
      =ᵐ[volume] (univ : Set (EuclideanSpace ℝ (Fin N))) := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [coeFn_gaussian_ae N s] with x hx
    simp [hx, (Real.exp_pos _).ne']
  rw [measure_congr hsupp]
  exact Measure.measure_univ_pos.mpr (NeZero.ne volume)

theorem gaussian_ne_zero (N : ℕ) (s : ℝ) : gaussian N s ≠ 0 := by
  intro h
  have hm := mass_gaussian_pos N s
  rw [h, mass, val_zero] at hm
  have hz : (∫ x : EuclideanSpace ℝ (Fin N),
      ((0 : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))) x) ^ 2) = 0 := by
    refine Eq.trans (integral_congr_ae ?_) (integral_zero _ ℝ)
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin N)))] with x hx
    rw [hx]
    simp
  linarith

/-- In every nontrivial dimension `N ≥ 1`, the Gaussian witness has strictly positive harmonic
potential energy `∫ ‖x‖² exp (-2‖x‖²) dx > 0`. -/
theorem potentialEnergy_gaussian_pos {N : ℕ} (hN : 1 ≤ N) (s : ℝ) :
    0 < (gaussian N s).potentialEnergy := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := by
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    infer_instance
  rw [potentialEnergy, integral_pos_iff_support_of_nonneg
    (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (gaussian N s).integrable_weight_sq]
  have hsupp : Function.support
      (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ 2 * ((gaussian N s).val x) ^ 2)
      =ᵐ[volume] ({(0 : EuclideanSpace ℝ (Fin N))}ᶜ : Set (EuclideanSpace ℝ (Fin N))) := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [coeFn_gaussian_ae N s] with x hx
    simp [hx, (Real.exp_pos _).ne']
  rw [measure_congr hsupp]
  exact isOpen_ne.measure_pos volume ⟨(WithLp.equiv 2 (Fin N → ℝ)).symm fun _ ↦ 1, fun h ↦ by
    have := congrFun (congrArg (WithLp.equiv 2 (Fin N → ℝ)) h) ⟨0, hN⟩
    simp at this⟩

end HilbertStructure

section HarmonicBridge

/-- Canonical embedding into
`PaperLib.RealFracSobolev.HarmonicFracSobolev (EuclideanSpace ℝ (Fin N)) hs` (`0 < s`). -/
@[expose]
def toHarmonic {s : ℝ} (hs : 0 < s) (u : WeightedHs N s) :
    PaperLib.RealFracSobolev.HarmonicFracSobolev (EuclideanSpace ℝ (Fin N)) hs where
  toFracSobolev := ⟨u.val, mem_realSobolevSubmodule.mp u.mem_sobolev⟩
  integrable_potential_sq := u.integrable_weight_sq

/-- Inverse map from `PaperLib.RealFracSobolev.HarmonicFracSobolev (EuclideanSpace ℝ (Fin N)) hs`
to `WeightedHs N s`. -/
@[expose]
def ofHarmonic {s : ℝ} {hs : 0 < s}
    (w : PaperLib.RealFracSobolev.HarmonicFracSobolev (EuclideanSpace ℝ (Fin N)) hs) :
    WeightedHs N s where
  val := w.toFracSobolev.toLp
  mem_sobolev := w.toFracSobolev.mem_realSobolevSubmodule
  integrable_weight_sq := w.integrable_potential_sq

@[simp]
theorem toLp_toHarmonic {s : ℝ} (hs : 0 < s) (u : WeightedHs N s) :
    (u.toHarmonic hs).toFracSobolev.toLp = u.val := rfl

@[simp]
theorem val_ofHarmonic {s : ℝ} {hs : 0 < s}
    (w : PaperLib.RealFracSobolev.HarmonicFracSobolev (EuclideanSpace ℝ (Fin N)) hs) :
    (ofHarmonic w).val = w.toFracSobolev.toLp := rfl

@[simp]
theorem ofHarmonic_toHarmonic {s : ℝ} (hs : 0 < s) (u : WeightedHs N s) :
    ofHarmonic (u.toHarmonic hs) = u := rfl

@[simp]
theorem toHarmonic_ofHarmonic {s : ℝ} {hs : 0 < s}
    (w : PaperLib.RealFracSobolev.HarmonicFracSobolev (EuclideanSpace ℝ (Fin N)) hs) :
    (ofHarmonic w).toHarmonic hs = w := rfl

@[simp]
theorem toHarmonic_zero {s : ℝ} (hs : 0 < s) :
    (0 : WeightedHs N s).toHarmonic hs = 0 := rfl

@[simp]
theorem ofHarmonic_zero {s : ℝ} (hs : 0 < s) :
    ofHarmonic (0 : PaperLib.RealFracSobolev.HarmonicFracSobolev (EuclideanSpace ℝ (Fin N)) hs) =
      0 := rfl

@[simp]
theorem ofHarmonic_neg {s : ℝ} {hs : 0 < s}
    (w : PaperLib.RealFracSobolev.HarmonicFracSobolev (EuclideanSpace ℝ (Fin N)) hs) :
    ofHarmonic (-w) = -ofHarmonic w := rfl

@[simp]
theorem harmonicPotentialEnergy_toHarmonic {s : ℝ} (hs : 0 < s) (u : WeightedHs N s) :
    PaperLib.RealFracSobolev.harmonicPotentialEnergy (u.toHarmonic hs) = u.potentialEnergy := by
  rfl

@[simp]
theorem harmonicMass_toHarmonic {s : ℝ} (hs : 0 < s) (u : WeightedHs N s) :
    PaperLib.RealFracSobolev.harmonicMass (u.toHarmonic hs) = u.mass := by
  rfl

/-- Exact equality of angular-frequency `kineticEnergy` on `WeightedHs N s` and ordinary-frequency
`harmonicKineticEnergy` on `HarmonicFracSobolev` via Haar scaling `ξ = (2π) • η`. -/
@[simp]
theorem harmonicKineticEnergy_toHarmonic {s : ℝ} (hs : 0 < s) (u : WeightedHs N s) :
    PaperLib.RealFracSobolev.harmonicKineticEnergy (u.toHarmonic hs) = u.kineticEnergy := by
  let E := EuclideanSpace ℝ (Fin N)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hc_pos : (0 : ℝ) < (2 * Real.pi)⁻¹ := inv_pos.mpr h2pi_pos
  have hc_ne : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := hc_pos.ne'
  rw [PaperLib.RealFracSobolev.harmonicKineticEnergy_def,
    PaperLib.RealFracSobolev.fracSeminormSq_eq_integral hs.le,
    kineticEnergy_def, fracDirichletForm_self_eq_integral hs.le u.mem_sobolev]
  let F : Lp ℂ 2 (volume : Measure E) := (u.toHarmonic hs).toFracSobolev.fourierLp
  have hF_eq : F = Lp.fourierTransformₗᵢ E ℂ (toComplexL2 u.val) := by
    rw [show F = (u.toHarmonic hs).toFracSobolev.fourierLp from rfl,
      PaperLib.RealFracSobolev.fourierLp_def, toLp_toHarmonic]
    rfl
  let g : E → ℝ := fun η ↦ (2 * Real.pi * ‖η‖) ^ (2 * s) * ‖F η‖ ^ 2
  have hae : (fun ξ : E ↦ ‖ξ‖ ^ (2 * s) * ‖bochnerFourierReal u.val ξ‖ ^ 2) =ᵐ[volume]
      fun ξ : E ↦ ((2 * Real.pi)⁻¹) ^ (N : ℝ) * g ((2 * Real.pi)⁻¹ • ξ) := by
    filter_upwards [bochnerFourierReal_ae_eq_dilate_fourier u.val] with ξ hξ
    dsimp only [E, g]
    rw [hF_eq, hξ, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, norm_smul,
      Real.norm_of_nonneg hc_pos.le, mul_inv_cancel_left₀ h2pi_pos.ne']
    have hp1 : (((2 * Real.pi)⁻¹) ^ ((N : ℝ) / 2)) ^ 2 = ((2 * Real.pi)⁻¹) ^ (N : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hc_pos.le]; congr 1; ring
    rw [hp1]; ring
  let e : E ≃ᵐ E := (Homeomorph.smulOfNeZero (2 * Real.pi)⁻¹ hc_ne).toMeasurableEquiv
  have hmap : Measure.map e volume =
      ENNReal.ofReal ((2 * Real.pi) ^ (N : ℝ)) • (volume : Measure E) := by
    have h1 : Measure.map e volume = Measure.map (fun x : E ↦ (2 * Real.pi)⁻¹ • x) volume := rfl
    rw [h1, Measure.map_addHaar_smul volume hc_ne, finrank_euclideanSpace_fin]
    congr 1
    rw [abs_inv, abs_pow, abs_inv, abs_of_pos h2pi_pos, inv_pow, inv_inv, Real.rpow_natCast]
  have hchg : (∫ ξ : E, g ((2 * Real.pi)⁻¹ • ξ)) = (2 * Real.pi) ^ (N : ℝ) * ∫ η : E, g η := by
    calc (∫ ξ : E, g ((2 * Real.pi)⁻¹ • ξ)) = ∫ ξ : E, g (e ξ) := rfl
      _ = ∫ η : E, g η ∂(Measure.map e volume) := (integral_map_equiv e g).symm
      _ = ∫ η : E, g η ∂(ENNReal.ofReal ((2 * Real.pi) ^ (N : ℝ)) • (volume : Measure E)) := by
            rw [hmap]
      _ = (2 * Real.pi) ^ (N : ℝ) * ∫ η : E, g η := by
            rw [integral_smul_measure, ENNReal.toReal_ofReal (Real.rpow_nonneg h2pi_pos.le _),
              smul_eq_mul]
  rw [integral_congr_ae hae, integral_const_mul, hchg, ← mul_assoc,
    ← Real.mul_rpow hc_pos.le h2pi_pos.le, inv_mul_cancel₀ h2pi_pos.ne', Real.one_rpow, one_mul]

/-- Isometric Hilbert equivalence between `WeightedHs N s` and
`PaperLib.RealFracSobolev.HarmonicFracSobolev (EuclideanSpace ℝ (Fin N)) hs` (`0 < s`). -/
@[expose]
def equivHarmonicFracSobolev {s : ℝ} (hs : 0 < s) [Fact (0 ≤ s)] :
    WeightedHs N s ≃ₗᵢ[ℝ]
      PaperLib.RealFracSobolev.HarmonicFracSobolev (EuclideanSpace ℝ (Fin N)) hs where
  toFun := toHarmonic hs
  invFun := ofHarmonic
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' u := by
    have hsq : ‖toHarmonic hs u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [PaperLib.RealFracSobolev.norm_sq_eq_harmonic, norm_sq_eq,
        harmonicKineticEnergy_toHarmonic, harmonicPotentialEnergy_toHarmonic,
        harmonicMass_toHarmonic]
    exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg u))
      (le_of_sq_le_sq hsq.ge (norm_nonneg _))

/-- Bilinear Schrödinger form agreement between `WeightedHs N s` and `HarmonicFracSobolev`. -/
theorem harmonicSchrodingerForm_toHarmonic {s : ℝ} (hs : 0 < s) (u v : WeightedHs N s) :
    PaperLib.RealFracSobolev.harmonicSchrodingerForm (u.toHarmonic hs) (v.toHarmonic hs) =
      fracDirichletForm s u.val v.val +
        ∫ x : EuclideanSpace ℝ (Fin N), ‖x‖ ^ 2 * (u.val x * v.val x) := by
  have : Fact (0 ≤ s) := ⟨hs.le⟩
  have hinner := (equivHarmonicFracSobolev (N := N) hs).inner_map_map u v
  change ⟪u.toHarmonic hs, v.toHarmonic hs⟫_ℝ = ⟪u, v⟫_ℝ at hinner
  rw [PaperLib.RealFracSobolev.inner_eq_harmonicSchrodingerForm_add, inner_eq,
    toLp_toHarmonic, toLp_toHarmonic] at hinner
  linarith

end HarmonicBridge

end WeightedHs

end WeightedSpace

end Papers.arxiv_2209_05389
