module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Senbao Jiang, Xiaofan Li, "A Modified Trapezoidal Rule for a Class of Weakly Singular Integrals
in n Dimensions", arXiv:2208.09753 (v1), https://arxiv.org/abs/2208.09753. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2208_09753.SpectralWeights

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Fourier Mode Asymptotic Estimate

This module proves the mode-by-mode Fourier approximation estimate underlying the asymptotic
quadrature error theorem for the modified trapezoidal rule on `ℝⁿ`:

For a weakly singular kernel `s`, multi-index `ξ`, regularity order
`N > max (p + 1 + s.δ + |ξ|₁) n`, and a test function `g` with rapid polynomial derivative decay
(`HasPolyDecayDeriv N g`, covering both `C_c^N` and Schwartz `𝓢(ℝⁿ, ℝ)`) whose multi-index partial
derivatives of orders `1 ≤ |α|₁ ≤ p` vanish at the origin, there exists `C > 0` such that for all
`h > 0` and all `k ∈ ℤⁿ \ {0}` with `k_j = maxCoordAbs k s.n_pos = max_l |k_l|`:

`‖I_ξ(h, k) - g(0) W(ξ, k) h^(|ξ|₁ + s.δ) (2π k_j)^{-N}‖ ≤ C ‖k‖^{-N} h^(p + 1 + s.δ + |ξ|₁)`.

## Main declarations

* `posSpectralWeight`, `posSpectralWeight_mul_inv_pow_eq`,
  `exists_uniform_bound_posSpectralWeight`: sign-adjusted spectral weight `W(ξ, k)` independent of
  `h` and `g`, paired with the positive supremum coordinate magnitude `k_j = max_l |k_l|`.
* `HasPolyDecayDeriv.claim_fourierMode_estimate`: master Fourier-mode estimate
  under `HasPolyDecayDeriv N g` for all `h > 0`.
* `claim_fourierMode_estimate_compact`: compactly supported `C^N` version.
* `claim_fourierMode_estimate_schwartz`: Schwartz `𝓢(ℝⁿ, ℝ)` version.

## Source correspondence

Corresponds to Section 3 (Claim 3.5.1, `\label{TechnicalLemma}`, equations (290)–(363)) of
Senbao Jiang and Xiaofan Li, *A Modified Trapezoidal Rule for a Class of Weakly Singular Integrals
in $n$ Dimensions* (`arXiv:2208.09753v1`): `posSpectralWeight`,
`HasPolyDecayDeriv.claim_fourierMode_estimate`, `claim_fourierMode_estimate_compact`, and
`claim_fourierMode_estimate_schwartz`.

## Formalization notes

* In equation (347) of the source, `∂_j^{M - m} s_ξ(x)` is a typographical slip for
  `∂_j^{N - m} s_ξ(x)` (correctly written on line 348 immediately below).
-/

public section

noncomputable section

namespace Papers.arxiv_2208_09753

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff FourierTransform Pointwise Real RealInnerProductSpace SchwartzMap

section ClaimEstimates

variable {n : ℕ}

/-- Sign-adjusted spectral weight `W(ξ, k) = (sgn k_j)^N W_N(ξ, k)` (independent of `h` and `g`),
where `j = maxCoord k s.n_pos`, matching the positive coordinate magnitude
`k_j = maxCoordAbs k s.n_pos = max_l |k_l|` in Claim 3.5.1. -/
def posSpectralWeight (s : WeaklySingularKernel n) (ξ : Fin n → ℕ) (N : ℕ) (k : Fin n → ℤ) : ℂ :=
  ((Int.sign (k (maxCoord k s.n_pos)) : ℝ) : ℂ) ^ N * spectralWeight s ξ N k

theorem posSpectralWeight_def (s : WeaklySingularKernel n) (ξ : Fin n → ℕ) (N : ℕ)
    (k : Fin n → ℤ) :
    posSpectralWeight s ξ N k =
      ((Int.sign (k (maxCoord k s.n_pos)) : ℝ) : ℂ) ^ N * spectralWeight s ξ N k := by
  rfl

/-- Compatibility of `posSpectralWeight` with `maxCoordAbs`: for `k ≠ 0`, multiplying
`posSpectralWeight s ξ N k` by `((2π max_l |k_l|)^N)⁻¹` equals multiplying
`spectralWeight s ξ N k` by `((2π k_j)^N)⁻¹`. -/
theorem posSpectralWeight_mul_inv_pow_eq (s : WeaklySingularKernel n) (ξ : Fin n → ℕ) (N : ℕ)
    {k : Fin n → ℤ} (hk : k ≠ 0) :
    posSpectralWeight s ξ N k * ((2 * Real.pi * (maxCoordAbs k s.n_pos : ℝ) : ℂ) ^ N)⁻¹ =
      spectralWeight s ξ N k * ((2 * Real.pi * (k (maxCoord k s.n_pos) : ℝ) : ℂ) ^ N)⁻¹ := by
  set j := maxCoord k s.n_pos
  have hkj : k j ≠ 0 := maxCoord_apply_ne_zero hk s.n_pos
  rw [posSpectralWeight_def, cast_maxCoordAbs]
  rcases lt_trichotomy (k j) 0 with hlt | heq | hgt
  · rw [Int.sign_eq_neg_one_of_neg hlt, abs_of_neg (Int.cast_lt_zero.2 hlt), Complex.ofReal_neg]
    have h1 : (((-1 : ℤ) : ℝ) : ℂ) = -1 := by norm_num
    have h2 : (2 * Real.pi * -((k j : ℝ) : ℂ)) = (-1 : ℂ) * (2 * Real.pi * (k j : ℝ) : ℂ) := by
      ring
    rw [h1, h2, mul_pow, mul_inv]
    calc (-1 : ℂ) ^ N * spectralWeight s ξ N k *
            (((-1 : ℂ) ^ N)⁻¹ * ((2 * Real.pi * (k j : ℝ) : ℂ) ^ N)⁻¹)
        = ((-1 : ℂ) ^ N * ((-1 : ℂ) ^ N)⁻¹) *
            (spectralWeight s ξ N k * ((2 * Real.pi * (k j : ℝ) : ℂ) ^ N)⁻¹) := by ring
      _ = spectralWeight s ξ N k * ((2 * Real.pi * (k j : ℝ) : ℂ) ^ N)⁻¹ := by
          rw [mul_inv_cancel₀ (pow_ne_zero N (by norm_num)), one_mul]
  · exact absurd heq hkj
  · rw [Int.sign_eq_one_of_pos hgt, abs_of_pos (Int.cast_pos.2 hgt)]
    simp

/-- Uniform bound on `‖posSpectralWeight s ξ N k‖` independent of `k`, `h`, and `g`. -/
theorem exists_uniform_bound_posSpectralWeight (s : WeaklySingularKernel n) (ξ : Fin n → ℕ)
    (N : ℕ) :
    ∃ M > 0, ∀ k : Fin n → ℤ, ‖posSpectralWeight s ξ N k‖ ≤ M := by
  obtain ⟨M, hM_pos, hM⟩ := exists_uniform_bound_spectralWeight s ξ N
  refine ⟨M, hM_pos, fun k ↦ ?_⟩
  rw [posSpectralWeight_def, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hsign_le : |(Int.sign (k (maxCoord k s.n_pos)) : ℝ)| ≤ 1 := by
    rcases lt_trichotomy (k (maxCoord k s.n_pos)) 0 with hlt | heq | hgt
    · rw [Int.sign_eq_neg_one_of_neg hlt]; norm_num
    · rw [heq]; norm_num
    · rw [Int.sign_eq_one_of_pos hgt]; norm_num
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) hsign_le)).trans (hM k)

/-- Global bound on `|∂_j^r (radialCutoff n)|`. -/
private lemma exists_bound_partialDerivPow_radialCutoff (n : ℕ) (j : Fin n) (r : ℕ) :
    ∃ BΨ > 0, ∀ y : EuclideanSpace ℝ (Fin n), |partialDerivPow j r (radialCutoff n) y| ≤ BΨ := by
  rcases eq_or_ne r 0 with rfl | hr
  · refine ⟨1, zero_lt_one, fun y ↦ ?_⟩
    have hmem := radialCutoff_mem_Icc y
    rw [partialDerivPow_zero, abs_of_nonneg hmem.1]; exact hmem.2
  · have hcont : Continuous (partialDerivPow j r (radialCutoff n)) :=
      (contDiff_partialDerivPow (m := (0 : ℕ)) (contDiff_radialCutoff n) j r (by simp)).continuous
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
      |>.exists_bound_of_continuousOn hcont.abs.continuousOn
    refine ⟨max M 0 + 1, by positivity, fun y ↦ ?_⟩
    by_cases hy : ‖y‖ ≤ 1
    · have h1 := hM y (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)
      rw [Real.norm_of_nonneg (abs_nonneg _)] at h1; linarith [le_max_left M 0]
    · rw [partialDerivPow_radialCutoff_eq_zero_of_one_lt_norm j (Nat.pos_of_ne_zero hr)
        (not_le.1 hy), abs_zero]; positivity

/-- Vanishing of `∂_j^m (Ψ(h⁻¹ • ·) * u)` inside `{‖x‖ < h / 2}`. -/
private lemma partialDerivPow_eq_zero_of_norm_lt_half {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (j : Fin n) (m : ℕ) {h : ℝ} (hh : 0 < h) {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < h / 2) :
    partialDerivPow j m (fun y ↦ radialCutoff n (h⁻¹ • y) * u y) x = 0 := by
  have hev : (fun y ↦ radialCutoff n (h⁻¹ • y) * u y) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
    have hyn : ‖h⁻¹ • y‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh]
      have h1 : h⁻¹ * ‖y‖ < h⁻¹ * (h / 2) := mul_lt_mul_of_pos_left hy (inv_pos.2 hh)
      have hcancel : h⁻¹ * (h / 2) = 1 / 2 := by field_simp [hh.ne']
      exact le_of_lt (hcancel ▸ h1)
    simp [radialCutoff_eq_zero_of_norm_le hyn]
  rw [partialDerivPow_congr_of_eventuallyEq hev j m]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · exact partialDerivPow_eq_zero_of_eventuallyEq_const Filter.EventuallyEq.rfl j
      (Nat.pos_of_ne_zero hm0)

/-- Linearity of `partialDerivPow` under subtraction of `C^k` functions. -/
private lemma partialDerivPow_sub {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ} (j : Fin n) (k : ℕ)
    (hf₁ : ContDiff ℝ k f₁) (hf₂ : ContDiff ℝ k f₂) (x : EuclideanSpace ℝ (Fin n)) :
    partialDerivPow j k (fun y ↦ f₁ y - f₂ y) x =
      partialDerivPow j k f₁ x - partialDerivPow j k f₂ x := by
  have heq : (fun y ↦ f₁ y - f₂ y) = f₁ + (-f₂) := by funext y; simp [sub_eq_add_neg]
  have hf₂_neg : ContDiff ℝ (List.replicate k j).length (-f₂) := by
    simpa [Pi.neg_def] using hf₂.neg
  rw [heq, partialDerivPow_def, partialDerivPow_def, partialDerivPow_def,
    TauCeti.coordinateDeriv_add (List.replicate k j) (by simpa using hf₁) hf₂_neg,
    TauCeti.coordinateDeriv_neg]
  simp [sub_eq_add_neg]

/-- Pointwise identity for the `m`-th coordinate derivative of
`r(x) = Ψ(h⁻¹ • x) * (g x - g 0)`. -/
private lemma partialDerivPow_remainder_cases {N : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cd : ContDiff ℝ N g) (j : Fin n) {m : ℕ} (hm : m ≤ N) {h : ℝ} (hh : 0 < h) :
    let r : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ radialCutoff n (h⁻¹ • x) * (g x - g 0)
    (∀ x, ‖x‖ < h / 2 → partialDerivPow j m r x = 0) ∧
    (∀ x, partialDerivPow j m r x =
      ∑ l ∈ Finset.range (m + 1),
        (m.choose l : ℝ) * (h⁻¹) ^ (m - l) *
          partialDerivPow j (m - l) (radialCutoff n) (h⁻¹ • x) *
          (partialDerivPow j l g x - if l = 0 then g 0 else 0)) ∧
    (∀ x, h < ‖x‖ →
      partialDerivPow j m r x = partialDerivPow j m g x - if m = 0 then g 0 else 0) := by
  intro r
  have hg_sub_cd : ContDiff ℝ N (fun y ↦ g y - g 0) := hg_cd.sub contDiff_const
  have hg_sub_deriv : ∀ l ≤ N, ∀ x,
      partialDerivPow j l (fun y ↦ g y - g 0) x =
        partialDerivPow j l g x - if l = 0 then g 0 else 0 := by
    intro l hl x
    rcases eq_or_ne l 0 with rfl | hl0
    · simp [partialDerivPow_zero]
    · rw [partialDerivPow_sub j l (hg_cd.of_le (by exact_mod_cast hl)) contDiff_const x,
        partialDerivPow_eq_zero_of_eventuallyEq_const Filter.EventuallyEq.rfl j
          (Nat.pos_of_ne_zero hl0), sub_zero, ite_eq_right_iff.2 (fun h ↦ absurd h hl0), sub_zero]
  refine ⟨fun x hx ↦ partialDerivPow_eq_zero_of_norm_lt_half j m hh hx, ?_, ?_⟩
  · intro x
    have hΨ_cd : ContDiffOn ℝ m (fun y ↦ radialCutoff n (h⁻¹ • y)) Set.univ :=
      (((contDiff_radialCutoff n).comp (contDiff_id.const_smul h⁻¹)).of_le (by simp)).contDiffOn
    have hg_cd_m : ContDiffOn ℝ m (fun y ↦ g y - g 0) Set.univ :=
      (hg_sub_cd.of_le (by exact_mod_cast hm)).contDiffOn
    rw [partialDerivPow_mul isOpen_univ j m hΨ_cd hg_cd_m (Set.mem_univ x)]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlm : l ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    rw [partialDerivPow_comp_smul h⁻¹ j (m - l) ((contDiff_radialCutoff n).of_le (by simp)) x,
      hg_sub_deriv l (hlm.trans hm) x]
    ring
  · intro x hx
    have hev : r =ᶠ[𝓝 x] fun y ↦ g y - g 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
      have hy1 : 1 ≤ ‖h⁻¹ • y‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh]
        have : h⁻¹ * h ≤ h⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left hy.le (inv_nonneg.2 hh.le)
        rwa [inv_mul_cancel₀ hh.ne'] at this
      simp [r, radialCutoff_eq_one_of_one_le_norm hy1]
    rw [partialDerivPow_congr_of_eventuallyEq hev j m, hg_sub_deriv m hm x]

/-- Estimate of the annulus integral over `{x | h / 2 < ‖x‖ ∧ ‖x‖ ≤ h}` for `0 ≤ m ≤ N` and
`j : Fin n`. -/
private lemma exists_bound_annulus_term {N p : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : HasPolyDecayDeriv N g) (s : WeaklySingularKernel n) (ξ : Fin n → ℕ)
    (hN : (p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ) < N)
    (hg_vanish : ∀ α : Fin n → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ p → multiPartialDeriv α g 0 = 0)
    (j : Fin n) {m : ℕ} (hm : m ≤ N) :
    ∃ C > 0, ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∫ x in {x : EuclideanSpace ℝ (Fin n) | h / 2 < ‖x‖ ∧ ‖x‖ ≤ h},
        |partialDerivPow j m (fun y ↦ radialCutoff n (h⁻¹ • y) * (g y - g 0)) x *
          partialDerivPow j (N - m) (fun y ↦ s y * monomial ξ y) x| ≤
        C * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ) - N) := by
  have hpN : p + 1 ≤ N := by
    have hlt : (p : ℝ) + 1 < N := by
      linarith [s.hδ_pos, Nat.cast_nonneg (α := ℝ) (∑ i : Fin n, ξ i)]
    exact_mod_cast hlt.le
  obtain ⟨A, hApos, hA⟩ := exists_bound_partialDerivPow_kernel_mul_monomial s ξ (N - m) j
  choose BΨ hBΨ_pos hBΨ using exists_bound_partialDerivPow_radialCutoff n j
  have hgtay : ∀ l : Fin (m + 1), ∃ Cg > 0, ∀ x : EuclideanSpace ℝ (Fin n),
      |partialDerivPow j l.1 g x - if l.1 = 0 then g 0 else 0| ≤ Cg * ‖x‖ ^ (p + 1 - l.1) :=
    fun l ↦ hg.exists_taylor_bound_partialDerivPow hpN hg_vanish j
      ((Nat.lt_succ_iff.1 l.2).trans hm)
  choose Cg hCg_pos hCg using hgtay
  set E : ℝ := (n : ℝ) - s.δ + (N - m : ℕ) - (∑ i : Fin n, ξ i : ℕ)
  set κE : ℝ := max ((1 / 2 : ℝ) ^ (-E)) 1
  have hκE_pos : 0 < κE := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set V : ℝ := volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  let K_l : Fin (m + 1) → ℝ := fun l ↦
    (m.choose l.1 : ℝ) * BΨ (m - l.1) * Cg l * (A * κE)
  set Csum : ℝ := ∑ l : Fin (m + 1), K_l l
  have hCsum_nn : 0 ≤ Csum := Finset.sum_nonneg fun l _ ↦ by
    have h1 := hBΨ_pos (m - l.1)
    have h2 := hCg_pos l
    positivity
  refine ⟨Csum * V + 1, by positivity, fun h hh hh1 ↦ ?_⟩
  have hmeas_ann : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | h / 2 < ‖x‖ ∧ ‖x‖ ≤ h} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hsub_ball : {x : EuclideanSpace ℝ (Fin n) | h / 2 < ‖x‖ ∧ ‖x‖ ≤ h} ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) h := fun x hx ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
  have hfin_ann : volume {x : EuclideanSpace ℝ (Fin n) | h / 2 < ‖x‖ ∧ ‖x‖ ≤ h} < ⊤ :=
    lt_of_le_of_lt (measure_mono hsub_ball) (isCompact_closedBall _ _).measure_lt_top
  have hvol_le :
      volume.real {x : EuclideanSpace ℝ (Fin n) | h / 2 < ‖x‖ ∧ ‖x‖ ≤ h} ≤ h ^ n * V := by
    have h1 : volume.real {x : EuclideanSpace ℝ (Fin n) | h / 2 < ‖x‖ ∧ ‖x‖ ≤ h} ≤
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) h) :=
      measureReal_mono hsub_ball (isCompact_closedBall _ _).measure_lt_top.ne
    have h2 : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) h =
        h • Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      ext x
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ hh.ne']
      simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hh]
      rw [inv_mul_le_iff₀ hh, mul_one]
    have h3 : volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) h) = h ^ n * V := by
      rw [h2, Measure.real, Measure.addHaar_smul_of_nonneg volume hh.le,
        finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hh.le n)]
      rfl
    exact h1.trans_eq h3
  have hpw : ∀ x ∈ {x : EuclideanSpace ℝ (Fin n) | h / 2 < ‖x‖ ∧ ‖x‖ ≤ h},
      ‖|partialDerivPow j m (fun y ↦ radialCutoff n (h⁻¹ • y) * (g y - g 0)) x *
          partialDerivPow j (N - m) (fun y ↦ s y * monomial ξ y) x|‖ ≤
        Csum * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ) - N - n) := by
    intro x hx
    have hxh_lo : h / 2 < ‖x‖ := hx.1
    have hxh_hi : ‖x‖ ≤ h := hx.2
    have hnx : 0 < ‖x‖ := lt_trans (by positivity) hxh_lo
    have hx0 : x ≠ 0 := norm_pos_iff.1 hnx
    have hA_x : |partialDerivPow j (N - m) (fun y ↦ s y * monomial ξ y) x| ≤
        (A * κE) * h ^ (-E) := by
      have h1 := hA x hx0
      rw [div_eq_mul_inv, ← Real.rpow_neg hnx.le] at h1
      have hdiv_lo : (1 / 2 : ℝ) ≤ ‖x‖ / h := by
        rw [div_le_div_iff₀ two_pos hh]; linarith
      have hdiv_hi : ‖x‖ / h ≤ 1 := (div_le_one hh).2 hxh_hi
      have hsplit : ‖x‖ ^ (-E) = (‖x‖ / h) ^ (-E) * h ^ (-E) := by
        rw [← Real.mul_rpow (by positivity) hh.le, div_mul_cancel₀ _ hh.ne']
      have hratio_le : (‖x‖ / h) ^ (-E) ≤ κE := by
        rcases le_total 0 (-E) with hE | hE
        · exact ((Real.rpow_le_rpow (by positivity) hdiv_hi hE).trans_eq (Real.one_rpow _)).trans
            (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hdiv_lo hE).trans (le_max_left _ _)
      refine h1.trans ?_
      rw [hsplit]
      calc A * ((‖x‖ / h) ^ (-E) * h ^ (-E))
          = (A * (‖x‖ / h) ^ (-E)) * h ^ (-E) := by ring
        _ ≤ (A * κE) * h ^ (-E) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio_le hApos.le)
              (Real.rpow_nonneg hh.le _)
    rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul,
      (partialDerivPow_remainder_cases hg.contDiff j hm hh).2.1 x]
    have hsum_le :
        |∑ l ∈ Finset.range (m + 1),
            (m.choose l : ℝ) * (h⁻¹) ^ (m - l) *
              partialDerivPow j (m - l) (radialCutoff n) (h⁻¹ • x) *
              (partialDerivPow j l g x - if l = 0 then g 0 else 0)| ≤
          ∑ l : Fin (m + 1),
            (m.choose l.1 : ℝ) * BΨ (m - l.1) * Cg l * h ^ ((p : ℝ) + 1 - m) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      have hlm : l.1 ≤ m := Nat.lt_succ_iff.1 l.2
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (pow_nonneg (inv_nonneg.2 hh.le) _)]
      have hb1 := hBΨ (m - l.1) (h⁻¹ • x)
      have hb2 := hCg l x
      have hpowx : ‖x‖ ^ (p + 1 - l.1) ≤ h ^ (p + 1 - l.1) :=
        pow_le_pow_left₀ hnx.le hxh_hi _
      have hpow_h : (h⁻¹) ^ (m - l.1) * h ^ (p + 1 - l.1) ≤ h ^ ((p : ℝ) + 1 - m) := by
        have h1 : h ^ (p + 1 - l.1) ≤ h ^ ((p : ℝ) + 1 - l.1) := by
          rw [← Real.rpow_natCast h (p + 1 - l.1)]
          refine Real.rpow_le_rpow_of_exponent_ge hh hh1 ?_
          by_cases hlp : l.1 ≤ p + 1
          · rw [Nat.cast_sub hlp]; push_cast; linarith
          · have hzero : p + 1 - l.1 = 0 := by omega
            have hlt : (p : ℝ) + 1 < (l.1 : ℝ) := by exact_mod_cast (not_le.1 hlp)
            rw [hzero, Nat.cast_zero]
            linarith
        calc (h⁻¹) ^ (m - l.1) * h ^ (p + 1 - l.1)
            ≤ (h⁻¹) ^ (m - l.1) * h ^ ((p : ℝ) + 1 - l.1) :=
              mul_le_mul_of_nonneg_left h1 (pow_nonneg (inv_nonneg.2 hh.le) _)
          _ = h ^ ((p : ℝ) + 1 - m) := by
              rw [inv_pow, ← Real.rpow_natCast h (m - l.1), ← Real.rpow_neg hh.le,
                ← Real.rpow_add hh, Nat.cast_sub hlm]
              congr 1
              ring
      have hBpos := hBΨ_pos (m - l.1)
      have hCpos := hCg_pos l
      calc (m.choose l.1 : ℝ) * (h⁻¹) ^ (m - l.1) *
              |partialDerivPow j (m - l.1) (radialCutoff n) (h⁻¹ • x)| *
              |partialDerivPow j l.1 g x - if l.1 = 0 then g 0 else 0|
          ≤ (m.choose l.1 : ℝ) * (h⁻¹) ^ (m - l.1) * BΨ (m - l.1) * (Cg l * h ^ (p + 1 - l.1)) := by
            have hb2' : |partialDerivPow j l.1 g x - if l.1 = 0 then g 0 else 0| ≤
                Cg l * h ^ (p + 1 - l.1) :=
              hb2.trans (mul_le_mul_of_nonneg_left hpowx hCpos.le)
            gcongr
        _ = (m.choose l.1 : ℝ) * BΨ (m - l.1) * Cg l * ((h⁻¹) ^ (m - l.1) * h ^ (p + 1 - l.1)) := by
            ring
        _ ≤ (m.choose l.1 : ℝ) * BΨ (m - l.1) * Cg l * h ^ ((p : ℝ) + 1 - m) :=
            mul_le_mul_of_nonneg_left hpow_h (by positivity)
    have hprod_le :
        (∑ l : Fin (m + 1),
            (m.choose l.1 : ℝ) * BΨ (m - l.1) * Cg l * h ^ ((p : ℝ) + 1 - m)) *
          ((A * κE) * h ^ (-E)) =
        Csum * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ) - N - n) := by
      have hexp : h ^ ((p : ℝ) + 1 - m) * h ^ (-E) =
          h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ) - N - n) := by
        rw [← Real.rpow_add hh]
        congr 1
        simp only [E, Nat.cast_sub hm]
        ring
      calc (∑ l : Fin (m + 1),
              (m.choose l.1 : ℝ) * BΨ (m - l.1) * Cg l * h ^ ((p : ℝ) + 1 - m)) *
            ((A * κE) * h ^ (-E))
          = (∑ l : Fin (m + 1), (m.choose l.1 : ℝ) * BΨ (m - l.1) * Cg l * (A * κE)) *
              (h ^ ((p : ℝ) + 1 - m) * h ^ (-E)) := by
            simp only [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ by ring
        _ = Csum * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ) - N - n) := by rw [hexp]
    calc |∑ l ∈ Finset.range (m + 1),
            (m.choose l : ℝ) * (h⁻¹) ^ (m - l) *
              partialDerivPow j (m - l) (radialCutoff n) (h⁻¹ • x) *
              (partialDerivPow j l g x - if l = 0 then g 0 else 0)| *
          |partialDerivPow j (N - m) (fun y ↦ s y * monomial ξ y) x|
        ≤ (∑ l : Fin (m + 1),
              (m.choose l.1 : ℝ) * BΨ (m - l.1) * Cg l * h ^ ((p : ℝ) + 1 - m)) *
            ((A * κE) * h ^ (-E)) :=
          mul_le_mul hsum_le hA_x (abs_nonneg _)
            (Finset.sum_nonneg fun l _ ↦ by
              have := hBΨ_pos (m - l.1); have := hCg_pos l; positivity)
      _ = Csum * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ) - N - n) := hprod_le
  have hint_le := MeasureTheory.norm_setIntegral_le_of_norm_le_const hfin_ann hpw
  rw [Real.norm_of_nonneg (setIntegral_nonneg hmeas_ann fun _ _ ↦ abs_nonneg _)] at hint_le
  have hpow_comb :
      h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ) - N - n) * h ^ n =
        h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ) - N) := by
    rw [← Real.rpow_natCast h n, ← Real.rpow_add hh]
    congr 1
    ring
  calc ∫ x in {x : EuclideanSpace ℝ (Fin n) | h / 2 < ‖x‖ ∧ ‖x‖ ≤ h},
          |partialDerivPow j m (fun y ↦ radialCutoff n (h⁻¹ • y) * (g y - g 0)) x *
            partialDerivPow j (N - m) (fun y ↦ s y * monomial ξ y) x|
      ≤ Csum * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ) - N - n) *
          volume.real {x : EuclideanSpace ℝ (Fin n) | h / 2 < ‖x‖ ∧ ‖x‖ ≤ h} := hint_le
    _ ≤ Csum * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ) - N - n) * (h ^ n * V) :=
        mul_le_mul_of_nonneg_left hvol_le (by positivity)
    _ = (Csum * V) * (h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ) - N - n) * h ^ n) := by ring
    _ = (Csum * V) * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ) - N) := by rw [hpow_comb]
    _ ≤ (Csum * V + 1) * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ) - N) := by
        have : 0 ≤ h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ) - N) :=
          Real.rpow_nonneg hh.le _
        nlinarith

/-- Estimate of the exterior integral over `{x | h < ‖x‖}` for `0 ≤ m ≤ N` and `j : Fin n`,
returning both integrability and the asymptotic upper bound. -/
private lemma exists_bound_exterior_term {N p : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : HasPolyDecayDeriv N g) (s : WeaklySingularKernel n) (ξ : Fin n → ℕ)
    (hN : (p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ) < N)
    (hg_vanish : ∀ α : Fin n → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ p → multiPartialDeriv α g 0 = 0)
    (j : Fin n) {m : ℕ} (hm : m ≤ N) :
    ∃ C > 0, ∀ h : ℝ, 0 < h → h ≤ 1 →
      IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
        |partialDerivPow j m (fun y ↦ radialCutoff n (h⁻¹ • y) * (g y - g 0)) x *
          partialDerivPow j (N - m) (fun y ↦ s y * monomial ξ y) x|)
        {x : EuclideanSpace ℝ (Fin n) | h < ‖x‖} volume ∧
      ∫ x in {x : EuclideanSpace ℝ (Fin n) | h < ‖x‖},
        |partialDerivPow j m (fun y ↦ radialCutoff n (h⁻¹ • y) * (g y - g 0)) x *
          partialDerivPow j (N - m) (fun y ↦ s y * monomial ξ y) x| ≤
        C * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ) - N) := by
  have hpN : p + 1 ≤ N := by
    have hlt : (p : ℝ) + 1 < N := by
      linarith [s.hδ_pos, Nat.cast_nonneg (α := ℝ) (∑ i : Fin n, ξ i)]
    exact_mod_cast hlt.le
  obtain ⟨A, hApos, hA⟩ := exists_bound_partialDerivPow_kernel_mul_monomial s ξ (N - m) j
  obtain ⟨Ctay, hCtay_pos, hCtay⟩ := hg.exists_taylor_bound_partialDerivPow hpN hg_vanish j hm
  have hext_g : ∃ Bext > 0, ∀ x : EuclideanSpace ℝ (Fin n), 1 < ‖x‖ →
      |partialDerivPow j m g x - if m = 0 then g 0 else 0| ≤ Bext * ‖x‖ ^ (-(m : ℝ)) := by
    rcases eq_or_ne m 0 with rfl | hm0
    · obtain ⟨B0, hB0_pos, hB0⟩ := hg.exists_uniform_bound_partialDerivPow j (Nat.zero_le N)
      refine ⟨B0 + |g 0| + 1, by positivity, fun x _ ↦ ?_⟩
      simp only [↓reduceIte, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one]
      have h1 := hB0 x
      calc |partialDerivPow j 0 g x - g 0|
          ≤ |partialDerivPow j 0 g x| + |g 0| := abs_sub _ _
        _ ≤ B0 + |g 0| := by linarith
        _ ≤ B0 + |g 0| + 1 := by linarith
    · obtain ⟨Bm, hBm_pos, hBm⟩ := hg.exists_bound_partialDerivPow j hm m
      refine ⟨Bm, hBm_pos, fun x hx1 ↦ ?_⟩
      simp only [hm0, ↓reduceIte, sub_zero]
      have hnx : 0 < ‖x‖ := zero_lt_one.trans hx1
      have h1 := hBm x
      have h2 : ‖x‖ ^ m ≤ (1 + ‖x‖) ^ m := pow_le_pow_left₀ hnx.le (by linarith) m
      rw [Real.rpow_neg hnx.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hnx m)]
      calc |partialDerivPow j m g x| * ‖x‖ ^ m
          = ‖x‖ ^ m * |partialDerivPow j m g x| := mul_comm _ _
        _ ≤ (1 + ‖x‖) ^ m * |partialDerivPow j m g x| :=
            mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
        _ ≤ Bm := h1
  obtain ⟨Bext, hBext_pos, hBext⟩ := hext_g
  set α₁ : ℝ := (p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ) - N - n
  set α₂ : ℝ := s.δ + (∑ i : Fin n, ξ i : ℕ) - N - n
  have hα₁ : α₁ < -(n : ℝ) := by simp only [α₁]; linarith
  have hα₂ : α₂ < -(n : ℝ) := by simp only [α₂]; linarith [Nat.cast_nonneg (α := ℝ) p]
  set c₁ : ℝ := Ctay * A * sphereAreaConst n / (-(α₁ + n))
  set c₂ : ℝ := Bext * A * sphereAreaConst n / (-(α₂ + n))
  have hc₁_nn : 0 ≤ c₁ := by
    have hden : 0 < -(α₁ + n) := by linarith
    have hsa := sphereAreaConst_nonneg n
    positivity
  have hc₂_nn : 0 ≤ c₂ := by
    have hden : 0 < -(α₂ + n) := by linarith
    have hsa := sphereAreaConst_nonneg n
    positivity
  refine ⟨c₁ + c₂ + 1, by positivity, fun h hh hh1 ↦ ?_⟩
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    |partialDerivPow j m (fun y ↦ radialCutoff n (h⁻¹ • y) * (g y - g 0)) x *
      partialDerivPow j (N - m) (fun y ↦ s y * monomial ξ y) x|
  have hmeas1 : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | h < ‖x‖ ∧ ‖x‖ ≤ 1} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hmeas2 : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | 1 < ‖x‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hdisj : Disjoint {x : EuclideanSpace ℝ (Fin n) | h < ‖x‖ ∧ ‖x‖ ≤ 1}
      {x : EuclideanSpace ℝ (Fin n) | 1 < ‖x‖} := by
    rw [Set.disjoint_left]; intro x hx1 hx2; exact not_lt.2 hx1.2 hx2
  have hunion : {x : EuclideanSpace ℝ (Fin n) | h < ‖x‖} =
      {x : EuclideanSpace ℝ (Fin n) | h < ‖x‖ ∧ ‖x‖ ≤ 1} ∪
        {x : EuclideanSpace ℝ (Fin n) | 1 < ‖x‖} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro hxh
      by_cases hx1 : ‖x‖ ≤ 1
      · exact Or.inl ⟨hxh, hx1⟩
      · exact Or.inr (not_le.1 hx1)
    · rintro (⟨hxh, _⟩ | hx1)
      · exact hxh
      · exact lt_of_le_of_lt hh1 hx1
  have hF_contOn : ContinuousOn F ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := by
    have hopen0 : IsOpen ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := isClosed_singleton.isOpen_compl
    have hr_cd : ContDiff ℝ N (fun y ↦ radialCutoff n (h⁻¹ • y) * (g y - g 0)) :=
      (((contDiff_radialCutoff n).comp (contDiff_id.const_smul h⁻¹)).of_le (by simp)).mul
        (hg.contDiff.sub contDiff_const)
    have hr_cont : Continuous
        (partialDerivPow j m (fun y ↦ radialCutoff n (h⁻¹ • y) * (g y - g 0))) :=
      (contDiff_partialDerivPow (m := (0 : ℕ)) hr_cd j m (by
        have : 0 + m ≤ N := by omega
        exact_mod_cast this)).continuous
    have hs_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun y ↦ s y * monomial ξ y) {0}ᶜ :=
      s.contDiffOn_compl_zero.mul (contDiff_monomial ξ).contDiffOn
    have hs_cont : ContinuousOn (partialDerivPow j (N - m) (fun y ↦ s y * monomial ξ y)) {0}ᶜ :=
      (contDiffOn_partialDerivPow (m := (0 : ℕ)) hs_cd hopen0 j (N - m) (by simp)).continuousOn
    exact (hr_cont.continuousOn.mul hs_cont).abs
  have hpw1 : ∀ x ∈ {x : EuclideanSpace ℝ (Fin n) | h < ‖x‖ ∧ ‖x‖ ≤ 1},
      F x ≤ (Ctay * A) * ‖x‖ ^ α₁ := by
    intro x hx
    have hxh : h < ‖x‖ := hx.1
    have hx1 : ‖x‖ ≤ 1 := hx.2
    have hnx : 0 < ‖x‖ := lt_trans hh hxh
    have hx0 : x ≠ 0 := norm_pos_iff.1 hnx
    simp only [F, abs_mul, (partialDerivPow_remainder_cases hg.contDiff j hm hh).2.2 x hxh]
    have h1 := hCtay x
    have h2 := hA x hx0
    rw [div_eq_mul_inv, ← Real.rpow_neg hnx.le] at h2
    have hpow_le : ‖x‖ ^ (p + 1 - m) ≤ ‖x‖ ^ ((p : ℝ) + 1 - m) := by
      rw [← Real.rpow_natCast ‖x‖ (p + 1 - m)]
      refine Real.rpow_le_rpow_of_exponent_ge hnx hx1 ?_
      by_cases hmp : m ≤ p + 1
      · rw [Nat.cast_sub hmp]; push_cast; linarith
      · have hzero : p + 1 - m = 0 := by omega
        have hlt : (p : ℝ) + 1 < (m : ℝ) := by exact_mod_cast (not_le.1 hmp)
        rw [hzero, Nat.cast_zero]
        linarith
    have hprod : ‖x‖ ^ ((p : ℝ) + 1 - m) *
        ‖x‖ ^ (-((n : ℝ) - s.δ + (N - m : ℕ) - (∑ i : Fin n, ξ i : ℕ))) = ‖x‖ ^ α₁ := by
      rw [← Real.rpow_add hnx, Nat.cast_sub hm]
      congr 1; simp only [α₁]; ring
    calc |partialDerivPow j m g x - if m = 0 then g 0 else 0| *
            |partialDerivPow j (N - m) (fun y ↦ s y * monomial ξ y) x|
        ≤ (Ctay * ‖x‖ ^ (p + 1 - m)) *
            (A * ‖x‖ ^ (-((n : ℝ) - s.δ + (N - m : ℕ) - (∑ i : Fin n, ξ i : ℕ)))) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ ≤ (Ctay * ‖x‖ ^ ((p : ℝ) + 1 - m)) *
            (A * ‖x‖ ^ (-((n : ℝ) - s.δ + (N - m : ℕ) - (∑ i : Fin n, ξ i : ℕ)))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_le hCtay_pos.le) (by positivity)
      _ = (Ctay * A) * (‖x‖ ^ ((p : ℝ) + 1 - m) *
            ‖x‖ ^ (-((n : ℝ) - s.δ + (N - m : ℕ) - (∑ i : Fin n, ξ i : ℕ)))) := by ring
      _ = (Ctay * A) * ‖x‖ ^ α₁ := by rw [hprod]
  have hpw2 : ∀ x ∈ {x : EuclideanSpace ℝ (Fin n) | 1 < ‖x‖},
      F x ≤ (Bext * A) * ‖x‖ ^ α₂ := by
    intro x hx
    have hx1 : (1 : ℝ) < ‖x‖ := hx
    have hxh : h < ‖x‖ := lt_of_le_of_lt hh1 hx1
    have hnx : 0 < ‖x‖ := zero_lt_one.trans hx1
    have hx0 : x ≠ 0 := norm_pos_iff.1 hnx
    simp only [F, abs_mul, (partialDerivPow_remainder_cases hg.contDiff j hm hh).2.2 x hxh]
    have h1 := hBext x hx1
    have h2 := hA x hx0
    rw [div_eq_mul_inv, ← Real.rpow_neg hnx.le] at h2
    have hprod : ‖x‖ ^ (-(m : ℝ)) *
        ‖x‖ ^ (-((n : ℝ) - s.δ + (N - m : ℕ) - (∑ i : Fin n, ξ i : ℕ))) = ‖x‖ ^ α₂ := by
      rw [← Real.rpow_add hnx, Nat.cast_sub hm]
      congr 1; simp only [α₂]; ring
    calc |partialDerivPow j m g x - if m = 0 then g 0 else 0| *
            |partialDerivPow j (N - m) (fun y ↦ s y * monomial ξ y) x|
        ≤ (Bext * ‖x‖ ^ (-(m : ℝ))) *
            (A * ‖x‖ ^ (-((n : ℝ) - s.δ + (N - m : ℕ) - (∑ i : Fin n, ξ i : ℕ)))) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = (Bext * A) * (‖x‖ ^ (-(m : ℝ)) *
            ‖x‖ ^ (-((n : ℝ) - s.δ + (N - m : ℕ) - (∑ i : Fin n, ξ i : ℕ)))) := by ring
      _ = (Bext * A) * ‖x‖ ^ α₂ := by rw [hprod]
  have hsub_ext1 : {x : EuclideanSpace ℝ (Fin n) | h < ‖x‖ ∧ ‖x‖ ≤ 1} ⊆
      {x : EuclideanSpace ℝ (Fin n) | h < ‖x‖} := fun _ hx ↦ hx.1
  have hdom1 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ (Ctay * A) * ‖x‖ ^ α₁)
      {x : EuclideanSpace ℝ (Fin n) | h < ‖x‖ ∧ ‖x‖ ≤ 1} volume :=
    ((integrableOn_exterior_norm_rpow s.n_pos hh hα₁).mono_set hsub_ext1).const_mul _
  have hdom2 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ (Bext * A) * ‖x‖ ^ α₂)
      {x : EuclideanSpace ℝ (Fin n) | 1 < ‖x‖} volume :=
    (integrableOn_exterior_norm_rpow s.n_pos zero_lt_one hα₂).const_mul _
  have hsub1 : {x : EuclideanSpace ℝ (Fin n) | h < ‖x‖ ∧ ‖x‖ ≤ 1} ⊆ ({0}ᶜ) := fun x hx ↦
    Set.mem_compl_singleton_iff.2 (norm_pos_iff.1 (lt_trans hh hx.1))
  have hsub2 : {x : EuclideanSpace ℝ (Fin n) | 1 < ‖x‖} ⊆ ({0}ᶜ) := fun x hx ↦
    Set.mem_compl_singleton_iff.2 (norm_pos_iff.1 (zero_lt_one.trans hx))
  have hint1 : IntegrableOn F {x : EuclideanSpace ℝ (Fin n) | h < ‖x‖ ∧ ‖x‖ ≤ 1} volume :=
    hdom1.mono' ((hF_contOn.mono hsub1).aestronglyMeasurable hmeas1)
      (ae_restrict_of_forall_mem hmeas1 fun x hx ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpw1 x hx)
  have hint2 : IntegrableOn F {x : EuclideanSpace ℝ (Fin n) | 1 < ‖x‖} volume :=
    hdom2.mono' ((hF_contOn.mono hsub2).aestronglyMeasurable hmeas2)
      (ae_restrict_of_forall_mem hmeas2 fun x hx ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpw2 x hx)
  have hI1 : ∫ x in {x : EuclideanSpace ℝ (Fin n) | h < ‖x‖ ∧ ‖x‖ ≤ 1}, F x ≤
      c₁ * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ) - N) := by
    have hmono := setIntegral_mono_on hint1 hdom1 hmeas1 hpw1
    rw [integral_const_mul] at hmono
    have hann := setIntegral_annulus_norm_rpow_le s.n_pos (b := 1) hh hα₁
    have hexp : α₁ + (n : ℝ) = (p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ) - N := by
      simp only [α₁]; ring
    calc ∫ x in {x : EuclideanSpace ℝ (Fin n) | h < ‖x‖ ∧ ‖x‖ ≤ 1}, F x
        ≤ (Ctay * A) * ∫ x in {x : EuclideanSpace ℝ (Fin n) | h < ‖x‖ ∧ ‖x‖ ≤ 1}, ‖x‖ ^ α₁ := hmono
      _ ≤ (Ctay * A) * (sphereAreaConst n * (h ^ (α₁ + n) / (-(α₁ + n)))) :=
          mul_le_mul_of_nonneg_left hann (by positivity)
      _ = c₁ * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ) - N) := by
          rw [hexp]; simp only [c₁]; ring
  have hI2 : ∫ x in {x : EuclideanSpace ℝ (Fin n) | 1 < ‖x‖}, F x ≤
      c₂ * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ) - N) := by
    have hmono := setIntegral_mono_on hint2 hdom2 hmeas2 hpw2
    rw [integral_const_mul, setIntegral_exterior_norm_rpow s.n_pos zero_lt_one hα₂,
      Real.one_rpow] at hmono
    have hge1 : (1 : ℝ) ≤ h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ) - N) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh hh1 (by linarith)
    calc ∫ x in {x : EuclideanSpace ℝ (Fin n) | 1 < ‖x‖}, F x
        ≤ (Bext * A) * (sphereAreaConst n * (1 / (-(α₂ + n)))) := hmono
      _ = c₂ * 1 := by simp only [c₂]; ring
      _ ≤ c₂ * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ) - N) :=
          mul_le_mul_of_nonneg_left hge1 hc₂_nn
  refine ⟨?_, ?_⟩
  · change IntegrableOn F {x : EuclideanSpace ℝ (Fin n) | h < ‖x‖} volume
    rw [hunion]; exact hint1.union hint2
  · change ∫ x in {x : EuclideanSpace ℝ (Fin n) | h < ‖x‖}, F x ≤ _
    rw [hunion, setIntegral_union hdisj hmeas2 hint1 hint2]
    have hpow_nn : 0 ≤ h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ) - N) :=
      Real.rpow_nonneg hh.le _
    nlinarith

/-- Helper: algebraic rewrite of the Fourier mode error into a single Fourier integral of
`∂_j^N (r · s_ξ)`. -/
private lemma fourierMode_sub_spectralWeight_eq {N : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : HasPolyDecayDeriv N g) (s : WeaklySingularKernel n) (ξ : Fin n → ℕ)
    (hN_deg : s.δ + (∑ i : Fin n, ξ i : ℕ) < N) {h : ℝ} (hh : 0 < h) {k : Fin n → ℤ} (hk : k ≠ 0) :
    fourierMode s ξ g h k -
        (g 0 : ℂ) * spectralWeight s ξ N k *
          ((h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) : ℝ) : ℂ) *
          ((2 * Real.pi * (k (maxCoord k s.n_pos) : ℝ) : ℂ) ^ N)⁻¹ =
      ((-Complex.I * (h : ℂ) / (2 * Real.pi * (k (maxCoord k s.n_pos) : ℝ) : ℂ)) ^ N) *
        𝓕 (fun x : EuclideanSpace ℝ (Fin n) ↦
          ((partialDerivPow (maxCoord k s.n_pos) N
              (fun y ↦ radialCutoff n (h⁻¹ • y) * (g y - g 0) * (s y * monomial ξ y)) x : ℝ) : ℂ))
          (h⁻¹ • EuclideanSpace.intPoint k) := by
  set j := maxCoord k s.n_pos
  let r : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ radialCutoff n (h⁻¹ • y) * (g y - g 0)
  rw [hg.fourierMode_eq_ibp s ξ hh hk, spectralWeight_eq_rescaled s ξ N k hh]
  have hcoeff :
      (g 0 : ℂ) * ((-Complex.I) ^ N * ((h ^ ((N : ℝ) - s.δ - (∑ i : Fin n, ξ i : ℕ)) : ℝ) : ℂ) *
          𝓕 (fun x : EuclideanSpace ℝ (Fin n) ↦
            ((partialDerivPow j N
                (fun y ↦ radialCutoff n (h⁻¹ • y) * (s y * monomial ξ y)) x : ℝ) : ℂ))
            (h⁻¹ • EuclideanSpace.intPoint k)) *
        ((h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) : ℝ) : ℂ) *
        ((2 * Real.pi * (k j : ℝ) : ℂ) ^ N)⁻¹ =
      ((-Complex.I * (h : ℂ) / (2 * Real.pi * (k j : ℝ) : ℂ)) ^ N) *
        ((g 0 : ℂ) *
          𝓕 (fun x : EuclideanSpace ℝ (Fin n) ↦
            ((partialDerivPow j N
                (fun y ↦ radialCutoff n (h⁻¹ • y) * (s y * monomial ξ y)) x : ℝ) : ℂ))
            (h⁻¹ • EuclideanSpace.intPoint k)) := by
    have hpow_h :
        ((h ^ ((N : ℝ) - s.δ - (∑ i : Fin n, ξ i : ℕ)) : ℝ) : ℂ) *
          ((h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) : ℝ) : ℂ) = (h : ℂ) ^ N := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add hh]
      have hexp : ((N : ℝ) - s.δ - (∑ i : Fin n, ξ i : ℕ)) +
          ((∑ i : Fin n, ξ i : ℕ) + s.δ) = (N : ℝ) := by ring
      rw [hexp, Real.rpow_natCast, Complex.ofReal_pow]
    have hdiv_pow : ((-Complex.I * (h : ℂ) / (2 * Real.pi * (k j : ℝ) : ℂ)) ^ N) =
        (-Complex.I) ^ N * (h : ℂ) ^ N * ((2 * Real.pi * (k j : ℝ) : ℂ) ^ N)⁻¹ := by
      rw [div_pow, mul_pow, div_eq_mul_inv]
    rw [hdiv_pow]
    calc (g 0 : ℂ) * ((-Complex.I) ^ N *
            ((h ^ ((N : ℝ) - s.δ - (∑ i : Fin n, ξ i : ℕ)) : ℝ) : ℂ) *
            𝓕 (fun x : EuclideanSpace ℝ (Fin n) ↦
              ((partialDerivPow j N
                  (fun y ↦ radialCutoff n (h⁻¹ • y) * (s y * monomial ξ y)) x : ℝ) : ℂ))
              (h⁻¹ • EuclideanSpace.intPoint k)) *
          ((h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) : ℝ) : ℂ) *
          ((2 * Real.pi * (k j : ℝ) : ℂ) ^ N)⁻¹
        = (-Complex.I) ^ N *
            (((h ^ ((N : ℝ) - s.δ - (∑ i : Fin n, ξ i : ℕ)) : ℝ) : ℂ) *
              ((h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) : ℝ) : ℂ)) *
            ((2 * Real.pi * (k j : ℝ) : ℂ) ^ N)⁻¹ *
            ((g 0 : ℂ) *
              𝓕 (fun x : EuclideanSpace ℝ (Fin n) ↦
                ((partialDerivPow j N
                    (fun y ↦ radialCutoff n (h⁻¹ • y) * (s y * monomial ξ y)) x : ℝ) : ℂ))
                (h⁻¹ • EuclideanSpace.intPoint k)) := by ring
      _ = (-Complex.I) ^ N * (h : ℂ) ^ N * ((2 * Real.pi * (k j : ℝ) : ℂ) ^ N)⁻¹ *
            ((g 0 : ℂ) *
              𝓕 (fun x : EuclideanSpace ℝ (Fin n) ↦
                ((partialDerivPow j N
                    (fun y ↦ radialCutoff n (h⁻¹ • y) * (s y * monomial ξ y)) x : ℝ) : ℂ))
                (h⁻¹ • EuclideanSpace.intPoint k)) := by rw [hpow_h]
  rw [hcoeff, ← mul_sub]
  congr 1
  let f1 : EuclideanSpace ℝ (Fin n) → ℝ :=
    partialDerivPow j N (fun y ↦ g y * s y * monomial ξ y * radialCutoff n (h⁻¹ • y))
  let f2 : EuclideanSpace ℝ (Fin n) → ℝ :=
    partialDerivPow j N (fun y ↦ radialCutoff n (h⁻¹ • y) * (s y * monomial ξ y))
  have hf1_int : Integrable (fun x ↦ (f1 x : ℂ)) volume := by
    obtain ⟨hcd, hint⟩ := hg.contDiff_and_integrable_cutoff_prod s ξ hh
    refine (hint N le_rfl).norm.mono'
      (Complex.continuous_ofReal.comp
        (contDiff_partialDerivPow (m := (0 : ℕ)) hcd j N (by simp)).continuous).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_partialDerivPow_le_norm_iteratedFDeriv hcd j x
  have hf2_int : Integrable (fun x ↦ (f2 x : ℂ)) volume := by
    have hcont_f2 : Continuous f2 := by
      have ht := hasTemperateGrowth_kernel_monomial_cutoff s ξ hh
      have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
            radialCutoff n (h⁻¹ • y) * (s y * monomial ξ y)) =
          fun y ↦ s y * monomial ξ y * radialCutoff n (h⁻¹ • y) := by funext y; ring
      have hcd : ContDiff ℝ (∞ : WithTop ℕ∞)
          (fun y ↦ radialCutoff n (h⁻¹ • y) * (s y * monomial ξ y)) := by
        rw [heq]; exact ht.1
      exact (contDiff_partialDerivPow (m := (0 : ℕ)) hcd j N (by simp)).continuous
    have hball : IntegrableOn (fun x ↦ (f2 x : ℂ)) (Metric.closedBall 0 (2 * h)) volume :=
      (Complex.continuous_ofReal.comp hcont_f2).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (2 * h))
    obtain ⟨A, _, hA⟩ := exists_bound_partialDerivPow_kernel_mul_monomial s ξ N j
    have hext : IntegrableOn (fun x ↦ (f2 x : ℂ))
        {x : EuclideanSpace ℝ (Fin n) | h < ‖x‖} volume := by
      have hdom := (integrableOn_exterior_norm_rpow s.n_pos hh
        (α := -((n : ℝ) - s.δ + N - (∑ i : Fin n, ξ i : ℕ))) (by linarith)).const_mul A
      refine hdom.mono' (Complex.continuous_ofReal.comp hcont_f2).aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem
        (isOpen_lt continuous_const continuous_norm).measurableSet] with x hx
      have hxh : h < ‖x‖ := hx
      have hx0 : x ≠ 0 := norm_pos_iff.1 (lt_trans hh hxh)
      have hev : (fun y : EuclideanSpace ℝ (Fin n) ↦
            radialCutoff n (h⁻¹ • y) * (s y * monomial ξ y)) =ᶠ[𝓝 x]
          fun y ↦ s y * monomial ξ y := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hxh] with y hy
        have hy1 : 1 ≤ ‖h⁻¹ • y‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh]
          have : h⁻¹ * h ≤ h⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left hy.le (inv_nonneg.2 hh.le)
          rwa [inv_mul_cancel₀ hh.ne'] at this
        simp [radialCutoff_eq_one_of_one_le_norm hy1]
      rw [Complex.norm_real, Real.norm_eq_abs]
      change |partialDerivPow j N (fun y ↦ radialCutoff n (h⁻¹ • y) * (s y * monomial ξ y)) x| ≤ _
      rw [partialDerivPow_congr_of_eventuallyEq hev j N]
      refine (hA x hx0).trans_eq ?_
      rw [div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg x)]
    have hunion : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * h) ∪
        {x : EuclideanSpace ℝ (Fin n) | h < ‖x‖} = Set.univ := by
      ext x
      simp only [Set.mem_union, Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred_eq,
        Set.mem_univ, iff_true]
      by_cases hx : ‖x‖ ≤ 2 * h
      · exact Or.inl hx
      · exact Or.inr (by linarith)
    rw [← integrableOn_univ, ← hunion]
    exact hball.union hext
  have hfun_sub : ∀ x, f1 x - g 0 * f2 x =
      partialDerivPow j N (fun y ↦ r y * (s y * monomial ξ y)) x := by
    intro x
    have hcd1 : ContDiff ℝ N (fun y ↦ g y * s y * monomial ξ y * radialCutoff n (h⁻¹ • y)) :=
      (hg.contDiff_and_integrable_cutoff_prod s ξ hh).1
    have hcd2 : ContDiff ℝ N (fun y ↦ g 0 * (radialCutoff n (h⁻¹ • y) * (s y * monomial ξ y))) := by
      have ht := hasTemperateGrowth_kernel_monomial_cutoff s ξ hh
      have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
            g 0 * (radialCutoff n (h⁻¹ • y) * (s y * monomial ξ y))) =
          fun y ↦ g 0 * (s y * monomial ξ y * radialCutoff n (h⁻¹ • y)) := by funext y; ring
      rw [heq]
      exact contDiff_const.mul (ht.1.of_le (by simp))
    have heq_fn : (fun y ↦ r y * (s y * monomial ξ y)) =
        fun y ↦ (g y * s y * monomial ξ y * radialCutoff n (h⁻¹ • y)) -
          (g 0 * (radialCutoff n (h⁻¹ • y) * (s y * monomial ξ y))) := by
      funext y; simp only [r]; ring
    have hlin1 : partialDerivPow j N (fun y ↦ r y * (s y * monomial ξ y)) x =
        f1 x - partialDerivPow j N
          (fun y ↦ g 0 * (radialCutoff n (h⁻¹ • y) * (s y * monomial ξ y))) x := by
      rw [heq_fn]
      exact partialDerivPow_sub j N hcd1 hcd2 x
    have hlin2 : partialDerivPow j N
        (fun y ↦ g 0 * (radialCutoff n (h⁻¹ • y) * (s y * monomial ξ y))) x = g 0 * f2 x := by
      have ht := hasTemperateGrowth_kernel_monomial_cutoff s ξ hh
      have hcd_base : ContDiff ℝ N (fun y ↦ radialCutoff n (h⁻¹ • y) * (s y * monomial ξ y)) := by
        have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
              radialCutoff n (h⁻¹ • y) * (s y * monomial ξ y)) =
            fun y ↦ s y * monomial ξ y * radialCutoff n (h⁻¹ • y) := by funext y; ring
        rw [heq]; exact ht.1.of_le (by simp)
      rw [partialDerivPow_mul isOpen_univ j N contDiff_const.contDiffOn hcd_base.contDiffOn
        (Set.mem_univ x), Finset.sum_eq_single N]
      · simp [f2]
      · intro l hl hlN
        have hpos : 1 ≤ N - l := by have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl); omega
        rw [partialDerivPow_eq_zero_of_eventuallyEq_const Filter.EventuallyEq.rfl j hpos]
        ring
      · intro hmem; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self N)) hmem
    rw [hlin1, hlin2]
  change 𝓕 (fun x ↦ (f1 x : ℂ)) (h⁻¹ • EuclideanSpace.intPoint k) -
      (g 0 : ℂ) * 𝓕 (fun x ↦ (f2 x : ℂ)) (h⁻¹ • EuclideanSpace.intPoint k) = _
  simp only [Real.fourier_eq]
  have hmul2 : (g 0 : ℂ) * ∫ x, 𝐞 (-⟪x, h⁻¹ • EuclideanSpace.intPoint k⟫) • (f2 x : ℂ) =
      ∫ x, 𝐞 (-⟪x, h⁻¹ • EuclideanSpace.intPoint k⟫) • ((g 0 : ℂ) * (f2 x : ℂ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [Circle.smul_def, smul_eq_mul]
    ring
  rw [hmul2, ← integral_sub]
  · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [Circle.smul_def, smul_eq_mul]
    rw [← mul_sub, ← Complex.ofReal_mul, ← Complex.ofReal_sub, hfun_sub x]
  · exact (Real.fourierIntegral_convergent_iff (h⁻¹ • EuclideanSpace.intPoint k)).2 hf1_int
  · have hf2_mul : Integrable (fun x ↦ (g 0 : ℂ) * (f2 x : ℂ)) volume := hf2_int.const_mul _
    exact (Real.fourierIntegral_convergent_iff (h⁻¹ • EuclideanSpace.intPoint k)).2 hf2_mul

/-- Helper: `L¹` bound on `∂_j^N (r · s_ξ)` for `0 < h ≤ 1`. -/
private lemma integral_abs_remainder_le {N p : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : HasPolyDecayDeriv N g) (s : WeaklySingularKernel n) (ξ : Fin n → ℕ)
    (hN : (p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ) < N)
    (hg_vanish : ∀ α : Fin n → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ p → multiPartialDeriv α g 0 = 0) :
    ∃ C > 0, ∀ (j : Fin n) (h : ℝ), 0 < h → h ≤ 1 →
      ∫ x, |partialDerivPow j N
          (fun y ↦ radialCutoff n (h⁻¹ • y) * (g y - g 0) * (s y * monomial ξ y)) x| ≤
        C * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ) - N) := by
  have hall : ∀ (j : Fin n) (m : Fin (N + 1)), ∃ C > 0, ∀ h : ℝ, 0 < h → h ≤ 1 →
      IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
        |partialDerivPow j m.1 (fun y ↦ radialCutoff n (h⁻¹ • y) * (g y - g 0)) x *
          partialDerivPow j (N - m.1) (fun y ↦ s y * monomial ξ y) x|)
        {x : EuclideanSpace ℝ (Fin n) | h < ‖x‖} volume ∧
      (∫ x in {x : EuclideanSpace ℝ (Fin n) | h / 2 < ‖x‖ ∧ ‖x‖ ≤ h},
        |partialDerivPow j m.1 (fun y ↦ radialCutoff n (h⁻¹ • y) * (g y - g 0)) x *
          partialDerivPow j (N - m.1) (fun y ↦ s y * monomial ξ y) x|) +
      (∫ x in {x : EuclideanSpace ℝ (Fin n) | h < ‖x‖},
        |partialDerivPow j m.1 (fun y ↦ radialCutoff n (h⁻¹ • y) * (g y - g 0)) x *
          partialDerivPow j (N - m.1) (fun y ↦ s y * monomial ξ y) x|) ≤
        C * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ) - N) := by
    intro j m
    have hm : m.1 ≤ N := Nat.lt_succ_iff.1 m.2
    obtain ⟨C₁, hC₁, hbd₁⟩ := exists_bound_annulus_term hg s ξ hN hg_vanish j hm
    obtain ⟨C₂, hC₂, hbd₂⟩ := exists_bound_exterior_term hg s ξ hN hg_vanish j hm
    refine ⟨C₁ + C₂, by positivity, fun h hh hh1 ↦ ?_⟩
    have h1 := hbd₁ h hh hh1
    obtain ⟨hint, h2⟩ := hbd₂ h hh hh1
    exact ⟨hint, by linarith⟩
  choose Cjm hCjm_pos hCjm using hall
  let Cj : Fin n → ℝ := fun j ↦ ∑ m : Fin (N + 1), (N.choose m.1 : ℝ) * Cjm j m
  set Ctot : ℝ := (∑ j : Fin n, Cj j) + 1
  have hCtot_pos : 0 < Ctot := by
    have hnn : 0 ≤ ∑ j : Fin n, Cj j := Finset.sum_nonneg fun j _ ↦
      Finset.sum_nonneg fun m _ ↦ mul_nonneg (Nat.cast_nonneg _) (hCjm_pos j m).le
    linarith
  refine ⟨Ctot, hCtot_pos, fun j h hh hh1 ↦ ?_⟩
  let r : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ radialCutoff n (h⁻¹ • y) * (g y - g 0)
  have hr_cd : ContDiff ℝ N r :=
    (((contDiff_radialCutoff n).comp (contDiff_id.const_smul h⁻¹)).of_le (by simp)).mul
      (hg.contDiff.sub contDiff_const)
  let T : Fin (N + 1) → EuclideanSpace ℝ (Fin n) → ℝ := fun m x ↦
    |partialDerivPow j m.1 r x * partialDerivPow j (N - m.1) (fun y ↦ s y * monomial ξ y) x|
  let G : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∑ m : Fin (N + 1), (N.choose m.1 : ℝ) * T m x
  have hle_G : ∀ x : EuclideanSpace ℝ (Fin n), h / 2 < ‖x‖ →
      |partialDerivPow j N (fun y ↦ r y * (s y * monomial ξ y)) x| ≤ G x := by
    intro x hx
    have hx0 : x ≠ 0 := norm_pos_iff.1 (lt_trans (by positivity) hx)
    have hopen0 : IsOpen ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := isClosed_singleton.isOpen_compl
    have hs_cd : ContDiffOn ℝ N (fun y ↦ s y * monomial ξ y) {0}ᶜ :=
      (s.contDiffOn_compl_zero.mul (contDiff_monomial ξ).contDiffOn).of_le (by simp)
    rw [partialDerivPow_mul hopen0 j N hr_cd.contDiffOn hs_cd (Set.mem_compl_singleton_iff.2 hx0)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    rw [← Fin.sum_univ_eq_sum_range]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun l ↦ ?_
    have hl : l.1 ≤ N := Nat.lt_succ_iff.1 l.2
    have hrev : (Fin.revPerm l).1 = N - l.1 := by simp [Fin.revPerm]
    have hsub : N - (N - l.1) = l.1 := Nat.sub_sub_self hl
    simp only [T, hrev, hsub, Nat.choose_symm hl, mul_assoc, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (N.choose l.1))]
  have hzero_ball : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ < h / 2 →
      partialDerivPow j N (fun y ↦ r y * (s y * monomial ξ y)) x = 0 := fun x hx ↦ by
    have heq : (fun y ↦ r y * (s y * monomial ξ y)) =
        fun y ↦ radialCutoff n (h⁻¹ • y) * ((g y - g 0) * (s y * monomial ξ y)) := by
      funext y; simp only [r]; ring
    rw [heq]; exact partialDerivPow_eq_zero_of_norm_lt_half j N hh hx
  have hmeas_ext : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | h < ‖x‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hmeas_gt : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | h / 2 < ‖x‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hdisj_ae : Disjoint {x : EuclideanSpace ℝ (Fin n) | h / 2 < ‖x‖ ∧ ‖x‖ ≤ h}
      {x : EuclideanSpace ℝ (Fin n) | h < ‖x‖} := by
    rw [Set.disjoint_left]; intro x hx1 hx2; exact not_lt.2 hx1.2 hx2
  have hun_gt : {x : EuclideanSpace ℝ (Fin n) | h / 2 < ‖x‖} =
      {x : EuclideanSpace ℝ (Fin n) | h / 2 < ‖x‖ ∧ ‖x‖ ≤ h} ∪
        {x : EuclideanSpace ℝ (Fin n) | h < ‖x‖} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_union]
    exact ⟨fun hxh ↦ if hx1 : ‖x‖ ≤ h then Or.inl ⟨hxh, hx1⟩ else Or.inr (not_le.1 hx1),
      fun h' ↦ h'.elim And.left fun hx1 ↦ by linarith⟩
  have hterm_int_ann : ∀ m : Fin (N + 1),
      IntegrableOn (T m) {x : EuclideanSpace ℝ (Fin n) | h / 2 < ‖x‖ ∧ ‖x‖ ≤ h} volume := fun m ↦ by
    have hm : m.1 ≤ N := Nat.lt_succ_iff.1 m.2
    have hopen0 : IsOpen ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := isClosed_singleton.isOpen_compl
    have h1 : Continuous (partialDerivPow j m.1 r) :=
      (contDiff_partialDerivPow (m := (0 : ℕ)) hr_cd j m.1 (by
        have : 0 + m.1 ≤ N := by omega
        exact_mod_cast this)).continuous
    have hs_cd : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun y ↦ s y * monomial ξ y) {0}ᶜ :=
      s.contDiffOn_compl_zero.mul (contDiff_monomial ξ).contDiffOn
    have h2 : ContinuousOn (partialDerivPow j (N - m.1) (fun y ↦ s y * monomial ξ y)) {0}ᶜ :=
      (contDiffOn_partialDerivPow (m := (0 : ℕ)) hs_cd hopen0 j (N - m.1) (by simp)).continuousOn
    have hsubK : {x : EuclideanSpace ℝ (Fin n) | h / 2 < ‖x‖ ∧ ‖x‖ ≤ h} ⊆
        {x : EuclideanSpace ℝ (Fin n) | h / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ h} := fun _ hx ↦ ⟨hx.1.le, hx.2⟩
    have hK_comp : IsCompact {x : EuclideanSpace ℝ (Fin n) | h / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ h} := by
      refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) h).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)) fun x hx ↦ ?_
      simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
    have hK_sub0 : {x : EuclideanSpace ℝ (Fin n) | h / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ h} ⊆ ({0}ᶜ) := fun x hx ↦
      Set.mem_compl_singleton_iff.2 (norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hx.1))
    exact (((h1.continuousOn.mul h2).abs).mono hK_sub0).integrableOn_compact hK_comp
      |>.mono_set hsubK
  have hterm_int_ext : ∀ m : Fin (N + 1),
      IntegrableOn (T m) {x : EuclideanSpace ℝ (Fin n) | h < ‖x‖} volume :=
    fun m ↦ (hCjm j m h hh hh1).1
  have hterm_gt : ∀ m : Fin (N + 1), IntegrableOn (fun x ↦ (N.choose m.1 : ℝ) * T m x)
      {x : EuclideanSpace ℝ (Fin n) | h / 2 < ‖x‖} volume := fun m ↦ by
    rw [hun_gt]; exact ((hterm_int_ann m).union (hterm_int_ext m)).const_mul _
  have hG_int_and_eq :
      IntegrableOn G {x : EuclideanSpace ℝ (Fin n) | h / 2 < ‖x‖} volume ∧
      ∫ x in {x : EuclideanSpace ℝ (Fin n) | h / 2 < ‖x‖}, G x =
        ∑ m : Fin (N + 1), (N.choose m.1 : ℝ) *
          ((∫ x in {x : EuclideanSpace ℝ (Fin n) | h / 2 < ‖x‖ ∧ ‖x‖ ≤ h}, T m x) +
           (∫ x in {x : EuclideanSpace ℝ (Fin n) | h < ‖x‖}, T m x)) := by
    have hfold : ∀ S : Finset (Fin (N + 1)),
        IntegrableOn (fun x ↦ ∑ m ∈ S, (N.choose m.1 : ℝ) * T m x)
          {x : EuclideanSpace ℝ (Fin n) | h / 2 < ‖x‖} volume ∧
        ∫ x in {x : EuclideanSpace ℝ (Fin n) | h / 2 < ‖x‖},
            (∑ m ∈ S, (N.choose m.1 : ℝ) * T m x) =
          ∑ m ∈ S, (N.choose m.1 : ℝ) *
            ((∫ x in {x : EuclideanSpace ℝ (Fin n) | h / 2 < ‖x‖ ∧ ‖x‖ ≤ h}, T m x) +
             (∫ x in {x : EuclideanSpace ℝ (Fin n) | h < ‖x‖}, T m x)) := by
      intro S; classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        simp_rw [Finset.sum_insert ha]
        refine ⟨(hterm_gt a).add ih.1, ?_⟩
        rw [integral_add (hterm_gt a) ih.1, ih.2, integral_const_mul, hun_gt,
          setIntegral_union hdisj_ae hmeas_ext (hterm_int_ann a) (hterm_int_ext a)]
    exact hfold Finset.univ
  have hcont_lhs : Continuous (fun x ↦
      |partialDerivPow j N (fun y ↦ r y * (s y * monomial ξ y)) x|) := by
    have hcd : ContDiff ℝ N (fun y ↦ r y * (s y * monomial ξ y)) := by
      have ht := hasTemperateGrowth_kernel_monomial_cutoff s ξ hh
      have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ r y * (s y * monomial ξ y)) =
          fun y ↦ (g y - g 0) * (s y * monomial ξ y * radialCutoff n (h⁻¹ • y)) := by
        funext y; simp only [r]; ring
      rw [heq]; exact (hg.contDiff.sub contDiff_const).mul (ht.1.of_le (by simp))
    exact (contDiff_partialDerivPow (m := (0 : ℕ)) hcd j N (by simp)).continuous.abs
  have hlhs_int_gt : IntegrableOn (fun x ↦
      |partialDerivPow j N (fun y ↦ r y * (s y * monomial ξ y)) x|)
      {x : EuclideanSpace ℝ (Fin n) | h / 2 < ‖x‖} volume :=
    hG_int_and_eq.1.mono' hcont_lhs.aestronglyMeasurable.restrict
      (ae_restrict_of_forall_mem hmeas_gt fun x hx ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hle_G x hx)
  have hsplit_all :
      (∫ x, |partialDerivPow j N (fun y ↦ r y * (s y * monomial ξ y)) x|) =
        ∫ x in {x : EuclideanSpace ℝ (Fin n) | h / 2 < ‖x‖},
          |partialDerivPow j N (fun y ↦ r y * (s y * monomial ξ y)) x| := by
    rw [← integral_indicator hmeas_gt]
    refine integral_congr_ae ?_
    have hsph : volume (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) (h / 2)) = 0 :=
      Measure.addHaar_sphere_of_ne_zero volume 0 (by positivity)
    filter_upwards [compl_mem_ae_iff.2 hsph] with x hx
    have hne : ‖x‖ ≠ h / 2 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    rcases lt_trichotomy ‖x‖ (h / 2) with hlt | heq | hgt
    · have hxS : x ∉ {y : EuclideanSpace ℝ (Fin n) | h / 2 < ‖y‖} := not_lt.2 hlt.le
      simp [hxS, hzero_ball x hlt]
    · exact absurd heq hne
    · have hxS : x ∈ {y : EuclideanSpace ℝ (Fin n) | h / 2 < ‖y‖} := hgt
      simp [hxS]
  have hmonoG := setIntegral_mono_on hlhs_int_gt hG_int_and_eq.1 hmeas_gt hle_G
  have hbound_j :
      ∑ m : Fin (N + 1), (N.choose m.1 : ℝ) *
          ((∫ x in {x : EuclideanSpace ℝ (Fin n) | h / 2 < ‖x‖ ∧ ‖x‖ ≤ h}, T m x) +
           (∫ x in {x : EuclideanSpace ℝ (Fin n) | h < ‖x‖}, T m x)) ≤
        Cj j * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ) - N) := by
    rw [show Cj j * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ) - N) =
        ∑ m : Fin (N + 1), (N.choose m.1 : ℝ) *
          (Cjm j m * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ) - N)) by
      simp only [Cj, Finset.sum_mul, mul_assoc]]
    exact Finset.sum_le_sum fun m _ ↦
      mul_le_mul_of_nonneg_left (hCjm j m h hh hh1).2 (Nat.cast_nonneg _)
  have hCj_le : Cj j ≤ Ctot := by
    have h1 : Cj j ≤ ∑ i : Fin n, Cj i := Finset.single_le_sum (f := Cj) (fun i _ ↦
      Finset.sum_nonneg fun m _ ↦ mul_nonneg (Nat.cast_nonneg _) (hCjm_pos i m).le)
      (Finset.mem_univ j)
    simp only [Ctot]
    linarith
  calc ∫ x, |partialDerivPow j N (fun y ↦ r y * (s y * monomial ξ y)) x|
      = ∫ x in {x : EuclideanSpace ℝ (Fin n) | h / 2 < ‖x‖},
          |partialDerivPow j N (fun y ↦ r y * (s y * monomial ξ y)) x| := hsplit_all
    _ ≤ ∫ x in {x : EuclideanSpace ℝ (Fin n) | h / 2 < ‖x‖}, G x := hmonoG
    _ = ∑ m : Fin (N + 1), (N.choose m.1 : ℝ) *
          ((∫ x in {x : EuclideanSpace ℝ (Fin n) | h / 2 < ‖x‖ ∧ ‖x‖ ≤ h}, T m x) +
           (∫ x in {x : EuclideanSpace ℝ (Fin n) | h < ‖x‖}, T m x)) := hG_int_and_eq.2
    _ ≤ Cj j * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ) - N) := hbound_j
    _ ≤ Ctot * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ) - N) :=
        mul_le_mul_of_nonneg_right hCj_le (Real.rpow_nonneg hh.le _)

/-- Pointwise lattice-norm comparison `((2π |k_j|)^N)⁻¹ ≤ (√n / (2π))^N * ‖k‖^(-N)` for `k ≠ 0`. -/
private lemma inv_two_pi_abs_maxCoord_pow_le (s : WeaklySingularKernel n) (N : ℕ)
    {k : Fin n → ℤ} (hk : k ≠ 0) :
    ((2 * Real.pi * |(k (maxCoord k s.n_pos) : ℝ)|) ^ N)⁻¹ ≤
      (Real.sqrt n / (2 * Real.pi)) ^ N * ‖EuclideanSpace.intPoint k‖ ^ (-(N : ℝ)) := by
  set j := maxCoord k s.n_pos
  have hkj_pos : 0 < |(k j : ℝ)| := lt_of_lt_of_le zero_lt_one (one_le_abs_maxCoord hk s.n_pos)
  have hnorm_k_pos : 0 < ‖EuclideanSpace.intPoint k‖ := norm_pos_iff.2 (by simp [hk])
  have hsqrt : ‖EuclideanSpace.intPoint k‖ ≤ Real.sqrt n * |(k j : ℝ)| :=
    norm_intPoint_le_sqrt_mul_abs_maxCoord k s.n_pos
  have hdiv_le : (2 * Real.pi * |(k j : ℝ)|)⁻¹ ≤
      (Real.sqrt n / (2 * Real.pi)) * ‖EuclideanSpace.intPoint k‖⁻¹ := by
    have hpi : 0 < 2 * Real.pi := by positivity
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    calc (1 : ℝ) = ‖EuclideanSpace.intPoint k‖ * ‖EuclideanSpace.intPoint k‖⁻¹ :=
          (mul_inv_cancel₀ hnorm_k_pos.ne').symm
      _ ≤ (Real.sqrt n * |(k j : ℝ)|) * ‖EuclideanSpace.intPoint k‖⁻¹ :=
          mul_le_mul_of_nonneg_right hsqrt (inv_nonneg.2 hnorm_k_pos.le)
      _ = Real.sqrt n / (2 * Real.pi) * ‖EuclideanSpace.intPoint k‖⁻¹ *
            (2 * Real.pi * |(k j : ℝ)|) := by
          field_simp [hpi.ne']
  have hpow := pow_le_pow_left₀ (by positivity) hdiv_le N
  rwa [mul_pow, inv_pow, inv_pow, ← Real.rpow_natCast ‖EuclideanSpace.intPoint k‖ N,
    ← Real.rpow_neg hnorm_k_pos.le] at hpow

/-- Auxiliary Fourier mode asymptotic estimate under `HasPolyDecayDeriv N g` for `0 < h ≤ 1` and
`k ≠ 0`. -/
private theorem claim_fourierMode_estimate_le_one {N p : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : HasPolyDecayDeriv N g)
    (s : WeaklySingularKernel n) (ξ : Fin n → ℕ)
    (hN : (p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ) < N)
    (hg_vanish : ∀ α : Fin n → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ p → multiPartialDeriv α g 0 = 0) :
    ∃ C > 0, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ k : Fin n → ℤ, k ≠ 0 →
      ‖fourierMode s ξ g h k -
          (g 0 : ℂ) * spectralWeight s ξ N k *
            ((h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) : ℝ) : ℂ) *
            ((2 * Real.pi * (k (maxCoord k s.n_pos) : ℝ) : ℂ) ^ N)⁻¹‖ ≤
        C * ‖EuclideanSpace.intPoint k‖ ^ (-(N : ℝ)) *
          h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) := by
  obtain ⟨Ctot, hCtot_pos, hCtot⟩ := integral_abs_remainder_le hg s ξ hN hg_vanish
  set Kscale : ℝ := (Real.sqrt n / (2 * Real.pi)) ^ N
  have hKscale_pos : 0 < Kscale := by
    have hn_pos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.2 (Nat.cast_pos.2 s.n_pos)
    positivity
  refine ⟨Kscale * Ctot, by positivity, fun h hh hh1 k hk ↦ ?_⟩
  set j := maxCoord k s.n_pos
  have hN_deg : s.δ + (∑ i : Fin n, ξ i : ℕ) < N := by linarith [Nat.cast_nonneg (α := ℝ) p]
  have hdiff_eq := fourierMode_sub_spectralWeight_eq hg s ξ hN_deg hh hk
  have hF_bound :
      ‖𝓕 (fun x : EuclideanSpace ℝ (Fin n) ↦
          ((partialDerivPow j N
              (fun y ↦ radialCutoff n (h⁻¹ • y) * (g y - g 0) * (s y * monomial ξ y)) x : ℝ) : ℂ))
          (h⁻¹ • EuclideanSpace.intPoint k)‖ ≤
        Ctot * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ) - N) := by
    refine (Real.norm_fourier_le_integral_norm _ _).trans ?_
    have hnorm_eq :
        (∫ x, ‖((partialDerivPow j N
            (fun y ↦ radialCutoff n (h⁻¹ • y) * (g y - g 0) * (s y * monomial ξ y)) x : ℝ) : ℂ)‖) =
          ∫ x, |partialDerivPow j N
            (fun y ↦ radialCutoff n (h⁻¹ • y) * (g y - g 0) * (s y * monomial ξ y)) x| := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ by simp [Complex.norm_real])
    rw [hnorm_eq]
    exact hCtot j h hh hh1
  rw [hdiff_eq, norm_mul, norm_pow, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg hh.le, Complex.norm_mul, Complex.norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
  have hkj_le : (h / (2 * Real.pi * |(k j : ℝ)|)) ^ N ≤
      Kscale * ‖EuclideanSpace.intPoint k‖ ^ (-(N : ℝ)) * h ^ N := by
    rw [div_eq_mul_inv, mul_pow, inv_pow, mul_comm (h ^ N)]
    exact mul_le_mul_of_nonneg_right (inv_two_pi_abs_maxCoord_pow_le s N hk) (pow_nonneg hh.le N)
  have hpow_h : h ^ N * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ) - N) =
      h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) := by
    rw [← Real.rpow_natCast h N, ← Real.rpow_add hh]
    congr 1
    ring
  calc (h / (2 * Real.pi * |(k j : ℝ)|)) ^ N *
          ‖𝓕 (fun x : EuclideanSpace ℝ (Fin n) ↦
              ((partialDerivPow j N
                  (fun y ↦ radialCutoff n (h⁻¹ • y) * (g y - g 0) * (s y * monomial ξ y)) x : ℝ) :
                ℂ))
              (h⁻¹ • EuclideanSpace.intPoint k)‖
      ≤ (Kscale * ‖EuclideanSpace.intPoint k‖ ^ (-(N : ℝ)) * h ^ N) *
          (Ctot * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ) - N)) :=
        mul_le_mul hkj_le hF_bound (norm_nonneg _) (by positivity)
    _ = Kscale * Ctot * ‖EuclideanSpace.intPoint k‖ ^ (-(N : ℝ)) *
          (h ^ N * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ) - N)) := by ring
    _ = Kscale * Ctot * ‖EuclideanSpace.intPoint k‖ ^ (-(N : ℝ)) *
          h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) := by rw [hpow_h]

/-- Helper: `L¹` bound on `∂_j^N (g · s_ξ · Ψ(h⁻¹ • ·))` for `1 < h`. -/
private lemma integral_abs_cutoff_prod_gt_one {N : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : HasPolyDecayDeriv N g) (s : WeaklySingularKernel n) (ξ : Fin n → ℕ) :
    ∃ C > 0, ∀ (j : Fin n) (h : ℝ), 1 < h →
      ∫ x, |partialDerivPow j N
          (fun y ↦ g y * s y * monomial ξ y * radialCutoff n (h⁻¹ • y)) x| ≤
        C * h ^ (-(N : ℝ)) := by
  have hA_all : ∀ (j : Fin n) (q : ℕ), ∃ A > 0, ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      |partialDerivPow j q (fun y ↦ s y * monomial ξ y) x| ≤
        A / ‖x‖ ^ ((n : ℝ) - s.δ + q - (∑ i : Fin n, ξ i : ℕ)) :=
    fun j q ↦ exists_bound_partialDerivPow_kernel_mul_monomial s ξ q j
  choose A hA_pos hA using hA_all
  choose BΨ hBΨ_pos hBΨ using exists_bound_partialDerivPow_radialCutoff n
  let Kq : Fin (N + 1) → ℕ := fun q ↦ (N - q.1) + (∑ i : Fin n, ξ i) + Nat.ceil s.δ + 1
  have hBg_all : ∀ (j : Fin n) (q : Fin (N + 1)) (l : Fin (N - q.1 + 1)),
      ∃ Bg > 0, ∀ x : EuclideanSpace ℝ (Fin n),
        (1 + ‖x‖) ^ (Kq q) * |partialDerivPow j l.1 g x| ≤ Bg := by
    intro j q l
    have hlN : l.1 ≤ N := (Nat.lt_succ_iff.1 l.2).trans (Nat.sub_le N q.1)
    exact hg.exists_bound_partialDerivPow j hlN (Kq q)
  choose Bg hBg_pos hBg using hBg_all
  set β : ℝ := -(n : ℝ) - (N : ℝ) - ((Nat.ceil s.δ : ℝ) - s.δ + 1)
  have hceil : s.δ ≤ (Nat.ceil s.δ : ℝ) := Nat.le_ceil s.δ
  have hβ_lt : β < -(n : ℝ) := by simp only [β]; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hβ_le_negN : β + (n : ℝ) ≤ -(N : ℝ) := by simp only [β]; linarith
  let Cpw_j : Fin n → ℝ := fun j ↦
    ∑ q : Fin (N + 1), (N.choose q.1 : ℝ) * A j q.1 *
      ∑ l : Fin (N - q.1 + 1), ((N - q.1).choose l.1 : ℝ) * BΨ j (N - q.1 - l.1) * Bg j q l
  have hCpw_j_nn : ∀ j : Fin n, 0 ≤ Cpw_j j := fun j ↦
    Finset.sum_nonneg fun q _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA_pos j q.1).le)
        (Finset.sum_nonneg fun l _ ↦
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hBΨ_pos j _).le) (hBg_pos j q l).le)
  set Cpw : ℝ := (∑ j : Fin n, Cpw_j j) + 1
  have hCpw_pos : 0 < Cpw := by
    have : 0 ≤ ∑ j : Fin n, Cpw_j j := Finset.sum_nonneg fun j _ ↦ hCpw_j_nn j
    linarith
  set Ctot : ℝ := Cpw * sphereAreaConst n * ((2⁻¹ : ℝ) ^ (β + n) / (-(β + n))) + 1
  have hden_pos : 0 < -(β + n) := by simp only [β]; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hCtot_pos : 0 < Ctot := by
    have hsa := sphereAreaConst_nonneg n
    have h2pow : 0 < (2⁻¹ : ℝ) ^ (β + n) := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  refine ⟨Ctot, hCtot_pos, fun j h hh1 ↦ ?_⟩
  have hh : 0 < h := zero_lt_one.trans hh1
  let f : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ g y * s y * monomial ξ y * radialCutoff n (h⁻¹ • y)
  obtain ⟨hf_cd, hf_int⟩ := hg.contDiff_and_integrable_cutoff_prod s ξ hh
  have hfN_cont : Continuous (partialDerivPow j N f) :=
    (contDiff_partialDerivPow (m := (0 : ℕ)) hf_cd j N (by simp)).continuous
  have hfN_int : Integrable (fun x ↦ |partialDerivPow j N f x|) volume :=
    (hf_int N le_rfl).norm.mono' hfN_cont.abs.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact abs_partialDerivPow_le_norm_iteratedFDeriv hf_cd j x)
  have hzero_ball : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ < h / 2 →
      partialDerivPow j N f x = 0 := fun x hx ↦ by
    have heq : f = fun y ↦ radialCutoff n (h⁻¹ • y) * (g y * s y * monomial ξ y) := by
      funext y; simp only [f]; ring
    rw [heq]; exact partialDerivPow_eq_zero_of_norm_lt_half j N hh hx
  let S : Set (EuclideanSpace ℝ (Fin n)) := {x | h / 2 < ‖x‖}
  have hmeas_S : MeasurableSet S := (isOpen_lt continuous_const continuous_norm).measurableSet
  have hint_eq_S : (∫ x, |partialDerivPow j N f x|) = ∫ x in S, |partialDerivPow j N f x| := by
    rw [← integral_indicator hmeas_S]
    refine integral_congr_ae ?_
    have hsph : volume (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) (h / 2)) = 0 :=
      Measure.addHaar_sphere_of_ne_zero volume 0 (by positivity)
    filter_upwards [compl_mem_ae_iff.2 hsph] with x hx
    have hne : ‖x‖ ≠ h / 2 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    rcases lt_trichotomy ‖x‖ (h / 2) with hlt | heq | hgt
    · have hxS : x ∉ S := not_lt.2 hlt.le
      simp [hxS, hzero_ball x hlt]
    · exact absurd heq hne
    · have hxS : x ∈ S := hgt
      simp [hxS]
  have hpw : ∀ x ∈ S, |partialDerivPow j N f x| ≤ Cpw * ‖x‖ ^ β := by
    intro x hx
    have hxh : h / 2 < ‖x‖ := hx
    have hnx : 0 < ‖x‖ := lt_trans (half_pos hh) hxh
    have hx0 : x ≠ 0 := norm_pos_iff.1 hnx
    let r₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ radialCutoff n (h⁻¹ • y) * g y
    have hf_eq : f = fun y ↦ r₀ y * (s y * monomial ξ y) := by funext y; simp only [f, r₀]; ring
    have hr₀_cd : ContDiff ℝ N r₀ :=
      (((contDiff_radialCutoff n).comp (contDiff_id.const_smul h⁻¹)).of_le (by simp)).mul
        hg.contDiff
    have hopen0 : IsOpen ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := isClosed_singleton.isOpen_compl
    have hs_cd : ContDiffOn ℝ N (fun y ↦ s y * monomial ξ y) {0}ᶜ :=
      (s.contDiffOn_compl_zero.mul (contDiff_monomial ξ).contDiffOn).of_le (by simp)
    rw [hf_eq,
      partialDerivPow_mul hopen0 j N hr₀_cd.contDiffOn hs_cd (Set.mem_compl_singleton_iff.2 hx0)]
    have hsum_q :
        |∑ q ∈ Finset.range (N + 1),
            (N.choose q : ℝ) * partialDerivPow j (N - q) r₀ x *
              partialDerivPow j q (fun y ↦ s y * monomial ξ y) x| ≤ Cpw_j j * ‖x‖ ^ β := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [← Fin.sum_univ_eq_sum_range,
        show Cpw_j j * ‖x‖ ^ β = ∑ q : Fin (N + 1),
          ((N.choose q.1 : ℝ) * A j q.1 *
            ∑ l : Fin (N - q.1 + 1),
              ((N - q.1).choose l.1 : ℝ) * BΨ j (N - q.1 - l.1) * Bg j q l) * ‖x‖ ^ β by
          simp only [Cpw_j, Finset.sum_mul]]
      refine Finset.sum_le_sum fun q _ ↦ ?_
      have hq : q.1 ≤ N := Nat.lt_succ_iff.1 q.2
      have hr₀_q :
          |partialDerivPow j (N - q.1) r₀ x| ≤
            (∑ l : Fin (N - q.1 + 1),
                ((N - q.1).choose l.1 : ℝ) * BΨ j (N - q.1 - l.1) * Bg j q l) *
              ‖x‖ ^ (-(Kq q : ℝ)) := by
        have hΨ_cd : ContDiffOn ℝ (N - q.1 : ℕ) (fun y ↦ radialCutoff n (h⁻¹ • y)) Set.univ :=
          (((contDiff_radialCutoff n).comp (contDiff_id.const_smul h⁻¹)).of_le
            (by simp)).contDiffOn
        have hg_cd_q : ContDiffOn ℝ (N - q.1 : ℕ) g Set.univ :=
          (hg.contDiff.of_le (by exact_mod_cast Nat.sub_le N q.1)).contDiffOn
        rw [partialDerivPow_mul isOpen_univ j (N - q.1) hΨ_cd hg_cd_q (Set.mem_univ x)]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
        refine Finset.sum_le_sum fun l _ ↦ ?_
        rw [partialDerivPow_comp_smul h⁻¹ j (N - q.1 - l.1)
          ((contDiff_radialCutoff n).of_le (by simp)) x]
        have hh_inv_le : (h⁻¹) ^ (N - q.1 - l.1) ≤ 1 :=
          pow_le_one₀ (inv_nonneg.2 hh.le) (inv_le_one_of_one_le₀ hh1.le)
        have hΨ_x := hBΨ j (N - q.1 - l.1) (h⁻¹ • x)
        have hg_x : |partialDerivPow j l.1 g x| ≤ Bg j q l * ‖x‖ ^ (-(Kq q : ℝ)) := by
          have h1 := hBg j q l x
          have h2 : ‖x‖ ^ (Kq q) ≤ (1 + ‖x‖) ^ (Kq q) :=
            pow_le_pow_left₀ hnx.le (by linarith) (Kq q)
          rw [Real.rpow_neg hnx.le, Real.rpow_natCast, ← div_eq_mul_inv,
            le_div_iff₀ (pow_pos hnx (Kq q))]
          exact (mul_comm _ _).trans_le ((mul_le_mul_of_nonneg_right h2 (abs_nonneg _)).trans h1)
        have hBpos := hBΨ_pos j (N - q.1 - l.1)
        have hBgpos := hBg_pos j q l
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_nonneg (pow_nonneg (inv_nonneg.2 hh.le) _)]
        calc ((N - q.1).choose l.1 : ℝ) *
                ((h⁻¹) ^ (N - q.1 - l.1) *
                  |partialDerivPow j (N - q.1 - l.1) (radialCutoff n) (h⁻¹ • x)|) *
                |partialDerivPow j l.1 g x|
            ≤ ((N - q.1).choose l.1 : ℝ) * (1 * BΨ j (N - q.1 - l.1)) *
                (Bg j q l * ‖x‖ ^ (-(Kq q : ℝ))) := by gcongr
          _ = ((N - q.1).choose l.1 : ℝ) * BΨ j (N - q.1 - l.1) * Bg j q l *
                ‖x‖ ^ (-(Kq q : ℝ)) := by ring
      have hs_q : |partialDerivPow j q.1 (fun y ↦ s y * monomial ξ y) x| ≤
          A j q.1 * ‖x‖ ^ (-((n : ℝ) - s.δ + q.1 - (∑ i : Fin n, ξ i : ℕ))) := by
        have h1 := hA j q.1 x hx0
        rwa [div_eq_mul_inv, ← Real.rpow_neg hnx.le] at h1
      have hexp_q : ‖x‖ ^ (-(Kq q : ℝ)) *
          ‖x‖ ^ (-((n : ℝ) - s.δ + q.1 - (∑ i : Fin n, ξ i : ℕ))) = ‖x‖ ^ β := by
        rw [← Real.rpow_add hnx]; congr 1
        simp only [Kq, β, Nat.cast_add, Nat.cast_sub hq, Nat.cast_one]; ring
      have hApos := hA_pos j q.1
      have hsum_l_nn : 0 ≤ ∑ l : Fin (N - q.1 + 1),
          ((N - q.1).choose l.1 : ℝ) * BΨ j (N - q.1 - l.1) * Bg j q l :=
        Finset.sum_nonneg fun l _ ↦
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hBΨ_pos j _).le) (hBg_pos j q l).le
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      calc (N.choose q.1 : ℝ) * |partialDerivPow j (N - q.1) r₀ x| *
              |partialDerivPow j q.1 (fun y ↦ s y * monomial ξ y) x|
          ≤ (N.choose q.1 : ℝ) *
              ((∑ l : Fin (N - q.1 + 1),
                  ((N - q.1).choose l.1 : ℝ) * BΨ j (N - q.1 - l.1) * Bg j q l) *
                ‖x‖ ^ (-(Kq q : ℝ))) *
              (A j q.1 * ‖x‖ ^ (-((n : ℝ) - s.δ + q.1 - (∑ i : Fin n, ξ i : ℕ)))) := by gcongr
        _ = ((N.choose q.1 : ℝ) * A j q.1 *
              ∑ l : Fin (N - q.1 + 1),
                ((N - q.1).choose l.1 : ℝ) * BΨ j (N - q.1 - l.1) * Bg j q l) * ‖x‖ ^ β := by
              rw [← hexp_q]; ring
    have hCpw_le : Cpw_j j ≤ Cpw := by
      have h1 := Finset.single_le_sum (fun i _ ↦ hCpw_j_nn i) (Finset.mem_univ j)
      simp only [Cpw]; linarith
    exact hsum_q.trans (mul_le_mul_of_nonneg_right hCpw_le (Real.rpow_nonneg hnx.le _))
  have hdom : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ Cpw * ‖x‖ ^ β) S volume :=
    (integrableOn_exterior_norm_rpow s.n_pos (half_pos hh) hβ_lt).const_mul Cpw
  have hmono := setIntegral_mono_on hfN_int.integrableOn hdom hmeas_S hpw
  rw [integral_const_mul, setIntegral_exterior_norm_rpow s.n_pos (half_pos hh) hβ_lt] at hmono
  have hh2 : (h / 2) ^ (β + n) = (2⁻¹ : ℝ) ^ (β + n) * h ^ (β + n) := by
    rw [div_eq_mul_inv, mul_comm, Real.mul_rpow (by norm_num) hh.le]
  have hh_exp : h ^ (β + n) ≤ h ^ (-(N : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hh1.le hβ_le_negN
  have hc_nn : 0 ≤ Cpw * sphereAreaConst n * ((2⁻¹ : ℝ) ^ (β + n) / (-(β + n))) := by
    have hsa := sphereAreaConst_nonneg n
    have h2pow : 0 ≤ (2⁻¹ : ℝ) ^ (β + n) := Real.rpow_nonneg (by norm_num) _
    positivity
  calc ∫ x, |partialDerivPow j N f x|
      = ∫ x in S, |partialDerivPow j N f x| := hint_eq_S
    _ ≤ Cpw * (sphereAreaConst n * ((h / 2) ^ (β + n) / -(β + n))) := hmono
    _ = (Cpw * sphereAreaConst n * ((2⁻¹ : ℝ) ^ (β + n) / -(β + n))) * h ^ (β + n) := by
          rw [hh2]; ring
    _ ≤ (Cpw * sphereAreaConst n * ((2⁻¹ : ℝ) ^ (β + n) / -(β + n))) * h ^ (-(N : ℝ)) :=
          mul_le_mul_of_nonneg_left hh_exp hc_nn
    _ ≤ Ctot * h ^ (-(N : ℝ)) := by
          have : 0 ≤ h ^ (-(N : ℝ)) := Real.rpow_nonneg hh.le _
          simp only [Ctot]; nlinarith

/-- Master Fourier mode asymptotic estimate under `HasPolyDecayDeriv N g` for all `h > 0` and
`k ≠ 0`. -/
theorem HasPolyDecayDeriv.claim_fourierMode_estimate {N p : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : HasPolyDecayDeriv N g)
    (s : WeaklySingularKernel n) (ξ : Fin n → ℕ)
    (hN : (p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ) < N)
    (hg_vanish : ∀ α : Fin n → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ p → multiPartialDeriv α g 0 = 0) :
    ∃ C > 0, ∀ h : ℝ, 0 < h → ∀ k : Fin n → ℤ, k ≠ 0 →
      ‖fourierMode s ξ g h k -
          (g 0 : ℂ) * posSpectralWeight s ξ N k *
            ((h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) : ℝ) : ℂ) *
            ((2 * Real.pi * (maxCoordAbs k s.n_pos : ℝ) : ℂ) ^ N)⁻¹‖ ≤
        C * ‖EuclideanSpace.intPoint k‖ ^ (-(N : ℝ)) *
          h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) := by
  obtain ⟨C_le1, hC_le1_pos, hC_le1⟩ := claim_fourierMode_estimate_le_one hg s ξ hN hg_vanish
  obtain ⟨C_gt1, hC_gt1_pos, hC_gt1⟩ := integral_abs_cutoff_prod_gt_one hg s ξ
  obtain ⟨MW, hMW_pos, hMW⟩ := exists_uniform_bound_posSpectralWeight s ξ N
  set Kscale : ℝ := (Real.sqrt n / (2 * Real.pi)) ^ N
  have hKscale_pos : 0 < Kscale := by
    have hn_pos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.2 (Nat.cast_pos.2 s.n_pos)
    positivity
  set C : ℝ := max C_le1 (Kscale * C_gt1 + |g 0| * MW * Kscale)
  refine ⟨C, lt_of_lt_of_le hC_le1_pos (le_max_left _ _), fun h hh k hk ↦ ?_⟩
  by_cases hh1 : h ≤ 1
  · have hrew :
        (g 0 : ℂ) * posSpectralWeight s ξ N k *
            ((h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) : ℝ) : ℂ) *
            ((2 * Real.pi * (maxCoordAbs k s.n_pos : ℝ) : ℂ) ^ N)⁻¹ =
          (g 0 : ℂ) * spectralWeight s ξ N k *
            ((h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) : ℝ) : ℂ) *
            ((2 * Real.pi * (k (maxCoord k s.n_pos) : ℝ) : ℂ) ^ N)⁻¹ := by
      have hp := posSpectralWeight_mul_inv_pow_eq s ξ N hk
      linear_combination (g 0 : ℂ) * ((h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) : ℝ) : ℂ) * hp
    rw [hrew]
    exact (hC_le1 h hh hh1 k hk).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _))
      (Real.rpow_nonneg hh.le _))
  · have hh_gt1 : 1 < h := not_le.1 hh1
    set j := maxCoord k s.n_pos
    have hA_bd :
        ‖fourierMode s ξ g h k‖ ≤
          (Kscale * C_gt1) * ‖EuclideanSpace.intPoint k‖ ^ (-(N : ℝ)) *
            h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) := by
      rw [hg.fourierMode_eq_ibp s ξ hh hk, norm_mul, norm_pow, norm_div, norm_mul, norm_neg,
        Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hh.le, Complex.norm_mul,
        Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
      have hkj_le : (h / (2 * Real.pi * |(k j : ℝ)|)) ^ N ≤
          Kscale * ‖EuclideanSpace.intPoint k‖ ^ (-(N : ℝ)) * h ^ N := by
        rw [div_eq_mul_inv, mul_pow, inv_pow, mul_comm (h ^ N)]
        exact mul_le_mul_of_nonneg_right (inv_two_pi_abs_maxCoord_pow_le s N hk)
          (pow_nonneg hh.le N)
      have hF_bd :
          ‖𝓕 (fun x : EuclideanSpace ℝ (Fin n) ↦
              ((partialDerivPow j N
                  (fun y ↦ g y * s y * monomial ξ y * radialCutoff n (h⁻¹ • y)) x : ℝ) : ℂ))
              (h⁻¹ • EuclideanSpace.intPoint k)‖ ≤ C_gt1 * h ^ (-(N : ℝ)) := by
        exact (Real.norm_fourier_le_integral_norm _ _).trans
          ((integral_congr_ae (ae_of_all _ fun _ ↦ by simp [Complex.norm_real])).trans_le
            (hC_gt1 j h hh_gt1))
      have hpow_cancel : h ^ N * h ^ (-(N : ℝ)) = 1 := by
        rw [← Real.rpow_natCast h N, ← Real.rpow_add hh, add_neg_cancel, Real.rpow_zero]
      have hone_le : (1 : ℝ) ≤ h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) :=
        Real.one_le_rpow hh_gt1.le (by have := s.hδ_pos; positivity)
      calc (h / (2 * Real.pi * |(k j : ℝ)|)) ^ N *
              ‖𝓕 (fun x : EuclideanSpace ℝ (Fin n) ↦
                  ((partialDerivPow j N
                      (fun y ↦ g y * s y * monomial ξ y * radialCutoff n (h⁻¹ • y)) x : ℝ) : ℂ))
                  (h⁻¹ • EuclideanSpace.intPoint k)‖
          ≤ (Kscale * ‖EuclideanSpace.intPoint k‖ ^ (-(N : ℝ)) * h ^ N) *
              (C_gt1 * h ^ (-(N : ℝ))) :=
            mul_le_mul hkj_le hF_bd (norm_nonneg _) (by positivity)
        _ = (Kscale * C_gt1) * ‖EuclideanSpace.intPoint k‖ ^ (-(N : ℝ)) * 1 := by
              rw [show (Kscale * ‖EuclideanSpace.intPoint k‖ ^ (-(N : ℝ)) * h ^ N) *
                    (C_gt1 * h ^ (-(N : ℝ))) =
                  (Kscale * C_gt1) * ‖EuclideanSpace.intPoint k‖ ^ (-(N : ℝ)) *
                    (h ^ N * h ^ (-(N : ℝ))) by ring, hpow_cancel]
        _ ≤ (Kscale * C_gt1) * ‖EuclideanSpace.intPoint k‖ ^ (-(N : ℝ)) *
              h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) :=
            mul_le_mul_of_nonneg_left hone_le (by positivity)
    have hB_bd :
        ‖(g 0 : ℂ) * posSpectralWeight s ξ N k *
            ((h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) : ℝ) : ℂ) *
            ((2 * Real.pi * (maxCoordAbs k s.n_pos : ℝ) : ℂ) ^ N)⁻¹‖ ≤
          (|g 0| * MW * Kscale) * ‖EuclideanSpace.intPoint k‖ ^ (-(N : ℝ)) *
            h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hh.le _),
        norm_inv, norm_pow, Complex.norm_mul, Complex.norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        cast_maxCoordAbs, Real.norm_of_nonneg (abs_nonneg _)]
      have hW_le := hMW k
      have hkj_le := inv_two_pi_abs_maxCoord_pow_le s N hk
      have hh_le : h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) ≤
          h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) :=
        Real.rpow_le_rpow_of_exponent_le hh_gt1.le (by linarith [Nat.cast_nonneg (α := ℝ) p])
      calc |g 0| * ‖posSpectralWeight s ξ N k‖ * h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) *
              ((2 * Real.pi * |(k j : ℝ)|) ^ N)⁻¹
          ≤ |g 0| * MW * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) *
              (Kscale * ‖EuclideanSpace.intPoint k‖ ^ (-(N : ℝ))) := by gcongr
        _ = (|g 0| * MW * Kscale) * ‖EuclideanSpace.intPoint k‖ ^ (-(N : ℝ)) *
              h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) := by ring
    have hC_ge : Kscale * C_gt1 + |g 0| * MW * Kscale ≤ C := le_max_right _ _
    refine (norm_sub_le _ _).trans ((add_le_add hA_bd hB_bd).trans ?_)
    rw [show (Kscale * C_gt1) * ‖EuclideanSpace.intPoint k‖ ^ (-(N : ℝ)) *
            h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) +
          (|g 0| * MW * Kscale) * ‖EuclideanSpace.intPoint k‖ ^ (-(N : ℝ)) *
            h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) =
        (Kscale * C_gt1 + |g 0| * MW * Kscale) * ‖EuclideanSpace.intPoint k‖ ^ (-(N : ℝ)) *
          h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg (norm_nonneg _) _))
      (Real.rpow_nonneg hh.le _)

/-- Fourier mode asymptotic estimate for compactly supported `C^N` test functions (Claim 3.5.1):
for `g ∈ C_c^N(ℝⁿ)` with `N > max (p + 1 + s.δ + |ξ|₁) n` and vanishing derivatives of orders
`1 ≤ |α|₁ ≤ p` at `0`, each nonzero Fourier mode `I_ξ(h, k)` approximates
`g(0) * W(ξ, k) * h^(|ξ|₁ + s.δ) * (2π k_j)^{-N}` (where `W = posSpectralWeight` and
`k_j = maxCoordAbs k s.n_pos = max_l |k_l|`) to error `O(‖k‖^{-N} h^(p + 1 + s.δ + |ξ|₁))`
uniformly for all `h > 0` and `k ∈ ℤⁿ \ {0}`. -/
theorem claim_fourierMode_estimate_compact {N p : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cd : ContDiff ℝ N g) (hg_supp : HasCompactSupport g)
    (s : WeaklySingularKernel n) (ξ : Fin n → ℕ)
    (hN : max ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) (n : ℝ) < N)
    (hg_vanish : ∀ α : Fin n → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ p → multiPartialDeriv α g 0 = 0) :
    ∃ C > 0, ∀ h : ℝ, 0 < h → ∀ k : Fin n → ℤ, k ≠ 0 →
      ‖fourierMode s ξ g h k -
          (g 0 : ℂ) * posSpectralWeight s ξ N k *
            ((h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) : ℝ) : ℂ) *
            ((2 * Real.pi * (maxCoordAbs k s.n_pos : ℝ) : ℂ) ^ N)⁻¹‖ ≤
        C * ‖EuclideanSpace.intPoint k‖ ^ (-(N : ℝ)) *
          h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) :=
  (HasPolyDecayDeriv.of_contDiff_hasCompactSupport hg_cd hg_supp).claim_fourierMode_estimate s ξ
    (lt_of_le_of_lt (le_max_left _ _) hN) hg_vanish

/-- Fourier mode asymptotic estimate for Schwartz test functions (Claim 3.5.1): for
`g ∈ 𝓢(ℝⁿ, ℝ)` with vanishing derivatives of orders `1 ≤ |α|₁ ≤ p` at `0` and any
`N > max (p + 1 + s.δ + |ξ|₁) n`, each nonzero Fourier mode `I_ξ(h, k)` approximates
`g(0) * W(ξ, k) * h^(|ξ|₁ + s.δ) * (2π k_j)^{-N}` (where `W = posSpectralWeight` and
`k_j = maxCoordAbs k s.n_pos = max_l |k_l|`) to error `O(‖k‖^{-N} h^(p + 1 + s.δ + |ξ|₁))`
uniformly for all `h > 0` and `k ∈ ℤⁿ \ {0}`. -/
theorem claim_fourierMode_estimate_schwartz {N p : ℕ} (g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ))
    (s : WeaklySingularKernel n) (ξ : Fin n → ℕ)
    (hN : max ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) (n : ℝ) < N)
    (hg_vanish : ∀ α : Fin n → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ p → multiPartialDeriv α g 0 = 0) :
    ∃ C > 0, ∀ h : ℝ, 0 < h → ∀ k : Fin n → ℤ, k ≠ 0 →
      ‖fourierMode s ξ g h k -
          (g 0 : ℂ) * posSpectralWeight s ξ N k *
            ((h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) : ℝ) : ℂ) *
            ((2 * Real.pi * (maxCoordAbs k s.n_pos : ℝ) : ℂ) ^ N)⁻¹‖ ≤
        C * ‖EuclideanSpace.intPoint k‖ ^ (-(N : ℝ)) *
          h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) :=
  (HasPolyDecayDeriv.of_schwartz N g).claim_fourierMode_estimate s ξ
    (lt_of_le_of_lt (le_max_left _ _) hN) hg_vanish

end ClaimEstimates

end Papers.arxiv_2208_09753

end
