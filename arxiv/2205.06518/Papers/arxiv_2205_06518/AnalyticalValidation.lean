module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Marsic, Christophe Geuzaine,
   Herbert De Gersem, "Transmission operators for the non-overlapping Schwarz method for solving
   Helmholtz problems in rectangular cavities", arXiv:2205.06518,
   https://arxiv.org/abs/2205.06518v3, DOI: https://doi.org/10.1016/j.camwa.2023.02.019. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2205_06518.Generalizations
public import Papers.arxiv_2205_06518.LocalOperators
public import Papers.arxiv_2205_06518.UnboundedComparison

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Analytical Validation, Iteration Operator Spectra, and Benchmark Configurations

This module formalizes Section 7 (`Numerical validation and comparison between the different
operators`) of N. Marsic, C. Geuzaine, and H. De Gersem, *Transmission operators for the
non-overlapping Schwarz method for solving Helmholtz problems in rectangular cavities*
(`arXiv:2205.06518v3`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_06518.IsExcitedCavitySolution`,
  `Papers.arxiv_2205_06518.eq_of_isExcitedCavitySolution`,
  `Papers.arxiv_2205_06518.kyMode`, `Papers.arxiv_2205_06518.kxMode`,
  `Papers.arxiv_2205_06518.closedFormModeProfile`,
  `Papers.arxiv_2205_06518.closedFormCavitySol`,
  `Papers.arxiv_2205_06518.isExcitedCavitySolution_closedFormCavitySol`: left-wall $K$-mode cavity
  BVP,
  uniqueness, closed-form solution, and reference-formula witnesses.
* `Papers.arxiv_2205_06518.cavityTransmissionOp_asymmetry_witness`,
  `Papers.arxiv_2205_06518.cavityL2NormSq`,
  `Papers.arxiv_2205_06518.cavityRelativeL2Error`,
  `Papers.arxiv_2205_06518.cavityRelativeL2Error_eq_zero_iff`:
  operator asymmetry $\mathcal{S}_{01} \neq \mathcal{S}_{10}$ and relative $L^2(\Omega)$ error.
* `Papers.arxiv_2205_06518.robinRefl01`, `Papers.arxiv_2205_06518.robinRefl10`,
  `Papers.arxiv_2205_06518.modeIterMatrixA`,
  `Papers.arxiv_2205_06518.modeSystemMatrixF`,
  `Papers.arxiv_2205_06518.IsSchwarzStep.interfaceRobinPair_sineWaveMode_step`,
  `Papers.arxiv_2205_06518.exists_ne_zero_modeSystemMatrixF_mulVec_eq_iff`,
  `Papers.arxiv_2205_06518.modeSystemMatrixF_mul_conjTranspose_ne_iff`,
  `Papers.arxiv_2205_06518.exists_cavityOO0_nonNormal_and_complex_eigenvalue_witness`: $2 \times
  2$ Robin
  mode iteration/system matrices, spectrum, unit-disk/circle localization, and non-normality.
* `Papers.arxiv_2205_06518.isNonResonantWavenumber_of_benchmark`,
  `Papers.arxiv_2205_06518.card_filter_propagatingModes_of_benchmark`,
  `Papers.arxiv_2205_06518.minPoleAuxTerms_uniformEight_maxWallDist_of_benchmark`: benchmark
  non-resonance,
  exact $25$ propagating modes, and $N_{\min}^{\mathrm{pole}} = 44 > 8$ on $D = 8$ subdomains.

## Source correspondence

* `\label{sec:validation}`, `\label{eq:kxy}`
  (`ddm.tex:1245–1257, 1323–1335`): Section 1; `\label{eq:error:l2}` and operator asymmetry
  (`ddm.tex:1272–1274, 1336–1345, 1388`): Section 2; `\label{sec:validation:spectrum}`
  (`ddm.tex:1446–1525`): Section 3; `\label{sec:validation:naux}` (`ddm.tex:1287–1291,
  1650–1661`): Section 4.

## Formalization Notes

* **Transverse argument and horizontal coordinate shift in `\eqref{eq:pAna:rect}`
  (`ddm.tex:1326–1330`, `arXiv:2205.06518v3`)**: `\eqref{eq:pAna:rect}` prints
  $p_{\mathrm{CF}} = \sum_{m=1}^K \frac{\sin[k_x(m)(\ell - x)]}{\sin[k_x(m)\ell]} \sin[k_y(m)]$,
  omitting $y$ in $\sin[k_y(m) y]$ and using $\ell - x$ ($[0, \ell]$) rather than $\ell/2 - x$ on
  $\Omega = [-\ell/2, +\ell/2] \times [0, h]$ (`\eqref{eq:num:bc}`). Both printed and $y$-restored
  unshifted formulas fail `Papers.arxiv_2205_06518.IsExcitedCavitySolution` on $\ell = 1, h = 1,
  k = (5/4)\pi, K = 1` (`Papers.arxiv_2205_06518.not_isExcitedCavitySolution_printed_witness`,
  `Papers.arxiv_2205_06518.not_isExcitedCavitySolution_unshifted_witness`), whereas
  `Papers.arxiv_2205_06518.closedFormCavitySol` uniquely solves `\eqref{eq:num:bc}`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2205_06518

open Bornology Filter _root_.MeasureTheory Metric Set
open scoped Matrix Real Topology

/-! ### 1. Left-wall multi-mode cavity BVP, closed-form solution, and formula witnesses -/

section ExcitedCavityBVP

/-- Classical solution predicate for the Section 7 Helmholtz cavity BVP on
$\Omega = [-\ell/2, \ell/2] \times [0, h]$ excited on $\Gamma_l$ by $\sum_{m=1}^K \sin(m\pi y / h)$
and vanishing on $\Gamma_w \cup \Gamma_r$ (`\eqref{eq:num:bc}`). -/
def IsExcitedCavitySolution (ℓ h k : ℝ) (K : ℕ) (p : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop :=
  ContDiffOn ℝ 2 p (openCavity ℓ h) ∧ ContinuousOn p (cavityDomain ℓ h) ∧
    (∀ x ∈ openCavity ℓ h, helmholtzOp k p x = 0) ∧
    (∀ x ∈ horizWalls ℓ h ∪ rightWall ℓ h, p x = 0) ∧
    ∀ x ∈ leftWall ℓ h,
      p x = ∑ m ∈ Finset.Icc 1 K, Complex.ofReal (Real.sin (fourierModeFreq h m * x 1))

@[simp, grind =] theorem isExcitedCavitySolution_iff (ℓ h k : ℝ) (K : ℕ)
    (p : EuclideanSpace ℝ (Fin 2) → ℂ) :
    IsExcitedCavitySolution ℓ h k K p ↔
      ContDiffOn ℝ 2 p (openCavity ℓ h) ∧ ContinuousOn p (cavityDomain ℓ h) ∧
        (∀ x ∈ openCavity ℓ h, helmholtzOp k p x = 0) ∧
        (∀ x ∈ horizWalls ℓ h ∪ rightWall ℓ h, p x = 0) ∧
        ∀ x ∈ leftWall ℓ h,
          p x = ∑ m ∈ Finset.Icc 1 K, Complex.ofReal (Real.sin (fourierModeFreq h m * x 1)) :=
  Iff.rfl

/-- Difference of two solutions of `IsExcitedCavitySolution` solves the homogeneous BVP. -/
theorem IsExcitedCavitySolution.sub_isHelmholtzCavitySolution {ℓ h k : ℝ} {K : ℕ}
    {p₁ p₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hp₁ : IsExcitedCavitySolution ℓ h k K p₁) (hp₂ : IsExcitedCavitySolution ℓ h k K p₂) :
    IsHelmholtzCavitySolution ℓ h k 0 (p₁ - p₂) := by
  rcases hp₁ with ⟨hc2₁, hcont₁, hpde₁, hwr₁, hl₁⟩
  rcases hp₂ with ⟨hc2₂, hcont₂, hpde₂, hwr₂, hl₂⟩
  refine ⟨hc2₁.sub hc2₂, hcont₁.sub hcont₂, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hnhds := (openCavity ℓ h).isOpen.mem_nhds hx
    rw [helmholtzOp_sub (hc2₁.contDiffAt hnhds) (hc2₂.contDiffAt hnhds),
      hpde₁ x hx, hpde₂ x hx, sub_self, Pi.zero_apply]
  · rcases (mem_cavityBoundary_iff ℓ h x).mp hx with (hxl | hxw) | hxr
    · simp [hl₁ x hxl, hl₂ x hxl]
    · simp [hwr₁ x (Or.inl hxw), hwr₂ x (Or.inl hxw)]
    · simp [hwr₁ x (Or.inr hxr), hwr₂ x (Or.inr hxr)]

/-- **Unconditional non-resonant uniqueness for `IsExcitedCavitySolution`
(`\eqref{eq:num:bc}`).** -/
theorem eq_of_isExcitedCavitySolution {ℓ h k : ℝ} {K : ℕ} {p₁ p₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hℓ : 0 < ℓ) (hh : 0 < h) (hk : IsNonResonantWavenumber ℓ h k)
    (hp₁ : IsExcitedCavitySolution ℓ h k K p₁) (hp₂ : IsExcitedCavitySolution ℓ h k K p₂) :
    ∀ x ∈ cavityDomain ℓ h, p₁ x = p₂ x := fun x hx ↦
  sub_eq_zero.mp (eq_zero_of_isHelmholtzCavitySolution_zero hℓ hh hk
    (hp₁.sub_isHelmholtzCavitySolution hp₂) x hx)

/-- Transverse mode wavenumber $k_y(m) = m\pi / h$ (`\eqref{eq:kxy}`). -/
def kyMode (h : ℝ) (m : ℕ) : ℝ := fourierModeFreq h m
theorem kyMode_def (h : ℝ) (m : ℕ) : kyMode h m = fourierModeFreq h m := rfl
theorem kyMode_eq_div (h : ℝ) (m : ℕ) : kyMode h m = (m : ℝ) * Real.pi / h :=
  fourierModeFreq_def h m
theorem kyMode_mem_fourierFreqSet (h : ℝ) {m : ℕ} (hm : 0 < m) : kyMode h m ∈ fourierFreqSet h :=
  fourierModeFreq_mem_fourierFreqSet h hm

/-- Complex longitudinal mode wavenumber $k_x(k, k_y) = i\,\alpha(k_y) \in \mathbb{C}$, extending
$\sqrt{k^2 - k_y^2}$ (`\eqref{eq:kxy}`) across propagating, cutoff, and evanescent regimes. -/
def kxMode (k ky : ℝ) : ℂ := Complex.I * modeExponent k ky
theorem kxMode_def (k ky : ℝ) : kxMode k ky = Complex.I * modeExponent k ky := rfl
theorem kxMode_of_lt {k ky : ℝ} (h : ky ^ 2 < k ^ 2) :
    kxMode k ky = Complex.ofReal (Real.sqrt (k ^ 2 - ky ^ 2)) := by
  rw [kxMode_def, modeExponent_of_lt h, ← mul_assoc,
    show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg], one_mul]
theorem kxMode_of_eq {k ky : ℝ} (h : ky ^ 2 = k ^ 2) : kxMode k ky = 0 := by
  rw [kxMode_def, modeExponent_of_eq h, mul_zero]
theorem kxMode_of_gt {k ky : ℝ} (h : k ^ 2 < ky ^ 2) :
    kxMode k ky = Complex.I * Complex.ofReal (Real.sqrt (ky ^ 2 - k ^ 2)) := by
  rw [kxMode_def, modeExponent_of_gt h]
@[simp, grind =] theorem kxMode_sq (k ky : ℝ) : kxMode k ky ^ 2 = (k : ℂ) ^ 2 - (ky : ℂ) ^ 2 := by
  rw [kxMode_def, mul_pow, Complex.I_sq, modeExponent_sq]; ring
@[simp, grind =] theorem kxMode_eq_zero_iff {k ky : ℝ} : kxMode k ky = 0 ↔ ky ^ 2 = k ^ 2 := by
  rw [kxMode_def, mul_eq_zero, or_iff_right Complex.I_ne_zero, modeExponent_eq_zero_iff]

/-- Full-cavity non-resonance implies 1D strip Dirichlet non-resonance at every $m \ge 1$. -/
theorem isSubdomainDirichletNonResonant_kyMode {ℓ h k : ℝ} (hℓ : 0 < ℓ)
    (hk : IsNonResonantWavenumber ℓ h k) {m : ℕ} (hm : 1 ≤ m) :
    IsSubdomainDirichletNonResonant ℓ k (kyMode h m) := by
  obtain ⟨my, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [kyMode_def, isSubdomainDirichletNonResonant_fourierModeFreq_iff]
  exact ⟨hℓ, fun mx ↦ (isNonResonantWavenumber_iff ℓ h k).mp hk mx my⟩

/-- Under `IsNonResonantWavenumber ℓ h k`, $\sin(k_x(m)\ell) \neq 0$ when $k_y(m)^2 \neq k^2$. -/
theorem sin_kxMode_mul_ne_zero {ℓ h k : ℝ} (hℓ : 0 < ℓ) (hk : IsNonResonantWavenumber ℓ h k)
    {m : ℕ} (hm : 1 ≤ m) (hne : kyMode h m ^ 2 ≠ k ^ 2) :
    Complex.sin (kxMode k (kyMode h m) * (ℓ : ℂ)) ≠ 0 := by
  have hres := isSubdomainDirichletNonResonant_kyMode hℓ hk hm
  have hsinh := ((isSubdomainDirichletNonResonant_iff_sinh_ne_zero ℓ k (kyMode h m)).mp hres).2 hne
  rw [show kxMode k (kyMode h m) * (ℓ : ℂ) =
      (modeExponent k (kyMode h m) * (ℓ : ℂ)) * Complex.I by rw [kxMode_def]; ring,
    Complex.sin_mul_I]
  exact mul_ne_zero hsinh Complex.I_ne_zero

/-- Propagating-mode real denominator non-vanishing $\sin(\sqrt{k^2 - k_y(m)^2}\,\ell) \neq 0$. -/
theorem sin_sqrt_sub_kyMode_sq_mul_ne_zero {ℓ h k : ℝ} (hℓ : 0 < ℓ)
    (hk : IsNonResonantWavenumber ℓ h k) {m : ℕ} (hm : 1 ≤ m) (hlt : kyMode h m ^ 2 < k ^ 2) :
    Real.sin (Real.sqrt (k ^ 2 - kyMode h m ^ 2) * ℓ) ≠ 0 := by
  rw [mul_comm]; exact ((isSubdomainDirichletNonResonant_iff ℓ k (kyMode h m)).mp
    (isSubdomainDirichletNonResonant_kyMode hℓ hk hm)).2 hlt

/-- Longitudinal 1D mode profile on $[-\ell/2, \ell/2]$: $(\ell/2 - x)/\ell$ at cutoff
$k_y^2 = k^2$, and $\sin(k_x(\ell/2 - x)) / \sin(k_x \ell)$ for $k_y^2 \neq k^2$. -/
def closedFormModeProfile (ℓ k ky : ℝ) (x : ℝ) : ℂ :=
  if ky ^ 2 = k ^ 2 then ((ℓ / 2 - x : ℝ) : ℂ) / (ℓ : ℂ)
  else Complex.sin (kxMode k ky * ((ℓ / 2 - x : ℝ) : ℂ)) / Complex.sin (kxMode k ky * (ℓ : ℂ))
theorem closedFormModeProfile_def (ℓ k ky x : ℝ) :
    closedFormModeProfile ℓ k ky x = if ky ^ 2 = k ^ 2 then ((ℓ / 2 - x : ℝ) : ℂ) / (ℓ : ℂ)
      else Complex.sin (kxMode k ky * ((ℓ / 2 - x : ℝ) : ℂ)) /
        Complex.sin (kxMode k ky * (ℓ : ℂ)) := rfl
theorem closedFormModeProfile_of_eq {ℓ k ky : ℝ} (h : ky ^ 2 = k ^ 2) (x : ℝ) :
    closedFormModeProfile ℓ k ky x = ((ℓ / 2 - x : ℝ) : ℂ) / (ℓ : ℂ) := ite_eq_left h
theorem closedFormModeProfile_of_ne {ℓ k ky : ℝ} (h : ky ^ 2 ≠ k ^ 2) (x : ℝ) :
    closedFormModeProfile ℓ k ky x = Complex.sin (kxMode k ky * ((ℓ / 2 - x : ℝ) : ℂ)) /
      Complex.sin (kxMode k ky * (ℓ : ℂ)) := ite_eq_right h

private lemma hasDerivAt_kx_mul_shift (ℓ : ℝ) (κ : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ κ * ((ℓ / 2 - t : ℝ) : ℂ)) (-κ) x := by
  simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id' x).const_sub (ℓ / 2))).const_mul κ

/-- Global $C^\infty$ smoothness of `closedFormModeProfile`. -/
theorem contDiff_closedFormModeProfile (ℓ k ky : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (closedFormModeProfile ℓ k ky) := by
  have hshift : ContDiff ℝ n (fun x : ℝ ↦ ((ℓ / 2 - x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_id)
  by_cases h : ky ^ 2 = k ^ 2
  · rw [funext (closedFormModeProfile_of_eq h)]; exact hshift.div_const _
  · rw [funext (closedFormModeProfile_of_ne h)]
    exact ((Complex.contDiff_sin.restrict_scalars ℝ).comp (contDiff_const.mul hshift)).div_const _

/-- Global 1D mode Helmholtz ODE $u''(x) + (k^2 - k_y^2)\,u(x) = 0$ for `closedFormModeProfile`. -/
theorem deriv_deriv_closedFormModeProfile_add_eq_zero (ℓ k ky x : ℝ) :
    deriv (deriv (closedFormModeProfile ℓ k ky)) x +
      ((k : ℂ) ^ 2 - (ky : ℂ) ^ 2) * closedFormModeProfile ℓ k ky x = 0 := by
  by_cases h : ky ^ 2 = k ^ 2
  · have hd1 : deriv (closedFormModeProfile ℓ k ky) = fun _ ↦ (-1 : ℂ) / (ℓ : ℂ) := by
      rw [funext (closedFormModeProfile_of_eq h)]; ext t
      simpa using ((hasDerivAt_kx_mul_shift ℓ 1 t).div_const (ℓ : ℂ)).deriv
    have hsqC : (ky : ℂ) ^ 2 = (k : ℂ) ^ 2 := by exact_mod_cast h
    rw [hd1, deriv_const, hsqC, sub_self, zero_mul, add_zero]
  · let κ := kxMode k ky; let d := Complex.sin (κ * (ℓ : ℂ))
    have hd1 : deriv (closedFormModeProfile ℓ k ky) =
        fun t ↦ (-κ * Complex.cos (κ * ((ℓ / 2 - t : ℝ) : ℂ))) / d := by
      rw [funext (closedFormModeProfile_of_ne h)]; ext t
      exact (((Complex.hasDerivAt_sin _).comp t
        (hasDerivAt_kx_mul_shift ℓ κ t)).div_const d).deriv.trans (by ring)
    have hd2 : deriv (deriv (closedFormModeProfile ℓ k ky)) x =
        (-(κ ^ 2) * Complex.sin (κ * ((ℓ / 2 - x : ℝ) : ℂ))) / d := by
      rw [hd1]; exact ((((Complex.hasDerivAt_cos _).comp x
        (hasDerivAt_kx_mul_shift ℓ κ x)).const_mul (-κ)).div_const d).deriv.trans (by ring)
    rw [hd2, closedFormModeProfile_of_ne h]; have hκ2 := kxMode_sq k ky
    change (-(κ ^ 2) * Complex.sin (κ * ((ℓ / 2 - x : ℝ) : ℂ))) / d +
      ((k : ℂ) ^ 2 - (ky : ℂ) ^ 2) * (Complex.sin (κ * ((ℓ / 2 - x : ℝ) : ℂ)) / d) = 0
    rw [hκ2]; ring

@[simp] theorem closedFormModeProfile_right (ℓ k ky : ℝ) :
    closedFormModeProfile ℓ k ky (ℓ / 2) = 0 := by
  rw [closedFormModeProfile_def]; split_ifs <;> simp

/-- Left-wall normalization `closedFormModeProfile ℓ k (kyMode h m) (-ℓ / 2) = 1`. -/
theorem closedFormModeProfile_left {ℓ h k : ℝ} (hℓ : 0 < ℓ)
    (hk : IsNonResonantWavenumber ℓ h k) {m : ℕ} (hm : 1 ≤ m) :
    closedFormModeProfile ℓ k (kyMode h m) (-ℓ / 2) = 1 := by
  have hshift : (ℓ / 2 - -ℓ / 2 : ℝ) = ℓ := by ring
  by_cases heq : kyMode h m ^ 2 = k ^ 2
  · rw [closedFormModeProfile_of_eq heq, hshift]; exact div_self (Complex.ofReal_ne_zero.mpr hℓ.ne')
  · rw [closedFormModeProfile_of_ne heq, hshift]
    exact div_self (sin_kxMode_mul_ne_zero hℓ hk hm heq)

/-- Exact closed-form multi-mode cavity solution $p_{\mathrm{CF}}$ on
$\Omega = [-\ell/2, \ell/2] \times [0, h]$ excited by the first $K$ modes on $\Gamma_l$,
repaired from `\eqref{eq:pAna:rect}` and valid across all frequency regimes. -/
def closedFormCavitySol (ℓ h k : ℝ) (K : ℕ) (q : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∑ m ∈ Finset.Icc 1 K, sineWaveMode (kyMode h m) (closedFormModeProfile ℓ k (kyMode h m)) q
theorem closedFormCavitySol_def (ℓ h k : ℝ) (K : ℕ) : closedFormCavitySol ℓ h k K = fun q ↦
    ∑ m ∈ Finset.Icc 1 K, sineWaveMode (kyMode h m) (closedFormModeProfile ℓ k (kyMode h m)) q :=
  rfl
@[simp, grind =] theorem closedFormCavitySol_apply (ℓ h k : ℝ) (K : ℕ)
    (q : EuclideanSpace ℝ (Fin 2)) : closedFormCavitySol ℓ h k K q =
      ∑ m ∈ Finset.Icc 1 K, sineWaveMode (kyMode h m) (closedFormModeProfile ℓ k (kyMode h m)) q :=
  rfl

private lemma contDiff_sineWaveMode_closedForm (ℓ h k : ℝ) (m : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (sineWaveMode (kyMode h m) (closedFormModeProfile ℓ k (kyMode h m))) := by
  rw [sineWaveMode_def]
  exact ((contDiff_closedFormModeProfile ℓ k (kyMode h m)).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)))

/-- Global $C^\infty$ smoothness of `closedFormCavitySol`. -/
theorem contDiff_closedFormCavitySol (ℓ h k : ℝ) (K : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (closedFormCavitySol ℓ h k K) := by
  rw [closedFormCavitySol_def]
  exact ContDiff.sum fun m _ ↦ contDiff_sineWaveMode_closedForm ℓ h k m

/-- **Explicit real trigonometric representation of `closedFormCavitySol` in the propagating
regime** (`\eqref{eq:pAna:rect}` with $\ell/2 - x$ and $\sin(k_y(m) y)$). -/
theorem closedFormCavitySol_eq_sum_real_sin_of_lt {ℓ h k : ℝ} {K : ℕ}
    (hlt : ∀ m ∈ Finset.Icc 1 K, kyMode h m ^ 2 < k ^ 2) (q : EuclideanSpace ℝ (Fin 2)) :
    closedFormCavitySol ℓ h k K q = ∑ m ∈ Finset.Icc 1 K,
      Complex.ofReal (Real.sin (Real.sqrt (k ^ 2 - kyMode h m ^ 2) * (ℓ / 2 - q 0)) /
        Real.sin (Real.sqrt (k ^ 2 - kyMode h m ^ 2) * ℓ) * Real.sin (kyMode h m * q 1)) := by
  rw [closedFormCavitySol_apply]; refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_lt := hlt m hm
  rw [sineWaveMode_apply, closedFormModeProfile_of_ne hm_lt.ne, kxMode_of_lt hm_lt,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sin, ← Complex.ofReal_sin]
  push_cast; rfl

private lemma helmholtzOp_finset_sum {ι : Type*} (s : Finset ι) (k : ℝ)
    (f : ι → EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2))
    (hf : ∀ i ∈ s, ContDiff ℝ 2 (f i)) :
    helmholtzOp k (fun q ↦ ∑ i ∈ s, f i q) x = ∑ i ∈ s, helmholtzOp k (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [show (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℂ)) = 0 from rfl]
  | @insert a s ha ih =>
    have hfn : (fun q ↦ ∑ i ∈ insert a s, f i q) = f a + fun q ↦ ∑ i ∈ s, f i q :=
      funext fun _ ↦ Finset.sum_insert ha
    have hcs : ContDiff ℝ 2 (fun q ↦ ∑ i ∈ s, f i q) :=
      ContDiff.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [hfn, helmholtzOp_add (hf a (Finset.mem_insert_self a s)).contDiffAt hcs.contDiffAt,
      Finset.sum_insert ha, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- **Existence theorem for `IsExcitedCavitySolution` (`\eqref{eq:num:bc}`) across all regimes.** -/
theorem isExcitedCavitySolution_closedFormCavitySol {ℓ h k : ℝ} (hℓ : 0 < ℓ)
    (hk : IsNonResonantWavenumber ℓ h k) (K : ℕ) :
    IsExcitedCavitySolution ℓ h k K (closedFormCavitySol ℓ h k K) := by
  have hc2 : ContDiff ℝ 2 (closedFormCavitySol ℓ h k K) := contDiff_closedFormCavitySol ℓ h k K
  refine ⟨hc2.contDiffOn, hc2.continuous.continuousOn, fun q _ ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · rw [closedFormCavitySol_def, helmholtzOp_finset_sum _ _ _ q fun m _ ↦
      contDiff_sineWaveMode_closedForm ℓ h k m]; refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [← eta_point2D q, helmholtzOp_sineWaveMode (contDiff_closedFormModeProfile ℓ k (kyMode h m))
      (q 0) (q 1), deriv_deriv_closedFormModeProfile_add_eq_zero, zero_mul]
  · rw [closedFormCavitySol_apply]; refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm_pos : 0 < m := Nat.succ_le_iff.mp (Finset.mem_Icc.mp hm).1
    rcases hq with hqw | hqr
    · exact sineWaveMode_eq_zero_on_horizWalls (kyMode_mem_fourierFreqSet h hm_pos) _ hqw
    · rw [sineWaveMode_apply, (mem_rightWall_iff ℓ h q).mp hqr |>.1, closedFormModeProfile_right,
        zero_mul]
  · rw [closedFormCavitySol_apply]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [sineWaveMode_apply, (mem_leftWall_iff ℓ h q).mp hq |>.1,
      closedFormModeProfile_left hℓ hk (Finset.mem_Icc.mp hm).1, one_mul, kyMode_def]

/-- **Unique characterization of `IsExcitedCavitySolution` (`\eqref{eq:num:bc}`).** -/
theorem eq_closedFormCavitySol_of_isExcitedCavitySolution {ℓ h k : ℝ} {K : ℕ}
    {p : EuclideanSpace ℝ (Fin 2) → ℂ} (hℓ : 0 < ℓ) (hh : 0 < h)
    (hk : IsNonResonantWavenumber ℓ h k) (hp : IsExcitedCavitySolution ℓ h k K p) :
    ∀ x ∈ cavityDomain ℓ h, p x = closedFormCavitySol ℓ h k K x :=
  eq_of_isExcitedCavitySolution hℓ hh hk hp (isExcitedCavitySolution_closedFormCavitySol hℓ hk K)

/-- Verification of domain, non-resonance, propagating ($k_y(1)^2 < k^2$), and nonzero denominator
conditions on $\ell = 1, h = 1, k = (5/4)\pi, K = 1$. -/
theorem closedForm_discrepancy_cavity_assumptions :
    let ℓ : ℝ := 1; let h : ℝ := 1; let k : ℝ := 5 / 4 * Real.pi
    0 < ℓ ∧ 0 < h ∧ 0 < k ∧ IsNonResonantWavenumber ℓ h k ∧
      kyMode h 1 ^ 2 < k ^ 2 ∧ Real.sin (Real.sqrt (k ^ 2 - kyMode h 1 ^ 2) * ℓ) ≠ 0 := by
  intro ℓ h k; have hpi : 0 < Real.pi := Real.pi_pos
  have hky : kyMode h 1 = Real.pi := by rw [kyMode_eq_div]; dsimp only [h]; ring
  have hlt : kyMode h 1 ^ 2 < k ^ 2 := by rw [hky]; dsimp only [k]; nlinarith [sq_pos_of_pos hpi]
  have hnonres : IsNonResonantWavenumber ℓ h k := by
    rw [isNonResonantWavenumber_iff]; intro mx my; rw [cavityEigenvalue_def]; dsimp only [ℓ, h, k]
    have hmx : (1 : ℝ) ≤ ((mx + 1 : ℕ) : ℝ) := (Nat.one_le_cast (α := ℝ)).mpr (Nat.succ_pos mx)
    have hmy : (1 : ℝ) ≤ ((my + 1 : ℕ) : ℝ) := (Nat.one_le_cast (α := ℝ)).mpr (Nat.succ_pos my)
    have hx_ge := pow_le_pow_left₀ hpi.le (show Real.pi ≤ (mx + 1 : ℕ) * Real.pi / 1 by nlinarith) 2
    have hy_ge := pow_le_pow_left₀ hpi.le (show Real.pi ≤ (my + 1 : ℕ) * Real.pi / 1 by nlinarith) 2
    nlinarith [sq_pos_of_pos hpi]
  exact ⟨by norm_num [ℓ], by norm_num [h], by dsimp only [k]; positivity, hnonres, hlt,
    sin_sqrt_sub_kyMode_sq_mul_ne_zero (by norm_num [ℓ]) hnonres le_rfl hlt⟩

/-- **Witness 1 for `\eqref{eq:pAna:rect}` (`ddm.tex:1326–1330`).** -/
theorem not_isExcitedCavitySolution_printed_witness :
    let ℓ : ℝ := 1; let h : ℝ := 1; let k : ℝ := 5 / 4 * Real.pi; let K : ℕ := 1
    ¬ IsExcitedCavitySolution ℓ h k K (fun q ↦ ∑ m ∈ Finset.Icc 1 K,
        Complex.ofReal (Real.sin (Real.sqrt (k ^ 2 - kyMode h m ^ 2) * (ℓ - q 0)) /
          Real.sin (Real.sqrt (k ^ 2 - kyMode h m ^ 2) * ℓ) * Real.sin (kyMode h m))) := by
  intro ℓ h k K hsol
  have hl_eq := hsol.2.2.2.2 (point2D (-1 / 2) (1 / 2)) (by rw [mem_leftWall_iff]; norm_num [ℓ, h])
  have hky : kyMode h 1 = Real.pi := by rw [kyMode_eq_div]; dsimp only [h]; ring
  have hf : fourierModeFreq h 1 * (1 / 2 : ℝ) = Real.pi / 2 := by
    rw [fourierModeFreq_def]; dsimp only [h]; ring
  dsimp only at hl_eq; rw [show Finset.Icc 1 K = {1} from rfl, Finset.sum_singleton,
    Finset.sum_singleton, point2D_one, hky, Real.sin_pi, mul_zero, Complex.ofReal_zero, hf,
    Real.sin_pi_div_two, Complex.ofReal_one] at hl_eq; exact zero_ne_one hl_eq

/-- **Witness 2 for `\eqref{eq:pAna:rect}` (`ddm.tex:1326–1330`).** -/
theorem not_isExcitedCavitySolution_unshifted_witness :
    let ℓ : ℝ := 1; let h : ℝ := 1; let k : ℝ := 5 / 4 * Real.pi; let K : ℕ := 1
    ¬ IsExcitedCavitySolution ℓ h k K (fun q ↦ ∑ m ∈ Finset.Icc 1 K,
        Complex.ofReal (Real.sin (Real.sqrt (k ^ 2 - kyMode h m ^ 2) * (ℓ - q 0)) /
          Real.sin (Real.sqrt (k ^ 2 - kyMode h m ^ 2) * ℓ) * Real.sin (kyMode h m * q 1))) := by
  intro ℓ h k K hsol
  have hr_eq := hsol.2.2.2.1 (point2D (1 / 2) (1 / 2))
    (Or.inr (by rw [mem_rightWall_iff]; norm_num [ℓ, h]))
  have hky : kyMode h 1 = Real.pi := by rw [kyMode_eq_div]; dsimp only [h]; ring
  have hkx : Real.sqrt (k ^ 2 - kyMode h 1 ^ 2) = 3 / 4 * Real.pi := by
    rw [show k ^ 2 - kyMode h 1 ^ 2 = (3 / 4 * Real.pi) ^ 2 by rw [hky]; dsimp only [k]; ring,
      Real.sqrt_sq (by positivity)]
  dsimp only at hr_eq; rw [show Finset.Icc 1 K = {1} from rfl, Finset.sum_singleton, point2D_zero,
    point2D_one, hkx, hky] at hr_eq
  have hnum := (Real.sin_pos_of_pos_of_lt_pi (by dsimp only [ℓ]; positivity)
    (by dsimp only [ℓ]; linarith [Real.pi_pos]) : 0 < Real.sin (3 / 4 * Real.pi * (ℓ - 1 / 2))).ne'
  have hden := (Real.sin_pos_of_pos_of_lt_pi (by dsimp only [ℓ]; positivity)
    (by dsimp only [ℓ]; linarith [Real.pi_pos]) : 0 < Real.sin (3 / 4 * Real.pi * ℓ)).ne'
  have htrans : Real.sin (Real.pi * (1 / 2 : ℝ)) ≠ 0 := by
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]; exact one_ne_zero
  exact mul_ne_zero (div_ne_zero hnum hden) htrans (Complex.ofReal_eq_zero.mp hr_eq)

end ExcitedCavityBVP

/-! ### 2. Asymmetry of cavity transmission operators and relative $L^2(\Omega)$ error -/

section OperatorAsymmetryAndL2Error

/-- Asymmetry of `cavityOO0Op01` and `cavityOO0Op10` on $\ell = 2, t = 1/4, k = 1$. -/
theorem cavityOO0Op01_ne_cavityOO0Op10_two_quarter_one :
    cavityOO0Op01 2 (1 / 4) 1 ≠ cavityOO0Op10 2 (1 / 4) 1 := by
  intro heq; have hval := congrFun (LinearMap.congr_fun heq (fun _ ↦ 1)) 0
  rw [cavityOO0Op01_apply, cavityOO0Op10_apply, mul_one, mul_one, Complex.ofReal_inj,
    cavityOO0Symbol01_def, cavityOO0Symbol10_def, subdomainLen10_def, subdomainLen01_def,
    cavityOO0Symbol_def, cavityOO0Symbol_def] at hval; norm_num at hval
  have hsin_32 := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0 : ℝ) < 3 / 2)
    (by linarith [Real.pi_gt_three])
  have hsin_12 := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0 : ℝ) < 1 / 2)
    (by linarith [Real.pi_gt_three])
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
    div_eq_div_iff hsin_32.ne' hsin_12.ne'] at hval
  have hsub : Real.sin (3 / 2 - 1 / 2) = 0 := by rw [Real.sin_sub]; linarith
  norm_num at hsub
  exact (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])).ne' hsub

private lemma eq_symbol_at_pi_of_op_eq {S01 S10 : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ)} {lam01 lam10 : ℝ}
    (h01 : S01 (fun y ↦ Complex.ofReal (Real.sin (fourierModeFreq 1 1 * y))) =
      fun y ↦ (lam01 : ℂ) * Complex.ofReal (Real.sin (fourierModeFreq 1 1 * y)))
    (h10 : S10 (fun y ↦ Complex.ofReal (Real.sin (fourierModeFreq 1 1 * y))) =
      fun y ↦ (lam10 : ℂ) * Complex.ofReal (Real.sin (fourierModeFreq 1 1 * y)))
    (heq : S01 = S10) : lam01 = lam10 := by
  have hval := congrFun (LinearMap.congr_fun heq
    (fun y ↦ Complex.ofReal (Real.sin (fourierModeFreq 1 1 * y)))) (1 / 2)
  rw [congrFun h01 (1 / 2), congrFun h10 (1 / 2), fourierModeFreq_def,
    show (1 : ℕ) * Real.pi / 1 * (1 / 2 : ℝ) = Real.pi / 2 by push_cast; ring, Real.sin_pi_div_two,
    Complex.ofReal_one, mul_one, mul_one, Complex.ofReal_inj] at hval; exact hval

private lemma cavityMLOp01_ne_two_one_quarter_one :
    cavityMLOp01 1 2 1 (1 / 4) 1 ≠ cavityMLOp10 1 2 1 (1 / 4) 1 := by
  intro heq; have hs_mem := fourierModeFreq_mem_fourierFreqSet 1 zero_lt_one
  have hval := eq_symbol_at_pi_of_op_eq (cavityMLOp01_sine zero_lt_one hs_mem)
    (cavityMLOp10_sine zero_lt_one hs_mem) heq
  rw [cavityMLSymbol01_def, cavityMLSymbol10_def, subdomainLen10_def, subdomainLen01_def,
    cavityMLSymbol_def, cavityMLSymbol_def, fourierModeFreq_def, show Finset.Icc 1 1 = {1} from rfl,
    Finset.sum_singleton, Finset.sum_singleton] at hval; norm_num at hval
  rw [show (Real.pi / (3 / 2 : ℝ)) ^ 2 = 4 / 9 * Real.pi ^ 2 by ring,
    show (Real.pi / (1 / 2 : ℝ)) ^ 2 = 4 * Real.pi ^ 2 by ring] at hval
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hu1_lt : (1 - Real.pi ^ 2) / (1 - 4 / 9 * Real.pi ^ 2 - Real.pi ^ 2) < 1 := by
    rw [← neg_div_neg_eq, div_lt_one (by nlinarith)]; nlinarith
  have hu2_pos : 0 < (1 - Real.pi ^ 2) / (1 - 4 * Real.pi ^ 2 - Real.pi ^ 2) :=
    div_pos_of_neg_of_neg (by nlinarith) (by nlinarith)
  linarith

private lemma cavityPadeOp01_ne_two_one_quarter_one :
    cavityPadeOp01 1 2 1 (1 / 4) 1 ≠ cavityPadeOp10 1 2 1 (1 / 4) 1 := by
  intro heq; have hs_mem := fourierModeFreq_mem_fourierFreqSet 1 zero_lt_one
  have hval := eq_symbol_at_pi_of_op_eq (cavityPadeOp01_sine zero_lt_one hs_mem)
    (cavityPadeOp10_sine zero_lt_one hs_mem) heq
  rw [cavityPadeSymbol01_def, cavityPadeSymbol10_def, subdomainLen10_def, subdomainLen01_def,
    cavityPadeSymbol_one, cavityPadeSymbol_one, fourierModeFreq_def] at hval; norm_num at hval
  have hpi3 : 3 < Real.pi := Real.pi_gt_three; have hpi4 : Real.pi < 4 := Real.pi_lt_four
  let a : ℝ := -(9 / 4 * (1 - Real.pi ^ 2) - 15); let b : ℝ := -(1 / 4 * (1 - Real.pi ^ 2) - 15)
  have ha_pos : 0 < a := by dsimp only [a]; nlinarith
  have ha_lt : a < 50 := by dsimp only [a]; nlinarith
  have hb_gt : 17 < b := by dsimp only [b]; nlinarith
  have hqa : 75 / (-a) < -(3 / 2 : ℝ) := by
    rw [div_neg, neg_lt_neg_iff, lt_div_iff₀ ha_pos]; linarith
  have hqb : -(9 / 2 : ℝ) < 75 / (-b) := by
    rw [div_neg, neg_lt_neg_iff, div_lt_iff₀ (by linarith)]; linarith
  have hval' : 2 / 3 * (6 + 75 / (-a)) = 2 * (6 + 75 / (-b)) := by
    simpa only [a, b, neg_neg] using hval
  linarith

/-- **Joint operator asymmetry witness (`ddm.tex:1272–1274, 1388`):** on $\ell = 2, h = 1,
t = 1/4, k = 1$, all three cavity families satisfy $\mathcal{S}_{01} \neq \mathcal{S}_{10}$. -/
theorem cavityTransmissionOp_asymmetry_witness :
    let ℓ : ℝ := 2; let h : ℝ := 1; let t : ℝ := 1 / 4; let k : ℝ := 1
    0 < ℓ ∧ 0 < h ∧ t ∈ Ioo (0 : ℝ) 1 ∧ 0 < k ∧ IsNonResonantWavenumber ℓ h k ∧
      cavityOO0Op01 ℓ t k ≠ cavityOO0Op10 ℓ t k ∧
      cavityMLOp01 1 ℓ h t k ≠ cavityMLOp10 1 ℓ h t k ∧
      cavityPadeOp01 1 ℓ h t k ≠ cavityPadeOp10 1 ℓ h t k :=
  ⟨by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num,
    isNonResonantWavenumber_two_one_one, cavityOO0Op01_ne_cavityOO0Op10_two_quarter_one,
    cavityMLOp01_ne_two_one_quarter_one, cavityPadeOp01_ne_two_one_quarter_one⟩

/-- Every closed rectangular cavity `cavityDomain ℓ h` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_cavityDomain (ℓ h : ℝ) : IsCompact (cavityDomain ℓ h) := by
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_cavityDomain ℓ h, ?_⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨|ℓ| + |h|, fun q hq ↦ ?_⟩
  rcases (mem_cavityDomain_iff ℓ h q).mp hq with ⟨h0l, h0r, h1l, h1r⟩
  have hq0 : |q 0| ≤ |ℓ| / 2 :=
    abs_le.mpr ⟨by linarith [le_abs_self ℓ], by linarith [le_abs_self ℓ]⟩
  have hq1 : |q 1| ≤ |h| := abs_le.mpr ⟨by linarith [abs_nonneg h], by linarith [le_abs_self h]⟩
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
  exact Real.sqrt_le_iff.mpr ⟨by positivity,
    by nlinarith [abs_nonneg (q 0), abs_nonneg (q 1), abs_nonneg ℓ, abs_nonneg h]⟩

/-- Squared $L^2(\Omega)$ norm $\int_\Omega |u(x)|^2\,\mathrm{d}x$ on `cavityDomain ℓ h`
(`\eqref{eq:error:l2}`). -/
def cavityL2NormSq (ℓ h : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℂ) : ℝ :=
  ∫ x in cavityDomain ℓ h, ‖u x‖ ^ 2
theorem cavityL2NormSq_def (ℓ h : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℂ) :
    cavityL2NormSq ℓ h u = ∫ x in cavityDomain ℓ h, ‖u x‖ ^ 2 := rfl

/-- Bochner integrability of $x \mapsto \|u(x)\|^2$ on `cavityDomain ℓ h` for continuous $u$. -/
theorem integrableOn_norm_sq_cavityDomain {ℓ h : ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu : ContinuousOn u (cavityDomain ℓ h)) :
    IntegrableOn (fun x ↦ ‖u x‖ ^ 2) (cavityDomain ℓ h) volume :=
  ((continuous_norm.pow 2).comp_continuousOn hu).integrableOn_compact (isCompact_cavityDomain ℓ h)

theorem cavityL2NormSq_nonneg (ℓ h : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℂ) :
    0 ≤ cavityL2NormSq ℓ h u := integral_nonneg fun _ ↦ sq_nonneg _
@[simp] theorem cavityL2NormSq_zero (ℓ h : ℝ) : cavityL2NormSq ℓ h 0 = 0 := by
  simp [cavityL2NormSq_def]

/-- For $\ell > 0, h > 0$ and continuous $u$ on `cavityDomain ℓ h`, `cavityL2NormSq ℓ h u = 0` iff
$u$ vanishes identically on `cavityDomain ℓ h`. -/
theorem cavityL2NormSq_eq_zero_iff {ℓ h : ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hℓ : 0 < ℓ) (hh : 0 < h) (hu : ContinuousOn u (cavityDomain ℓ h)) :
    cavityL2NormSq ℓ h u = 0 ↔ ∀ x ∈ cavityDomain ℓ h, u x = 0 := by
  refine ⟨fun h0 x hx ↦ ?_, fun hall ↦ ?_⟩
  · have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (integrableOn_norm_sq_cavityDomain hu)).mp h0
    have hsub : (openCavity ℓ h : Set (EuclideanSpace ℝ (Fin 2))) ⊆ cavityDomain ℓ h := by
      rw [← closure_openCavity hℓ hh]; exact subset_closure
    have heq_open : EqOn (fun y ↦ ‖u y‖ ^ 2) 0 (openCavity ℓ h : Set _) :=
      Measure.eqOn_open_of_ae_eq (μ := volume) (ae_restrict_of_ae_restrict_of_subset hsub hae)
        (openCavity ℓ h).isOpen (((continuous_norm.pow 2).comp_continuousOn hu).mono hsub)
        continuousOn_const
    obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp
      (show x ∈ closure (openCavity ℓ h : Set _) by rwa [closure_openCavity hℓ hh])
    have hlim_u : Tendsto (u ∘ seq) atTop (𝓝 (u x)) := (hu x hx).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hseq_lim, Eventually.of_forall fun n ↦ hsub (hseq_mem n)⟩)
    rw [show u ∘ seq = fun _ ↦ 0 from funext fun n ↦
      norm_eq_zero.mp (sq_eq_zero_iff.mp (heq_open (hseq_mem n)))] at hlim_u
    exact tendsto_nhds_unique hlim_u tendsto_const_nhds
  · rw [cavityL2NormSq_def]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hall x hx]

/-- **Strict positivity of the $L^2(\Omega)$ norm of `closedFormCavitySol` for $K \ge 1$.** -/
theorem cavityL2NormSq_closedFormCavitySol_pos {ℓ h k : ℝ} {K : ℕ}
    (hℓ : 0 < ℓ) (hh : 0 < h) (hK : 1 ≤ K) (hk : IsNonResonantWavenumber ℓ h k) :
    0 < cavityL2NormSq ℓ h (closedFormCavitySol ℓ h k K) := by
  have hsol := isExcitedCavitySolution_closedFormCavitySol hℓ hk K
  refine lt_of_le_of_ne (cavityL2NormSq_nonneg ℓ h _) (Ne.symm fun h0 ↦ ?_)
  have hall := (cavityL2NormSq_eq_zero_iff hℓ hh hsol.2.1).mp h0
  have hK1 : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK
  let y₀ : ℝ := h / (2 * (K : ℝ))
  have hy₀_lo : 0 ≤ y₀ := by dsimp only [y₀]; positivity
  have hy₀_hi : y₀ ≤ h := div_le_self hh.le (by linarith)
  have hq₀_dom : point2D (-ℓ / 2) y₀ ∈ cavityDomain ℓ h := by
    rw [mem_cavityDomain_iff, point2D_zero, point2D_one]
    exact ⟨le_rfl, by linarith, hy₀_lo, hy₀_hi⟩
  have hval := hsol.2.2.2.2 (point2D (-ℓ / 2) y₀) ⟨rfl, hy₀_lo, hy₀_hi⟩
  rw [hall _ hq₀_dom] at hval
  have hre := congrArg Complex.re hval.symm; rw [Complex.re_sum, Complex.zero_re] at hre
  refine (Finset.sum_pos (fun m hm ↦ ?_) (Finset.nonempty_Icc.mpr hK)).ne' hre
  rw [Complex.ofReal_re, point2D_one, fourierModeFreq_def]
  have hm_lo : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hm).1
  have hm_hi : (m : ℝ) ≤ K := Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2
  rw [show (m : ℝ) * Real.pi / h * y₀ = (m : ℝ) / (2 * (K : ℝ)) * Real.pi by
    dsimp only [y₀]; field_simp [hh.ne']]
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  have hfrac := (div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * K) two_pos).mpr
    (show (m : ℝ) * 2 ≤ 1 * (2 * (K : ℝ)) by linarith)
  nlinarith [Real.pi_pos]

/-- Continuous relative $L^2(\Omega)$ error
$\mathcal{E} = \sqrt{\int_\Omega |p_{\mathrm{CF}} - p_{\mathrm{FE}}|^2 /
\int_\Omega |p_{\mathrm{CF}}|^2}$ (`\eqref{eq:error:l2}`). -/
def cavityRelativeL2Error (ℓ h : ℝ) (pCF pFE : EuclideanSpace ℝ (Fin 2) → ℂ) : ℝ :=
  Real.sqrt (cavityL2NormSq ℓ h (pCF - pFE) / cavityL2NormSq ℓ h pCF)
theorem cavityRelativeL2Error_def (ℓ h : ℝ) (pCF pFE : EuclideanSpace ℝ (Fin 2) → ℂ) :
    cavityRelativeL2Error ℓ h pCF pFE =
      Real.sqrt (cavityL2NormSq ℓ h (pCF - pFE) / cavityL2NormSq ℓ h pCF) := rfl
theorem cavityRelativeL2Error_nonneg (ℓ h : ℝ) (pCF pFE : EuclideanSpace ℝ (Fin 2) → ℂ) :
    0 ≤ cavityRelativeL2Error ℓ h pCF pFE := Real.sqrt_nonneg _
@[simp] theorem cavityRelativeL2Error_self (ℓ h : ℝ) (pCF : EuclideanSpace ℝ (Fin 2) → ℂ) :
    cavityRelativeL2Error ℓ h pCF pCF = 0 := by
  rw [cavityRelativeL2Error_def, sub_self, cavityL2NormSq_zero, zero_div, Real.sqrt_zero]

/-- **Faithfulness of `cavityRelativeL2Error` (`\eqref{eq:error:l2}`).** -/
theorem cavityRelativeL2Error_eq_zero_iff {ℓ h : ℝ} {pCF pFE : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hℓ : 0 < ℓ) (hh : 0 < h) (hCF : ContinuousOn pCF (cavityDomain ℓ h))
    (hFE : ContinuousOn pFE (cavityDomain ℓ h)) (hpos : 0 < cavityL2NormSq ℓ h pCF) :
    cavityRelativeL2Error ℓ h pCF pFE = 0 ↔ ∀ x ∈ cavityDomain ℓ h, pFE x = pCF x := by
  have hnn := div_nonneg (cavityL2NormSq_nonneg ℓ h (pCF - pFE)) hpos.le
  rw [cavityRelativeL2Error_def, Real.sqrt_eq_zero hnn, div_eq_zero_iff,
    or_iff_left hpos.ne', cavityL2NormSq_eq_zero_iff hℓ hh (hCF.sub hFE)]
  exact forall₂_congr fun _ _ ↦ ⟨fun h ↦ (sub_eq_zero.mp h).symm, fun h ↦ sub_eq_zero.mpr h.symm⟩

end OperatorAsymmetryAndL2Error

/-! ### 3. Section 7.2: Substructured $2 \times 2$ mode iteration spectrum and non-normality -/

section ModeIterationSpectrum

/-- Substructured Robin-trace reflection entry on $\Sigma_{01}$. -/
def robinRefl01 (ℓ t k s : ℝ) (lam01 lam10 : ℂ) : ℂ :=
  (lam01 - cavityDtNSymbol01 ℓ t k s) / (lam10 + cavityDtNSymbol01 ℓ t k s)
theorem robinRefl01_def (ℓ t k s : ℝ) (lam01 lam10 : ℂ) : robinRefl01 ℓ t k s lam01 lam10 =
    (lam01 - cavityDtNSymbol01 ℓ t k s) / (lam10 + cavityDtNSymbol01 ℓ t k s) := rfl

/-- Substructured Robin-trace reflection entry on $\Sigma_{10}$. -/
def robinRefl10 (ℓ t k s : ℝ) (lam01 lam10 : ℂ) : ℂ :=
  (lam10 - cavityDtNSymbol10 ℓ t k s) / (lam01 + cavityDtNSymbol10 ℓ t k s)
theorem robinRefl10_def (ℓ t k s : ℝ) (lam01 lam10 : ℂ) : robinRefl10 ℓ t k s lam01 lam10 =
    (lam10 - cavityDtNSymbol10 ℓ t k s) / (lam01 + cavityDtNSymbol10 ℓ t k s) := rfl

/-- Exact product identity $r_{01}(s)\,r_{10}(s) = \rho^2(s)$ (`schwarzConvFactorSq`). -/
theorem robinRefl01_mul_robinRefl10 (ℓ t k s : ℝ) (lam01 lam10 : ℂ) :
    robinRefl01 ℓ t k s lam01 lam10 * robinRefl10 ℓ t k s lam01 lam10 =
      schwarzConvFactorSq ℓ t k s lam01 lam10 := by
  rw [robinRefl01_def, robinRefl10_def, schwarzConvFactorSq_def, div_mul_div_comm,
    div_mul_div_comm, mul_comm (lam10 + _) (lam01 + _)]

/-- Substructured $2 \times 2$ Fourier-mode Schwarz iteration matrix (`ddm.tex:294–304`). -/
def modeIterMatrixA (ℓ t k s : ℝ) (lam01 lam10 : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, robinRefl01 ℓ t k s lam01 lam10], ![robinRefl10 ℓ t k s lam01 lam10, 0]]
theorem modeIterMatrixA_def (ℓ t k s : ℝ) (lam01 lam10 : ℂ) : modeIterMatrixA ℓ t k s lam01 lam10 =
    Matrix.of ![![0, robinRefl01 ℓ t k s lam01 lam10], ![robinRefl10 ℓ t k s lam01 lam10, 0]] := rfl

/-- Substructured $2 \times 2$ Fourier-mode GMRES system matrix $F(s) = I - A(s)$. -/
def modeSystemMatrixF (ℓ t k s : ℝ) (lam01 lam10 : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  1 - modeIterMatrixA ℓ t k s lam01 lam10
theorem modeSystemMatrixF_def (ℓ t k s : ℝ) (lam01 lam10 : ℂ) :
    modeSystemMatrixF ℓ t k s lam01 lam10 = 1 - modeIterMatrixA ℓ t k s lam01 lam10 := rfl

private lemma interfaceTrace_sineWaveMode_eq (ℓ t s : ℝ) (u : ℝ → ℂ) :
    interfaceTrace ℓ t (sineWaveMode s u) =
      u (interfacePos ℓ t) • (fun r : ℝ ↦ Complex.ofReal (Real.sin (s * r))) :=
  funext fun _ ↦ by simp [interfaceTrace_apply, sineWaveMode_apply]

private lemma robinTrace01_sineWaveMode_eq {ℓ t s : ℝ} {S01 : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ)} {lam01 : ℂ}
    {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hS01 : S01 (fun y ↦ Complex.ofReal (Real.sin (s * y))) =
      fun y ↦ lam01 * Complex.ofReal (Real.sin (s * y))) (y : ℝ) :
    robinTrace01 ℓ t S01 (sineWaveMode s u) y =
      (deriv u (interfacePos ℓ t) + lam01 * u (interfacePos ℓ t)) *
        Complex.ofReal (Real.sin (s * y)) := by
  rw [robinTrace01_apply, normalDeriv01_sineWaveMode (hu.differentiable (by norm_num) _),
    interfaceTrace_sineWaveMode_eq, map_smul, hS01, Pi.smul_apply, smul_eq_mul]; ring

private lemma robinTrace10_sineWaveMode_eq {ℓ t s : ℝ} {S10 : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ)} {lam10 : ℂ}
    {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hS10 : S10 (fun y ↦ Complex.ofReal (Real.sin (s * y))) =
      fun y ↦ lam10 * Complex.ofReal (Real.sin (s * y))) (y : ℝ) :
    robinTrace10 ℓ t S10 (sineWaveMode s u) y =
      (-deriv u (interfacePos ℓ t) + lam10 * u (interfacePos ℓ t)) *
        Complex.ofReal (Real.sin (s * y)) := by
  rw [robinTrace10_apply, normalDeriv01_sineWaveMode (hu.differentiable (by norm_num) _),
    interfaceTrace_sineWaveMode_eq, map_smul, hS10, Pi.smul_apply, smul_eq_mul]; ring

/-- **Bridge from a 2D homogeneous Schwarz step to `modeIterMatrixA` on `interfaceRobinPair`.** -/
theorem IsSchwarzStep.interfaceRobinPair_sineWaveMode_step {ℓ h t k s : ℝ}
    {S01 S10 : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ)} {lam01 lam10 d0 d1 : ℂ} {u0Prev u1Prev : ℝ → ℂ}
    {p0Next p1Next : EuclideanSpace ℝ (Fin 2) → ℂ} (hℓ : 0 < ℓ) (hh : 0 < h)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hs : s ∈ fourierFreqSet h)
    (hres0 : IsSubdomainDirichletNonResonant (subdomainLen01 ℓ t) k s)
    (hres1 : IsSubdomainDirichletNonResonant (subdomainLen10 ℓ t) k s)
    (hu0P : ContDiff ℝ 2 u0Prev) (hu1P : ContDiff ℝ 2 u1Prev)
    (hPrev0 : IsModeHelmholtzODE k s (Icc (-ℓ / 2) (interfacePos ℓ t)) u0Prev)
    (hbcPrev0 : u0Prev (-ℓ / 2) = 0)
    (hPrev1 : IsModeHelmholtzODE k s (Icc (interfacePos ℓ t) (ℓ / 2)) u1Prev)
    (hbcPrev1 : u1Prev (ℓ / 2) = 0)
    (hS01 : S01 (fun y ↦ Complex.ofReal (Real.sin (s * y))) =
      fun y ↦ lam01 * Complex.ofReal (Real.sin (s * y)))
    (hS10 : S10 (fun y ↦ Complex.ofReal (Real.sin (s * y))) =
      fun y ↦ lam10 * Complex.ofReal (Real.sin (s * y)))
    (hden0 : lam01 + cavityDtNSymbol10 ℓ t k s ≠ 0) (hden1 : lam10 + cavityDtNSymbol01 ℓ t k s ≠ 0)
    (hdPrev : interfaceRobinPair ℓ t S01 S10 (sineWaveMode s u0Prev) (sineWaveMode s u1Prev) =
      (fun y ↦ d0 * Complex.ofReal (Real.sin (s * y)),
       fun y ↦ d1 * Complex.ofReal (Real.sin (s * y))))
    (hStep : IsSchwarzStep ℓ h t k S01 S10 0
      (sineWaveMode s u0Prev) (sineWaveMode s u1Prev) p0Next p1Next) :
    let dNext := modeIterMatrixA ℓ t k s lam01 lam10 *ᵥ ![d0, d1]
    interfaceRobinPair ℓ t S01 S10 p0Next p1Next =
      (fun y ↦ dNext 0 * Complex.ofReal (Real.sin (s * y)),
       fun y ↦ dNext 1 * Complex.ofReal (Real.sin (s * y))) := by
  intro dNext
  have hγ_lo : -ℓ / 2 < interfacePos ℓ t := by rw [interfacePos_def]; nlinarith [ht.1]
  have hγ_hi : interfacePos ℓ t < ℓ / 2 := by rw [interfacePos_def]; nlinarith [ht.2]
  have hdu0 := derivWithin_right_of_isModeHelmholtzODE_of_left_eq_zero hγ_lo
    (by rwa [interfacePos_sub_neg_half]) hPrev0 hbcPrev0
  have hdu1 := derivWithin_left_of_isModeHelmholtzODE_of_right_eq_zero hγ_hi
    (by rwa [half_sub_interfacePos]) hPrev1 hbcPrev1
  rw [derivWithin_Icc_eq_deriv hγ_lo (hu0P.differentiable (by norm_num)) ⟨hγ_lo.le, le_rfl⟩,
    interfacePos_sub_neg_half, ← cavityDtNSymbol10_def] at hdu0
  rw [derivWithin_Icc_eq_deriv hγ_hi (hu1P.differentiable (by norm_num)) ⟨le_rfl, hγ_hi.le⟩,
    half_sub_interfacePos, ← cavityDtNSymbol01_def] at hdu1
  obtain ⟨m, hm_pos, hsm⟩ := (mem_fourierFreqSet_iff h s).mp hs; let y₀ : ℝ := h / (2 * (m : ℝ))
  have hsin1 : Complex.ofReal (Real.sin (s * y₀)) = 1 := by
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    rw [show s * y₀ = Real.pi / 2 by
      rw [hsm, fourierModeFreq_def]; dsimp only [y₀]; field_simp [hh.ne', hm_ne],
      Real.sin_pi_div_two, Complex.ofReal_one]
  rw [interfaceRobinPair_def] at hdPrev
  have hd0_eq : d0 = (lam01 + cavityDtNSymbol10 ℓ t k s) * u0Prev (interfacePos ℓ t) := by
    have h0 := congrFun (congrArg Prod.fst hdPrev) y₀; dsimp only at h0
    rw [robinTrace01_sineWaveMode_eq hu0P hS01 y₀, hdu0, hsin1] at h0; linear_combination -h0
  have hd1_eq : d1 = (lam10 + cavityDtNSymbol01 ℓ t k s) * u1Prev (interfacePos ℓ t) := by
    have h1 := congrFun (congrArg Prod.snd hdPrev) y₀; dsimp only at h1
    rw [robinTrace10_sineWaveMode_eq hu1P hS10 y₀, hdu1, hsin1] at h1; linear_combination -h1
  have hdN : dNext 0 = robinRefl01 ℓ t k s lam01 lam10 * d1 ∧
      dNext 1 = robinRefl10 ℓ t k s lam01 lam10 * d0 := by
    simp [dNext, modeIterMatrixA_def, mul_comm]
  rw [interfaceRobinPair_def, hStep.2.1, hStep.2.2.2.2.1]
  refine Prod.ext (funext fun y ↦ ?_) (funext fun y ↦ ?_) <;> dsimp only
  · rw [robinTrace01_sineWaveMode_eq hu1P hS01 y, hdN.1, robinRefl01_def, hd1_eq,
      show deriv u1Prev (interfacePos ℓ t) =
        -(cavityDtNSymbol01 ℓ t k s : ℂ) * u1Prev (interfacePos ℓ t) by linear_combination -hdu1]
    field_simp [hden1]; ring
  · rw [robinTrace10_sineWaveMode_eq hu0P hS10 y, hdN.2, robinRefl10_def, hd0_eq, hdu0]
    field_simp [hden0]; ring

/-- Two-step scalarization $A(s)^2 = \rho^2(s)\,I_2$ of `modeIterMatrixA`. -/
theorem modeIterMatrixA_sq (ℓ t k s : ℝ) (lam01 lam10 : ℂ) :
    modeIterMatrixA ℓ t k s lam01 lam10 ^ 2 =
      schwarzConvFactorSq ℓ t k s lam01 lam10 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [modeIterMatrixA_def, ← robinRefl01_mul_robinRefl10, mul_comm]

/-- Characteristic determinant $\det(\mu I - F(s)) = (\mu - 1)^2 - \rho^2(s)$. -/
theorem det_sub_modeSystemMatrixF (ℓ t k s : ℝ) (lam01 lam10 μ : ℂ) :
    Matrix.det (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - modeSystemMatrixF ℓ t k s lam01 lam10) =
      (μ - 1) ^ 2 - schwarzConvFactorSq ℓ t k s lam01 lam10 := by
  rw [Matrix.det_fin_two]
  simp [modeSystemMatrixF_def, modeIterMatrixA_def, ← robinRefl01_mul_robinRefl10]; ring

theorem det_sub_modeSystemMatrixF_eq_zero_iff (ℓ t k s : ℝ) (lam01 lam10 μ : ℂ) :
    Matrix.det (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - modeSystemMatrixF ℓ t k s lam01 lam10) = 0 ↔
      (μ - 1) ^ 2 = schwarzConvFactorSq ℓ t k s lam01 lam10 := by
  rw [det_sub_modeSystemMatrixF, sub_eq_zero]

/-- **Exact eigenvalue-eigenvector characterization of `modeSystemMatrixF`:**
$\exists v \neq 0,\, F(s) v = \mu v \iff (\mu - 1)^2 = \rho^2(s)$. -/
theorem exists_ne_zero_modeSystemMatrixF_mulVec_eq_iff (ℓ t k s : ℝ) (lam01 lam10 μ : ℂ) :
    (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ modeSystemMatrixF ℓ t k s lam01 lam10 *ᵥ v = μ • v) ↔
      (μ - 1) ^ 2 = schwarzConvFactorSq ℓ t k s lam01 lam10 := by
  rw [← det_sub_modeSystemMatrixF_eq_zero_iff, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]

/-- Every eigenvalue $\mu$ of `modeSystemMatrixF` satisfies $|\mu - 1| = |\rho(s)|$. -/
theorem norm_sub_one_eq_schwarzConvRadius_of_eigenvalue {ℓ t k s : ℝ} {lam01 lam10 μ : ℂ}
    (heig : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ modeSystemMatrixF ℓ t k s lam01 lam10 *ᵥ v = μ • v) :
    ‖μ - 1‖ = schwarzConvRadius ℓ t k s lam01 lam10 := by
  have hsq := (exists_ne_zero_modeSystemMatrixF_mulVec_eq_iff ℓ t k s lam01 lam10 μ).mp heig
  rw [schwarzConvRadius_def, ← hsq, norm_pow, Real.sqrt_sq (norm_nonneg _)]

/-- **Spectral clustering inside `Metric.ball (1 : ℂ) 1` (`ddm.tex:1475–1477`).** -/
theorem mem_ball_one_of_eigenvalue_of_schwarzConvRadius_lt_one {ℓ t k s : ℝ} {lam01 lam10 μ : ℂ}
    (hr : schwarzConvRadius ℓ t k s lam01 lam10 < 1)
    (heig : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ modeSystemMatrixF ℓ t k s lam01 lam10 *ᵥ v = μ • v) :
    μ ∈ Metric.ball (1 : ℂ) 1 := by
  rwa [Metric.mem_ball, dist_eq_norm, norm_sub_one_eq_schwarzConvRadius_of_eigenvalue heig]

/-- **Després $\mathcal{S}^{\mathrm{u,oo0}}$ spectrum on `Metric.sphere (1 : ℂ) 1`
(`ddm.tex:1499–1501`).** -/
theorem mem_sphere_one_of_eigenvalue_unboundedOO0Symbol {k : ℝ} (hk : k ≠ 0) {ℓ t s : ℝ} {μ : ℂ}
    (heig : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      modeSystemMatrixF ℓ t k s (unboundedOO0Symbol k) (unboundedOO0Symbol k) *ᵥ v = μ • v) :
    μ ∈ Metric.sphere (1 : ℂ) 1 := by
  rw [Metric.mem_sphere, dist_eq_norm, norm_sub_one_eq_schwarzConvRadius_of_eigenvalue heig,
    schwarzConvRadius_unboundedOO0Symbol hk]

/-- **Unbounded DtN propagating/cutoff spectrum on `Metric.sphere (1 : ℂ) 1`
(`ddm.tex:1504–1510`).** -/
theorem mem_sphere_one_of_eigenvalue_unboundedDtNSymbol_of_le {ℓ t k s : ℝ} (hℓ : 0 < ℓ)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hs : s ^ 2 ≤ k ^ 2) {μ : ℂ}
    (heig : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      modeSystemMatrixF ℓ t k s (unboundedDtNSymbol k s) (unboundedDtNSymbol k s) *ᵥ v = μ • v) :
    μ ∈ Metric.sphere (1 : ℂ) 1 := by
  rw [Metric.mem_sphere, dist_eq_norm, norm_sub_one_eq_schwarzConvRadius_of_eigenvalue heig,
    ← unboundedInCavityConvRadius_def, unboundedInCavityConvRadius_eq_ite hℓ ht, ite_eq_left hs]

/-- **Unbounded DtN evanescent spectrum strictly inside `Metric.ball (1 : ℂ) 1`
(`ddm.tex:1504–1510`).** -/
theorem norm_sub_one_and_mem_ball_of_eigenvalue_unboundedDtNSymbol_of_gt {ℓ t k s : ℝ}
    (hℓ : 0 < ℓ) (ht : t ∈ Ioo (0 : ℝ) 1) (hs : k ^ 2 < s ^ 2) {μ : ℂ}
    (heig : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      modeSystemMatrixF ℓ t k s (unboundedDtNSymbol k s) (unboundedDtNSymbol k s) *ᵥ v = μ • v) :
    ‖μ - 1‖ = Real.exp (-ℓ * Real.sqrt (s ^ 2 - k ^ 2)) ∧ μ ∈ Metric.ball (1 : ℂ) 1 := by
  have hnorm : ‖μ - 1‖ = Real.exp (-ℓ * Real.sqrt (s ^ 2 - k ^ 2)) := by
    rw [norm_sub_one_eq_schwarzConvRadius_of_eigenvalue heig, ← unboundedInCavityConvRadius_def,
      unboundedInCavityConvRadius_eq_ite hℓ ht, ite_eq_right hs.not_ge]
  refine ⟨hnorm, ?_⟩; rw [Metric.mem_ball, dist_eq_norm, hnorm, Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hℓ) (Real.sqrt_pos.mpr (sub_pos.mpr hs))

/-- **Exact non-normality characterization of `modeSystemMatrixF` (`ddm.tex:1455–1460`,
footnote 7):** $F F^H \neq F^H F \iff \|r_{01}(s)\| \neq \|r_{10}(s)\|$. -/
theorem modeSystemMatrixF_mul_conjTranspose_ne_iff (ℓ t k s : ℝ) (lam01 lam10 : ℂ) :
    let F := modeSystemMatrixF ℓ t k s lam01 lam10
    F * F.conjTranspose ≠ F.conjTranspose * F ↔
      ‖robinRefl01 ℓ t k s lam01 lam10‖ ≠ ‖robinRefl10 ℓ t k s lam01 lam10‖ := by
  intro F; let A := modeIterMatrixA ℓ t k s lam01 lam10
  let r01 := robinRefl01 ℓ t k s lam01 lam10; let r10 := robinRefl10 ℓ t k s lam01 lam10
  have hFA : F * F.conjTranspose = F.conjTranspose * F ↔
      A * A.conjTranspose = A.conjTranspose * A := by
    dsimp only [F]; rw [modeSystemMatrixF_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    rw [show (1 - A) * (1 - A.conjTranspose) = (1 - A - A.conjTranspose) + A * A.conjTranspose by
        noncomm_ring,
      show (1 - A.conjTranspose) * (1 - A) = (1 - A - A.conjTranspose) + A.conjTranspose * A by
        noncomm_ring, add_right_inj]
  refine not_iff_not.mpr (hFA.trans ?_)
  rw [← Matrix.ext_iff, Fin.forall_fin_two, Fin.forall_fin_two]
  simp [A, modeIterMatrixA_def, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_conj',
    Complex.conj_mul', ← Complex.ofReal_pow, sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), eq_comm]

/-- **Non-normal cavity witness with real matrix entries and strictly complex eigenvalues
(`ddm.tex:1455–1460, 1471–1472`).** -/
theorem exists_cavityOO0_nonNormal_and_complex_eigenvalue_witness :
    ∃ (ℓ h t k s : ℝ), 0 < ℓ ∧ 0 < h ∧ t ∈ Ioo (0 : ℝ) 1 ∧ 0 < k ∧
      IsNonResonantWavenumber ℓ h k ∧ s ∈ fourierFreqSet h ∧ s ^ 2 < k ^ 2 ∧
      IsSubdomainDirichletNonResonant (subdomainLen01 ℓ t) k s ∧
      IsSubdomainDirichletNonResonant (subdomainLen10 ℓ t) k s ∧
      (cavityOO0Symbol01 ℓ t k : ℂ) + cavityDtNSymbol10 ℓ t k s ≠ 0 ∧
      (cavityOO0Symbol10 ℓ t k : ℂ) + cavityDtNSymbol01 ℓ t k s ≠ 0 ∧
      (let F := modeSystemMatrixF ℓ t k s (cavityOO0Symbol01 ℓ t k) (cavityOO0Symbol10 ℓ t k)
       (∀ i j : Fin 2, (F i j).im = 0) ∧ F * F.conjTranspose ≠ F.conjTranspose * F ∧
         (∃ μ : ℂ, (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ F *ᵥ v = μ • v) ∧ μ.im ≠ 0) ∧
         (∀ μ : ℂ, (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ F *ᵥ v = μ • v) → μ.im ≠ 0)) := by
  let ℓ : ℝ := 1; let h : ℝ := 1; let t : ℝ := 1 / 3
  let k : ℝ := 5 / 4 * Real.pi; let s : ℝ := fourierModeFreq h 1; have hpi := Real.pi_pos
  have hsqrt3_lo : 7 / 5 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt3_hi : Real.sqrt 3 < 7 / 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hlen01 : subdomainLen01 ℓ t = 1 / 3 := by rw [subdomainLen01_def]; norm_num [ℓ, t]
  have hlen10 : subdomainLen10 ℓ t = 2 / 3 := by rw [subdomainLen10_def]; norm_num [ℓ, t]
  have hs_eq : s = Real.pi := by dsimp only [s, h]; rw [fourierModeFreq_def]; ring
  have hs_lt_k : s ^ 2 < k ^ 2 := by rw [hs_eq]; dsimp only [k]; nlinarith [sq_pos_of_pos hpi]
  have hβ : Real.sqrt (k ^ 2 - s ^ 2) = 3 / 4 * Real.pi := by
    rw [show k ^ 2 - s ^ 2 = (3 / 4 * Real.pi) ^ 2 by rw [hs_eq]; dsimp only [k]; ring,
      Real.sqrt_sq (by positivity)]
  have hd01 : cavityDtNSymbol01 ℓ t k s = 0 := by
    rw [cavityDtNSymbol01_def, hlen10, cavityDtNSymbol_of_lt hs_lt_k, hβ,
      show 2 / 3 * (3 / 4 * Real.pi) = Real.pi / 2 by ring, Real.cot_eq_cos_div_sin,
      Real.cos_pi_div_two, zero_div, mul_zero]
  have hd10 : cavityDtNSymbol10 ℓ t k s = 3 / 4 * Real.pi := by
    rw [cavityDtNSymbol10_def, hlen01, cavityDtNSymbol_of_lt hs_lt_k, hβ,
      show 1 / 3 * (3 / 4 * Real.pi) = Real.pi / 4 by ring, Real.cot_eq_cos_div_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four, div_self (by positivity), mul_one]
  have hlam01 : cavityOO0Symbol01 ℓ t k = -(5 * Real.sqrt 3 / 4) * Real.pi := by
    rw [cavityOO0Symbol01_def, hlen10, cavityOO0Symbol_def, show k * (2 / 3) = Real.pi - Real.pi / 6
      by dsimp only [k]; ring, Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_six, Real.sin_pi_div_six]; dsimp only [k]; ring
  have hlam10 : cavityOO0Symbol10 ℓ t k = 5 / 4 * (2 - Real.sqrt 3) * Real.pi := by
    rw [cavityOO0Symbol10_def, hlen01, cavityOO0Symbol_def, show k * (1 / 3) = Real.pi / 4 +
      Real.pi / 6 by dsimp only [k]; ring, Real.cot_eq_cos_div_sin, Real.cos_add, Real.sin_add,
      Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_pi_div_six, Real.sin_pi_div_six]
    have hden : 0 < Real.sqrt 2 / 2 * (Real.sqrt 3 / 2) + Real.sqrt 2 / 2 * (1 / 2) := by positivity
    rw [show (Real.sqrt 2 / 2 * (Real.sqrt 3 / 2) - Real.sqrt 2 / 2 * (1 / 2)) /
        (Real.sqrt 2 / 2 * (Real.sqrt 3 / 2) + Real.sqrt 2 / 2 * (1 / 2)) = 2 - Real.sqrt 3 by
      rw [div_eq_iff hden.ne', ← sub_eq_zero]
      calc Real.sqrt 2 / 2 * (Real.sqrt 3 / 2) - Real.sqrt 2 / 2 * (1 / 2) -
            (2 - Real.sqrt 3) * (Real.sqrt 2 / 2 * (Real.sqrt 3 / 2) + Real.sqrt 2 / 2 * (1 / 2))
          = Real.sqrt 2 / 4 * (Real.sqrt 3 ^ 2 - 3) := by ring
        _ = 0 := by rw [Real.sq_sqrt (by norm_num)]; ring]; dsimp only [k]; ring
  have hlam10_pos : 0 < cavityOO0Symbol10 ℓ t k := by rw [hlam10]; nlinarith
  have hlam10_lt : cavityOO0Symbol10 ℓ t k < 3 / 4 * Real.pi := by rw [hlam10]; nlinarith
  have hden0_neg : cavityOO0Symbol01 ℓ t k + cavityDtNSymbol10 ℓ t k s < -Real.pi := by
    rw [hlam01, hd10]; nlinarith
  have hden1_pos : 0 < cavityOO0Symbol10 ℓ t k + cavityDtNSymbol01 ℓ t k s := by
    rw [hd01, add_zero]; exact hlam10_pos
  refine ⟨ℓ, h, t, k, s, by norm_num [ℓ], by norm_num [h], ⟨by norm_num [t], by norm_num [t]⟩,
    by dsimp only [k]; positivity, closedForm_discrepancy_cavity_assumptions.2.2.2.1,
    fourierModeFreq_mem_fourierFreqSet h zero_lt_one, hs_lt_k,
    ⟨by rw [hlen01]; norm_num, fun _ ↦ by rw [hlen01, hβ, show 1 / 3 * (3 / 4 * Real.pi) =
      Real.pi / 4 by ring, Real.sin_pi_div_four]; positivity⟩,
    ⟨by rw [hlen10]; norm_num, fun _ ↦ by rw [hlen10, hβ, show 2 / 3 * (3 / 4 * Real.pi) =
      Real.pi / 2 by ring, Real.sin_pi_div_two]; exact one_ne_zero⟩,
    by rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr (by linarith),
    by rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr hden1_pos.ne', ?_⟩
  dsimp only; let r01R : ℝ := cavityOO0Symbol01 ℓ t k / cavityOO0Symbol10 ℓ t k
  let r10R : ℝ := (cavityOO0Symbol10 ℓ t k - cavityDtNSymbol10 ℓ t k s) /
    (cavityOO0Symbol01 ℓ t k + cavityDtNSymbol10 ℓ t k s)
  have hr01_eq : robinRefl01 ℓ t k s (cavityOO0Symbol01 ℓ t k) (cavityOO0Symbol10 ℓ t k) =
      (r01R : ℂ) := by rw [robinRefl01_def, hd01]; push_cast [r01R]; ring
  have hr10_eq : robinRefl10 ℓ t k s (cavityOO0Symbol01 ℓ t k) (cavityOO0Symbol10 ℓ t k) =
      (r10R : ℂ) := by rw [robinRefl10_def]; push_cast [r10R]; rfl
  have hr01_lt : r01R < -2 := by
    dsimp only [r01R]; rw [div_lt_iff₀ hlam10_pos]; rw [hlam01] at *; nlinarith
  have hr10_pos : 0 < r10R := div_pos_of_neg_of_neg (by rw [hd10]; linarith) (by linarith)
  have hr10_lt : r10R < 1 := by
    dsimp only [r10R]; rw [← neg_div_neg_eq, div_lt_one (by linarith)]; rw [hd10] at *; linarith
  have hnorm_ne : ‖robinRefl01 ℓ t k s (cavityOO0Symbol01 ℓ t k) (cavityOO0Symbol10 ℓ t k)‖ ≠
      ‖robinRefl10 ℓ t k s (cavityOO0Symbol01 ℓ t k) (cavityOO0Symbol10 ℓ t k)‖ := by
    rw [hr01_eq, hr10_eq, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_neg (by linarith), abs_of_pos hr10_pos]; linarith
  have hρ_eq : schwarzConvFactorSq ℓ t k s (cavityOO0Symbol01 ℓ t k)
      (cavityOO0Symbol10 ℓ t k) = ((r01R * r10R : ℝ) : ℂ) := by
    rw [← robinRefl01_mul_robinRefl10, hr01_eq, hr10_eq, ← Complex.ofReal_mul]
  have hρ_neg : r01R * r10R < 0 := mul_neg_of_neg_of_pos (by linarith) hr10_pos
  have hall_im : ∀ μ : ℂ, (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      modeSystemMatrixF ℓ t k s (cavityOO0Symbol01 ℓ t k) (cavityOO0Symbol10 ℓ t k) *ᵥ v = μ • v) →
      μ.im ≠ 0 := fun μ heig him0 ↦ by
    have hre := congrArg Complex.re
      (((exists_ne_zero_modeSystemMatrixF_mulVec_eq_iff ℓ t k s _ _ μ).mp heig).trans hρ_eq)
    rw [show μ - 1 = ((μ.re - 1 : ℝ) : ℂ) by apply Complex.ext <;> simp [him0],
      ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re] at hre
    linarith [sq_nonneg (μ.re - 1)]
  let μ₀ : ℂ := 1 + Complex.I * Complex.ofReal (Real.sqrt (-(r01R * r10R)))
  have hμ₀_eig : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      modeSystemMatrixF ℓ t k s (cavityOO0Symbol01 ℓ t k) (cavityOO0Symbol10 ℓ t k) *ᵥ v = μ₀ • v :=
    (exists_ne_zero_modeSystemMatrixF_mulVec_eq_iff ℓ t k s _ _ μ₀).mpr (by
      rw [hρ_eq]; dsimp only [μ₀]; rw [add_sub_cancel_left, mul_pow, Complex.I_sq,
        ← Complex.ofReal_pow, Real.sq_sqrt (neg_nonneg.mpr hρ_neg.le)]; push_cast; ring)
  refine ⟨fun i j ↦ ?_, (modeSystemMatrixF_mul_conjTranspose_ne_iff ℓ t k s _ _).mpr hnorm_ne,
    ⟨μ₀, hμ₀_eig, hall_im μ₀ hμ₀_eig⟩, hall_im⟩
  fin_cases i <;> fin_cases j <;>
    simp [modeSystemMatrixF_def, modeIterMatrixA_def, hr01_eq, hr10_eq]

end ModeIterationSpectrum

/-! ### 4. Sections 7.1 and 7.4: Benchmark configuration and pole-criterion auxiliary count -/

section BenchmarkAndPoleCount

/-- Exact wavenumber-length products $k\ell = 157.085$ and $k h = 157.085 / 2$ when $\ell / h = 2$
and $\ell / \lambda_w = 157.085 / (2\pi)$ (`ddm.tex:1287–1289`). -/
theorem benchmark_wavenumber_mul_len {ℓ h k : ℝ} (hh : 0 < h)
    (hratio : ℓ / h = 2) (hwav : ℓ / wavelength k = 157.085 / (2 * Real.pi)) :
    k * ℓ = 157.085 ∧ k * h = 157.085 / 2 := by
  have h2pi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  rw [wavelength_def, div_div_eq_mul_div, mul_comm ℓ k, div_left_inj₀ h2pi] at hwav
  have hℓ : ℓ = 2 * h := (div_eq_iff hh.ne').mp hratio
  exact ⟨hwav, by rw [hℓ] at hwav; linarith⟩

/-- **Certification of `IsNonResonantWavenumber` for the Section 7 benchmark cavity.** -/
theorem isNonResonantWavenumber_of_benchmark {ℓ h k : ℝ} (hh : 0 < h)
    (hratio : ℓ / h = 2) (hwav : ℓ / wavelength k = 157.085 / (2 * Real.pi)) :
    IsNonResonantWavenumber ℓ h k := by
  obtain ⟨hkℓ, -⟩ := benchmark_wavenumber_mul_len hh hratio hwav
  have hℓ_eq : ℓ = 2 * h := (div_eq_iff hh.ne').mp hratio
  have hpi_lo := Real.pi_gt_d4; have hpi_hi := Real.pi_lt_d4; have hpi_pos := Real.pi_pos
  rw [isNonResonantWavenumber_iff]; intro mx my heq
  let N : ℕ := (mx + 1) ^ 2 + 4 * (my + 1) ^ 2
  have hscaled : (157.085 / Real.pi) ^ 2 = (N : ℝ) := by
    calc (157.085 / Real.pi) ^ 2 = (k * ℓ / Real.pi) ^ 2 := by rw [hkℓ]
      _ = cavityEigenvalue ℓ h mx my * (ℓ / Real.pi) ^ 2 := by rw [← heq]; ring
      _ = (N : ℝ) := by
        rw [cavityEigenvalue_def, hℓ_eq]; dsimp only [N]; push_cast
        field_simp [hh.ne', hpi_pos.ne']; ring
  have h50_lt : (50 : ℝ) < 157.085 / Real.pi := (lt_div_iff₀ hpi_pos).mpr (by linarith)
  have hgt_2500 : (2500 : ℝ) < (N : ℝ) := by
    rw [← hscaled]; nlinarith [pow_lt_pow_left₀ h50_lt (by norm_num) two_ne_zero]
  have hlt_2501 : (N : ℝ) < 2501 := by
    rw [← hscaled, div_pow, div_lt_iff₀ (sq_pos_of_pos hpi_pos)]
    nlinarith [pow_lt_pow_left₀ hpi_lo (by norm_num) two_ne_zero]
  have hN_gt : 2500 < N := by exact_mod_cast hgt_2500
  have hN_lt : N < 2501 := by exact_mod_cast hlt_2501
  omega

private lemma kyMode_lt_or_gt_of_benchmark {ℓ h k : ℝ} (hh : 0 < h)
    (hratio : ℓ / h = 2) (hwav : ℓ / wavelength k = 157.085 / (2 * Real.pi)) (m : ℕ) :
    (m ≤ 25 → kyMode h m < k) ∧ (26 ≤ m → k < kyMode h m) := by
  obtain ⟨-, hkh⟩ := benchmark_wavenumber_mul_len hh hratio hwav
  have hpi_lo := Real.pi_gt_d4; have hpi_hi := Real.pi_lt_d4
  refine ⟨fun hle ↦ ?_, fun hge ↦ ?_⟩
  · rw [kyMode_eq_div, div_lt_iff₀ hh, hkh]
    have hm25 : (m : ℝ) ≤ 25 := by exact_mod_cast hle
    nlinarith
  · rw [kyMode_eq_div, lt_div_iff₀ hh, hkh]
    have hm26 : (26 : ℝ) ≤ m := by exact_mod_cast hge
    nlinarith

/-- On the benchmark cavity, $k_y(m)^2 < k^2 \iff m \le 25$. -/
theorem kyMode_sq_lt_iff_le_twentyFive_of_benchmark {ℓ h k : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hratio : ℓ / h = 2) (hwav : ℓ / wavelength k = 157.085 / (2 * Real.pi)) (m : ℕ) :
    kyMode h m ^ 2 < k ^ 2 ↔ m ≤ 25 := by
  obtain ⟨hlt25, hgt26⟩ := kyMode_lt_or_gt_of_benchmark hh hratio hwav m
  have hnn : 0 ≤ kyMode h m := by rw [kyMode_eq_div]; positivity
  refine ⟨fun hlt ↦ ?_, fun hle ↦ pow_lt_pow_left₀ (hlt25 hle) hnn two_ne_zero⟩
  by_contra hgt; linarith [pow_lt_pow_left₀ (hgt26 (Nat.lt_of_not_ge hgt)) hk.le two_ne_zero]

/-- **Exact set of non-evanescent excited modes (`ddm.tex:1290–1291`)** for any $K \ge 25$. -/
theorem filter_propagatingModes_eq_Icc_of_benchmark {ℓ h k : ℝ} {K : ℕ} (hh : 0 < h) (hk : 0 < k)
    (hratio : ℓ / h = 2) (hwav : ℓ / wavelength k = 157.085 / (2 * Real.pi)) (hK : 25 ≤ K) :
    (Finset.Icc 1 K).filter (fun m ↦ kyMode h m ^ 2 < k ^ 2) = Finset.Icc 1 25 ∧
      (Finset.Icc 1 K).filter (fun m ↦ kyMode h m ^ 2 ≤ k ^ 2) = Finset.Icc 1 25 := by
  refine ⟨by ext m; simp [kyMode_sq_lt_iff_le_twentyFive_of_benchmark hh hk hratio hwav m]; omega,
    ?_⟩
  ext m; rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
  obtain ⟨-, hgt26⟩ := kyMode_lt_or_gt_of_benchmark hh hratio hwav m
  refine ⟨fun ⟨hm, hle⟩ ↦ ⟨hm.1, ?_⟩, fun ⟨hm1, hm25⟩ ↦ ⟨⟨hm1, hm25.trans hK⟩,
    ((kyMode_sq_lt_iff_le_twentyFive_of_benchmark hh hk hratio hwav m).mpr hm25).le⟩⟩
  by_contra hgt; linarith [pow_lt_pow_left₀ (hgt26 (Nat.lt_of_not_ge hgt)) hk.le two_ne_zero]

/-- **Exact cardinality of $25$ non-evanescent modes (`ddm.tex:1290–1291`)** for $K \ge 25$. -/
theorem card_filter_propagatingModes_of_benchmark {ℓ h k : ℝ} {K : ℕ} (hh : 0 < h) (hk : 0 < k)
    (hratio : ℓ / h = 2) (hwav : ℓ / wavelength k = 157.085 / (2 * Real.pi)) (hK : 25 ≤ K) :
    ((Finset.Icc 1 K).filter (fun m ↦ kyMode h m ^ 2 < k ^ 2)).card = 25 := by
  rw [(filter_propagatingModes_eq_Icc_of_benchmark hh hk hratio hwav hK).1]; decide

/-- **Section 7.4 pole-criterion auxiliary count $N_{\min}^{\mathrm{pole}} = 44 > 8$.** -/
theorem minPoleAuxTerms_seven_eighths_of_benchmark {ℓ k : ℝ}
    (hwav : ℓ / wavelength k = 157.085 / (2 * Real.pi)) :
    minPoleAuxTerms ((7 / 8 : ℝ) * ℓ) k = 44 ∧ 8 < minPoleAuxTerms ((7 / 8 : ℝ) * ℓ) k := by
  have hpi_lo := Real.pi_gt_d4; have hpi_hi := Real.pi_lt_d4; have hpi_pos := Real.pi_pos
  have hquot : 2 * ((7 / 8 : ℝ) * ℓ) / wavelength k = (7 * 157.085 / 8) / Real.pi := by
    rw [show 2 * ((7 / 8 : ℝ) * ℓ) / wavelength k = (7 / 4 : ℝ) * (ℓ / wavelength k) by ring,
      hwav]; ring
  have h44 : minPoleAuxTerms ((7 / 8 : ℝ) * ℓ) k = 44 := by
    rw [minPoleAuxTerms_def, hquot, Nat.ceil_eq_iff (by omega)]
    exact ⟨(lt_div_iff₀ hpi_pos).mpr (by linarith), (div_le_iff₀ hpi_pos).mpr (by linarith)⟩
  exact ⟨h44, by omega⟩

/-- **Direct bridge to `uniformSubdomainPartition` at $D = 8$ (`ddm.tex:1654–1660`).** -/
theorem minPoleAuxTerms_uniformEight_maxWallDist_of_benchmark {ℓ k : ℝ} (hℓ : 0 < ℓ)
    (hwav : ℓ / wavelength k = 157.085 / (2 * Real.pi)) :
    minPoleAuxTerms ((uniformSubdomainPartition ℓ 8 hℓ (Nat.zero_lt_succ 7)).rightWallDist 0) k =
        44 ∧
      minPoleAuxTerms ((uniformSubdomainPartition ℓ 8 hℓ (Nat.zero_lt_succ 7)).leftWallDist 6) k =
        44 := by
  obtain ⟨hr, hl⟩ := uniformSubdomainPartition_eight_max_wallDist hℓ
  have h44 := (minPoleAuxTerms_seven_eighths_of_benchmark hwav).1
  rw [hr, hl]; exact ⟨h44, h44⟩

end BenchmarkAndPoleCount

end Papers.arxiv_2205_06518

end
