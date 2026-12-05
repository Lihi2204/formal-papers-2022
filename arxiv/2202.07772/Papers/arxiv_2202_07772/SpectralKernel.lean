module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joel M. Cohen, Mauro Pagliacci, Massimo A
   Picardello, "Universal properties of the isotropic Laplace operator on homogeneous trees",
   arXiv:2202.07772 (v2), https://arxiv.org/abs/2202.07772 (DOI:
   https://doi.org/10.1016/j.aim.2022.108311). Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Complex-Analytic Spectral Kernel for Homogeneous Trees

This module formalizes the complex-analytic spectral machinery of the isotropic nearest-neighbor
transition operator on a homogeneous tree of degree `q ≥ 2` (so each vertex has `q + 1` neighbors).
It establishes the eigenvalue map, the canonical outer root on the complement of the `ℓ²` spectrum,
iterated derivatives of integer powers of the outer root, the upper-triangular Bell-type
coefficient matrix, sharp Cauchy derivative estimates, and the branch-point obstruction to Taylor
convergence.

## Main declarations

- `Papers.«arxiv_2202_07772».spectralRadius`, `Papers.«arxiv_2202_07772».l2Spectrum`,
  `Papers.«arxiv_2202_07772».eigenvalueMap`:
  the `ℓ²` spectral radius `ρ = 2 √q / (q + 1)`, the real interval `[-ρ, ρ] ⊆ ℂ`, and the
  two-to-one surjective eigenvalue map `γ(z) = (q ^ z + q ^ (1 - z)) / (q + 1)`.
- `Papers.«arxiv_2202_07772».outerRoot`, `Papers.«arxiv_2202_07772».logDerivOuterRoot`:
  the unique holomorphic root `ζ(λ)` of `ζ² - (q + 1) λ ζ + q = 0` with `√q < ‖ζ(λ)‖` on
  `ℂ \ [-ρ, ρ]`, together with its logarithmic derivative `ζ'(λ) / ζ(λ)`.
- `Papers.«arxiv_2202_07772».kernelDerivPow`, `Papers.«arxiv_2202_07772».kernelCoeff`,
  `Papers.«arxiv_2202_07772».kernelCoeffMatrix`:
  the `r`-th `λ`-derivative of `ζ(λ)^h`, the Leibniz recurrence (`kernelDerivPow_step`), the
  upper-triangular coefficients `a_{k,r}(λ)`, and invertibility of `(a_{k,r}(λ))_{1 ≤ k,r < n}`.
- `Papers.«arxiv_2202_07772».branchDist`, `Papers.«arxiv_2202_07772».specDist`,
  `Papers.«arxiv_2202_07772».exists_cauchy_bound_kernelDerivPow`,
  `Papers.«arxiv_2202_07772».exists_cauchy_bound_kernelDerivPow_one`,
  `Papers.«arxiv_2202_07772».not_summable_kernelDerivPow_of_branchDist_lt`:
  sharp Cauchy derivative bounds on discs inside `ℂ \ [-ρ, ρ]` and divergence of the exponential
  Taylor series whenever the radius exceeds the distance to the nearest branch point `±ρ`.

## Source correspondence

- Section 2, Remark 2.1 and Eq. (2.3):
  `spectralRadius`, `l2Spectrum`, `eigenvalueMap`, `eigenvalueMap_one_sub`,
  `eigenvalueMap_surjective`, `eigenvalueMap_mem_l2Spectrum_iff`,
  `exists_eigenvalueMap_eq_of_notMem_l2Spectrum`.
- Section 2(i), Eq. (2.5):
  `kernelDerivPow_step` (positive sign `+(r + 1)`),
  `kernelDerivPow_step_ne_alternating_sign` (counterexample to `(-1)^r`).
- Section 2(ii), Eq. (2.7) and Eq. (2.8):
  `kernelCoeff_diag_ne_zero`, `kernelDerivPow_eq_sum`, `kernelCoeffMatrix_isUpperTriangular`,
  `isUnit_det_kernelCoeffMatrix`.
- Section 2, Corollary 2.2(ii), Eq. (2.11):
  `norm_kernelDerivPow_strict_lt_cauchy_schwarz_two` (strict inequality witness).
- Section 3, Proposition 3.3 (analytic core):
  `exists_cauchy_bound_kernelDerivPow`, `exists_cauchy_bound_kernelDerivPow_one`,
  `not_summable_kernelDerivPow_of_branchDist_lt`,
  `not_tendsto_partialSums_kernelDerivPow_of_branchDist_lt`, `not_summable_kernelDerivPow_at_one`.
-/

@[expose] public section

namespace Papers.«arxiv_2202_07772»

open scoped Topology Matrix

/-! ### Spectral radius, `ℓ²` spectrum, and the eigenvalue map -/

/-- The `ℓ²` spectral radius `2 √q / (q + 1)` of the isotropic nearest-neighbor transition operator
on a homogeneous tree of degree `q`. -/
noncomputable def spectralRadius (q : ℕ) : ℝ :=
  2 * Real.sqrt q / (q + 1)

theorem spectralRadius_def (q : ℕ) : spectralRadius q = 2 * Real.sqrt q / (q + 1) := rfl

theorem spectralRadius_nonneg (q : ℕ) : 0 ≤ spectralRadius q := by
  rw [spectralRadius_def]; positivity

/-- The spectral radius is strictly positive when `2 ≤ q`. -/
theorem spectralRadius_pos {q : ℕ} (hq : 2 ≤ q) : 0 < spectralRadius q := by
  rw [spectralRadius_def]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  positivity

/-- The spectral radius is strictly less than `1` when `2 ≤ q`. -/
theorem spectralRadius_lt_one {q : ℕ} (hq : 2 ≤ q) : spectralRadius q < 1 := by
  rw [spectralRadius_def]
  have hq_real : (2 : ℝ) ≤ q := by exact_mod_cast hq
  rw [div_lt_one (by linarith)]
  have hsq : (2 * Real.sqrt q) ^ 2 < ((q : ℝ) + 1) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith
  nlinarith [Real.sqrt_nonneg (q : ℝ)]

/-- The `ℓ²` spectrum `[-ρ, ρ] ⊆ ℂ` of the isotropic nearest-neighbor transition operator on a
homogeneous tree of degree `q`. -/
noncomputable def l2Spectrum (q : ℕ) : Set ℂ :=
  ((↑) : ℝ → ℂ) '' Set.Icc (-spectralRadius q) (spectralRadius q)

theorem l2Spectrum_def (q : ℕ) :
    l2Spectrum q = ((↑) : ℝ → ℂ) '' Set.Icc (-spectralRadius q) (spectralRadius q) := rfl

@[simp, grind =]
theorem mem_l2Spectrum_iff {q : ℕ} {w : ℂ} :
    w ∈ l2Spectrum q ↔ w.im = 0 ∧ |w.re| ≤ spectralRadius q := by
  rw [l2Spectrum_def]
  exact ⟨fun ⟨_, hx, hx_eq⟩ ↦ hx_eq ▸ ⟨rfl, abs_le.mpr hx⟩,
    fun ⟨him, hre⟩ ↦ ⟨w.re, abs_le.mp hre, Complex.ext rfl (by simpa using him.symm)⟩⟩

theorem zero_mem_l2Spectrum (q : ℕ) : (0 : ℂ) ∈ l2Spectrum q :=
  mem_l2Spectrum_iff.mpr ⟨rfl, by simpa using spectralRadius_nonneg q⟩

theorem spectralRadius_mem_l2Spectrum (q : ℕ) : (spectralRadius q : ℂ) ∈ l2Spectrum q :=
  mem_l2Spectrum_iff.mpr ⟨rfl, by simp [abs_of_nonneg (spectralRadius_nonneg q)]⟩

theorem neg_spectralRadius_mem_l2Spectrum (q : ℕ) : -(spectralRadius q : ℂ) ∈ l2Spectrum q :=
  mem_l2Spectrum_iff.mpr ⟨by simp, by simp [abs_of_nonneg (spectralRadius_nonneg q)]⟩

theorem l2Spectrum_nonempty (q : ℕ) : (l2Spectrum q).Nonempty := ⟨0, zero_mem_l2Spectrum q⟩

/-- The `ℓ²` spectrum `[-ρ, ρ]` is compact in `ℂ`. -/
theorem isCompact_l2Spectrum (q : ℕ) : IsCompact (l2Spectrum q) :=
  isCompact_Icc.image Complex.continuous_ofReal

/-- The `ℓ²` spectrum `[-ρ, ρ]` is closed in `ℂ`. -/
theorem isClosed_l2Spectrum (q : ℕ) : IsClosed (l2Spectrum q) :=
  (isCompact_l2Spectrum q).isClosed

/-- The complement of the `ℓ²` spectrum is open in `ℂ`. -/
theorem isOpen_compl_l2Spectrum (q : ℕ) : IsOpen (l2Spectrum q)ᶜ :=
  (isClosed_l2Spectrum q).isOpen_compl

/-- For `2 ≤ q`, `1` lies outside the `ℓ²` spectrum. -/
theorem one_notMem_l2Spectrum {q : ℕ} (hq : 2 ≤ q) : (1 : ℂ) ∉ l2Spectrum q := by
  rw [mem_l2Spectrum_iff]
  rintro ⟨_, hre⟩
  linarith [spectralRadius_lt_one hq, show (1 : ℝ) ≤ spectralRadius q by simpa using hre]

/-- The eigenvalue map `γ(z) = (q ^ z + q ^ (1 - z)) / (q + 1)` on `ℂ`. -/
noncomputable def eigenvalueMap (q : ℕ) (z : ℂ) : ℂ :=
  ((q : ℂ) ^ z + (q : ℂ) ^ (1 - z)) / (q + 1)

theorem eigenvalueMap_def (q : ℕ) (z : ℂ) :
    eigenvalueMap q z = ((q : ℂ) ^ z + (q : ℂ) ^ (1 - z)) / (q + 1) := rfl

/-- Reflection symmetry `γ(1 - z) = γ(z)` of the eigenvalue map. -/
theorem eigenvalueMap_one_sub (q : ℕ) (z : ℂ) :
    eigenvalueMap q (1 - z) = eigenvalueMap q z := by
  rw [eigenvalueMap_def, eigenvalueMap_def, sub_sub_cancel, add_comm]

private lemma quad_root_ne_zero {q : ℕ} (hq : 2 ≤ q) {w t : ℂ}
    (hroot : t ^ 2 - (q + 1 : ℂ) * w * t + q = 0) : t ≠ 0 := by
  intro ht
  rw [ht] at hroot
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  simp [hq0] at hroot

private lemma mem_l2Spectrum_iff_norm_eq_sqrt {q : ℕ} (hq : 2 ≤ q) {w t : ℂ}
    (hroot : t ^ 2 - (q + 1 : ℂ) * w * t + q = 0) :
    w ∈ l2Spectrum q ↔ ‖t‖ = Real.sqrt q := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1pos : (0 : ℝ) < (q : ℝ) + 1 := by linarith
  have hq1ne : ((q : ℂ) + 1) ≠ 0 := by exact_mod_cast hq1pos.ne'
  have ht0 : t ≠ 0 := quad_root_ne_zero hq hroot
  constructor
  · intro hw
    rcases mem_l2Spectrum_iff.mp hw with ⟨hwim, hwre⟩
    have hw_eq : w = (w.re : ℂ) := Complex.ext rfl (by simpa using hwim)
    have hprod_le : ((q + 1 : ℝ) * w.re) ^ 2 ≤ 4 * (q : ℝ) := by
      have h2 : |(q + 1 : ℝ) * w.re| ≤ 2 * Real.sqrt q := by
        rw [abs_mul, abs_of_pos hq1pos]
        exact (le_div_iff₀' hq1pos).mp (by simpa [spectralRadius_def] using hwre)
      have h4 : (2 * Real.sqrt q) ^ 2 = 4 * (q : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hqpos.le]; ring
      nlinarith [sq_abs ((q + 1 : ℝ) * w.re), abs_nonneg ((q + 1 : ℝ) * w.re),
        Real.sqrt_nonneg (q : ℝ)]
    set D : ℝ := 4 * (q : ℝ) - ((q + 1 : ℝ) * w.re) ^ 2
    set t₀ : ℂ := ⟨((q + 1 : ℝ) * w.re) / 2, Real.sqrt D / 2⟩
    have hnorm_t₀ : ‖t₀‖ = Real.sqrt q := by
      rw [Complex.norm_def]
      congr 1
      rw [Complex.normSq_apply]
      have hsqD : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt (sub_nonneg.mpr hprod_le)
      dsimp only [t₀]
      calc ((q + 1 : ℝ) * w.re) / 2 * (((q + 1 : ℝ) * w.re) / 2) +
            Real.sqrt D / 2 * (Real.sqrt D / 2)
          = (((q + 1 : ℝ) * w.re) ^ 2 + Real.sqrt D * Real.sqrt D) / 4 := by ring
        _ = (q : ℝ) := by rw [hsqD]; dsimp only [D]; ring
    have hsum : t₀ + starRingEnd ℂ t₀ = (q + 1 : ℂ) * w := by
      rw [hw_eq]; apply Complex.ext <;> simp [t₀]
    have hmul : t₀ * starRingEnd ℂ t₀ = (q : ℂ) := by
      rw [Complex.mul_conj]
      exact_mod_cast (by rw [← Complex.sq_norm, hnorm_t₀, Real.sq_sqrt hqpos.le] :
        Complex.normSq t₀ = q)
    have hfac : (t - t₀) * (t - starRingEnd ℂ t₀) = 0 := by
      linear_combination hroot - t * hsum + hmul
    rcases mul_eq_zero.mp hfac with h1 | h2
    · rw [sub_eq_zero.mp h1, hnorm_t₀]
    · rw [sub_eq_zero.mp h2, Complex.norm_conj, hnorm_t₀]
  · intro hnorm
    have hmul_conj : t * starRingEnd ℂ t = (q : ℂ) := by
      rw [Complex.mul_conj]
      exact_mod_cast (by rw [← Complex.sq_norm, hnorm, Real.sq_sqrt hqpos.le] :
        Complex.normSq t = q)
    have hadd : (q + 1 : ℂ) * w = t + starRingEnd ℂ t := by
      apply mul_right_cancel₀ ht0
      linear_combination -hroot - hmul_conj
    have hadd_re : t + starRingEnd ℂ t = ((2 * t.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [two_mul]
    have hw_eq : w = ((2 * t.re / ((q : ℝ) + 1) : ℝ) : ℂ) := by
      apply mul_left_cancel₀ hq1ne
      rw [hadd, hadd_re]; push_cast; field_simp [hq1pos.ne']
    rw [hw_eq, mem_l2Spectrum_iff]
    refine ⟨rfl, ?_⟩
    rw [Complex.ofReal_re, spectralRadius_def, abs_div, abs_of_pos hq1pos, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    gcongr
    exact hnorm ▸ Complex.abs_re_le_norm t

private lemma eigenvalueMap_quad_eq {q : ℕ} (hq : 2 ≤ q) (z : ℂ) :
    ((q : ℂ) ^ z) ^ 2 - (q + 1 : ℂ) * eigenvalueMap q z * (q : ℂ) ^ z + q = 0 := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hq1 : ((q : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : q + 1 ≠ 0)
  have hpow : (q : ℂ) ^ (1 - z) * (q : ℂ) ^ z = (q : ℂ) := by
    rw [← Complex.cpow_add _ _ hq0, sub_add_cancel, Complex.cpow_one]
  rw [eigenvalueMap_def]
  field_simp [hq1]
  linear_combination -hpow

/-- The eigenvalue map `γ : ℂ → ℂ` is surjective for `2 ≤ q`. -/
theorem eigenvalueMap_surjective {q : ℕ} (hq : 2 ≤ q) :
    Function.Surjective (eigenvalueMap q) := by
  intro w
  set s : ℂ := (((q + 1 : ℂ) * w) ^ 2 - 4 * (q : ℂ)) ^ ((2 : ℂ)⁻¹)
  set t : ℂ := ((q + 1 : ℂ) * w + s) / 2
  have hs : s ^ 2 = ((q + 1 : ℂ) * w) ^ 2 - 4 * (q : ℂ) :=
    Complex.cpow_nat_inv_pow _ (by norm_num : (2 : ℕ) ≠ 0)
  have hroot : t ^ 2 - (q + 1 : ℂ) * w * t + q = 0 := by dsimp only [t]; linear_combination hs / 4
  have ht0 : t ≠ 0 := quad_root_ne_zero hq hroot
  have hq_real : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hq1 : ((q : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : q + 1 ≠ 0)
  have hlogq : Complex.log (q : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity : (0 : ℝ) ≤ q)]
    exact_mod_cast (Real.log_pos hq_real).ne'
  set z : ℂ := Complex.log t / Complex.log (q : ℂ)
  refine ⟨z, ?_⟩
  have hqz : (q : ℂ) ^ z = t := by
    rw [Complex.cpow_def_of_ne_zero hq0, mul_div_cancel₀ _ hlogq, Complex.exp_log ht0]
  have hq1z : (q : ℂ) ^ (1 - z) = (q : ℂ) / t := by
    apply mul_right_cancel₀ ht0
    rw [div_mul_cancel₀ _ ht0, ← hqz, ← Complex.cpow_add _ _ hq0, sub_add_cancel, Complex.cpow_one]
  rw [eigenvalueMap_def, hqz, hq1z]
  field_simp [hq1, ht0]
  linear_combination hroot

/-- For `2 ≤ q`, `eigenvalueMap q z` lies in the `ℓ²` spectrum if and only if `z.re = 1 / 2`. -/
theorem eigenvalueMap_mem_l2Spectrum_iff {q : ℕ} (hq : 2 ≤ q) (z : ℂ) :
    eigenvalueMap q z ∈ l2Spectrum q ↔ z.re = 1 / 2 := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  rw [mem_l2Spectrum_iff_norm_eq_sqrt hq (eigenvalueMap_quad_eq hq z)]
  have hnorm : ‖(q : ℂ) ^ z‖ = (q : ℝ) ^ z.re := by
    simpa only [Complex.ofReal_natCast] using Complex.norm_cpow_eq_rpow_re_of_pos hqpos z
  rw [hnorm, Real.sqrt_eq_rpow]
  exact Real.rpow_right_inj hqpos hq1.ne'

/-- On the half-plane `1 / 2 ≤ z.re`, `eigenvalueMap q z` lies outside the `ℓ²` spectrum if and
only if `1 / 2 < z.re`. -/
theorem eigenvalueMap_notMem_l2Spectrum_iff_of_le {q : ℕ} (hq : 2 ≤ q) {z : ℂ}
    (hz : 1 / 2 ≤ z.re) :
    eigenvalueMap q z ∉ l2Spectrum q ↔ 1 / 2 < z.re := by
  rw [eigenvalueMap_mem_l2Spectrum_iff hq z]
  exact ⟨fun hne ↦ lt_of_le_of_ne hz (Ne.symm hne), ne_of_gt⟩

/-- Every `λ ∉ l2Spectrum q` has a preimage `z` under `eigenvalueMap q` with `1 / 2 < z.re`. -/
theorem exists_eigenvalueMap_eq_of_notMem_l2Spectrum {q : ℕ} (hq : 2 ≤ q) {lam : ℂ}
    (hlam : lam ∉ l2Spectrum q) :
    ∃ z : ℂ, 1 / 2 < z.re ∧ eigenvalueMap q z = lam := by
  obtain ⟨z₀, hz₀⟩ := eigenvalueMap_surjective hq lam
  have hne : z₀.re ≠ 1 / 2 := fun h ↦
    hlam (hz₀ ▸ (eigenvalueMap_mem_l2Spectrum_iff hq z₀).mpr h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨1 - z₀, by simp only [Complex.sub_re, Complex.one_re]; linarith,
      by rw [eigenvalueMap_one_sub, hz₀]⟩
  · exact ⟨z₀, hgt, hz₀⟩

/-! ### Canonical outer root and logarithmic derivative -/

/-- The canonical outer root `ζ(w)` of `t² - (q + 1) w t + q = 0`, chosen so that
`Real.sqrt q < ‖outerRoot q w‖` whenever `2 ≤ q` and `w ∉ l2Spectrum q`. -/
noncomputable def outerRoot (q : ℕ) (w : ℂ) : ℂ :=
  let s := (((q + 1 : ℂ) * w) ^ 2 - 4 * (q : ℂ)) ^ ((2 : ℂ)⁻¹)
  let t₁ := ((q + 1 : ℂ) * w + s) / 2
  let t₂ := ((q + 1 : ℂ) * w - s) / 2
  if Real.sqrt q < ‖t₁‖ then t₁ else t₂

theorem outerRoot_def (q : ℕ) (w : ℂ) :
    outerRoot q w =
      let s := (((q + 1 : ℂ) * w) ^ 2 - 4 * (q : ℂ)) ^ ((2 : ℂ)⁻¹)
      let t₁ := ((q + 1 : ℂ) * w + s) / 2
      let t₂ := ((q + 1 : ℂ) * w - s) / 2
      if Real.sqrt q < ‖t₁‖ then t₁ else t₂ := rfl

/-- `outerRoot q w` satisfies `t² - (q + 1) w t + q = 0` for all `w : ℂ`. -/
theorem outerRoot_sq_sub (q : ℕ) (w : ℂ) :
    outerRoot q w ^ 2 - (q + 1 : ℂ) * w * outerRoot q w + q = 0 := by
  rw [outerRoot_def]
  set s : ℂ := (((q + 1 : ℂ) * w) ^ 2 - 4 * (q : ℂ)) ^ ((2 : ℂ)⁻¹)
  have hs : s ^ 2 = ((q + 1 : ℂ) * w) ^ 2 - 4 * (q : ℂ) :=
    Complex.cpow_nat_inv_pow _ (by norm_num : (2 : ℕ) ≠ 0)
  dsimp only; split_ifs <;> linear_combination hs / 4

/-- Outside the `ℓ²` spectrum, the outer root satisfies `√q < ‖outerRoot q w‖`. -/
theorem sqrt_lt_norm_outerRoot {q : ℕ} (hq : 2 ≤ q) {w : ℂ} (hw : w ∉ l2Spectrum q) :
    Real.sqrt q < ‖outerRoot q w‖ := by
  rw [outerRoot_def]
  set s : ℂ := (((q + 1 : ℂ) * w) ^ 2 - 4 * (q : ℂ)) ^ ((2 : ℂ)⁻¹)
  set t₁ : ℂ := ((q + 1 : ℂ) * w + s) / 2
  set t₂ : ℂ := ((q + 1 : ℂ) * w - s) / 2
  have hs : s ^ 2 = ((q + 1 : ℂ) * w) ^ 2 - 4 * (q : ℂ) :=
    Complex.cpow_nat_inv_pow _ (by norm_num : (2 : ℕ) ≠ 0)
  have hroot₁ : t₁ ^ 2 - (q + 1 : ℂ) * w * t₁ + q = 0 := by
    dsimp only [t₁]; linear_combination hs / 4
  have hprod : t₁ * t₂ = (q : ℂ) := by dsimp only [t₁, t₂]; linear_combination -hs / 4
  dsimp only
  split_ifs with h1
  · exact h1
  · have hne : ‖t₁‖ ≠ Real.sqrt q := fun h ↦
      hw ((mem_l2Spectrum_iff_norm_eq_sqrt hq hroot₁).mpr h)
    have hlt : ‖t₁‖ < Real.sqrt q := lt_of_le_of_ne (not_lt.mp h1) hne
    have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hmul_norm : ‖t₁‖ * ‖t₂‖ = (q : ℝ) := by
      simpa [norm_mul, Complex.norm_natCast] using congrArg norm hprod
    have hsq : Real.sqrt q * Real.sqrt q = (q : ℝ) := Real.mul_self_sqrt hqpos.le
    have ht₁pos : 0 < ‖t₁‖ := norm_pos_iff.mpr (quad_root_ne_zero hq hroot₁)
    nlinarith [Real.sqrt_pos.mpr hqpos]

/-- Outside the `ℓ²` spectrum, `1 < ‖outerRoot q w‖` for `2 ≤ q`. -/
theorem one_lt_norm_outerRoot {q : ℕ} (hq : 2 ≤ q) {w : ℂ} (hw : w ∉ l2Spectrum q) :
    1 < ‖outerRoot q w‖ := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have h1 : (1 : ℝ) < Real.sqrt q := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one hq1
  exact h1.trans (sqrt_lt_norm_outerRoot hq hw)

/-- For `2 ≤ q`, `outerRoot q w ≠ 0` for every `w : ℂ`. -/
theorem outerRoot_ne_zero {q : ℕ} (hq : 2 ≤ q) (w : ℂ) : outerRoot q w ≠ 0 :=
  quad_root_ne_zero hq (outerRoot_sq_sub q w)

/-- Outside the `ℓ²` spectrum, `(outerRoot q w) ^ 2 ≠ q`. -/
theorem outerRoot_sq_ne_q {q : ℕ} (hq : 2 ≤ q) {w : ℂ} (hw : w ∉ l2Spectrum q) :
    outerRoot q w ^ 2 ≠ q := by
  intro h
  have hnorm : ‖outerRoot q w‖ ^ 2 = (q : ℝ) := by
    rw [← norm_pow, h, Complex.norm_natCast]
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  nlinarith [sqrt_lt_norm_outerRoot hq hw, Real.sq_sqrt hqpos.le, Real.sqrt_nonneg (q : ℝ)]

/-- Outside the `ℓ²` spectrum, `(outerRoot q w) ^ 2 ≠ 1`. -/
theorem outerRoot_sq_ne_one {q : ℕ} (hq : 2 ≤ q) {w : ℂ} (hw : w ∉ l2Spectrum q) :
    outerRoot q w ^ 2 ≠ 1 := by
  intro h
  have hnorm : ‖outerRoot q w‖ ^ 2 = 1 := by rw [← norm_pow, h, norm_one]
  nlinarith [one_lt_norm_outerRoot hq hw]

/-- Uniqueness of the outer root: any root `t` of `t² - (q + 1) w t + q = 0` with `√q < ‖t‖`
equals `outerRoot q w`. -/
theorem outerRoot_unique {q : ℕ} (hq : 2 ≤ q) {w t : ℂ}
    (hroot : t ^ 2 - (q + 1 : ℂ) * w * t + q = 0) (hnorm : Real.sqrt q < ‖t‖) :
    t = outerRoot q w := by
  have hw : w ∉ l2Spectrum q := fun h ↦
    hnorm.ne' ((mem_l2Spectrum_iff_norm_eq_sqrt hq hroot).mp h)
  set ζ := outerRoot q w
  have hsub : (t - ζ) * (t + ζ - (q + 1 : ℂ) * w) = 0 := by
    linear_combination hroot - outerRoot_sq_sub q w
  rcases mul_eq_zero.mp hsub with h1 | h2
  · exact sub_eq_zero.mp h1
  · exfalso
    have hprod : t * ζ = (q : ℂ) := by
      linear_combination -hroot + t * (sub_eq_zero.mp h2)
    have hmul : ‖t‖ * ‖ζ‖ = (q : ℝ) := by
      simpa [norm_mul, Complex.norm_natCast] using congrArg norm hprod
    have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    nlinarith [sqrt_lt_norm_outerRoot hq hw, Real.sq_sqrt hqpos.le, Real.sqrt_nonneg (q : ℝ)]

/-- Inversion identity `(ζ(w) + q / ζ(w)) / (q + 1) = w` for `2 ≤ q`. -/
theorem outerRoot_add_div {q : ℕ} (hq : 2 ≤ q) (w : ℂ) :
    (outerRoot q w + (q : ℂ) / outerRoot q w) / (q + 1) = w := by
  have hζ : outerRoot q w ≠ 0 := outerRoot_ne_zero hq w
  have hq1 : ((q : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : q + 1 ≠ 0)
  field_simp [hζ, hq1]
  linear_combination outerRoot_sq_sub q w

/-- If `1 / 2 < z.re` and `eigenvalueMap q z = w`, then `outerRoot q w = (q : ℂ) ^ z`. -/
theorem outerRoot_eq_cpow {q : ℕ} (hq : 2 ≤ q) {z w : ℂ} (hz : 1 / 2 < z.re)
    (hw : eigenvalueMap q z = w) :
    outerRoot q w = (q : ℂ) ^ z := by
  symm
  apply outerRoot_unique hq (hw ▸ eigenvalueMap_quad_eq hq z)
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hnorm : ‖(q : ℂ) ^ z‖ = (q : ℝ) ^ z.re := by
    simpa only [Complex.ofReal_natCast] using Complex.norm_cpow_eq_rpow_re_of_pos hqpos z
  rw [hnorm, Real.sqrt_eq_rpow]
  exact Real.rpow_lt_rpow_of_exponent_lt hq1 hz

/-- If `1 / 2 < z.re` and `eigenvalueMap q z = w`, then `‖outerRoot q w‖ = (q : ℝ) ^ z.re`. -/
theorem norm_outerRoot_eq_rpow {q : ℕ} (hq : 2 ≤ q) {z w : ℂ} (hz : 1 / 2 < z.re)
    (hw : eigenvalueMap q z = w) :
    ‖outerRoot q w‖ = (q : ℝ) ^ z.re := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  rw [outerRoot_eq_cpow hq hz hw]
  simpa only [Complex.ofReal_natCast] using Complex.norm_cpow_eq_rpow_re_of_pos hqpos z

/-- At `w = 1`, the outer root equals `q` (for `2 ≤ q`). -/
theorem outerRoot_one {q : ℕ} (hq : 2 ≤ q) : outerRoot q 1 = (q : ℂ) := by
  symm
  refine outerRoot_unique hq (by ring) ?_
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  rw [Complex.norm_natCast]
  nlinarith [Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ q),
    Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < q)]

/-- Global linear growth bound `‖outerRoot q w‖ ≤ (q + 1) * ‖w‖ + q` outside the `ℓ²` spectrum. -/
theorem norm_outerRoot_le {q : ℕ} (hq : 2 ≤ q) {w : ℂ} (hw : w ∉ l2Spectrum q) :
    ‖outerRoot q w‖ ≤ (q + 1 : ℝ) * ‖w‖ + q := by
  have h1 : 1 < ‖outerRoot q w‖ := one_lt_norm_outerRoot hq hw
  have hsq : outerRoot q w ^ 2 = (q + 1 : ℂ) * w * outerRoot q w - (q : ℂ) := by
    linear_combination outerRoot_sq_sub q w
  have hq1norm : ‖((q : ℂ) + 1)‖ = (q : ℝ) + 1 := by
    rw [show ((q : ℂ) + 1) = (((q : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (by positivity)]
  have hnorm_sq : ‖outerRoot q w‖ ^ 2 ≤ ((q + 1 : ℝ) * ‖w‖) * ‖outerRoot q w‖ + q := by
    calc ‖outerRoot q w‖ ^ 2 = ‖outerRoot q w ^ 2‖ := (norm_pow _ 2).symm
      _ = ‖(q + 1 : ℂ) * w * outerRoot q w - (q : ℂ)‖ := by rw [hsq]
      _ ≤ ‖(q + 1 : ℂ) * w * outerRoot q w‖ + ‖(q : ℂ)‖ := norm_sub_le _ _
      _ = ((q + 1 : ℝ) * ‖w‖) * ‖outerRoot q w‖ + q := by
          simp only [norm_mul, hq1norm, Complex.norm_natCast]
  nlinarith

private lemma outerRoot_sub_div_ne_zero {q : ℕ} (hq : 2 ≤ q) {w : ℂ} (hw : w ∉ l2Spectrum q) :
    outerRoot q w - (q : ℂ) / outerRoot q w ≠ 0 := by
  intro h
  apply outerRoot_sq_ne_q hq hw
  have h1 := congrArg (· * outerRoot q w) (sub_eq_zero.mp h)
  simpa [sq, div_mul_cancel₀ _ (outerRoot_ne_zero hq w)] using h1

/-- `outerRoot q` has explicit complex derivative `(q + 1) ζ(λ) / (ζ(λ) - q / ζ(λ))` at every
`λ ∉ l2Spectrum q`. -/
theorem hasDerivAt_outerRoot {q : ℕ} (hq : 2 ≤ q) {lam : ℂ} (hlam : lam ∉ l2Spectrum q) :
    HasDerivAt (outerRoot q)
      ((q + 1 : ℂ) * outerRoot q lam / (outerRoot q lam - (q : ℂ) / outerRoot q lam)) lam := by
  set ζ := outerRoot q lam
  have hζ0 : ζ ≠ 0 := outerRoot_ne_zero hq lam
  have hq1 : ((q : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : q + 1 ≠ 0)
  have hden0 : ζ - (q : ℂ) / ζ ≠ 0 := outerRoot_sub_div_ne_zero hq hlam
  let F : ℂ → ℂ := fun t ↦ (t + (q : ℂ) / t) / (q + 1)
  let F' : ℂ := (1 - (q : ℂ) / ζ ^ 2) / (q + 1)
  have hF_deriv : HasStrictDerivAt F F' ζ := by
    have hinv : HasStrictDerivAt (fun t : ℂ ↦ (q : ℂ) / t) (-(q : ℂ) / ζ ^ 2) ζ := by
      simpa only [div_eq_mul_inv, mul_neg, neg_mul] using
        (hasStrictDerivAt_inv hζ0).const_mul (q : ℂ)
    have hadd : HasStrictDerivAt (fun t : ℂ ↦ t + (q : ℂ) / t) (1 + -(q : ℂ) / ζ ^ 2) ζ :=
      (hasStrictDerivAt_id ζ).fun_add hinv
    simpa only [F, F', sub_eq_add_neg, neg_div] using hadd.div_const ((q : ℂ) + 1)
  have hF'_ne : F' ≠ 0 := by
    refine div_ne_zero (fun h ↦ outerRoot_sq_ne_q hq hlam ?_) hq1
    have h1 := congrArg (· * ζ ^ 2) (sub_eq_zero.mp h)
    simpa [div_mul_cancel₀ _ (pow_ne_zero 2 hζ0)] using h1
  have hFζ : F ζ = lam := outerRoot_add_div hq lam
  let g : ℂ → ℂ := hF_deriv.localInverse F F' ζ hF'_ne
  have hg_deriv : HasStrictDerivAt g F'⁻¹ lam := hFζ ▸ hF_deriv.to_localInverse hF'_ne
  have hg_lam : g lam = ζ := by
    simpa only [hFζ] using (hF_deriv.hasStrictFDerivAt_equiv hF'_ne).localInverse_apply_image
  have hg_right : ∀ᶠ w in 𝓝 lam, F (g w) = w := hFζ ▸ hF_deriv.eventually_right_inverse hF'_ne
  have hg_norm : ∀ᶠ w in 𝓝 lam, Real.sqrt q < ‖g w‖ := by
    have hlt : Real.sqrt q < ‖g lam‖ := hg_lam ▸ sqrt_lt_norm_outerRoot hq hlam
    exact (continuous_norm.continuousAt.comp hg_deriv.hasDerivAt.continuousAt).eventually
      (isOpen_Ioi.mem_nhds hlt)
  have heq : outerRoot q =ᶠ[𝓝 lam] g := by
    filter_upwards [hg_right, hg_norm] with w hFw hgw
    have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hgw0 : g w ≠ 0 := norm_pos_iff.mp ((Real.sqrt_pos.mpr hqpos).trans hgw)
    have hroot : g w ^ 2 - (q + 1 : ℂ) * w * g w + q = 0 := by
      have hFw' : (g w + (q : ℂ) / g w) / (q + 1) = w := hFw
      field_simp [hgw0, hq1] at hFw'
      linear_combination hFw'
    exact (outerRoot_unique hq hroot hgw).symm
  have hderiv_eq : F'⁻¹ = (q + 1 : ℂ) * ζ / (ζ - (q : ℂ) / ζ) := by
    dsimp only [F']; field_simp [hζ0, hq1, hden0]
  rw [← hderiv_eq]
  exact (hg_deriv.congr_of_eventuallyEq heq.symm).hasDerivAt

/-- Formula for `deriv (outerRoot q) lam` outside the `ℓ²` spectrum. -/
theorem deriv_outerRoot {q : ℕ} (hq : 2 ≤ q) {lam : ℂ} (hlam : lam ∉ l2Spectrum q) :
    deriv (outerRoot q) lam =
      (q + 1 : ℂ) * outerRoot q lam / (outerRoot q lam - (q : ℂ) / outerRoot q lam) :=
  (hasDerivAt_outerRoot hq hlam).deriv

/-- `outerRoot q` is complex differentiable on the complement of `l2Spectrum q`. -/
theorem differentiableOn_outerRoot {q : ℕ} (hq : 2 ≤ q) :
    DifferentiableOn ℂ (outerRoot q) (l2Spectrum q)ᶜ :=
  fun _ hlam ↦ (hasDerivAt_outerRoot hq hlam).differentiableAt.differentiableWithinAt

/-- `outerRoot q` is complex analytic at every point outside `l2Spectrum q`. -/
theorem analyticAt_outerRoot {q : ℕ} (hq : 2 ≤ q) {lam : ℂ} (hlam : lam ∉ l2Spectrum q) :
    AnalyticAt ℂ (outerRoot q) lam :=
  (differentiableOn_outerRoot hq).analyticAt ((isOpen_compl_l2Spectrum q).mem_nhds hlam)

/-- The logarithmic derivative `ζ'(w) / ζ(w) = (q + 1) / (ζ(w) - q / ζ(w))` of the outer root. -/
noncomputable def logDerivOuterRoot (q : ℕ) (w : ℂ) : ℂ :=
  (q + 1 : ℂ) / (outerRoot q w - (q : ℂ) / outerRoot q w)

theorem logDerivOuterRoot_def (q : ℕ) (w : ℂ) :
    logDerivOuterRoot q w = (q + 1 : ℂ) / (outerRoot q w - (q : ℂ) / outerRoot q w) := rfl

/-- Outside the `ℓ²` spectrum, `logDerivOuterRoot q w` is nonzero. -/
theorem logDerivOuterRoot_ne_zero {q : ℕ} (hq : 2 ≤ q) {w : ℂ} (hw : w ∉ l2Spectrum q) :
    logDerivOuterRoot q w ≠ 0 :=
  div_ne_zero (by exact_mod_cast (by omega : q + 1 ≠ 0)) (outerRoot_sub_div_ne_zero hq hw)

/-- `deriv (outerRoot q) lam = outerRoot q lam * logDerivOuterRoot q lam` outside the spectrum. -/
theorem deriv_outerRoot_eq_mul_logDeriv {q : ℕ} (hq : 2 ≤ q) {lam : ℂ}
    (hlam : lam ∉ l2Spectrum q) :
    deriv (outerRoot q) lam = outerRoot q lam * logDerivOuterRoot q lam := by
  rw [deriv_outerRoot hq hlam, logDerivOuterRoot_def]; ring

/-- `logDerivOuterRoot q` is complex analytic at every point outside `l2Spectrum q`. -/
theorem analyticAt_logDerivOuterRoot {q : ℕ} (hq : 2 ≤ q) {lam : ℂ}
    (hlam : lam ∉ l2Spectrum q) :
    AnalyticAt ℂ (logDerivOuterRoot q) lam := by
  have hζ := analyticAt_outerRoot hq hlam
  have hden : AnalyticAt ℂ (fun w ↦ outerRoot q w - (q : ℂ) / outerRoot q w) lam :=
    hζ.sub (analyticAt_const.div hζ (outerRoot_ne_zero hq lam))
  exact analyticAt_const.div hden (outerRoot_sub_div_ne_zero hq hlam)

/-- Explicit derivative identity `(logDerivOuterRoot q)'(λ) = -λ * (logDerivOuterRoot q λ) ^ 3`. -/
theorem deriv_logDerivOuterRoot {q : ℕ} (hq : 2 ≤ q) {lam : ℂ} (hlam : lam ∉ l2Spectrum q) :
    deriv (logDerivOuterRoot q) lam = -lam * logDerivOuterRoot q lam ^ 3 := by
  have hq1 : ((q : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : q + 1 ≠ 0)
  have hrel : ∀ w ∉ l2Spectrum q,
      logDerivOuterRoot q w ^ 2 * ((q + 1 : ℂ) ^ 2 * w ^ 2 - 4 * (q : ℂ)) = (q + 1 : ℂ) ^ 2 := by
    intro w hw
    have hζ0 : outerRoot q w ≠ 0 := outerRoot_ne_zero hq w
    have hden0 : outerRoot q w - (q : ℂ) / outerRoot q w ≠ 0 := outerRoot_sub_div_ne_zero hq hw
    have hsq : (outerRoot q w - (q : ℂ) / outerRoot q w) ^ 2 =
        (q + 1 : ℂ) ^ 2 * w ^ 2 - 4 * (q : ℂ) := by
      have hadd := outerRoot_add_div hq w
      field_simp [hζ0, hq1] at hadd ⊢
      linear_combination (outerRoot q w ^ 2 + (q : ℂ) + (q + 1 : ℂ) * w * outerRoot q w) * hadd
    rw [logDerivOuterRoot_def, div_pow, ← hsq, div_mul_cancel₀ _ (pow_ne_zero 2 hden0)]
  have hL_diff : DifferentiableAt ℂ (logDerivOuterRoot q) lam :=
    (analyticAt_logDerivOuterRoot hq hlam).differentiableAt
  have hd_prod : HasDerivAt
      (fun w ↦ logDerivOuterRoot q w ^ 2 * ((q + 1 : ℂ) ^ 2 * w ^ 2 - 4 * (q : ℂ)))
      (2 * logDerivOuterRoot q lam ^ (2 - 1) * deriv (logDerivOuterRoot q) lam *
        ((q + 1 : ℂ) ^ 2 * lam ^ 2 - 4 * (q : ℂ)) +
        logDerivOuterRoot q lam ^ 2 * ((q + 1 : ℂ) ^ 2 * (2 * lam))) lam := by
    have h1 := hL_diff.hasDerivAt.fun_pow 2
    have h2 : HasDerivAt (fun w : ℂ ↦ (q + 1 : ℂ) ^ 2 * w ^ 2 - 4 * (q : ℂ))
        ((q + 1 : ℂ) ^ 2 * (2 * lam)) lam := by
      simpa using ((hasDerivAt_pow 2 lam).const_mul ((q + 1 : ℂ) ^ 2)).sub_const (4 * (q : ℂ))
    simpa using h1.fun_mul h2
  have hev : (fun w ↦ logDerivOuterRoot q w ^ 2 * ((q + 1 : ℂ) ^ 2 * w ^ 2 - 4 * (q : ℂ)))
      =ᶠ[𝓝 lam] fun _ ↦ (q + 1 : ℂ) ^ 2 := by
    filter_upwards [(isOpen_compl_l2Spectrum q).mem_nhds hlam] with w hw
    exact hrel w hw
  have h0 : 2 * logDerivOuterRoot q lam * deriv (logDerivOuterRoot q) lam *
      ((q + 1 : ℂ) ^ 2 * lam ^ 2 - 4 * (q : ℂ)) +
      logDerivOuterRoot q lam ^ 2 * ((q + 1 : ℂ) ^ 2 * (2 * lam)) = 0 := by
    simpa using (hd_prod.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const lam _)
  have hL0 : logDerivOuterRoot q lam ≠ 0 := logDerivOuterRoot_ne_zero hq hlam
  have hdisc : (q + 1 : ℂ) ^ 2 * lam ^ 2 - 4 * (q : ℂ) =
      (q + 1 : ℂ) ^ 2 / logDerivOuterRoot q lam ^ 2 :=
    eq_div_of_mul_eq (pow_ne_zero 2 hL0) (by rw [mul_comm]; exact hrel lam hlam)
  rw [hdisc] at h0
  have hfac : 2 * (q + 1 : ℂ) ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hq1)
  field_simp [hL0] at h0
  apply mul_left_cancel₀ hfac
  linear_combination h0

/-! ### Iterated derivatives `kernelDerivPow` and upper-triangular coefficients `kernelCoeff` -/

/-- The `r`-th `λ`-derivative of `z ↦ (outerRoot q z) ^ h` at `w`. -/
noncomputable def kernelDerivPow (q r : ℕ) (h : ℤ) (w : ℂ) : ℂ :=
  iteratedDeriv r (fun z ↦ outerRoot q z ^ h) w

theorem kernelDerivPow_def (q r : ℕ) (h : ℤ) (w : ℂ) :
    kernelDerivPow q r h w = iteratedDeriv r (fun z ↦ outerRoot q z ^ h) w := rfl

@[simp, grind =]
theorem kernelDerivPow_zero_order (q : ℕ) (h : ℤ) (w : ℂ) :
    kernelDerivPow q 0 h w = outerRoot q w ^ h := by
  rw [kernelDerivPow_def, iteratedDeriv_zero]

@[simp, grind =]
theorem kernelDerivPow_zero_hor (q r : ℕ) (w : ℂ) :
    kernelDerivPow q r 0 w = if r = 0 then 1 else 0 := by
  rw [kernelDerivPow_def]
  have hfun : (fun z ↦ outerRoot q z ^ (0 : ℤ)) = fun _ ↦ (1 : ℂ) := funext fun _ ↦ zpow_zero _
  rw [hfun]
  cases r with
  | zero => simp
  | succ n =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, iteratedDeriv_succ']
    have h0 : deriv (fun _ : ℂ ↦ (1 : ℂ)) = fun _ ↦ (0 : ℂ) := funext fun _ ↦ deriv_const _ _
    rw [h0]
    induction n generalizing w with
    | zero => simp
    | succ m ih =>
      rw [iteratedDeriv_succ']
      have hz : deriv (fun _ : ℂ ↦ (0 : ℂ)) = fun _ ↦ (0 : ℂ) := funext fun _ ↦ deriv_const _ _
      rw [hz]
      exact ih w

/-- For every `h : ℤ`, `z ↦ (outerRoot q z) ^ h` is analytic outside `l2Spectrum q`. -/
theorem analyticAt_outerRoot_zpow {q : ℕ} (hq : 2 ≤ q) {lam : ℂ} (hlam : lam ∉ l2Spectrum q)
    (h : ℤ) :
    AnalyticAt ℂ (fun z ↦ outerRoot q z ^ h) lam := by
  have hζ := analyticAt_outerRoot hq hlam
  have hζ0 := outerRoot_ne_zero hq lam
  cases h with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hζ.fun_pow n
  | negSucc n =>
    simpa only [zpow_negSucc] using (hζ.fun_pow (n + 1)).fun_inv (pow_ne_zero (n + 1) hζ0)

private lemma analyticOnNhd_iteratedDeriv {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) (n : ℕ) :
    AnalyticOnNhd ℂ (iteratedDeriv n f) U := by
  induction n with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ k ih => simpa [iteratedDeriv_succ] using ih.deriv_of_isOpen hU

private lemma iteratedDeriv_id_mul_of_analyticOnNhd {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) :
    ∀ r : ℕ, ∀ z ∈ U,
      iteratedDeriv (r + 1) (fun w ↦ w * f w) z =
        z * iteratedDeriv (r + 1) f z + (r + 1 : ℂ) * iteratedDeriv r f z := by
  intro r
  induction r with
  | zero =>
    intro z hz
    rw [iteratedDeriv_one, iteratedDeriv_one, iteratedDeriv_zero]
    have h := (hasDerivAt_id z).fun_mul (hf z hz).differentiableAt.hasDerivAt
    simpa [add_comm] using h.deriv
  | succ r ih =>
    intro z hz
    have heq : iteratedDeriv (r + 1) (fun w ↦ w * f w) =ᶠ[𝓝 z]
        fun w ↦ w * iteratedDeriv (r + 1) f w + (r + 1 : ℂ) * iteratedDeriv r f w := by
      filter_upwards [hU.mem_nhds hz] with w hw using ih w hw
    rw [iteratedDeriv_succ, heq.deriv_eq]
    have hd1 : HasDerivAt (fun w ↦ w * iteratedDeriv (r + 1) f w)
        (1 * iteratedDeriv (r + 1) f z + z * deriv (iteratedDeriv (r + 1) f) z) z :=
      (hasDerivAt_id z).fun_mul
        (analyticOnNhd_iteratedDeriv hU hf (r + 1) z hz).differentiableAt.hasDerivAt
    have hd0 := (analyticOnNhd_iteratedDeriv hU hf r z hz).differentiableAt.hasDerivAt.const_mul
      (r + 1 : ℂ)
    rw [(hd1.fun_add hd0).deriv, ← iteratedDeriv_succ, ← iteratedDeriv_succ]
    push_cast
    ring

private lemma iteratedDeriv_add_const_mul_div {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) (c d : ℂ) (n : ℕ) :
    ∀ z ∈ U,
      iteratedDeriv n (fun w ↦ (f w + c * g w) / d) z =
        (iteratedDeriv n f z + c * iteratedDeriv n g z) / d := by
  induction n with
  | zero => intro z _; simp [iteratedDeriv_zero]
  | succ k ih =>
    intro z hz
    have heq : iteratedDeriv k (fun w ↦ (f w + c * g w) / d) =ᶠ[𝓝 z]
        fun w ↦ (iteratedDeriv k f w + c * iteratedDeriv k g w) / d := by
      filter_upwards [hU.mem_nhds hz] with w hw using ih w hw
    rw [iteratedDeriv_succ, heq.deriv_eq]
    have hfk := (analyticOnNhd_iteratedDeriv hU hf k z hz).differentiableAt.hasDerivAt
    have hgk := (analyticOnNhd_iteratedDeriv hU hg k z hz).differentiableAt.hasDerivAt
    rw [((hfk.fun_add (hgk.const_mul c)).div_const d).deriv,
      ← iteratedDeriv_succ, ← iteratedDeriv_succ]

/-- Repaired Leibniz recurrence for `kernelDerivPow`: differentiating the eigenvalue identity
`(ζ^{h+1} + q ζ^{h-1}) / (q + 1) = λ ζ^h` `r + 1` times yields `+(r + 1) K^{(r)}` (with no
alternating `(-1)^{r+1}` sign). -/
theorem kernelDerivPow_step {q : ℕ} (hq : 2 ≤ q) {lam : ℂ} (hlam : lam ∉ l2Spectrum q)
    (r : ℕ) (h : ℤ) :
    (kernelDerivPow q (r + 1) (h + 1) lam + (q : ℂ) * kernelDerivPow q (r + 1) (h - 1) lam) /
        (q + 1) - lam * kernelDerivPow q (r + 1) h lam =
      (r + 1 : ℂ) * kernelDerivPow q r h lam := by
  have hU : IsOpen (l2Spectrum q)ᶜ := isOpen_compl_l2Spectrum q
  have hfa : ∀ m : ℤ, AnalyticOnNhd ℂ (fun w ↦ outerRoot q w ^ m) (l2Spectrum q)ᶜ :=
    fun m _ hw ↦ analyticAt_outerRoot_zpow hq hw m
  have heq : (fun w ↦ (outerRoot q w ^ (h + 1) + (q : ℂ) * outerRoot q w ^ (h - 1)) / (q + 1))
      =ᶠ[𝓝 lam] (fun w ↦ w * outerRoot q w ^ h) := by
    filter_upwards [hU.mem_nhds hlam] with w _
    have hζ0 : outerRoot q w ≠ 0 := outerRoot_ne_zero hq w
    rw [zpow_add₀ hζ0, zpow_sub₀ hζ0, zpow_one]
    calc (outerRoot q w ^ h * outerRoot q w + (q : ℂ) * (outerRoot q w ^ h / outerRoot q w)) /
          (q + 1)
        = (outerRoot q w + (q : ℂ) / outerRoot q w) / (q + 1) * outerRoot q w ^ h := by ring
      _ = w * outerRoot q w ^ h := by rw [outerRoot_add_div hq w]
  have hiter := heq.iteratedDeriv_eq (r + 1)
  rw [iteratedDeriv_add_const_mul_div hU (hfa (h + 1)) (hfa (h - 1)) (q : ℂ) ((q : ℂ) + 1)
      (r + 1) lam hlam,
    iteratedDeriv_id_mul_of_analyticOnNhd hU (hfa h) r lam hlam] at hiter
  simp only [kernelDerivPow_def]
  linear_combination hiter

/-- Counterexample refuting the alternating sign `(-1)^r` at `r = 1, h = 0`: the LHS evaluates to
`+1`, whereas `(-1)^1 * 1 * K^{(0)}(0) = -1`. -/
theorem kernelDerivPow_step_ne_alternating_sign {q : ℕ} (hq : 2 ≤ q) {lam : ℂ}
    (hlam : lam ∉ l2Spectrum q) :
    (kernelDerivPow q 1 1 lam + (q : ℂ) * kernelDerivPow q 1 (-1) lam) / (q + 1) -
        lam * kernelDerivPow q 1 0 lam ≠
      (-1 : ℂ) ^ 1 * 1 * kernelDerivPow q 0 0 lam := by
  have h := kernelDerivPow_step hq hlam 0 0
  simp only [zero_add, zero_sub, Nat.cast_zero, one_mul] at h
  rw [h]
  simp only [kernelDerivPow_zero_hor, ↓reduceIte]
  norm_num

/-- Upper-triangular expansion coefficients `a_{k,r}(w)` satisfying
`kernelDerivPow q r h w = outerRoot q w ^ h * ∑ k ∈ Icc 1 r, h ^ k * kernelCoeff q k r w`. -/
noncomputable def kernelCoeff (q : ℕ) : ℕ → ℕ → ℂ → ℂ
  | k, 0, _ => if k = 0 then 1 else 0
  | k, r + 1, w =>
    (if k = 0 then 0 else logDerivOuterRoot q w * kernelCoeff q (k - 1) r w) +
      deriv (kernelCoeff q k r) w

@[simp, grind =]
theorem kernelCoeff_zero_right (q k : ℕ) (w : ℂ) :
    kernelCoeff q k 0 w = if k = 0 then 1 else 0 := rfl

theorem kernelCoeff_succ_right (q k r : ℕ) (w : ℂ) :
    kernelCoeff q k (r + 1) w =
      (if k = 0 then 0 else logDerivOuterRoot q w * kernelCoeff q (k - 1) r w) +
        deriv (kernelCoeff q k r) w := rfl

/-- Every coefficient `kernelCoeff q k r` is complex analytic outside `l2Spectrum q`. -/
theorem analyticAt_kernelCoeff {q : ℕ} (hq : 2 ≤ q) {lam : ℂ} (hlam : lam ∉ l2Spectrum q)
    (k r : ℕ) :
    AnalyticAt ℂ (kernelCoeff q k r) lam := by
  induction r generalizing k with
  | zero => exact analyticAt_const
  | succ r ih =>
    have heq : kernelCoeff q k (r + 1) = fun w ↦
        (if k = 0 then 0 else logDerivOuterRoot q w * kernelCoeff q (k - 1) r w) +
          deriv (kernelCoeff q k r) w := funext (kernelCoeff_succ_right q k r)
    rw [heq]
    by_cases hk : k = 0
    · simpa [hk] using (ih 0).deriv
    · simpa [hk] using
        ((analyticAt_logDerivOuterRoot hq hlam).fun_mul (ih (k - 1))).fun_add (ih k).deriv

/-- Upper-triangularity: `kernelCoeff q k r w = 0` whenever `r < k`. -/
theorem kernelCoeff_eq_zero_of_lt (q : ℕ) {k r : ℕ} (hkr : r < k) (w : ℂ) :
    kernelCoeff q k r w = 0 := by
  induction r generalizing k w with
  | zero => simp [kernelCoeff_zero_right, show k ≠ 0 by omega]
  | succ r ih =>
    rw [kernelCoeff_succ_right]
    have h1 : kernelCoeff q (k - 1) r w = 0 := ih (k := k - 1) (by omega) w
    have h2 : kernelCoeff q k r = fun _ ↦ 0 := funext fun z ↦ ih (k := k) (by omega) z
    simp [show k ≠ 0 by omega, h1, h2]

/-- The `k = 0` coefficient vanishes for every positive derivative order `0 < r`. -/
theorem kernelCoeff_zero_of_pos (q : ℕ) {r : ℕ} (hr : 0 < r) (w : ℂ) :
    kernelCoeff q 0 r w = 0 := by
  cases r with
  | zero => omega
  | succ r =>
    rw [kernelCoeff_succ_right]
    simp only [↓reduceIte, zero_add]
    cases r with
    | zero => exact deriv_const w (1 : ℂ)
    | succ m =>
      have hm : kernelCoeff q 0 (m + 1) = fun _ ↦ 0 :=
        funext fun z ↦ kernelCoeff_zero_of_pos q (Nat.succ_pos m) z
      rw [hm, deriv_const]

/-- Diagonal formula `a_{r,r}(w) = (logDerivOuterRoot q w) ^ r`. -/
theorem kernelCoeff_diag (q r : ℕ) (w : ℂ) :
    kernelCoeff q r r w = logDerivOuterRoot q w ^ r := by
  induction r with
  | zero => simp [kernelCoeff_zero_right]
  | succ r ih =>
    rw [kernelCoeff_succ_right]
    have h0 : kernelCoeff q (r + 1) r = fun _ ↦ 0 :=
      funext fun z ↦ kernelCoeff_eq_zero_of_lt q (Nat.lt_succ_self r) z
    simp [h0, ih, pow_succ']

/-- Diagonal coefficients `a_{r,r}(λ)` are nonzero outside `l2Spectrum q`. -/
theorem kernelCoeff_diag_ne_zero {q : ℕ} (hq : 2 ≤ q) {lam : ℂ} (hlam : lam ∉ l2Spectrum q)
    (r : ℕ) :
    kernelCoeff q r r lam ≠ 0 := by
  rw [kernelCoeff_diag]
  exact pow_ne_zero r (logDerivOuterRoot_ne_zero hq hlam)

private lemma hasDerivAt_outerRoot_zpow {q : ℕ} (hq : 2 ≤ q) {lam : ℂ}
    (hlam : lam ∉ l2Spectrum q) (h : ℤ) :
    HasDerivAt (fun z ↦ outerRoot q z ^ h)
      ((h : ℂ) * logDerivOuterRoot q lam * outerRoot q lam ^ h) lam := by
  have hζ : HasDerivAt (outerRoot q) (outerRoot q lam * logDerivOuterRoot q lam) lam := by
    rw [← deriv_outerRoot_eq_mul_logDeriv hq hlam, deriv_outerRoot hq hlam]
    exact hasDerivAt_outerRoot hq hlam
  have hζ0 : outerRoot q lam ≠ 0 := outerRoot_ne_zero hq lam
  have hpow := (hasDerivAt_zpow h (outerRoot q lam) (Or.inl hζ0)).comp lam hζ
  refine hpow.congr_deriv ?_
  have hmul : outerRoot q lam ^ (h - 1) * outerRoot q lam = outerRoot q lam ^ h := by
    rw [zpow_sub₀ hζ0, zpow_one, div_mul_cancel₀ _ hζ0]
  calc (h : ℂ) * outerRoot q lam ^ (h - 1) * (outerRoot q lam * logDerivOuterRoot q lam)
      = (h : ℂ) * logDerivOuterRoot q lam * (outerRoot q lam ^ (h - 1) * outerRoot q lam) := by
        ring
    _ = (h : ℂ) * logDerivOuterRoot q lam * outerRoot q lam ^ h := by rw [hmul]

private lemma kernelDerivPow_eq_sum_range {q : ℕ} (hq : 2 ≤ q) (r : ℕ) (h : ℤ) :
    ∀ lam ∉ l2Spectrum q,
      kernelDerivPow q r h lam =
        outerRoot q lam ^ h * ∑ k ∈ Finset.range (r + 1), (h : ℂ) ^ k * kernelCoeff q k r lam := by
  induction r with
  | zero => intro lam _; simp [kernelDerivPow_zero_order, kernelCoeff_zero_right]
  | succ r ih =>
    intro lam hlam
    have heq : (fun w ↦ kernelDerivPow q r h w) =ᶠ[𝓝 lam]
        (fun w ↦ outerRoot q w ^ h *
          ∑ k ∈ Finset.range (r + 1), (h : ℂ) ^ k * kernelCoeff q k r w) := by
      filter_upwards [(isOpen_compl_l2Spectrum q).mem_nhds hlam] with w hw using ih w hw
    have hstep : kernelDerivPow q (r + 1) h lam = deriv (fun w ↦ kernelDerivPow q r h w) lam := by
      rw [kernelDerivPow_def, iteratedDeriv_succ]; rfl
    rw [hstep, heq.deriv_eq]
    have hd_sum : HasDerivAt
        (fun w ↦ ∑ k ∈ Finset.range (r + 1), (h : ℂ) ^ k * kernelCoeff q k r w)
        (∑ k ∈ Finset.range (r + 1), (h : ℂ) ^ k * deriv (kernelCoeff q k r) lam) lam := by
      simpa using HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range (r + 1)) ↦
        (analyticAt_kernelCoeff hq hlam k r).differentiableAt.hasDerivAt.const_mul ((h : ℂ) ^ k)
    rw [((hasDerivAt_outerRoot_zpow hq hlam h).fun_mul hd_sum).deriv]
    have hlast : deriv (kernelCoeff q (r + 1) r) lam = 0 := by
      rw [show kernelCoeff q (r + 1) r = fun _ ↦ 0 from
        funext fun z ↦ kernelCoeff_eq_zero_of_lt q (Nat.lt_succ_self r) z, deriv_const]
    have hsum_split :
        ∑ k ∈ Finset.range (r + 2), (h : ℂ) ^ k * kernelCoeff q k (r + 1) lam =
          (h : ℂ) * logDerivOuterRoot q lam *
            (∑ k ∈ Finset.range (r + 1), (h : ℂ) ^ k * kernelCoeff q k r lam) +
          ∑ k ∈ Finset.range (r + 1), (h : ℂ) ^ k * deriv (kernelCoeff q k r) lam := by
      simp_rw [kernelCoeff_succ_right, mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_range_succ', Finset.mul_sum]
        simp only [↓reduceIte, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, pow_succ']
        ring
      · rw [Finset.sum_range_succ, hlast, mul_zero, add_zero]
    rw [hsum_split]; ring

/-- Expansion of `kernelDerivPow q r h lam` in powers of the horospherical index `h` for `1 ≤ r`. -/
theorem kernelDerivPow_eq_sum {q : ℕ} (hq : 2 ≤ q) {lam : ℂ} (hlam : lam ∉ l2Spectrum q)
    {r : ℕ} (hr : 1 ≤ r) (h : ℤ) :
    kernelDerivPow q r h lam =
      outerRoot q lam ^ h * ∑ k ∈ Finset.Icc 1 r, (h : ℂ) ^ k * kernelCoeff q k r lam := by
  rw [kernelDerivPow_eq_sum_range hq r h lam hlam]
  congr 1
  have h0 : (h : ℂ) ^ 0 * kernelCoeff q 0 r lam = 0 := by
    rw [kernelCoeff_zero_of_pos q (by omega), mul_zero]
  rw [Finset.sum_range_eq_add_Ico (fun k ↦ (h : ℂ) ^ k * kernelCoeff q k r lam) (by omega),
    h0, zero_add]
  rfl

/-- The `(n - 1) × (n - 1)` upper-triangular coefficient matrix `(a_{k,r}(w))_{1 ≤ k,r ≤ n - 1}`. -/
noncomputable def kernelCoeffMatrix (q n : ℕ) (w : ℂ) :
    Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ :=
  Matrix.of fun i j ↦ kernelCoeff q (i.1 + 1) (j.1 + 1) w

theorem kernelCoeffMatrix_def (q n : ℕ) (w : ℂ) :
    kernelCoeffMatrix q n w = Matrix.of fun i j ↦ kernelCoeff q (i.1 + 1) (j.1 + 1) w := rfl

@[simp, grind =]
theorem kernelCoeffMatrix_apply (q n : ℕ) (w : ℂ) (i j : Fin (n - 1)) :
    kernelCoeffMatrix q n w i j = kernelCoeff q (i.1 + 1) (j.1 + 1) w := rfl

/-- `kernelCoeffMatrix q n w` is upper triangular. -/
theorem kernelCoeffMatrix_isUpperTriangular (q n : ℕ) (w : ℂ) :
    (kernelCoeffMatrix q n w).IsUpperTriangular :=
  fun _ _ hij ↦ kernelCoeff_eq_zero_of_lt q (Nat.add_lt_add_right hij 1) w

/-- For `2 ≤ q` and `λ ∉ l2Spectrum q`, `kernelCoeffMatrix q n λ` has unit determinant (hence is
invertible). -/
theorem isUnit_det_kernelCoeffMatrix {q : ℕ} (hq : 2 ≤ q) {lam : ℂ} (hlam : lam ∉ l2Spectrum q)
    (n : ℕ) :
    IsUnit (kernelCoeffMatrix q n lam).det := by
  rw [isUnit_iff_ne_zero, (kernelCoeffMatrix_isUpperTriangular q n lam).det_ne_zero_iff]
  exact fun i ↦ kernelCoeff_diag_ne_zero hq hlam (i.1 + 1)

/-- Strict-inequality witness refuting the equality sign in the pointwise kernel derivative bound
at `q = 2`, `r = 2`, `h = 1`, `λ = 2`. -/
theorem norm_kernelDerivPow_strict_lt_cauchy_schwarz_two :
    ‖kernelDerivPow 2 2 1 2‖ <
      ‖outerRoot 2 2‖ * Real.sqrt (‖kernelCoeff 2 1 2 2‖ ^ 2 + ‖kernelCoeff 2 2 2 2‖ ^ 2) *
        Real.sqrt 2 := by
  have hq : 2 ≤ 2 := le_rfl
  have h2_not : (2 : ℂ) ∉ l2Spectrum 2 := by
    rw [mem_l2Spectrum_iff]
    rintro ⟨_, hre⟩
    linarith [spectralRadius_lt_one hq, show (2 : ℝ) ≤ spectralRadius 2 by simpa using hre]
  have hζ2 : outerRoot 2 2 = ((3 + Real.sqrt 7 : ℝ) : ℂ) := by
    symm
    refine outerRoot_unique hq ?_ ?_
    · have h7 : ((Real.sqrt 7 : ℝ) : ℂ) ^ 2 = (7 : ℂ) := by
        exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)
      push_cast; linear_combination h7
    · rw [Complex.norm_of_nonneg (by positivity)]
      have hsq2 : Real.sqrt (2 : ℕ) < 2 := by
        have hlt : Real.sqrt 2 < Real.sqrt (2 ^ 2) :=
          Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at hlt
        exact_mod_cast hlt
      linarith [Real.sqrt_nonneg 7]
  set Lr : ℝ := 3 / (2 * Real.sqrt 7)
  have hLr_pos : 0 < Lr := by dsimp only [Lr]; positivity
  have hL2 : logDerivOuterRoot 2 2 = (Lr : ℂ) := by
    rw [logDerivOuterRoot_def, hζ2]
    have h37 : (3 : ℝ) + Real.sqrt 7 ≠ 0 := by positivity
    have hreal : ((3 : ℝ) + Real.sqrt 7) - 2 / ((3 : ℝ) + Real.sqrt 7) = 2 * Real.sqrt 7 := by
      field_simp [h37]; linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]
    have hden : ((3 + Real.sqrt 7 : ℝ) : ℂ) - ((2 : ℕ) : ℂ) / ((3 + Real.sqrt 7 : ℝ) : ℂ) =
        ((2 * Real.sqrt 7 : ℝ) : ℂ) := by
      exact_mod_cast hreal
    rw [hden]; dsimp only [Lr]; push_cast; ring
  have ha22 : kernelCoeff 2 2 2 2 = ((Lr ^ 2 : ℝ) : ℂ) := by
    rw [kernelCoeff_diag, hL2]; push_cast; rfl
  have ha12 : kernelCoeff 2 1 2 2 = ((-2 * Lr ^ 3 : ℝ) : ℂ) := by
    rw [kernelCoeff_succ_right]
    simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, kernelCoeff_zero_of_pos 2 Nat.zero_lt_one,
      mul_zero, zero_add]
    rw [show kernelCoeff 2 1 1 = logDerivOuterRoot 2 from
      funext fun w ↦ by rw [kernelCoeff_diag, pow_one],
      deriv_logDerivOuterRoot hq h2_not, hL2]
    push_cast; ring
  have hkd : kernelDerivPow 2 2 1 2 =
      outerRoot 2 2 * (kernelCoeff 2 1 2 2 + kernelCoeff 2 2 2 2) := by
    rw [kernelDerivPow_eq_sum hq h2_not (by omega : 1 ≤ 2) 1,
      show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    simp
  rw [hkd, norm_mul, mul_assoc]
  apply mul_lt_mul_of_pos_left _ (norm_pos_iff.mpr (outerRoot_ne_zero hq 2))
  rw [ha12, ha22]
  set a : ℝ := -2 * Lr ^ 3
  set b : ℝ := Lr ^ 2
  have ha_neg : a < 0 := by dsimp only [a]; nlinarith [pow_pos hLr_pos 3]
  have hb_pos : 0 < b := pow_pos hLr_pos 2
  rw [← Complex.ofReal_add, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_sq (abs_nonneg (a + b))]
  apply Real.sqrt_lt_sqrt (sq_nonneg _)
  rw [sq_abs, sq_abs, sq_abs]
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (ha_neg.trans hb_pos).ne)]

/-! ### Sharp Cauchy derivative bounds and branch-point obstruction -/

/-- Distance from `λ : ℂ` to the nearest branch point `±ρ` of `outerRoot q`. -/
noncomputable def branchDist (q : ℕ) (lam : ℂ) : ℝ :=
  min ‖lam - (spectralRadius q : ℂ)‖ ‖lam + (spectralRadius q : ℂ)‖

theorem branchDist_def (q : ℕ) (lam : ℂ) :
    branchDist q lam = min ‖lam - (spectralRadius q : ℂ)‖ ‖lam + (spectralRadius q : ℂ)‖ := rfl

theorem branchDist_nonneg (q : ℕ) (lam : ℂ) : 0 ≤ branchDist q lam :=
  le_min (norm_nonneg _) (norm_nonneg _)

/-- At `λ = 1`, the distance to the nearest branch point is `1 - spectralRadius q` (for `2 ≤ q`). -/
theorem branchDist_one {q : ℕ} (hq : 2 ≤ q) : branchDist q 1 = 1 - spectralRadius q := by
  rw [branchDist_def]
  have hpos := spectralRadius_pos hq
  have hlt := spectralRadius_lt_one hq
  have h1 : ‖(1 : ℂ) - (spectralRadius q : ℂ)‖ = 1 - spectralRadius q := by
    rw [show (1 : ℂ) - (spectralRadius q : ℂ) = ((1 - spectralRadius q : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (by linarith)]
  have h2 : ‖(1 : ℂ) + (spectralRadius q : ℂ)‖ = 1 + spectralRadius q := by
    rw [show (1 : ℂ) + (spectralRadius q : ℂ) = ((1 + spectralRadius q : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (by linarith)]
  rw [h1, h2, min_eq_left (by linarith)]

/-- At `λ = 1`, the branch distance is strictly less than `1` (for `2 ≤ q`). -/
theorem branchDist_one_lt_one {q : ℕ} (hq : 2 ≤ q) : branchDist q 1 < 1 := by
  rw [branchDist_one hq]; linarith [spectralRadius_pos hq]

/-- Euclidean distance from `λ : ℂ` to the `ℓ²` spectrum `[-ρ, ρ]`. -/
noncomputable def specDist (q : ℕ) (lam : ℂ) : ℝ :=
  Metric.infDist lam (l2Spectrum q)

theorem specDist_def (q : ℕ) (lam : ℂ) : specDist q lam = Metric.infDist lam (l2Spectrum q) := rfl

theorem specDist_nonneg (q : ℕ) (lam : ℂ) : 0 ≤ specDist q lam := Metric.infDist_nonneg

/-- `specDist q lam` is strictly positive whenever `λ ∉ l2Spectrum q`. -/
theorem specDist_pos {q : ℕ} {lam : ℂ} (hlam : lam ∉ l2Spectrum q) : 0 < specDist q lam :=
  ((isClosed_l2Spectrum q).notMem_iff_infDist_pos (l2Spectrum_nonempty q)).mp hlam

/-- The distance to the `ℓ²` spectrum is at most the distance to the nearest branch point `±ρ`. -/
theorem specDist_le_branchDist (q : ℕ) (lam : ℂ) : specDist q lam ≤ branchDist q lam := by
  rw [specDist_def, branchDist_def]
  exact le_min
    (by simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (spectralRadius_mem_l2Spectrum q))
    (by simpa [dist_eq_norm, sub_neg_eq_add] using
      Metric.infDist_le_dist_of_mem (neg_spectralRadius_mem_l2Spectrum q))

private lemma closedBall_subset_compl_l2Spectrum {q : ℕ} {lam : ℂ} {R : ℝ}
    (hR : R < specDist q lam) :
    Metric.closedBall lam R ⊆ (l2Spectrum q)ᶜ := by
  intro z hz hmem
  have hle : specDist q lam ≤ dist lam z := Metric.infDist_le_dist_of_mem hmem
  linarith [show dist lam z ≤ R by simpa [dist_comm] using Metric.mem_closedBall.mp hz]

private lemma ball_subset_compl_l2Spectrum {q : ℕ} {lam : ℂ} {R : ℝ}
    (hR : R ≤ specDist q lam) :
    Metric.ball lam R ⊆ (l2Spectrum q)ᶜ := by
  intro z hz hmem
  have hle : specDist q lam ≤ dist lam z := Metric.infDist_le_dist_of_mem hmem
  linarith [show dist lam z < R by simpa [dist_comm] using Metric.mem_ball.mp hz]

private lemma norm_outerRoot_zpow_le {q : ℕ} (hq : 2 ≤ q) {w : ℂ} (hw : w ∉ l2Spectrum q)
    {M : ℝ} (hM : (q + 1 : ℝ) * ‖w‖ + q ≤ M) (h : ℤ) :
    ‖outerRoot q w ^ h‖ ≤ M ^ h.natAbs := by
  have h1 : 1 < ‖outerRoot q w‖ := one_lt_norm_outerRoot hq hw
  have hle : ‖outerRoot q w‖ ≤ M := (norm_outerRoot_le hq hw).trans hM
  rw [norm_zpow]
  cases h with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast, Int.natAbs_natCast] using
      pow_le_pow_left₀ (by linarith) hle n
  | negSucc n =>
    simp only [zpow_negSucc, Int.natAbs_negSucc]
    exact (inv_le_one_of_one_le₀ (one_le_pow₀ h1.le)).trans (one_le_pow₀ (le_trans h1.le hle))

/-- Explicit Cauchy derivative bound for `0 < R < specDist q lam`. -/
theorem norm_kernelDerivPow_le_of_lt_specDist {q : ℕ} (hq : 2 ≤ q) {lam : ℂ} {R : ℝ}
    (hR0 : 0 < R) (hR : R < specDist q lam) (j : ℕ) (h : ℤ) :
    ‖kernelDerivPow q j h lam‖ ≤
      (j.factorial : ℝ) * R⁻¹ ^ j * ((q + 1 : ℝ) * (‖lam‖ + R) + q) ^ h.natAbs := by
  have hsub := closedBall_subset_compl_l2Spectrum hR
  have hdiff : DifferentiableOn ℂ (fun z ↦ outerRoot q z ^ h) (Metric.closedBall lam R) :=
    fun z hz ↦ (analyticAt_outerRoot_zpow hq (hsub hz) h).differentiableAt.differentiableWithinAt
  have hdc := (hdiff.mono Metric.closure_ball_subset_closedBall).diffContOnCl
  set M : ℝ := (q + 1 : ℝ) * (‖lam‖ + R) + q
  have hC : ∀ z ∈ Metric.sphere lam R, ‖outerRoot q z ^ h‖ ≤ M ^ h.natAbs := by
    intro z hz
    have hznorm : ‖z‖ ≤ ‖lam‖ + R := by
      have hdist : ‖z - lam‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      calc ‖z‖ = ‖(z - lam) + lam‖ := by ring_nf
        _ ≤ ‖z - lam‖ + ‖lam‖ := norm_add_le _ _
        _ = ‖lam‖ + R := by rw [hdist, add_comm]
    exact norm_outerRoot_zpow_le hq (hsub (Metric.sphere_subset_closedBall hz))
      (by dsimp only [M]; gcongr) h
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hR0 hdc hC
  rw [kernelDerivPow_def]
  calc ‖iteratedDeriv j (fun z ↦ outerRoot q z ^ h) lam‖
      ≤ (j.factorial : ℝ) * M ^ h.natAbs / R ^ j := hcauchy
    _ = (j.factorial : ℝ) * R⁻¹ ^ j * M ^ h.natAbs := by rw [inv_pow, div_eq_mul_inv]; ring

/-- Sharp Cauchy derivative bound on any radius `0 < R < specDist q lam`: there exists `M ≥ 1`
such that `‖kernelDerivPow q j h lam‖ ≤ j! * R⁻¹ ^ j * M ^ |h|` for all `j : ℕ` and `h : ℤ`. -/
theorem exists_cauchy_bound_kernelDerivPow {q : ℕ} (hq : 2 ≤ q) {lam : ℂ}
    {R : ℝ} (hR0 : 0 < R) (hR : R < specDist q lam) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ j : ℕ, ∀ h : ℤ,
      ‖kernelDerivPow q j h lam‖ ≤ (j.factorial : ℝ) * R⁻¹ ^ j * M ^ h.natAbs := by
  refine ⟨(q + 1 : ℝ) * (‖lam‖ + R) + q, ?_, fun j h ↦
    norm_kernelDerivPow_le_of_lt_specDist hq hR0 hR j h⟩
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  linarith [show 0 ≤ (q + 1 : ℝ) * (‖lam‖ + R) by positivity]

/-- Unscaled factorial Cauchy derivative bound whenever `1 ≤ specDist q lam`: there exists
`M ≥ 1` such that `‖kernelDerivPow q j h lam‖ ≤ j! * M ^ |h|` for all `j : ℕ` and `h : ℤ`. -/
theorem exists_cauchy_bound_kernelDerivPow_one {q : ℕ} (hq : 2 ≤ q) {lam : ℂ}
    (hdist : 1 ≤ specDist q lam) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ j : ℕ, ∀ h : ℤ,
      ‖kernelDerivPow q j h lam‖ ≤ (j.factorial : ℝ) * M ^ h.natAbs := by
  set M : ℝ := (q + 1 : ℝ) * (‖lam‖ + 1) + q
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  refine ⟨M, by dsimp only [M]; linarith [show 0 ≤ (q + 1 : ℝ) * (‖lam‖ + 1) by positivity],
    fun j h ↦ ?_⟩
  let rseq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hr_pos : ∀ n : ℕ, 0 < rseq n := fun n ↦ by
    have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    dsimp only [rseq]; linarith
  have hr_lt_one : ∀ n : ℕ, rseq n < 1 := fun n ↦ by
    dsimp only [rseq]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
  have hle_seq : ∀ n : ℕ,
      ‖kernelDerivPow q j h lam‖ ≤ (j.factorial : ℝ) * (rseq n)⁻¹ ^ j * M ^ h.natAbs := by
    intro n
    have hbase := norm_kernelDerivPow_le_of_lt_specDist hq (hr_pos n)
      ((hr_lt_one n).trans_le hdist) j h
    have hrn := hr_pos n
    refine hbase.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by dsimp only [M]; gcongr; exact (hr_lt_one n).le) _) (by positivity))
  have htend_r : Filter.Tendsto rseq Filter.atTop (𝓝 1) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)).congr
        fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
    simpa [rseq] using tendsto_const_nhds.sub h1
  have htend_rhs : Filter.Tendsto
      (fun n : ℕ ↦ (j.factorial : ℝ) * (rseq n)⁻¹ ^ j * M ^ h.natAbs) Filter.atTop
      (𝓝 ((j.factorial : ℝ) * M ^ h.natAbs)) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (rseq n)⁻¹ ^ j) Filter.atTop (𝓝 1) := by
      simpa using (htend_r.inv₀ one_ne_zero).pow j
    simpa using (tendsto_const_nhds.mul hinv).mul tendsto_const_nhds
  exact ge_of_tendsto htend_rhs (Filter.Eventually.of_forall hle_seq)

private lemma not_bdd_terms_kernelDerivPow_of_branchDist_lt {q : ℕ} (hq : 2 ≤ q) {lam : ℂ}
    (hlam : lam ∉ l2Spectrum q) {r₀ : ℝ} (hr₀ : branchDist q lam < r₀) :
    ¬ ∃ C : ℝ, ∀ j : ℕ,
      ‖((r₀ : ℂ) ^ j / (j.factorial : ℂ)) * kernelDerivPow q j 1 lam‖ ≤ C := by
  rintro ⟨C, hC⟩
  have hr₀_pos : 0 < r₀ := (branchDist_nonneg q lam).trans_lt hr₀
  set c : ℕ → ℂ := fun j ↦ (j.factorial : ℂ)⁻¹ * iteratedDeriv j (outerRoot q) lam
  set p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  let r₀nn : NNReal := ⟨r₀, hr₀_pos.le⟩
  have hbound : ∀ j : ℕ, ‖p j‖ * (r₀nn : ℝ) ^ j ≤ C := by
    intro j
    rw [FormalMultilinearSeries.ofScalars_norm, show (r₀nn : ℝ) = r₀ from rfl]
    have hkd1 : kernelDerivPow q j 1 lam = iteratedDeriv j (outerRoot q) lam := by
      rw [kernelDerivPow_def]; congr 1; ext z; exact zpow_one _
    have hrew : ‖c j‖ * r₀ ^ j =
        ‖((r₀ : ℂ) ^ j / (j.factorial : ℂ)) * kernelDerivPow q j 1 lam‖ := by
      rw [hkd1]
      dsimp only [c]
      rw [norm_mul, norm_mul, norm_div, norm_pow, norm_inv, Complex.norm_of_nonneg hr₀_pos.le,
        div_eq_inv_mul]
      ring
    exact hrew ▸ hC j
  have hrad : (r₀nn : ENNReal) ≤ p.radius := p.le_radius_of_bound C hbound
  have hrad_pos : 0 < p.radius := lt_of_lt_of_le (ENNReal.coe_pos.mpr hr₀_pos) hrad
  let g : ℂ → ℂ := fun w ↦ p.sum (w - lam)
  have hg_fps : HasFPowerSeriesOnBall g p lam (r₀nn : ENNReal) := by
    have hbase := (p.hasFPowerSeriesOnBall hrad_pos).mono (ENNReal.coe_pos.mpr hr₀_pos) hrad
    refine ⟨hbase.r_le, hbase.r_pos, fun {y} hy ↦ ?_⟩
    simpa only [g, zero_add, add_sub_cancel_left] using hbase.hasSum hy
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball lam r₀) := by
    intro w hw
    have hmem : w ∈ Metric.eball lam (r₀nn : ENNReal) := by
      rw [Metric.mem_eball, edist_dist, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff hr₀_pos).mpr (Metric.mem_ball.mp hw)
    exact hg_fps.analyticAt_of_mem hmem
  set δ : ℝ := min (specDist q lam) r₀
  have hδ_pos : 0 < δ := lt_min (specDist_pos hlam) hr₀_pos
  have hg_eq : ∀ w ∈ Metric.ball lam δ, g w = outerRoot q w := by
    intro w hw
    have hw_r₀ : w - lam ∈ Metric.eball (0 : ℂ) (r₀nn : ENNReal) := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe]
      exact_mod_cast (show ‖w - lam‖ < r₀ from
        by simpa [dist_eq_norm] using (Metric.mem_ball.mp hw).trans_le (min_le_right _ _))
    have hsum_g : g w = ∑' j : ℕ, c j * (w - lam) ^ j := by
      have h1 := hg_fps.sum hw_r₀
      rw [add_sub_cancel] at h1
      rw [h1]
      exact FormalMultilinearSeries.ofScalars_sum_eq c (w - lam)
    have hdiff_spec : DifferentiableOn ℂ (outerRoot q) (Metric.ball lam (specDist q lam)) :=
      (differentiableOn_outerRoot hq).mono (ball_subset_compl_l2Spectrum le_rfl)
    have hw_spec : w ∈ Metric.ball lam (specDist q lam) :=
      Metric.ball_subset_ball (min_le_left _ _) hw
    rw [hsum_g, ← Complex.taylorSeries_eq_on_ball' hw_spec hdiff_spec]
  let Q : ℂ → ℂ := fun w ↦ g w ^ 2 - (q + 1 : ℂ) * w * g w + q
  have hQ_an : AnalyticOnNhd ℂ Q (Metric.ball lam r₀) := fun w hw ↦
    (((hg_an w hw).fun_pow 2).sub ((analyticAt_const.mul analyticAt_id).mul (hg_an w hw))).add
      analyticAt_const
  have hQ_ev : Q =ᶠ[𝓝 lam] 0 := by
    filter_upwards [Metric.ball_mem_nhds lam hδ_pos] with w hw
    dsimp only [Q, Pi.zero_apply]
    rw [hg_eq w hw]
    exact outerRoot_sq_sub q w
  have hQ_zero : ∀ w ∈ Metric.ball lam r₀, Q w = 0 := fun w hw ↦
    hQ_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball lam r₀).isPreconnected (Metric.mem_ball_self hr₀_pos) hQ_ev hw
  have hb_ex : ∃ b : ℂ, (b = (spectralRadius q : ℂ) ∨ b = -(spectralRadius q : ℂ)) ∧
      b ∈ Metric.ball lam r₀ := by
    rw [branchDist_def, min_lt_iff] at hr₀
    rcases hr₀ with hpos | hneg
    · exact ⟨(spectralRadius q : ℂ), Or.inl rfl, by
        rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]; exact hpos⟩
    · exact ⟨-(spectralRadius q : ℂ), Or.inr rfl, by
        rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev, sub_neg_eq_add]; exact hneg⟩
  obtain ⟨b, hb_eq, hb_ball⟩ := hb_ex
  have hb_sq : (q + 1 : ℂ) ^ 2 * b ^ 2 = 4 * (q : ℂ) := by
    have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hreal : ((q : ℝ) + 1) ^ 2 * (spectralRadius q) ^ 2 = 4 * (q : ℝ) := by
      rw [spectralRadius_def]
      field_simp [show ((q : ℝ) + 1) ≠ 0 by positivity]
      rw [Real.sq_sqrt hqpos.le]; ring
    have hcomplex : (q + 1 : ℂ) ^ 2 * (spectralRadius q : ℂ) ^ 2 = 4 * (q : ℂ) := by
      exact_mod_cast hreal
    rcases hb_eq with rfl | rfl
    · exact hcomplex
    · simpa [neg_sq] using hcomplex
  have hb_ne : b ≠ 0 := by
    have hρ : (spectralRadius q : ℂ) ≠ 0 := by exact_mod_cast (spectralRadius_pos hq).ne'
    rcases hb_eq with rfl | rfl
    · exact hρ
    · exact neg_ne_zero.mpr hρ
  let H : ℂ → ℂ := fun w ↦ 2 * g w - (q + 1 : ℂ) * w
  have hH_sq : ∀ w ∈ Metric.ball lam r₀, H w ^ 2 = (q + 1 : ℂ) ^ 2 * w ^ 2 - 4 * (q : ℂ) :=
    fun w hw ↦ by dsimp only [H]; linear_combination 4 * hQ_zero w hw
  have hHb : H b = 0 := eq_zero_of_pow_eq_zero (by rw [hH_sq b hb_ball, hb_sq, sub_self])
  have hH_diff : DifferentiableAt ℂ H b :=
    ((analyticAt_const.mul (hg_an b hb_ball)).sub
      (analyticAt_const.mul analyticAt_id)).differentiableAt
  have hd_lhs : HasDerivAt (fun w ↦ H w ^ 2) 0 b := by
    simpa [hHb] using hH_diff.hasDerivAt.fun_pow 2
  have hd_rhs : HasDerivAt (fun w ↦ (q + 1 : ℂ) ^ 2 * w ^ 2 - 4 * (q : ℂ))
      ((q + 1 : ℂ) ^ 2 * (2 * b)) b := by
    simpa using ((hasDerivAt_pow 2 b).const_mul ((q + 1 : ℂ) ^ 2)).sub_const (4 * (q : ℂ))
  have hev_b : (fun w ↦ H w ^ 2) =ᶠ[𝓝 b] (fun w ↦ (q + 1 : ℂ) ^ 2 * w ^ 2 - 4 * (q : ℂ)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hb_ball] with w hw using hH_sq w hw
  have h0_eq : (0 : ℂ) = (q + 1 : ℂ) ^ 2 * (2 * b) :=
    (hd_lhs.congr_of_eventuallyEq hev_b.symm).unique hd_rhs
  have hq1 : ((q : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : q + 1 ≠ 0)
  exact mul_ne_zero (pow_ne_zero 2 hq1) (mul_ne_zero two_ne_zero hb_ne) h0_eq.symm

private lemma exists_norm_bound_of_tendsto_zero {f : ℕ → ℂ}
    (hf : Filter.Tendsto f Filter.atTop (𝓝 0)) :
    ∃ C : ℝ, ∀ j : ℕ, ‖f j‖ ≤ C := by
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hf) 1 zero_lt_one
  refine ⟨max 1 (∑ i ∈ Finset.range N, ‖f i‖), fun j ↦ ?_⟩
  by_cases hj : j < N
  · exact (Finset.single_le_sum (fun i _ ↦ norm_nonneg (f i))
      (Finset.mem_range.mpr hj)).trans (le_max_right _ _)
  · exact (by simpa [dist_zero_right] using hN j (Nat.le_of_not_lt hj) : ‖f j‖ < 1).le.trans
      (le_max_left _ _)

/-- Branch-point obstruction: whenever `branchDist q lam < r₀`, the Taylor series
`∑ j, (r₀ ^ j / j!) * kernelDerivPow q j 1 lam` fails to be summable. -/
theorem not_summable_kernelDerivPow_of_branchDist_lt {q : ℕ} (hq : 2 ≤ q) {lam : ℂ}
    (hlam : lam ∉ l2Spectrum q) {r₀ : ℝ} (hr₀ : branchDist q lam < r₀) :
    ¬ Summable (fun j : ℕ ↦ ((r₀ : ℂ) ^ j / (j.factorial : ℂ)) * kernelDerivPow q j 1 lam) :=
  fun hsum ↦ not_bdd_terms_kernelDerivPow_of_branchDist_lt hq hlam hr₀
    (exists_norm_bound_of_tendsto_zero hsum.tendsto_atTop_zero)

/-- Branch-point obstruction for partial sums: whenever `branchDist q lam < r₀`, the partial sums
`N ↦ ∑ j ∈ range N, (r₀ ^ j / j!) * kernelDerivPow q j 1 lam` do not converge to any `s : ℂ`. -/
theorem not_tendsto_partialSums_kernelDerivPow_of_branchDist_lt {q : ℕ} (hq : 2 ≤ q) {lam : ℂ}
    (hlam : lam ∉ l2Spectrum q) {r₀ : ℝ} (hr₀ : branchDist q lam < r₀) (s : ℂ) :
    ¬ Filter.Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.range N,
        ((r₀ : ℂ) ^ j / (j.factorial : ℂ)) * kernelDerivPow q j 1 lam)
      Filter.atTop (𝓝 s) := by
  intro htend
  have hzero : Filter.Tendsto
      (fun N : ℕ ↦ ((r₀ : ℂ) ^ N / (N.factorial : ℂ)) * kernelDerivPow q N 1 lam)
      Filter.atTop (𝓝 0) := by
    have hdiff := (htend.comp (Filter.tendsto_add_atTop_nat 1)).sub htend
    rw [sub_self] at hdiff
    exact hdiff.congr fun N ↦ by
      rw [Function.comp_apply, Finset.sum_range_succ, add_sub_cancel_left]
  exact not_bdd_terms_kernelDerivPow_of_branchDist_lt hq hlam hr₀
    (exists_norm_bound_of_tendsto_zero hzero)

/-- Concrete branch-point divergence witness at `λ = 1` and `r₀ = 1` (since
`branchDist q 1 = 1 - spectralRadius q < 1` for every `2 ≤ q`). -/
theorem not_summable_kernelDerivPow_at_one {q : ℕ} (hq : 2 ≤ q) :
    ¬ Summable (fun j : ℕ ↦ ((1 : ℂ) ^ j / (j.factorial : ℂ)) * kernelDerivPow q j 1 1) := by
  simpa using not_summable_kernelDerivPow_of_branchDist_lt hq (one_notMem_l2Spectrum hq)
    (branchDist_one_lt_one hq)

end Papers.«arxiv_2202_07772»
