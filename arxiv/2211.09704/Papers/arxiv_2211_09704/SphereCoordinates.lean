module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyeong Min Kim, "Regions exhibiting
   stationary values of average cross section", arXiv:2211.09704 (v1),
   https://arxiv.org/abs/2211.09704. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09704.Defs
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Spherical Coordinates and $n$-Dimensional Ball Volumes

Formalization of Section 2 (*The $n$-Dimensional Sphere*, Eqs. 2.1--2.23) of `arXiv:2211.09704v1`
(*Regions exhibiting stationary values of average cross section* by Kyeong Min Kim) on canonical
`EuclideanSpace ℝ (Fin n)`, `EuclideanSpace.unitBallVolume`, `TauCeti.roundSphereVolume`,
`Nat.doubleFactorial`, `Complex.Gamma`, `Real.Gamma`, and `MeasureTheory.Measure.toSphere`.

## Main declarations

* `Papers.«arxiv-2211.09704».sphericalUnitVec`, `Papers.«arxiv-2211.09704».sphericalCoordMap`,
  `Papers.«arxiv-2211.09704».sphericalAngleBox`: spherical coordinates, norm identity,
  surjectivity ($n \ge 2$), and open-chart injectivity (Eqs. 2.1--2.2).
* `Papers.«arxiv-2211.09704».sphericalSolidAngleWeight`,
  `Papers.«arxiv-2211.09704».det_fderiv_sphericalCoordTuple`,
  `Papers.«arxiv-2211.09704».integral_sphericalCoord_eq`,
  `Papers.«arxiv-2211.09704».integral_sphericalSolidAngleWeight`: spherical Jacobian determinant,
  solid angle weight, and integration formulas (Eqs. 2.3--2.5).
* `Papers.«arxiv-2211.09704».splitSphericalCoordMap`,
  `Papers.«arxiv-2211.09704».det_fderiv_splitSphericalCoordTuple`: split spherical coordinates
  $(r, \alpha_1, \dots, \alpha_{n-3}, \theta, \phi)$ and Jacobian determinant (Eqs. 2.6--2.8).
* `Papers.«arxiv-2211.09704».hasDerivAt_unitBallVolume_mul_pow`,
  `Papers.«arxiv-2211.09704».unitBallVolume_add_two`,
  `Papers.«arxiv-2211.09704».unitBallVolume_two_mul`,
  `Papers.«arxiv-2211.09704».unitBallVolume_two_mul_add_one`,
  `Papers.«arxiv-2211.09704».complex_gamma_eq_integral`,
  `Papers.«arxiv-2211.09704».real_gamma_eq_integral`: shell derivative, recurrences,
  even/odd closed forms, Euler Gamma integrals, and Gamma unification (Eqs. 2.9--2.18).
* `Papers.«arxiv-2211.09704».integral_exp_neg_norm_sq`,
  `Papers.«arxiv-2211.09704».toSphere_real_univ_via_gaussian`,
  `Papers.«arxiv-2211.09704».volume_real_ball_one_via_gaussian`: independent $n$-dimensional
  Gaussian integral derivation of $S_{n-1}$ and $V_n$ (Eqs. 2.19--2.23).

## Source correspondence

* `Regionsexhibitingstationaryvaluesofaveragecrosssection.tex`, Section 2, Eqs. (2.1)--(2.23)
  (`arXiv:2211.09704v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_09704

open MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace

/-! ### Section 2.1: Standard $n$-dimensional spherical coordinates (Eqs. 2.1--2.2) -/

/-- Unit direction vector in $\mathbb{R}^n$ from $n - 1$ spherical angles (Eq. 2.1). -/
def sphericalUnitVec (n : ℕ) (φ : Fin (n - 1) → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    (∏ j : Fin (n - 1) with j.1 < i.1, Real.sin (φ j)) *
      if h : i.1 < n - 1 then Real.cos (φ ⟨i.1, h⟩) else 1

theorem sphericalUnitVec_def (n : ℕ) (φ : Fin (n - 1) → ℝ) :
    sphericalUnitVec n φ = WithLp.toLp 2 fun i : Fin n ↦
      (∏ j : Fin (n - 1) with j.1 < i.1, Real.sin (φ j)) *
        if h : i.1 < n - 1 then Real.cos (φ ⟨i.1, h⟩) else 1 := by rfl

@[simp]
theorem sphericalUnitVec_apply (n : ℕ) (φ : Fin (n - 1) → ℝ) (i : Fin n) :
    sphericalUnitVec n φ i = (∏ j : Fin (n - 1) with j.1 < i.1, Real.sin (φ j)) *
      if h : i.1 < n - 1 then Real.cos (φ ⟨i.1, h⟩) else 1 := by rfl

theorem sphericalUnitVec_one_apply (φ : Fin 0 → ℝ) (i : Fin 1) :
    sphericalUnitVec 1 φ i = 1 := by simp [sphericalUnitVec_apply]

theorem sphericalUnitVec_add_two_zero (m : ℕ) (φ : Fin (m + 1) → ℝ) :
    sphericalUnitVec (m + 2) φ 0 = Real.cos (φ 0) := by simp [sphericalUnitVec_apply]

theorem sphericalUnitVec_add_two_succ (m : ℕ) (φ : Fin (m + 1) → ℝ) (k : Fin (m + 1)) :
    sphericalUnitVec (m + 2) φ k.succ =
      Real.sin (φ 0) * sphericalUnitVec (m + 1) (φ ∘ Fin.succ) k := by
  simp only [sphericalUnitVec_apply, Fin.val_succ, Function.comp_apply]
  have hprod : (∏ j : Fin (m + 1) with j.1 < k.1 + 1, Real.sin (φ j)) =
      Real.sin (φ 0) * ∏ j : Fin m with j.1 < k.1, Real.sin (φ j.succ) := by
    rw [Finset.prod_filter, Finset.prod_filter, Fin.prod_univ_succ]
    simp
  have hcos : (if h : k.1 + 1 < m + 1 then Real.cos (φ ⟨k.1 + 1, h⟩) else 1) =
      if h : k.1 < m then Real.cos (φ (Fin.succ ⟨k.1, h⟩)) else 1 := by
    by_cases hk : k.1 < m
    · simp [hk, Nat.succ_lt_succ hk, Fin.succ]
    · have hk1 : ¬ k.1 + 1 < m + 1 := by omega
      simp [hk, hk1]
  change (∏ j : Fin (m + 1) with j.1 < k.1 + 1, Real.sin (φ j)) *
      (if h : k.1 + 1 < m + 1 then Real.cos (φ ⟨k.1 + 1, h⟩) else 1) =
    Real.sin (φ 0) * ((∏ j : Fin m with j.1 < k.1, Real.sin (φ j.succ)) *
      if h : k.1 < m then Real.cos (φ (Fin.succ ⟨k.1, h⟩)) else 1)
  rw [hprod, hcos, mul_assoc]

/-- Standard $n$-dimensional spherical coordinate map $[r, \phi_1, \dots, \phi_{n-1}] \mapsto x$
in $\mathbb{R}^n$ (Eq. 2.1). -/
def sphericalCoordMap (n : ℕ) (r : ℝ) (φ : Fin (n - 1) → ℝ) : EuclideanSpace ℝ (Fin n) :=
  r • sphericalUnitVec n φ

theorem sphericalCoordMap_def (n : ℕ) (r : ℝ) (φ : Fin (n - 1) → ℝ) :
    sphericalCoordMap n r φ = r • sphericalUnitVec n φ := by rfl

@[simp]
theorem sphericalCoordMap_apply (n : ℕ) (r : ℝ) (φ : Fin (n - 1) → ℝ) (i : Fin n) :
    sphericalCoordMap n r φ i = r * ((∏ j : Fin (n - 1) with j.1 < i.1, Real.sin (φ j)) *
      if h : i.1 < n - 1 then Real.cos (φ ⟨i.1, h⟩) else 1) := by rfl

theorem sum_sq_sphericalUnitVec (n : ℕ) [NeZero n] (φ : Fin (n - 1) → ℝ) :
    ∑ i : Fin n, (sphericalUnitVec n φ i) ^ 2 = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel (NeZero.one_le)).symm⟩
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ, sphericalUnitVec_add_two_zero]
    simp_rw [sphericalUnitVec_add_two_succ, mul_pow, ← Finset.mul_sum]
    rw [ih (φ ∘ Fin.succ), mul_one, Real.cos_sq_add_sin_sq]

@[simp]
theorem norm_sphericalUnitVec (n : ℕ) [NeZero n] (φ : Fin (n - 1) → ℝ) :
    ‖sphericalUnitVec n φ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp_rw [Real.norm_eq_abs, sq_abs]
  rw [sum_sq_sphericalUnitVec, Real.sqrt_one]

theorem sphericalUnitVec_mem_sphere (n : ℕ) [NeZero n] (φ : Fin (n - 1) → ℝ) :
    sphericalUnitVec n φ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by simp

/-- Euclidean squared-coordinate identity $x_1^2 + \cdots + x_n^2 = r^2$ (Eq. 2.2). -/
theorem sum_sq_sphericalCoordMap (n : ℕ) [NeZero n] (r : ℝ) (φ : Fin (n - 1) → ℝ) :
    ∑ i : Fin n, (sphericalCoordMap n r φ i) ^ 2 = r ^ 2 := by
  simp_rw [sphericalCoordMap_def, PiLp.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [sum_sq_sphericalUnitVec, mul_one]

@[simp]
theorem norm_sphericalCoordMap (n : ℕ) [NeZero n] (r : ℝ) (φ : Fin (n - 1) → ℝ) :
    ‖sphericalCoordMap n r φ‖ = |r| := by
  rw [sphericalCoordMap_def, norm_smul, Real.norm_eq_abs, norm_sphericalUnitVec, mul_one]

/-- Standard angular box $[0, \pi]^{n-2} \times [0, 2\pi)$ for spherical coordinates. -/
def sphericalAngleBox (n : ℕ) : Set (Fin (n - 1) → ℝ) :=
  {φ | ∀ j : Fin (n - 1),
    if j.1 + 1 < n - 1 then φ j ∈ Icc 0 Real.pi else φ j ∈ Ico 0 (2 * Real.pi)}

/-- Open angular chart $(0, \pi)^{n-2} \times (0, 2\pi)$ where spherical coordinates are
smooth and injective. -/
def sphericalOpenAngleBox (n : ℕ) : Set (Fin (n - 1) → ℝ) :=
  {φ | ∀ j : Fin (n - 1),
    if j.1 + 1 < n - 1 then φ j ∈ Ioo 0 Real.pi else φ j ∈ Ioo 0 (2 * Real.pi)}

theorem sphericalOpenAngleBox_subset_sphericalAngleBox (n : ℕ) :
    sphericalOpenAngleBox n ⊆ sphericalAngleBox n := fun _ hφ j ↦ by
  have hj := hφ j; split_ifs at hj ⊢; exacts [Ioo_subset_Icc_self hj, Ioo_subset_Ico_self hj]

private theorem zero_mem_sphericalAngleBox (n : ℕ) :
    (0 : Fin (n - 1) → ℝ) ∈ sphericalAngleBox n := fun j ↦ by
  change if j.1 + 1 < n - 1 then (0 : ℝ) ∈ Icc 0 Real.pi else (0 : ℝ) ∈ Ico 0 (2 * Real.pi)
  split_ifs; exacts [⟨le_rfl, Real.pi_pos.le⟩, ⟨le_rfl, by positivity⟩]

private theorem exists_angle_two_dim (x y : ℝ) (hr : x ^ 2 + y ^ 2 = 1) :
    ∃ θ ∈ Ico 0 (2 * Real.pi), Real.cos θ = x ∧ Real.sin θ = y := by
  let z : ℂ := ⟨x, y⟩
  have hz_norm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, show x * x + y * y = 1 by linear_combination hr,
      Real.sqrt_one]
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (hz_norm.symm ▸ one_ne_zero)
  have hz_cos : Real.cos z.arg = x := by simpa [hz_norm] using Complex.cos_arg hz_ne
  have hz_sin : Real.sin z.arg = y := by simpa [hz_norm] using Complex.sin_arg z
  by_cases hnonneg : 0 ≤ z.arg
  · exact ⟨z.arg, ⟨hnonneg, by linarith [Complex.arg_le_pi z, Real.pi_pos]⟩, hz_cos, hz_sin⟩
  · have hlt := not_le.mp hnonneg
    refine ⟨z.arg + 2 * Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩, ?_, ?_⟩
    · rw [Real.cos_add_two_pi, hz_cos]
    · rw [Real.sin_add_two_pi, hz_sin]

/-- For $n \ge 2$, spherical coordinates with $r \ge 0$ and $\phi \in [0, \pi]^{n-2} \times
[0, 2\pi)$ cover all of $\mathbb{R}^n$. -/
theorem exists_sphericalCoordMap_eq {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ r ≥ 0, ∃ φ ∈ sphericalAngleBox n, sphericalCoordMap n r φ = x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  induction m with
  | zero =>
    by_cases hx : x = 0
    · exact ⟨0, le_rfl, 0, zero_mem_sphericalAngleBox 2, by simp [hx, sphericalCoordMap_def]⟩
    · have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hsq : (x 0 / ‖x‖) ^ 2 + (x 1 / ‖x‖) ^ 2 = 1 := by
        have hsum : (x 0) ^ 2 + (x 1) ^ 2 = ‖x‖ ^ 2 := by
          simpa [Fin.sum_univ_two] using (EuclideanSpace.norm_sq_eq x).symm
        field_simp [hr_pos.ne']; exact hsum
      obtain ⟨θ, hθ, hcos, hsin⟩ := exists_angle_two_dim (x 0 / ‖x‖) (x 1 / ‖x‖) hsq
      refine ⟨‖x‖, hr_pos.le, fun _ ↦ θ, fun j ↦ by fin_cases j; simpa [sphericalAngleBox] using hθ,
        ?_⟩
      ext i; fin_cases i
      · simp [sphericalCoordMap_apply, hcos, mul_div_cancel₀ _ hr_pos.ne']
      · simp [sphericalCoordMap_apply, hsin, mul_div_cancel₀ _ hr_pos.ne']
  | succ m ih =>
    by_cases hx : x = 0
    · exact ⟨0, le_rfl, 0, zero_mem_sphericalAngleBox (m + 3), by simp [hx, sphericalCoordMap_def]⟩
    · have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let xTail : EuclideanSpace ℝ (Fin (m + 2)) := WithLp.toLp 2 fun k ↦ x k.succ
      have hsum : (x 0) ^ 2 + ‖xTail‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq x, Fin.sum_univ_succ, EuclideanSpace.norm_sq_eq xTail]
        simp [xTail]
      have hdiv : x 0 / ‖x‖ ∈ Icc (-1 : ℝ) 1 := by
        rw [mem_Icc, div_le_iff₀ hr_pos, le_div_iff₀ hr_pos]
        exact ⟨by nlinarith [sq_nonneg ‖xTail‖, sq_nonneg (x 0 + ‖x‖)],
          by nlinarith [sq_nonneg ‖xTail‖, sq_nonneg (x 0 - ‖x‖)]⟩
      let φ₀ : ℝ := Real.arccos (x 0 / ‖x‖)
      have hcos₀ : ‖x‖ * Real.cos φ₀ = x 0 := by
        rw [Real.cos_arccos hdiv.1 hdiv.2, mul_div_cancel₀ _ hr_pos.ne']
      have hsin₀ : ‖x‖ * Real.sin φ₀ = ‖xTail‖ := by
        rw [Real.sin_arccos, show 1 - (x 0 / ‖x‖) ^ 2 = (‖xTail‖ / ‖x‖) ^ 2 by
          field_simp [hr_pos.ne']; linarith,
          Real.sqrt_sq (div_nonneg (norm_nonneg _) hr_pos.le), mul_div_cancel₀ _ hr_pos.ne']
      obtain ⟨r', hr'0, φTail, hφTail, hTail_eq⟩ := ih (by omega) xTail
      have hr'_eq : r' = ‖xTail‖ := by
        simpa [norm_sphericalCoordMap, abs_of_nonneg hr'0] using congrArg norm hTail_eq
      refine ⟨‖x‖, hr_pos.le, Fin.cons φ₀ φTail, ?_, ?_⟩
      · intro j; refine Fin.cases ?_ (fun k ↦ ?_) j
        · exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
        · have hk := hφTail k
          change if k.1 + 1 < m + 1 then φTail k ∈ Icc 0 Real.pi
            else φTail k ∈ Ico 0 (2 * Real.pi) at hk
          change if k.1 + 1 + 1 < m + 2 then φTail k ∈ Icc 0 Real.pi
            else φTail k ∈ Ico 0 (2 * Real.pi)
          by_cases hlt : k.1 + 1 < m + 1
          · have hlt' : k.1 + 1 + 1 < m + 2 := by omega
            simpa [hlt, hlt'] using hk
          · have hlt' : ¬ k.1 + 1 + 1 < m + 2 := by omega
            simpa [hlt, hlt'] using hk
      · ext i; refine Fin.cases ?_ (fun k ↦ ?_) i
        · rw [sphericalCoordMap_def, PiLp.smul_apply, smul_eq_mul, sphericalUnitVec_add_two_zero,
            Fin.cons_zero, hcos₀]
        · have hk := congrArg (fun v : EuclideanSpace ℝ (Fin (m + 2)) ↦ v k) hTail_eq
          simp only [sphericalCoordMap_def, PiLp.smul_apply, smul_eq_mul,
            sphericalUnitVec_add_two_succ, Fin.cons_zero] at hk ⊢
          have hcons : Fin.cons φ₀ φTail ∘ Fin.succ = φTail := funext fun _ ↦ rfl
          rw [hcons, ← mul_assoc, hsin₀, ← hr'_eq]; exact hk

private theorem eq_of_cos_eq_and_sin_eq {α β : ℝ} (hα : α ∈ Ico 0 (2 * Real.pi))
    (hβ : β ∈ Ico 0 (2 * Real.pi)) (hcos : Real.cos α = Real.cos β)
    (hsin : Real.sin α = Real.sin β) : α = β := by
  have hexp : Complex.exp (α * Complex.I) = Complex.exp (β * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    exact congrArg₂ (fun a b : ℂ ↦ a + b * Complex.I)
      (by exact_mod_cast hcos) (by exact_mod_cast hsin)
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hk_re : α = β + (k : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat] at him
    linarith
  have hpi : 0 < 2 * Real.pi := by positivity
  have hk_lt : (k : ℝ) < 1 := (mul_lt_mul_iff_left₀ hpi).mp (by linarith [hα.2, hβ.1])
  have hk_gt : (-1 : ℝ) < (k : ℝ) := (mul_lt_mul_iff_left₀ hpi).mp (by linarith [hα.1, hβ.2])
  have hk0 : k = 0 := by
    have h1 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
    have h2 : k < 1 := by exact_mod_cast hk_lt
    omega
  subst hk0; simpa using hk_re

/-- On $(0, \infty) \times (0, \pi)^{n-2} \times (0, 2\pi)$, spherical coordinates are
injective ("covers $\mathbb{R}^n$ once"). -/
theorem injOn_sphericalCoordMap (n : ℕ) [NeZero n] :
    InjOn (fun p : ℝ × (Fin (n - 1) → ℝ) ↦ sphericalCoordMap n p.1 p.2)
      (Ioi 0 ×ˢ sphericalOpenAngleBox n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel (NeZero.one_le)).symm⟩
  induction k with
  | zero =>
    rintro ⟨r₁, φ₁⟩ ⟨_, _⟩ ⟨r₂, φ₂⟩ ⟨_, _⟩ heq
    have hr : r₁ = r₂ := by
      simpa [sphericalCoordMap_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    ext1; exacts [hr, funext fun j ↦ Fin.elim0 j]
  | succ m ih =>
    rintro ⟨r₁, φ₁⟩ ⟨hr₁, hφ₁⟩ ⟨r₂, φ₂⟩ ⟨hr₂, hφ₂⟩ heq
    have hr : r₁ = r₂ := by
      simpa [norm_sphericalCoordMap, abs_of_pos hr₁, abs_of_pos hr₂] using congrArg norm heq
    subst hr
    rcases m with _ | m
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
      simp only [sphericalCoordMap_apply] at h0 h1
      have hφ0 := eq_of_cos_eq_and_sin_eq
        (Ioo_subset_Ico_self (by simpa [sphericalOpenAngleBox] using hφ₁ 0))
        (Ioo_subset_Ico_self (by simpa [sphericalOpenAngleBox] using hφ₂ 0))
        (mul_left_cancel₀ hr₁.ne' (by simpa using h0))
        (mul_left_cancel₀ hr₁.ne' (by simpa using h1))
      ext1; exacts [rfl, funext fun j ↦ by fin_cases j; exact hφ0]
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (m + 3)) ↦ v 0) heq
      simp only [sphericalCoordMap_def, PiLp.smul_apply, smul_eq_mul,
        sphericalUnitVec_add_two_zero] at h0
      let z0 : Fin (m + 2) := 0
      have hφ₁0 : φ₁ z0 ∈ Ioo 0 Real.pi := by simpa [sphericalOpenAngleBox, z0] using hφ₁ z0
      have hφ₂0 : φ₂ z0 ∈ Ioo 0 Real.pi := by simpa [sphericalOpenAngleBox, z0] using hφ₂ z0
      have hφ0 : φ₁ z0 = φ₂ z0 := Real.injOn_cos (Ioo_subset_Icc_self hφ₁0)
        (Ioo_subset_Icc_self hφ₂0) (mul_left_cancel₀ hr₁.ne' h0)
      have hsin_pos : 0 < Real.sin (φ₁ z0) := Real.sin_pos_of_pos_of_lt_pi hφ₁0.1 hφ₁0.2
      have htail_eq : sphericalCoordMap (m + 2) (r₁ * Real.sin (φ₁ z0)) (φ₁ ∘ Fin.succ) =
          sphericalCoordMap (m + 2) (r₁ * Real.sin (φ₁ z0)) (φ₂ ∘ Fin.succ) := by
        ext k; have hk := congrArg (fun v : EuclideanSpace ℝ (Fin (m + 3)) ↦ v k.succ) heq
        simp only [sphericalCoordMap_def, PiLp.smul_apply, smul_eq_mul,
          sphericalUnitVec_add_two_succ, ← mul_assoc] at hk ⊢
        rwa [← hφ0] at hk
      have htail : ∀ {ψ : Fin (m + 2) → ℝ},
          ψ ∈ sphericalOpenAngleBox (m + 3) → ψ ∘ Fin.succ ∈ sphericalOpenAngleBox (m + 2) := by
        intro ψ hψ k; have hk := hψ k.succ
        change if k.1 + 1 + 1 < m + 2 then ψ k.succ ∈ Ioo 0 Real.pi
          else ψ k.succ ∈ Ioo 0 (2 * Real.pi) at hk
        change if k.1 + 1 < m + 1 then ψ k.succ ∈ Ioo 0 Real.pi
          else ψ k.succ ∈ Ioo 0 (2 * Real.pi)
        by_cases hlt : k.1 + 1 < m + 1
        · have hlt' : k.1 + 1 + 1 < m + 2 := by omega
          simpa [hlt, hlt'] using hk
        · have hlt' : ¬ k.1 + 1 + 1 < m + 2 := by omega
          simpa [hlt, hlt'] using hk
      have hp1 : (r₁ * Real.sin (φ₁ z0), φ₁ ∘ Fin.succ) ∈ Ioi 0 ×ˢ sphericalOpenAngleBox (m + 2) :=
        ⟨mul_pos hr₁ hsin_pos, htail hφ₁⟩
      have hp2 : (r₁ * Real.sin (φ₁ z0), φ₂ ∘ Fin.succ) ∈ Ioi 0 ×ˢ sphericalOpenAngleBox (m + 2) :=
        ⟨mul_pos hr₁ hsin_pos, htail hφ₂⟩
      have hih := ih hp1 hp2 htail_eq
      ext1; exacts [rfl, funext fun j ↦ Fin.cases hφ0 (congrFun (congrArg Prod.snd hih)) j]

/-! ### Section 2.1: Spherical Jacobian determinant and solid angle element (Eqs. 2.3--2.5) -/

/-- Solid-angle differential weight
$\sin^{n-2}\phi_1 \sin^{n-3}\phi_2 \cdots \sin\phi_{n-2}$ (Eq. 2.4). -/
def sphericalSolidAngleWeight (n : ℕ) (φ : Fin (n - 1) → ℝ) : ℝ :=
  ∏ j : Fin (n - 1), if j.1 + 1 < n - 1 then Real.sin (φ j) ^ (n - 2 - j.1) else 1

theorem sphericalSolidAngleWeight_def (n : ℕ) (φ : Fin (n - 1) → ℝ) :
    sphericalSolidAngleWeight n φ =
      ∏ j : Fin (n - 1), if j.1 + 1 < n - 1 then Real.sin (φ j) ^ (n - 2 - j.1) else 1 := by rfl

@[simp]
theorem sphericalSolidAngleWeight_one (φ : Fin 0 → ℝ) : sphericalSolidAngleWeight 1 φ = 1 := by
  simp [sphericalSolidAngleWeight]

@[simp]
theorem sphericalSolidAngleWeight_two (φ : Fin 1 → ℝ) : sphericalSolidAngleWeight 2 φ = 1 := by
  simp [sphericalSolidAngleWeight]

theorem sphericalSolidAngleWeight_nonneg {n : ℕ} {φ : Fin (n - 1) → ℝ}
    (hφ : φ ∈ sphericalAngleBox n) : 0 ≤ sphericalSolidAngleWeight n φ := by
  rw [sphericalSolidAngleWeight_def]
  refine Finset.prod_nonneg fun j _ ↦ ?_
  have hj := hφ j
  change if j.1 + 1 < n - 1 then φ j ∈ Icc 0 Real.pi else φ j ∈ Ico 0 (2 * Real.pi) at hj
  split_ifs with hlt
  · simp only [hlt, ↓reduceIte] at hj
    exact pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hj.1 hj.2) _
  · exact zero_le_one

/-- Tuple-valued spherical coordinate chart on `EuclideanSpace ℝ (Fin (n + 1))` (Eq. 2.3). -/
def sphericalCoordTuple (n : ℕ) (p : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  sphericalCoordMap (n + 1) (p 0) (fun j ↦ p j.succ)

@[simp]
theorem sphericalCoordTuple_apply (n : ℕ) (p : EuclideanSpace ℝ (Fin (n + 1)))
    (i : Fin (n + 1)) :
    sphericalCoordTuple n p i = sphericalCoordMap (n + 1) (p 0) (fun j ↦ p j.succ) i := by rfl

private def polarAt {N : ℕ} (i₀ i₁ : Fin N) (p : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun k ↦
    if k = i₀ then p i₀ * Real.cos (p i₁)
    else if k = i₁ then p i₀ * Real.sin (p i₁) else p k

private def polarAtDeriv {N : ℕ} (i₀ i₁ : Fin N) (p : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  let d₀ := Real.cos (p i₁) • EuclideanSpace.proj i₀ -
    (p i₀ * Real.sin (p i₁)) • EuclideanSpace.proj i₁
  let d₁ := Real.sin (p i₁) • EuclideanSpace.proj i₀ +
    (p i₀ * Real.cos (p i₁)) • EuclideanSpace.proj i₁
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun k ↦
      if k = i₀ then d₀ else if k = i₁ then d₁ else EuclideanSpace.proj k

private theorem hasFDerivAt_polarAt {N : ℕ} {i₀ i₁ : Fin N} (hne : i₀ ≠ i₁)
    (p : EuclideanSpace ℝ (Fin N)) : HasFDerivAt (polarAt i₀ i₁) (polarAtDeriv i₀ i₁ p) p := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  intro k; rw [hasFDerivWithinAt_univ]
  by_cases hk0 : k = i₀
  · subst hk0
    rw [show (fun x : EuclideanSpace ℝ (Fin N) ↦ polarAt k i₁ x k) =
      fun x ↦ x k * Real.cos (x i₁) from funext fun _ ↦ by simp [polarAt]]
    refine ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.mul
      ((Real.hasDerivAt_cos (p i₁)).comp_hasFDerivAt p
        (EuclideanSpace.proj i₁).hasFDerivAt)).congr_fderiv ?_
    ext v; simp [polarAtDeriv, PiLp.proj_apply, EuclideanSpace.proj]; ring
  · by_cases hk1 : k = i₁
    · subst hk1
      rw [show (fun x : EuclideanSpace ℝ (Fin N) ↦ polarAt i₀ k x k) =
        fun x ↦ x i₀ * Real.sin (x k) from funext fun _ ↦ by simp [polarAt, hk0]]
      refine ((EuclideanSpace.proj (𝕜 := ℝ) i₀).hasFDerivAt.mul
        ((Real.hasDerivAt_sin (p k)).comp_hasFDerivAt p
          (EuclideanSpace.proj k).hasFDerivAt)).congr_fderiv ?_
      ext v; simp [polarAtDeriv, hk0, PiLp.proj_apply, EuclideanSpace.proj]; ring
    · rw [show (fun x : EuclideanSpace ℝ (Fin N) ↦ polarAt i₀ i₁ x k) = fun x ↦ x k
        from funext fun _ ↦ by simp [polarAt, hk0, hk1]]
      refine (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.congr_fderiv ?_
      ext v; simp [polarAtDeriv, hk0, hk1, PiLp.proj_apply, EuclideanSpace.proj]

private theorem clm_det_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E →L[ℝ] E) : (A ∘L B).det = A.det * B.det :=
  LinearMap.det_comp (A : E →ₗ[ℝ] E) (B : E →ₗ[ℝ] E)

private theorem det_fderiv_polarAt {N : ℕ} {i₀ i₁ : Fin N} (hne : i₀ ≠ i₁)
    (p : EuclideanSpace ℝ (Fin N)) : (fderiv ℝ (polarAt i₀ i₁) p).det = p i₀ := by
  rw [(hasFDerivAt_polarAt hne p).fderiv, ContinuousLinearMap.det]
  let σ : Fin 2 ⊕ {k : Fin N // k ≠ i₀ ∧ k ≠ i₁} ≃ Fin N :=
    { toFun := fun | Sum.inl 0 => i₀ | Sum.inl 1 => i₁ | Sum.inr k => k.1
      invFun := fun y ↦ if h0 : y = i₀ then Sum.inl 0 else if h1 : y = i₁ then Sum.inl 1
        else Sum.inr ⟨y, h0, h1⟩
      left_inv := fun s ↦ by
        rcases s with (i | ⟨k, hk0, hk1⟩); · fin_cases i <;> simp [hne.symm]
        · simp [hk0, hk1]
      right_inv := fun y ↦ by
        by_cases h0 : y = i₀ <;> by_cases h1 : y = i₁ <;> simp [h0, h1, hne.symm] }
  let e : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] (Fin 2 ⊕ {k : Fin N // k ≠ i₀ ∧ k ≠ i₁} → ℝ) :=
    { toFun := fun v s ↦ v (σ s), invFun := fun w ↦ WithLp.toLp 2 fun y ↦ w (σ.symm y)
      left_inv := fun v ↦ by ext y; simp
      right_inv := fun w ↦ by ext s; simp
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [← LinearMap.det_conj (polarAtDeriv i₀ i₁ p : _ →ₗ[ℝ] _) e, ← LinearMap.det_toMatrix']
  have hσ0 : σ.symm i₀ = Sum.inl 0 := σ.symm_apply_apply (Sum.inl 0)
  have hσ1 : σ.symm i₁ = Sum.inl 1 := σ.symm_apply_apply (Sum.inl 1)
  have happ : ∀ r c, LinearMap.toMatrix' (e.toLinearMap ∘ₗ (polarAtDeriv i₀ i₁ p).toLinearMap ∘ₗ
      e.symm.toLinearMap) r c =
      (let δ : Fin 2 ⊕ {k : Fin N // k ≠ i₀ ∧ k ≠ i₁} → ℝ := Pi.single c 1
       if σ r = i₀ then Real.cos (p i₁) * δ (Sum.inl 0) -
          (p i₀ * Real.sin (p i₁)) * δ (Sum.inl 1)
       else if σ r = i₁ then Real.sin (p i₁) * δ (Sum.inl 0) +
          (p i₀ * Real.cos (p i₁)) * δ (Sum.inl 1)
       else δ r) := fun r c ↦ by
    have he : ∀ v s, e v s = v (σ s) := fun _ _ ↦ rfl
    have he_symm : ∀ w, e.symm w = WithLp.toLp 2 fun y ↦ w (σ.symm y) := fun _ ↦ rfl
    rw [LinearMap.toMatrix'_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, ContinuousLinearMap.coe_coe, he, he_symm]
    simp only [polarAtDeriv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply, WithLp.ofLp_toLp]
    by_cases hr0 : σ r = i₀
    · simp [hr0, EuclideanSpace.proj, hσ0, hσ1]
    · by_cases hr1 : σ r = i₁
      · simp [hne.symm, hr1, EuclideanSpace.proj, hσ0, hσ1]
      · simp [hr0, hr1, EuclideanSpace.proj]
  have hmat : LinearMap.toMatrix' (e.toLinearMap ∘ₗ (polarAtDeriv i₀ i₁ p).toLinearMap ∘ₗ
      e.symm.toLinearMap) = Matrix.fromBlocks
        !![Real.cos (p i₁), -(p i₀ * Real.sin (p i₁));
          Real.sin (p i₁), p i₀ * Real.cos (p i₁)] 0 0 1 := by
    ext r c; rw [happ]; dsimp only
    rcases r with (ri | ⟨rk, hrk0, hrk1⟩) <;> rcases c with (ci | ⟨ck, hck0, hck1⟩)
    · fin_cases ri <;> fin_cases ci <;>
        simp [show σ (Sum.inl 0) = i₀ from rfl, show σ (Sum.inl 1) = i₁ from rfl, hne.symm]
    · fin_cases ri <;>
        simp [show σ (Sum.inl 0) = i₀ from rfl, show σ (Sum.inl 1) = i₁ from rfl, hne.symm]
    · fin_cases ci <;>
        simp [show σ (Sum.inr ⟨rk, hrk0, hrk1⟩) = rk from rfl, hrk0, hrk1]
    · simp [show σ (Sum.inr ⟨rk, hrk0, hrk1⟩) = rk from rfl, hrk0, hrk1, Pi.single_apply,
        Matrix.one_apply]
  rw [hmat, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  linear_combination p i₀ * Real.cos_sq_add_sin_sq (p i₁)

private def polarChain (m : ℕ) : (s : ℕ) → s ≤ m →
    EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))
  | 0, _, p => p
  | s + 1, hs, p => polarAt ⟨s, by omega⟩ ⟨s + 1, by omega⟩ (polarChain m s (by omega) p)

private theorem polarChain_apply (m s : ℕ) (hs : s ≤ m)
    (p : EuclideanSpace ℝ (Fin (m + 1))) (k : Fin (m + 1)) :
    polarChain m s hs p k =
      if h : k.1 < s then
        p 0 * ((∏ j : Fin m with j.1 < k.1, Real.sin (p j.succ)) *
          Real.cos (p ⟨k.1 + 1, by omega⟩))
      else if k.1 = s then p 0 * ∏ j : Fin m with j.1 < s, Real.sin (p j.succ)
      else p k := by
  induction s generalizing k with
  | zero =>
    by_cases hk : k.1 = 0
    · have hk0 : k = 0 := Fin.ext hk; rw [hk0]; simp [polarChain]
    · simp [polarChain, hk]
  | succ s ih =>
    simp only [polarChain, polarAt, WithLp.ofLp_toLp]
    have hih_s := ih (by omega) ⟨s, by omega⟩
    have hih_s1 := ih (by omega) ⟨s + 1, by omega⟩
    have hih_k := ih (by omega) k
    simp only [lt_self_iff_false, ↓reduceDIte, ↓reduceIte] at hih_s
    have hns1 : ¬ s + 1 < s := by omega
    have hnes1 : s + 1 ≠ s := by omega
    simp only [hns1, hnes1, ↓reduceDIte, ↓reduceIte] at hih_s1
    by_cases hlt : k.1 < s
    · have hne0 : k ≠ ⟨s, by omega⟩ := Fin.ne_of_val_ne (by simp; omega)
      have hne1 : k ≠ ⟨s + 1, by omega⟩ := Fin.ne_of_val_ne (by simp; omega)
      have hlt1 : k.1 < s + 1 := by omega
      simp [hne0, hne1, hlt, hlt1, hih_k]
    · by_cases heq0 : k.1 = s
      · have hk0 : k = ⟨s, by omega⟩ := Fin.ext heq0
        have hlt1 : s < s + 1 := Nat.lt_succ_self s
        rw [hk0]; simp [hlt1, hih_s, hih_s1, mul_assoc]
      · by_cases heq1 : k.1 = s + 1
        · have hk1 : k = ⟨s + 1, by omega⟩ := Fin.ext heq1
          have hne0 : (⟨s + 1, by omega⟩ : Fin (m + 1)) ≠ ⟨s, by omega⟩ :=
            Fin.ne_of_val_ne (by simp)
          rw [hk1]; simp only [hne0, ↓reduceIte, lt_self_iff_false, ↓reduceDIte]
          rw [hih_s, hih_s1, mul_assoc]; congr 1
          have hset : ({j : Fin m | j.1 < s + 1} : Finset _) =
              insert ⟨s, by omega⟩ ({j : Fin m | j.1 < s} : Finset _) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]; omega
          rw [hset, Finset.prod_insert (by simp)]; exact mul_comm _ _
        · have hne0 : k ≠ ⟨s, by omega⟩ := Fin.ne_of_val_ne (by simp; omega)
          have hne1 : k ≠ ⟨s + 1, by omega⟩ := Fin.ne_of_val_ne (by simp; omega)
          have hnlt1 : ¬ k.1 < s + 1 := by omega
          simp [hne0, hne1, hlt, heq0, heq1, hnlt1, hih_k]

private theorem differentiable_polarChain (m s : ℕ) (hs : s ≤ m) :
    Differentiable ℝ (polarChain m s hs) := by
  induction s with
  | zero => exact differentiable_id
  | succ s ih =>
    have hne : (⟨s, by omega⟩ : Fin (m + 1)) ≠ ⟨s + 1, by omega⟩ :=
      Fin.ne_of_val_ne (by simp)
    exact Differentiable.comp (fun q ↦ (hasFDerivAt_polarAt hne q).differentiableAt) (ih (by omega))

private theorem det_fderiv_polarChain (m s : ℕ) (hs : s ≤ m)
    (p : EuclideanSpace ℝ (Fin (m + 1))) :
    (fderiv ℝ (polarChain m s hs) p).det =
      p 0 ^ s * ∏ j : Fin m, if j.1 + 1 < s then Real.sin (p j.succ) ^ (s - 1 - j.1) else 1 := by
  induction s with
  | zero => simp [polarChain, ContinuousLinearMap.det]
  | succ s ih =>
    have hne : (⟨s, by omega⟩ : Fin (m + 1)) ≠ ⟨s + 1, by omega⟩ :=
      Fin.ne_of_val_ne (by simp)
    have hcomp : polarChain m (s + 1) hs =
        polarAt ⟨s, by omega⟩ ⟨s + 1, by omega⟩ ∘ polarChain m s (by omega) := rfl
    rw [hcomp, fderiv_comp p (hasFDerivAt_polarAt hne _).differentiableAt
      (differentiable_polarChain m s (by omega) p), clm_det_comp,
      det_fderiv_polarAt hne, ih (by omega), polarChain_apply]
    simp only [lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
    have hprod_eq : (∏ j : Fin m with j.1 < s, Real.sin (p j.succ)) *
        (∏ j : Fin m, if j.1 + 1 < s then Real.sin (p j.succ) ^ (s - 1 - j.1) else 1) =
        ∏ j : Fin m, if j.1 + 1 < s + 1 then Real.sin (p j.succ) ^ (s - j.1) else 1 := by
      rw [Finset.prod_filter, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases h1 : j.1 + 1 < s
      · have h2 : j.1 < s := by omega
        have h3 : j.1 + 1 < s + 1 := by omega
        have hexp : s - j.1 = (s - 1 - j.1) + 1 := by omega
        simp [h1, h2, h3, hexp, pow_succ']
      · by_cases h2 : j.1 < s
        · have h3 : j.1 + 1 < s + 1 := by omega
          have hexp : s - j.1 = 1 := by omega
          simp [h1, h2, h3, hexp]
        · have h3 : ¬ j.1 + 1 < s + 1 := by omega
          simp [h1, h2, h3]
    rw [show (p 0 * ∏ j : Fin m with j.1 < s, Real.sin (p j.succ)) *
        (p 0 ^ s * ∏ j : Fin m, if j.1 + 1 < s then Real.sin (p j.succ) ^ (s - 1 - j.1) else 1) =
      p 0 ^ (s + 1) * ((∏ j : Fin m with j.1 < s, Real.sin (p j.succ)) *
        ∏ j : Fin m, if j.1 + 1 < s then Real.sin (p j.succ) ^ (s - 1 - j.1) else 1) by ring,
      hprod_eq]; rfl

private theorem sphericalCoordTuple_eq_polarChain (n : ℕ) :
    sphericalCoordTuple n = polarChain n n le_rfl := by
  ext p i; rw [polarChain_apply, sphericalCoordTuple_apply, sphericalCoordMap_apply]
  by_cases hi : i.1 < n
  · simp [hi, Fin.succ]
  · have hi_eq : i.1 = n := by omega
    simp [hi_eq]

theorem differentiable_sphericalCoordTuple (n : ℕ) : Differentiable ℝ (sphericalCoordTuple n) :=
  sphericalCoordTuple_eq_polarChain n ▸ differentiable_polarChain n n le_rfl

/-- Exact Jacobian determinant for $n$-dimensional spherical coordinates (Eq. 2.3). -/
theorem det_fderiv_sphericalCoordTuple (n : ℕ) (p : EuclideanSpace ℝ (Fin (n + 1))) :
    (fderiv ℝ (sphericalCoordTuple n) p).det =
      p 0 ^ n * sphericalSolidAngleWeight (n + 1) (fun j ↦ p j.succ) := by
  rw [sphericalCoordTuple_eq_polarChain, det_fderiv_polarChain, sphericalSolidAngleWeight_def]; rfl

/-- Absolute Jacobian determinant of $n$-dimensional spherical coordinates (Eq. 2.3). -/
theorem abs_det_fderiv_sphericalCoordTuple (n : ℕ) (p : EuclideanSpace ℝ (Fin (n + 1))) :
    |(fderiv ℝ (sphericalCoordTuple n) p).det| =
      |p 0| ^ n * |sphericalSolidAngleWeight (n + 1) (fun j ↦ p j.succ)| := by
  rw [det_fderiv_sphericalCoordTuple, abs_mul, abs_pow]

/-- Nonnegative Jacobian determinant on $r \ge 0$ and $\phi \in [0, \pi]^{n-1} \times [0, 2\pi)$
(Eqs. 2.3, 2.5). -/
theorem abs_det_fderiv_sphericalCoordTuple_of_mem_angleBox {n : ℕ}
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hr : 0 ≤ p 0)
    (hφ : (fun j ↦ p j.succ) ∈ sphericalAngleBox (n + 1)) :
    |(fderiv ℝ (sphericalCoordTuple n) p).det| =
      p 0 ^ n * sphericalSolidAngleWeight (n + 1) (fun j ↦ p j.succ) := by
  rw [abs_det_fderiv_sphericalCoordTuple, abs_of_nonneg hr,
    abs_of_nonneg (sphericalSolidAngleWeight_nonneg hφ)]

/-- Open spherical coordinate domain $(0, \infty) \times (0, \pi)^{n-1} \times (0, 2\pi)$. -/
def sphericalOpenChart (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {p | 0 < p 0 ∧ (fun j ↦ p j.succ) ∈ sphericalOpenAngleBox (n + 1)}

private theorem isOpen_sphericalOpenChart (n : ℕ) : IsOpen (sphericalOpenChart n) := by
  rw [show sphericalOpenChart n = {p : EuclideanSpace ℝ (Fin (n + 1)) | 0 < p 0} ∩
      {p | (fun j ↦ p j.succ) ∈ sphericalOpenAngleBox (n + 1)} from rfl]
  refine (isOpen_lt continuous_const
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous).inter ?_
  have heq : {p : EuclideanSpace ℝ (Fin (n + 1)) |
      (fun j ↦ p j.succ) ∈ sphericalOpenAngleBox (n + 1)} =
      ⋂ j : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) j.succ) ⁻¹'
        if j.1 + 1 < n then Ioo 0 Real.pi else Ioo 0 (2 * Real.pi) := by
    ext p; simp only [sphericalOpenAngleBox, mem_iInter, mem_preimage]
    exact forall_congr' fun j ↦ by split_ifs <;> first | rfl | omega
  rw [heq]; refine isOpen_iInter_of_finite fun j ↦ ?_
  split_ifs <;> exact isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) j.succ).continuous

private theorem injOn_sphericalCoordTuple (n : ℕ) :
    InjOn (sphericalCoordTuple n) (sphericalOpenChart n) := fun p₁ hp₁ p₂ hp₂ heq ↦ by
  have q₁ : (p₁ 0, fun j ↦ p₁ j.succ) ∈ Ioi 0 ×ˢ sphericalOpenAngleBox (n + 1) := ⟨hp₁.1, hp₁.2⟩
  have q₂ : (p₂ 0, fun j ↦ p₂ j.succ) ∈ Ioi 0 ×ˢ sphericalOpenAngleBox (n + 1) := ⟨hp₂.1, hp₂.2⟩
  have hinj := injOn_sphericalCoordMap (n + 1) q₁ q₂ heq
  ext i; exact Fin.cases (congrArg Prod.fst hinj) (congrFun (congrArg Prod.snd hinj)) i

private theorem ae_compl_image_sphericalOpenChart (m : ℕ) :
    volume ((sphericalCoordTuple (m + 1) '' sphericalOpenChart (m + 1))ᶜ) = 0 := by
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 2))) :=
    LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last (m + 1))).toLinearMap
  have hH_ne : H ≠ ⊤ := fun htop ↦ by
    have hmem : EuclideanSpace.single (Fin.last (m + 1)) (1 : ℝ) ∈ H := htop ▸ Submodule.mem_top
    simp [H, EuclideanSpace.proj] at hmem
  have hsub : (sphericalCoordTuple (m + 1) '' sphericalOpenChart (m + 1))ᶜ ⊆ (H : Set _) := by
    intro x hx; change x (Fin.last (m + 1)) = 0; by_contra hlast
    obtain ⟨r, hr, φ, hφ, rfl⟩ := exists_sphericalCoordMap_eq (by omega) x
    simp only [sphericalCoordMap_apply, Fin.val_last, Nat.add_sub_cancel, lt_self_iff_false,
      ↓reduceDIte, mul_one] at hlast
    have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm (left_ne_zero_of_mul hlast))
    have hprod_ne := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hlast)
    refine hx ⟨WithLp.toLp 2 (Fin.cons r φ), ⟨hr_pos, fun j ↦ ?_⟩, ?_⟩
    · have hsin_ne : Real.sin (φ j) ≠ 0 :=
        hprod_ne j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, j.isLt⟩)
      have hj := hφ j
      change if j.1 + 1 < m + 1 then φ j ∈ Icc 0 Real.pi else φ j ∈ Ico 0 (2 * Real.pi) at hj
      change if j.1 + 1 < m + 1 then φ j ∈ Ioo 0 Real.pi else φ j ∈ Ioo 0 (2 * Real.pi)
      split_ifs at hj ⊢
      · exact ⟨lt_of_le_of_ne hj.1 fun h0 ↦ hsin_ne (by simp [← h0]),
          lt_of_le_of_ne hj.2 fun hpi ↦ hsin_ne (by simp [hpi])⟩
      · exact ⟨lt_of_le_of_ne hj.1 fun h0 ↦ hsin_ne (by simp [← h0]), hj.2⟩
    · ext i; simp [sphericalCoordTuple_apply]
  exact measure_mono_null hsub (Measure.addHaar_submodule volume H hH_ne)

/-- Polar volume decomposition $d_{n+1}V = r^n \, dr \, d_n\Omega$ on $\mathbb{R}^{n+1}$
(Eq. 2.5). -/
theorem integral_polarCoord_eq {n : ℕ} {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hg : Integrable g) :
    ∫ x, g x = ∫ r in Ioi (0 : ℝ), r ^ n *
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        g (r • (u : EuclideanSpace ℝ (Fin (n + 1)))) ∂volume.toSphere := by
  simpa [finrank_euclideanSpace_fin, smul_eq_mul] using
    TauCeti.integral_eq_integral_Ioi_integral_toSphere (μ := volume) g hg

/-- Full spherical-coordinate change of variables on $\mathbb{R}^{m+2}$ (Eqs. 2.3--2.5). -/
theorem integral_sphericalCoord_eq (m : ℕ) (g : EuclideanSpace ℝ (Fin (m + 2)) → ℝ) :
    ∫ x, g x = ∫ p in sphericalOpenChart (m + 1),
      p 0 ^ (m + 1) * sphericalSolidAngleWeight (m + 2) (fun j ↦ p j.succ) *
        g (sphericalCoordTuple (m + 1) p) := by
  have hs := (isOpen_sphericalOpenChart (m + 1)).measurableSet
  have hae : (sphericalCoordTuple (m + 1) '' sphericalOpenChart (m + 1) : Set _) =ᵐ[volume] univ :=
    ae_eq_univ.mpr (ae_compl_image_sphericalOpenChart m)
  rw [← setIntegral_univ, ← setIntegral_congr_set hae,
    integral_image_eq_integral_abs_det_fderiv_smul volume hs
      (fun p _ ↦ (differentiable_sphericalCoordTuple (m + 1) p).hasFDerivAt.hasFDerivWithinAt)
      (injOn_sphericalCoordTuple (m + 1)) g]
  refine setIntegral_congr_fun hs fun p hp ↦ ?_
  rw [abs_det_fderiv_sphericalCoordTuple_of_mem_angleBox hp.1.le
    (sphericalOpenAngleBox_subset_sphericalAngleBox (m + 2) hp.2), smul_eq_mul]

/-! ### Section 2.1: Split spherical coordinates $(r, \alpha, \theta, \phi)$ (Eqs. 2.6--2.8) -/

/-- Split spherical coordinate map on $\mathbb{R}^{d+3}$ ($n = d + 3 \ge 3$, Eq. 2.6). -/
def splitSphericalCoordMap (d : ℕ) (r θ ϕ : ℝ) (α : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin (d + 3)) :=
  WithLp.toLp 2 fun i : Fin (d + 3) ↦
    if h : i.1 < d + 1 then r * Real.cos θ * sphericalUnitVec (d + 1) α ⟨i.1, h⟩
    else if i.1 = d + 1 then r * Real.sin θ * Real.cos ϕ else r * Real.sin θ * Real.sin ϕ

theorem splitSphericalCoordMap_def (d : ℕ) (r θ ϕ : ℝ) (α : Fin d → ℝ) :
    splitSphericalCoordMap d r θ ϕ α = WithLp.toLp 2 fun i : Fin (d + 3) ↦
      if h : i.1 < d + 1 then r * Real.cos θ * sphericalUnitVec (d + 1) α ⟨i.1, h⟩
      else if i.1 = d + 1 then r * Real.sin θ * Real.cos ϕ
      else r * Real.sin θ * Real.sin ϕ := by rfl

@[simp]
theorem splitSphericalCoordMap_apply_castAdd (d : ℕ) (r θ ϕ : ℝ) (α : Fin d → ℝ)
    (k : Fin (d + 1)) :
    splitSphericalCoordMap d r θ ϕ α (Fin.castAdd 2 k) =
      r * Real.cos θ * sphericalUnitVec (d + 1) α k := by
  have hk : (Fin.castAdd 2 k).1 < d + 1 := k.isLt
  simp only [splitSphericalCoordMap_def, WithLp.ofLp_toLp, hk, ↓reduceDIte]; rfl

@[simp]
theorem splitSphericalCoordMap_apply_penultimate (d : ℕ) (r θ ϕ : ℝ) (α : Fin d → ℝ) :
    splitSphericalCoordMap d r θ ϕ α ⟨d + 1, by omega⟩ = r * Real.sin θ * Real.cos ϕ := by
  simp [splitSphericalCoordMap_def]

@[simp]
theorem splitSphericalCoordMap_apply_last (d : ℕ) (r θ ϕ : ℝ) (α : Fin d → ℝ) :
    splitSphericalCoordMap d r θ ϕ α (Fin.last (d + 2)) = r * Real.sin θ * Real.sin ϕ := by
  simp [splitSphericalCoordMap_def, Fin.last]

/-- Squared-coordinate Euclidean norm identity $\sum_{i=1}^{d+3} x_i^2 = r^2$ (Eq. 2.6). -/
theorem sum_sq_splitSphericalCoordMap (d : ℕ) (r θ ϕ : ℝ) (α : Fin d → ℝ) :
    ∑ i : Fin (d + 3), (splitSphericalCoordMap d r θ ϕ α i) ^ 2 = r ^ 2 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hcast : ∀ k : Fin (d + 1), Fin.castSucc (Fin.castSucc k) = Fin.castAdd 2 k :=
    fun _ ↦ Fin.ext rfl
  have hpen : Fin.castSucc (Fin.last (d + 1)) = (⟨d + 1, by omega⟩ : Fin (d + 3)) := Fin.ext rfl
  simp_rw [hcast, splitSphericalCoordMap_apply_castAdd, mul_pow, ← Finset.mul_sum]
  rw [sum_sq_sphericalUnitVec (d + 1) α, mul_one, hpen,
    splitSphericalCoordMap_apply_penultimate, splitSphericalCoordMap_apply_last]
  linear_combination
    (r * Real.sin θ) ^ 2 * Real.cos_sq_add_sin_sq ϕ + r ^ 2 * Real.cos_sq_add_sin_sq θ

@[simp]
theorem norm_splitSphericalCoordMap (d : ℕ) (r θ ϕ : ℝ) (α : Fin d → ℝ) :
    ‖splitSphericalCoordMap d r θ ϕ α‖ = |r| := by
  rw [EuclideanSpace.norm_eq]; simp_rw [Real.norm_eq_abs, sq_abs]
  rw [sum_sq_splitSphericalCoordMap, Real.sqrt_sq_eq_abs]

/-- Surjectivity of split spherical coordinates onto $\mathbb{R}^{d+3}$ for $d \ge 1$
($n \ge 4$). -/
theorem exists_splitSphericalCoordMap_eq {d : ℕ} (hd : 1 ≤ d)
    (x : EuclideanSpace ℝ (Fin (d + 3))) :
    ∃ r ≥ 0, ∃ θ ∈ Icc 0 (Real.pi / 2), ∃ ϕ ∈ Ico 0 (2 * Real.pi),
      ∃ α ∈ sphericalAngleBox (d + 1), splitSphericalCoordMap d r θ ϕ α = x := by
  by_cases hx : x = 0
  · refine ⟨0, le_rfl, 0, ⟨le_rfl, by positivity⟩, 0, ⟨le_rfl, by positivity⟩,
      0, zero_mem_sphericalAngleBox (d + 1), ?_⟩
    ext i; simp [hx, splitSphericalCoordMap_def]
  · have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let xHead : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 fun k ↦ x (Fin.castAdd 2 k)
    let xTail : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![x ⟨d + 1, by omega⟩, x (Fin.last (d + 2))]
    have hpyth : ‖xHead‖ ^ 2 + ‖xTail‖ ^ 2 = ‖x‖ ^ 2 := by
      have h1 := EuclideanSpace.norm_sq_eq xHead
      have h2 := EuclideanSpace.norm_sq_eq xTail
      have h3 := EuclideanSpace.norm_sq_eq x
      rw [Fin.sum_univ_two] at h2; rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h3
      have hcast : ∀ k : Fin (d + 1), Fin.castSucc (Fin.castSucc k) = Fin.castAdd 2 k :=
        fun _ ↦ Fin.ext rfl
      have hpen : Fin.castSucc (Fin.last (d + 1)) = (⟨d + 1, by omega⟩ : Fin (d + 3)) :=
        Fin.ext rfl
      simp_rw [hcast, hpen] at h3
      simp only [xHead, xTail, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2; linarith
    have hdiv0 : 0 ≤ ‖xHead‖ / ‖x‖ := div_nonneg (norm_nonneg _) hr_pos.le
    have hdiv1 : ‖xHead‖ / ‖x‖ ≤ 1 := (div_le_one hr_pos).mpr
      (by nlinarith [norm_nonneg xHead, norm_nonneg x, sq_nonneg ‖xTail‖])
    let θ : ℝ := Real.arccos (‖xHead‖ / ‖x‖)
    have hcosθ : ‖x‖ * Real.cos θ = ‖xHead‖ := by
      rw [Real.cos_arccos (by linarith) hdiv1, mul_div_cancel₀ _ hr_pos.ne']
    have hsinθ : ‖x‖ * Real.sin θ = ‖xTail‖ := by
      rw [Real.sin_arccos, show 1 - (‖xHead‖ / ‖x‖) ^ 2 = (‖xTail‖ / ‖x‖) ^ 2 by
        field_simp [hr_pos.ne']; linarith,
        Real.sqrt_sq (div_nonneg (norm_nonneg _) hr_pos.le), mul_div_cancel₀ _ hr_pos.ne']
    obtain ⟨r₁, hr₁, α, hα, hHead_eq⟩ := exists_sphericalCoordMap_eq (by omega) xHead
    obtain ⟨r₂, hr₂, φ₂, hφ₂, hTail_eq⟩ := exists_sphericalCoordMap_eq (le_refl 2) xTail
    have hr₁_eq : r₁ = ‖xHead‖ := by
      simpa [norm_sphericalCoordMap, abs_of_nonneg hr₁] using congrArg norm hHead_eq
    have hr₂_eq : r₂ = ‖xTail‖ := by
      simpa [norm_sphericalCoordMap, abs_of_nonneg hr₂] using congrArg norm hTail_eq
    refine ⟨‖x‖, hr_pos.le, θ, ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr hdiv0⟩,
      φ₂ 0, by simpa [sphericalAngleBox] using hφ₂ 0, α, hα, ?_⟩
    ext i; by_cases hi1 : i.1 < d + 1
    · have hk := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v ⟨i.1, hi1⟩) hHead_eq
      simp only [splitSphericalCoordMap_def, WithLp.ofLp_toLp, hi1, ↓reduceDIte, hcosθ, ← hr₁_eq]
      exact hk
    · by_cases hi2 : i.1 = d + 1
      · have heq0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hTail_eq
        have hi_eq : i = ⟨d + 1, by omega⟩ := Fin.ext hi2
        rw [hi_eq, splitSphericalCoordMap_apply_penultimate, hsinθ, ← hr₂_eq]
        simpa [sphericalCoordMap_apply, xTail] using heq0
      · have heq1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hTail_eq
        have hi_eq : i = Fin.last (d + 2) := Fin.ext (by simp; omega)
        rw [hi_eq, splitSphericalCoordMap_apply_last, hsinθ, ← hr₂_eq]
        simpa [sphericalCoordMap_apply, xTail] using heq1

/-- Solid-angle weight $\sin^{d-1}\alpha_1 \cdots \sin\alpha_{d-1} \cos^d\theta \sin\theta$ in
split spherical coordinates on $\mathbb{R}^{d+3}$ (Eq. 2.8). -/
def splitSphericalSolidAngleWeight (d : ℕ) (θ : ℝ) (α : Fin d → ℝ) : ℝ :=
  sphericalSolidAngleWeight (d + 1) α * Real.cos θ ^ d * Real.sin θ

theorem splitSphericalSolidAngleWeight_def (d : ℕ) (θ : ℝ) (α : Fin d → ℝ) :
    splitSphericalSolidAngleWeight d θ α =
      sphericalSolidAngleWeight (d + 1) α * Real.cos θ ^ d * Real.sin θ := by rfl

theorem splitSphericalSolidAngleWeight_nonneg {d : ℕ} {θ : ℝ} {α : Fin d → ℝ}
    (hθ : θ ∈ Icc 0 (Real.pi / 2)) (hα : α ∈ sphericalAngleBox (d + 1)) :
    0 ≤ splitSphericalSolidAngleWeight d θ α :=
  mul_nonneg (mul_nonneg (sphericalSolidAngleWeight_nonneg hα)
    (pow_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩) d))
    (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos]))

/-- Tuple-valued split spherical coordinate chart ordered as
$(r, \alpha_1, \dots, \alpha_d, \theta, \phi)$ matching Eq. (2.7). -/
def splitSphericalCoordTuple (d : ℕ) (p : EuclideanSpace ℝ (Fin (d + 3))) :
    EuclideanSpace ℝ (Fin (d + 3)) :=
  splitSphericalCoordMap d (p 0) (p ⟨d + 1, by omega⟩) (p (Fin.last (d + 2)))
    (fun j : Fin d ↦ p ⟨j.1 + 1, by omega⟩)

private theorem splitSphericalCoordTuple_eq_chain (d : ℕ) :
    splitSphericalCoordTuple d =
      polarAt ⟨d + 1, by omega⟩ (Fin.last (d + 2)) ∘
        polarChain (d + 2) d (by omega) ∘ polarAt 0 ⟨d + 1, by omega⟩ := by
  ext p i
  let q₁ := polarAt (0 : Fin (d + 3)) ⟨d + 1, by omega⟩ p
  let q₂ := polarChain (d + 2) d (by omega) q₁
  have hq₁0 : q₁ 0 = p 0 * Real.cos (p ⟨d + 1, by omega⟩) := by simp [q₁, polarAt]
  have hq₁θ : q₁ ⟨d + 1, by omega⟩ = p 0 * Real.sin (p ⟨d + 1, by omega⟩) := by
    have hne : (⟨d + 1, by omega⟩ : Fin (d + 3)) ≠ 0 := Fin.ne_of_val_ne (by simp)
    simp [q₁, polarAt, hne]
  have hq₁α : ∀ m : ℕ, (hm : m < d) → q₁ ⟨m + 1, by omega⟩ = p ⟨m + 1, by omega⟩ := fun m hm ↦ by
    have h0 : (⟨m + 1, by omega⟩ : Fin (d + 3)) ≠ 0 := Fin.ne_of_val_ne (by simp)
    have h1 : (⟨m + 1, by omega⟩ : Fin (d + 3)) ≠ ⟨d + 1, by omega⟩ :=
      Fin.ne_of_val_ne (by simp; omega)
    simp [q₁, polarAt, h0, h1]
  have htrim : ∀ k : ℕ, k ≤ d →
      (∏ j : Fin (d + 2) with j.1 < k, Real.sin (q₁ j.succ)) =
        ∏ j : Fin d with j.1 < k, Real.sin (p ⟨j.1 + 1, by omega⟩) := fun k hk ↦ by
    simp_rw [Finset.prod_filter]
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have hl1 : ¬ d + 1 < k := by omega
    have hl0 : ¬ d < k := by omega
    simp only [Fin.val_last, Fin.val_castSucc, hl1, hl0, ↓reduceIte, mul_one]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hj : j.1 < k
    · have hs : (Fin.castSucc (Fin.castSucc j)).succ = ⟨j.1 + 1, by omega⟩ := Fin.ext rfl
      simp [hj, hs, hq₁α j.1 j.isLt]
    · simp [hj]
  have hq₂θ : q₂ ⟨d + 1, by omega⟩ = p 0 * Real.sin (p ⟨d + 1, by omega⟩) := by
    have hn1 : ¬ d + 1 < d := by omega
    rw [show q₂ ⟨d + 1, by omega⟩ = _ from polarChain_apply (d + 2) d (by omega) q₁ ⟨d + 1, _⟩]
    simp [hn1, hq₁θ]
  have hq₂ϕ : q₂ (Fin.last (d + 2)) = p (Fin.last (d + 2)) := by
    have hn1 : ¬ d + 2 < d := by omega
    rw [show q₂ (Fin.last (d + 2)) = _ from polarChain_apply (d + 2) d (by omega) q₁ _]
    simp [Fin.last, hn1, q₁, polarAt]
  change splitSphericalCoordTuple d p i = polarAt ⟨d + 1, by omega⟩ (Fin.last (d + 2)) q₂ i
  by_cases hi1 : i.1 < d + 1
  · have hne0 : i ≠ ⟨d + 1, by omega⟩ := Fin.ne_of_val_ne (by simp; omega)
    have hne1 : i ≠ Fin.last (d + 2) := Fin.ne_of_val_ne (by simp; omega)
    simp only [splitSphericalCoordTuple, splitSphericalCoordMap_def, WithLp.ofLp_toLp, hi1,
      ↓reduceDIte, polarAt, hne0, hne1, ↓reduceIte]
    rw [show q₂ i = _ from polarChain_apply (d + 2) d (by omega) q₁ i, hq₁0]
    by_cases hilt : i.1 < d
    · simp only [hilt, ↓reduceDIte, sphericalUnitVec_apply, Nat.add_sub_cancel]
      rw [htrim i.1 (by omega), hq₁α i.1 hilt]; rfl
    · have hieq : i.1 = d := by omega
      simp only [hieq, lt_self_iff_false, ↓reduceDIte, ↓reduceIte, sphericalUnitVec_apply,
        Nat.add_sub_cancel, mul_one]
      rw [htrim d le_rfl]; rfl
  · by_cases hi2 : i.1 = d + 1
    · have hi_eq : i = ⟨d + 1, by omega⟩ := Fin.ext hi2
      rw [hi_eq, splitSphericalCoordTuple, splitSphericalCoordMap_apply_penultimate]
      simp [polarAt, hq₂θ, hq₂ϕ]
    · have hi_eq : i = Fin.last (d + 2) := Fin.ext (by simp; omega)
      have hne : (Fin.last (d + 2) : Fin (d + 3)) ≠ ⟨d + 1, by omega⟩ :=
        Fin.ne_of_val_ne (by simp)
      rw [hi_eq, splitSphericalCoordTuple, splitSphericalCoordMap_apply_last]
      simp [polarAt, hne, hq₂θ, hq₂ϕ]

theorem differentiable_splitSphericalCoordTuple (d : ℕ) :
    Differentiable ℝ (splitSphericalCoordTuple d) := by
  rw [splitSphericalCoordTuple_eq_chain]
  have hne1 : (⟨d + 1, by omega⟩ : Fin (d + 3)) ≠ Fin.last (d + 2) :=
    Fin.ne_of_val_ne (by simp)
  have hne0 : (0 : Fin (d + 3)) ≠ ⟨d + 1, by omega⟩ := Fin.ne_of_val_ne (by simp)
  have hd₁ : Differentiable ℝ (polarAt (0 : Fin (d + 3)) ⟨d + 1, by omega⟩) :=
    fun q ↦ (hasFDerivAt_polarAt hne0 q).differentiableAt
  have hd₃ : Differentiable ℝ (polarAt (⟨d + 1, by omega⟩ : Fin (d + 3)) (Fin.last (d + 2))) :=
    fun q ↦ (hasFDerivAt_polarAt hne1 q).differentiableAt
  exact hd₃.comp ((differentiable_polarChain (d + 2) d (by omega)).comp hd₁)

/-- Exact Jacobian determinant of split spherical coordinates $(r, \alpha_1, \dots, \alpha_d,
\theta, \phi)$ on $\mathbb{R}^{d+3}$ (Eq. 2.7). -/
theorem det_fderiv_splitSphericalCoordTuple (d : ℕ) (p : EuclideanSpace ℝ (Fin (d + 3))) :
    (fderiv ℝ (splitSphericalCoordTuple d) p).det =
      p 0 ^ (d + 2) * splitSphericalSolidAngleWeight d (p ⟨d + 1, by omega⟩)
        (fun j : Fin d ↦ p ⟨j.1 + 1, by omega⟩) := by
  have hne1 : (⟨d + 1, by omega⟩ : Fin (d + 3)) ≠ Fin.last (d + 2) :=
    Fin.ne_of_val_ne (by simp)
  have hne0 : (0 : Fin (d + 3)) ≠ ⟨d + 1, by omega⟩ := Fin.ne_of_val_ne (by simp)
  let g₁ := polarAt (0 : Fin (d + 3)) ⟨d + 1, by omega⟩
  let g₂ := polarChain (d + 2) d (by omega)
  let g₃ := polarAt (⟨d + 1, by omega⟩ : Fin (d + 3)) (Fin.last (d + 2))
  have hd₁ : Differentiable ℝ g₁ := fun q ↦ (hasFDerivAt_polarAt hne0 q).differentiableAt
  have hd₂ : Differentiable ℝ g₂ := differentiable_polarChain (d + 2) d (by omega)
  have hd₃ : Differentiable ℝ g₃ := fun q ↦ (hasFDerivAt_polarAt hne1 q).differentiableAt
  rw [splitSphericalCoordTuple_eq_chain,
    fderiv_comp p (hd₃ _) ((hd₂.comp hd₁) p), fderiv_comp p (hd₂ _) (hd₁ p),
    clm_det_comp, clm_det_comp,
    det_fderiv_polarAt hne1, det_fderiv_polarChain, det_fderiv_polarAt hne0]
  have hg₁0 : g₁ p 0 = p 0 * Real.cos (p ⟨d + 1, by omega⟩) := by simp [g₁, polarAt]
  have hg₂θ : g₂ (g₁ p) ⟨d + 1, by omega⟩ = p 0 * Real.sin (p ⟨d + 1, by omega⟩) := by
    have hn1 : ¬ d + 1 < d := by omega
    rw [show g₂ (g₁ p) ⟨d + 1, by omega⟩ = _ from polarChain_apply (d + 2) d (by omega) _ _]
    simp [hn1, g₁, polarAt, hne0.symm]
  have hw : (∏ j : Fin (d + 2),
      if j.1 + 1 < d then Real.sin (g₁ p j.succ) ^ (d - 1 - j.1) else 1) =
      sphericalSolidAngleWeight (d + 1) (fun j : Fin d ↦ p ⟨j.1 + 1, by omega⟩) := by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, sphericalSolidAngleWeight_def]
    have hl1 : ¬ d + 1 + 1 < d := by omega
    have hl0 : ¬ d + 1 < d := by omega
    simp only [Fin.val_last, Fin.val_castSucc, hl1, hl0, ↓reduceIte, mul_one]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hs : (Fin.castSucc (Fin.castSucc j)).succ = ⟨j.1 + 1, by omega⟩ := Fin.ext rfl
    have h0 : (⟨j.1 + 1, by omega⟩ : Fin (d + 3)) ≠ 0 := Fin.ne_of_val_ne (by simp)
    have h1 : (⟨j.1 + 1, by omega⟩ : Fin (d + 3)) ≠ ⟨d + 1, by omega⟩ :=
      Fin.ne_of_val_ne (by simp; omega)
    simp [hs, g₁, polarAt, h0, h1]
  rw [Function.comp_apply, hg₁0, hg₂θ, hw, splitSphericalSolidAngleWeight_def]; ring

/-- Nonnegative Jacobian determinant of split spherical coordinates (Eqs. 2.7--2.8). -/
theorem abs_det_fderiv_splitSphericalCoordTuple_of_mem {d : ℕ}
    {p : EuclideanSpace ℝ (Fin (d + 3))} (hr : 0 ≤ p 0)
    (hθ : p ⟨d + 1, by omega⟩ ∈ Icc 0 (Real.pi / 2))
    (hα : (fun j : Fin d ↦ p ⟨j.1 + 1, by omega⟩) ∈ sphericalAngleBox (d + 1)) :
    |(fderiv ℝ (splitSphericalCoordTuple d) p).det| =
      p 0 ^ (d + 2) * splitSphericalSolidAngleWeight d (p ⟨d + 1, by omega⟩)
        (fun j : Fin d ↦ p ⟨j.1 + 1, by omega⟩) := by
  rw [det_fderiv_splitSphericalCoordTuple, abs_mul, abs_pow, abs_of_nonneg hr,
    abs_of_nonneg (splitSphericalSolidAngleWeight_nonneg hθ hα)]

/-! ### Section 2.2: Radial shell derivative and sphere/ball recurrences (Eqs. 2.9--2.13) -/

/-- Surface area of a sphere of radius $R > 0$ in $\mathbb{R}^{n+1}$ equals $S_n R^n$. -/
theorem euclideanHausdorffMeasure_real_sphere_eq_roundSphereVolume_mul_pow (n : ℕ) {R : ℝ}
    (hR : 0 < R) :
    (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).real (sphere 0 R) =
      TauCeti.roundSphereVolume n * R ^ n := by
  have h1 := TauCeti.euclideanHausdorffMeasure_sphere
    (c := (0 : EuclideanSpace ℝ (Fin (n + 1)))) hR
  have h01 := TauCeti.euclideanHausdorffMeasure_sphere_zero_one
    (E := EuclideanSpace ℝ (Fin (n + 1)))
  have hS := TauCeti.euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume
    (E := EuclideanSpace ℝ (Fin (n + 1))) finrank_euclideanSpace_fin
  rw [finrank_euclideanSpace_fin, Nat.add_sub_cancel] at h1 h01
  rw [measureReal_def, h1, ← h01, hS, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hR.le, ENNReal.toReal_ofReal (TauCeti.roundSphereVolume_pos n).le]

/-- Fundamental relation $(n + 1) V_{n+1} = S_n$ (Eq. 2.9). -/
theorem mul_unitBallVolume_succ_eq_roundSphereVolume (n : ℕ) :
    ((n : ℝ) + 1) * EuclideanSpace.unitBallVolume (n + 1) = TauCeti.roundSphereVolume n := by
  rw [EuclideanSpace.unitBallVolume_def, TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma,
    Nat.cast_add, Nat.cast_one]
  have hs_pos : (0 : ℝ) < ((n : ℝ) + 1) / 2 := by positivity
  rw [Real.Gamma_add_one hs_pos.ne']
  have hgam_ne : Real.Gamma (((n : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hs_pos).ne'
  field_simp [hs_pos.ne', hgam_ne]

/-- Radial shell derivative $\frac{d}{dR}(V_{n+1} R^{n+1}) = S_n R^n$ (Eq. 2.9). -/
theorem hasDerivAt_unitBallVolume_mul_pow (n : ℕ) (R : ℝ) :
    HasDerivAt (fun r : ℝ ↦ EuclideanSpace.unitBallVolume (n + 1) * r ^ (n + 1))
      (TauCeti.roundSphereVolume n * R ^ n) R := by
  convert (hasDerivAt_pow (n + 1) R).const_mul (EuclideanSpace.unitBallVolume (n + 1)) using 1
  rw [← mul_unitBallVolume_succ_eq_roundSphereVolume n]; push_cast; ring

/-- Equivalence $V_{n+1} = S_n / (n + 1)$ (Eq. 2.10). -/
theorem unitBallVolume_succ_eq_roundSphereVolume_div (n : ℕ) :
    EuclideanSpace.unitBallVolume (n + 1) = TauCeti.roundSphereVolume n / ((n : ℝ) + 1) := by
  rw [eq_div_iff (by positivity), mul_comm, mul_unitBallVolume_succ_eq_roundSphereVolume]

/-- Integrating `sphericalSolidAngleWeight` over $[0, \pi]^m \times [0, 2\pi)$ recovers
$S_{m+1}$ (Eqs. 2.4--2.5, 2.11). -/
theorem integral_sphericalSolidAngleWeight (m : ℕ) :
    (∫ φ in sphericalAngleBox (m + 2), sphericalSolidAngleWeight (m + 2) φ) =
      TauCeti.roundSphereVolume (m + 1) := by
  have hball := integral_sphericalCoord_eq m
    (Set.indicator (ball (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) fun _ ↦ (1 : ℝ))
  rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one,
    volume_real_ball_one_eq_unitBallVolume] at hball
  let eFull : EuclideanSpace ℝ (Fin (m + 2)) ≃ᵐ ℝ × (Fin (m + 1) → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin (m + 2) → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0)
  have hmpFull : MeasurePreserving eFull volume volume :=
    (PiLp.volume_preserving_ofLp (ι := Fin (m + 2))).trans
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) 0)
  let U : Set (Fin (m + 1) → ℝ) := {φ | ∀ j : Fin (m + 1),
    if j.1 + 1 < m + 1 then φ j ∈ Ioo 0 Real.pi else φ j ∈ Ioo 0 (2 * Real.pi)}
  have hopenBox : IsOpen U := by
    have heq : U = ⋂ j : Fin (m + 1), (fun φ : Fin (m + 1) → ℝ ↦ φ j) ⁻¹'
        if j.1 + 1 < m + 1 then Ioo 0 Real.pi else Ioo 0 (2 * Real.pi) := by
      ext φ; simp only [U, mem_iInter, mem_preimage]
      exact forall_congr' fun j ↦ by split_ifs <;> rfl
    rw [heq]; refine isOpen_iInter_of_finite fun j ↦ ?_
    split_ifs <;> exact isOpen_Ioo.preimage (continuous_apply j)
  let w : (Fin (m + 1) → ℝ) → ℝ := fun φ ↦ sphericalSolidAngleWeight (m + 2) φ
  let F : ℝ × (Fin (m + 1) → ℝ) → ℝ := fun q ↦
    Set.indicator (Ioo (0 : ℝ) 1) (fun r ↦ r ^ (m + 1)) q.1 * Set.indicator U w q.2
  rw [← integral_indicator (isOpen_sphericalOpenChart (m + 1)).measurableSet] at hball
  have hcongr : (∫ p, Set.indicator (sphericalOpenChart (m + 1))
      (fun p : EuclideanSpace ℝ (Fin (m + 2)) ↦
        p 0 ^ (m + 1) * sphericalSolidAngleWeight (m + 2) (fun j ↦ p j.succ) *
          Set.indicator (ball 0 1) (fun _ ↦ (1 : ℝ)) (sphericalCoordTuple (m + 1) p)) p) =
      ∫ p, F (eFull p) := by
    congr 1; ext p
    have heFull : eFull p = (p 0, fun j : Fin (m + 1) ↦ p j.succ) := rfl
    rw [heFull]
    by_cases hp : p ∈ sphericalOpenChart (m + 1)
    · have hnorm : ‖sphericalCoordTuple (m + 1) p‖ = p 0 := by
        rw [sphericalCoordTuple, norm_sphericalCoordMap, abs_of_pos hp.1]
      have hφ_mem : (fun j : Fin (m + 1) ↦ p j.succ) ∈ U := hp.2
      by_cases hr1 : p 0 < 1
      · have hB : sphericalCoordTuple (m + 1) p ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 := by
          rwa [mem_ball_zero_iff, hnorm]
        have hrI : p 0 ∈ Ioo (0 : ℝ) 1 := ⟨hp.1, hr1⟩
        simp [F, w, hp, hB, hrI, hφ_mem]
      · have hB : sphericalCoordTuple (m + 1) p ∉ ball (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 := by
          rw [mem_ball_zero_iff, hnorm]; exact hr1
        have hrI : p 0 ∉ Ioo (0 : ℝ) 1 := fun h ↦ hr1 h.2
        simp [F, hp, hB, hrI]
    · by_cases hrI : p 0 ∈ Ioo (0 : ℝ) 1
      · have hφI : (fun j : Fin (m + 1) ↦ p j.succ) ∉ U := fun h ↦ hp ⟨hrI.1, h⟩
        simp [F, hp, hφI]
      · simp [F, hp, hrI]
  rw [hcongr, hmpFull.integral_comp' F, Measure.volume_eq_prod, integral_prod_mul,
    integral_indicator measurableSet_Ioo, integral_indicator hopenBox.measurableSet] at hball
  have hIoo : (∫ r in Ioo (0 : ℝ) 1, r ^ (m + 1)) = 1 / ((m : ℝ) + 2) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow]; push_cast; ring
  have hbox_ae : U =ᵐ[volume] (sphericalAngleBox (m + 2) : Set (Fin (m + 1) → ℝ)) := by
    have ho : U = Set.pi univ fun j : Fin (m + 1) ↦
        if j.1 + 1 < m + 1 then Ioo 0 Real.pi else Ioo 0 (2 * Real.pi) := by
      ext φ; simp only [U, mem_univ_pi]
      exact forall_congr' fun j ↦ by split_ifs <;> rfl
    have hc : (sphericalAngleBox (m + 2) : Set (Fin (m + 1) → ℝ)) =
        Set.pi univ fun j : Fin (m + 1) ↦
          if j.1 + 1 < m + 1 then Icc 0 Real.pi else Ico 0 (2 * Real.pi) := by
      ext φ; simp only [sphericalAngleBox, mem_univ_pi]
      exact forall_congr' fun j ↦ by split_ifs <;> first | rfl | omega
    rw [ho, hc, MeasureTheory.volume_pi]
    exact Measure.ae_eq_set_pi fun j _ ↦ by split_ifs; exacts [Ioo_ae_eq_Icc, Ioo_ae_eq_Ico]
  rw [hIoo, setIntegral_congr_set hbox_ae] at hball
  have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
  have hmul := mul_unitBallVolume_succ_eq_roundSphereVolume (m + 1)
  push_cast at hmul
  have hcancel := congrArg (((m : ℝ) + 2) * ·) hball
  field_simp [hm2] at hcancel
  change ((m : ℝ) + 2) * EuclideanSpace.unitBallVolume (m + 2) =
    ∫ φ in sphericalAngleBox (m + 2), sphericalSolidAngleWeight (m + 2) φ at hcancel
  linarith

/-- Polar trigonometric integral $\int_0^{\pi/2} \cos^d\theta \sin\theta \, d\theta =
\frac{1}{d + 1}$ (Eq. 2.11). -/
theorem integral_cos_pow_mul_sin_pi_div_two (d : ℕ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ d * Real.sin θ = 1 / ((d : ℝ) + 1) := by
  let F : ℝ → ℝ := fun θ ↦ -Real.cos θ ^ (d + 1) / ((d : ℝ) + 1)
  have hd_ne : ((d : ℝ) + 1) ≠ 0 := by positivity
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt F (Real.cos θ ^ d * Real.sin θ) θ := fun θ _ ↦ by
    convert ((Real.hasDerivAt_cos θ).pow (d + 1)).neg.div_const ((d : ℝ) + 1) using 1
    push_cast; field_simp [hd_ne]
  have hint : IntervalIntegrable (fun θ ↦ Real.cos θ ^ d * Real.sin θ) volume 0 (Real.pi / 2) :=
    ((Real.continuous_cos.pow d).mul Real.continuous_sin).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F, Real.cos_pi_div_two, Real.cos_zero, zero_pow (Nat.succ_ne_zero d)]; ring

/-- Split-coordinate solid angle reduction giving $\frac{2\pi}{d + 1} S_d$ for $d \ge 1$
(Eq. 2.11). -/
theorem integral_splitSphericalSolidAngleWeight {d : ℕ} (hd : 1 ≤ d) :
    (∫ _ϕ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        ∫ α in sphericalAngleBox (d + 1), splitSphericalSolidAngleWeight d θ α) =
      2 * Real.pi / ((d : ℝ) + 1) * TauCeti.roundSphereVolume d := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hinner : ∀ θ : ℝ,
      (∫ α in sphericalAngleBox (m + 2), splitSphericalSolidAngleWeight (m + 1) θ α) =
        TauCeti.roundSphereVolume (m + 1) * (Real.cos θ ^ (m + 1) * Real.sin θ) := fun θ ↦ by
    simp_rw [splitSphericalSolidAngleWeight_def, mul_assoc, integral_mul_const,
      integral_sphericalSolidAngleWeight m]
  simp_rw [hinner, intervalIntegral.integral_const_mul, integral_cos_pow_mul_sin_pi_div_two,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  push_cast; ring

/-- Two-step unit sphere surface area recurrence $S_{n+2} = \frac{2\pi}{n + 1} S_n$ (Eq. 2.11). -/
theorem roundSphereVolume_add_two (n : ℕ) :
    TauCeti.roundSphereVolume (n + 2) =
      2 * Real.pi / ((n : ℝ) + 1) * TauCeti.roundSphereVolume n := by
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma,
    TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]; push_cast
  have hs_pos : (0 : ℝ) < ((n : ℝ) + 1) / 2 := by positivity
  rw [show ((n : ℝ) + 2 + 1) / 2 = ((n : ℝ) + 1) / 2 + 1 by ring,
    Real.rpow_add Real.pi_pos, Real.rpow_one, Real.Gamma_add_one hs_pos.ne']
  have hgam_ne : Real.Gamma (((n : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hs_pos).ne'
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hs_pos.ne', hgam_ne, hn1]

/-- Cross-dimension sphere-to-ball recurrence $S_{n+1} = 2\pi V_n$ (Eq. 2.12). -/
theorem roundSphereVolume_succ_eq_two_pi_mul_unitBallVolume (n : ℕ) :
    TauCeti.roundSphereVolume (n + 1) = 2 * Real.pi * EuclideanSpace.unitBallVolume n := by
  rcases n with _ | m
  · simp [EuclideanSpace.unitBallVolume_zero]
  · rw [roundSphereVolume_add_two m, unitBallVolume_succ_eq_roundSphereVolume_div m]
    have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hm]

/-- Two-step unit ball volume recurrence $V_{n+2} = \frac{2\pi V_n}{n + 2}$ (Eq. 2.13). -/
theorem unitBallVolume_add_two (n : ℕ) :
    EuclideanSpace.unitBallVolume (n + 2) =
      2 * Real.pi * EuclideanSpace.unitBallVolume n / ((n : ℝ) + 2) := by
  rw [show (n + 2 : ℕ) = (n + 1) + 1 from rfl, unitBallVolume_succ_eq_roundSphereVolume_div,
    roundSphereVolume_succ_eq_two_pi_mul_unitBallVolume]; push_cast; ring

/-! ### Section 2.2: Factorials, Gamma properties, and Gaussian derivation (Eqs. 2.14--2.23) -/

/-- Even-dimensional unit ball volume formula $V_{2k} = \frac{\pi^k}{k!}$ (Eq. 2.14). -/
theorem unitBallVolume_two_mul (k : ℕ) :
    EuclideanSpace.unitBallVolume (2 * k) = Real.pi ^ k / (k.factorial : ℝ) := by
  induction k with
  | zero => simp [EuclideanSpace.unitBallVolume_zero]
  | succ m ih =>
    rw [Nat.mul_succ, unitBallVolume_add_two, ih, Nat.factorial_succ]
    have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm2 : ((2 * m : ℕ) : ℝ) + 2 ≠ 0 := by positivity
    push_cast; field_simp [hm, hm2]; ring

/-- Odd-dimensional unit ball volume formula $V_{2k+1} = \frac{2 (2\pi)^k}{(2k + 1)!!}$
(Eq. 2.15). -/
theorem unitBallVolume_two_mul_add_one (k : ℕ) :
    EuclideanSpace.unitBallVolume (2 * k + 1) =
      2 * (2 * Real.pi) ^ k / ((2 * k + 1).doubleFactorial : ℝ) := by
  induction k with
  | zero => simp [EuclideanSpace.unitBallVolume_one, Nat.doubleFactorial]
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, unitBallVolume_add_two, ih,
      Nat.doubleFactorial_add_two]
    have hdf : (((2 * m + 1).doubleFactorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
    have hm3 : ((2 * m + 1 : ℕ) : ℝ) + 2 ≠ 0 := by positivity
    push_cast; field_simp [hdf, hm3]; ring

/-- Euler's integral representation $\Gamma(p) = \int_0^\infty e^{-x} x^{p-1} \, dx$ for
$\mathrm{Re}(p) > 0$ (Eq. 2.16). -/
theorem complex_gamma_eq_integral {p : ℂ} (hp : 0 < p.re) :
    Complex.Gamma p = ∫ x in Ioi (0 : ℝ), Real.exp (-x) • (x : ℂ) ^ (p - 1) :=
  Complex.Gamma_eq_integral hp

/-- Real Gamma integral representation $\Gamma(p) = \int_0^\infty e^{-x} x^{p-1} \, dx$ for
$p > 0$ (Eq. 2.16). -/
theorem real_gamma_eq_integral {p : ℝ} (hp : 0 < p) :
    Real.Gamma p = ∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ (p - 1) :=
  Real.Gamma_eq_integral hp

/-- The four Gamma-function identities listed in Section 2.2: $\Gamma(1) = 1$,
$\Gamma(s + 1) = s \Gamma(s)$ ($s \ne 0$), $\Gamma(n + 1) = n!$, and $\Gamma(1/2) = \sqrt{\pi}$. -/
theorem real_gamma_fundamental_properties :
    Real.Gamma 1 = 1 ∧ (∀ s : ℝ, s ≠ 0 → Real.Gamma (s + 1) = s * Real.Gamma s) ∧
      (∀ n : ℕ, Real.Gamma ((n : ℝ) + 1) = (n.factorial : ℝ)) ∧
      Real.Gamma (1 / 2) = Real.sqrt Real.pi :=
  ⟨Real.Gamma_one, fun _ hs ↦ Real.Gamma_add_one hs, Real.Gamma_nat_eq_factorial,
    Real.Gamma_one_half_eq⟩

/-- Half-integer Gamma identity $\Gamma\bigl(\frac{2k+1}{2} + 1\bigr) =
\frac{(2k + 1)!!}{2^{k+1}} \sqrt{\pi}$ bridging Eqs. (2.14)--(2.15) to Eq. (2.17). -/
theorem gamma_half_odd_add_one (k : ℕ) :
    Real.Gamma (((2 * k + 1 : ℕ) : ℝ) / 2 + 1) =
      ((2 * k + 1).doubleFactorial : ℝ) / 2 ^ (k + 1) * Real.sqrt Real.pi := by
  induction k with
  | zero =>
    have hd1 : (1 : ℕ).doubleFactorial = 1 := rfl
    simp only [Nat.mul_zero, zero_add, hd1, Nat.cast_one, pow_one]
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  | succ m ih =>
    have hne : ((2 * m + 1 : ℕ) : ℝ) / 2 + 1 ≠ 0 := by positivity
    rw [show ((2 * (m + 1) + 1 : ℕ) : ℝ) / 2 + 1 = (((2 * m + 1 : ℕ) : ℝ) / 2 + 1) + 1 by
      push_cast; ring, Real.Gamma_add_one hne, ih,
      show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, Nat.doubleFactorial_add_two]
    push_cast; ring

/-- Unified Gamma formula $V_n = \frac{\pi^{n/2}}{\Gamma(n/2 + 1)}$ deduced from Eqs. (2.14)--(2.15)
and the Gamma identities (Eq. 2.17). -/
theorem unitBallVolume_eq_pi_rpow_div_gamma (n : ℕ) :
    EuclideanSpace.unitBallVolume n = Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [unitBallVolume_two_mul k, show ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) by push_cast; ring,
      Real.rpow_natCast, Real.Gamma_nat_eq_factorial]
  · rw [unitBallVolume_two_mul_add_one k, gamma_half_odd_add_one k,
      show ((2 * k + 1 : ℕ) : ℝ) / 2 = (k : ℝ) + 1 / 2 by push_cast; ring,
      Real.rpow_add Real.pi_pos, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    have hsqrt : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hdf : (((2 * k + 1).doubleFactorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
    have h2pow : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
    field_simp [hsqrt, hdf, h2pow]; ring

/-- Unified Gamma formula $S_n = \frac{2 \pi^{(n+1)/2}}{\Gamma((n+1)/2)}$ (Eq. 2.18). -/
theorem roundSphereVolume_eq_two_pi_rpow_div_gamma (n : ℕ) :
    TauCeti.roundSphereVolume n =
      2 * Real.pi ^ (((n : ℝ) + 1) / 2) / Real.Gamma (((n : ℝ) + 1) / 2) := by
  rw [← mul_unitBallVolume_succ_eq_roundSphereVolume n,
    unitBallVolume_eq_pi_rpow_div_gamma (n + 1), Nat.cast_add, Nat.cast_one]
  have hs_pos : (0 : ℝ) < ((n : ℝ) + 1) / 2 := by positivity
  rw [Real.Gamma_add_one hs_pos.ne']
  have hgam_ne : Real.Gamma (((n : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hs_pos).ne'
  field_simp [hs_pos.ne', hgam_ne]

/-! #### Independent $n$-dimensional Gaussian integral derivation (Eqs. 2.19--2.23) -/

private theorem integrable_exp_neg_norm_sq (n : ℕ) :
    Integrable fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-‖x‖ ^ 2) := by
  have hprod : Integrable fun y : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (-(1 : ℝ) * (y i) ^ 2) := by
    rw [MeasureTheory.volume_pi]
    exact Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq zero_lt_one
  have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-‖x‖ ^ 2)) =
      (fun y : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (-(1 : ℝ) * (y i) ^ 2)) ∘ WithLp.ofLp := by
    ext x; rw [Function.comp_apply, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, ← Real.exp_sum]; congr 1; simp [Finset.sum_neg_distrib]
  rw [heq]
  exact (PiLp.volume_preserving_ofLp (ι := Fin n)).integrable_comp_of_integrable hprod

/-- $n$-dimensional Euclidean Gaussian integral $\int_{\mathbb{R}^n} e^{-\|x\|^2} \, dx = \pi^{n/2}$
(Eq. 2.19). -/
theorem integral_exp_neg_norm_sq (n : ℕ) :
    (∫ x : EuclideanSpace ℝ (Fin n), Real.exp (-‖x‖ ^ 2)) = Real.pi ^ ((n : ℝ) / 2) := by
  have hmp := MeasurePreserving.integral_comp (PiLp.volume_preserving_toLp (ι := Fin n))
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
    (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-‖x‖ ^ 2))
  rw [← hmp]
  have hcongr : (fun y : Fin n → ℝ ↦ Real.exp (-‖WithLp.toLp 2 y‖ ^ 2)) =
      fun y : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (-(1 : ℝ) * (y i) ^ 2) := by
    ext y; rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, ← Real.exp_sum]; congr 1; simp [Finset.sum_neg_distrib]
  rw [hcongr, MeasureTheory.volume_pi,
    MeasureTheory.integral_fintype_prod_eq_pow (fun t : ℝ ↦ Real.exp (-(1 : ℝ) * t ^ 2)),
    Fintype.card_fin, integral_gaussian (1 : ℝ), div_one, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul Real.pi_pos.le]
  ring_nf

/-- Spherical-coordinate reduction of the $(n+1)$-dimensional Gaussian integral (Eq. 2.20). -/
theorem integral_exp_neg_norm_sq_eq_toSphere_mul_Ioi (n : ℕ) :
    (∫ x : EuclideanSpace ℝ (Fin (n + 1)), Real.exp (-‖x‖ ^ 2)) =
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere.real univ *
        ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2) * r ^ n := by
  rw [integral_polarCoord_eq (integrable_exp_neg_norm_sq (n + 1))]
  have hcongr : ∀ r ∈ Ioi (0 : ℝ),
      r ^ n * (∫ u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          Real.exp (-‖r • (u : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2) ∂volume.toSphere) =
        (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere.real univ *
          (Real.exp (-r ^ 2) * r ^ n) := fun r hr ↦ by
    have hu_eq : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        Real.exp (-‖r • (u : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2) = Real.exp (-r ^ 2) := fun u ↦ by
      rw [norm_smul, Real.norm_of_nonneg (mem_Ioi.mp hr).le, mem_sphere_zero_iff_norm.mp u.2,
        mul_one]
    simp_rw [hu_eq, integral_const, Measure.real, smul_eq_mul]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]

/-- Radial substitution $R = r^2$ in the Gaussian radial integral yielding
$\frac{1}{2} \Gamma\bigl(\frac{n+1}{2}\bigr)$ (Eq. 2.21). -/
theorem integral_Ioi_exp_neg_sq_mul_pow (n : ℕ) :
    (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2) * r ^ n) =
      (1 / 2 : ℝ) *
        (∫ R in Ioi (0 : ℝ), Real.exp (-R) * R ^ (((n + 1 : ℕ) : ℝ) / 2 - 1)) ∧
    (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2) * r ^ n) =
      (1 / 2 : ℝ) * Real.Gamma (((n + 1 : ℕ) : ℝ) / 2) := by
  have hsub : (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2) * r ^ n) =
      (1 / 2 : ℝ) * ∫ R in Ioi (0 : ℝ), Real.exp (-R) * R ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) := by
    let g : ℝ → ℝ := fun R ↦ (1 / 2 : ℝ) * (Real.exp (-R) * R ^ (((n + 1 : ℕ) : ℝ) / 2 - 1))
    have hcomp := integral_comp_rpow_Ioi_of_pos (g := g) (p := (2 : ℝ)) two_pos
    rw [show (1 / 2 : ℝ) *
        (∫ R in Ioi (0 : ℝ), Real.exp (-R) * R ^ (((n + 1 : ℕ) : ℝ) / 2 - 1)) =
        ∫ R in Ioi (0 : ℝ), g R from (integral_const_mul _ _).symm, ← hcomp]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr_pos : 0 < r := mem_Ioi.mp hr
    simp only [g, smul_eq_mul]
    have hr2 : r ^ (2 : ℝ) = r ^ 2 := Real.rpow_two r
    have hrpow : r ^ ((2 : ℝ) - 1) * (r ^ (2 : ℝ)) ^ (((n + 1 : ℕ) : ℝ) / 2 - 1) = r ^ n := by
      rw [← Real.rpow_mul hr_pos.le, ← Real.rpow_add hr_pos,
        show (2 : ℝ) - 1 + 2 * (((n + 1 : ℕ) : ℝ) / 2 - 1) = (n : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    calc
      Real.exp (-r ^ 2) * r ^ n
        = Real.exp (-(r ^ (2 : ℝ))) *
            (r ^ ((2 : ℝ) - 1) * (r ^ (2 : ℝ)) ^ (((n + 1 : ℕ) : ℝ) / 2 - 1)) := by
          rw [← hr2, ← hrpow]
      _ = 2 * r ^ ((2 : ℝ) - 1) *
            (1 / 2 * (Real.exp (-(r ^ (2 : ℝ))) *
              (r ^ (2 : ℝ)) ^ (((n + 1 : ℕ) : ℝ) / 2 - 1))) := by ring
  exact ⟨hsub, by rw [hsub, Real.Gamma_eq_integral (by positivity)]⟩

/-- Independent derivation of $S_n = \frac{2 \pi^{(n+1)/2}}{\Gamma((n+1)/2)}$ via the Gaussian
integral (Eq. 2.22). -/
theorem toSphere_real_univ_via_gaussian (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere.real univ =
      2 * Real.pi ^ (((n + 1 : ℕ) : ℝ) / 2) / Real.Gamma (((n + 1 : ℕ) : ℝ) / 2) := by
  have heq := (integral_exp_neg_norm_sq (n + 1)).symm.trans
    (integral_exp_neg_norm_sq_eq_toSphere_mul_Ioi n)
  rw [(integral_Ioi_exp_neg_sq_mul_pow n).2] at heq
  have hgam_pos : 0 < Real.Gamma (((n + 1 : ℕ) : ℝ) / 2) :=
    Real.Gamma_pos_of_pos (by positivity)
  field_simp [hgam_pos.ne'] at heq ⊢; linarith

/-- Independent derivation of $V_{n+1} = \frac{\pi^{(n+1)/2}}{\Gamma((n+1)/2 + 1)}$ by radial
integration of Eq. (2.22) (Eq. 2.23). -/
theorem volume_real_ball_one_via_gaussian (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).real (ball 0 1) =
      Real.pi ^ (((n + 1 : ℕ) : ℝ) / 2) / Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1) := by
  rw [← TauCeti.integral_Ioo_pow_mul_toSphere_real_univ (μ := volume) (R := 1),
    finrank_euclideanSpace_fin, Nat.add_sub_cancel, toSphere_real_univ_via_gaussian]
  have hIoo : (∫ s in Ioo (0 : ℝ) 1, s ^ n) = 1 / ((n : ℝ) + 1) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow]; ring
  have hs_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / 2 := by positivity
  rw [hIoo, Real.Gamma_add_one hs_pos.ne']
  have hgam_ne : Real.Gamma (((n + 1 : ℕ) : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hs_pos).ne'
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  push_cast at hs_pos hgam_ne ⊢; field_simp [hs_pos.ne', hgam_ne, hn1]

end Papers.arxiv_2211_09704

end

end
