module

/- Source paper attribution (adapted work):
Vern I. Paulsen and Dinesh Singh,
"A Simple Proof of Bohr's Inequality", arXiv:2201.10251 (2022-01-25),
https://arxiv.org/abs/2201.10251.
Copyright © 2022 Vern I. Paulsen and Dinesh Singh.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. See README.md. -/

public import PaperLib.Analysis.Complex.BlaschkeHull
public import Papers.arxiv_2201_10251.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Paulsen–Singh Proof of Bohr's Inequality (`arXiv:2201.10251`)

This module formalizes Sections 1 and 3 of Vern I. Paulsen and Dinesh Singh, *A Simple Proof of
Bohr's Inequality* (`arXiv:2201.10251`), proving Bohr's classical inequality for the disc algebra
`Complex.DiskAlgebra` ($A(\mathbb{D})$) on $0 \le r \le 1/3$ via single Blaschke factors, boundary
Cauchy integral norm-continuity of the Bohr majorant, and the closed-convex-hull density of finite
Blaschke products (`Complex.exists_convexCombination_finiteBlaschke_norm_sub_lt`), together with
sharpness of the constant $1/3$ via the interior maximum of $M(\varphi_a, r)$ for $r > 1/3$.

## Main declarations

* **Single and finite Blaschke majorants**:
  `Papers.arxiv_2201_10251.taylorCoeff_blaschkeFactorDA_zero`,
  `Papers.arxiv_2201_10251.taylorCoeff_blaschkeFactorDA_succ`,
  `Papers.arxiv_2201_10251.majorant_blaschkeFactorDA`,
  `Papers.arxiv_2201_10251.majorant_blaschkeFactorDA_le_one`,
  `Papers.arxiv_2201_10251.majorant_blaschkeProductDA_le_one`,
  `Papers.arxiv_2201_10251.majorant_finiteConvexCombination_le_one`.
* **Boundary integral representation and majorant continuity**:
  `Papers.arxiv_2201_10251.taylorCoeff_eq_boundary_integral`,
  `Papers.arxiv_2201_10251.norm_taylorCoeff_le_norm`,
  `Papers.arxiv_2201_10251.norm_taylorCoeff_sub_le_norm`,
  `Papers.arxiv_2201_10251.abs_norm_taylorCoeff_sub_norm_le`,
  `Papers.arxiv_2201_10251.abs_majorant_sub_majorant_le_of_lt_one`,
  `Papers.arxiv_2201_10251.abs_majorant_sub_majorant_le`.
* **Bohr's inequality**: `Papers.arxiv_2201_10251.bohr_inequality_unit_ball`,
  `Papers.arxiv_2201_10251.bohr_inequality`,
  `Papers.arxiv_2201_10251.bohr_inequality_partial_sum`,
  `Papers.arxiv_2201_10251.ennrealMajorant_le_norm`.
* **Best-possible constant `1 / 3`**: `Papers.arxiv_2201_10251.blaschkeMajorantProfile`,
  `Papers.arxiv_2201_10251.blaschkeMajorantProfile_at_one`,
  `Papers.arxiv_2201_10251.hasDerivAt_blaschkeMajorantProfile_one`,
  `Papers.arxiv_2201_10251.deriv_blaschkeMajorantProfile_one_neg`,
  `Papers.arxiv_2201_10251.exists_isMaxOn_blaschkeMajorantProfile`,
  `Papers.arxiv_2201_10251.exists_single_blaschke_isMaxOn_one_lt_majorant`,
  `Papers.arxiv_2201_10251.bohr_radius_optimal`,
  `Papers.arxiv_2201_10251.bohr_radius_optimal_partial_sum`,
  `Papers.arxiv_2201_10251.bohr_radius_optimal_ennreal`,
  `Papers.arxiv_2201_10251.bohr_inequality_real_iff_le_one_third`,
  `Papers.arxiv_2201_10251.bohr_inequality_iff_le_one_third`.

## Source correspondence

* `main.tex`:
  - Section 1 (`\begin{thm}`, lines 32–34): `Papers.arxiv_2201_10251.bohr_inequality`,
    `Papers.arxiv_2201_10251.bohr_radius_optimal`,
    `Papers.arxiv_2201_10251.bohr_radius_optimal_ennreal`,
    `Papers.arxiv_2201_10251.bohr_inequality_real_iff_le_one_third`,
    `Papers.arxiv_2201_10251.bohr_inequality_iff_le_one_third`.
  - Section 3 (Single Blaschke factor expansion & inequality, line 52):
    `Papers.arxiv_2201_10251.taylorCoeff_blaschkeFactorDA_zero`,
    `Papers.arxiv_2201_10251.taylorCoeff_blaschkeFactorDA_succ`,
    `Papers.arxiv_2201_10251.majorant_blaschkeFactorDA`,
    `Papers.arxiv_2201_10251.majorant_blaschkeFactorDA_le_one`.
  - Section 3 (Cauchy integral coefficient bound & majorant continuity, line 53):
    `Papers.arxiv_2201_10251.taylorCoeff_eq_boundary_integral`,
    `Papers.arxiv_2201_10251.norm_taylorCoeff_sub_le_norm`,
    `Papers.arxiv_2201_10251.abs_majorant_sub_majorant_le`.
  - Section 3 (Density deduction via finite Blaschke products, line 53):
    `Papers.arxiv_2201_10251.majorant_blaschkeProductDA_le_one`,
    `Papers.arxiv_2201_10251.majorant_finiteConvexCombination_le_one`,
    `Papers.arxiv_2201_10251.bohr_inequality_unit_ball`,
    `Papers.arxiv_2201_10251.bohr_inequality`.
  - Section 3 (Sharpness of `1 / 3` via derivative at `|a| = 1` & maximum attainment, line 55):
    `Papers.arxiv_2201_10251.blaschkeMajorantProfile_at_one`,
    `Papers.arxiv_2201_10251.hasDerivAt_blaschkeMajorantProfile_one`,
    `Papers.arxiv_2201_10251.deriv_blaschkeMajorantProfile_one_neg`,
    `Papers.arxiv_2201_10251.exists_isMaxOn_blaschkeMajorantProfile`,
    `Papers.arxiv_2201_10251.exists_single_blaschke_isMaxOn_one_lt_majorant`,
    `Papers.arxiv_2201_10251.bohr_radius_optimal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_10251

open Complex Filter Metric Set
open scoped ComplexConjugate ENNReal NNReal Topology

/-! ### Section 1: Single and Finite Blaschke Factor Majorants -/

section BlaschkeFactorMajorant

private lemma blaschkeFactor_eq_neg_add (a z : ℂ) (hden : 1 - starRingEnd ℂ a * z ≠ 0) :
    blaschkeFactor a z = -a + ((1 - a * starRingEnd ℂ a) * z) / (1 - starRingEnd ℂ a * z) := by
  rw [blaschkeFactor_def, add_comm (-a), div_add' _ _ _ hden]
  congr 1
  ring

private lemma hasSum_blaschkeFactor {a : ℂ} (ha : ‖a‖ < 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum
      (fun n : ℕ ↦
        (match n with | 0 => -a | k + 1 => (starRingEnd ℂ a) ^ k * (1 - a * starRingEnd ℂ a)) *
          z ^ n)
      ((blaschkeFactorDA ha).1 ⟨z, ball_subset_closedBall hz⟩) := by
  have hden : 1 - starRingEnd ℂ a * z ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_ball_zero_iff.mp hz).le ha
  have hlt : ‖starRingEnd ℂ a * z‖ < 1 := by
    rw [norm_mul, RCLike.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg a) (mem_ball_zero_iff.mp hz).le).trans_lt ha
  have hgeom := (hasSum_geometric_of_norm_lt_one hlt).mul_left ((1 - a * starRingEnd ℂ a) * z)
  have hev : (1 - a * starRingEnd ℂ a) * z * (1 - starRingEnd ℂ a * z)⁻¹ =
      (blaschkeFactorDA ha).1 ⟨z, ball_subset_closedBall hz⟩ - (-a) := by
    rw [coe_blaschkeFactorDA_apply, blaschkeFactor_eq_neg_add a z hden, div_eq_mul_inv]
    ring
  rw [hev] at hgeom
  let c : ℕ → ℂ := fun n ↦
    match n with | 0 => -a | k + 1 => (starRingEnd ℂ a) ^ k * (1 - a * starRingEnd ℂ a)
  have hshift : HasSum (fun k : ℕ ↦ c (k + 1) * z ^ (k + 1))
      ((blaschkeFactorDA ha).1 ⟨z, ball_subset_closedBall hz⟩ - c 0 * z ^ 0) := by
    simpa only [pow_zero, mul_one] using hgeom.congr_fun fun k ↦ by
      dsimp only [c]
      rw [mul_pow, pow_succ]
      ring
  exact (hasSum_nat_add_iff' (f := fun n ↦ c n * z ^ n) 1).mp
    (by simpa [Finset.sum_range_one] using hshift)

/-- The `0`-th Taylor coefficient of the single Blaschke factor `Complex.blaschkeFactorDA ha` is
`-a`. -/
theorem taylorCoeff_blaschkeFactorDA_zero {a : ℂ} (ha : ‖a‖ < 1) :
    taylorCoeff (blaschkeFactorDA ha) 0 = -a :=
  taylorCoeff_eq_of_hasSum (f := blaschkeFactorDA ha)
    (c := fun n ↦
      match n with | 0 => -a | k + 1 => (starRingEnd ℂ a) ^ k * (1 - a * starRingEnd ℂ a))
    (fun _ hz ↦ hasSum_blaschkeFactor ha hz) 0

/-- The `(k + 1)`-st Taylor coefficient of `Complex.blaschkeFactorDA ha` is
`(starRingEnd ℂ a) ^ k * (1 - a * starRingEnd ℂ a)`. -/
@[simp, grind =]
theorem taylorCoeff_blaschkeFactorDA_succ {a : ℂ} (ha : ‖a‖ < 1) (k : ℕ) :
    taylorCoeff (blaschkeFactorDA ha) (k + 1) =
      (starRingEnd ℂ a) ^ k * (1 - a * starRingEnd ℂ a) :=
  taylorCoeff_eq_of_hasSum (f := blaschkeFactorDA ha)
    (c := fun n ↦
      match n with | 0 => -a | m + 1 => (starRingEnd ℂ a) ^ m * (1 - a * starRingEnd ℂ a))
    (fun _ hz ↦ hasSum_blaschkeFactor ha hz) (k + 1)

/-- Norm of the `0`-th Taylor coefficient of `Complex.blaschkeFactorDA ha`. -/
theorem norm_taylorCoeff_blaschkeFactorDA_zero {a : ℂ} (ha : ‖a‖ < 1) :
    ‖taylorCoeff (blaschkeFactorDA ha) 0‖ = ‖a‖ := by
  rw [taylorCoeff_blaschkeFactorDA_zero, norm_neg]

/-- Norm of the `(k + 1)`-st Taylor coefficient of `Complex.blaschkeFactorDA ha`. -/
theorem norm_taylorCoeff_blaschkeFactorDA_succ {a : ℂ} (ha : ‖a‖ < 1) (k : ℕ) :
    ‖taylorCoeff (blaschkeFactorDA ha) (k + 1)‖ = ‖a‖ ^ k * (1 - ‖a‖ ^ 2) := by
  have hnn : 0 ≤ 1 - ‖a‖ ^ 2 := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg a) ha.le)
  have h1 : 1 - a * starRingEnd ℂ a = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj', Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
  rw [taylorCoeff_blaschkeFactorDA_succ, h1, norm_mul, norm_pow, RCLike.norm_conj,
    Complex.norm_of_nonneg hnn]

/-- Exact closed form of the Bohr majorant of a single Blaschke factor
$\varphi_a(z) = (z - a)/(1 - \bar{a} z)$ for `‖a‖ < 1` and `0 ≤ r < 1`:
$M(\varphi_a, r) = \frac{|a| + (1 - 2 |a|^2) r}{1 - |a| r}$. -/
theorem majorant_blaschkeFactorDA {a : ℂ} (ha : ‖a‖ < 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    majorant (blaschkeFactorDA ha) r = (‖a‖ + (1 - 2 * ‖a‖ ^ 2) * r) / (1 - ‖a‖ * r) := by
  have hr : |r| < 1 := by rwa [abs_of_nonneg hr0]
  have hs := summable_majorant (blaschkeFactorDA ha) hr
  have har_lt : ‖a‖ * r < 1 :=
    (mul_le_of_le_one_right (norm_nonneg a) hr1.le).trans_lt ha
  have hden : 1 - ‖a‖ * r ≠ 0 := (sub_pos.mpr har_lt).ne'
  rw [majorant_eq_tsum, hs.tsum_eq_zero_add, pow_zero, mul_one,
    norm_taylorCoeff_blaschkeFactorDA_zero]
  have htail : (∑' k : ℕ, ‖taylorCoeff (blaschkeFactorDA ha) (k + 1)‖ * r ^ (k + 1)) =
      (1 - ‖a‖ ^ 2) * r / (1 - ‖a‖ * r) := by
    have hfun : (fun k : ℕ ↦ ‖taylorCoeff (blaschkeFactorDA ha) (k + 1)‖ * r ^ (k + 1)) =
        fun k : ℕ ↦ ((1 - ‖a‖ ^ 2) * r) * (‖a‖ * r) ^ k := by
      ext k
      rw [norm_taylorCoeff_blaschkeFactorDA_succ, mul_pow, pow_succ]
      ring
    rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one (mul_nonneg (norm_nonneg a) hr0) har_lt,
      div_eq_mul_inv]
  rw [htail]
  field_simp [hden]
  ring

/-- Bohr's inequality for a single Blaschke factor:
for `‖a‖ < 1` and `0 ≤ r ≤ 1 / 3`, $M(\varphi_a, r) \le 1$. -/
theorem majorant_blaschkeFactorDA_le_one {a : ℂ} (ha : ‖a‖ < 1) {r : ℝ} (hr0 : 0 ≤ r)
    (hr3 : r ≤ 1 / 3) : majorant (blaschkeFactorDA ha) r ≤ 1 := by
  have hr1 : r < 1 := hr3.trans_lt (by norm_num)
  have hden : 0 < 1 - ‖a‖ * r :=
    sub_pos.mpr ((mul_le_of_le_one_right (norm_nonneg a) hr1.le).trans_lt ha)
  rw [majorant_blaschkeFactorDA ha hr0 hr1, div_le_one hden]
  have hdiff : 1 - ‖a‖ * r - (‖a‖ + (1 - 2 * ‖a‖ ^ 2) * r) =
      (1 - ‖a‖) * ((1 - 3 * r) + 2 * (1 - ‖a‖) * r) := by ring
  have hnonneg : 0 ≤ (1 - ‖a‖) * ((1 - 3 * r) + 2 * (1 - ‖a‖) * r) :=
    mul_nonneg (sub_nonneg.mpr ha.le) (by nlinarith [sub_nonneg.mpr ha.le])
  linarith

/-- **Bohr's inequality for any finite Blaschke product**:
for every `u : Circle` and finite unit-disc zero multiset `A`, `M(blaschkeProductDA u hA, r) ≤ 1`
on `0 ≤ r ≤ 1 / 3`. -/
theorem majorant_blaschkeProductDA_le_one (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) {r : ℝ} (hr0 : 0 ≤ r) (hr3 : r ≤ 1 / 3) :
    majorant (blaschkeProductDA u hA) r ≤ 1 := by
  have hr1 : r < 1 := hr3.trans_lt (by norm_num)
  induction A using Multiset.induction_on with
  | empty =>
    rw [blaschkeProductDA_zero, majorant_algebraMap, Circle.norm_coe]
  | cons a s ih =>
    have ha : ‖a‖ < 1 := hA a (Multiset.mem_cons_self a s)
    have hs : IsUnitDiscBlaschkeZeros s := fun b hb ↦ hA b (Multiset.mem_cons_of_mem hb)
    have hcon : blaschkeProductDA u hA = blaschkeFactorDA ha * blaschkeProductDA u hs :=
      blaschkeProductDA_cons u ha hs
    rw [hcon]
    exact (majorant_mul_le (blaschkeFactorDA ha) (blaschkeProductDA u hs) hr0 hr1).trans
      ((mul_le_of_le_one_right (majorant_nonneg (blaschkeFactorDA ha) hr0) (ih hs)).trans
        (majorant_blaschkeFactorDA_le_one ha hr0 hr3))

/-- **Bohr's inequality for any finite convex combination of finite Blaschke products**:
if `B i ∈ Complex.finiteBlaschkeDiskAlgebraSet`, `0 ≤ w i`, and `∑ i, w i = 1`, then
`M(∑ i, w i • B i, r) ≤ 1` for `0 ≤ r ≤ 1 / 3`. -/
theorem majorant_finiteConvexCombination_le_one {n : ℕ} (w : Fin n → ℝ) (B : Fin n → DiskAlgebra)
    (hB : ∀ i, B i ∈ finiteBlaschkeDiskAlgebraSet) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr3 : r ≤ 1 / 3) :
    majorant (∑ i, w i • B i) r ≤ 1 := by
  refine majorant_convexCombination_le_one w B hw0 hw1 hr0 (hr3.trans_lt (by norm_num)) fun i ↦ ?_
  obtain ⟨A, hA, _, hBi⟩ := mem_finiteBlaschkeDiskAlgebraSet_iff.mp (hB i)
  rw [hBi]
  exact majorant_blaschkeProductDA_le_one 1 hA hr0 hr3

end BlaschkeFactorMajorant

/-! ### Section 2: Boundary Cauchy Integral Formula and Norm Continuity of `M(f, r)` -/

section BoundaryIntegralAndContinuity

/-- Boundary Cauchy integral representation of Maclaurin coefficients in `Complex.DiskAlgebra`:
$a_n(f) = \frac{1}{2\pi} \int_0^{2\pi} f(\mathrm{e}^{\mathrm{i}\theta})\,
\mathrm{e}^{-\mathrm{i} n \theta}\,d\theta$. -/
theorem taylorCoeff_eq_boundary_integral (f : DiskAlgebra) (n : ℕ) :
    taylorCoeff f n =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
          f.1 ⟨Complex.exp ((θ : ℂ) * Complex.I),
            mem_closedBall_zero_iff.mpr (Complex.norm_exp_ofReal_mul_I θ).le⟩ *
          Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) := by
  have hdiffCl : DiffContOnCl ℂ (diskZeroExtend f.1) (ball (0 : ℂ) 1) :=
    ⟨f.2, by rw [closure_ball _ one_ne_zero]; exact continuousOn_diskZeroExtend f.1⟩
  have hci := hdiffCl.circleIntegral_one_div_sub_center_pow_smul zero_lt_one n
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  have hrhs : (2 * Real.pi * Complex.I : ℂ)⁻¹ *
      ((2 * Real.pi * Complex.I / (n.factorial : ℂ)) •
        iteratedDeriv n (diskZeroExtend f.1) 0) = taylorCoeff f n := by
    rw [smul_eq_mul, taylorCoeff_eq_iteratedDeriv]
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [h2piI, hfac]
  rw [← hrhs, ← hci]
  have hlhs_int : (2 * Real.pi * Complex.I : ℂ)⁻¹ *
      (∮ z in C(0, 1), (1 / (z - 0) ^ (n + 1)) • diskZeroExtend f.1 z) =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
          Complex.I⁻¹ * (deriv (circleMap 0 1) θ •
            ((1 / (circleMap 0 1 θ - 0) ^ (n + 1)) •
              diskZeroExtend f.1 (circleMap 0 1 θ))) := by
    rw [circleIntegral, show (2 * Real.pi * Complex.I : ℂ)⁻¹ =
        (2 * Real.pi : ℂ)⁻¹ * Complex.I⁻¹ by ring_nf, mul_assoc]
    congr 1
    rw [← smul_eq_mul, ← intervalIntegral.integral_smul]
    rfl
  rw [hlhs_int]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hexp_mem : Complex.exp ((θ : ℂ) * Complex.I) ∈ closedBall (0 : ℂ) 1 :=
    mem_closedBall_zero_iff.mpr (Complex.norm_exp_ofReal_mul_I θ).le
  have hexp_ne : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hc_eq : circleMap (0 : ℂ) 1 θ = Complex.exp ((θ : ℂ) * Complex.I) := by
    simp [circleMap]
  have hexp_inv : (Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I)))⁻¹ =
      Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_neg]; congr 1; ring
  rw [deriv_circleMap, hc_eq, sub_zero, diskZeroExtend_of_mem f.1 hexp_mem, smul_eq_mul,
    smul_eq_mul, one_div, pow_succ', mul_inv, ← Complex.exp_nat_mul, hexp_inv]
  field_simp [Complex.I_ne_zero, hexp_ne]

/-- Cauchy coefficient bound `|a_n(f)| ≤ ‖f‖_∞` on `Complex.DiskAlgebra`. -/
theorem norm_taylorCoeff_le_norm (f : DiskAlgebra) (n : ℕ) :
    ‖taylorCoeff f n‖ ≤ ‖f‖ := by
  rw [taylorCoeff_eq_boundary_integral f n, norm_mul, norm_inv, Complex.norm_mul,
    Complex.norm_ofNat, Complex.norm_of_nonneg Real.pi_pos.le]
  have hint_le :
      ‖∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
        f.1 ⟨Complex.exp ((θ : ℂ) * Complex.I),
          mem_closedBall_zero_iff.mpr (Complex.norm_exp_ofReal_mul_I θ).le⟩ *
        Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)‖ ≤
      ‖f‖ * |2 * Real.pi - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ ?_
    have hexp_norm : ‖Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
      have heq : -(n : ℂ) * (θ : ℂ) * Complex.I = (((-(n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hexp_norm, mul_one]
    exact norm_diskAlgebra_apply_le f _
  rw [sub_zero, abs_of_pos Real.two_pi_pos] at hint_le
  calc (2 * Real.pi)⁻¹ *
        ‖∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
          f.1 ⟨Complex.exp ((θ : ℂ) * Complex.I),
            mem_closedBall_zero_iff.mpr (Complex.norm_exp_ofReal_mul_I θ).le⟩ *
          Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)‖
      ≤ (2 * Real.pi)⁻¹ * (‖f‖ * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = ‖f‖ := by field_simp [Real.two_pi_pos.ne']

/-- Reverse triangle inequality for Maclaurin coefficient moduli:
`||a_n| - |b_n|| ≤ |a_n - b_n|`. -/
lemma abs_norm_taylorCoeff_sub_norm_le (f g : DiskAlgebra) (n : ℕ) :
    |‖taylorCoeff f n‖ - ‖taylorCoeff g n‖| ≤ ‖taylorCoeff f n - taylorCoeff g n‖ :=
  abs_norm_sub_norm_le (taylorCoeff f n) (taylorCoeff g n)

/-- Coefficient difference bound `|a_n(f) - b_n(g)| ≤ ‖f - g‖_∞` via the boundary Cauchy
integral. -/
theorem norm_taylorCoeff_sub_le_norm (f g : DiskAlgebra) (n : ℕ) :
    ‖taylorCoeff f n - taylorCoeff g n‖ ≤ ‖f - g‖ := by
  rw [← taylorCoeff_sub]
  exact norm_taylorCoeff_le_norm (f - g) n

/-- General norm-continuity bound for the Bohr majorant on `0 ≤ r < 1`:
$|M(f, r) - M(g, r)| \le (1 - r)^{-1} \|f - g\|_\infty$. -/
theorem abs_majorant_sub_majorant_le_of_lt_one (f g : DiskAlgebra) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    |majorant f r - majorant g r| ≤ (1 - r)⁻¹ * ‖f - g‖ := by
  have hr : |r| < 1 := by rwa [abs_of_nonneg hr0]
  have hsf := summable_majorant f hr
  have hsg := summable_majorant g hr
  have hsub : majorant f r - majorant g r =
      ∑' n : ℕ, (‖taylorCoeff f n‖ - ‖taylorCoeff g n‖) * r ^ n := by
    rw [majorant_eq_tsum, majorant_eq_tsum, ← hsf.tsum_sub hsg]
    refine tsum_congr fun n ↦ ?_
    ring
  have hdom : Summable fun n : ℕ ↦ ‖f - g‖ * r ^ n :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left ‖f - g‖
  have hterm_le : ∀ n : ℕ, ‖(‖taylorCoeff f n‖ - ‖taylorCoeff g n‖) * r ^ n‖ ≤ ‖f - g‖ * r ^ n :=
    fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr0 n)]
      exact mul_le_mul_of_nonneg_right
        ((abs_norm_taylorCoeff_sub_norm_le f g n).trans (norm_taylorCoeff_sub_le_norm f g n))
        (pow_nonneg hr0 n)
  have hnorm_sum : Summable fun n : ℕ ↦ ‖(‖taylorCoeff f n‖ - ‖taylorCoeff g n‖) * r ^ n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hdom
  rw [hsub, ← Real.norm_eq_abs]
  calc ‖∑' n : ℕ, (‖taylorCoeff f n‖ - ‖taylorCoeff g n‖) * r ^ n‖
      ≤ ∑' n : ℕ, ‖(‖taylorCoeff f n‖ - ‖taylorCoeff g n‖) * r ^ n‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, ‖f - g‖ * r ^ n := hnorm_sum.tsum_le_tsum hterm_le hdom
    _ = (1 - r)⁻¹ * ‖f - g‖ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, mul_comm]

/-- Norm-Lipschitz continuity of $M(f, r)$ on $0 \le r \le 1/3$:
$|M(f, r) - M(g, r)| \le \frac{3}{2} \|f - g\|_\infty$. -/
theorem abs_majorant_sub_majorant_le (f g : DiskAlgebra) {r : ℝ} (hr0 : 0 ≤ r) (hr3 : r ≤ 1 / 3) :
    |majorant f r - majorant g r| ≤ (3 / 2 : ℝ) * ‖f - g‖ := by
  have hr1 : r < 1 := hr3.trans_lt (by norm_num)
  have hinv_le : (1 - r)⁻¹ ≤ 3 / 2 := by
    rw [show (3 / 2 : ℝ) = (1 - 1 / 3 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) (by linarith)
  exact (abs_majorant_sub_majorant_le_of_lt_one f g hr0 hr1).trans
    (mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _))

end BoundaryIntegralAndContinuity

/-! ### Section 3: Bohr's Inequality via Fisher's Closed Convex Hull Theorem -/

section BohrInequalityProof

/-- **Bohr's inequality on the closed unit ball of $A(\mathbb{D})$**:
if `‖f‖ ≤ 1` and `0 ≤ r ≤ 1 / 3`, then $M(f, r) \le 1$, proved via uniform approximation by
convex combinations of finite Blaschke products. -/
theorem bohr_inequality_unit_ball (f : DiskAlgebra) (hf : ‖f‖ ≤ 1) {r : ℝ} (hr0 : 0 ≤ r)
    (hr3 : r ≤ 1 / 3) : majorant f r ≤ 1 := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨n, _, w, B, hB_mem, hw0, hw1, hdist⟩ :=
    exists_convexCombination_finiteBlaschke_norm_sub_lt hf (show 0 < 2 * ε / 3 by positivity)
  have hconv_le : majorant (∑ i, w i • B i) r ≤ 1 :=
    majorant_finiteConvexCombination_le_one w B hB_mem hw0 hw1 hr0 hr3
  have hcont : majorant f r - majorant (∑ i, w i • B i) r ≤ (3 / 2 : ℝ) * ‖f - ∑ i, w i • B i‖ :=
    (le_abs_self _).trans (abs_majorant_sub_majorant_le f (∑ i, w i • B i) hr0 hr3)
  linarith

/-- **Bohr's inequality** on the complex disc algebra:
for every $f \in A(\mathbb{D})$ and every $0 \le r \le 1/3$,
$\sum_{n=0}^\infty |a_n| r^n \le \|f\|_\infty$. -/
theorem bohr_inequality (f : DiskAlgebra) {r : ℝ} (hr0 : 0 ≤ r) (hr3 : r ≤ 1 / 3) :
    majorant f r ≤ ‖f‖ := by
  by_cases hf0 : f = 0
  · subst hf0; simp
  · have hnorm_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
    let g : DiskAlgebra := (‖f‖ : ℂ)⁻¹ • f
    have hg_norm : ‖g‖ = 1 := by
      dsimp only [g]
      rw [norm_smul, norm_inv, Complex.norm_of_nonneg hnorm_pos.le, inv_mul_cancel₀ hnorm_pos.ne']
    have hg_le : majorant g r ≤ 1 := bohr_inequality_unit_ball g hg_norm.le hr0 hr3
    have hfg : f = (‖f‖ : ℂ) • g := by
      dsimp only [g]
      rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hnorm_pos.ne'), one_smul]
    calc majorant f r
        = ‖(‖f‖ : ℂ)‖ * majorant g r := by nth_rw 1 [hfg]; rw [majorant_smul]
      _ = ‖f‖ * majorant g r := by rw [Complex.norm_of_nonneg hnorm_pos.le]
      _ ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left hg_le hnorm_pos.le
      _ = ‖f‖ := mul_one _

/-- Finite partial-sum consequence of **Bohr's inequality** for `0 ≤ r ≤ 1 / 3`. -/
theorem bohr_inequality_partial_sum (f : DiskAlgebra) {r : ℝ} (hr0 : 0 ≤ r) (hr3 : r ≤ 1 / 3)
    (N : ℕ) : ∑ n ∈ Finset.range N, ‖taylorCoeff f n‖ * r ^ n ≤ ‖f‖ := by
  have hle : ∑ n ∈ Finset.range N, ‖taylorCoeff f n‖ * r ^ n ≤ majorant f r := by
    rw [majorant_eq_tsum]
    exact (hasSum_majorant f (by rw [abs_of_nonneg hr0]; linarith)).summable.sum_le_tsum
      (Finset.range N) fun _ _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _)
  exact hle.trans (bohr_inequality f hr0 hr3)

/-- Extended-nonnegative formulation of **Bohr's inequality** for `r : ℝ≥0` with `r ≤ 1 / 3`. -/
theorem ennrealMajorant_le_norm (f : DiskAlgebra) {r : ℝ≥0} (hr3 : r ≤ 1 / 3) :
    ennrealMajorant f r ≤ (‖f‖₊ : ℝ≥0∞) := by
  have hr1 : r < 1 := hr3.trans_lt (by norm_num)
  have hr3' : (r : ℝ) ≤ 1 / 3 := by exact_mod_cast hr3
  rw [ennrealMajorant_eq_ofReal_majorant f hr1, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
  exact ENNReal.ofReal_le_ofReal (bohr_inequality f r.coe_nonneg hr3')

end BohrInequalityProof

/-! ### Section 4: Optimality of `1 / 3` via Single Blaschke Factors -/

section Optimality

/-- The majorant profile $x \mapsto \frac{x + (1 - 2 x^2) r}{1 - x r}$ of a single Blaschke
factor $\varphi_x$ with $0 \le x < 1$. -/
noncomputable def blaschkeMajorantProfile (r x : ℝ) : ℝ :=
  (x + (1 - 2 * x ^ 2) * r) / (1 - x * r)

/-- Definitional formula for `Papers.arxiv_2201_10251.blaschkeMajorantProfile`. -/
lemma blaschkeMajorantProfile_def (r x : ℝ) :
    blaschkeMajorantProfile r x = (x + (1 - 2 * x ^ 2) * r) / (1 - x * r) := by rfl

/-- On `x ∈ [0, 1)`, `Papers.arxiv_2201_10251.blaschkeMajorantProfile r x` equals `M(φ_x, r)`
for `0 ≤ r < 1`. -/
lemma majorant_blaschkeFactorDA_ofReal {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    majorant (blaschkeFactorDA (show ‖(x : ℂ)‖ < 1 by rwa [Complex.norm_of_nonneg hx0])) r =
      blaschkeMajorantProfile r x := by
  rw [majorant_blaschkeFactorDA _ hr0 hr1, Complex.norm_of_nonneg hx0, blaschkeMajorantProfile_def]

/-- At `|a| = 1` (`x = 1`), the Blaschke majorant profile evaluates to `1`. -/
theorem blaschkeMajorantProfile_at_one {r : ℝ} (hr1 : r ≠ 1) :
    blaschkeMajorantProfile r 1 = 1 := by
  have hden : 1 - (1 : ℝ) * r ≠ 0 := by intro h; apply hr1; linarith
  rw [blaschkeMajorantProfile_def]
  field_simp [hden]
  ring

/-- Derivative of `Papers.arxiv_2201_10251.blaschkeMajorantProfile r` at `x = 1`:
$\frac{d}{dx}\big|_{x=1} \frac{x + (1 - 2 x^2) r}{1 - x r} = \frac{1 - 3r}{1 - r}$. -/
theorem hasDerivAt_blaschkeMajorantProfile_one {r : ℝ} (hr1 : r ≠ 1) :
    HasDerivAt (blaschkeMajorantProfile r) ((1 - 3 * r) / (1 - r)) 1 := by
  have hden_ne : 1 - (1 : ℝ) * r ≠ 0 := by intro h; apply hr1; linarith
  have hnum : HasDerivAt (fun x : ℝ ↦ x + (1 - 2 * x ^ 2) * r) (1 - 4 * r) 1 := by
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) ((2 : ℕ) * (1 : ℝ) ^ (2 - 1)) 1 :=
      hasDerivAt_pow 2 1
    have hquad : HasDerivAt (fun x : ℝ ↦ (1 - 2 * x ^ 2) * r) (-(4 * r)) 1 := by
      convert (((hasDerivAt_const 1 (1 : ℝ)).sub (hpow.const_mul 2)).mul_const r) using 1
      ring
    convert (hasDerivAt_id (1 : ℝ)).add hquad using 1
    ext x; simp
  have hden : HasDerivAt (fun x : ℝ ↦ 1 - x * r) (-r) 1 := by
    convert (hasDerivAt_const 1 (1 : ℝ)).sub ((hasDerivAt_id (1 : ℝ)).mul_const r) using 1
    · ext x; simp [mul_comm]
    · ring
  have hdiv := hnum.div hden hden_ne
  convert hdiv using 1
  · ext x; rfl
  · field_simp [show 1 - r ≠ 0 from sub_ne_zero.mpr hr1.symm]
    ring

/-- For `1 / 3 < r < 1`, the derivative `(1 - 3 * r) / (1 - r)` at `x = 1` is strictly negative. -/
theorem deriv_blaschkeMajorantProfile_one_neg {r : ℝ} (hr3 : 1 / 3 < r) (hr1 : r < 1) :
    (1 - 3 * r) / (1 - r) < 0 :=
  div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hr1)

/-- For `1 / 3 < r < 1`, `Papers.arxiv_2201_10251.blaschkeMajorantProfile r` attains its maximum
on `[0, 1]` at an interior-left point `x₀ ∈ [0, 1)` with value strictly greater than `1`. -/
theorem exists_isMaxOn_blaschkeMajorantProfile {r : ℝ} (hr3 : 1 / 3 < r) (hr1 : r < 1) :
    ∃ x₀ ∈ Ico (0 : ℝ) 1,
      IsMaxOn (blaschkeMajorantProfile r) (Icc 0 1) x₀ ∧ 1 < blaschkeMajorantProfile r x₀ := by
  have hr0 : 0 ≤ r := by linarith
  have hcont : ContinuousOn (blaschkeMajorantProfile r) (Icc 0 1) := by
    refine ContinuousOn.div
      (continuousOn_id.add ((continuousOn_const.sub (continuousOn_const.mul
        (continuousOn_id.pow 2))).mul continuousOn_const))
      (continuousOn_const.sub (continuousOn_id.mul continuousOn_const)) fun x hx ↦ ?_
    have hle : x * r ≤ 1 * r := mul_le_mul_of_nonneg_right hx.2 hr0
    linarith
  obtain ⟨x₀, hx₀, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), le_rfl, zero_le_one⟩ hcont
  have hderiv := hasDerivAt_blaschkeMajorantProfile_one hr1.ne
  have hneg := deriv_blaschkeMajorantProfile_one_neg hr3 hr1
  have hev_slope : ∀ᶠ x : ℝ in 𝓝[<] (1 : ℝ),
      slope (blaschkeMajorantProfile r) 1 x < 0 :=
    (hderiv.tendsto_slope.mono_left (nhdsLT_le_nhdsNE 1)) (Iio_mem_nhds hneg)
  have hev_Ioo : ∀ᶠ x : ℝ in 𝓝[<] (1 : ℝ), x ∈ Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsLT zero_lt_one
  have : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot (1 : ℝ)
  obtain ⟨x, ⟨hx0, hx1⟩, hsl⟩ := (hev_Ioo.and hev_slope).exists
  rw [slope_def_field, blaschkeMajorantProfile_at_one hr1.ne] at hsl
  have hgt1 : 1 < blaschkeMajorantProfile r x := by
    have hnum_pos : 0 < blaschkeMajorantProfile r x - 1 := by
      have hdiv_neg : (blaschkeMajorantProfile r x - 1) / (x - 1) < 0 := hsl
      by_contra hle
      push Not at hle
      have : 0 ≤ (blaschkeMajorantProfile r x - 1) / (x - 1) :=
        div_nonneg_of_nonpos hle (sub_nonpos.mpr hx1.le)
      linarith
    linarith
  have hmax_gt1 : 1 < blaschkeMajorantProfile r x₀ :=
    hgt1.trans_le (hmax ⟨hx0.le, hx1.le⟩)
  have hx₀_ne1 : x₀ ≠ 1 := fun h1 ↦ by
    rw [h1, blaschkeMajorantProfile_at_one hr1.ne] at hmax_gt1
    exact lt_irrefl 1 hmax_gt1
  exact ⟨x₀, ⟨hx₀.1, lt_of_le_of_ne hx₀.2 hx₀_ne1⟩, hmax, hmax_gt1⟩

/-- **Interior maximum attainment on single Blaschke factors**:
for `1 / 3 < r < 1`, there exists `a : ℂ` with `‖a‖ < 1` whose Blaschke factor `φ_a` maximizes
`M(φ_x, r)` over all `x ∈ [0, 1]` and satisfies `‖φ_a‖ = 1 < M(φ_a, r)`. -/
theorem exists_single_blaschke_isMaxOn_one_lt_majorant {r : ℝ} (hr3 : 1 / 3 < r) (hr1 : r < 1) :
    ∃ (a : ℂ) (ha : ‖a‖ < 1),
      IsMaxOn (blaschkeMajorantProfile r) (Icc 0 1) ‖a‖ ∧
      ‖blaschkeFactorDA ha‖ = 1 ∧
      1 < majorant (blaschkeFactorDA ha) r := by
  obtain ⟨x₀, ⟨hx0, hx1⟩, hmax, hgt1⟩ := exists_isMaxOn_blaschkeMajorantProfile hr3 hr1
  have ha : ‖(x₀ : ℂ)‖ < 1 := by rwa [Complex.norm_of_nonneg hx0]
  refine ⟨(x₀ : ℂ), ha, ?_, norm_blaschkeFactorDA ha, ?_⟩
  · rw [Complex.norm_of_nonneg hx0]; exact hmax
  · rwa [majorant_blaschkeFactorDA_ofReal hx0 hx1 (by linarith) hr1]

/-- **Sharpness of `1 / 3` on `(1 / 3, 1)`**:
for every `r` with `1 / 3 < r < 1`, there exists `f : Complex.DiskAlgebra` with `‖f‖ = 1` and
`‖f‖ < majorant f r`. -/
theorem bohr_radius_optimal {r : ℝ} (hr3 : 1 / 3 < r) (hr1 : r < 1) :
    ∃ f : DiskAlgebra, ‖f‖ = 1 ∧ ‖f‖ < majorant f r := by
  obtain ⟨_, ha, _, hnorm, hgt⟩ := exists_single_blaschke_isMaxOn_one_lt_majorant hr3 hr1
  exact ⟨blaschkeFactorDA ha, hnorm, hnorm.symm ▸ hgt⟩

/-- **Partial-sum sharpness for all `r > 1 / 3`**:
for every `r > 1 / 3` (including `r ≥ 1`), there exist `f : Complex.DiskAlgebra` with `‖f‖ = 1`
and `N : ℕ` whose `N`-th partial majorant sum strictly exceeds `1`. -/
theorem bohr_radius_optimal_partial_sum {r : ℝ} (hr3 : 1 / 3 < r) :
    ∃ (f : DiskAlgebra) (N : ℕ), ‖f‖ = 1 ∧ 1 < ∑ n ∈ Finset.range N, ‖taylorCoeff f n‖ * r ^ n := by
  rcases lt_trichotomy r 1 with hr_lt | rfl | hr_gt
  · obtain ⟨f, hf1, hlt⟩ := bohr_radius_optimal hr3 hr_lt
    rw [hf1] at hlt
    have hsum := hasSum_majorant f (r := r) (by rw [abs_of_nonneg (by linarith)]; exact hr_lt)
    obtain ⟨N, hN⟩ := (hsum.tendsto_sum_nat.eventually (lt_mem_nhds hlt)).exists
    exact ⟨f, N, hf1, hN⟩
  · have ha : ‖((1 / 2 : ℝ) : ℂ)‖ < 1 := by norm_num
    refine ⟨blaschkeFactorDA ha, 3, norm_blaschkeFactorDA ha, ?_⟩
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, mul_one, pow_one, one_pow,
      norm_taylorCoeff_blaschkeFactorDA_zero, norm_taylorCoeff_blaschkeFactorDA_succ]
    norm_num
  · have h0 : ‖(0 : ℂ)‖ < 1 := by norm_num
    refine ⟨blaschkeFactorDA h0, 2, norm_blaschkeFactorDA h0, ?_⟩
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, mul_one, pow_one, norm_taylorCoeff_blaschkeFactorDA_zero,
      norm_taylorCoeff_blaschkeFactorDA_succ, norm_zero, zero_pow two_ne_zero, sub_zero,
      one_mul, zero_add]
    exact hr_gt

/-- **Extended-nonnegative sharpness for all `r > 1 / 3`**:
for every `r : ℝ≥0` with `1 / 3 < r`, there exists `f : Complex.DiskAlgebra` with `‖f‖ = 1` and
`1 < ennrealMajorant f r`. -/
theorem bohr_radius_optimal_ennreal {r : ℝ≥0} (hr3 : 1 / 3 < r) :
    ∃ f : DiskAlgebra, ‖f‖ = 1 ∧ 1 < ennrealMajorant f r := by
  have hr3' : (1 / 3 : ℝ) < (r : ℝ) := by exact_mod_cast hr3
  obtain ⟨f, N, hf1, hpart⟩ := bohr_radius_optimal_partial_sum hr3'
  refine ⟨f, hf1, ?_⟩
  have hpart_enn : (1 : ℝ≥0∞) < ∑ n ∈ Finset.range N, (‖taylorCoeff f n‖₊ : ℝ≥0∞) *
      (r : ℝ≥0∞) ^ n := by
    have hsum_eq : (∑ n ∈ Finset.range N, (‖taylorCoeff f n‖₊ : ℝ≥0∞) * (r : ℝ≥0∞) ^ n) =
        ENNReal.ofReal (∑ n ∈ Finset.range N, ‖taylorCoeff f n‖ * (r : ℝ) ^ n) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ mul_nonneg (norm_nonneg _)
        (pow_nonneg r.coe_nonneg n)]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_pow r.coe_nonneg,
        ← coe_nnNorm (taylorCoeff f n), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
    rw [hsum_eq, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hpart
  rw [ennrealMajorant_def]
  exact hpart_enn.trans_le (sum_le_tsum (Finset.range N))

/-- Complete threshold characterization on `0 ≤ r < 1`: Bohr's inequality holds on `A(𝔻)` at
radius `r` if and only if `r ≤ 1 / 3`. -/
theorem bohr_inequality_real_iff_le_one_third {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∀ f : DiskAlgebra, majorant f r ≤ ‖f‖) ↔ r ≤ 1 / 3 := by
  refine ⟨fun h ↦ ?_, fun hr3 f ↦ bohr_inequality f hr0 hr3⟩
  by_contra hr3
  push Not at hr3
  obtain ⟨f, _, hlt⟩ := bohr_radius_optimal hr3 hr1
  exact hlt.not_ge (h f)

/-- Complete threshold characterization across all `r : ℝ≥0` in `ℝ≥0∞`:
`ennrealMajorant f r ≤ ‖f‖₊` holds for every `f : Complex.DiskAlgebra` if and only if
`r ≤ 1 / 3`. -/
theorem bohr_inequality_iff_le_one_third (r : ℝ≥0) :
    (∀ f : DiskAlgebra, ennrealMajorant f r ≤ (‖f‖₊ : ℝ≥0∞)) ↔ r ≤ 1 / 3 := by
  refine ⟨fun h ↦ ?_, fun hr3 f ↦ ennrealMajorant_le_norm f hr3⟩
  by_contra hr3
  push Not at hr3
  obtain ⟨f, hf1, hlt⟩ := bohr_radius_optimal_ennreal hr3
  have hnorm : (‖f‖₊ : ℝ≥0∞) = 1 := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, hf1, ENNReal.ofReal_one]
  have hle := h f
  rw [hnorm] at hle
  exact hlt.not_ge hle

end Optimality

end Papers.arxiv_2201_10251
