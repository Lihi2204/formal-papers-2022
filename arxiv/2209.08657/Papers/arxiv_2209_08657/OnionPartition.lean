module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Owen Shen, "Online Regenerative Learning", arXiv:2209.08657 (v1), https://arxiv.org/abs/2209.08657.
Original paper copyright (c) 2022 Owen Shen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Data.Fintype.Pi

/-!
# Onion and Logarithmic-Grid Partition Geometry

Standalone formalization of the onion / logarithmic-grid partition of `\bar{\Omega}`, cell
discrepancy `\Gamma_{kl}`, exact box-endpoint formula, uniform quadratic lower bound, and
quadratic root bound for Owen Shen, *Online Regenerative Learning* (`arXiv:2209.08657v1`).

## Main declarations
- Dual box & grid: `barOmega`, `self_mem_barOmega`, `norm_sub_le_of_mem_barOmega`,
  `onion_cube_dist_ratio`, `logGridBox`, `logGridCenter`, `logGridRadius`, `card_logGridIndex`,
  `exists_mem_logGridBox_of_mem_barOmega`, `isCompact_logGridBox`, `logGridBox_subset_barOmega`,
  `exists_corner_norm_eq_logGridRadius`, `logGridRadius_le`, `norm_sub_logGridCenter_le_of_mem`,
  `norm_pStar_sub_le_of_mem_logGridBox`.
- Discrepancy & endpoint identity: `secondOrderIntegral`, `intervalIntegral_step_sub_eq`,
  `gammaBox`, `abs_gammaBox_le`, `gammaBox_eq_max_endpoints`,
  `gammaBox_eq_max_endpoints_closedForm`, `measurable_gammaBox_box`,
  `secondOrderIntegral_ge_center_sub_gammaBox_logGridBox`.
- Quadratic & root bounds: `onionGridRatio`, `onionDeltaScale`, `onionGridDepth`,
  `onionGridDepth_le`, `lemma_A9_uniform_quadratic_lower_bound_finset`,
  `lemma_A9_uniform_quadratic_lower_bound`, `lemma_A9_of_onionGridParams`,
  `quadratic_root_le_of_nonpos`, `norm_sub_le_kappa_mul_eps`, `onionGrid_nonvacuous_witness`.

## Source correspondence
- `\label{P 1}`, `\label{A 6}` (L1747–1774): `barOmega`, `onion_cube_dist_ratio`, `logGridBox`,
  `card_logGridIndex`, `exists_mem_logGridBox_of_mem_barOmega`, `logGridRadius_le`.
- `\Gamma_{kl}`, `\label{A 4}`, `\label{A 8}` (2) (L1380–1402, L1782–1792, L1823–1830):
  `secondOrderIntegral`, `gammaBox`, `abs_gammaBox_le`, `gammaBox_eq_max_endpoints`.
- `\label{A 9}`, `\label{Q4}`/`\label{4.8}`, `\label{Q5}` (L537–552, L1458–1464, L1794–1804):
  `lemma_A9_uniform_quadratic_lower_bound`, `lemma_A9_of_onionGridParams`,
  `norm_sub_le_kappa_mul_eps`.

## Formalization notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_08657

open scoped InnerProductSpace

/-! ### Helper lemmas on `EuclideanSpace ℝ (Fin m)` -/

private lemma abs_apply_le_norm_euclidean {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    |x i| ≤ ‖x‖ := le_of_sq_le_sq (by
  rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)) (norm_nonneg x)

private lemma norm_euclidean_le_sqrt_mul_of_abs_le {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} {B : ℝ}
    (hB : 0 ≤ B) (hx : ∀ i, |x i| ≤ B) : ‖x‖ ≤ Real.sqrt m * B := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg m) hB)
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  exact (Finset.sum_le_sum fun i _ ↦ (sq_abs (x i)).symm.trans_le
    (sq_le_sq' (by linarith [abs_nonneg (x i), hx i]) (hx i))).trans_eq (by simp)

private lemma abs_inner_le_sum_abs_mul {m : ℕ} (a x : EuclideanSpace ℝ (Fin m)) :
    |⟪a, x⟫_ℝ| ≤ ∑ i : Fin m, |a i| * |x i| := by
  rw [PiLp.inner_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
    (Finset.sum_congr rfl fun i _ ↦ by simp [abs_mul, mul_comm])

/-! ### Dual box `barOmega` and onion cube distance ratio -/

/-- The closed `ℓ^∞`-box `{p ∈ ℝ^m | ∀ i, |p i - pStar i| ≤ R}`. -/
def barOmega {m : ℕ} (pStar : EuclideanSpace ℝ (Fin m)) (R : ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) := {p | ∀ i, |p i - pStar i| ≤ R}

theorem barOmega_def {m : ℕ} (pStar : EuclideanSpace ℝ (Fin m)) (R : ℝ) :
    barOmega pStar R = {p | ∀ i, |p i - pStar i| ≤ R} := by rfl

@[simp, grind =]
theorem mem_barOmega {m : ℕ} {p pStar : EuclideanSpace ℝ (Fin m)} {R : ℝ} :
    p ∈ barOmega pStar R ↔ ∀ i, |p i - pStar i| ≤ R := by rfl

/-- `pStar` belongs to `barOmega pStar R` whenever `0 ≤ R`. -/
theorem self_mem_barOmega {m : ℕ} {pStar : EuclideanSpace ℝ (Fin m)} {R : ℝ} (hR : 0 ≤ R) :
    pStar ∈ barOmega pStar R := by intro i; simpa [barOmega] using hR

/-- Every point `p ∈ barOmega pStar R` satisfies `‖pStar - p‖ ≤ √m * R`. -/
theorem norm_sub_le_of_mem_barOmega {m : ℕ} {p pStar : EuclideanSpace ℝ (Fin m)} {R : ℝ}
    (hR : 0 ≤ R) (hp : p ∈ barOmega pStar R) : ‖pStar - p‖ ≤ Real.sqrt m * R :=
  norm_euclidean_le_sqrt_mul_of_abs_le hR fun i ↦ by simpa [abs_sub_comm] using hp i

/-- **Onion cube distance ratio**: for any closed axis-aligned cube
`S = {p | ∀ i, |p i - p_c i| ≤ h}` with `h = (1 - q) * q ^ (k - 1) * R / 2` (`0 < q < 1`,
`0 ≤ R`, `1 ≤ k`) disjoint from `{p | ∀ i, |p i - pStar i| < q ^ k * R}`, every `p ∈ S`
satisfies `‖pStar - p‖ ≤ (1 + √m * (1 - q) / q) * ‖pStar - p_c‖` and admits `p_far ∈ S`
with `‖p - p_c‖ ≤ (√m * (1 - q) / q) * ‖pStar - p_far‖`. -/
theorem onion_cube_dist_ratio {m : ℕ} {pStar p_c : EuclideanSpace ℝ (Fin m)}
    {R q h : ℝ} {k : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))}
    (hq0 : 0 < q) (hq1 : q < 1) (hR : 0 ≤ R) (hk : 1 ≤ k)
    (hh : h = (1 - q) * q ^ (k - 1) * R / 2) (hS : S = {p | ∀ i, |p i - p_c i| ≤ h})
    (hOut : Disjoint S {p | ∀ i, |p i - pStar i| < q ^ k * R}) :
    (∀ p ∈ S, ‖pStar - p‖ ≤ (1 + Real.sqrt m * (1 - q) / q) * ‖pStar - p_c‖) ∧
    (∀ p ∈ S, ∃ p_far ∈ S, ‖p - p_c‖ ≤ (Real.sqrt m * (1 - q) / q) * ‖pStar - p_far‖) := by
  have hh_nn : 0 ≤ h := by rw [hh]; positivity
  have hpc_out : ¬ (∀ i, |p_c i - pStar i| < q ^ k * R) :=
    fun hm ↦ Set.disjoint_left.mp hOut (hS ▸ fun i ↦ by simpa using hh_nn) hm
  push Not at hpc_out; obtain ⟨i₀, hi₀⟩ := hpc_out
  have hqk_eq : q ^ k = q * q ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_add, pow_one, mul_comm]
  have hh_le : h ≤ ((1 - q) / q) * ‖pStar - p_c‖ := by
    rw [show h = ((1 - q) / (2 * q)) * (q ^ k * R) by rw [hh, hqk_eq]; field_simp]
    exact (mul_le_mul_of_nonneg_left (hi₀.trans (by
        simpa [abs_sub_comm] using abs_apply_le_norm_euclidean (pStar - p_c) i₀))
      (by positivity)).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (sub_nonneg.mpr hq1.le) hq0 (by linarith)) (norm_nonneg _))
  have h_dc : ∀ p ∈ S, ‖p - p_c‖ ≤ (Real.sqrt m * (1 - q) / q) * ‖pStar - p_c‖ := fun p hp ↦ by
    rw [hS] at hp
    exact (norm_euclidean_le_sqrt_mul_of_abs_le hh_nn hp).trans
      ((mul_le_mul_of_nonneg_left hh_le (Real.sqrt_nonneg m)).trans_eq (by ring))
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · linarith [(show ‖pStar - p‖ ≤ ‖pStar - p_c‖ + ‖p - p_c‖ by
      simpa [sub_sub_sub_cancel_right] using norm_sub_le (pStar - p_c) (p - p_c)), h_dc p hp]
  · let p_far : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 fun i ↦ p_c i + (if pStar i ≤ p_c i then 1 else -1) * h
    have h_norm : ‖pStar - p_c‖ ≤ ‖pStar - p_far‖ := le_of_sq_le_sq (by
      simp only [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply]
      exact Finset.sum_le_sum fun i _ ↦ by
        change (pStar i - p_c i) ^ 2 ≤
          (pStar i - (p_c i + (if pStar i ≤ p_c i then 1 else -1) * h)) ^ 2
        split_ifs <;> nlinarith) (norm_nonneg _)
    exact ⟨p_far, hS ▸ fun i ↦ by
        change |p_c i + (if pStar i ≤ p_c i then 1 else -1) * h - p_c i| ≤ h
        split_ifs <;> simp [abs_of_nonneg hh_nn],
      (h_dc p hp).trans (mul_le_mul_of_nonneg_left h_norm (by positivity))⟩

/-! ### Logarithmic Product Grid Partition -/

/-- Unsigned inner radius of the `j`-th logarithmic shell on `[0, R]`. -/
def logGridInnerRad (R q : ℝ) (N : ℕ) (j : Fin N) : ℝ :=
  if j.val + 1 < N then q ^ (j.val + 1) * R else 0

/-- Unsigned outer radius of the `j`-th logarithmic shell on `[0, R]`. -/
def logGridOuterRad (R q : ℝ) {N : ℕ} (j : Fin N) : ℝ := q ^ j.val * R

/-- Signed coordinate midpoint offset for grid cell `(b, j) : Bool × Fin N`. -/
def logGridCoordCenter (R q : ℝ) (N : ℕ) (bj : Bool × Fin N) : ℝ :=
  (if bj.1 then 1 else -1) * ((logGridInnerRad R q N bj.2 + logGridOuterRad R q bj.2) / 2)

/-- Coordinate half-width of the `j`-th logarithmic shell. -/
def logGridHalfWidth (R q : ℝ) (N : ℕ) (j : Fin N) : ℝ :=
  (logGridOuterRad R q j - logGridInnerRad R q N j) / 2

/-- Closed subinterval of `[-R, R]` indexed by `(b, j) : Bool × Fin N`. -/
def logGridInterval (R q : ℝ) (N : ℕ) (bj : Bool × Fin N) : Set ℝ :=
  Set.Icc (logGridCoordCenter R q N bj - logGridHalfWidth R q N bj.2)
    (logGridCoordCenter R q N bj + logGridHalfWidth R q N bj.2)

/-- Center of the logarithmic product-grid cell `idx` shifted by `pStar`. -/
def logGridCenter {m : ℕ} (pStar : EuclideanSpace ℝ (Fin m)) (R q : ℝ) (N : ℕ)
    (idx : Fin m → Bool × Fin N) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ pStar i + logGridCoordCenter R q N (idx i))

/-- Closed product box in `ℝ^m` indexed by `idx : Fin m → Bool × Fin N`. -/
def logGridBox {m : ℕ} (pStar : EuclideanSpace ℝ (Fin m)) (R q : ℝ) (N : ℕ)
    (idx : Fin m → Bool × Fin N) : Set (EuclideanSpace ℝ (Fin m)) :=
  {p | ∀ i, p i - pStar i ∈ logGridInterval R q N (idx i)}

/-- Exact Euclidean half-diameter `√(∑ i, h_i²)` of `logGridBox pStar R q N idx`. -/
def logGridRadius {m : ℕ} (R q : ℝ) (N : ℕ) (idx : Fin m → Bool × Fin N) : ℝ :=
  Real.sqrt (∑ i : Fin m, logGridHalfWidth R q N (idx i).2 ^ 2)

@[simp]
theorem logGridCenter_apply {m : ℕ} (pStar : EuclideanSpace ℝ (Fin m)) (R q : ℝ) (N : ℕ)
    (idx : Fin m → Bool × Fin N) (i : Fin m) :
    logGridCenter pStar R q N idx i = pStar i + logGridCoordCenter R q N (idx i) := by rfl

@[simp, grind =]
theorem mem_logGridInterval_iff {R q : ℝ} {N : ℕ} {bj : Bool × Fin N} {x : ℝ} :
    x ∈ logGridInterval R q N bj ↔
      |x - logGridCoordCenter R q N bj| ≤ logGridHalfWidth R q N bj.2 := by
  rw [logGridInterval, Set.mem_Icc, abs_sub_le_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

@[simp, grind =]
theorem mem_logGridBox_iff {m : ℕ} {p pStar : EuclideanSpace ℝ (Fin m)} {R q : ℝ} {N : ℕ}
    {idx : Fin m → Bool × Fin N} :
    p ∈ logGridBox pStar R q N idx ↔
      ∀ i, |p i - logGridCenter pStar R q N idx i| ≤ logGridHalfWidth R q N (idx i).2 := by
  simp only [logGridBox, Set.mem_ofPred_eq, mem_logGridInterval_iff, logGridCenter_apply]
  exact forall_congr' fun i ↦ by ring_nf

/-- Total number of cells in the logarithmic product grid is `(2 * N) ^ m`. -/
theorem card_logGridIndex (m N : ℕ) : Fintype.card (Fin m → Bool × Fin N) = (2 * N) ^ m := by simp

theorem logGridInnerRad_nonneg {R q : ℝ} {N : ℕ} (hR : 0 ≤ R) (hq0 : 0 ≤ q) (j : Fin N) :
    0 ≤ logGridInnerRad R q N j := by unfold logGridInnerRad; split_ifs <;> positivity

theorem logGridInnerRad_le_outerRad {R q : ℝ} {N : ℕ}
    (hR : 0 ≤ R) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (j : Fin N) :
    logGridInnerRad R q N j ≤ logGridOuterRad R q j := by
  unfold logGridInnerRad logGridOuterRad; split_ifs
  · rw [pow_succ]; nlinarith [mul_nonneg (pow_nonneg hq0 j.val) hR]
  · positivity

theorem logGridHalfWidth_nonneg {R q : ℝ} {N : ℕ}
    (hR : 0 ≤ R) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (j : Fin N) :
    0 ≤ logGridHalfWidth R q N j := by
  unfold logGridHalfWidth; linarith [logGridInnerRad_le_outerRad hR hq0 hq1 j]

theorem logGridRadius_nonneg {m : ℕ} (R q : ℝ) (N : ℕ) (idx : Fin m → Bool × Fin N) :
    0 ≤ logGridRadius R q N idx := Real.sqrt_nonneg _

private lemma abs_logGridCoordCenter {R q : ℝ} {N : ℕ} (hR : 0 ≤ R) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (bj : Bool × Fin N) :
    |logGridCoordCenter R q N bj| =
      (logGridInnerRad R q N bj.2 + logGridOuterRad R q bj.2) / 2 := by
  unfold logGridCoordCenter; split_ifs <;> simp [abs_of_nonneg (by
    linarith [logGridInnerRad_nonneg hR hq0 bj.2, logGridInnerRad_le_outerRad hR hq0 hq1 bj.2] :
      0 ≤ (logGridInnerRad R q N bj.2 + logGridOuterRad R q bj.2) / 2)]

theorem logGridCenter_mem_logGridBox {m : ℕ} (pStar : EuclideanSpace ℝ (Fin m))
    {R q : ℝ} {N : ℕ} (hR : 0 ≤ R) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (idx : Fin m → Bool × Fin N) :
    logGridCenter pStar R q N idx ∈ logGridBox pStar R q N idx :=
  mem_logGridBox_iff.mpr fun i ↦ by simpa using logGridHalfWidth_nonneg hR hq0 hq1 (idx i).2

theorem logGridBox_nonempty {m : ℕ} (pStar : EuclideanSpace ℝ (Fin m))
    {R q : ℝ} {N : ℕ} (hR : 0 ≤ R) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (idx : Fin m → Bool × Fin N) :
    (logGridBox pStar R q N idx).Nonempty :=
  ⟨logGridCenter pStar R q N idx, logGridCenter_mem_logGridBox pStar hR hq0 hq1 idx⟩

/-- Every `logGridBox` is centrally symmetric around its center `logGridCenter`. -/
theorem two_smul_logGridCenter_sub_mem {m : ℕ} {pStar p : EuclideanSpace ℝ (Fin m)}
    {R q : ℝ} {N : ℕ} {idx : Fin m → Bool × Fin N} (hp : p ∈ logGridBox pStar R q N idx) :
    (2 : ℝ) • logGridCenter pStar R q N idx - p ∈ logGridBox pStar R q N idx :=
  mem_logGridBox_iff.mpr fun i ↦ by
    rw [show ((2 : ℝ) • logGridCenter pStar R q N idx - p) i - logGridCenter pStar R q N idx i =
        -(p i - logGridCenter pStar R q N idx i) by simp [PiLp.sub_apply]; ring, abs_neg]
    exact mem_logGridBox_iff.mp hp i

/-- Every `logGridBox` is compact. -/
theorem isCompact_logGridBox {m : ℕ} (pStar : EuclideanSpace ℝ (Fin m))
    (R q : ℝ) (N : ℕ) (idx : Fin m → Bool × Fin N) : IsCompact (logGridBox pStar R q N idx) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).toHomeomorph
  rw [show logGridBox pStar R q N idx = e ⁻¹' Set.univ.pi fun i ↦
      Set.Icc (logGridCenter pStar R q N idx i - logGridHalfWidth R q N (idx i).2)
        (logGridCenter pStar R q N idx i + logGridHalfWidth R q N (idx i).2) from by
    ext p; simp only [mem_logGridBox_iff, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc,
      show ∀ i, e p i = p i from fun _ ↦ rfl, abs_sub_le_iff]
    exact forall_congr' fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩]
  exact e.isCompact_preimage.mpr (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- Every point of `logGridBox pStar R q N idx` lies in `barOmega pStar R`. -/
theorem logGridBox_subset_barOmega {m : ℕ} {pStar : EuclideanSpace ℝ (Fin m)}
    {R q : ℝ} {N : ℕ} (hR : 0 ≤ R) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (idx : Fin m → Bool × Fin N) :
    logGridBox pStar R q N idx ⊆ barOmega pStar R := fun p hp i ↦ by
  have hp' := mem_logGridInterval_iff.mp (hp i)
  have h_out : logGridOuterRad R q (idx i).2 ≤ R := mul_le_of_le_one_left hR (pow_le_one₀ hq0 hq1)
  have htri := abs_add_le (p i - pStar i - logGridCoordCenter R q N (idx i))
    (logGridCoordCenter R q N (idx i))
  rw [sub_add_cancel, abs_logGridCoordCenter hR hq0 hq1] at htri
  unfold logGridHalfWidth at hp'; linarith

/-- **Exact covering**: for `1 ≤ N`, the `(2 * N) ^ m` boxes `logGridBox pStar R q N idx`
cover `barOmega pStar R`. -/
theorem exists_mem_logGridBox_of_mem_barOmega {m : ℕ} {pStar p : EuclideanSpace ℝ (Fin m)}
    {R q : ℝ} {N : ℕ} (hN : 1 ≤ N) (hp : p ∈ barOmega pStar R) :
    ∃ idx : Fin m → Bool × Fin N, p ∈ logGridBox pStar R q N idx := by
  classical
  have h1d : ∀ i : Fin m, ∃ bj : Bool × Fin N, p i - pStar i ∈ logGridInterval R q N bj := by
    intro i; let x : ℝ := p i - pStar i
    let S : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ |x| ≤ q ^ j.val * R
    have h0 : (⟨0, hN⟩ : Fin N) ∈ S := by simp [S, x, hp i]
    let j : Fin N := S.max' ⟨⟨0, hN⟩, h0⟩
    have hj_le : |x| ≤ logGridOuterRad R q j := (Finset.mem_filter.mp (S.max'_mem ⟨⟨0, hN⟩, h0⟩)).2
    have hj_ge : logGridInnerRad R q N j ≤ |x| := by
      unfold logGridInnerRad; split_ifs with hj1
      · exact le_of_not_ge fun hnot ↦ Nat.not_succ_le_self j.val
          (S.le_max' ⟨j.val + 1, hj1⟩ (by simp [S, hnot]))
      · exact abs_nonneg x
    refine ⟨(decide (0 ≤ x), j), ?_⟩
    rw [mem_logGridInterval_iff, abs_sub_le_iff]
    unfold logGridCoordCenter logGridHalfWidth logGridOuterRad at *
    by_cases hx0 : 0 ≤ x <;> [rw [abs_of_nonneg hx0] at hj_le hj_ge;
      rw [abs_of_neg (lt_of_not_ge hx0)] at hj_le hj_ge] <;>
      simp [hx0] <;> constructor <;> linarith
  exact Classical.axiomOfChoice h1d

/-- Every `p ∈ logGridBox pStar R q N idx` satisfies `‖p - center‖ ≤ logGridRadius`. -/
theorem norm_sub_logGridCenter_le_radius {m : ℕ} {pStar p : EuclideanSpace ℝ (Fin m)}
    {R q : ℝ} {N : ℕ} {idx : Fin m → Bool × Fin N} (hp : p ∈ logGridBox pStar R q N idx) :
    ‖p - logGridCenter pStar R q N idx‖ ≤ logGridRadius R q N idx := by
  rw [mem_logGridBox_iff] at hp
  refine le_of_sq_le_sq ?_ (logGridRadius_nonneg R q N idx)
  rw [EuclideanSpace.real_norm_sq_eq, logGridRadius,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Finset.sum_le_sum fun i _ ↦ (sq_abs (p i - logGridCenter pStar R q N idx i)).symm.trans_le
    (sq_le_sq' (by linarith [abs_nonneg (p i - logGridCenter pStar R q N idx i), hp i]) (hp i))

/-- The radius `logGridRadius R q N idx` is attained at a corner of `logGridBox`. -/
theorem exists_corner_norm_eq_logGridRadius {m : ℕ} (pStar : EuclideanSpace ℝ (Fin m))
    {R q : ℝ} {N : ℕ} (hR : 0 ≤ R) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (idx : Fin m → Bool × Fin N) :
    ∃ p_corner ∈ logGridBox pStar R q N idx,
      ‖p_corner - logGridCenter pStar R q N idx‖ = logGridRadius R q N idx :=
  ⟨WithLp.toLp 2 fun i ↦ logGridCenter pStar R q N idx i + logGridHalfWidth R q N (idx i).2,
    mem_logGridBox_iff.mpr fun i ↦ by
      change |logGridCenter pStar R q N idx i + logGridHalfWidth R q N (idx i).2 -
        logGridCenter pStar R q N idx i| ≤ logGridHalfWidth R q N (idx i).2
      rw [add_sub_cancel_left, abs_of_nonneg (logGridHalfWidth_nonneg hR hq0 hq1 (idx i).2)],
    by simp [EuclideanSpace.norm_eq, logGridRadius]⟩

/-- **Sharp radius bound**:
`logGridRadius R q N idx ≤ ((1 - q) / (1 + q)) * ‖pStar - c‖ + √m * (q ^ (N - 1) * R / 2)`. -/
theorem logGridRadius_le {m : ℕ} (pStar : EuclideanSpace ℝ (Fin m))
    {R q : ℝ} {N : ℕ} (hR : 0 ≤ R) (hq0 : 0 ≤ q) (hq1 : q < 1) (hN : 1 ≤ N)
    (idx : Fin m → Bool × Fin N) :
    logGridRadius R q N idx ≤ ((1 - q) / (1 + q)) * ‖pStar - logGridCenter pStar R q N idx‖ +
      Real.sqrt m * (q ^ (N - 1) * R / 2) := by
  let η : ℝ := (1 - q) / (1 + q)
  have hη : 0 ≤ η := div_nonneg (sub_nonneg.mpr hq1.le) (by linarith)
  have h_coord : ∀ i : Fin m, logGridHalfWidth R q N (idx i).2 ≤
      η * |pStar i - logGridCenter pStar R q N idx i| + q ^ (N - 1) * R / 2 := fun i ↦ by
    rw [logGridCenter_apply, sub_add_cancel_left, abs_neg, abs_logGridCoordCenter hR hq0 hq1.le]
    unfold logGridHalfWidth logGridInnerRad logGridOuterRad; split_ifs with hlt
    · rw [show (q ^ (idx i).2.val * R - q ^ ((idx i).2.val + 1) * R) / 2 =
          η * ((q ^ ((idx i).2.val + 1) * R + q ^ (idx i).2.val * R) / 2) by
        dsimp only [η]; rw [pow_succ]; field_simp [show 1 + q ≠ 0 by linarith]; ring]
      linarith [mul_nonneg (pow_nonneg hq0 (N - 1)) hR]
    · have := (idx i).2.isLt; have hval : (idx i).2.val = N - 1 := by omega
      rw [hval, sub_zero]; linarith [show 0 ≤ η * ((0 + q ^ (N - 1) * R) / 2) by positivity]
  let u : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun i ↦ η * |pStar i - logGridCenter pStar R q N idx i|
  let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun _ ↦ q ^ (N - 1) * R / 2
  have hrad_le : logGridRadius R q N idx ≤ ‖u + v‖ := le_of_sq_le_sq (by
    rw [logGridRadius, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ sq_le_sq' ?_ (h_coord i)
    have : 0 ≤ (u + v) i := add_nonneg (mul_nonneg hη (abs_nonneg _))
      (div_nonneg (mul_nonneg (pow_nonneg hq0 _) hR) zero_le_two)
    linarith [logGridHalfWidth_nonneg hR hq0 hq1.le (idx i).2]) (norm_nonneg _)
  have hu_le : ‖u‖ ≤ η * ‖pStar - logGridCenter pStar R q N idx‖ := le_of_sq_le_sq (by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ by simp [u, mul_pow, sq_abs]))
    (mul_nonneg hη (norm_nonneg _))
  have hv_le : ‖v‖ ≤ Real.sqrt m * (q ^ (N - 1) * R / 2) :=
    norm_euclidean_le_sqrt_mul_of_abs_le (by positivity) fun _ ↦ by
      simp [v, abs_of_nonneg (div_nonneg (mul_nonneg (pow_nonneg hq0 _) hR) zero_le_two)]
  exact hrad_le.trans ((norm_add_le u v).trans (add_le_add hu_le hv_le))

/-- Distance from any point `p ∈ logGridBox` to its center is controlled by `‖pStar - c‖`. -/
theorem norm_sub_logGridCenter_le {m : ℕ} {pStar p : EuclideanSpace ℝ (Fin m)}
    {R q : ℝ} {N : ℕ} (hR : 0 ≤ R) (hq0 : 0 ≤ q) (hq1 : q < 1) (hN : 1 ≤ N)
    {idx : Fin m → Bool × Fin N} (hp : p ∈ logGridBox pStar R q N idx) :
    ‖p - logGridCenter pStar R q N idx‖ ≤
      ((1 - q) / (1 + q)) * ‖pStar - logGridCenter pStar R q N idx‖ +
        Real.sqrt m * (q ^ (N - 1) * R / 2) :=
  (norm_sub_logGridCenter_le_radius hp).trans (logGridRadius_le pStar hR hq0 hq1 hN idx)

/-- Cell center distance to `pStar` bounded above by `(1 / (1 - η)) * (‖pStar - p‖ + δ_inner)`. -/
theorem norm_sub_logGridCenter_le_of_mem {m : ℕ} {pStar p : EuclideanSpace ℝ (Fin m)}
    {R q : ℝ} {N : ℕ} (hR : 0 ≤ R) (hq0 : 0 < q) (hq1 : q < 1) (hN : 1 ≤ N)
    {idx : Fin m → Bool × Fin N} (hp : p ∈ logGridBox pStar R q N idx) :
    ‖pStar - logGridCenter pStar R q N idx‖ ≤ (1 / (1 - (1 - q) / (1 + q))) * ‖pStar - p‖ +
      (1 / (1 - (1 - q) / (1 + q))) * (Real.sqrt m * (q ^ (N - 1) * R / 2)) := by
  have h1m : 0 < 1 - (1 - q) / (1 + q) := by
    rw [show 1 - (1 - q) / (1 + q) = 2 * q / (1 + q) by
      rw [one_sub_div (by linarith)]; ring]; positivity
  rw [← mul_add, one_div]
  exact (le_inv_mul_iff₀ h1m).mpr (by
    linarith [show ‖pStar - logGridCenter pStar R q N idx‖ ≤
        ‖pStar - p‖ + ‖p - logGridCenter pStar R q N idx‖ by
      simpa [sub_add_sub_cancel] using norm_add_le (pStar - p) (p - logGridCenter pStar R q N idx),
      norm_sub_logGridCenter_le hR hq0.le hq1 hN hp])

/-- Distance `‖pStar - p‖` bounded above by `(1 + η) * ‖pStar - c‖ + δ_inner` on `logGridBox`. -/
theorem norm_pStar_sub_le_of_mem_logGridBox {m : ℕ} {pStar p : EuclideanSpace ℝ (Fin m)}
    {R q : ℝ} {N : ℕ} (hR : 0 ≤ R) (hq0 : 0 ≤ q) (hq1 : q < 1) (hN : 1 ≤ N)
    {idx : Fin m → Bool × Fin N} (hp : p ∈ logGridBox pStar R q N idx) :
    ‖pStar - p‖ ≤ (1 + (1 - q) / (1 + q)) * ‖pStar - logGridCenter pStar R q N idx‖ +
      Real.sqrt m * (q ^ (N - 1) * R / 2) := by
  linarith [show ‖pStar - p‖ ≤
      ‖pStar - logGridCenter pStar R q N idx‖ + ‖p - logGridCenter pStar R q N idx‖ by
    simpa [sub_sub_sub_cancel_right] using
      norm_sub_le (pStar - logGridCenter pStar R q N idx) (p - logGridCenter pStar R q N idx),
    norm_sub_logGridCenter_le hR hq0 hq1 hN hp]

/-! ### Second-order integral, `gammaBox`, and exact box-endpoint identity -/

/-- The second-order integral discrepancy
`∫ v in ⟪a, p⟫_ℝ..⟪a, pStar⟫_ℝ, (I(r > v) - I(r > ⟪a, pStar⟫_ℝ)) dv`. -/
def secondOrderIntegral {m : ℕ} (a p pStar : EuclideanSpace ℝ (Fin m)) (r : ℝ) : ℝ :=
  ∫ v in ⟪a, p⟫_ℝ..⟪a, pStar⟫_ℝ,
    ((if v < r then (1 : ℝ) else 0) - (if ⟪a, pStar⟫_ℝ < r then (1 : ℝ) else 0))

theorem secondOrderIntegral_def {m : ℕ} (a p pStar : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    secondOrderIntegral a p pStar r =
      ∫ v in ⟪a, p⟫_ℝ..⟪a, pStar⟫_ℝ,
        ((if v < r then (1 : ℝ) else 0) - (if ⟪a, pStar⟫_ℝ < r then (1 : ℝ) else 0)) := by rfl

private lemma antitone_indicator_lt (r : ℝ) :
    Antitone (fun v : ℝ ↦ if v < r then (1 : ℝ) else 0) := fun _ _ hv ↦ by
  dsimp only; split_ifs <;> first | exact le_rfl | exact zero_le_one | linarith

private lemma intervalIntegrable_step_sub (s r a b : ℝ) :
    IntervalIntegrable
      (fun v : ℝ ↦ (if v < r then (1 : ℝ) else 0) - (if s < r then (1 : ℝ) else 0))
      MeasureTheory.volume a b :=
  Antitone.intervalIntegrable fun _ _ hv ↦ sub_le_sub_right (antitone_indicator_lt r hv) _

private lemma intervalIntegral_indicator_lt (a b r : ℝ) :
    ∫ v in a..b, (if v < r then (1 : ℝ) else 0) = min b r - min a r := by
  have hle : ∀ x y, x ≤ y → ∫ v in x..y, (if v < r then (1 : ℝ) else 0) = min y r - min x r := by
    intro x y hxy; rcases le_or_gt r x with hrx | hxr
    · rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ ↦ (0 : ℝ)) hxy fun _ hv ↦
          by simp [not_lt.mpr (hrx.trans hv.1.le)],
        intervalIntegral.integral_zero, min_eq_right hrx, min_eq_right (hrx.trans hxy), sub_self]
    · rcases le_or_gt y r with hyr | hry
      · rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ ↦ (1 : ℝ)) hxy fun _ hv ↦
            by simp [lt_of_lt_of_le hv.2 hyr], intervalIntegral.integral_const,
          smul_eq_mul, mul_one, min_eq_left hxr.le, min_eq_left hyr]
      · have h1 : ∫ v in x..r, (if v < r then (1 : ℝ) else 0) = r - x := by
          rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ ↦ (1 : ℝ)) hxr.le
              fun _ hv ↦ by simp [hv.2], intervalIntegral.integral_const, smul_eq_mul, mul_one]
        have h2 : ∫ v in r..y, (if v < r then (1 : ℝ) else 0) = 0 := by
          rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ ↦ (0 : ℝ)) hry.le
              fun _ hv ↦ by simp [not_lt.mpr hv.1.le], intervalIntegral.integral_zero]
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (antitone_indicator_lt r).intervalIntegrable (antitone_indicator_lt r).intervalIntegrable,
          h1, h2, add_zero, min_eq_right hry.le, min_eq_left hxr.le]
  rcases le_total a b with hab | hba
  · exact hle a b hab
  · rw [intervalIntegral.integral_symm b a, hle b a hba, neg_sub]

/-- Closed-form evaluation of the second-order step integral on any interval `t..c`. -/
theorem intervalIntegral_step_sub_eq (t c s r : ℝ) :
    ∫ v in t..c, ((if v < r then (1 : ℝ) else 0) - (if s < r then (1 : ℝ) else 0)) =
      (min c r - min t r) - (c - t) * (if s < r then (1 : ℝ) else 0) := by
  rw [intervalIntegral.integral_sub (antitone_indicator_lt r).intervalIntegrable
      intervalIntegrable_const,
    intervalIntegral_indicator_lt, intervalIntegral.integral_const, smul_eq_mul]

/-- Cell oscillation functional
`Γ_S(p_c, p^*, a, r) = sup_{p ∈ S} ∫_{⟪a,p⟫}^{⟪a,p_c⟫} (I(r>v) - I(r>⟪a,p^*⟫)) dv`. -/
def gammaBox {m : ℕ} (S : Set (EuclideanSpace ℝ (Fin m)))
    (p_c pStar a : EuclideanSpace ℝ (Fin m)) (r : ℝ) : ℝ :=
  sSup ((fun p ↦ ∫ v in ⟪a, p⟫_ℝ..⟪a, p_c⟫_ℝ,
    ((if v < r then (1 : ℝ) else 0) - (if ⟪a, pStar⟫_ℝ < r then (1 : ℝ) else 0))) '' S)

theorem gammaBox_def {m : ℕ} (S : Set (EuclideanSpace ℝ (Fin m)))
    (p_c pStar a : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    gammaBox S p_c pStar a r =
      sSup ((fun p ↦ ∫ v in ⟪a, p⟫_ℝ..⟪a, p_c⟫_ℝ,
        ((if v < r then (1 : ℝ) else 0) - (if ⟪a, pStar⟫_ℝ < r then (1 : ℝ) else 0))) '' S) := by
  rfl

private lemma abs_integral_step_sub_le {m : ℕ} (p p_c pStar a : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    |∫ v in ⟪a, p⟫_ℝ..⟪a, p_c⟫_ℝ,
      ((if v < r then (1 : ℝ) else 0) - (if ⟪a, pStar⟫_ℝ < r then (1 : ℝ) else 0))| ≤
      ‖a‖ * ‖p - p_c‖ := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := ⟪a, p⟫_ℝ) (b := ⟪a, p_c⟫_ℝ)
    (C := 1) (f := fun v ↦ (if v < r then (1 : ℝ) else 0) -
      (if ⟪a, pStar⟫_ℝ < r then (1 : ℝ) else 0))
    fun _ _ ↦ by rw [Real.norm_eq_abs]; split_ifs <;> norm_num
  rw [Real.norm_eq_abs, one_mul, ← inner_sub_right] at h1
  exact h1.trans ((abs_real_inner_le_norm a (p_c - p)).trans_eq (by rw [norm_sub_rev]))

private lemma bddAbove_gammaBox_of_bounded {m : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))}
    {p_c pStar a : EuclideanSpace ℝ (Fin m)} {r ρ : ℝ} (hρ : ∀ p ∈ S, ‖p - p_c‖ ≤ ρ) :
    BddAbove ((fun p ↦ ∫ v in ⟪a, p⟫_ℝ..⟪a, p_c⟫_ℝ,
      ((if v < r then (1 : ℝ) else 0) - (if ⟪a, pStar⟫_ℝ < r then (1 : ℝ) else 0))) '' S) :=
  ⟨‖a‖ * ρ, fun _ ⟨p, hp, h⟩ ↦ h ▸ (le_abs_self _).trans
    ((abs_integral_step_sub_le p p_c pStar a r).trans
      (mul_le_mul_of_nonneg_left (hρ p hp) (norm_nonneg a)))⟩

/-- `gammaBox` is nonnegative whenever `p_c ∈ S` and `S` is bounded. -/
theorem gammaBox_nonneg_of_bounded {m : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))}
    {p_c pStar a : EuclideanSpace ℝ (Fin m)} {r ρ : ℝ}
    (hp_c : p_c ∈ S) (hρ : ∀ p ∈ S, ‖p - p_c‖ ≤ ρ) : 0 ≤ gammaBox S p_c pStar a r :=
  le_csSup (bddAbove_gammaBox_of_bounded hρ) ⟨p_c, hp_c, by simp⟩

/-- **Cell oscillation bound**: if `p_c ∈ S`, `∀ p ∈ S, ‖p - p_c‖ ≤ ρ`, and `‖a‖ ≤ abar`,
then `|gammaBox S p_c pStar a r| ≤ abar * ρ`. -/
theorem abs_gammaBox_le {m : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))}
    {p_c pStar a : EuclideanSpace ℝ (Fin m)} {r ρ abar : ℝ}
    (hp_c : p_c ∈ S) (hρ : ∀ p ∈ S, ‖p - p_c‖ ≤ ρ) (ha : ‖a‖ ≤ abar) :
    |gammaBox S p_c pStar a r| ≤ abar * ρ := by
  rw [abs_of_nonneg (gammaBox_nonneg_of_bounded hp_c hρ)]
  refine csSup_le ⟨0, p_c, hp_c, by simp⟩ fun _ ⟨p, hp, h⟩ ↦ h ▸ (le_abs_self _).trans
    ((abs_integral_step_sub_le p p_c pStar a r).trans
      (mul_le_mul ha (hρ p hp) (norm_nonneg _) (le_trans (norm_nonneg a) ha)))

/-- Specialization of `gammaBox_nonneg_of_bounded` to `logGridBox`. -/
theorem gammaBox_logGridBox_nonneg {m : ℕ} {pStar a : EuclideanSpace ℝ (Fin m)}
    {R q r : ℝ} {N : ℕ} (hR : 0 ≤ R) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (idx : Fin m → Bool × Fin N) :
    0 ≤ gammaBox (logGridBox pStar R q N idx) (logGridCenter pStar R q N idx) pStar a r :=
  gammaBox_nonneg_of_bounded (logGridCenter_mem_logGridBox pStar hR hq0 hq1 idx)
    fun _ hp ↦ norm_sub_logGridCenter_le_radius hp

/-- Specialization of `abs_gammaBox_le` to `logGridBox`. -/
theorem abs_gammaBox_logGridBox_le {m : ℕ} {pStar a : EuclideanSpace ℝ (Fin m)}
    {R q r abar : ℝ} {N : ℕ} (hR : 0 ≤ R) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (idx : Fin m → Bool × Fin N) (ha : ‖a‖ ≤ abar) :
    |gammaBox (logGridBox pStar R q N idx)
      (logGridCenter pStar R q N idx) pStar a r| ≤ abar * logGridRadius R q N idx :=
  abs_gammaBox_le (logGridCenter_mem_logGridBox pStar hR hq0 hq1 idx)
    (fun _ hp ↦ norm_sub_logGridCenter_le_radius hp) ha

/-- Closed-form algebraic expression for `gammaBox` on any axis-aligned closed box. -/
theorem gammaBox_eq_max_endpoints_closedForm {m : ℕ} {p_c pStar a : EuclideanSpace ℝ (Fin m)}
    {r : ℝ} {h : Fin m → ℝ} {S : Set (EuclideanSpace ℝ (Fin m))}
    (hh : ∀ i, 0 ≤ h i) (hS : S = {p | ∀ i, |p i - p_c i| ≤ h i}) :
    gammaBox S p_c pStar a r =
      max
        ((min ⟪a, p_c⟫_ℝ r - min (⟪a, p_c⟫_ℝ - ∑ i : Fin m, |a i| * h i) r) -
          (∑ i : Fin m, |a i| * h i) * (if ⟪a, pStar⟫_ℝ < r then (1 : ℝ) else 0))
        ((min ⟪a, p_c⟫_ℝ r - min (⟪a, p_c⟫_ℝ + ∑ i : Fin m, |a i| * h i) r) +
          (∑ i : Fin m, |a i| * h i) * (if ⟪a, pStar⟫_ℝ < r then (1 : ℝ) else 0)) := by
  let w : ℝ := ∑ i : Fin m, |a i| * h i
  let I_s : ℝ := if ⟪a, pStar⟫_ℝ < r then 1 else 0
  let φ : ℝ → ℝ := fun t ↦ (min ⟪a, p_c⟫_ℝ r - min t r) - (⟪a, p_c⟫_ℝ - t) * I_s
  have h_endpt : ∀ sgn : ℝ, |sgn| = 1 → ∃ q ∈ S, ⟪a, q⟫_ℝ = ⟪a, p_c⟫_ℝ + sgn * w := fun sgn hs ↦
    ⟨WithLp.toLp 2 fun i ↦ p_c i + sgn * (if 0 ≤ a i then 1 else -1) * h i,
      hS ▸ fun i ↦ by
        change |p_c i + sgn * (if 0 ≤ a i then 1 else -1) * h i - p_c i| ≤ h i
        rw [add_sub_cancel_left, abs_mul, abs_mul, hs, one_mul]
        split_ifs <;> simp [abs_of_nonneg (hh i)],
      by simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
         rw [Finset.sum_congr rfl fun i _ ↦ (by split_ifs with hi <;>
             [rw [abs_of_nonneg hi]; rw [abs_of_neg (lt_of_not_ge hi)]] <;> ring :
             (p_c i + sgn * (if 0 ≤ a i then 1 else -1) * h i) * a i =
               p_c i * a i + sgn * (|a i| * h i)), Finset.sum_add_distrib, ← Finset.mul_sum]⟩
  obtain ⟨p_L, hp_L_mem, hinner_L⟩ := h_endpt (-1) (by norm_num)
  obtain ⟨p_U, hp_U_mem, hinner_U⟩ := h_endpt 1 (by norm_num)
  have hbdd := bddAbove_gammaBox_of_bounded (S := S) (a := a) (r := r) (pStar := pStar)
    (ρ := Real.sqrt m * ∑ i : Fin m, h i) fun p hp ↦
      norm_euclidean_le_sqrt_mul_of_abs_le (Finset.sum_nonneg fun i _ ↦ hh i) fun i ↦
        ((hS ▸ hp) i).trans (Finset.single_le_sum (fun j _ ↦ hh j) (Finset.mem_univ i))
  refine le_antisymm ?_ (max_le
    ((show (min ⟪a, p_c⟫_ℝ r - min (⟪a, p_c⟫_ℝ - w) r) - w * I_s = φ ⟪a, p_L⟫_ℝ by
        dsimp only [φ]; rw [hinner_L]; ring_nf) ▸
      le_csSup hbdd ⟨p_L, hp_L_mem, intervalIntegral_step_sub_eq _ _ _ _⟩)
    ((show (min ⟪a, p_c⟫_ℝ r - min (⟪a, p_c⟫_ℝ + w) r) + w * I_s = φ ⟪a, p_U⟫_ℝ by
        dsimp only [φ]; rw [hinner_U]; ring_nf) ▸
      le_csSup hbdd ⟨p_U, hp_U_mem, intervalIntegral_step_sub_eq _ _ _ _⟩))
  refine csSup_le ⟨0, p_c, hS ▸ fun i ↦ by simpa using hh i, by simp⟩ fun _ ⟨p, hp, hEq⟩ ↦ ?_
  dsimp only at hEq; rw [← hEq, intervalIntegral_step_sub_eq]
  have hdist : |⟪a, p⟫_ℝ - ⟪a, p_c⟫_ℝ| ≤ w := by
    rw [← inner_sub_right]
    exact (abs_inner_le_sum_abs_mul a _).trans
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ((hS ▸ hp) i) (abs_nonneg _))
  have hL : ⟪a, p_c⟫_ℝ - w ≤ ⟪a, p⟫_ℝ := by linarith [(abs_le.mp hdist).1]
  have hU : ⟪a, p⟫_ℝ ≤ ⟪a, p_c⟫_ℝ + w := by linarith [(abs_le.mp hdist).2]
  by_cases hs : ⟪a, pStar⟫_ℝ < r <;> simp only [hs, ↓reduceIte, mul_one, mul_zero, sub_zero]
  · exact le_trans (by simp only [min_def]; split_ifs <;> linarith) (le_max_right _ _)
  · exact le_trans (by linarith [min_le_min_right r hL]) (le_max_left _ _)

/-- **Exact endpoint identity on boxes**: on any axis-aligned closed box
`S = {p | ∀ i, |p i - p_c i| ≤ h i}` (`∀ i, 0 ≤ h i`), `gammaBox` equals the maximum of the
discrepancy integral at `L = ⟪a, p_c⟫ - ∑ i, |a i| * h i` and `U = ⟪a, p_c⟫ + ∑ i, |a i| * h i`. -/
theorem gammaBox_eq_max_endpoints {m : ℕ} {p_c pStar a : EuclideanSpace ℝ (Fin m)}
    {r : ℝ} {h : Fin m → ℝ} {S : Set (EuclideanSpace ℝ (Fin m))}
    (hh : ∀ i, 0 ≤ h i) (hS : S = {p | ∀ i, |p i - p_c i| ≤ h i}) :
    gammaBox S p_c pStar a r =
      max
        (∫ v in (⟪a, p_c⟫_ℝ - ∑ i : Fin m, |a i| * h i)..⟪a, p_c⟫_ℝ,
          ((if v < r then (1 : ℝ) else 0) - (if ⟪a, pStar⟫_ℝ < r then (1 : ℝ) else 0)))
        (∫ v in (⟪a, p_c⟫_ℝ + ∑ i : Fin m, |a i| * h i)..⟪a, p_c⟫_ℝ,
          ((if v < r then (1 : ℝ) else 0) - (if ⟪a, pStar⟫_ℝ < r then (1 : ℝ) else 0))) := by
  rw [gammaBox_eq_max_endpoints_closedForm hh hS, intervalIntegral_step_sub_eq,
    intervalIntegral_step_sub_eq]; ring_nf

/-- Endpoint representation of `gammaBox` specialized to `logGridBox`. -/
theorem gammaBox_logGridBox_eq_max_endpoints {m : ℕ} {pStar a : EuclideanSpace ℝ (Fin m)}
    {R q r : ℝ} {N : ℕ} (hR : 0 ≤ R) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (idx : Fin m → Bool × Fin N) :
    gammaBox (logGridBox pStar R q N idx) (logGridCenter pStar R q N idx) pStar a r =
      max
        (∫ v in (⟪a, logGridCenter pStar R q N idx⟫_ℝ -
            ∑ i : Fin m, |a i| * logGridHalfWidth R q N (idx i).2)..
            ⟪a, logGridCenter pStar R q N idx⟫_ℝ,
          ((if v < r then (1 : ℝ) else 0) - (if ⟪a, pStar⟫_ℝ < r then (1 : ℝ) else 0)))
        (∫ v in (⟪a, logGridCenter pStar R q N idx⟫_ℝ +
            ∑ i : Fin m, |a i| * logGridHalfWidth R q N (idx i).2)..
            ⟪a, logGridCenter pStar R q N idx⟫_ℝ,
          ((if v < r then (1 : ℝ) else 0) - (if ⟪a, pStar⟫_ℝ < r then (1 : ℝ) else 0))) :=
  gammaBox_eq_max_endpoints (fun i ↦ logGridHalfWidth_nonneg hR hq0 hq1 (idx i).2) (by ext p; simp)

/-- Measurability of `ω ↦ gammaBox S p_c pStar (a ω) (r ω)` on any axis-aligned closed box `S`. -/
theorem measurable_gammaBox_box {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {p_c pStar : EuclideanSpace ℝ (Fin m)} {h : Fin m → ℝ} {S : Set (EuclideanSpace ℝ (Fin m))}
    (hh : ∀ i, 0 ≤ h i) (hS : S = {p | ∀ i, |p i - p_c i| ≤ h i})
    {a : Ω → EuclideanSpace ℝ (Fin m)} {r : Ω → ℝ} (ha : Measurable a) (hr : Measurable r) :
    Measurable (fun ω ↦ gammaBox S p_c pStar (a ω) (r ω)) := by
  simp_rw [gammaBox_eq_max_endpoints_closedForm hh hS]
  have hinner : ∀ z : EuclideanSpace ℝ (Fin m), Measurable (fun ω ↦ ⟪a ω, z⟫_ℝ) := fun z ↦
    (show (fun ω ↦ ⟪a ω, z⟫_ℝ) = fun ω ↦ (innerSL ℝ z) (a ω) from
      funext fun _ ↦ real_inner_comm _ _) ▸ (innerSL ℝ z).continuous.measurable.comp ha
  have hw : Measurable (fun ω ↦ ∑ i : Fin m, |a ω i| * h i) := Finset.measurable_sum _ fun i _ ↦
    (continuous_abs.measurable.comp ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).measurable.comp
      ha)).mul_const (h i)
  have hind : Measurable (fun ω ↦ if ⟪a ω, pStar⟫_ℝ < r ω then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt (hinner pStar) hr) measurable_const measurable_const
  exact (((hinner p_c |>.min hr).sub ((hinner p_c |>.sub hw).min hr)).sub (hw.mul hind)).max
    (((hinner p_c |>.min hr).sub ((hinner p_c |>.add hw).min hr)).add (hw.mul hind))

/-- Measurability of `ω ↦ gammaBox (logGridBox pStar R q N idx) ...`. -/
theorem measurable_gammaBox_logGridBox {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {pStar : EuclideanSpace ℝ (Fin m)} {R q : ℝ} {N : ℕ}
    (hR : 0 ≤ R) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (idx : Fin m → Bool × Fin N)
    {a : Ω → EuclideanSpace ℝ (Fin m)} {r : Ω → ℝ} (ha : Measurable a) (hr : Measurable r) :
    Measurable (fun ω ↦ gammaBox (logGridBox pStar R q N idx)
      (logGridCenter pStar R q N idx) pStar (a ω) (r ω)) :=
  measurable_gammaBox_box (fun i ↦ logGridHalfWidth_nonneg hR hq0 hq1 (idx i).2)
    (by ext p; simp) ha hr

/-- **Splitting inequality**: on any centrally symmetric bounded set `S` around `p_c`,
`secondOrderIntegral a p pStar r ≥ secondOrderIntegral a p_c pStar r - gammaBox S p_c pStar a r`. -/
theorem secondOrderIntegral_ge_center_sub_gammaBox {m : ℕ}
    {p p_c pStar a : EuclideanSpace ℝ (Fin m)} {r : ℝ} {S : Set (EuclideanSpace ℝ (Fin m))}
    (hp : p ∈ S) (hsym : ∀ q ∈ S, (2 : ℝ) • p_c - q ∈ S)
    (hbdd : BddAbove ((fun q ↦ ∫ v in ⟪a, q⟫_ℝ..⟪a, p_c⟫_ℝ,
      ((if v < r then (1 : ℝ) else 0) - (if ⟪a, pStar⟫_ℝ < r then (1 : ℝ) else 0))) '' S)) :
    secondOrderIntegral a p_c pStar r - gammaBox S p_c pStar a r ≤
      secondOrderIntegral a p pStar r := by
  have hle : ∫ v in ⟪a, (2 : ℝ) • p_c - p⟫_ℝ..⟪a, p_c⟫_ℝ,
      ((if v < r then (1 : ℝ) else 0) - (if ⟪a, pStar⟫_ℝ < r then (1 : ℝ) else 0)) ≤
      gammaBox S p_c pStar a r := le_csSup hbdd ⟨(2 : ℝ) • p_c - p, hsym p hp, rfl⟩
  simp only [secondOrderIntegral_def, intervalIntegral_step_sub_eq,
    show ⟪a, (2 : ℝ) • p_c - p⟫_ℝ = 2 * ⟪a, p_c⟫_ℝ - ⟪a, p⟫_ℝ by
      rw [inner_sub_right, inner_smul_right]] at hle ⊢
  rcases le_total ⟪a, p_c⟫_ℝ r with hcr | hrc
  · rw [min_eq_left hcr] at hle ⊢
    linarith [min_le_left ⟪a, p⟫_ℝ r, min_le_left (2 * ⟪a, p_c⟫_ℝ - ⟪a, p⟫_ℝ) r]
  · rw [min_eq_right hrc] at hle ⊢
    linarith [min_le_right ⟪a, p⟫_ℝ r, min_le_right (2 * ⟪a, p_c⟫_ℝ - ⟪a, p⟫_ℝ) r]

/-- Splitting inequality specialized to any closed axis-aligned box. -/
theorem secondOrderIntegral_ge_center_sub_gammaBox_box {m : ℕ}
    {p p_c pStar a : EuclideanSpace ℝ (Fin m)} {r : ℝ} {h : Fin m → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin m))}
    (hh : ∀ i, 0 ≤ h i) (hS : S = {q | ∀ i, |q i - p_c i| ≤ h i}) (hp : p ∈ S) :
    secondOrderIntegral a p_c pStar r - gammaBox S p_c pStar a r ≤
      secondOrderIntegral a p pStar r :=
  secondOrderIntegral_ge_center_sub_gammaBox hp
    (fun q hq ↦ hS ▸ fun i ↦ by
      rw [show ((2 : ℝ) • p_c - q) i - p_c i = -(q i - p_c i) by simp [PiLp.sub_apply]; ring,
        abs_neg]
      exact (hS ▸ hq) i)
    (bddAbove_gammaBox_of_bounded (ρ := Real.sqrt m * ∑ i : Fin m, h i) fun q hq ↦
      norm_euclidean_le_sqrt_mul_of_abs_le (Finset.sum_nonneg fun i _ ↦ hh i) fun i ↦
        ((hS ▸ hq) i).trans (Finset.single_le_sum (fun j _ ↦ hh j) (Finset.mem_univ i)))

/-- Splitting inequality specialized to `logGridBox`. -/
theorem secondOrderIntegral_ge_center_sub_gammaBox_logGridBox {m : ℕ}
    {pStar p a : EuclideanSpace ℝ (Fin m)} {R q r : ℝ} {N : ℕ}
    (idx : Fin m → Bool × Fin N) (hp : p ∈ logGridBox pStar R q N idx) :
    secondOrderIntegral a (logGridCenter pStar R q N idx) pStar r -
        gammaBox (logGridBox pStar R q N idx) (logGridCenter pStar R q N idx) pStar a r ≤
      secondOrderIntegral a p pStar r :=
  secondOrderIntegral_ge_center_sub_gammaBox hp
    (fun _ hq ↦ two_smul_logGridCenter_sub_mem hq)
    (bddAbove_gammaBox_of_bounded fun _ hq ↦ norm_sub_logGridCenter_le_radius hq)

/-! ### Uniform Quadratic Lower Bound and Quadratic Root Bound -/

/-- Explicit logarithmic-grid contraction ratio `q ∈ [3/5, 1)` ensuring
`η = (1 - q) / (1 + q) ≤ min (1 / 4) (λ_dens * λ_min / (64 * μ_dens * a_bar ^ 2))`. -/
def onionGridRatio (lambdaDens lambdaMin muDens abar : ℝ) : ℝ :=
  max (3 / 5) (1 - lambdaDens * lambdaMin / (64 * muDens * abar ^ 2 + lambdaDens * lambdaMin))

theorem onionGridRatio_ge {lambdaDens lambdaMin muDens abar : ℝ} :
    3 / 5 ≤ onionGridRatio lambdaDens lambdaMin muDens abar := le_max_left _ _

theorem onionGridRatio_lt_one {lambdaDens lambdaMin muDens abar : ℝ}
    (hl : 0 < lambdaDens) (hlmin : 0 < lambdaMin) (hmu : 0 ≤ muDens) :
    onionGridRatio lambdaDens lambdaMin muDens abar < 1 :=
  max_lt (by norm_num) (by
    have hden : 0 < 64 * muDens * abar ^ 2 + lambdaDens * lambdaMin := by positivity
    linarith [div_pos (mul_pos hl hlmin) hden])

theorem onionGridRatio_eta_le {lambdaDens lambdaMin muDens abar : ℝ}
    (hl : 0 < lambdaDens) (hlmin : 0 < lambdaMin) (hmu : 0 ≤ muDens) :
    let q := onionGridRatio lambdaDens lambdaMin muDens abar
    (1 - q) / (1 + q) ≤ 1 / 4 ∧
      64 * muDens * abar ^ 2 * ((1 - q) / (1 + q)) ≤ lambdaDens * lambdaMin := by
  intro q
  have hq35 : (3 : ℝ) / 5 ≤ q := onionGridRatio_ge
  have hq_le : q ≤ 1 := (onionGridRatio_lt_one hl hlmin hmu).le
  have hden : 0 < 64 * muDens * abar ^ 2 + lambdaDens * lambdaMin := by positivity
  have hq_ge : 1 - lambdaDens * lambdaMin /
      (64 * muDens * abar ^ 2 + lambdaDens * lambdaMin) ≤ q := le_max_right _ _
  refine ⟨(div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith), ?_⟩
  exact (mul_le_mul (by linarith [mul_pos hl hlmin])
    (div_le_self (sub_nonneg.mpr hq_le) (by linarith))
    (div_nonneg (sub_nonneg.mpr hq_le) (by linarith)) hden.le).trans
    ((mul_le_mul_of_nonneg_left (by linarith) hden.le).trans_eq (mul_div_cancel₀ _ hden.ne'))

/-- Explicit tolerance scale `K_δ` such that `K_δ * δ_inner ≤ ε` ensures both `δ` error bounds
in the uniform quadratic lower bound. -/
def onionDeltaScale (lambdaDens lambdaMin muDens abar : ℝ) : ℝ :=
  8 * abar + 1 + lambdaDens * lambdaMin / 8 +
    9 * muDens ^ 2 * abar ^ 4 / (lambdaDens * lambdaMin) + muDens * abar ^ 2

theorem onionDeltaScale_pos {lambdaDens lambdaMin muDens abar : ℝ}
    (hl : 0 < lambdaDens) (hlmin : 0 < lambdaMin) (hmu : 0 ≤ muDens) (habar : 0 ≤ abar) :
    0 < onionDeltaScale lambdaDens lambdaMin muDens abar := by unfold onionDeltaScale; positivity

/-- Logarithmic grid depth `N ≥ 1` achieving `scale * √m * (q ^ (N - 1) * R / 2) ≤ eps`. -/
def onionGridDepth (R q eps scale : ℝ) (m : ℕ) : ℕ :=
  Nat.ceil (Real.log (2 * eps / (scale * Real.sqrt m * R)) / Real.log q) + 1

theorem one_le_onionGridDepth (R q eps scale : ℝ) (m : ℕ) :
    1 ≤ onionGridDepth R q eps scale m := Nat.le_add_left 1 _

theorem onionDeltaScale_mul_delta_le {lambdaDens lambdaMin muDens abar R eps : ℝ} {m : ℕ}
    (hl : 0 < lambdaDens) (hlmin : 0 < lambdaMin) (hmu : 0 ≤ muDens) (habar : 0 ≤ abar)
    (hR : 0 ≤ R) (heps : 0 < eps) :
    let q := onionGridRatio lambdaDens lambdaMin muDens abar
    let scale := onionDeltaScale lambdaDens lambdaMin muDens abar
    let N := onionGridDepth R q eps scale m
    let δ := Real.sqrt m * (q ^ (N - 1) * R / 2)
    8 * abar * δ ≤ eps ∧
      (lambdaDens * lambdaMin / 8 + 9 * muDens ^ 2 * abar ^ 4 / (lambdaDens * lambdaMin) +
        muDens * abar ^ 2) * δ ^ 2 ≤ eps ^ 2 / 2 := by
  intro q scale N δ
  have hq0 : 0 < q := by linarith [@onionGridRatio_ge lambdaDens lambdaMin muDens abar]
  have hq1 : q < 1 := onionGridRatio_lt_one hl hlmin hmu
  have hscale_pos : 0 < scale := onionDeltaScale_pos hl hlmin hmu habar
  have hδ_nn : 0 ≤ δ := by positivity
  have hKδ : scale * δ ≤ eps := by
    by_cases hmR : Real.sqrt m * R = 0
    · rw [show δ = (Real.sqrt m * R) * (q ^ (N - 1) / 2) by dsimp only [δ]; ring, hmR]
      simpa using heps.le
    · have hmR_pos : 0 < Real.sqrt m * R :=
        lt_of_le_of_ne (mul_nonneg (Real.sqrt_nonneg m) hR) (Ne.symm hmR)
      let target : ℝ := 2 * eps / (scale * Real.sqrt m * R)
      have hlogq_neg : Real.log q < 0 := Real.log_neg hq0 hq1
      have hmul_log : ((N - 1 : ℕ) : ℝ) * Real.log q ≤ Real.log target := by
        have h := mul_le_mul_of_nonpos_right
          ((Nat.add_sub_cancel _ 1 : N - 1 = _) ▸ Nat.le_ceil _) hlogq_neg.le
        rwa [div_mul_cancel₀ _ hlogq_neg.ne] at h
      have hpow : q ^ (N - 1) ≤ target := by
        rw [← Real.rpow_natCast q (N - 1), Real.rpow_def_of_pos hq0, mul_comm (Real.log q)]
        exact (Real.exp_le_exp.mpr hmul_log).trans_eq (Real.exp_log
          (div_pos (by linarith) (by rw [mul_assoc]; exact mul_pos hscale_pos hmR_pos)))
      exact (le_div_iff₀' hscale_pos).mp ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpow hR) (by norm_num)) (Real.sqrt_nonneg m)).trans_eq (by
          dsimp only [target]
          rw [show Real.sqrt m * (2 * eps / (scale * Real.sqrt m * R) * R / 2) =
              (Real.sqrt m * R) / (Real.sqrt m * R) * (eps / scale) by ring,
            div_self hmR_pos.ne', one_mul]))
  let M : ℝ := lambdaDens * lambdaMin / 8 +
    9 * muDens ^ 2 * abar ^ 4 / (lambdaDens * lambdaMin) + muDens * abar ^ 2
  have hM_nn : 0 ≤ M := by positivity
  have h2M_le : 2 * M ≤ scale ^ 2 := (by nlinarith [sq_nonneg M] : 2 * M ≤ (1 + M) ^ 2).trans
    (sq_le_sq' (by linarith) (by dsimp only [scale, onionDeltaScale, M]; linarith))
  have hM_sq : M * δ ^ 2 ≤ (scale * δ) ^ 2 / 2 :=
    (mul_le_mul_of_nonneg_right (by linarith : M ≤ scale ^ 2 / 2) (sq_nonneg δ)).trans_eq (by ring)
  refine ⟨(mul_le_mul_of_nonneg_right
      (by dsimp only [scale, onionDeltaScale, M] at *; linarith) hδ_nn).trans hKδ, ?_⟩
  exact hM_sq.trans (by linarith [sq_le_sq' (by linarith [mul_nonneg hscale_pos.le hδ_nn]) hKδ])

/-- Logarithmic upper bound on `onionGridDepth R q eps scale m`. -/
theorem onionGridDepth_le {R q eps scale : ℝ} {m : ℕ} (hq0 : 0 < q) (hq1 : q < 1) :
    (onionGridDepth R q eps scale m : ℝ) ≤
      max 0 (Real.log (scale * Real.sqrt m * R / (2 * eps)) / (1 - q)) + 2 := by
  unfold onionGridDepth; push_cast
  have hlogq_neg : Real.log q < 0 := Real.log_neg hq0 hq1
  by_cases hnonpos : Real.log (2 * eps / (scale * Real.sqrt m * R)) / Real.log q ≤ 0
  · rw [Nat.ceil_eq_zero.mpr hnonpos]; push_cast
    linarith [le_max_left 0 (Real.log (scale * Real.sqrt m * R / (2 * eps)) / (1 - q))]
  · have hpos : 0 < Real.log (2 * eps / (scale * Real.sqrt m * R)) / Real.log q :=
      lt_of_not_ge hnonpos
    have hratio_eq : Real.log (2 * eps / (scale * Real.sqrt m * R)) / Real.log q =
        Real.log (scale * Real.sqrt m * R / (2 * eps)) / (-Real.log q) := by
      rw [← inv_div (2 * eps) (scale * Real.sqrt m * R), Real.log_inv, neg_div_neg_eq]
    have hlog_nn : 0 ≤ Real.log (scale * Real.sqrt m * R / (2 * eps)) := by
      have h := mul_nonneg hpos.le (neg_pos.mpr hlogq_neg).le
      rwa [hratio_eq, div_mul_cancel₀ _ (neg_pos.mpr hlogq_neg).ne'] at h
    have hdiv_le := div_le_div_of_nonneg_left hlog_nn (sub_pos.mpr hq1)
      (by linarith [Real.log_le_sub_one_of_pos hq0] : 1 - q ≤ -Real.log q)
    linarith [Nat.ceil_lt_add_one hpos.le,
      le_max_right 0 (Real.log (scale * Real.sqrt m * R / (2 * eps)) / (1 - q))]

private lemma lemma_A9_scalar_step
    {d d_c ρ η δ eps lambdaDens lambdaMin muDens abar : ℝ}
    (hl : 0 < lambdaDens) (hlmin : 0 < lambdaMin) (hmu : 0 ≤ muDens)
    (habar : 0 ≤ abar) (heps : 0 ≤ eps)
    (hdc0 : 0 ≤ d_c) (hρ0 : 0 ≤ ρ) (hη0 : 0 ≤ η) (hδ0 : 0 ≤ δ) (hη_q : η ≤ 1 / 4)
    (hη_mu : 64 * muDens * abar ^ 2 * η ≤ lambdaDens * lambdaMin) (hδ_eps : 8 * abar * δ ≤ eps)
    (hδ_quad : (lambdaDens * lambdaMin / 8 + 9 * muDens ^ 2 * abar ^ 4 / (lambdaDens * lambdaMin) +
      muDens * abar ^ 2) * δ ^ 2 ≤ eps ^ 2 / 2)
    (hρ_le : ρ ≤ η * d_c + δ) (hd_le : d ≤ (1 + η) * d_c + δ) (hdc_le : (1 - η) * d_c ≤ d + δ) :
    -eps ^ 2 - 2 * eps * abar * d + (lambdaDens * lambdaMin / 32) * d ^ 2 ≤
      (lambdaDens * lambdaMin / 4) * d_c ^ 2 - eps * abar * d_c -
        (muDens * abar ^ 2 * (d_c + ρ) * ρ + 2 * eps * abar * ρ) := by
  have hlin_eps : eps * abar * d_c + 2 * eps * abar * ρ ≤ 2 * eps * abar * d + eps ^ 2 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (show d_c + 2 * ρ ≤ 2 * d + 4 * δ by nlinarith)
      (mul_nonneg heps habar), mul_le_mul_of_nonneg_left hδ_eps heps]
  have hquad_mu : muDens * abar ^ 2 * (d_c + ρ) * ρ ≤ (lambdaDens * lambdaMin / 8) * d_c ^ 2 +
      (9 * muDens ^ 2 * abar ^ 4 / (lambdaDens * lambdaMin) + muDens * abar ^ 2) * δ ^ 2 := by
    have hprod_le : (d_c + ρ) * ρ ≤ (5 / 4) * η * d_c ^ 2 + (3 / 2) * d_c * δ + δ ^ 2 := by
      nlinarith [mul_le_mul (by linarith : d_c + ρ ≤ (1 + η) * d_c + δ) hρ_le hρ0 (by positivity),
        mul_nonneg hη0 (sq_nonneg d_c), mul_nonneg hdc0 hδ0]
    have hmu_prod := mul_le_mul_of_nonneg_left hprod_le (show 0 ≤ muDens * abar ^ 2 by positivity)
    have h54_dc : muDens * abar ^ 2 * ((5 / 4) * η * d_c ^ 2) ≤
        (lambdaDens * lambdaMin / 16) * d_c ^ 2 := by
      nlinarith [sq_nonneg d_c,
        show (5 / 4) * (muDens * abar ^ 2 * η) ≤ lambdaDens * lambdaMin / 16 by nlinarith]
    have hyoung : (3 / 2) * muDens * abar ^ 2 * d_c * δ ≤ (lambdaDens * lambdaMin / 16) * d_c ^ 2 +
        (9 * muDens ^ 2 * abar ^ 4 / (lambdaDens * lambdaMin)) * δ ^ 2 := by
      have hdiv : 0 ≤ (lambdaDens * lambdaMin * d_c - 12 * muDens * abar ^ 2 * δ) ^ 2 /
          (16 * (lambdaDens * lambdaMin)) := by positivity
      linarith [show (lambdaDens * lambdaMin * d_c - 12 * muDens * abar ^ 2 * δ) ^ 2 /
          (16 * (lambdaDens * lambdaMin)) = (lambdaDens * lambdaMin / 16) * d_c ^ 2 +
          (9 * muDens ^ 2 * abar ^ 4 / (lambdaDens * lambdaMin)) * δ ^ 2 -
          (3 / 2) * muDens * abar ^ 2 * d_c * δ by field_simp [(mul_pos hl hlmin).ne']; ring]
    linarith
  have hdc_sq : (lambdaDens * lambdaMin / 32) * d ^ 2 - (lambdaDens * lambdaMin / 8) * δ ^ 2 ≤
      (lambdaDens * lambdaMin / 8) * d_c ^ 2 := by
    have h1 : d ^ 2 ≤ ((1 + η) * d_c + δ) ^ 2 :=
      sq_le_sq' (by linarith [mul_nonneg (by linarith : 0 ≤ 1 + η) hdc0, hδ0]) hd_le
    have h1η_sq : (1 + η) ^ 2 ≤ 25 / 16 := by nlinarith
    have hd_sq_le : d ^ 2 ≤ 2 * (25 / 16) * d_c ^ 2 + 2 * δ ^ 2 := by
      nlinarith [sq_nonneg ((1 + η) * d_c - δ), sq_nonneg d_c]
    nlinarith [(mul_pos hl hlmin).le]
  linarith

/-- **Uniform quadratic lower bound (finite-index-set version)**: deterministic uniform
quadratic lower bound for the sample second-order average over any nonempty finite index set `s`. -/
theorem lemma_A9_uniform_quadratic_lower_bound_finset {ι : Type*} {m : ℕ} {s : Finset ι}
    (hs : s.Nonempty) {pStar : EuclideanSpace ℝ (Fin m)} {a : ι → EuclideanSpace ℝ (Fin m)}
    {r : ι → ℝ} {R q eps lambdaDens lambdaMin muDens abar : ℝ} {N : ℕ}
    (hR : 0 ≤ R) (hq0 : 0 < q) (hq1 : q < 1) (hN : 1 ≤ N)
    (hl : 0 < lambdaDens) (hlmin : 0 < lambdaMin) (hmu : 0 ≤ muDens) (habar : 0 ≤ abar)
    (heps : 0 ≤ eps) (h_eta_quarter : (1 - q) / (1 + q) ≤ 1 / 4)
    (h_eta_mu : 64 * muDens * abar ^ 2 * ((1 - q) / (1 + q)) ≤ lambdaDens * lambdaMin)
    (h_delta_eps : 8 * abar * (Real.sqrt m * (q ^ (N - 1) * R / 2)) ≤ eps)
    (h_delta_quad : (lambdaDens * lambdaMin / 8 + 9 * muDens ^ 2 * abar ^ 4 /
      (lambdaDens * lambdaMin) + muDens * abar ^ 2) *
      (Real.sqrt m * (q ^ (N - 1) * R / 2)) ^ 2 ≤ eps ^ 2 / 2)
    (hE1 : ∀ idx : Fin m → Bool × Fin N,
      (lambdaDens * lambdaMin / 4) * ‖pStar - logGridCenter pStar R q N idx‖ ^ 2 -
          eps * abar * ‖pStar - logGridCenter pStar R q N idx‖ ≤
        (s.card : ℝ)⁻¹ * ∑ j ∈ s, (∫ v in ⟪a j, logGridCenter pStar R q N idx⟫_ℝ..⟪a j, pStar⟫_ℝ,
          ((if v < r j then (1 : ℝ) else 0) - (if ⟪a j, pStar⟫_ℝ < r j then (1 : ℝ) else 0))))
    (hE2 : ∀ idx : Fin m → Bool × Fin N,
      (s.card : ℝ)⁻¹ * ∑ j ∈ s,
          gammaBox (logGridBox pStar R q N idx) (logGridCenter pStar R q N idx) pStar (a j) (r j) ≤
        muDens * abar ^ 2 * (‖pStar - logGridCenter pStar R q N idx‖ + logGridRadius R q N idx) *
          logGridRadius R q N idx + 2 * eps * abar * logGridRadius R q N idx) :
    ∀ p ∈ barOmega pStar R,
      -eps ^ 2 - 2 * eps * abar * ‖pStar - p‖ + (lambdaDens * lambdaMin / 32) * ‖pStar - p‖ ^ 2 ≤
        (s.card : ℝ)⁻¹ * ∑ j ∈ s, (∫ v in ⟪a j, p⟫_ℝ..⟪a j, pStar⟫_ℝ,
          ((if v < r j then (1 : ℝ) else 0) - (if ⟪a j, pStar⟫_ℝ < r j then (1 : ℝ) else 0))) := by
  intro p hp; obtain ⟨idx, hp_box⟩ := exists_mem_logGridBox_of_mem_barOmega (q := q) hN hp
  let p_c := logGridCenter pStar R q N idx; let η := (1 - q) / (1 + q)
  have hsplit_sum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := s) fun j _ ↦
    secondOrderIntegral_ge_center_sub_gammaBox_logGridBox (R := R) (q := q) (a := a j) (r := r j)
      idx hp_box) (inv_nonneg.mpr (Nat.cast_pos.mpr hs.card_pos).le)
  simp only [secondOrderIntegral_def, Finset.sum_sub_distrib, mul_sub] at hsplit_sum
  have h1m_pos : 0 < 1 - η := by
    rw [show 1 - η = 2 * q / (1 + q) by dsimp only [η]; rw [one_sub_div (by linarith)]; ring]
    positivity
  have hdc_le : (1 - η) * ‖pStar - p_c‖ ≤ ‖pStar - p‖ + Real.sqrt m * (q ^ (N - 1) * R / 2) :=
    (le_inv_mul_iff₀ h1m_pos).mp (by
      simpa [← mul_add, one_div] using norm_sub_logGridCenter_le_of_mem hR hq0 hq1 hN hp_box)
  exact (lemma_A9_scalar_step hl hlmin hmu habar heps (norm_nonneg _)
    (logGridRadius_nonneg R q N idx) (div_nonneg (sub_nonneg.mpr hq1.le) (by linarith))
    (by positivity) h_eta_quarter h_eta_mu h_delta_eps h_delta_quad
    (logGridRadius_le pStar hR hq0.le hq1 hN idx)
    (norm_pStar_sub_le_of_mem_logGridBox hR hq0.le hq1 hN hp_box) hdc_le).trans
    ((sub_le_sub (hE1 idx) (hE2 idx)).trans hsplit_sum)

/-- **Uniform quadratic lower bound (`Fin n` version)**: deterministic uniform quadratic lower
bound on `barOmega`. -/
theorem lemma_A9_uniform_quadratic_lower_bound {m n : ℕ} (hn : 0 < n)
    {pStar : EuclideanSpace ℝ (Fin m)} {a : Fin n → EuclideanSpace ℝ (Fin m)} {r : Fin n → ℝ}
    {R q eps lambdaDens lambdaMin muDens abar : ℝ} {N : ℕ}
    (hR : 0 ≤ R) (hq0 : 0 < q) (hq1 : q < 1) (hN : 1 ≤ N)
    (hl : 0 < lambdaDens) (hlmin : 0 < lambdaMin) (hmu : 0 ≤ muDens) (habar : 0 ≤ abar)
    (heps : 0 ≤ eps) (h_eta_quarter : (1 - q) / (1 + q) ≤ 1 / 4)
    (h_eta_mu : 64 * muDens * abar ^ 2 * ((1 - q) / (1 + q)) ≤ lambdaDens * lambdaMin)
    (h_delta_eps : 8 * abar * (Real.sqrt m * (q ^ (N - 1) * R / 2)) ≤ eps)
    (h_delta_quad : (lambdaDens * lambdaMin / 8 + 9 * muDens ^ 2 * abar ^ 4 /
      (lambdaDens * lambdaMin) + muDens * abar ^ 2) *
      (Real.sqrt m * (q ^ (N - 1) * R / 2)) ^ 2 ≤ eps ^ 2 / 2)
    (hE1 : ∀ idx : Fin m → Bool × Fin N,
      (lambdaDens * lambdaMin / 4) * ‖pStar - logGridCenter pStar R q N idx‖ ^ 2 -
          eps * abar * ‖pStar - logGridCenter pStar R q N idx‖ ≤
        (n : ℝ)⁻¹ * ∑ j : Fin n, (∫ v in ⟪a j, logGridCenter pStar R q N idx⟫_ℝ..⟪a j, pStar⟫_ℝ,
          ((if v < r j then (1 : ℝ) else 0) - (if ⟪a j, pStar⟫_ℝ < r j then (1 : ℝ) else 0))))
    (hE2 : ∀ idx : Fin m → Bool × Fin N,
      (n : ℝ)⁻¹ * ∑ j : Fin n,
          gammaBox (logGridBox pStar R q N idx) (logGridCenter pStar R q N idx) pStar (a j) (r j) ≤
        muDens * abar ^ 2 * (‖pStar - logGridCenter pStar R q N idx‖ + logGridRadius R q N idx) *
          logGridRadius R q N idx + 2 * eps * abar * logGridRadius R q N idx) :
    ∀ p ∈ barOmega pStar R,
      -eps ^ 2 - 2 * eps * abar * ‖pStar - p‖ + (lambdaDens * lambdaMin / 32) * ‖pStar - p‖ ^ 2 ≤
        (n : ℝ)⁻¹ * ∑ j : Fin n, (∫ v in ⟪a j, p⟫_ℝ..⟪a j, pStar⟫_ℝ,
          ((if v < r j then (1 : ℝ) else 0) - (if ⟪a j, pStar⟫_ℝ < r j then (1 : ℝ) else 0))) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa using lemma_A9_uniform_quadratic_lower_bound_finset (s := Finset.univ) Finset.univ_nonempty
    (pStar := pStar) (a := a) (r := r) hR hq0 hq1 hN hl hlmin hmu habar heps h_eta_quarter
    h_eta_mu h_delta_eps h_delta_quad (fun idx ↦ by simpa using hE1 idx)
    (fun idx ↦ by simpa using hE2 idx)

/-- Bundled uniform quadratic lower bound using `onionGridRatio` and `onionGridDepth`. -/
theorem lemma_A9_of_onionGridParams {m n : ℕ} (hn : 0 < n)
    {pStar : EuclideanSpace ℝ (Fin m)} {a : Fin n → EuclideanSpace ℝ (Fin m)} {r : Fin n → ℝ}
    {R eps lambdaDens lambdaMin muDens abar : ℝ}
    (hR : 0 ≤ R) (hl : 0 < lambdaDens) (hlmin : 0 < lambdaMin) (hmu : 0 ≤ muDens)
    (habar : 0 ≤ abar) (heps : 0 < eps)
    (hE1 : let q := onionGridRatio lambdaDens lambdaMin muDens abar
      let N := onionGridDepth R q eps (onionDeltaScale lambdaDens lambdaMin muDens abar) m
      ∀ idx : Fin m → Bool × Fin N,
        (lambdaDens * lambdaMin / 4) * ‖pStar - logGridCenter pStar R q N idx‖ ^ 2 -
            eps * abar * ‖pStar - logGridCenter pStar R q N idx‖ ≤
          (n : ℝ)⁻¹ * ∑ j : Fin n, (∫ v in ⟪a j, logGridCenter pStar R q N idx⟫_ℝ..⟪a j, pStar⟫_ℝ,
            ((if v < r j then (1 : ℝ) else 0) - (if ⟪a j, pStar⟫_ℝ < r j then (1 : ℝ) else 0))))
    (hE2 : let q := onionGridRatio lambdaDens lambdaMin muDens abar
      let N := onionGridDepth R q eps (onionDeltaScale lambdaDens lambdaMin muDens abar) m
      ∀ idx : Fin m → Bool × Fin N,
        (n : ℝ)⁻¹ * ∑ j : Fin n,
            gammaBox (logGridBox pStar R q N idx)
              (logGridCenter pStar R q N idx) pStar (a j) (r j) ≤
          muDens * abar ^ 2 * (‖pStar - logGridCenter pStar R q N idx‖ + logGridRadius R q N idx) *
            logGridRadius R q N idx + 2 * eps * abar * logGridRadius R q N idx) :
    ∀ p ∈ barOmega pStar R,
      -eps ^ 2 - 2 * eps * abar * ‖pStar - p‖ + (lambdaDens * lambdaMin / 32) * ‖pStar - p‖ ^ 2 ≤
        (n : ℝ)⁻¹ * ∑ j : Fin n, (∫ v in ⟪a j, p⟫_ℝ..⟪a j, pStar⟫_ℝ,
          ((if v < r j then (1 : ℝ) else 0) - (if ⟪a j, pStar⟫_ℝ < r j then (1 : ℝ) else 0))) := by
  obtain ⟨hη1, hη2⟩ := onionGridRatio_eta_le hl hlmin hmu
  obtain ⟨hδ1, hδ2⟩ := onionDeltaScale_mul_delta_le (R := R) (m := m) hl hlmin hmu habar hR heps
  exact lemma_A9_uniform_quadratic_lower_bound hn hR
    (by linarith [@onionGridRatio_ge lambdaDens lambdaMin muDens abar])
    (onionGridRatio_lt_one hl hlmin hmu) (one_le_onionGridDepth R _ eps _ m)
    hl hlmin hmu habar heps.le hη1 hη2 hδ1 hδ2 hE1 hE2

/-- **General quadratic root upper bound**: if `0 < c`, `0 ≤ eps`, and
`c * x ^ 2 - b * eps * x - eps ^ 2 ≤ 0`, then
`x ≤ ((b + √(b ^ 2 + 4 * c)) / (2 * c)) * eps`. -/
theorem quadratic_root_le_of_nonpos {c b eps x : ℝ}
    (hc : 0 < c) (heps : 0 ≤ eps) (hquad : c * x ^ 2 - b * eps * x - eps ^ 2 ≤ 0) :
    x ≤ ((b + Real.sqrt (b ^ 2 + 4 * c)) / (2 * c)) * eps := by
  have hsq : (2 * c * x - b * eps) ^ 2 ≤ (Real.sqrt (b ^ 2 + 4 * c) * eps) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [show (2 * c * x - b * eps) ^ 2 =
      4 * c * (c * x ^ 2 - b * eps * x - eps ^ 2) + (b ^ 2 + 4 * c) * eps ^ 2 by ring]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith [le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) heps)]

/-- **Quadratic root implication on `EuclideanSpace ℝ (Fin m)`**:
specializes `quadratic_root_le_of_nonpos` to `c = λ_dens * λ_min / 32` and `b = 2 * a_bar + 1`,
recovering the exact constant `κ` from the dual convergence proof. -/
theorem norm_sub_le_kappa_mul_eps {m : ℕ} {p pStar : EuclideanSpace ℝ (Fin m)}
    {lambdaDens lambdaMin abar eps : ℝ}
    (hl : 0 < lambdaDens) (hlmin : 0 < lambdaMin) (heps : 0 ≤ eps)
    (hquad : -eps ^ 2 - (2 * abar + 1) * eps * ‖pStar - p‖ +
      (lambdaDens * lambdaMin / 32) * ‖pStar - p‖ ^ 2 ≤ 0) :
    ‖pStar - p‖ ≤
      ((2 * abar + 1 + Real.sqrt ((2 * abar + 1) ^ 2 + lambdaDens * lambdaMin / 8)) /
        (lambdaDens * lambdaMin / 16)) * eps := by
  have h := quadratic_root_le_of_nonpos (c := lambdaDens * lambdaMin / 32)
    (b := 2 * abar + 1) (x := ‖pStar - p‖) (by positivity) heps (by linarith)
  rwa [show 4 * (lambdaDens * lambdaMin / 32) = lambdaDens * lambdaMin / 8 by ring,
    show 2 * (lambdaDens * lambdaMin / 32) = lambdaDens * lambdaMin / 16 by ring] at h

/-- Intended-domain non-vacuity witness: for `m = 2`, `R = 1`, `pStar = 0`, the dual box
`barOmega`, logarithmic grid `logGridBox`, parameters `onionGridRatio`/`onionGridDepth`, and
`gammaBox` are concretely inhabited and non-degenerate. -/
theorem onionGrid_nonvacuous_witness :
    let pStar : EuclideanSpace ℝ (Fin 2) := 0
    let q := onionGridRatio 1 1 1 1
    let N := onionGridDepth 1 q (1 / 10) (onionDeltaScale 1 1 1 1) 2
    ∃ (idx : Fin 2 → Bool × Fin N) (p : EuclideanSpace ℝ (Fin 2)),
      p ∈ barOmega pStar 1 ∧ p ∈ logGridBox pStar 1 q N idx ∧
      logGridCenter pStar 1 q N idx ∈ logGridBox pStar 1 q N idx ∧
      0 ≤ gammaBox (logGridBox pStar 1 q N idx)
        (logGridCenter pStar 1 q N idx) pStar (WithLp.toLp 2 ![1, 0]) (1 / 2) := by
  intro pStar q N
  have hq0 : 0 ≤ q := by linarith [@onionGridRatio_ge 1 1 1 1]
  have hq1 : q ≤ 1 := (onionGridRatio_lt_one one_pos one_pos zero_le_one).le
  obtain ⟨idx, hmem⟩ := exists_mem_logGridBox_of_mem_barOmega (m := 2) (pStar := pStar)
    (p := pStar) (one_le_onionGridDepth 1 q (1 / 10) _ 2) (self_mem_barOmega zero_le_one)
  exact ⟨idx, pStar, self_mem_barOmega zero_le_one, hmem,
    logGridCenter_mem_logGridBox pStar zero_le_one hq0 hq1 idx,
    gammaBox_logGridBox_nonneg zero_le_one hq0 hq1 idx⟩

end Papers.arxiv_2209_08657

end
end
