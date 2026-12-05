module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Huang, Yihong Chen, Wen-An Yong
   (Huang Qian, Chen Yihong, Yong Wen-An), "Discrete-velocity-direction models of BGK-type with
   minimum entropy: I. Basic idea", arXiv:2206.00572 (v1), https://arxiv.org/abs/2206.00572,
   DOI: https://doi.org/10.1007/s10915-023-02211-8. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2206_00572.ContinuousBGK
public import Papers.arxiv_2206_00572.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Realizability of the Two-Dimensional DVDM (Appendix A and Table 1)

This module formalizes Appendix A (`sec:appendix_realize`, Lemma `lem:2dSumMin`, Eqs. `eq:minam`,
`eq:A2`, `eq:real_th`) and the Table 1 (`N = 15`) temperature lower bound check of Qian Huang,
Yihong Chen, and Wen-An Yong, *Discrete-velocity-direction models of BGK-type with minimum entropy:
I. Basic idea* (`arXiv:2206.00572v1`), under standard Lean axioms:

* `dir2D`, `halfCircleAngles`, and `halfCircleDir2D`: planar unit direction vectors
  `(cos γ, sin γ)` and uniform half-circle velocity grids `γ m = (m / N) * π`.
* `sum_abs_ge_of_sum_mul_dir2D` and `sum_abs_attained_dir2D`: Lemma A.1 (`lem:2dSumMin`,
  Eq. `eq:minam`) via `sin (u + v) - (sin u - sin v) = 4 sin (v / 2) cos ((u + v) / 2) cos (u / 2)`
  and its explicit extremal two-ray representation `minSumDir2DCoeffs`.
* `realizableSectorAngle`, `shiftedAngle`, `realizableTempLowerBound`,
  `two_mul_energy_gt_realizability_bound`, and `realizableTempLowerBound_lt_contTemperature`:
  full-circle cyclic shift and the realizable temperature lower bound `eq:real_th`.
* `tendsto_realizableTempLowerBound_zero` and `tendsto_realizableMomentumSqRatio`: vanishing-gap
  asymptotics as the angular sector width `δ → 0+`.
* `appendix_sector_index_counterexample`, `cyclicSectorSign`, `cyclicSectorAngle`, and
  `exists_cyclic_sector_for_nonzero_velocity`: counterexample showing the paper's `(0, π]`
  reduction omits `(0, γ_0]` when `γ_0 > 0`, paired with the sharp cyclic `(γ_0, γ_0 + π]`
  repair covering every nonzero `U : EuclideanSpace ℝ (Fin 2)`.
* `table1_realizability_witness`: exact `N = 15`, `U = (0.8, 0.4)` sector verification showing
  the `eq:real_th` lower bound lies in `(0.00296, 0.00297)` (strictly below `0.1` and below the
  paper's `0.0036` note).
-/

public section

namespace Papers.arxiv_2206_00572

open scoped InnerProductSpace

/-! ## Planar Unit Directions and Uniform Half-Circle Grid -/

private lemma fin_two_eq {v w : EuclideanSpace ℝ (Fin 2)} (h0 : v 0 = w 0) (h1 : v 1 = w 1) :
    v = w := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma euclideanSpace_sum_apply {D : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin D)) (i : Fin D) :
    (∑ m ∈ s, f m) i = ∑ m ∈ s, f m i := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]

/-- Planar unit vector `(cos γ, sin γ) ∈ EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def dir2D (γ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos γ, Real.sin γ]

theorem dir2D_def :
    dir2D = fun γ : ℝ ↦ WithLp.toLp 2 ![Real.cos γ, Real.sin γ] := by rfl

/-- First coordinate of `dir2D γ` is `cos γ`. -/
@[simp]
theorem dir2D_coord0 (γ : ℝ) : dir2D γ 0 = Real.cos γ := by
  rw [dir2D_def, WithLp.ofLp_toLp]; rfl

/-- Second coordinate of `dir2D γ` is `sin γ`. -/
@[simp]
theorem dir2D_coord1 (γ : ℝ) : dir2D γ 1 = Real.sin γ := by
  rw [dir2D_def, WithLp.ofLp_toLp]; rfl

/-- Every `dir2D γ` has unit Euclidean norm. -/
@[simp]
theorem norm_dir2D (γ : ℝ) : ‖dir2D γ‖ = 1 := by
  have hsq : ‖dir2D γ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (dir2D γ)]

/-- Euclidean inner product of two planar unit directions is `cos (γ₁ - γ₂)`. -/
theorem inner_dir2D (γ₁ γ₂ : ℝ) : ⟪dir2D γ₁, dir2D γ₂⟫_ℝ = Real.cos (γ₁ - γ₂) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, Real.cos_sub]
  simp [mul_comm]

/-- Shifting the angle by `π` negates `dir2D`. -/
theorem dir2D_add_pi (γ : ℝ) : dir2D (γ + Real.pi) = -dir2D γ :=
  fin_two_eq (by simp [Real.cos_add_pi]) (by simp [Real.sin_add_pi])

/-- Shifting the angle by `2π` preserves `dir2D`. -/
theorem dir2D_add_two_pi (γ : ℝ) : dir2D (γ + 2 * Real.pi) = dir2D γ :=
  fin_two_eq (by simp [Real.cos_add_two_pi]) (by simp [Real.sin_add_two_pi])

/-- Coordinate expansion of a finite linear combination of `dir2D (γ m)` vectors. -/
theorem smul_dir2D_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) (γ : ι → ℝ) :
    (∑ m ∈ s, a m • dir2D (γ m)) =
      WithLp.toLp 2 ![∑ m ∈ s, a m * Real.cos (γ m), ∑ m ∈ s, a m * Real.sin (γ m)] :=
  fin_two_eq (by simp [euclideanSpace_sum_apply]) (by simp [euclideanSpace_sum_apply])

/-- Rotating a linear combination equal to `dir2D η` by `-η` produces `dir2D 0`. -/
theorem sum_smul_dir2D_sub_eq_dir2D_zero {ι : Type*} (s : Finset ι) (a : ι → ℝ) (γ : ι → ℝ)
    {η : ℝ} (hsum : (∑ m ∈ s, a m • dir2D (γ m)) = dir2D η) :
    (∑ m ∈ s, a m • dir2D (γ m - η)) = dir2D 0 := by
  have h0 : (∑ m ∈ s, a m * Real.cos (γ m)) = Real.cos η := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hsum
    simpa [smul_dir2D_sum] using this
  have h1 : (∑ m ∈ s, a m * Real.sin (γ m)) = Real.sin η := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hsum
    simpa [smul_dir2D_sum] using this
  refine fin_two_eq ?_ ?_
  · rw [euclideanSpace_sum_apply, dir2D_coord0, Real.cos_zero]
    simp_rw [PiLp.smul_apply, smul_eq_mul, dir2D_coord0, Real.cos_sub, mul_add, ← mul_assoc,
      Finset.sum_add_distrib, ← Finset.sum_mul, h0, h1]
    nlinarith [Real.sin_sq_add_cos_sq η]
  · rw [euclideanSpace_sum_apply, dir2D_coord1, Real.sin_zero]
    simp_rw [PiLp.smul_apply, smul_eq_mul, dir2D_coord1, Real.sin_sub, mul_sub, ← mul_assoc,
      Finset.sum_sub_distrib, ← Finset.sum_mul, h0, h1]
    ring

/-- Uniform half-circle grid angles `γ m = (m / N) * π` for `m : Fin N`. -/
noncomputable def halfCircleAngles (N : ℕ) (m : Fin N) : ℝ :=
  (m.1 : ℝ) / (N : ℝ) * Real.pi

theorem halfCircleAngles_def :
    halfCircleAngles = fun (N : ℕ) (m : Fin N) ↦ (m.1 : ℝ) / (N : ℝ) * Real.pi := by rfl

@[simp, grind =]
theorem halfCircleAngles_apply (N : ℕ) (m : Fin N) :
    halfCircleAngles N m = (m.1 : ℝ) / (N : ℝ) * Real.pi := by rfl

/-- Uniform half-circle unit direction `dir2D ((m / N) * π)` for `m : Fin N`. -/
noncomputable def halfCircleDir2D (N : ℕ) (m : Fin N) : EuclideanSpace ℝ (Fin 2) :=
  dir2D (halfCircleAngles N m)

theorem halfCircleDir2D_def :
    halfCircleDir2D = fun (N : ℕ) (m : Fin N) ↦ dir2D (halfCircleAngles N m) := by rfl

@[simp, grind =]
theorem halfCircleDir2D_apply (N : ℕ) (m : Fin N) :
    halfCircleDir2D N m = dir2D (halfCircleAngles N m) := by rfl

/-- Strict monotonicity of `halfCircleAngles N` for `0 < N`. -/
theorem halfCircleAngles_strictMono {N : ℕ} (hN : 0 < N) : StrictMono (halfCircleAngles N) := by
  intro i j hij
  rw [halfCircleAngles_apply, halfCircleAngles_apply]
  exact mul_lt_mul_of_pos_right
    (div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (Nat.cast_pos.mpr hN)) Real.pi_pos

/-- Nonnegativity of every angle in `halfCircleAngles N`. -/
theorem halfCircleAngles_nonneg (N : ℕ) (m : Fin N) : 0 ≤ halfCircleAngles N m := by
  rw [halfCircleAngles_apply]; positivity

/-- Every angle in `halfCircleAngles N` is strictly less than `π`. -/
theorem halfCircleAngles_lt_pi (N : ℕ) (m : Fin N) : halfCircleAngles N m < Real.pi := by
  rw [halfCircleAngles_apply]
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le m.1) m.2)
  exact mul_lt_of_lt_one_left Real.pi_pos ((div_lt_one hN).mpr (Nat.cast_lt.mpr m.2))

/-! ## Lemma A.1 (`lem:2dSumMin`, Eq. `eq:minam`) -/

private lemma abs_sin_sub_sin_le_sin_add {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v ≤ Real.pi) :
    |Real.sin u - Real.sin v| ≤ Real.sin (u + v) := by
  have hhalf : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ Real.pi →
      Real.sin a - Real.sin b ≤ Real.sin (a + b) := by
    intro a b ha hb hab
    have hs1 : Real.sin (a + b) - Real.sin a =
        2 * Real.sin (b / 2) * Real.cos ((2 * a + b) / 2) := by
      simpa [show a + b - a = b by ring, show a + b + a = 2 * a + b by ring] using
        Real.sin_sub_sin (a + b) a
    have hs2 : Real.sin b = 2 * Real.sin (b / 2) * Real.cos (b / 2) := by
      simpa [show 2 * (b / 2) = b by ring] using Real.sin_two_mul (b / 2)
    have hc : Real.cos ((2 * a + b) / 2) + Real.cos (b / 2) =
        2 * Real.cos ((a + b) / 2) * Real.cos (a / 2) := by
      simpa [show ((2 * a + b) / 2 + b / 2) / 2 = (a + b) / 2 by ring,
        show ((2 * a + b) / 2 - b / 2) / 2 = a / 2 by ring] using
        Real.cos_add_cos ((2 * a + b) / 2) (b / 2)
    have hid : Real.sin (a + b) - (Real.sin a - Real.sin b) =
        4 * Real.sin (b / 2) * Real.cos ((a + b) / 2) * Real.cos (a / 2) := by
      calc Real.sin (a + b) - (Real.sin a - Real.sin b)
          = (Real.sin (a + b) - Real.sin a) + Real.sin b := by ring
        _ = 2 * Real.sin (b / 2) * (Real.cos ((2 * a + b) / 2) + Real.cos (b / 2)) := by
            rw [hs1, hs2]; ring
        _ = 4 * Real.sin (b / 2) * Real.cos ((a + b) / 2) * Real.cos (a / 2) := by
            rw [hc]; ring
    have hs : 0 ≤ Real.sin (b / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hc1 : 0 ≤ Real.cos ((a + b) / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have hc2 : 0 ≤ Real.cos (a / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    linarith [show 0 ≤ 4 * Real.sin (b / 2) * Real.cos ((a + b) / 2) * Real.cos (a / 2) by
      positivity]
  rw [abs_le]
  refine ⟨?_, hhalf u v hu hv huv⟩
  have hswap := hhalf v u hv hu (by linarith)
  rw [add_comm v u] at hswap
  linarith

/-- **Lemma A.1 (`lem:2dSumMin`, Eq. `eq:minam`)**:
For strictly increasing angles `0 ≤ γ_0 < ⋯ < γ_n < π` (`n > 0`) and real coefficients
satisfying `∑ m, a m • dir2D (γ m) = dir2D 0`, the `ℓ¹` sum satisfies
`(sin (γ 0) + sin (γ (Fin.last n))) / sin (γ (Fin.last n) - γ 0) ≤ ∑ m, |a m|`. -/
theorem sum_abs_ge_of_sum_mul_dir2D {n : ℕ} (hn : 0 < n) {γ : Fin (n + 1) → ℝ}
    (hmono : StrictMono γ) (hlo : 0 ≤ γ 0) (hhi : γ (Fin.last n) < Real.pi)
    {a : Fin (n + 1) → ℝ} (hsum : (∑ m, a m • dir2D (γ m)) = dir2D 0) :
    (Real.sin (γ 0) + Real.sin (γ (Fin.last n))) / Real.sin (γ (Fin.last n) - γ 0) ≤
      ∑ m, |a m| := by
  have hlt : γ 0 < γ (Fin.last n) := hmono (Fin.lt_def.mpr hn)
  rcases eq_or_lt_of_le hlo with h0 | h0
  · have hsin_pos : 0 < Real.sin (γ (Fin.last n)) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) hhi
    rw [← h0, Real.sin_zero, zero_add, sub_zero, div_self hsin_pos.ne']
    calc (1 : ℝ) = ‖dir2D 0‖ := (norm_dir2D 0).symm
      _ = ‖∑ m, a m • dir2D (γ m)‖ := by rw [hsum]
      _ ≤ ∑ m, ‖a m • dir2D (γ m)‖ := norm_sum_le _ _
      _ = ∑ m, |a m| := by simp [norm_smul]
  · set α := γ 0
    set β := γ (Fin.last n)
    have hsin_diff : 0 < Real.sin (β - α) :=
      Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt) (by linarith)
    have hcos_sum : (∑ m, a m * Real.cos (γ m)) = 1 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hsum
      simpa [smul_dir2D_sum] using this
    have hsin_sum : (∑ m, a m * Real.sin (γ m)) = 0 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hsum
      simpa [smul_dir2D_sum] using this
    have hid_sum :
        (∑ m, a m * (Real.sin (β - γ m) - Real.sin (γ m - α))) =
          Real.sin α + Real.sin β := by
      have hterm : ∀ m, a m * (Real.sin (β - γ m) - Real.sin (γ m - α)) =
          (Real.sin α + Real.sin β) * (a m * Real.cos (γ m)) -
            (Real.cos α + Real.cos β) * (a m * Real.sin (γ m)) := fun m ↦ by
        rw [Real.sin_sub, Real.sin_sub]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hcos_sum, hsin_sum]
      ring
    refine (div_le_iff₀ hsin_diff).mpr ?_
    calc Real.sin α + Real.sin β
        = ∑ m, a m * (Real.sin (β - γ m) - Real.sin (γ m - α)) := hid_sum.symm
      _ ≤ ∑ m, |a m * (Real.sin (β - γ m) - Real.sin (γ m - α))| :=
          Finset.sum_le_sum fun m _ ↦ le_abs_self _
      _ = ∑ m, |a m| * |Real.sin (β - γ m) - Real.sin (γ m - α)| := by simp_rw [abs_mul]
      _ ≤ ∑ m, |a m| * Real.sin (β - α) := by
          refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hbound := abs_sin_sub_sin_le_sin_add
            (sub_nonneg.mpr (hmono.monotone (Fin.le_last m)))
            (sub_nonneg.mpr (hmono.monotone (Fin.zero_le m))) (by linarith)
          simpa [show β - γ m + (γ m - α) = β - α by ring] using hbound
      _ = (∑ m, |a m|) * Real.sin (β - α) := (Finset.sum_mul _ _ _).symm

/-- Explicit extremal coefficient sequence attaining equality in `sum_abs_ge_of_sum_mul_dir2D`. -/
noncomputable def minSumDir2DCoeffs {n : ℕ} (γ : Fin (n + 1) → ℝ) (m : Fin (n + 1)) : ℝ :=
  if m = 0 then Real.sin (γ (Fin.last n)) / Real.sin (γ (Fin.last n) - γ 0)
  else if m = Fin.last n then -Real.sin (γ 0) / Real.sin (γ (Fin.last n) - γ 0)
  else 0

theorem minSumDir2DCoeffs_def {n : ℕ} (γ : Fin (n + 1) → ℝ) :
    minSumDir2DCoeffs γ = fun m ↦
      if m = 0 then Real.sin (γ (Fin.last n)) / Real.sin (γ (Fin.last n) - γ 0)
      else if m = Fin.last n then -Real.sin (γ 0) / Real.sin (γ (Fin.last n) - γ 0)
      else 0 := by rfl

@[simp]
theorem minSumDir2DCoeffs_apply {n : ℕ} (γ : Fin (n + 1) → ℝ) (m : Fin (n + 1)) :
    minSumDir2DCoeffs γ m =
      if m = 0 then Real.sin (γ (Fin.last n)) / Real.sin (γ (Fin.last n) - γ 0)
      else if m = Fin.last n then -Real.sin (γ 0) / Real.sin (γ (Fin.last n) - γ 0)
      else 0 := by rfl

private lemma sum_fin_add_one_of_support_two {n : ℕ} (hn : 0 < n) {M : Type*} [AddCommMonoid M]
    (g : Fin (n + 1) → M) (hg : ∀ m, m ≠ 0 → m ≠ Fin.last n → g m = 0) :
    (∑ m : Fin (n + 1), g m) = g 0 + g (Fin.last n) := by
  have hne : (0 : Fin (n + 1)) ≠ Fin.last n := (Fin.lt_def.mpr hn).ne
  have hsub : (∑ m : Fin (n + 1), g m) =
      ∑ m ∈ ({0, Fin.last n} : Finset (Fin (n + 1))), g m := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun m _ hm ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    exact hg m hm.1 hm.2
  rw [hsub, Finset.sum_pair hne]

/-- **Attainment in Lemma A.1 (`lem:2dSumMin`)**: `minSumDir2DCoeffs γ` satisfies
`∑ m, a m • dir2D (γ m) = dir2D 0` and attains `(sin (γ 0) + sin (γ (Fin.last n))) /
sin (γ (Fin.last n) - γ 0)`. -/
theorem sum_abs_attained_dir2D {n : ℕ} (hn : 0 < n) {γ : Fin (n + 1) → ℝ}
    (hmono : StrictMono γ) (hlo : 0 ≤ γ 0) (hhi : γ (Fin.last n) < Real.pi) :
    (∑ m, minSumDir2DCoeffs γ m • dir2D (γ m)) = dir2D 0 ∧
      (∑ m, |minSumDir2DCoeffs γ m|) =
        (Real.sin (γ 0) + Real.sin (γ (Fin.last n))) / Real.sin (γ (Fin.last n) - γ 0) := by
  set α := γ 0
  set β := γ (Fin.last n)
  have hne : (0 : Fin (n + 1)) ≠ Fin.last n :=
    (Fin.lt_def.mpr hn : (0 : Fin (n + 1)) < Fin.last n).ne
  have hsin_diff : 0 < Real.sin (β - α) :=
    Real.sin_pos_of_pos_of_lt_pi
      (sub_pos.mpr (hmono (Fin.lt_def.mpr hn : (0 : Fin (n + 1)) < Fin.last n))) (by linarith)
  have hsin_α : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hlo
    (by linarith [hmono (Fin.lt_def.mpr hn : (0 : Fin (n + 1)) < Fin.last n)])
  have hsin_β : 0 ≤ Real.sin β :=
    Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [hmono (Fin.lt_def.mpr hn : (0 : Fin (n + 1)) < Fin.last n)]) hhi.le
  have hc0_eq : minSumDir2DCoeffs γ 0 = Real.sin β / Real.sin (β - α) := by
    simp [minSumDir2DCoeffs_apply, α, β]
  have hcl_eq : minSumDir2DCoeffs γ (Fin.last n) = -Real.sin α / Real.sin (β - α) := by
    simp [minSumDir2DCoeffs_apply, hne.symm, α, β]
  have hvec : (∑ m, minSumDir2DCoeffs γ m • dir2D (γ m)) = dir2D 0 := by
    rw [sum_fin_add_one_of_support_two hn (fun m ↦ minSumDir2DCoeffs γ m • dir2D (γ m))
      fun m hm0 hml ↦ by simp [hm0, hml]]
    refine fin_two_eq ?_ ?_
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, dir2D_coord0, hc0_eq, hcl_eq,
        Real.cos_zero]
      have hsub : Real.sin β * Real.cos α - Real.sin α * Real.cos β = Real.sin (β - α) := by
        rw [Real.sin_sub]; ring
      field_simp [hsin_diff.ne']; linarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, dir2D_coord1, hc0_eq, hcl_eq,
        Real.sin_zero]
      field_simp [hsin_diff.ne']; ring
  have habs : (∑ m, |minSumDir2DCoeffs γ m|) = (Real.sin α + Real.sin β) / Real.sin (β - α) := by
    rw [sum_fin_add_one_of_support_two hn (fun m ↦ |minSumDir2DCoeffs γ m|)
      fun m hm0 hml ↦ by simp [hm0, hml], hc0_eq, hcl_eq]
    rw [abs_of_nonneg (div_nonneg hsin_β hsin_diff.le),
      abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsin_α) hsin_diff.le)]
    ring
  exact ⟨hvec, habs⟩

/-! ## Full-Circle Cyclic Sector Shift and Eq. `eq:real_th` -/

/-- Upper angle `γ_{k+1}` of the `k`-th cyclic angular sector, with `γ_{n+1} := γ_0 + π`. -/
noncomputable def realizableSectorAngle {n : ℕ} (γ : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : ℝ :=
  if h : k.1 < n then γ ⟨k.1 + 1, Nat.succ_lt_succ h⟩ else γ 0 + Real.pi

theorem realizableSectorAngle_def {n : ℕ} :
    realizableSectorAngle (n := n) = fun γ k ↦
      if h : k.1 < n then γ ⟨k.1 + 1, Nat.succ_lt_succ h⟩ else γ 0 + Real.pi := by rfl

theorem realizableSectorAngle_lt {n : ℕ} (γ : Fin (n + 1) → ℝ) {k : Fin (n + 1)} (hk : k.1 < n) :
    realizableSectorAngle γ k = γ ⟨k.1 + 1, Nat.succ_lt_succ hk⟩ := by
  simp [realizableSectorAngle, hk]

theorem realizableSectorAngle_last {n : ℕ} (γ : Fin (n + 1) → ℝ) :
    realizableSectorAngle γ (Fin.last n) = γ 0 + Real.pi := by
  simp [realizableSectorAngle]

/-- Cyclic angle shift `tilde γ_m` of Appendix A (`γ_m + π - η` for `m ≤ k`, `γ_m - η` for
`k < m`). -/
noncomputable def shiftedAngle {n : ℕ} (γ : Fin (n + 1) → ℝ) (k : Fin (n + 1)) (η : ℝ)
    (m : Fin (n + 1)) : ℝ :=
  if m ≤ k then γ m + Real.pi - η else γ m - η

theorem shiftedAngle_def {n : ℕ} :
    shiftedAngle (n := n) = fun γ k η m ↦
      if m ≤ k then γ m + Real.pi - η else γ m - η := by rfl

@[simp]
theorem shiftedAngle_apply {n : ℕ} (γ : Fin (n + 1) → ℝ) (k : Fin (n + 1)) (η : ℝ)
    (m : Fin (n + 1)) :
    shiftedAngle γ k η m = if m ≤ k then γ m + Real.pi - η else γ m - η := by rfl

private lemma shiftedAngle_of_le {n : ℕ} (γ : Fin (n + 1) → ℝ) {k m : Fin (n + 1)}
    (η : ℝ) (hm : m ≤ k) : shiftedAngle γ k η m = γ m + Real.pi - η := by
  rw [shiftedAngle_apply]; split_ifs; rfl

private lemma shiftedAngle_of_not_le {n : ℕ} (γ : Fin (n + 1) → ℝ) {k m : Fin (n + 1)}
    (η : ℝ) (hm : ¬ m ≤ k) : shiftedAngle γ k η m = γ m - η := by
  rw [shiftedAngle_apply]; split_ifs; rfl

/-- Realizable temperature lower bound on the right-hand side of Eq. `eq:real_th`:
`‖U‖^2 * sin (γ_hi - η) * sin (η - γ_lo) / (1 + cos (γ_hi - γ_lo))`. -/
noncomputable def realizableTempLowerBound (U : EuclideanSpace ℝ (Fin 2))
    (γ_lo γ_hi η : ℝ) : ℝ :=
  ‖U‖ ^ 2 * (Real.sin (γ_hi - η) * Real.sin (η - γ_lo)) / (1 + Real.cos (γ_hi - γ_lo))

theorem realizableTempLowerBound_def :
    realizableTempLowerBound = fun (U : EuclideanSpace ℝ (Fin 2)) (γ_lo γ_hi η : ℝ) ↦
      ‖U‖ ^ 2 * (Real.sin (γ_hi - η) * Real.sin (η - γ_lo)) /
        (1 + Real.cos (γ_hi - γ_lo)) := by rfl

@[simp, grind =]
theorem realizableTempLowerBound_apply (U : EuclideanSpace ℝ (Fin 2)) (γ_lo γ_hi η : ℝ) :
    realizableTempLowerBound U γ_lo γ_hi η =
      ‖U‖ ^ 2 * (Real.sin (γ_hi - η) * Real.sin (η - γ_lo)) /
        (1 + Real.cos (γ_hi - γ_lo)) := by rfl

private lemma fin_last_add_one_eq_zero (n : ℕ) : (Fin.last n + 1 : Fin (n + 1)) = 0 := by
  ext
  rcases n with _ | n <;> simp

private lemma rotatedShiftedAngle_props {n : ℕ} (hn : 0 < n) {γ : Fin (n + 1) → ℝ}
    (hmono : StrictMono γ) (hlo : 0 ≤ γ 0) (hhi : γ (Fin.last n) < Real.pi)
    {k : Fin (n + 1)} {η : ℝ} (hη_lo : γ k < η) (hη_hi : η ≤ realizableSectorAngle γ k) :
    let γ' : Fin (n + 1) → ℝ := fun j ↦ shiftedAngle γ k η (j + (k + 1))
    StrictMono γ' ∧ 0 ≤ γ' 0 ∧ γ' (Fin.last n) < Real.pi ∧
      γ' 0 = realizableSectorAngle γ k - η ∧ γ' (Fin.last n) = γ k + Real.pi - η := by
  dsimp only
  have h1val : (1 : Fin (n + 1)).1 = 1 := Nat.mod_eq_of_lt (Nat.succ_lt_succ hn)
  have hzero : shiftedAngle γ k η (0 + (k + 1)) = realizableSectorAngle γ k - η := by
    by_cases hk : k.1 < n
    · have hk1 : (k + 1 : Fin (n + 1)).1 = k.1 + 1 := by
        rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
      have hnotle : ¬ (0 + (k + 1) ≤ k) := by
        change ¬ ((0 + (k + 1) : Fin (n + 1)).1 ≤ k.1); rw [zero_add, hk1]; omega
      rw [shiftedAngle_of_not_le γ η hnotle, realizableSectorAngle_lt γ hk]
      congr 2; ext; rw [zero_add, hk1]
    · have hkn : k = Fin.last n := by
        refine Fin.ext ?_; rw [Fin.val_last]; have := k.2; omega
      subst hkn
      rw [zero_add, fin_last_add_one_eq_zero, shiftedAngle_of_le γ η (Fin.zero_le _),
        realizableSectorAngle_last]
  have hlast : shiftedAngle γ k η (Fin.last n + (k + 1)) = γ k + Real.pi - η := by
    have hlk : (Fin.last n + (k + 1) : Fin (n + 1)) = k := by
      calc Fin.last n + (k + 1) = (Fin.last n + 1) + k := by abel
        _ = 0 + k := by rw [fin_last_add_one_eq_zero]
        _ = k := zero_add k
    rw [hlk, shiftedAngle_of_le γ η (le_refl k)]
  have hmono' : StrictMono (fun j : Fin (n + 1) ↦ shiftedAngle γ k η (j + (k + 1))) := by
    intro i j hij
    change i.1 < j.1 at hij
    dsimp only
    set mi : Fin (n + 1) := i + (k + 1)
    set mj : Fin (n + 1) := j + (k + 1)
    by_cases hkn : k.1 = n
    · have hklast : k = Fin.last n := Fin.ext hkn
      have hk1 : (k + 1 : Fin (n + 1)) = 0 := by rw [hklast, fin_last_add_one_eq_zero]
      have hmi_eq : mi = i := by simp [mi, hk1]
      have hmj_eq : mj = j := by simp [mj, hk1]
      rw [shiftedAngle_of_le γ η (by rw [hmi_eq, hklast]; exact Fin.le_last i),
        shiftedAngle_of_le γ η (by rw [hmj_eq, hklast]; exact Fin.le_last j), hmi_eq, hmj_eq]
      linarith [hmono hij]
    · have hk_lt : k.1 < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp k.2) hkn
      have hk1 : (k + 1 : Fin (n + 1)).1 = k.1 + 1 := by
        rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
      have hmi_val : mi.1 = (i.1 + (k.1 + 1)) % (n + 1) := by rw [Fin.val_add, hk1]
      have hmj_val : mj.1 = (j.1 + (k.1 + 1)) % (n + 1) := by rw [Fin.val_add, hk1]
      by_cases hwrap_i : i.1 + (k.1 + 1) < n + 1
      · have hmi_eq : mi.1 = i.1 + (k.1 + 1) := by rw [hmi_val, Nat.mod_eq_of_lt hwrap_i]
        have hnotle_i : ¬ (mi ≤ k) := Fin.not_le.mpr (Fin.lt_def.mpr (by omega))
        by_cases hwrap_j : j.1 + (k.1 + 1) < n + 1
        · have hmj_eq : mj.1 = j.1 + (k.1 + 1) := by rw [hmj_val, Nat.mod_eq_of_lt hwrap_j]
          have hnotle_j : ¬ (mj ≤ k) := Fin.not_le.mpr (Fin.lt_def.mpr (by omega))
          rw [shiftedAngle_of_not_le γ η hnotle_i, shiftedAngle_of_not_le γ η hnotle_j]
          linarith [hmono (Fin.lt_def.mpr (by omega : mi.1 < mj.1))]
        · have hmj_sub : mj.1 = j.1 + (k.1 + 1) - (n + 1) := by
            rw [hmj_val, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          have hle_j : mj ≤ k := Fin.le_def.mpr (by omega)
          rw [shiftedAngle_of_not_le γ η hnotle_i, shiftedAngle_of_le γ η hle_j]
          have hx : γ mi < Real.pi := lt_of_le_of_lt (hmono.monotone (Fin.le_last mi)) hhi
          have hy : 0 ≤ γ mj := le_trans hlo (hmono.monotone (Fin.zero_le mj))
          linarith
      · have hmi_sub : mi.1 = i.1 + (k.1 + 1) - (n + 1) := by
          rw [hmi_val, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hmj_sub : mj.1 = j.1 + (k.1 + 1) - (n + 1) := by
          rw [hmj_val, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [shiftedAngle_of_le γ η (Fin.le_def.mpr (by omega)),
          shiftedAngle_of_le γ η (Fin.le_def.mpr (by omega))]
        linarith [hmono (Fin.lt_def.mpr (by omega : mi.1 < mj.1))]
  exact ⟨hmono', by linarith, by linarith, hzero, hlast⟩

private lemma sector_gap_pos_and_lt_pi {n : ℕ} (hn : 0 < n) {γ : Fin (n + 1) → ℝ}
    (hmono : StrictMono γ) (hlo : 0 ≤ γ 0) (hhi : γ (Fin.last n) < Real.pi) (k : Fin (n + 1)) :
    0 < realizableSectorAngle γ k - γ k ∧ realizableSectorAngle γ k - γ k < Real.pi := by
  by_cases hk : k.1 < n
  · rw [realizableSectorAngle_lt γ hk]
    have h1 : γ ⟨k.1 + 1, Nat.succ_lt_succ hk⟩ < Real.pi :=
      lt_of_le_of_lt (hmono.monotone (Fin.le_last _)) hhi
    have h2 : 0 ≤ γ k := le_trans hlo (hmono.monotone (Fin.zero_le _))
    exact ⟨sub_pos.mpr (hmono (Fin.lt_def.mpr (Nat.lt_succ_self k.1))), by linarith⟩
  · have hkn : k = Fin.last n := by
      refine Fin.ext ?_; rw [Fin.val_last]; have := k.2; omega
    subst hkn
    rw [realizableSectorAngle_last]
    have h0n : γ 0 < γ (Fin.last n) := hmono (Fin.lt_def.mpr hn : (0 : Fin (n + 1)) < Fin.last n)
    exact ⟨by linarith, by linarith⟩

/-- Exact trigonometric lower bound on `(1/ρ)^2 * (∑ |ρ_m u_m|)^2` for a velocity direction
`‖U‖⁻¹ • U = s • dir2D η` (`s = ±1`) lying in cyclic sector `(γ k, realizableSectorAngle γ k]`.
-/
theorem realizability_momentum_sq_le {n : ℕ} (hn : 0 < n) {γ : Fin (n + 1) → ℝ}
    (hmono : StrictMono γ) (hlo : 0 ≤ γ 0) (hhi : γ (Fin.last n) < Real.pi)
    {k : Fin (n + 1)} {s η : ℝ} (hs : s = 1 ∨ s = -1)
    (hη_lo : γ k < η) (hη_hi : η ≤ realizableSectorAngle γ k)
    {ρ : ℝ} (hρ : 0 < ρ) {U : EuclideanSpace ℝ (Fin 2)} (hU : U ≠ 0)
    (he_U : ‖U‖⁻¹ • U = s • dir2D η) (ρ_m u_m : Fin (n + 1) → ℝ)
    (hU_eq : ρ • U = ∑ m, (ρ_m m * u_m m) • dir2D (γ m)) :
    ‖U‖ ^ 2 *
        ((Real.sin (realizableSectorAngle γ k - η) + Real.sin (η - γ k)) /
          Real.sin (realizableSectorAngle γ k - γ k)) ^ 2 ≤
      (1 / ρ) ^ 2 * (∑ m, |ρ_m m * u_m m|) ^ 2 := by
  have hU_norm : 0 < ‖U‖ := norm_pos_iff.mpr hU
  have hs_sq : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  set c : Fin (n + 1) → ℝ := fun m ↦ s * (ρ_m m * u_m m) / (ρ * ‖U‖)
  have hsum_η : (∑ m, c m • dir2D (γ m)) = dir2D η := by
    have hscaled : (∑ m, c m • dir2D (γ m)) = (s / (ρ * ‖U‖)) • (ρ • U) := by
      rw [hU_eq, Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [smul_smul]; congr 1; dsimp only [c]; ring
    rw [hscaled, smul_smul, show (s / (ρ * ‖U‖)) * ρ = s * ‖U‖⁻¹ by
      field_simp [hρ.ne', hU_norm.ne'], ← smul_smul, he_U, smul_smul, hs_sq, one_smul]
  have hsum_zero : (∑ m, c m • dir2D (γ m - η)) = dir2D 0 :=
    sum_smul_dir2D_sub_eq_dir2D_zero Finset.univ c γ hsum_η
  set γ' : Fin (n + 1) → ℝ := fun j ↦ shiftedAngle γ k η (j + (k + 1))
  set a' : Fin (n + 1) → ℝ :=
    fun j ↦ if j + (k + 1) ≤ k then -c (j + (k + 1)) else c (j + (k + 1))
  obtain ⟨hmono', hlo', hhi', hzero', hlast'⟩ :=
    rotatedShiftedAngle_props hn hmono hlo hhi hη_lo hη_hi
  have hsum_a' : (∑ j, a' j • dir2D (γ' j)) = dir2D 0 := by
    have hterm : ∀ j, a' j • dir2D (γ' j) = c (j + (k + 1)) • dir2D (γ (j + (k + 1)) - η) :=
      fun j ↦ by
        dsimp only [a', γ']; rw [shiftedAngle_apply]
        split_ifs
        · rw [show γ (j + (k + 1)) + Real.pi - η = (γ (j + (k + 1)) - η) + Real.pi by ring,
            dir2D_add_pi, smul_neg, neg_smul, neg_neg]
        · rfl
    simp_rw [hterm]
    have hcomp := Equiv.sum_comp (Equiv.addRight (k + 1)) (fun m ↦ c m • dir2D (γ m - η))
    simpa [Equiv.addRight, add_assoc] using hcomp.trans hsum_zero
  have hmin := sum_abs_ge_of_sum_mul_dir2D hn hmono' hlo' hhi' hsum_a'
  have hzero'' : γ' 0 = realizableSectorAngle γ k - η := hzero'
  have hlast'' : γ' (Fin.last n) = γ k + Real.pi - η := hlast'
  have hsin_eq :
      (Real.sin (γ' 0) + Real.sin (γ' (Fin.last n))) / Real.sin (γ' (Fin.last n) - γ' 0) =
        (Real.sin (realizableSectorAngle γ k - η) + Real.sin (η - γ k)) /
          Real.sin (realizableSectorAngle γ k - γ k) := by
    have hsin1 : Real.sin (γ' (Fin.last n)) = Real.sin (η - γ k) := by
      rw [hlast'', show γ k + Real.pi - η = Real.pi - (η - γ k) by ring, Real.sin_pi_sub]
    have hsin2 : Real.sin (γ' (Fin.last n) - γ' 0) =
        Real.sin (realizableSectorAngle γ k - γ k) := by
      rw [hlast'', hzero'', show γ k + Real.pi - η - (realizableSectorAngle γ k - η) =
        Real.pi - (realizableSectorAngle γ k - γ k) by ring, Real.sin_pi_sub]
    rw [hsin2, hzero'', hsin1]
  have habs_a' : (∑ j, |a' j|) = (∑ m, |ρ_m m * u_m m|) / (ρ * ‖U‖) := by
    have hterm : ∀ j, |a' j| = |ρ_m (j + (k + 1)) * u_m (j + (k + 1))| / (ρ * ‖U‖) := fun j ↦ by
      dsimp only [a', c]; split_ifs
      · rw [abs_neg, abs_div, abs_mul, hs_abs, one_mul, abs_of_pos (mul_pos hρ hU_norm)]
      · rw [abs_div, abs_mul, hs_abs, one_mul, abs_of_pos (mul_pos hρ hU_norm)]
    simp_rw [hterm, ← Finset.sum_div]
    congr 1
    simpa [Equiv.addRight, add_assoc] using
      Equiv.sum_comp (Equiv.addRight (k + 1)) (fun m ↦ |ρ_m m * u_m m|)
  change (Real.sin (γ' 0) + Real.sin (γ' (Fin.last n))) /
      Real.sin (γ' (Fin.last n) - γ' 0) ≤ ∑ j, |a' j| at hmin
  rw [hsin_eq, habs_a'] at hmin
  obtain ⟨hgap_pos, hgap_lt⟩ := sector_gap_pos_and_lt_pi hn hmono hlo hhi k
  have hratio_nonneg :
      0 ≤ (Real.sin (realizableSectorAngle γ k - η) + Real.sin (η - γ k)) /
        Real.sin (realizableSectorAngle γ k - γ k) :=
    div_nonneg (add_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hη_hi) (by linarith))
      (Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hη_lo.le) (by linarith)))
      (Real.sin_pos_of_pos_of_lt_pi hgap_pos hgap_lt).le
  have hmul :
      ‖U‖ *
          ((Real.sin (realizableSectorAngle γ k - η) + Real.sin (η - γ k)) /
            Real.sin (realizableSectorAngle γ k - γ k)) ≤
        (1 / ρ) * ∑ m, |ρ_m m * u_m m| := by
    calc ‖U‖ *
          ((Real.sin (realizableSectorAngle γ k - η) + Real.sin (η - γ k)) /
            Real.sin (realizableSectorAngle γ k - γ k))
        ≤ ‖U‖ * ((∑ m, |ρ_m m * u_m m|) / (ρ * ‖U‖)) := mul_le_mul_of_nonneg_left hmin hU_norm.le
      _ = (1 / ρ) * ∑ m, |ρ_m m * u_m m| := by field_simp [hρ.ne', hU_norm.ne']
  have hsq :
      (‖U‖ *
          ((Real.sin (realizableSectorAngle γ k - η) + Real.sin (η - γ k)) /
            Real.sin (realizableSectorAngle γ k - γ k))) ^ 2 ≤
        ((1 / ρ) * ∑ m, |ρ_m m * u_m m|) ^ 2 :=
    sq_le_sq' (by linarith [mul_nonneg hU_norm.le hratio_nonneg]) hmul
  simpa [mul_pow] using hsq

/-- Energy inequality of Appendix A combining `realizability_momentum_sq_le` with Eq. `eq:3.2`. -/
theorem two_mul_energy_gt_realizability_bound {n : ℕ} (hn : 0 < n) {γ : Fin (n + 1) → ℝ}
    (hmono : StrictMono γ) (hlo : 0 ≤ γ 0) (hhi : γ (Fin.last n) < Real.pi)
    {k : Fin (n + 1)} {s η : ℝ} (hs : s = 1 ∨ s = -1)
    (hη_lo : γ k < η) (hη_hi : η ≤ realizableSectorAngle γ k)
    {ρ E : ℝ} (hρ : 0 < ρ) {U : EuclideanSpace ℝ (Fin 2)} (hU : U ≠ 0)
    (he_U : ‖U‖⁻¹ • U = s • dir2D η) (ρ_m u_m : Fin (n + 1) → ℝ)
    (hU_eq : ρ • U = ∑ m, (ρ_m m * u_m m) • dir2D (γ m))
    (hE_lt : (1 / ρ) ^ 2 * (∑ m, |ρ_m m * u_m m|) ^ 2 < 2 * E) :
    ‖U‖ ^ 2 *
          ((Real.sin (realizableSectorAngle γ k - η) + Real.sin (η - γ k)) /
            Real.sin (realizableSectorAngle γ k - γ k)) ^ 2 ≤
        (1 / ρ) ^ 2 * (∑ m, |ρ_m m * u_m m|) ^ 2 ∧
      (1 / ρ) ^ 2 * (∑ m, |ρ_m m * u_m m|) ^ 2 < 2 * E :=
  ⟨realizability_momentum_sq_le hn hmono hlo hhi hs hη_lo hη_hi hρ hU he_U ρ_m u_m hU_eq, hE_lt⟩

private lemma sin_add_div_sin_sq_eq {A B : ℝ} (hsin : Real.sin (A + B) ≠ 0)
    (hcos : 1 + Real.cos (A + B) ≠ 0) :
    ((Real.sin A + Real.sin B) / Real.sin (A + B)) ^ 2 =
      1 + 2 * Real.sin A * Real.sin B / (1 + Real.cos (A + B)) := by
  have hid : (Real.sin A + Real.sin B) ^ 2 - Real.sin (A + B) ^ 2 =
      2 * Real.sin A * Real.sin B * (1 - Real.cos (A + B)) := by
    rw [Real.sin_add, Real.cos_add]
    have hA : Real.cos A ^ 2 = 1 - Real.sin A ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq A]
    have hB : Real.cos B ^ 2 = 1 - Real.sin B ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq B]
    calc (Real.sin A + Real.sin B) ^ 2 - (Real.sin A * Real.cos B + Real.cos A * Real.sin B) ^ 2
        = Real.sin A ^ 2 * (1 - Real.cos B ^ 2) + Real.sin B ^ 2 * (1 - Real.cos A ^ 2) +
            2 * Real.sin A * Real.sin B * (1 - Real.cos A * Real.cos B) := by ring
      _ = Real.sin A ^ 2 * Real.sin B ^ 2 + Real.sin B ^ 2 * Real.sin A ^ 2 +
            2 * Real.sin A * Real.sin B * (1 - Real.cos A * Real.cos B) := by rw [hA, hB]; ring
      _ = 2 * Real.sin A * Real.sin B * (1 - (Real.cos A * Real.cos B - Real.sin A * Real.sin B))
          := by ring
  have hpyth : (1 + Real.cos (A + B)) * (1 - Real.cos (A + B)) = Real.sin (A + B) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (A + B)]
  field_simp [hsin, hcos]
  calc (Real.sin A + Real.sin B) ^ 2 * (1 + Real.cos (A + B))
      = (Real.sin (A + B) ^ 2 + ((Real.sin A + Real.sin B) ^ 2 - Real.sin (A + B) ^ 2)) *
          (1 + Real.cos (A + B)) := by ring
    _ = Real.sin (A + B) ^ 2 * (1 + Real.cos (A + B)) +
          2 * Real.sin A * Real.sin B * ((1 + Real.cos (A + B)) * (1 - Real.cos (A + B))) := by
        rw [hid]; ring
    _ = Real.sin (A + B) ^ 2 * (1 + Real.cos (A + B) + Real.sin A * Real.sin B * 2) := by
        rw [hpyth]; ring

private lemma one_add_cos_pos_of_mem_Ioo {δ : ℝ} (h0 : 0 < δ) (hpi : δ < Real.pi) :
    0 < 1 + Real.cos δ := by
  have hprod : 0 < (1 + Real.cos δ) * (1 - Real.cos δ) := by
    nlinarith [Real.sin_sq_add_cos_sq δ, sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi h0 hpi)]
  exact pos_of_mul_pos_left hprod (sub_nonneg.mpr (Real.cos_le_one δ))

/-- **Eq. `eq:real_th` (Appendix A)**:
For any 2D realizable distribution with bulk velocity `U ≠ 0`, `‖U‖⁻¹ • U = s • dir2D η` in cyclic
sector `(γ k, realizableSectorAngle γ k]`, the temperature `contTemperature 2 U E` strictly exceeds
`realizableTempLowerBound U (γ k) (realizableSectorAngle γ k) η`. -/
theorem realizableTempLowerBound_lt_contTemperature {n : ℕ} (hn : 0 < n) {γ : Fin (n + 1) → ℝ}
    (hmono : StrictMono γ) (hlo : 0 ≤ γ 0) (hhi : γ (Fin.last n) < Real.pi)
    {k : Fin (n + 1)} {s η : ℝ} (hs : s = 1 ∨ s = -1)
    (hη_lo : γ k < η) (hη_hi : η ≤ realizableSectorAngle γ k)
    {ρ E : ℝ} (hρ : 0 < ρ) {U : EuclideanSpace ℝ (Fin 2)} (hU : U ≠ 0)
    (he_U : ‖U‖⁻¹ • U = s • dir2D η) (ρ_m u_m : Fin (n + 1) → ℝ)
    (hU_eq : ρ • U = ∑ m, (ρ_m m * u_m m) • dir2D (γ m))
    (hE_lt : (1 / ρ) ^ 2 * (∑ m, |ρ_m m * u_m m|) ^ 2 < 2 * E) :
    realizableTempLowerBound U (γ k) (realizableSectorAngle γ k) η < contTemperature 2 U E := by
  have hE := two_mul_energy_gt_realizability_bound hn hmono hlo hhi hs hη_lo hη_hi hρ hU he_U
    ρ_m u_m hU_eq hE_lt
  have h2E := lt_of_le_of_lt hE.1 hE.2
  obtain ⟨hgap_pos, hgap_lt⟩ := sector_gap_pos_and_lt_pi hn hmono hlo hhi k
  have hid := sin_add_div_sin_sq_eq (A := realizableSectorAngle γ k - η) (B := η - γ k)
    (by simpa [sub_add_sub_cancel] using (Real.sin_pos_of_pos_of_lt_pi hgap_pos hgap_lt).ne')
    (by simpa [sub_add_sub_cancel] using (one_add_cos_pos_of_mem_Ioo hgap_pos hgap_lt).ne')
  rw [sub_add_sub_cancel] at hid
  rw [hid] at h2E
  rw [realizableTempLowerBound_apply, contTemperature_def]
  norm_num only
  linarith [show ‖U‖ ^ 2 *
      (1 + 2 * Real.sin (realizableSectorAngle γ k - η) * Real.sin (η - γ k) /
        (1 + Real.cos (realizableSectorAngle γ k - γ k))) =
      ‖U‖ ^ 2 + 2 * (‖U‖ ^ 2 * (Real.sin (realizableSectorAngle γ k - η) *
        Real.sin (η - γ k)) / (1 + Real.cos (realizableSectorAngle γ k - γ k))) by ring]

/-! ## Vanishing-Gap Asymptotics (`L1078`, `L1082`) -/

/-- General vanishing-gap limit for `realizableTempLowerBound` along any filter where the angular
sector width `γ_hi - γ_lo → 0+` and `η ∈ [γ_lo, γ_hi]` eventually. -/
theorem tendsto_realizableTempLowerBound_of_gap {α : Type*} {l : Filter α}
    (U : EuclideanSpace ℝ (Fin 2)) (γ_lo γ_hi η : α → ℝ)
    (hgap : Filter.Tendsto (fun x ↦ γ_hi x - γ_lo x) l (nhdsWithin 0 (Set.Ioi 0)))
    (hη : ∀ᶠ x in l, η x ∈ Set.Icc (γ_lo x) (γ_hi x)) :
    Filter.Tendsto (fun x ↦ realizableTempLowerBound U (γ_lo x) (γ_hi x) (η x)) l (nhds 0) := by
  have hsmall : ∀ᶠ x in l, γ_hi x - γ_lo x ∈ Set.Ioo 0 (Real.pi / 2) :=
    hgap (Ioo_mem_nhdsGT (by positivity))
  have hle : ∀ᶠ x in l,
      0 ≤ realizableTempLowerBound U (γ_lo x) (γ_hi x) (η x) ∧
        realizableTempLowerBound U (γ_lo x) (γ_hi x) (η x) ≤
          ‖U‖ ^ 2 * (γ_hi x - γ_lo x) ^ 2 := by
    filter_upwards [hsmall, hη] with x hx hηx
    have hpi := Real.pi_pos
    have hcos : 1 ≤ 1 + Real.cos (γ_hi x - γ_lo x) := by
      linarith [Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1], hx.2.le⟩]
    have hs1 : 0 ≤ Real.sin (γ_hi x - η x) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hηx.2)
        (by linarith [hηx.1, hx.2, hpi])
    have hs2 : 0 ≤ Real.sin (η x - γ_lo x) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hηx.1)
        (by linarith [hηx.2, hx.2, hpi])
    have hs1_le : Real.sin (γ_hi x - η x) ≤ γ_hi x - γ_lo x :=
      (Real.sin_le (sub_nonneg.mpr hηx.2)).trans (by linarith [hηx.1])
    have hs2_le : Real.sin (η x - γ_lo x) ≤ γ_hi x - γ_lo x :=
      (Real.sin_le (sub_nonneg.mpr hηx.1)).trans (by linarith [hηx.2])
    rw [realizableTempLowerBound_apply]
    refine ⟨div_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg hs1 hs2)) (by linarith), ?_⟩
    calc ‖U‖ ^ 2 * (Real.sin (γ_hi x - η x) * Real.sin (η x - γ_lo x)) /
          (1 + Real.cos (γ_hi x - γ_lo x))
        ≤ ‖U‖ ^ 2 * (Real.sin (γ_hi x - η x) * Real.sin (η x - γ_lo x)) / 1 :=
          div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (mul_nonneg hs1 hs2)) zero_lt_one hcos
      _ = ‖U‖ ^ 2 * (Real.sin (γ_hi x - η x) * Real.sin (η x - γ_lo x)) := div_one _
      _ ≤ ‖U‖ ^ 2 * ((γ_hi x - γ_lo x) * (γ_hi x - γ_lo x)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hs1_le hs2_le hs2 hx.1.le) (sq_nonneg _)
      _ = ‖U‖ ^ 2 * (γ_hi x - γ_lo x) ^ 2 := by ring
  have hlim : Filter.Tendsto (fun x ↦ ‖U‖ ^ 2 * (γ_hi x - γ_lo x) ^ 2) l (nhds 0) := by
    have h0 : Filter.Tendsto (fun x ↦ γ_hi x - γ_lo x) l (nhds 0) :=
      hgap.mono_right nhdsWithin_le_nhds
    simpa using tendsto_const_nhds.mul (h0.pow 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (hle.mono fun _ h ↦ h.1) (hle.mono fun _ h ↦ h.2)

/-- Vanishing-gap limit (`L1082`): as the angular gap `δ → 0+` with `t δ ∈ [0, δ]`,
`realizableTempLowerBound U 0 δ (t δ) → 0`. -/
theorem tendsto_realizableTempLowerBound_zero (U : EuclideanSpace ℝ (Fin 2)) (t : ℝ → ℝ)
    (ht : ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0), t δ ∈ Set.Icc 0 δ) :
    Filter.Tendsto (fun δ ↦ realizableTempLowerBound U 0 δ (t δ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  tendsto_realizableTempLowerBound_of_gap U (fun _ ↦ 0) id t
    ((Filter.tendsto_id :
      Filter.Tendsto id (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))).congr (fun δ ↦ (sub_zero δ).symm)) ht

/-- Vanishing-gap momentum limit (`L1078`): as `δ → 0+` with `t δ ∈ [0, δ]`, the squared
momentum lower-bound ratio `‖U‖^2 * ((sin (δ - t δ) + sin (t δ)) / sin δ)^2 → ‖U‖^2`. -/
theorem tendsto_realizableMomentumSqRatio (U : EuclideanSpace ℝ (Fin 2)) (t : ℝ → ℝ)
    (ht : ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0), t δ ∈ Set.Icc 0 δ) :
    Filter.Tendsto
      (fun δ ↦ ‖U‖ ^ 2 * ((Real.sin (δ - t δ) + Real.sin (t δ)) / Real.sin δ) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (‖U‖ ^ 2)) := by
  have heq :
      (fun δ ↦ ‖U‖ ^ 2 * ((Real.sin (δ - t δ) + Real.sin (t δ)) / Real.sin δ) ^ 2) =ᶠ[
        nhdsWithin 0 (Set.Ioi 0)]
      fun δ ↦ ‖U‖ ^ 2 + 2 * realizableTempLowerBound U 0 δ (t δ) := by
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with δ hδ
    have hid := sin_add_div_sin_sq_eq (A := δ - t δ) (B := t δ)
      (by simpa [sub_add_cancel] using (Real.sin_pos_of_pos_of_lt_pi hδ.1 hδ.2).ne')
      (by simpa [sub_add_cancel] using (one_add_cos_pos_of_mem_Ioo hδ.1 hδ.2).ne')
    rw [sub_add_cancel] at hid
    rw [hid, realizableTempLowerBound_apply]
    simp only [sub_zero]
    ring
  have hlim : Filter.Tendsto (fun δ ↦ ‖U‖ ^ 2 + 2 * realizableTempLowerBound U 0 δ (t δ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (‖U‖ ^ 2)) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.mul (tendsto_realizableTempLowerBound_zero U t ht))
  exact hlim.congr' heq.symm

/-! ## Erratum #2 Counterexample and Sharp Cyclic Sector Repair (`L1048–1053`) -/

/-- Sign `s ∈ {1, -1}` of the sharp cyclic repair mapping `γ_U ∈ (-π, π]` into `(γ_0, γ_0 + π]`.
-/
noncomputable def cyclicSectorSign (γ0 γU : ℝ) : ℝ :=
  if γ0 < γU then 1 else if γ0 - Real.pi < γU then -1 else 1

theorem cyclicSectorSign_def :
    cyclicSectorSign = fun γ0 γU ↦
      if γ0 < γU then 1 else if γ0 - Real.pi < γU then -1 else 1 := by rfl

@[simp]
theorem cyclicSectorSign_apply (γ0 γU : ℝ) :
    cyclicSectorSign γ0 γU =
      if γ0 < γU then 1 else if γ0 - Real.pi < γU then -1 else 1 := by rfl

/-- Shifted angle `η ∈ (γ_0, γ_0 + π]` of the sharp cyclic repair for `γ_U ∈ (-π, π]`. -/
noncomputable def cyclicSectorAngle (γ0 γU : ℝ) : ℝ :=
  if γ0 < γU then γU else if γ0 - Real.pi < γU then γU + Real.pi else γU + 2 * Real.pi

theorem cyclicSectorAngle_def :
    cyclicSectorAngle = fun γ0 γU ↦
      if γ0 < γU then γU else if γ0 - Real.pi < γU then γU + Real.pi else γU + 2 * Real.pi := by
  rfl

@[simp]
theorem cyclicSectorAngle_apply (γ0 γU : ℝ) :
    cyclicSectorAngle γ0 γU =
      if γ0 < γU then γU else if γ0 - Real.pi < γU then γU + Real.pi else γU + 2 * Real.pi := by
  rfl

/-- **Sharp cyclic sector repair**: for any strictly increasing grid `0 ≤ γ_0 < ⋯ < γ_n < π` and
any nonzero velocity `U : EuclideanSpace ℝ (Fin 2)`, there exist `k : Fin (n + 1)`, `s ∈ {1, -1}`,
and `η ∈ (γ_k, realizableSectorAngle γ k]` such that `‖U‖⁻¹ • U = s • dir2D η`. -/
theorem exists_cyclic_sector_for_nonzero_velocity {n : ℕ} {γ : Fin (n + 1) → ℝ}
    (hmono : StrictMono γ) (hlo : 0 ≤ γ 0) (hhi : γ (Fin.last n) < Real.pi)
    {U : EuclideanSpace ℝ (Fin 2)} (hU : U ≠ 0) :
    ∃ (k : Fin (n + 1)) (s η : ℝ), (s = 1 ∨ s = -1) ∧ ‖U‖⁻¹ • U = s • dir2D η ∧
      γ k < η ∧ η ≤ realizableSectorAngle γ k := by
  classical
  set z : ℂ := (U 0 : ℂ) + (U 1 : ℂ) * Complex.I
  have hnorm_sq : ‖z‖ ^ 2 = ‖U‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp [z, sq]
  have hnorm_eq : ‖z‖ = ‖U‖ := by nlinarith [norm_nonneg z, norm_nonneg U]
  have hz_ne : z ≠ 0 := by
    intro hz; rw [hz, norm_zero] at hnorm_eq; exact (norm_pos_iff.mpr hU).ne' hnorm_eq.symm
  set γU : ℝ := Complex.arg z
  have hγU_mem : γU ∈ Set.Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc z
  have hdir_U : ‖U‖⁻¹ • U = dir2D γU := by
    refine fin_two_eq ?_ ?_
    · have hcos := Complex.cos_arg hz_ne
      simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at hcos
      rw [PiLp.smul_apply, smul_eq_mul, dir2D_coord0, hcos, hnorm_eq, inv_mul_eq_div]
    · have hsin := Complex.sin_arg z
      simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
        mul_one, Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add] at hsin
      rw [PiLp.smul_apply, smul_eq_mul, dir2D_coord1, hsin, hnorm_eq, inv_mul_eq_div]
  set s := cyclicSectorSign (γ 0) γU
  set η := cyclicSectorAngle (γ 0) γU
  have hs : s = 1 ∨ s = -1 := by dsimp only [s, cyclicSectorSign]; split_ifs <;> simp
  have hs_dir : dir2D γU = s • dir2D η := by
    dsimp only [s, η, cyclicSectorSign, cyclicSectorAngle]
    split_ifs <;> simp [dir2D_add_pi, dir2D_add_two_pi]
  have hγ0_lt_pi : γ 0 < Real.pi := lt_of_le_of_lt (hmono.monotone (Fin.zero_le _)) hhi
  have hη_mem : η ∈ Set.Ioc (γ 0) (γ 0 + Real.pi) := by
    dsimp only [η, cyclicSectorAngle]
    split_ifs with h1 h2
    · exact ⟨h1, by linarith [hγU_mem.2]⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith [hγU_mem.1], by linarith⟩
  set S : Finset (Fin (n + 1)) := Finset.univ.filter fun m ↦ γ m < η
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hη_mem.1⟩⟩
  set k : Fin (n + 1) := S.max' hS_ne
  have hk_lt : γ k < η := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
  have hk_le : η ≤ realizableSectorAngle γ k := by
    by_cases hk : k.1 < n
    · rw [realizableSectorAngle_lt γ hk]
      set k' : Fin (n + 1) := ⟨k.1 + 1, Nat.succ_lt_succ hk⟩
      have hnot : k' ∉ S := fun hmem ↦
        not_lt_of_ge (Finset.le_max' S k' hmem) (Fin.lt_def.mpr (Nat.lt_succ_self k.1))
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact hnot
    · have hkn : k = Fin.last n := by
        refine Fin.ext ?_; rw [Fin.val_last]; have := k.2; omega
      rw [hkn, realizableSectorAngle_last]
      exact hη_mem.2
  exact ⟨k, s, η, hs, hdir_U.trans hs_dir, hk_lt, hk_le⟩

/-- Combined realizability temperature lower bound (`eq:real_th`) for any nonzero planar bulk
velocity `U ≠ 0`, using `exists_cyclic_sector_for_nonzero_velocity`. -/
theorem realizableTempLowerBound_lt_contTemperature_of_nonzero_velocity {n : ℕ} (hn : 0 < n)
    {γ : Fin (n + 1) → ℝ} (hmono : StrictMono γ) (hlo : 0 ≤ γ 0)
    (hhi : γ (Fin.last n) < Real.pi) {ρ E : ℝ} (hρ : 0 < ρ)
    {U : EuclideanSpace ℝ (Fin 2)} (hU : U ≠ 0) (ρ_m u_m : Fin (n + 1) → ℝ)
    (hU_eq : ρ • U = ∑ m, (ρ_m m * u_m m) • dir2D (γ m))
    (hE_lt : (1 / ρ) ^ 2 * (∑ m, |ρ_m m * u_m m|) ^ 2 < 2 * E) :
    ∃ (k : Fin (n + 1)) (s η : ℝ), (s = 1 ∨ s = -1) ∧ ‖U‖⁻¹ • U = s • dir2D η ∧
      γ k < η ∧ η ≤ realizableSectorAngle γ k ∧
      realizableTempLowerBound U (γ k) (realizableSectorAngle γ k) η < contTemperature 2 U E := by
  obtain ⟨k, s, η, hs, he_U, hη_lo, hη_hi⟩ :=
    exists_cyclic_sector_for_nonzero_velocity hmono hlo hhi hU
  exact ⟨k, s, η, hs, he_U, hη_lo, hη_hi,
    realizableTempLowerBound_lt_contTemperature hn hmono hlo hhi hs hη_lo hη_hi hρ hU he_U
      ρ_m u_m hU_eq hE_lt⟩

/-- General obstruction behind Erratum #2: whenever `γ 0 > 0` and `η ∈ (0, γ 0]`, no sector
index `k : Fin (n + 1)` satisfies `γ k < η ≤ realizableSectorAngle γ k`. -/
theorem not_exists_sector_of_mem_Ioc_zero_first {n : ℕ} {γ : Fin (n + 1) → ℝ}
    (hmono : StrictMono γ) {η : ℝ} (hη : η ≤ γ 0) :
    ¬ ∃ k : Fin (n + 1), γ k < η ∧ η ≤ realizableSectorAngle γ k := by
  rintro ⟨k, hk_lt, -⟩
  exact not_lt_of_ge (le_trans hη (hmono.monotone (Fin.zero_le k))) hk_lt

/-- **Erratum #2 Counterexample (`L1048–1053`)**:
For `N = 2` directions `γ = ![π / 6, 2 * π / 3]` (`0 < γ 0 < γ 1 < π`, orthogonal unit vectors)
and `U = dir2D (π / 12)`, the paper's `s = 1`, `η = π / 12 ∈ (0, π]` misses every sector
`(γ k, realizableSectorAngle γ k]`. Flipping to `s' = -1`, `η' = π / 12 + π ∈ (γ 0, γ 0 + π]`
places `U` in sector `k = Fin.last 1` (`2 * π / 3 < 13 * π / 12 ≤ 7 * π / 6`). -/
theorem appendix_sector_index_counterexample :
    let γ : Fin 2 → ℝ := ![Real.pi / 6, 2 * Real.pi / 3]
    let U : EuclideanSpace ℝ (Fin 2) := dir2D (Real.pi / 12)
    let η : ℝ := Real.pi / 12
    let η' : ℝ := Real.pi / 12 + Real.pi
    StrictMono γ ∧ 0 ≤ γ 0 ∧ γ (Fin.last 1) < Real.pi ∧
      ⟪dir2D (γ 0), dir2D (γ 1)⟫_ℝ = 0 ∧
      U ≠ 0 ∧ ‖U‖⁻¹ • U = (1 : ℝ) • dir2D η ∧ η ∈ Set.Ioc 0 Real.pi ∧
      (¬ ∃ k : Fin 2, γ k < η ∧ η ≤ realizableSectorAngle γ k) ∧
      (‖U‖⁻¹ • U = (-1 : ℝ) • dir2D η' ∧ γ (Fin.last 1) < η' ∧
        η' ≤ realizableSectorAngle γ (Fin.last 1)) := by
  dsimp only
  have hpi := Real.pi_pos
  have hmono : StrictMono (![Real.pi / 6, 2 * Real.pi / 3] : Fin 2 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all; linarith
  have hinner : ⟪dir2D (![Real.pi / 6, 2 * Real.pi / 3] 0),
      dir2D (![Real.pi / 6, 2 * Real.pi / 3] 1)⟫_ℝ = 0 := by
    rw [inner_dir2D]
    simp [show Real.pi / 6 - 2 * Real.pi / 3 = -(Real.pi / 2) by ring]
  have hU_ne : dir2D (Real.pi / 12) ≠ 0 := by
    intro h; have hn := norm_dir2D (Real.pi / 12); rw [h, norm_zero] at hn; norm_num at hn
  have he_pos : ‖dir2D (Real.pi / 12)‖⁻¹ • dir2D (Real.pi / 12) =
      (1 : ℝ) • dir2D (Real.pi / 12) := by simp [norm_dir2D]
  have he_neg : ‖dir2D (Real.pi / 12)‖⁻¹ • dir2D (Real.pi / 12) =
      (-1 : ℝ) • dir2D (Real.pi / 12 + Real.pi) := by
    rw [norm_dir2D, inv_one, one_smul, dir2D_add_pi, neg_one_smul, neg_neg]
  refine ⟨hmono, by simp only [Fin.isValue, Matrix.cons_val_zero]; positivity,
    by simp; linarith, hinner, hU_ne, he_pos, ⟨by linarith, by linarith⟩,
    not_exists_sector_of_mem_Ioc_zero_first hmono (by simp; linarith), he_neg, ?_, ?_⟩
  · simp [Fin.last]; linarith
  · rw [realizableSectorAngle_last]; simp; linarith

/-! ## Table 1 Witness (`N = 15`, `U = (0.8, 0.4)`, `L859`) -/

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (h0 : 0 ≤ f 0)
    (hd : ∀ x : ℝ, HasDerivAt f (f' x) x) (hf' : ∀ x, 0 ≤ x → 0 ≤ f' x)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x :=
  le_trans h0 (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun y _ ↦ (hd y).continuousAt.continuousWithinAt)
    (fun y _ ↦ (hd y).hasDerivWithinAt)
    (fun y hy ↦ hf' y (interior_subset hy)) (Set.mem_Ici.mpr (le_refl 0)) hx hx)

private lemma cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hd : ∀ y, HasDerivAt (fun t ↦ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
      (-y + y ^ 3 / 6 + Real.sin y) y := fun y ↦ by
    have h1 := ((hasDerivAt_pow 2 y).div_const 2).const_sub 1
    have h2 := (hasDerivAt_pow 4 y).div_const 24
    convert (h1.add h2).sub (Real.hasDerivAt_cos y) using 1
    ring
  have hnn : 0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x := by
    refine nonneg_of_hasDerivAt_nonneg (by simp) hd (fun y hy ↦ ?_) hx
    rcases eq_or_lt_of_le hy with rfl | hyp
    · simp
    · linarith [Real.sin_gt_sub_cube hyp]
  linarith

private lemma sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have hd : ∀ y, HasDerivAt (fun t ↦ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
      ((1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y) y := fun y ↦ by
    have h1 := (hasDerivAt_id' y).fun_sub ((hasDerivAt_pow 3 y).div_const 6)
    have h2 := (hasDerivAt_pow 5 y).div_const 120
    refine ((h1.fun_add h2).fun_sub (Real.hasDerivAt_sin y)).congr_deriv ?_
    ring
  linarith [nonneg_of_hasDerivAt_nonneg (by simp) hd
    (fun y hy ↦ sub_nonneg.mpr (cos_le_taylor4 hy)) hx]

private lemma cos_ge_taylor6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have hd : ∀ y, HasDerivAt (fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
      (-Real.sin y - (-y + y ^ 3 / 6 - y ^ 5 / 120)) y := fun y ↦ by
    have h1 := ((hasDerivAt_pow 2 y).div_const 2).const_sub 1
    have h2 := (hasDerivAt_pow 4 y).div_const 24
    have h3 := (hasDerivAt_pow 6 y).div_const 720
    convert (Real.hasDerivAt_cos y).sub ((h1.add h2).sub h3) using 1
    ring
  linarith [nonneg_of_hasDerivAt_nonneg (by simp) hd
    (fun y hy ↦ by linarith [sin_le_taylor5 hy]) hx]

private lemma sin_ge_taylor7 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  have hd : ∀ y, HasDerivAt (fun t ↦ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
      (Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720)) y := fun y ↦ by
    have h1 := ((hasDerivAt_id' y).fun_sub ((hasDerivAt_pow 3 y).div_const 6)).fun_add
      ((hasDerivAt_pow 5 y).div_const 120)
    have h2 := h1.fun_sub ((hasDerivAt_pow 7 y).div_const 5040)
    refine ((Real.hasDerivAt_sin y).fun_sub h2).congr_deriv ?_
    ring
  linarith [nonneg_of_hasDerivAt_nonneg (by simp) hd
    (fun y hy ↦ by linarith [cos_ge_taylor6 hy]) hx]

private lemma cos_bounds_of_Ioo {a x b : ℝ} (ha : 0 ≤ a) (hax : a < x) (hxb : x < b) :
    1 - b ^ 2 / 2 + a ^ 4 / 24 - b ^ 6 / 720 ≤ Real.cos x ∧
      Real.cos x ≤ 1 - a ^ 2 / 2 + b ^ 4 / 24 := by
  have hx : 0 ≤ x := ha.trans hax.le
  refine ⟨?_, ?_⟩
  · linarith [cos_ge_taylor6 hx, pow_le_pow_left₀ hx hxb.le 2,
      pow_le_pow_left₀ ha hax.le 4, pow_le_pow_left₀ hx hxb.le 6]
  · linarith [cos_le_taylor4 hx, pow_le_pow_left₀ ha hax.le 2,
      pow_le_pow_left₀ hx hxb.le 4]

private lemma sin_bounds_of_Ioo {a x b : ℝ} (ha : 0 ≤ a) (hax : a < x) (hxb : x < b) :
    a - b ^ 3 / 6 + a ^ 5 / 120 - b ^ 7 / 5040 ≤ Real.sin x ∧
      Real.sin x ≤ b - a ^ 3 / 6 + b ^ 5 / 120 := by
  have hx : 0 ≤ x := ha.trans hax.le
  refine ⟨?_, ?_⟩
  · linarith [sin_ge_taylor7 hx, pow_le_pow_left₀ hx hxb.le 3,
      pow_le_pow_left₀ ha hax.le 5, pow_le_pow_left₀ hx hxb.le 7]
  · linarith [sin_le_taylor5 hx, pow_le_pow_left₀ ha hax.le 3,
      pow_le_pow_left₀ hx hxb.le 5]

/-- **Table 1 realizability check (`L859`)**:
For `N = 15` uniform half-circle directions and `U = (0.8, 0.4)`, the unit direction `dir2D η`
with `η = arctan (1 / 2)` falls in sector `k = 2` (`2π/15 < η ≤ 3π/15`). The exact Eq. `eq:real_th`
temperature lower bound lies strictly in `(0.00296, 0.00297)` (hence strictly below every
temperature `θ ≥ 0.1` tested in Table 1, and slightly smaller than Table 1's `0.0036` note). -/
theorem table1_realizability_witness :
    let U : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4 / 5, 2 / 5]
    let η : ℝ := Real.arctan (1 / 2)
    let lb : ℝ := realizableTempLowerBound U (halfCircleAngles 15 2) (halfCircleAngles 15 3) η
    U ≠ 0 ∧ ‖U‖⁻¹ • U = dir2D η ∧
      halfCircleAngles 15 2 < η ∧ η ≤ halfCircleAngles 15 3 ∧
      0.00296 < lb ∧ lb < 0.00297 ∧ ∀ θ : ℝ, 0.1 ≤ θ → lb < θ := by
  dsimp only
  set U : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4 / 5, 2 / 5]
  set η : ℝ := Real.arctan (1 / 2)
  set lb : ℝ := realizableTempLowerBound U (halfCircleAngles 15 2) (halfCircleAngles 15 3) η
  have hU_sq : ‖U‖ ^ 2 = 4 / 5 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [U]
  have hsqrt5_ne : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hU_norm : ‖U‖ = 2 / Real.sqrt 5 := by
    have hpos : 0 ≤ 2 / Real.sqrt 5 := by positivity
    have hsq : (2 / Real.sqrt 5) ^ 2 = 4 / 5 := by rw [div_pow, hsqrt5_sq]; norm_num
    nlinarith [norm_nonneg U]
  have hU_ne : U ≠ 0 := fun h ↦ by rw [h, norm_zero] at hU_sq; norm_num at hU_sq
  have hsqrt : Real.sqrt (1 + (1 / 2 : ℝ) ^ 2) = Real.sqrt 5 / 2 := by
    rw [show (1 + (1 / 2 : ℝ) ^ 2) = 5 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcos_η : Real.cos η = 2 / Real.sqrt 5 := by rw [Real.cos_arctan, hsqrt]; ring
  have hsin_η : Real.sin η = 1 / Real.sqrt 5 := by rw [Real.sin_arctan, hsqrt]; ring
  have he_U : ‖U‖⁻¹ • U = dir2D η := by
    refine fin_two_eq ?_ ?_
    · rw [PiLp.smul_apply, smul_eq_mul, dir2D_coord0, hU_norm, hcos_η, inv_div]
      change Real.sqrt 5 / 2 * (4 / 5) = 2 / Real.sqrt 5
      field_simp [hsqrt5_ne]; nlinarith [hsqrt5_sq]
    · rw [PiLp.smul_apply, smul_eq_mul, dir2D_coord1, hU_norm, hsin_η, inv_div]
      change Real.sqrt 5 / 2 * (2 / 5) = 1 / Real.sqrt 5
      field_simp [hsqrt5_ne]; nlinarith [hsqrt5_sq]
  have hpi_lo := Real.pi_gt_d6
  have hpi_hi := Real.pi_lt_d6
  set x1 : ℝ := Real.pi / 15
  set x2 : ℝ := 2 * Real.pi / 15
  set x3 : ℝ := 3 * Real.pi / 15
  have hα2 : halfCircleAngles 15 2 = x2 := by rw [halfCircleAngles_apply]; norm_num [x2]; ring
  have hα3 : halfCircleAngles 15 3 = x3 := by rw [halfCircleAngles_apply]; norm_num [x3]; ring
  have hc1 := cos_bounds_of_Ioo (by norm_num)
    (show (3.141592 / 15 : ℝ) < x1 by dsimp [x1]; linarith)
    (show x1 < 3.141593 / 15 by dsimp [x1]; linarith)
  have hc2 := cos_bounds_of_Ioo (by norm_num)
    (show (2 * 3.141592 / 15 : ℝ) < x2 by dsimp [x2]; linarith)
    (show x2 < 2 * 3.141593 / 15 by dsimp [x2]; linarith)
  have hs2 := sin_bounds_of_Ioo (by norm_num)
    (show (2 * 3.141592 / 15 : ℝ) < x2 by dsimp [x2]; linarith)
    (show x2 < 2 * 3.141593 / 15 by dsimp [x2]; linarith)
  have hc3 := cos_bounds_of_Ioo (by norm_num)
    (show (3 * 3.141592 / 15 : ℝ) < x3 by dsimp [x3]; linarith)
    (show x3 < 3 * 3.141593 / 15 by dsimp [x3]; linarith)
  have hs3 := sin_bounds_of_Ioo (by norm_num)
    (show (3 * 3.141592 / 15 : ℝ) < x3 by dsimp [x3]; linarith)
    (show x3 < 3 * 3.141593 / 15 by dsimp [x3]; linarith)
  norm_num at hc1 hc2 hs2 hc3 hs3
  have hf1_lo : 0.14658 < (4 / 5 : ℝ) * Real.sin x3 - (2 / 5 : ℝ) * Real.cos x3 := by linarith
  have hf1_hi : (4 / 5 : ℝ) * Real.sin x3 - (2 / 5 : ℝ) * Real.cos x3 < 0.14663 := by linarith
  have hf2_lo : 0.04002 < (2 / 5 : ℝ) * Real.cos x2 - (4 / 5 : ℝ) * Real.sin x2 := by linarith
  have hf2_hi : (2 / 5 : ℝ) * Real.cos x2 - (4 / 5 : ℝ) * Real.sin x2 < 0.04004 := by linarith
  have hx2_atan : x2 = Real.arctan (Real.tan x2) :=
    (Real.arctan_tan (by dsimp [x2]; linarith) (by dsimp [x2]; linarith)).symm
  have hx3_atan : x3 = Real.arctan (Real.tan x3) :=
    (Real.arctan_tan (by dsimp [x3]; linarith) (by dsimp [x3]; linarith)).symm
  have hsec_lo : halfCircleAngles 15 2 < η := by
    rw [hα2, hx2_atan, Real.arctan_lt_arctan_iff, Real.tan_eq_sin_div_cos,
      div_lt_iff₀ (by linarith)]
    linarith
  have hsec_hi : η ≤ halfCircleAngles 15 3 := by
    rw [hα3, hx3_atan]
    exact (Real.arctan_lt_arctan_iff.mpr (by
      rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ (by linarith)]; linarith)).le
  have hlb_eq : lb =
      (((4 / 5 : ℝ) * Real.sin x3 - (2 / 5 : ℝ) * Real.cos x3) *
        ((2 / 5 : ℝ) * Real.cos x2 - (4 / 5 : ℝ) * Real.sin x2)) / (1 + Real.cos x1) := by
    have hprod : ‖U‖ ^ 2 * (Real.sin (x3 - η) * Real.sin (η - x2)) =
        ((4 / 5 : ℝ) * Real.sin x3 - (2 / 5 : ℝ) * Real.cos x3) *
          ((2 / 5 : ℝ) * Real.cos x2 - (4 / 5 : ℝ) * Real.sin x2) := by
      rw [Real.sin_sub, Real.sin_sub, hcos_η, hsin_η, hU_sq]
      field_simp [hsqrt5_ne]; rw [hsqrt5_sq]; ring
    dsimp only [lb]
    rw [realizableTempLowerBound_apply, hα2, hα3, show x3 - x2 = x1 by dsimp [x1, x2, x3]; ring,
      hprod]
  have hnum_lo : 0.14658 * 0.04002 <
      ((4 / 5 : ℝ) * Real.sin x3 - (2 / 5 : ℝ) * Real.cos x3) *
        ((2 / 5 : ℝ) * Real.cos x2 - (4 / 5 : ℝ) * Real.sin x2) :=
    mul_lt_mul' hf1_lo.le hf2_lo (by norm_num) (by linarith)
  have hnum_hi :
      ((4 / 5 : ℝ) * Real.sin x3 - (2 / 5 : ℝ) * Real.cos x3) *
        ((2 / 5 : ℝ) * Real.cos x2 - (4 / 5 : ℝ) * Real.sin x2) < 0.14663 * 0.04004 :=
    mul_lt_mul'' hf1_hi hf2_hi (by linarith) (by linarith)
  have hlb_lo : 0.00296 < lb := by rw [hlb_eq, lt_div_iff₀ (by linarith)]; linarith
  have hlb_hi : lb < 0.00297 := by rw [hlb_eq, div_lt_iff₀ (by linarith)]; linarith
  refine ⟨hU_ne, he_U, hsec_lo, hsec_hi, hlb_lo, hlb_hi, fun θ hθ ↦ lt_of_lt_of_le hlb_hi ?_⟩
  linarith

end Papers.arxiv_2206_00572
