module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Ju, Xiao Li, Zhonghua Qiao,
   "Stabilized Exponential-SAV Schemes Preserving Energy Dissipation Law and Maximum Bound
   Principle for The Allen–Cahn Type Equations", arXiv:2203.06829 (arXiv:2203.06829v2),
   https://arxiv.org/abs/2203.06829, DOI: https://doi.org/10.1007/s10915-022-01921-9. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian2D
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Algebra.Order.Star.Real

/-!
# Two-Dimensional Periodic Spatial Discretization for Allen–Cahn Equations

Spatial finite-difference infrastructure on the 2D periodic mesh `ZMod M × ZMod M` over
`Ω = (0, L) × (0, L)` for `sESAV_MBP_rev1.tex`.

## Main declarations

* **Mesh, nodal restriction, and discrete Hilbert/sup norms**:
  `meshStep`, `gridPoint`, `gridRestrict`,
  `gridRestrict_add_one_fst`, `gridRestrict_sub_one_fst`,
  `gridRestrict_add_one_snd`, `gridRestrict_sub_one_snd`,
  `sum_gridRestrict_eq_sum_Icc`, `abs_apply_le_norm`,
  `norm_grid_le_iff`, `norm_gridRestrict_le`,
  `discreteInner`, `discreteL2Norm`,
  `discreteVecInner`, `discreteVecL2Norm`,
  `discreteTimeDiff`, `discreteMidpoint`.
* **Discrete Laplacian, forward gradient, summation by parts, and discrete energies**:
  `discreteLaplacianMatrix`, `discreteLaplacian`,
  `discreteGrad`, `discreteInner_discreteLaplacian_right`,
  `discreteInner_discreteLaplacian_sub`,
  `discreteInner_discreteLaplacian_midpoint_sub`,
  `discretePotentialEnergy`, `discreteAllenCahnEnergy`,
  `discreteSplitPotentialEnergy`,
  `discretePotentialEnergy_ge_neg`.
* **SPD resolvent, Lemma 1, and exact 2D matrix `∞`-norm**:
  `posDef_smul_one_sub_smul_discreteLaplacianMatrix`,
  `isUnit_smul_one_sub_smul_discreteLaplacianMatrix`,
  `norm_inv_smul_one_sub_smul_discreteLaplacianMatrix_mulVec_le`,
  `norm_inv_smul_one_sub_smul_discreteLaplacianMatrix_le`,
  `norm_inv_smul_one_sub_discreteLaplacianMatrix_le`,
  `norm_smul_one_add_sq_smul_discreteLaplacianMatrix_eq`,
  `norm_smul_one_add_sq_smul_discreteLaplacianMatrix_of_lt`.
* **Discrete periodic Poincaré and Lipschitz gradient inequalities**:
  `discreteMean`, `discreteL2Norm_sub_discreteMean_le`,
  `discreteVecL2Norm_discreteGrad_le_discreteLaplacian`,
  `discreteVecL2Norm_discreteGrad_comp_le`.
* **Non-vacuity and sharpness witnesses on `ZMod 3 × ZMod 3`**:
  `norm_inv_smul_one_sub_discreteLaplacianMatrix_one_three`,
  `norm_two_sq_div_meshStep_add_discreteLaplacianMatrix_one_three`.

## Source correspondence

* `sESAV_MBP_rev1.tex`:
  * Section 2.1: mesh `Ω_h`, inner products, norms, summation by parts.
  * Lemma 1 (`sESAV_MBP_rev1.tex`, line 340):
    `norm_inv_smul_one_sub_discreteLaplacianMatrix_le`.
  * Discrete Allen–Cahn energy (Eq. (2.2), line 367):
    `discreteAllenCahnEnergy`.
  * Discrete periodic Poincaré inequality (used in Lemma 3, line 858):
    `discreteL2Norm_sub_discreteMean_le`,
    `discreteVecL2Norm_discreteGrad_le_discreteLaplacian`.
  * Consistency and periodic trapezoidal quadrature bounds live in the companion module
    `Papers/arxiv_2203_06829/SpatialConsistency.lean`.

## Formalization Notes

In `sESAV_MBP_rev1.tex` line 1424 (proof of Theorem 3.5), the authors claim
`‖c I + ε² Δ_h‖_∞ = c` under the 1D threshold `c ≥ 2 ε² / h²`. On the 2D periodic mesh (`M ≥ 3`),
the five-point Laplacian has diagonal `-4 / h²` and four off-diagonal entries `+1 / h²`, so
`‖c I + ε² Δ_h‖_∞ = c` holds for `c ≥ 4 ε² / h²`
(`norm_smul_one_add_sq_smul_discreteLaplacianMatrix_eq`), whereas for
`c < 4 ε² / h²` one has `‖c I + ε² Δ_h‖_∞ = 8 ε² / h² - c`
(`norm_smul_one_add_sq_smul_discreteLaplacianMatrix_of_lt`), strictly exceeding
`c` at `c = 2 ε² / h²`
(`norm_two_sq_div_meshStep_add_discreteLaplacianMatrix_one_three`).
-/

public section

open scoped BigOperators Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2203_06829

/-! ### 1. 2D Periodic Mesh, Nodal Restriction, Discrete Inner Products, and Norms -/

section MeshAndNorms

/-- Uniform spatial mesh step size `h = L / M` partitioning `(0, L)²` into `M × M` cells. -/
@[expose]
noncomputable def meshStep (L : ℝ) (M : ℕ) : ℝ := L / (M : ℝ)

theorem meshStep_def (L : ℝ) (M : ℕ) : meshStep L M = L / (M : ℝ) := rfl

theorem meshStep_pos {L : ℝ} {M : ℕ} [NeZero M] (hL : 0 < L) : 0 < meshStep L M :=
  div_pos hL (Nat.cast_pos.mpr (NeZero.pos M))

theorem meshStep_nonneg {L : ℝ} {M : ℕ} (hL : 0 ≤ L) : 0 ≤ meshStep L M :=
  div_nonneg hL (Nat.cast_nonneg M)

theorem meshStep_ne_zero {L : ℝ} {M : ℕ} [NeZero M] (hL : L ≠ 0) : meshStep L M ≠ 0 :=
  div_ne_zero hL (Nat.cast_ne_zero.mpr (NeZero.ne M))

@[simp]
theorem mul_meshStep (L : ℝ) (M : ℕ) [NeZero M] : (M : ℝ) * meshStep L M = L :=
  mul_div_cancel₀ L (Nat.cast_ne_zero.mpr (NeZero.ne M))

@[simp]
theorem sq_mul_meshStep_sq (L : ℝ) (M : ℕ) [NeZero M] :
    (M : ℝ) ^ 2 * (meshStep L M) ^ 2 = L ^ 2 := by rw [← mul_pow, mul_meshStep]

/-- Physical coordinates `((p.1.val : ℝ) * h, (p.2.val : ℝ) * h)` of a 2D periodic grid node. -/
@[expose]
noncomputable def gridPoint (L : ℝ) (M : ℕ) (p : ZMod M × ZMod M) : ℝ × ℝ :=
  ((p.1.val : ℝ) * meshStep L M, (p.2.val : ℝ) * meshStep L M)

theorem gridPoint_def (L : ℝ) (M : ℕ) (p : ZMod M × ZMod M) :
    gridPoint L M p = ((p.1.val : ℝ) * meshStep L M, (p.2.val : ℝ) * meshStep L M) := rfl

@[simp, grind =]
theorem gridPoint_fst (L : ℝ) (M : ℕ) (p : ZMod M × ZMod M) :
    (gridPoint L M p).1 = (p.1.val : ℝ) * meshStep L M := rfl

@[simp, grind =]
theorem gridPoint_snd (L : ℝ) (M : ℕ) (p : ZMod M × ZMod M) :
    (gridPoint L M p).2 = (p.2.val : ℝ) * meshStep L M := rfl

@[simp]
theorem gridPoint_zero (L : ℝ) (M : ℕ) : gridPoint L M 0 = (0, 0) := by
  ext <;> simp [gridPoint_def]

/-- Nodal projection `(I_h φ)_p = φ (gridPoint L M p)` onto `ZMod M × ZMod M`. -/
@[expose]
noncomputable def gridRestrict (L : ℝ) (M : ℕ) (φ : ℝ × ℝ → ℝ) (p : ZMod M × ZMod M) : ℝ :=
  φ (gridPoint L M p)

theorem gridRestrict_def (L : ℝ) (M : ℕ) (φ : ℝ × ℝ → ℝ) :
    gridRestrict L M φ = fun p ↦ φ (gridPoint L M p) := rfl

@[simp, grind =]
theorem gridRestrict_apply (L : ℝ) (M : ℕ) (φ : ℝ × ℝ → ℝ) (p : ZMod M × ZMod M) :
    gridRestrict L M φ p = φ (gridPoint L M p) := rfl

@[simp]
theorem gridRestrict_const (L : ℝ) (M : ℕ) (c : ℝ) :
    gridRestrict L M (fun _ ↦ c) = fun _ ↦ c := rfl

theorem gridRestrict_add (L : ℝ) (M : ℕ) (φ ψ : ℝ × ℝ → ℝ) :
    gridRestrict L M (fun x ↦ φ x + ψ x) = gridRestrict L M φ + gridRestrict L M ψ := rfl

theorem gridRestrict_sub (L : ℝ) (M : ℕ) (φ ψ : ℝ × ℝ → ℝ) :
    gridRestrict L M (fun x ↦ φ x - ψ x) = gridRestrict L M φ - gridRestrict L M ψ := rfl

theorem gridRestrict_smul (L : ℝ) (M : ℕ) (c : ℝ) (φ : ℝ × ℝ → ℝ) :
    gridRestrict L M (fun x ↦ c * φ x) = c • gridRestrict L M φ := rfl

theorem gridRestrict_comp (L : ℝ) (M : ℕ) (g : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) :
    (fun p ↦ g (gridRestrict L M φ p)) = gridRestrict L M (fun x ↦ g (φ x)) := rfl
private lemma periodic1D_zmod_add_one {L : ℝ} {M : ℕ} [NeZero M] {g : ℝ → ℝ}
    (hg : ∀ x : ℝ, g (x + L) = g x) (i : ZMod M) :
    g (((i + 1).val : ℝ) * meshStep L M) = g ((i.val : ℝ) * meshStep L M + meshStep L M) := by
  have hcast : ((i.val + 1 : ℕ) : ZMod M) = i + 1 := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  have hval : (i + 1).val = (i.val + 1) % M := by rw [← hcast, ZMod.val_natCast]
  have hlt : i.val < M := ZMod.val_lt i
  by_cases hlt1 : i.val + 1 < M
  · rw [hval, Nat.mod_eq_of_lt hlt1, Nat.cast_add, Nat.cast_one, add_one_mul]
  · have heq : i.val + 1 = M := by omega
    rw [hval, heq, Nat.mod_self, Nat.cast_zero, zero_mul]
    have hstep : (i.val : ℝ) * meshStep L M + meshStep L M = 0 + L := by
      calc (i.val : ℝ) * meshStep L M + meshStep L M
          = ((i.val + 1 : ℕ) : ℝ) * meshStep L M := by push_cast; ring
        _ = 0 + L := by rw [heq, mul_meshStep, zero_add]
    rw [hstep, hg 0]
private lemma periodic1D_zmod_sub_one {L : ℝ} {M : ℕ} [NeZero M] {g : ℝ → ℝ}
    (hg : ∀ x : ℝ, g (x + L) = g x) (i : ZMod M) :
    g (((i - 1).val : ℝ) * meshStep L M) = g ((i.val : ℝ) * meshStep L M - meshStep L M) := by
  have hpos : 0 < M := NeZero.pos M
  by_cases hi0 : i.val = 0
  · have hi : i = 0 := by rw [← ZMod.natCast_zmod_val i, hi0, Nat.cast_zero]
    have hcast : ((M - 1 : ℕ) : ZMod M) = i - 1 := by
      rw [hi, zero_sub]; apply eq_neg_of_add_eq_zero_left
      have hm : (M - 1) + 1 = M := by omega
      calc ((M - 1 : ℕ) : ZMod M) + 1 = (((M - 1) + 1 : ℕ) : ZMod M) := by push_cast; rfl
        _ = 0 := by rw [hm, ZMod.natCast_self]
    have hval : (i - 1).val = M - 1 := by rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
    rw [hval, hi0, Nat.cast_zero, zero_mul, zero_sub, Nat.cast_sub hpos, Nat.cast_one]
    have hstep : ((M : ℝ) - 1) * meshStep L M = -meshStep L M + L := by
      calc ((M : ℝ) - 1) * meshStep L M = (M : ℝ) * meshStep L M - meshStep L M := by ring
        _ = -meshStep L M + L := by rw [mul_meshStep]; ring
    rw [hstep, hg (-meshStep L M)]
  · have hi1 : 1 ≤ i.val := by omega
    have hcast : ((i.val - 1 : ℕ) : ZMod M) = i - 1 := by
      apply eq_sub_of_add_eq
      have hm : (i.val - 1) + 1 = i.val := by omega
      calc ((i.val - 1 : ℕ) : ZMod M) + 1 = (((i.val - 1) + 1 : ℕ) : ZMod M) := by push_cast; rfl
        _ = i := by rw [hm, ZMod.natCast_zmod_val]
    have hlt : i.val - 1 < M := by have := ZMod.val_lt i; omega
    have hval : (i - 1).val = i.val - 1 := by rw [← hcast, ZMod.val_natCast_of_lt hlt]
    rw [hval, Nat.cast_sub hi1, Nat.cast_one, sub_one_mul]

/-- Periodic forward shift in the first grid coordinate for `gridRestrict`. -/
theorem gridRestrict_add_one_fst {L : ℝ} {M : ℕ} [NeZero M] {φ : ℝ × ℝ → ℝ}
    (hper : ∀ x y : ℝ, φ (x + L, y) = φ (x, y) ∧ φ (x, y + L) = φ (x, y))
    (p : ZMod M × ZMod M) :
    gridRestrict L M φ (p.1 + 1, p.2) =
      φ ((gridPoint L M p).1 + meshStep L M, (gridPoint L M p).2) :=
  periodic1D_zmod_add_one (L := L) (M := M) (g := fun x ↦ φ (x, (gridPoint L M p).2))
    (fun x ↦ (hper x (gridPoint L M p).2).1) p.1

/-- Periodic backward shift in the first grid coordinate for `gridRestrict`. -/
theorem gridRestrict_sub_one_fst {L : ℝ} {M : ℕ} [NeZero M] {φ : ℝ × ℝ → ℝ}
    (hper : ∀ x y : ℝ, φ (x + L, y) = φ (x, y) ∧ φ (x, y + L) = φ (x, y))
    (p : ZMod M × ZMod M) :
    gridRestrict L M φ (p.1 - 1, p.2) =
      φ ((gridPoint L M p).1 - meshStep L M, (gridPoint L M p).2) :=
  periodic1D_zmod_sub_one (L := L) (M := M) (g := fun x ↦ φ (x, (gridPoint L M p).2))
    (fun x ↦ (hper x (gridPoint L M p).2).1) p.1

/-- Periodic forward shift in the second grid coordinate for `gridRestrict`. -/
theorem gridRestrict_add_one_snd {L : ℝ} {M : ℕ} [NeZero M] {φ : ℝ × ℝ → ℝ}
    (hper : ∀ x y : ℝ, φ (x + L, y) = φ (x, y) ∧ φ (x, y + L) = φ (x, y))
    (p : ZMod M × ZMod M) :
    gridRestrict L M φ (p.1, p.2 + 1) =
      φ ((gridPoint L M p).1, (gridPoint L M p).2 + meshStep L M) :=
  periodic1D_zmod_add_one (L := L) (M := M) (g := fun y ↦ φ ((gridPoint L M p).1, y))
    (fun y ↦ (hper (gridPoint L M p).1 y).2) p.2

/-- Periodic backward shift in the second grid coordinate for `gridRestrict`. -/
theorem gridRestrict_sub_one_snd {L : ℝ} {M : ℕ} [NeZero M] {φ : ℝ × ℝ → ℝ}
    (hper : ∀ x y : ℝ, φ (x + L, y) = φ (x, y) ∧ φ (x, y + L) = φ (x, y))
    (p : ZMod M × ZMod M) :
    gridRestrict L M φ (p.1, p.2 - 1) =
      φ ((gridPoint L M p).1, (gridPoint L M p).2 - meshStep L M) :=
  periodic1D_zmod_sub_one (L := L) (M := M) (g := fun y ↦ φ ((gridPoint L M p).1, y))
    (fun y ↦ (hper (gridPoint L M p).1 y).2) p.2

theorem sum_zmod_eq_sum_range (M : ℕ) [NeZero M] (g : ℕ → ℝ) :
    ∑ i : ZMod M, g i.val = ∑ k ∈ Finset.range M, g k :=
  Finset.sum_bij (fun i _ ↦ i.val) (fun i _ ↦ Finset.mem_range.mpr (ZMod.val_lt i))
    (fun _ _ _ _ h ↦ ZMod.val_injective M h)
    (fun k hk ↦ ⟨(k : ZMod M), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
    (fun _ _ ↦ rfl)

theorem sum_zmod_periodic_eq_sum_Icc {L : ℝ} {M : ℕ} [NeZero M] {g : ℝ → ℝ}
    (hg : g (0 + L) = g 0) :
    ∑ i : ZMod M, g ((i.val : ℝ) * meshStep L M) =
      ∑ k ∈ Finset.Icc 1 M, g ((k : ℝ) * meshStep L M) := by
  rw [sum_zmod_eq_sum_range M (fun k : ℕ ↦ g ((k : ℝ) * meshStep L M))]
  have hpos : 1 ≤ M := NeZero.one_le
  have hr : Finset.range M = insert 0 (Finset.Ico 1 M) := by ext k; simp; omega
  have hicc : Finset.Icc 1 M = insert M (Finset.Ico 1 M) := by ext k; simp; omega
  rw [hr, hicc, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Nat.cast_zero, zero_mul,
    mul_meshStep, ← zero_add L, hg]

/-- Exact bridge between `0..M-1` indexing on `ZMod M × ZMod M` and the `1 ≤ i, j ≤ M` mesh `Ω_h`
of Section 2.1 for any `L`-periodic function `φ`. -/
theorem sum_gridRestrict_eq_sum_Icc {L : ℝ} {M : ℕ} [NeZero M] {φ : ℝ × ℝ → ℝ}
    (hper : ∀ x y : ℝ, φ (x + L, y) = φ (x, y) ∧ φ (x, y + L) = φ (x, y)) :
    ∑ p : ZMod M × ZMod M, gridRestrict L M φ p =
      ∑ i ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 1 M,
        φ ((i : ℝ) * meshStep L M, (j : ℝ) * meshStep L M) := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ i : ZMod M,
      ∑ j : ZMod M, gridRestrict L M φ (i, j) =
        ∑ j ∈ Finset.Icc 1 M, φ ((i.val : ℝ) * meshStep L M, (j : ℝ) * meshStep L M) :=
    fun i ↦ sum_zmod_periodic_eq_sum_Icc (L := L) (M := M)
      (g := fun y ↦ φ ((i.val : ℝ) * meshStep L M, y)) ((hper ((i.val : ℝ) * meshStep L M) 0).2)
  simp_rw [hinner]
  exact sum_zmod_periodic_eq_sum_Icc (L := L) (M := M)
    (g := fun x ↦ ∑ j ∈ Finset.Icc 1 M, φ (x, (j : ℝ) * meshStep L M))
    (Finset.sum_congr rfl fun j _ ↦ (hper 0 ((j : ℝ) * meshStep L M)).1)

/-- Pointwise bound `|v p| ≤ ‖v‖` for the discrete `L^∞` norm on `ZMod M × ZMod M → ℝ`. -/
theorem abs_apply_le_norm {M : ℕ} [NeZero M] (v : ZMod M × ZMod M → ℝ) (p : ZMod M × ZMod M) :
    |v p| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v p

/-- Characterization `‖v‖ ≤ r ↔ ∀ p, |v p| ≤ r` for `ZMod M × ZMod M → ℝ` (`[NeZero M]`). -/
theorem norm_grid_le_iff {M : ℕ} [NeZero M] {v : ZMod M × ZMod M → ℝ} {r : ℝ} :
    ‖v‖ ≤ r ↔ ∀ p : ZMod M × ZMod M, |v p| ≤ r := by
  refine ⟨fun h p ↦ (abs_apply_le_norm v p).trans h, fun h ↦ ?_⟩
  exact (pi_norm_le_iff_of_nonneg ((abs_nonneg (v 0)).trans (h 0))).mpr fun p ↦ by
    simpa only [Real.norm_eq_abs] using h p

/-- Pointwise bound on `φ` transfers directly to `‖gridRestrict L M φ‖ ≤ β`. -/
theorem norm_gridRestrict_le {L β : ℝ} {M : ℕ} [NeZero M] {φ : ℝ × ℝ → ℝ}
    (hφ : ∀ p : ZMod M × ZMod M, |φ (gridPoint L M p)| ≤ β) :
    ‖gridRestrict L M φ‖ ≤ β := norm_grid_le_iff.mpr hφ

/-- Discrete `L²` inner product `⟨v, w⟩ = h² ∑_p v_p w_p` on `ZMod M × ZMod M → ℝ`. -/
@[expose]
noncomputable def discreteInner (L : ℝ) (M : ℕ) [NeZero M]
    (v w : ZMod M × ZMod M → ℝ) : ℝ :=
  (meshStep L M) ^ 2 * ∑ p : ZMod M × ZMod M, v p * w p

theorem discreteInner_def (L : ℝ) (M : ℕ) [NeZero M] (v w : ZMod M × ZMod M → ℝ) :
    discreteInner L M v w = (meshStep L M) ^ 2 * ∑ p : ZMod M × ZMod M, v p * w p := rfl

/-- Discrete `L²` norm `‖v‖ = √⟨v, v⟩` on `ZMod M × ZMod M → ℝ`. -/
@[expose]
noncomputable def discreteL2Norm (L : ℝ) (M : ℕ) [NeZero M] (v : ZMod M × ZMod M → ℝ) : ℝ :=
  Real.sqrt (discreteInner L M v v)

theorem discreteL2Norm_def (L : ℝ) (M : ℕ) [NeZero M] (v : ZMod M × ZMod M → ℝ) :
    discreteL2Norm L M v = Real.sqrt (discreteInner L M v v) := rfl

/-- Discrete vector `L²` inner product `⟨V, W⟩ = ⟨V¹, W¹⟩ + ⟨V², W²⟩`. -/
@[expose]
noncomputable def discreteVecInner (L : ℝ) (M : ℕ) [NeZero M]
    (V W : ZMod M × ZMod M → ℝ × ℝ) : ℝ :=
  discreteInner L M (fun p ↦ (V p).1) (fun p ↦ (W p).1) +
    discreteInner L M (fun p ↦ (V p).2) (fun p ↦ (W p).2)

theorem discreteVecInner_def (L : ℝ) (M : ℕ) [NeZero M] (V W : ZMod M × ZMod M → ℝ × ℝ) :
    discreteVecInner L M V W =
      discreteInner L M (fun p ↦ (V p).1) (fun p ↦ (W p).1) +
        discreteInner L M (fun p ↦ (V p).2) (fun p ↦ (W p).2) := rfl

/-- Discrete vector `L²` norm `‖V‖ = √⟨V, V⟩`. -/
@[expose]
noncomputable def discreteVecL2Norm (L : ℝ) (M : ℕ) [NeZero M]
    (V : ZMod M × ZMod M → ℝ × ℝ) : ℝ :=
  Real.sqrt (discreteVecInner L M V V)

theorem discreteVecL2Norm_def (L : ℝ) (M : ℕ) [NeZero M] (V : ZMod M × ZMod M → ℝ × ℝ) :
    discreteVecL2Norm L M V = Real.sqrt (discreteVecInner L M V V) := rfl

/-- Backward-difference time quotient `δ_t v^{n+1} = τ⁻¹ • (vNext - vCurr)`. -/
@[expose]
noncomputable def discreteTimeDiff {M : ℕ} (τ : ℝ) (vNext vCurr : ZMod M × ZMod M → ℝ) :
    ZMod M × ZMod M → ℝ := τ⁻¹ • (vNext - vCurr)

theorem discreteTimeDiff_def {M : ℕ} (τ : ℝ) (vNext vCurr : ZMod M × ZMod M → ℝ) :
    discreteTimeDiff τ vNext vCurr = τ⁻¹ • (vNext - vCurr) := rfl

@[simp, grind =]
theorem discreteTimeDiff_apply {M : ℕ} (τ : ℝ) (vNext vCurr : ZMod M × ZMod M → ℝ)
    (p : ZMod M × ZMod M) :
    discreteTimeDiff τ vNext vCurr p = (vNext p - vCurr p) / τ := by
  rw [discreteTimeDiff_def, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, inv_mul_eq_div]

/-- Crank–Nicolson temporal midpoint `v^{n+1/2} = (1 / 2) • (vNext + vCurr)`. -/
@[expose]
noncomputable def discreteMidpoint {M : ℕ} (vNext vCurr : ZMod M × ZMod M → ℝ) :
    ZMod M × ZMod M → ℝ := (1 / 2 : ℝ) • (vNext + vCurr)

theorem discreteMidpoint_def {M : ℕ} (vNext vCurr : ZMod M × ZMod M → ℝ) :
    discreteMidpoint vNext vCurr = (1 / 2 : ℝ) • (vNext + vCurr) := rfl

@[simp, grind =]
theorem discreteMidpoint_apply {M : ℕ} (vNext vCurr : ZMod M × ZMod M → ℝ)
    (p : ZMod M × ZMod M) :
    discreteMidpoint vNext vCurr p = (vNext p + vCurr p) / 2 := by
  rw [discreteMidpoint_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring

theorem discreteInner_comm {L : ℝ} {M : ℕ} [NeZero M] (v w : ZMod M × ZMod M → ℝ) :
    discreteInner L M v w = discreteInner L M w v :=
  congrArg _ (Finset.sum_congr rfl fun p _ ↦ mul_comm (v p) (w p))

@[simp]
theorem discreteInner_zero_left (L : ℝ) (M : ℕ) [NeZero M] (w : ZMod M × ZMod M → ℝ) :
    discreteInner L M 0 w = 0 := by simp [discreteInner_def]

@[simp]
theorem discreteInner_zero_right (L : ℝ) (M : ℕ) [NeZero M] (v : ZMod M × ZMod M → ℝ) :
    discreteInner L M v 0 = 0 := by simp [discreteInner_def]

theorem discreteInner_add_left (L : ℝ) (M : ℕ) [NeZero M] (u v w : ZMod M × ZMod M → ℝ) :
    discreteInner L M (u + v) w = discreteInner L M u w + discreteInner L M v w := by
  simp only [discreteInner_def, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

theorem discreteInner_add_right (L : ℝ) (M : ℕ) [NeZero M] (u v w : ZMod M × ZMod M → ℝ) :
    discreteInner L M u (v + w) = discreteInner L M u v + discreteInner L M u w := by
  simp only [discreteInner_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem discreteInner_neg_left (L : ℝ) (M : ℕ) [NeZero M] (v w : ZMod M × ZMod M → ℝ) :
    discreteInner L M (-v) w = -discreteInner L M v w := by
  simp [discreteInner_def, Finset.sum_neg_distrib]

theorem discreteInner_neg_right (L : ℝ) (M : ℕ) [NeZero M] (v w : ZMod M × ZMod M → ℝ) :
    discreteInner L M v (-w) = -discreteInner L M v w := by
  simp [discreteInner_def, Finset.sum_neg_distrib]

theorem discreteInner_sub_left (L : ℝ) (M : ℕ) [NeZero M] (u v w : ZMod M × ZMod M → ℝ) :
    discreteInner L M (u - v) w = discreteInner L M u w - discreteInner L M v w := by
  rw [sub_eq_add_neg, discreteInner_add_left, discreteInner_neg_left, sub_eq_add_neg]

theorem discreteInner_sub_right (L : ℝ) (M : ℕ) [NeZero M] (u v w : ZMod M × ZMod M → ℝ) :
    discreteInner L M u (v - w) = discreteInner L M u v - discreteInner L M u w := by
  rw [sub_eq_add_neg, discreteInner_add_right, discreteInner_neg_right, sub_eq_add_neg]

theorem discreteInner_smul_left (L : ℝ) (M : ℕ) [NeZero M] (c : ℝ)
    (v w : ZMod M × ZMod M → ℝ) :
    discreteInner L M (c • v) w = c * discreteInner L M v w := by
  simp only [discreteInner_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring

theorem discreteInner_smul_right (L : ℝ) (M : ℕ) [NeZero M] (c : ℝ)
    (v w : ZMod M × ZMod M → ℝ) :
    discreteInner L M v (c • w) = c * discreteInner L M v w := by
  rw [discreteInner_comm, discreteInner_smul_left, discreteInner_comm]

theorem discreteInner_self_nonneg (L : ℝ) (M : ℕ) [NeZero M] (v : ZMod M × ZMod M → ℝ) :
    0 ≤ discreteInner L M v v :=
  mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun p _ ↦ mul_self_nonneg (v p))

theorem discreteL2Norm_nonneg (L : ℝ) (M : ℕ) [NeZero M] (v : ZMod M × ZMod M → ℝ) :
    0 ≤ discreteL2Norm L M v := Real.sqrt_nonneg _

theorem discreteInner_self_eq_sq (L : ℝ) (M : ℕ) [NeZero M] (v : ZMod M × ZMod M → ℝ) :
    discreteInner L M v v = (discreteL2Norm L M v) ^ 2 :=
  (Real.sq_sqrt (discreteInner_self_nonneg L M v)).symm

@[simp]
theorem discreteL2Norm_zero (L : ℝ) (M : ℕ) [NeZero M] : discreteL2Norm L M 0 = 0 := by
  simp [discreteL2Norm_def]

@[simp]
theorem discreteL2Norm_neg (L : ℝ) (M : ℕ) [NeZero M] (v : ZMod M × ZMod M → ℝ) :
    discreteL2Norm L M (-v) = discreteL2Norm L M v := by
  rw [discreteL2Norm_def, discreteInner_neg_left, discreteInner_neg_right, neg_neg,
    discreteL2Norm_def]

theorem discreteL2Norm_eq_zero_iff {L : ℝ} {M : ℕ} [NeZero M] (hL : 0 < L)
    (v : ZMod M × ZMod M → ℝ) : discreteL2Norm L M v = 0 ↔ v = 0 := by
  rw [discreteL2Norm_def, Real.sqrt_eq_zero (discreteInner_self_nonneg L M v), discreteInner_def,
    mul_eq_zero, sq_eq_zero_iff]
  simp only [(meshStep_pos hL).ne', false_or,
    Finset.sum_eq_zero_iff_of_nonneg (fun p _ ↦ mul_self_nonneg (v p))]
  exact ⟨fun h ↦ funext fun p ↦ mul_self_eq_zero.mp (h p (Finset.mem_univ p)),
    fun hv p _ ↦ by simp [hv]⟩

@[simp]
theorem discreteInner_one_one (L : ℝ) (M : ℕ) [NeZero M] :
    discreteInner L M (fun _ ↦ 1) (fun _ ↦ 1) = L ^ 2 := by
  rw [discreteInner_def]
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card,
    nsmul_eq_mul]
  calc (meshStep L M) ^ 2 * ((M * M : ℕ) : ℝ)
      = (M : ℝ) ^ 2 * (meshStep L M) ^ 2 := by push_cast; ring
    _ = L ^ 2 := sq_mul_meshStep_sq L M

theorem discreteL2Norm_const {L : ℝ} {M : ℕ} [NeZero M] (hL : 0 ≤ L) (c : ℝ) :
    discreteL2Norm L M (fun _ ↦ c) = L * |c| := by
  have hc : (fun _ : ZMod M × ZMod M ↦ c) = c • (fun _ ↦ (1 : ℝ)) := by ext; simp
  rw [discreteL2Norm_def, hc, discreteInner_smul_left, discreteInner_smul_right,
    discreteInner_one_one]
  calc Real.sqrt (c * (c * L ^ 2)) = Real.sqrt (L ^ 2) * Real.sqrt (c ^ 2) := by
        rw [← Real.sqrt_mul (sq_nonneg L)]; ring_nf
    _ = L * |c| := by rw [Real.sqrt_sq hL, Real.sqrt_sq_eq_abs]

theorem discreteL2Norm_smul (L : ℝ) (M : ℕ) [NeZero M] (c : ℝ) (v : ZMod M × ZMod M → ℝ) :
    discreteL2Norm L M (c • v) = |c| * discreteL2Norm L M v := by
  rw [discreteL2Norm_def, discreteInner_smul_left, discreteInner_smul_right, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, discreteL2Norm_def]

/-- Discrete Cauchy–Schwarz inequality `|⟨v, w⟩| ≤ ‖v‖ * ‖w‖`. -/
theorem abs_discreteInner_le (L : ℝ) (M : ℕ) [NeZero M] (v w : ZMod M × ZMod M → ℝ) :
    |discreteInner L M v w| ≤ discreteL2Norm L M v * discreteL2Norm L M w := by
  rw [discreteInner_def, abs_mul, abs_of_nonneg (sq_nonneg (meshStep L M)), discreteL2Norm_def,
    discreteL2Norm_def, ← Real.sqrt_mul (discreteInner_self_nonneg L M v)]
  apply Real.le_sqrt_of_sq_le
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w
  simp only [discreteInner_def, ← sq]
  calc ((meshStep L M) ^ 2 * |∑ p, v p * w p|) ^ 2
      = ((meshStep L M) ^ 2) ^ 2 * (∑ p, v p * w p) ^ 2 := by rw [mul_pow, sq_abs]
    _ ≤ ((meshStep L M) ^ 2) ^ 2 * ((∑ p, v p ^ 2) * (∑ p, w p ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = ((meshStep L M) ^ 2 * ∑ p, v p ^ 2) * ((meshStep L M) ^ 2 * ∑ p, w p ^ 2) := by ring

theorem discreteL2Norm_add_le (L : ℝ) (M : ℕ) [NeZero M] (v w : ZMod M × ZMod M → ℝ) :
    discreteL2Norm L M (v + w) ≤ discreteL2Norm L M v + discreteL2Norm L M w := by
  rw [← Real.sqrt_sq (add_nonneg (discreteL2Norm_nonneg L M v) (discreteL2Norm_nonneg L M w)),
    discreteL2Norm_def]
  apply Real.sqrt_le_sqrt
  rw [discreteInner_add_left, discreteInner_add_right, discreteInner_add_right,
    discreteInner_self_eq_sq, discreteInner_self_eq_sq, discreteInner_comm w v]
  linarith [(le_abs_self _).trans (abs_discreteInner_le L M v w)]

theorem discreteL2Norm_sub_le (L : ℝ) (M : ℕ) [NeZero M] (v w : ZMod M × ZMod M → ℝ) :
    discreteL2Norm L M (v - w) ≤ discreteL2Norm L M v + discreteL2Norm L M w := by
  simpa only [sub_eq_add_neg, discreteL2Norm_neg] using discreteL2Norm_add_le L M v (-w)

theorem abs_discreteL2Norm_sub_le (L : ℝ) (M : ℕ) [NeZero M] (v w : ZMod M × ZMod M → ℝ) :
    |discreteL2Norm L M v - discreteL2Norm L M w| ≤ discreteL2Norm L M (v - w) := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h := discreteL2Norm_add_le L M (v - w) w; rw [sub_add_cancel] at h; linarith
  · have h := discreteL2Norm_add_le L M (w - v) v; rw [sub_add_cancel] at h
    have hrev : discreteL2Norm L M (w - v) = discreteL2Norm L M (v - w) := by
      rw [← neg_sub, discreteL2Norm_neg]
    linarith

/-- Scalar polarization `2 ⟨vNext - vCurr, vNext⟩ = ‖vNext‖² - ‖vCurr‖² + ‖vNext - vCurr‖²`. -/
theorem two_mul_discreteInner_sub_left (L : ℝ) (M : ℕ) [NeZero M]
    (vNext vCurr : ZMod M × ZMod M → ℝ) :
    2 * discreteInner L M (vNext - vCurr) vNext =
      (discreteL2Norm L M vNext) ^ 2 - (discreteL2Norm L M vCurr) ^ 2 +
        (discreteL2Norm L M (vNext - vCurr)) ^ 2 := by
  simp only [← discreteInner_self_eq_sq, discreteInner_sub_left, discreteInner_sub_right]
  rw [discreteInner_comm vCurr vNext]; ring

/-- Midpoint scalar polarization `2 ⟨vNext - vCurr, v^{n+1/2}⟩ = ‖vNext‖² - ‖vCurr‖²`. -/
theorem two_mul_discreteInner_sub_midpoint (L : ℝ) (M : ℕ) [NeZero M]
    (vNext vCurr : ZMod M × ZMod M → ℝ) :
    2 * discreteInner L M (vNext - vCurr) (discreteMidpoint vNext vCurr) =
      (discreteL2Norm L M vNext) ^ 2 - (discreteL2Norm L M vCurr) ^ 2 := by
  rw [discreteMidpoint_def, discreteInner_smul_right, discreteInner_add_right,
    discreteInner_sub_left, discreteInner_sub_left, discreteInner_self_eq_sq,
    discreteInner_self_eq_sq, discreteInner_comm vCurr vNext]; ring

theorem discreteVecInner_comm {L : ℝ} {M : ℕ} [NeZero M]
    (V W : ZMod M × ZMod M → ℝ × ℝ) :
    discreteVecInner L M V W = discreteVecInner L M W V := by
  rw [discreteVecInner_def, discreteVecInner_def, discreteInner_comm,
    discreteInner_comm (L := L) (M := M) (fun p ↦ (V p).2)]

theorem discreteVecInner_add_left (L : ℝ) (M : ℕ) [NeZero M]
    (U V W : ZMod M × ZMod M → ℝ × ℝ) :
    discreteVecInner L M (U + V) W = discreteVecInner L M U W + discreteVecInner L M V W := by
  simp only [discreteVecInner_def]
  change discreteInner L M ((fun p ↦ (U p).1) + (fun p ↦ (V p).1)) (fun p ↦ (W p).1) +
      discreteInner L M ((fun p ↦ (U p).2) + (fun p ↦ (V p).2)) (fun p ↦ (W p).2) = _
  rw [discreteInner_add_left, discreteInner_add_left]; ring

theorem discreteVecInner_add_right (L : ℝ) (M : ℕ) [NeZero M]
    (U V W : ZMod M × ZMod M → ℝ × ℝ) :
    discreteVecInner L M U (V + W) = discreteVecInner L M U V + discreteVecInner L M U W := by
  rw [discreteVecInner_comm, discreteVecInner_add_left, discreteVecInner_comm V U,
    discreteVecInner_comm W U]

theorem discreteVecInner_neg_left (L : ℝ) (M : ℕ) [NeZero M]
    (V W : ZMod M × ZMod M → ℝ × ℝ) :
    discreteVecInner L M (-V) W = -discreteVecInner L M V W := by
  simp only [discreteVecInner_def]
  change discreteInner L M (-(fun p ↦ (V p).1)) (fun p ↦ (W p).1) +
      discreteInner L M (-(fun p ↦ (V p).2)) (fun p ↦ (W p).2) = _
  rw [discreteInner_neg_left, discreteInner_neg_left]; ring

theorem discreteVecInner_neg_right (L : ℝ) (M : ℕ) [NeZero M]
    (V W : ZMod M × ZMod M → ℝ × ℝ) :
    discreteVecInner L M V (-W) = -discreteVecInner L M V W := by
  rw [discreteVecInner_comm, discreteVecInner_neg_left, discreteVecInner_comm]

theorem discreteVecInner_sub_left (L : ℝ) (M : ℕ) [NeZero M]
    (U V W : ZMod M × ZMod M → ℝ × ℝ) :
    discreteVecInner L M (U - V) W = discreteVecInner L M U W - discreteVecInner L M V W := by
  rw [sub_eq_add_neg, discreteVecInner_add_left, discreteVecInner_neg_left, sub_eq_add_neg]

theorem discreteVecInner_sub_right (L : ℝ) (M : ℕ) [NeZero M]
    (U V W : ZMod M × ZMod M → ℝ × ℝ) :
    discreteVecInner L M U (V - W) = discreteVecInner L M U V - discreteVecInner L M U W := by
  rw [sub_eq_add_neg, discreteVecInner_add_right, discreteVecInner_neg_right, sub_eq_add_neg]

theorem discreteVecInner_smul_left (L : ℝ) (M : ℕ) [NeZero M] (c : ℝ)
    (V W : ZMod M × ZMod M → ℝ × ℝ) :
    discreteVecInner L M (c • V) W = c * discreteVecInner L M V W := by
  simp only [discreteVecInner_def]
  change discreteInner L M (c • fun p ↦ (V p).1) (fun p ↦ (W p).1) +
      discreteInner L M (c • fun p ↦ (V p).2) (fun p ↦ (W p).2) = _
  rw [discreteInner_smul_left, discreteInner_smul_left]; ring

theorem discreteVecInner_smul_right (L : ℝ) (M : ℕ) [NeZero M] (c : ℝ)
    (V W : ZMod M × ZMod M → ℝ × ℝ) :
    discreteVecInner L M V (c • W) = c * discreteVecInner L M V W := by
  rw [discreteVecInner_comm, discreteVecInner_smul_left, discreteVecInner_comm]

theorem discreteVecInner_self_nonneg (L : ℝ) (M : ℕ) [NeZero M]
    (V : ZMod M × ZMod M → ℝ × ℝ) : 0 ≤ discreteVecInner L M V V :=
  add_nonneg (discreteInner_self_nonneg L M _) (discreteInner_self_nonneg L M _)

theorem discreteVecL2Norm_nonneg (L : ℝ) (M : ℕ) [NeZero M]
    (V : ZMod M × ZMod M → ℝ × ℝ) : 0 ≤ discreteVecL2Norm L M V := Real.sqrt_nonneg _

theorem discreteVecInner_self_eq_sq (L : ℝ) (M : ℕ) [NeZero M]
    (V : ZMod M × ZMod M → ℝ × ℝ) :
    discreteVecInner L M V V = (discreteVecL2Norm L M V) ^ 2 :=
  (Real.sq_sqrt (discreteVecInner_self_nonneg L M V)).symm

@[simp]
theorem discreteVecL2Norm_zero (L : ℝ) (M : ℕ) [NeZero M] : discreteVecL2Norm L M 0 = 0 := by
  rw [discreteVecL2Norm_def, discreteVecInner_def]
  change Real.sqrt (discreteInner L M 0 0 + discreteInner L M 0 0) = 0; simp

@[simp]
theorem discreteVecL2Norm_neg (L : ℝ) (M : ℕ) [NeZero M] (V : ZMod M × ZMod M → ℝ × ℝ) :
    discreteVecL2Norm L M (-V) = discreteVecL2Norm L M V := by
  rw [discreteVecL2Norm_def, discreteVecInner_neg_left, discreteVecInner_neg_right, neg_neg,
    discreteVecL2Norm_def]

theorem discreteVecL2Norm_smul (L : ℝ) (M : ℕ) [NeZero M] (c : ℝ)
    (V : ZMod M × ZMod M → ℝ × ℝ) :
    discreteVecL2Norm L M (c • V) = |c| * discreteVecL2Norm L M V := by
  rw [discreteVecL2Norm_def, discreteVecInner_smul_left, discreteVecInner_smul_right,
    ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, discreteVecL2Norm_def]

/-- Discrete vector Cauchy–Schwarz inequality `|⟨V, W⟩| ≤ ‖V‖ * ‖W‖`. -/
theorem abs_discreteVecInner_le (L : ℝ) (M : ℕ) [NeZero M]
    (V W : ZMod M × ZMod M → ℝ × ℝ) :
    |discreteVecInner L M V W| ≤ discreteVecL2Norm L M V * discreteVecL2Norm L M W := by
  let a1 := discreteL2Norm L M (fun p ↦ (V p).1); let a2 := discreteL2Norm L M (fun p ↦ (V p).2)
  let b1 := discreteL2Norm L M (fun p ↦ (W p).1); let b2 := discreteL2Norm L M (fun p ↦ (W p).2)
  have htri : |discreteVecInner L M V W| ≤ a1 * b1 + a2 * b2 := by
    rw [discreteVecInner_def]
    exact (abs_add_le _ _).trans (add_le_add (abs_discreteInner_le L M _ _)
      (abs_discreteInner_le L M _ _))
  rw [discreteVecL2Norm_def, discreteVecL2Norm_def,
    ← Real.sqrt_mul (discreteVecInner_self_nonneg L M V)]
  apply Real.le_sqrt_of_sq_le
  refine (pow_le_pow_left₀ (abs_nonneg _) htri 2).trans ?_
  have h2d : (a1 * b1 + a2 * b2) ^ 2 ≤ (a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2) := by
    nlinarith [sq_nonneg (a1 * b2 - a2 * b1)]
  exact h2d.trans_eq (by simp only [discreteVecInner_def, discreteInner_self_eq_sq, a1, a2, b1, b2])

theorem discreteVecL2Norm_add_le (L : ℝ) (M : ℕ) [NeZero M]
    (V W : ZMod M × ZMod M → ℝ × ℝ) :
    discreteVecL2Norm L M (V + W) ≤ discreteVecL2Norm L M V + discreteVecL2Norm L M W := by
  rw [← Real.sqrt_sq (add_nonneg (discreteVecL2Norm_nonneg L M V) (discreteVecL2Norm_nonneg L M W)),
    discreteVecL2Norm_def]
  apply Real.sqrt_le_sqrt
  rw [discreteVecInner_add_left, discreteVecInner_add_right, discreteVecInner_add_right,
    discreteVecInner_self_eq_sq, discreteVecInner_self_eq_sq, discreteVecInner_comm W V]
  linarith [(le_abs_self _).trans (abs_discreteVecInner_le L M V W)]

theorem discreteVecL2Norm_sub_le (L : ℝ) (M : ℕ) [NeZero M]
    (V W : ZMod M × ZMod M → ℝ × ℝ) :
    discreteVecL2Norm L M (V - W) ≤ discreteVecL2Norm L M V + discreteVecL2Norm L M W := by
  simpa only [sub_eq_add_neg, discreteVecL2Norm_neg] using discreteVecL2Norm_add_le L M V (-W)

theorem abs_discreteVecL2Norm_sub_le (L : ℝ) (M : ℕ) [NeZero M]
    (V W : ZMod M × ZMod M → ℝ × ℝ) :
    |discreteVecL2Norm L M V - discreteVecL2Norm L M W| ≤ discreteVecL2Norm L M (V - W) := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h := discreteVecL2Norm_add_le L M (V - W) W; rw [sub_add_cancel] at h; linarith
  · have h := discreteVecL2Norm_add_le L M (W - V) V; rw [sub_add_cancel] at h
    have hrev : discreteVecL2Norm L M (W - V) = discreteVecL2Norm L M (V - W) := by
      rw [← neg_sub, discreteVecL2Norm_neg]
    linarith

/-- Discrete `L²`-by-`L^∞` comparison `‖v‖_{L²} ≤ L * ‖v‖_∞` for `0 ≤ L`. -/
theorem discreteL2Norm_le_mul_norm {L : ℝ} {M : ℕ} [NeZero M] (hL : 0 ≤ L)
    (v : ZMod M × ZMod M → ℝ) : discreteL2Norm L M v ≤ L * ‖v‖ := by
  rw [← Real.sqrt_sq (mul_nonneg hL (norm_nonneg v)), discreteL2Norm_def]
  apply Real.sqrt_le_sqrt
  have hsum : ∑ p : ZMod M × ZMod M, v p * v p ≤ ∑ _p : ZMod M × ZMod M, ‖v‖ ^ 2 :=
    Finset.sum_le_sum fun p _ ↦ by
      calc v p * v p = |v p| ^ 2 := by rw [sq_abs]; ring
        _ ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_norm v p) 2
  rw [discreteInner_def]
  calc (meshStep L M) ^ 2 * ∑ p : ZMod M × ZMod M, v p * v p
      ≤ (meshStep L M) ^ 2 * ∑ _p : ZMod M × ZMod M, ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = ((M : ℝ) ^ 2 * (meshStep L M) ^ 2) * ‖v‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
        push_cast; ring
    _ = (L * ‖v‖) ^ 2 := by rw [sq_mul_meshStep_sq]; ring

/-- Discrete vector `L²`-by-`L^∞` comparison `‖V‖_{L²} ≤ √2 * L * ‖V‖_∞` for `0 ≤ L`. -/
theorem discreteVecL2Norm_le_sqrt_two_mul_norm {L : ℝ} {M : ℕ} [NeZero M] (hL : 0 ≤ L)
    (V : ZMod M × ZMod M → ℝ × ℝ) : discreteVecL2Norm L M V ≤ Real.sqrt 2 * L * ‖V‖ := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 2 * L * ‖V‖), discreteVecL2Norm_def,
    discreteVecInner_def, discreteInner_self_eq_sq, discreteInner_self_eq_sq]
  apply Real.sqrt_le_sqrt
  have h1 : discreteL2Norm L M (fun p ↦ (V p).1) ≤ L * ‖V‖ :=
    (discreteL2Norm_le_mul_norm hL _).trans (mul_le_mul_of_nonneg_left
      (norm_grid_le_iff.mpr fun p ↦ (le_max_left _ _).trans (norm_le_pi_norm V p)) hL)
  have h2 : discreteL2Norm L M (fun p ↦ (V p).2) ≤ L * ‖V‖ :=
    (discreteL2Norm_le_mul_norm hL _).trans (mul_le_mul_of_nonneg_left
      (norm_grid_le_iff.mpr fun p ↦ (le_max_right _ _).trans (norm_le_pi_norm V p)) hL)
  have hsq1 := pow_le_pow_left₀ (discreteL2Norm_nonneg L M _) h1 2
  have hsq2 := pow_le_pow_left₀ (discreteL2Norm_nonneg L M _) h2 2
  have htwo : (Real.sqrt 2 * L * ‖V‖) ^ 2 = 2 * (L * ‖V‖) ^ 2 := by
    calc (Real.sqrt 2 * L * ‖V‖) ^ 2 = (Real.sqrt 2) ^ 2 * (L * ‖V‖) ^ 2 := by ring
      _ = 2 * (L * ‖V‖) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
  linarith

/-- Two-dimensional discrete inverse inequality `‖v‖_∞ ≤ h⁻¹ * ‖v‖_{L²}` for `0 < L`. -/
theorem norm_le_inv_meshStep_mul_discreteL2Norm {L : ℝ} {M : ℕ} [NeZero M] (hL : 0 < L)
    (v : ZMod M × ZMod M → ℝ) : ‖v‖ ≤ (meshStep L M)⁻¹ * discreteL2Norm L M v := by
  have hh : 0 < meshStep L M := meshStep_pos hL
  refine norm_grid_le_iff.mpr fun p ↦ (le_inv_mul_iff₀ hh).mpr ?_
  have hterm : (meshStep L M) ^ 2 * v p ^ 2 ≤ discreteInner L M v v := by
    rw [discreteInner_def]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    simpa only [sq] using Finset.single_le_sum (f := fun q ↦ v q * v q)
      (fun q _ ↦ mul_self_nonneg (v q)) (Finset.mem_univ p)
  have hsqrt := Real.sqrt_le_sqrt hterm
  rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hh.le, Real.sqrt_sq_eq_abs,
    ← discreteL2Norm_def] at hsqrt

end MeshAndNorms

/-! ### 2. Discrete Laplacian, Gradient, Summation by Parts, and Discrete Energies -/

section DiscreteOperatorsAndEnergies

/-- The scaled 2D periodic discrete Laplacian matrix `Δ_h = -h⁻² L_{2D}` on `ZMod M × ZMod M`. -/
@[expose]
noncomputable def discreteLaplacianMatrix (L : ℝ) (M : ℕ) [NeZero M] :
    Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ :=
  -((meshStep L M) ^ 2)⁻¹ • Matrix.periodicLaplacian2D M

theorem discreteLaplacianMatrix_def (L : ℝ) (M : ℕ) [NeZero M] :
    discreteLaplacianMatrix L M = -((meshStep L M) ^ 2)⁻¹ • Matrix.periodicLaplacian2D M := rfl

/-- Discrete Laplace operator `Δ_h v = discreteLaplacianMatrix L M *ᵥ v`. -/
@[expose]
noncomputable def discreteLaplacian (L : ℝ) (M : ℕ) [NeZero M]
    (v : ZMod M × ZMod M → ℝ) : ZMod M × ZMod M → ℝ :=
  discreteLaplacianMatrix L M *ᵥ v

theorem discreteLaplacian_def (L : ℝ) (M : ℕ) [NeZero M] (v : ZMod M × ZMod M → ℝ) :
    discreteLaplacian L M v = discreteLaplacianMatrix L M *ᵥ v := rfl

/-- Discrete forward gradient `∇_h v_p = ((v_{i+1,j} - v_{i,j}) / h, (v_{i,j+1} - v_{i,j}) / h)`. -/
@[expose]
noncomputable def discreteGrad (L : ℝ) (M : ℕ)
    (v : ZMod M × ZMod M → ℝ) (p : ZMod M × ZMod M) : ℝ × ℝ :=
  ((v (p.1 + 1, p.2) - v p) / meshStep L M, (v (p.1, p.2 + 1) - v p) / meshStep L M)

theorem discreteGrad_def (L : ℝ) (M : ℕ) (v : ZMod M × ZMod M → ℝ)
    (p : ZMod M × ZMod M) :
    discreteGrad L M v p =
      ((v (p.1 + 1, p.2) - v p) / meshStep L M, (v (p.1, p.2 + 1) - v p) / meshStep L M) := rfl

@[simp, grind =]
theorem discreteGrad_fst (L : ℝ) (M : ℕ) (v : ZMod M × ZMod M → ℝ)
    (p : ZMod M × ZMod M) :
    (discreteGrad L M v p).1 = (v (p.1 + 1, p.2) - v p) / meshStep L M := rfl

@[simp, grind =]
theorem discreteGrad_snd (L : ℝ) (M : ℕ) (v : ZMod M × ZMod M → ℝ)
    (p : ZMod M × ZMod M) :
    (discreteGrad L M v p).2 = (v (p.1, p.2 + 1) - v p) / meshStep L M := rfl

/-- Five-point central-difference stencil formula for `discreteLaplacian`. -/
@[simp, grind =]
theorem discreteLaplacian_apply (L : ℝ) (M : ℕ) [NeZero M] (v : ZMod M × ZMod M → ℝ)
    (i j : ZMod M) :
    discreteLaplacian L M v (i, j) =
      (v (i + 1, j) + v (i - 1, j) + v (i, j + 1) + v (i, j - 1) - 4 * v (i, j)) /
        (meshStep L M) ^ 2 := by
  rw [discreteLaplacian_def, discreteLaplacianMatrix_def, Matrix.smul_mulVec, Pi.smul_apply,
    smul_eq_mul, Matrix.periodicLaplacian2D_mulVec, div_eq_inv_mul]; ring

theorem isSymm_discreteLaplacianMatrix (L : ℝ) (M : ℕ) [NeZero M] :
    (discreteLaplacianMatrix L M).IsSymm := by
  rw [Matrix.IsSymm, discreteLaplacianMatrix_def, Matrix.transpose_smul,
    (Matrix.isSymm_periodicLaplacian2D M).eq]

@[simp]
theorem discreteLaplacian_zero (L : ℝ) (M : ℕ) [NeZero M] : discreteLaplacian L M 0 = 0 := by
  rw [discreteLaplacian_def, Matrix.mulVec_zero]

theorem discreteLaplacian_add (L : ℝ) (M : ℕ) [NeZero M] (v w : ZMod M × ZMod M → ℝ) :
    discreteLaplacian L M (v + w) = discreteLaplacian L M v + discreteLaplacian L M w := by
  rw [discreteLaplacian_def, discreteLaplacian_def, discreteLaplacian_def, Matrix.mulVec_add]

theorem discreteLaplacian_sub (L : ℝ) (M : ℕ) [NeZero M] (v w : ZMod M × ZMod M → ℝ) :
    discreteLaplacian L M (v - w) = discreteLaplacian L M v - discreteLaplacian L M w := by
  rw [discreteLaplacian_def, discreteLaplacian_def, discreteLaplacian_def, Matrix.mulVec_sub]

theorem discreteLaplacian_neg (L : ℝ) (M : ℕ) [NeZero M] (v : ZMod M × ZMod M → ℝ) :
    discreteLaplacian L M (-v) = -discreteLaplacian L M v := by
  rw [discreteLaplacian_def, discreteLaplacian_def, Matrix.mulVec_neg]

theorem discreteLaplacian_smul (L : ℝ) (M : ℕ) [NeZero M] (c : ℝ) (v : ZMod M × ZMod M → ℝ) :
    discreteLaplacian L M (c • v) = c • discreteLaplacian L M v := by
  rw [discreteLaplacian_def, discreteLaplacian_def, Matrix.mulVec_smul]

@[simp]
theorem discreteLaplacian_const (L : ℝ) (M : ℕ) [NeZero M] (c : ℝ) :
    discreteLaplacian L M (fun _ ↦ c) = 0 := by
  rw [discreteLaplacian_def, discreteLaplacianMatrix_def, Matrix.smul_mulVec,
    Matrix.periodicLaplacian2D_mulVec_const, smul_zero]

@[simp]
theorem discreteGrad_zero (L : ℝ) (M : ℕ) : discreteGrad L M 0 = 0 := by
  ext p <;> simp [discreteGrad_def]

@[simp]
theorem discreteGrad_const (L : ℝ) (M : ℕ) (c : ℝ) :
    discreteGrad L M (fun _ ↦ c) = 0 := by ext p <;> simp [discreteGrad_def]

theorem discreteGrad_add (L : ℝ) (M : ℕ) (v w : ZMod M × ZMod M → ℝ) :
    discreteGrad L M (v + w) = discreteGrad L M v + discreteGrad L M w := by
  ext p <;> simp only [discreteGrad_fst, discreteGrad_snd, Pi.add_apply, Prod.fst_add,
    Prod.snd_add] <;> ring

theorem discreteGrad_sub (L : ℝ) (M : ℕ) (v w : ZMod M × ZMod M → ℝ) :
    discreteGrad L M (v - w) = discreteGrad L M v - discreteGrad L M w := by
  ext p <;> simp only [discreteGrad_fst, discreteGrad_snd, Pi.sub_apply, Prod.fst_sub,
    Prod.snd_sub] <;> ring

theorem discreteGrad_neg (L : ℝ) (M : ℕ) (v : ZMod M × ZMod M → ℝ) :
    discreteGrad L M (-v) = -discreteGrad L M v := by
  ext p <;> simp only [discreteGrad_fst, discreteGrad_snd, Pi.neg_apply, Prod.fst_neg,
    Prod.snd_neg] <;> ring

theorem discreteGrad_smul (L : ℝ) (M : ℕ) (c : ℝ) (v : ZMod M × ZMod M → ℝ) :
    discreteGrad L M (c • v) = c • discreteGrad L M v := by
  ext p <;> simp only [discreteGrad_fst, discreteGrad_snd, Pi.smul_apply, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] <;> ring

/-- Discrete mass conservation `⟨Δ_h v, 1⟩ = 0`. -/
@[simp]
theorem discreteInner_discreteLaplacian_one_right (L : ℝ) (M : ℕ) [NeZero M]
    (v : ZMod M × ZMod M → ℝ) :
    discreteInner L M (discreteLaplacian L M v) (fun _ ↦ 1) = 0 := by
  rw [discreteInner_def, discreteLaplacian_def, discreteLaplacianMatrix_def]
  simp only [mul_one, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    Matrix.sum_periodicLaplacian2D_mulVec, mul_zero]

/-- Summation by parts on the 2D periodic mesh (`sESAV_MBP_rev1.tex`, line 314):
`⟨v, Δ_h w⟩ = -⟨∇_h v, ∇_h w⟩`. -/
theorem discreteInner_discreteLaplacian_right (L : ℝ) (M : ℕ) [NeZero M]
    (v w : ZMod M × ZMod M → ℝ) :
    discreteInner L M v (discreteLaplacian L M w) =
      -discreteVecInner L M (discreteGrad L M v) (discreteGrad L M w) := by
  by_cases hL : L = 0
  · subst hL; simp [discreteVecInner_def, discreteInner_def, meshStep_def]
  · have hh : meshStep L M ≠ 0 := meshStep_ne_zero hL
    have hh2 : (meshStep L M) ^ 2 ≠ 0 := pow_ne_zero 2 hh
    have hdot : ∑ p : ZMod M × ZMod M, v p * (Matrix.periodicLaplacian2D M *ᵥ w) p =
        ∑ p : ZMod M × ZMod M, (Matrix.periodicDiffY M *ᵥ v) p * (Matrix.periodicDiffY M *ᵥ w) p +
          ∑ p : ZMod M × ZMod M,
            (Matrix.periodicDiffX M *ᵥ v) p * (Matrix.periodicDiffX M *ᵥ w) p := by
      have hx : dotProduct v ((Matrix.periodicDiffX M)ᵀ *ᵥ (Matrix.periodicDiffX M *ᵥ w)) =
          dotProduct (Matrix.periodicDiffX M *ᵥ v) (Matrix.periodicDiffX M *ᵥ w) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      have hy : dotProduct v ((Matrix.periodicDiffY M)ᵀ *ᵥ (Matrix.periodicDiffY M *ᵥ w)) =
          dotProduct (Matrix.periodicDiffY M *ᵥ v) (Matrix.periodicDiffY M *ᵥ w) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      change dotProduct v (Matrix.periodicLaplacian2D M *ᵥ w) =
        dotProduct (Matrix.periodicDiffY M *ᵥ v) (Matrix.periodicDiffY M *ᵥ w) +
          dotProduct (Matrix.periodicDiffX M *ᵥ v) (Matrix.periodicDiffX M *ᵥ w)
      rw [Matrix.periodicLaplacian2D_def, Matrix.add_mulVec, dotProduct_add,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx, hy, add_comm]
    have hLHS : discreteInner L M v (discreteLaplacian L M w) =
        -∑ p : ZMod M × ZMod M, v p * (Matrix.periodicLaplacian2D M *ᵥ w) p := by
      rw [discreteInner_def, discreteLaplacian_def, discreteLaplacianMatrix_def, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]; field_simp [hh2]
    have hY : discreteInner L M (fun p ↦ (discreteGrad L M v p).1)
          (fun p ↦ (discreteGrad L M w p).1) =
        ∑ p : ZMod M × ZMod M,
          (Matrix.periodicDiffY M *ᵥ v) p * (Matrix.periodicDiffY M *ᵥ w) p := by
      rw [discreteInner_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
      rw [discreteGrad_fst, discreteGrad_fst, Matrix.periodicDiffY_mulVec,
        Matrix.periodicDiffY_mulVec]; field_simp [hh]
    have hX : discreteInner L M (fun p ↦ (discreteGrad L M v p).2)
          (fun p ↦ (discreteGrad L M w p).2) =
        ∑ p : ZMod M × ZMod M,
          (Matrix.periodicDiffX M *ᵥ v) p * (Matrix.periodicDiffX M *ᵥ w) p := by
      rw [discreteInner_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
      rw [discreteGrad_snd, discreteGrad_snd, Matrix.periodicDiffX_mulVec,
        Matrix.periodicDiffX_mulVec]; field_simp [hh]
    rw [hLHS, hdot, discreteVecInner_def, hY, hX]

theorem discreteInner_discreteLaplacian_left (L : ℝ) (M : ℕ) [NeZero M]
    (v w : ZMod M × ZMod M → ℝ) :
    discreteInner L M (discreteLaplacian L M v) w =
      -discreteVecInner L M (discreteGrad L M v) (discreteGrad L M w) := by
  rw [discreteInner_comm, discreteInner_discreteLaplacian_right, discreteVecInner_comm]

theorem discreteInner_discreteLaplacian_comm (L : ℝ) (M : ℕ) [NeZero M]
    (v w : ZMod M × ZMod M → ℝ) :
    discreteInner L M v (discreteLaplacian L M w) =
      discreteInner L M (discreteLaplacian L M v) w := by
  rw [discreteInner_discreteLaplacian_right, discreteInner_discreteLaplacian_left]

theorem discreteInner_discreteLaplacian_self (L : ℝ) (M : ℕ) [NeZero M]
    (v : ZMod M × ZMod M → ℝ) :
    discreteInner L M v (discreteLaplacian L M v) =
      -(discreteVecL2Norm L M (discreteGrad L M v)) ^ 2 := by
  rw [discreteInner_discreteLaplacian_right, discreteVecInner_self_eq_sq]

/-- Backward-Euler discrete Laplacian polarization identity (line 686). -/
theorem discreteInner_discreteLaplacian_sub (L : ℝ) (M : ℕ) [NeZero M]
    (vNext vCurr : ZMod M × ZMod M → ℝ) :
    discreteInner L M (discreteLaplacian L M vNext) (vNext - vCurr) =
      -(1 / 2 : ℝ) * (discreteVecL2Norm L M (discreteGrad L M vNext)) ^ 2 +
        (1 / 2 : ℝ) * (discreteVecL2Norm L M (discreteGrad L M vCurr)) ^ 2 -
        (1 / 2 : ℝ) * (discreteVecL2Norm L M (discreteGrad L M (vNext - vCurr))) ^ 2 := by
  rw [discreteInner_discreteLaplacian_left, discreteGrad_sub]
  simp only [← discreteVecInner_self_eq_sq, discreteVecInner_sub_left, discreteVecInner_sub_right]
  rw [discreteVecInner_comm (discreteGrad L M vCurr) (discreteGrad L M vNext)]; ring

/-- Crank–Nicolson discrete Laplacian polarization identity. -/
theorem discreteInner_discreteLaplacian_midpoint_sub (L : ℝ) (M : ℕ) [NeZero M]
    (vNext vCurr : ZMod M × ZMod M → ℝ) :
    discreteInner L M (discreteLaplacian L M (discreteMidpoint vNext vCurr)) (vNext - vCurr) =
      -(1 / 2 : ℝ) * (discreteVecL2Norm L M (discreteGrad L M vNext)) ^ 2 +
        (1 / 2 : ℝ) * (discreteVecL2Norm L M (discreteGrad L M vCurr)) ^ 2 := by
  rw [discreteInner_discreteLaplacian_left, discreteMidpoint_def, discreteGrad_smul,
    discreteGrad_add, discreteGrad_sub, discreteVecInner_smul_left, discreteVecInner_add_left,
    discreteVecInner_sub_right, discreteVecInner_sub_right, discreteVecInner_self_eq_sq,
    discreteVecInner_self_eq_sq,
    discreteVecInner_comm (discreteGrad L M vCurr) (discreteGrad L M vNext)]; ring

/-- Spatially discretized potential energy `E_{1h}(v) = ⟨F(v), 1⟩` (line 608). -/
@[expose]
noncomputable def discretePotentialEnergy (L : ℝ) (M : ℕ) [NeZero M]
    (F : ℝ → ℝ) (v : ZMod M × ZMod M → ℝ) : ℝ :=
  discreteInner L M (fun p ↦ F (v p)) (fun _ ↦ 1)

theorem discretePotentialEnergy_def (L : ℝ) (M : ℕ) [NeZero M]
    (F : ℝ → ℝ) (v : ZMod M × ZMod M → ℝ) :
    discretePotentialEnergy L M F v = discreteInner L M (fun p ↦ F (v p)) (fun _ ↦ 1) := rfl

/-- Spatially discretized Allen–Cahn energy `E_h(v) = (ε² / 2) ‖∇_h v‖² + ⟨F(v), 1⟩`
(Eq. (2.2), line 367). -/
@[expose]
noncomputable def discreteAllenCahnEnergy (L : ℝ) (M : ℕ) [NeZero M]
    (ε : ℝ) (F : ℝ → ℝ) (v : ZMod M × ZMod M → ℝ) : ℝ :=
  (ε ^ 2 / 2) * (discreteVecL2Norm L M (discreteGrad L M v)) ^ 2 +
    discretePotentialEnergy L M F v

theorem discreteAllenCahnEnergy_def (L : ℝ) (M : ℕ) [NeZero M]
    (ε : ℝ) (F : ℝ → ℝ) (v : ZMod M × ZMod M → ℝ) :
    discreteAllenCahnEnergy L M ε F v =
      (ε ^ 2 / 2) * (discreteVecL2Norm L M (discreteGrad L M v)) ^ 2 +
        discretePotentialEnergy L M F v := rfl

/-- Stabilized split discrete potential energy `E_{2h}(v) = ⟨F(v) - (κ / 2) v², 1⟩`. -/
@[expose]
noncomputable def discreteSplitPotentialEnergy (L : ℝ) (M : ℕ) [NeZero M]
    (κ : ℝ) (F : ℝ → ℝ) (v : ZMod M × ZMod M → ℝ) : ℝ :=
  discreteInner L M (fun p ↦ F (v p) - (κ / 2) * (v p) ^ 2) (fun _ ↦ 1)

theorem discreteSplitPotentialEnergy_def (L : ℝ) (M : ℕ) [NeZero M]
    (κ : ℝ) (F : ℝ → ℝ) (v : ZMod M × ZMod M → ℝ) :
    discreteSplitPotentialEnergy L M κ F v =
      discreteInner L M (fun p ↦ F (v p) - (κ / 2) * (v p) ^ 2) (fun _ ↦ 1) := rfl

/-- Energy-splitting identity `E_h(v) = (ε² / 2) ‖∇_h v‖² + (κ / 2) ‖v‖² + E_{2h}(v)`. -/
theorem discreteAllenCahnEnergy_eq_split (L : ℝ) (M : ℕ) [NeZero M]
    (ε κ : ℝ) (F : ℝ → ℝ) (v : ZMod M × ZMod M → ℝ) :
    discreteAllenCahnEnergy L M ε F v =
      (ε ^ 2 / 2) * (discreteVecL2Norm L M (discreteGrad L M v)) ^ 2 +
        (κ / 2) * (discreteL2Norm L M v) ^ 2 + discreteSplitPotentialEnergy L M κ F v := by
  rw [discreteAllenCahnEnergy_def, discretePotentialEnergy_def, discreteSplitPotentialEnergy_def,
    ← discreteInner_self_eq_sq, discreteInner_def, discreteInner_def, discreteInner_def]
  simp only [mul_one, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum, sq]; ring

/-- Uniform mesh-independent lower bound `-C_* ≤ E_{1h}(v)` whenever `‖v‖_∞ ≤ β` and `F` is
continuous on `[-β, β]`. -/
theorem discretePotentialEnergy_ge_neg {L β : ℝ} {M : ℕ} [NeZero M] {F : ℝ → ℝ}
    {v : ZMod M × ZMod M → ℝ} (hF : ContinuousOn F (Set.Icc (-β) β)) (hv : ‖v‖ ≤ β) :
    -(L ^ 2 * max 0 (sSup ((fun x ↦ -F x) '' Set.Icc (-β) β))) ≤
      discretePotentialEnergy L M F v := by
  let Cstar : ℝ := max 0 (sSup ((fun x ↦ -F x) '' Set.Icc (-β) β))
  have hbba : BddAbove ((fun x ↦ -F x) '' Set.Icc (-β) β) :=
    (isCompact_Icc.image_of_continuousOn hF.neg).bddAbove
  have hpt : ∀ p : ZMod M × ZMod M, -Cstar ≤ F (v p) := fun p ↦ by
    have hmem : v p ∈ Set.Icc (-β) β := abs_le.mp ((abs_apply_le_norm v p).trans hv)
    linarith [(le_csSup hbba ⟨v p, hmem, rfl⟩).trans (le_max_right 0 _)]
  have hsum : ∑ _p : ZMod M × ZMod M, (-Cstar) ≤ ∑ p : ZMod M × ZMod M, F (v p) * 1 :=
    Finset.sum_le_sum fun p _ ↦ by simpa only [mul_one] using hpt p
  have hmul := mul_le_mul_of_nonneg_left hsum (sq_nonneg (meshStep L M))
  rw [discretePotentialEnergy_def, discreteInner_def]
  refine (le_of_eq ?_).trans hmul
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
  calc -(L ^ 2 * Cstar) = -(((M : ℝ) ^ 2 * (meshStep L M) ^ 2) * Cstar) := by
        rw [sq_mul_meshStep_sq]
    _ = (meshStep L M) ^ 2 * ((M * M : ℕ) * -Cstar) := by push_cast; ring

end DiscreteOperatorsAndEnergies

/-! ### 3. SPD Invertibility, Lemma 1, and Exact 2D Matrix Infinity Norm -/

section MatrixNormsAndResolvent
private lemma linfty_opNorm_le_of_mulVec_le {M : ℕ} [NeZero M]
    {B : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ v : ZMod M × ZMod M → ℝ, ‖B *ᵥ v‖ ≤ C * ‖v‖) : ‖B‖ ≤ C := by
  classical
  rw [Matrix.linfty_opNorm_def]
  have hsup : (Finset.univ.sup fun p : ZMod M × ZMod M ↦ ∑ q : ZMod M × ZMod M, ‖B p q‖₊) ≤
      ⟨C, hC⟩ := Finset.sup_le fun p _ ↦ by
    change ((∑ q : ZMod M × ZMod M, ‖B p q‖₊ : NNReal) : ℝ) ≤ C
    rw [NNReal.coe_sum]
    let v : ZMod M × ZMod M → ℝ := fun q ↦ if 0 ≤ B p q then 1 else -1
    have hv : ‖v‖ ≤ 1 := norm_grid_le_iff.mpr fun q ↦ by dsimp only [v]; split_ifs <;> norm_num
    have hrow : ∑ q : ZMod M × ZMod M, (‖B p q‖₊ : ℝ) = (B *ᵥ v) p := by
      simp only [Matrix.mulVec, dotProduct, coe_nnNorm, Real.norm_eq_abs, v]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      split_ifs with hq
      · rw [abs_of_nonneg hq, mul_one]
      · rw [abs_of_neg (lt_of_not_ge hq)]; ring
    calc ∑ q : ZMod M × ZMod M, (‖B p q‖₊ : ℝ) = (B *ᵥ v) p := hrow
      _ ≤ ‖B *ᵥ v‖ := (le_abs_self _).trans (abs_apply_le_norm (B *ᵥ v) p)
      _ ≤ C * ‖v‖ := hB v
      _ ≤ C := by linarith [mul_le_mul_of_nonneg_left hv hC]
  exact_mod_cast hsup
private lemma linfty_opNorm_eq_of_row_abs_sum_eq {M : ℕ} [NeZero M]
    {B : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ p : ZMod M × ZMod M, ∑ q : ZMod M × ZMod M, |B p q| = C) : ‖B‖ = C := by
  rw [Matrix.linfty_opNorm_def]
  have hrow : ∀ p : ZMod M × ZMod M,
      (∑ q : ZMod M × ZMod M, ‖B p q‖₊ : NNReal) = ⟨C, hC⟩ := fun p ↦ by
    apply NNReal.eq
    change ((∑ q : ZMod M × ZMod M, ‖B p q‖₊ : NNReal) : ℝ) = C
    rw [NNReal.coe_sum]
    simpa only [coe_nnNorm, Real.norm_eq_abs] using hB p
  have hsup : (Finset.univ.sup fun p : ZMod M × ZMod M ↦ ∑ q : ZMod M × ZMod M, ‖B p q‖₊) =
      ⟨C, hC⟩ := le_antisymm (Finset.sup_le fun p _ ↦ (hrow p).le)
    ((hrow 0).symm.le.trans (Finset.le_sup (f := fun p ↦ ∑ q, ‖B p q‖₊) (Finset.mem_univ 0)))
  exact congrArg NNReal.toReal hsup

/-- Symmetric positive definiteness of `a I - c Δ_h` for `0 < L`, `0 < a`, and `0 ≤ c`. -/
theorem posDef_smul_one_sub_smul_discreteLaplacianMatrix {L a c : ℝ} {M : ℕ} [NeZero M]
    (hL : 0 < L) (ha : 0 < a) (hc : 0 ≤ c) :
    (a • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
      c • discreteLaplacianMatrix L M).PosDef := by
  have hh2 : (meshStep L M) ^ 2 ≠ 0 := pow_ne_zero 2 (meshStep_pos hL).ne'
  have hfac : a • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
        c • discreteLaplacianMatrix L M =
      a • (1 + (c / (a * (meshStep L M) ^ 2)) • Matrix.periodicLaplacian2D M) := by
    rw [discreteLaplacianMatrix_def, smul_add, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2; have ha0 : a ≠ 0 := ha.ne'; field_simp [ha0, hh2]
  rw [hfac]
  exact (Matrix.posDef_one_add_smul_periodicLaplacian2D M
    (div_nonneg hc (mul_nonneg ha.le (sq_nonneg _)))).smul ha

/-- Invertibility (`IsUnit`) of `a I - c Δ_h` for `0 < L`, `0 < a`, and `0 ≤ c`. -/
theorem isUnit_smul_one_sub_smul_discreteLaplacianMatrix {L a c : ℝ} {M : ℕ} [NeZero M]
    (hL : 0 < L) (ha : 0 < a) (hc : 0 ≤ c) :
    IsUnit (a • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
      c • discreteLaplacianMatrix L M) := by
  classical
  exact (posDef_smul_one_sub_smul_discreteLaplacianMatrix hL ha hc).isUnit
private lemma mul_norm_le_norm_smul_one_sub_smul_discreteLaplacian_mulVec
    {L a c : ℝ} {M : ℕ} [NeZero M] (hL : 0 < L) (hc : 0 ≤ c) (u : ZMod M × ZMod M → ℝ) :
    a * ‖u‖ ≤ ‖(a • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
      c • discreteLaplacianMatrix L M) *ᵥ u‖ := by
  let A := a • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
    c • discreteLaplacianMatrix L M
  have hh2 : 0 < (meshStep L M) ^ 2 := sq_pos_of_pos (meshStep_pos hL)
  have hmax_case : ∀ (w : ZMod M × ZMod M → ℝ) (p₀ : ZMod M × ZMod M),
      0 ≤ w p₀ → (∀ q : ZMod M × ZMod M, w q ≤ w p₀) → a * w p₀ ≤ ‖A *ᵥ w‖ := by
    rintro w ⟨i₀, j₀⟩ _ hwmax
    have hlap : discreteLaplacian L M w (i₀, j₀) ≤ 0 := by
      rw [discreteLaplacian_apply]
      refine div_nonpos_of_nonpos_of_nonneg ?_ hh2.le
      linarith [hwmax (i₀ + 1, j₀), hwmax (i₀ - 1, j₀), hwmax (i₀, j₀ + 1), hwmax (i₀, j₀ - 1)]
    have hAw : a * w (i₀, j₀) ≤ (A *ᵥ w) (i₀, j₀) := by
      change a * w (i₀, j₀) ≤
        ((a • (1 : Matrix _ _ ℝ) - c • discreteLaplacianMatrix L M) *ᵥ w) (i₀, j₀)
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        ← discreteLaplacian_def]
      linarith [mul_nonpos_of_nonneg_of_nonpos hc hlap]
    exact hAw.trans ((le_abs_self _).trans (abs_apply_le_norm (A *ᵥ w) (i₀, j₀)))
  obtain ⟨p₀, -, hp₀⟩ :=
    Finset.exists_max_image Finset.univ (fun q : ZMod M × ZMod M ↦ |u q|) Finset.univ_nonempty
  have hnorm : ‖u‖ = |u p₀| := le_antisymm
    (norm_grid_le_iff.mpr fun q ↦ hp₀ q (Finset.mem_univ q)) (abs_apply_le_norm u p₀)
  rw [hnorm]
  rcases le_or_gt 0 (u p₀) with hup | hup
  · rw [abs_of_nonneg hup]
    exact hmax_case u p₀ hup fun q ↦ (le_abs_self _).trans
      ((hp₀ q (Finset.mem_univ q)).trans_eq (abs_of_nonneg hup))
  · rw [abs_of_neg hup]
    have hneg := hmax_case (-u) p₀ (by simp [hup.le]) fun q ↦ by
      have hq := (neg_le_abs (u q)).trans ((hp₀ q (Finset.mem_univ q)).trans_eq (abs_of_neg hup))
      simpa only [Pi.neg_apply] using hq
    simpa only [Pi.neg_apply, Matrix.mulVec_neg, norm_neg] using hneg

/-- Discrete maximum-principle resolvent estimate for matrix-vector products:
`‖(a I - c Δ_h)⁻¹ *ᵥ b‖_∞ ≤ a⁻¹ * ‖b‖_∞` for `0 < L`, `0 < a`, and `0 ≤ c`. -/
theorem norm_inv_smul_one_sub_smul_discreteLaplacianMatrix_mulVec_le
    {L a c : ℝ} {M : ℕ} [NeZero M] (hL : 0 < L) (ha : 0 < a) (hc : 0 ≤ c)
    (b : ZMod M × ZMod M → ℝ) :
    ‖(a • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
      c • discreteLaplacianMatrix L M)⁻¹ *ᵥ b‖ ≤ a⁻¹ * ‖b‖ := by
  classical
  let A := a • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
    c • discreteLaplacianMatrix L M
  have hAdet : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (isUnit_smul_one_sub_smul_discreteLaplacianMatrix hL ha hc)
  have hmul : A *ᵥ (A⁻¹ *ᵥ b) = b := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hAdet, Matrix.one_mulVec]
  have hmp := mul_norm_le_norm_smul_one_sub_smul_discreteLaplacian_mulVec (a := a) hL hc (A⁻¹ *ᵥ b)
  change a * ‖A⁻¹ *ᵥ b‖ ≤ ‖A *ᵥ (A⁻¹ *ᵥ b)‖ at hmp
  rw [hmul] at hmp
  exact (le_inv_mul_iff₀ ha).mpr hmp

/-- Scaled discrete resolvent `L^∞` operator-norm bound:
`‖(a I - c Δ_h)⁻¹‖_∞ ≤ a⁻¹` for `0 < L`, `0 < a`, and `0 ≤ c`. -/
theorem norm_inv_smul_one_sub_smul_discreteLaplacianMatrix_le
    {L a c : ℝ} {M : ℕ} [NeZero M] (hL : 0 < L) (ha : 0 < a) (hc : 0 ≤ c) :
    ‖(a • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
      c • discreteLaplacianMatrix L M)⁻¹‖ ≤ a⁻¹ :=
  linfty_opNorm_le_of_mulVec_le (inv_nonneg.mpr ha.le)
    (norm_inv_smul_one_sub_smul_discreteLaplacianMatrix_mulVec_le hL ha hc)

/-- Resolvent `L^∞` operator-norm bound (Lemma 1, line 340):
for any `a > 0`, `‖(a I - Δ_h)⁻¹‖_∞ ≤ a⁻¹`. -/
theorem norm_inv_smul_one_sub_discreteLaplacianMatrix_le
    {L a : ℝ} {M : ℕ} [NeZero M] (hL : 0 < L) (ha : 0 < a) :
    ‖(a • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
      discreteLaplacianMatrix L M)⁻¹‖ ≤ a⁻¹ := by
  simpa only [one_smul] using
    norm_inv_smul_one_sub_smul_discreteLaplacianMatrix_le (c := 1) hL ha zero_le_one

/-- Exact attainment of the resolvent `L^∞` operator norm on constant vectors:
`‖(a I - c Δ_h)⁻¹‖_∞ = a⁻¹` for `0 < L`, `0 < a`, and `0 ≤ c`. -/
theorem norm_inv_smul_one_sub_smul_discreteLaplacianMatrix_eq
    {L a c : ℝ} {M : ℕ} [NeZero M] (hL : 0 < L) (ha : 0 < a) (hc : 0 ≤ c) :
    ‖(a • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
      c • discreteLaplacianMatrix L M)⁻¹‖ = a⁻¹ := by
  classical
  let A := a • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) -
    c • discreteLaplacianMatrix L M
  apply le_antisymm (norm_inv_smul_one_sub_smul_discreteLaplacianMatrix_le hL ha hc)
  have hAdet : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (isUnit_smul_one_sub_smul_discreteLaplacianMatrix hL ha hc)
  let e : ZMod M × ZMod M → ℝ := fun _ ↦ 1
  have hAe : A *ᵥ e = a • e := by
    change (a • (1 : Matrix _ _ ℝ) - c • discreteLaplacianMatrix L M) *ᵥ e = a • e
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      ← discreteLaplacian_def, discreteLaplacian_const, smul_zero, sub_zero]
  have hAinv_e : A⁻¹ *ᵥ e = a⁻¹ • e := by
    calc A⁻¹ *ᵥ e = A⁻¹ *ᵥ (a⁻¹ • (A *ᵥ e)) := by
          rw [hAe, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
      _ = a⁻¹ • ((A⁻¹ * A) *ᵥ e) := by rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      _ = a⁻¹ • e := by rw [Matrix.nonsing_inv_mul A hAdet, Matrix.one_mulVec]
  have hne : ‖e‖ ≤ 1 := norm_grid_le_iff.mpr fun _ ↦ by simp [e]
  have h1 : a⁻¹ ≤ ‖A⁻¹ *ᵥ e‖ := by
    rw [hAinv_e]
    simpa only [Pi.smul_apply, smul_eq_mul, e, mul_one, abs_of_pos (inv_pos.mpr ha)] using
      abs_apply_le_norm (a⁻¹ • e) 0
  calc a⁻¹ ≤ ‖A⁻¹ *ᵥ e‖ := h1
    _ ≤ ‖A⁻¹‖ * ‖e‖ := Matrix.linfty_opNorm_mulVec A⁻¹ e
    _ ≤ ‖A⁻¹‖ := by linarith [mul_le_mul_of_nonneg_left hne (norm_nonneg A⁻¹)]
private lemma periodicLaplacian2D_apply_diag_le_four (M : ℕ) [NeZero M] (p : ZMod M × ZMod M) :
    Matrix.periodicLaplacian2D M p p ≤ 4 := by
  classical
  rw [Matrix.periodicLaplacian2D_apply]
  have h01 : ∀ b : Prop, [Decidable b] → (0 : ℝ) ≤ if b then 1 else 0 := fun b _ ↦ by
    split_ifs <;> norm_num
  have h1 := h01 (p.2 = p.2 + 1); have h2 := h01 (p.2 = p.2 - 1)
  have h3 := h01 (p.1 = p.1 + 1); have h4 := h01 (p.1 = p.1 - 1)
  simp only [ite_true]; linarith
private lemma periodicLaplacian2D_apply_offDiag_nonpos (M : ℕ) [NeZero M]
    {p q : ZMod M × ZMod M} (hpq : q ≠ p) : Matrix.periodicLaplacian2D M p q ≤ 0 := by
  classical
  rw [Matrix.periodicLaplacian2D_apply]
  have h01 : ∀ b : Prop, [Decidable b] → (0 : ℝ) ≤ if b then 1 else 0 := fun b _ ↦ by
    split_ifs <;> norm_num
  have hx : (if p.1 = q.1 then
      (if q.2 = p.2 then (2 : ℝ) else 0) - (if q.2 = p.2 + 1 then 1 else 0) -
        (if q.2 = p.2 - 1 then 1 else 0) else 0) ≤ 0 := by
    by_cases h1 : p.1 = q.1
    · have h2 : q.2 ≠ p.2 := fun h2 ↦ hpq (Prod.ext h1.symm h2)
      simp only [h1, h2, ite_true, ite_false]; linarith [h01 (q.2 = p.2 + 1), h01 (q.2 = p.2 - 1)]
    · simp [h1]
  have hy : (if p.2 = q.2 then
      (if q.1 = p.1 then (2 : ℝ) else 0) - (if q.1 = p.1 + 1 then 1 else 0) -
        (if q.1 = p.1 - 1 then 1 else 0) else 0) ≤ 0 := by
    by_cases h2 : p.2 = q.2
    · have h1 : q.1 ≠ p.1 := fun h1 ↦ hpq (Prod.ext h1 h2.symm)
      simp only [h2, h1, ite_true, ite_false]; linarith [h01 (q.1 = p.1 + 1), h01 (q.1 = p.1 - 1)]
    · simp [h2]
  linarith
private lemma row_sum_smul_one_add_sq_smul_discreteLaplacianMatrix
    (L c ε : ℝ) (M : ℕ) [NeZero M] (p : ZMod M × ZMod M) :
    ∑ q : ZMod M × ZMod M,
      (c • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) +
        ε ^ 2 • discreteLaplacianMatrix L M) p q = c := by
  let Q := c • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) +
    ε ^ 2 • discreteLaplacianMatrix L M
  have hmul : (Q *ᵥ fun _ ↦ (1 : ℝ)) p = ∑ q : ZMod M × ZMod M, Q p q := by
    simp [Matrix.mulVec, dotProduct]
  rw [← hmul]
  change ((c • (1 : Matrix _ _ ℝ) + ε ^ 2 • discreteLaplacianMatrix L M) *ᵥ fun _ ↦ (1 : ℝ)) p = c
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    ← discreteLaplacian_def, discreteLaplacian_const, smul_zero, add_zero, Pi.smul_apply,
    smul_eq_mul, mul_one]

/-- Exact 2D matrix `∞`-norm `‖c I + ε² Δ_h‖_∞ = c` when `4 ε² / h² ≤ c`. -/
theorem norm_smul_one_add_sq_smul_discreteLaplacianMatrix_eq
    {L ε c : ℝ} {M : ℕ} [NeZero M] (hc : 4 * ε ^ 2 / (meshStep L M) ^ 2 ≤ c) :
    ‖c • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) +
      ε ^ 2 • discreteLaplacianMatrix L M‖ = c := by
  classical
  let α : ℝ := ε ^ 2 / (meshStep L M) ^ 2
  have hα : 0 ≤ α := div_nonneg (sq_nonneg ε) (sq_nonneg _)
  have hc0 : 0 ≤ c := (by linarith : 0 ≤ 4 * α).trans (by simpa only [α, mul_div_assoc] using hc)
  let Q := c • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) +
    ε ^ 2 • discreteLaplacianMatrix L M
  have hQ_nonneg : ∀ p q : ZMod M × ZMod M, 0 ≤ Q p q := fun p q ↦ by
    have hentry : Q p q = (if p = q then c else 0) - α * Matrix.periodicLaplacian2D M p q := by
      simp only [Q, discreteLaplacianMatrix_def, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, α, div_eq_mul_inv]; ring
    rw [hentry]
    by_cases hpq : p = q
    · subst hpq; simp only [ite_true]
      have hdiag := mul_le_mul_of_nonneg_left (periodicLaplacian2D_apply_diag_le_four M p) hα
      have hc' : 4 * α ≤ c := by simpa only [α, mul_div_assoc] using hc
      linarith
    · simp only [hpq, ite_false, zero_sub, neg_nonneg]
      exact mul_nonpos_of_nonneg_of_nonpos hα
        (periodicLaplacian2D_apply_offDiag_nonpos M (Ne.symm hpq))
  refine linfty_opNorm_eq_of_row_abs_sum_eq hc0 fun p ↦ ?_
  calc ∑ q : ZMod M × ZMod M, |Q p q|
      = ∑ q : ZMod M × ZMod M, Q p q := Finset.sum_congr rfl fun q _ ↦ abs_of_nonneg (hQ_nonneg p q)
    _ = c := row_sum_smul_one_add_sq_smul_discreteLaplacianMatrix L c ε M p

/-- Exact 2D matrix `∞`-norm below the 2D diagonal threshold (`M ≥ 3`): when
`c < 4 ε² / h²`, the diagonal of `c I + ε² Δ_h` becomes strictly negative (`c - 4 ε² / h² < 0`),
giving `‖c I + ε² Δ_h‖_∞ = 8 ε² / h² - c`. -/
theorem norm_smul_one_add_sq_smul_discreteLaplacianMatrix_of_lt
    {L ε c : ℝ} {M : ℕ} [NeZero M] (hM : 3 ≤ M)
    (hc : c < 4 * ε ^ 2 / (meshStep L M) ^ 2) :
    ‖c • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) +
      ε ^ 2 • discreteLaplacianMatrix L M‖ =
      8 * ε ^ 2 / (meshStep L M) ^ 2 - c := by
  classical
  let α : ℝ := ε ^ 2 / (meshStep L M) ^ 2
  have hα : 0 ≤ α := div_nonneg (sq_nonneg ε) (sq_nonneg _)
  have hc' : c < 4 * α := by simpa only [α, mul_div_assoc] using hc
  have htarget_nonneg : 0 ≤ 8 * ε ^ 2 / (meshStep L M) ^ 2 - c := by
    have : 0 ≤ 8 * α - c := by linarith
    simpa only [α, mul_div_assoc] using this
  have hone_ne : (1 : ZMod M) ≠ 0 := by
    intro h10
    have hval : (1 : ZMod M).val = 1 := ZMod.val_one_eq_one_mod M ▸ Nat.mod_eq_of_lt (by omega)
    rw [h10, ZMod.val_zero] at hval; omega
  have hne_add : ∀ x : ZMod M, x ≠ x + 1 := fun x hx ↦
    hone_ne (add_left_cancel (a := x) (by simpa using hx.symm))
  have hne_sub : ∀ x : ZMod M, x ≠ x - 1 := fun x hx ↦
    hone_ne (add_left_cancel (a := x) (by simpa using eq_sub_iff_add_eq.mp hx))
  have hdiag4 : ∀ p : ZMod M × ZMod M, Matrix.periodicLaplacian2D M p p = 4 := fun p ↦ by
    rw [Matrix.periodicLaplacian2D_apply]
    simp only [ite_true, hne_add p.2, hne_sub p.2, hne_add p.1, hne_sub p.1, ite_false]; ring
  let Q := c • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) +
    ε ^ 2 • discreteLaplacianMatrix L M
  refine linfty_opNorm_eq_of_row_abs_sum_eq htarget_nonneg fun p ↦ ?_
  have hentry : ∀ q : ZMod M × ZMod M,
      Q p q = (if p = q then c else 0) - α * Matrix.periodicLaplacian2D M p q := fun q ↦ by
    simp only [Q, discreteLaplacianMatrix_def, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, α, div_eq_mul_inv]; ring
  have hQpp : Q p p = c - 4 * α := by rw [hentry p]; simp only [ite_true, hdiag4 p]; ring
  have hdiff : ∀ q : ZMod M × ZMod M,
      |Q p q| - Q p q = if q = p then 8 * α - 2 * c else 0 := fun q ↦ by
    by_cases hqp : q = p
    · subst hqp; simp only [ite_true, hQpp, abs_of_neg (by linarith : c - 4 * α < 0)]; ring
    · simp only [hqp, ite_false]
      have hnn : 0 ≤ Q p q := by
        rw [hentry q]; simp only [Ne.symm hqp, ite_false, zero_sub, neg_nonneg]
        exact mul_nonpos_of_nonneg_of_nonpos hα (periodicLaplacian2D_apply_offDiag_nonpos M hqp)
      rw [abs_of_nonneg hnn, sub_self]
  have hsum_diff : (∑ q : ZMod M × ZMod M, |Q p q|) - ∑ q : ZMod M × ZMod M, Q p q =
      8 * α - 2 * c := by
    rw [← Finset.sum_sub_distrib]
    simp only [hdiff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hrow := row_sum_smul_one_add_sq_smul_discreteLaplacianMatrix L c ε M p
  change ∑ q : ZMod M × ZMod M, Q p q = c at hrow
  have hres : ∑ q : ZMod M × ZMod M, |Q p q| = 8 * α - c := by linarith
  simpa only [α, mul_div_assoc] using hres

end MatrixNormsAndResolvent

/-! ### 4. Discrete Periodic Poincaré Inequalities, Gradient Bound, and Sharpness Witnesses -/

section PoincareAndGradientBounds

/-- Arithmetic mean `(M²)⁻¹ ∑_p v_p` of a grid function on `ZMod M × ZMod M`. -/
@[expose]
noncomputable def discreteMean (M : ℕ) [NeZero M] (v : ZMod M × ZMod M → ℝ) : ℝ :=
  ((M : ℝ) ^ 2)⁻¹ * ∑ p : ZMod M × ZMod M, v p

theorem discreteMean_def (M : ℕ) [NeZero M] (v : ZMod M × ZMod M → ℝ) :
    discreteMean M v = ((M : ℝ) ^ 2)⁻¹ * ∑ p : ZMod M × ZMod M, v p := rfl

theorem discreteInner_one_right_eq_mul_discreteMean (L : ℝ) (M : ℕ) [NeZero M]
    (v : ZMod M × ZMod M → ℝ) :
    discreteInner L M v (fun _ ↦ 1) = L ^ 2 * discreteMean M v := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [discreteInner_def, discreteMean_def, ← sq_mul_meshStep_sq L M]
  simp only [mul_one]; field_simp [hM]
private lemma zmod_sq_sub_le_mul_sum_diff_sq {M : ℕ} [NeZero M] (f : ZMod M → ℝ)
    (a b : ZMod M) : (f b - f a) ^ 2 ≤ (M : ℝ) * ∑ x : ZMod M, (f (x + 1) - f x) ^ 2 := by
  let k : ℕ := (b - a).val
  have hk_lt : k < M := ZMod.val_lt (b - a)
  have htel : ∀ n : ℕ, f (a + (n : ZMod M)) - f a =
      ∑ m ∈ Finset.range n, (f (a + (m : ZMod M) + 1) - f (a + (m : ZMod M))) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ← ih]; push_cast; ring_nf
  have hab : a + (k : ZMod M) = b := by simp only [k, ZMod.natCast_zmod_val, add_sub_cancel]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k) (fun _ ↦ (1 : ℝ))
    (fun m ↦ f (a + (m : ZMod M) + 1) - f (a + (m : ZMod M)))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
  have hinj : Set.InjOn (fun m : ℕ ↦ a + (m : ZMod M)) (Finset.range k) := by
    intro m₁ hm₁ m₂ hm₂ heq
    have hm1_lt : m₁ < M := (Finset.mem_range.mp hm₁).trans hk_lt
    have hm2_lt : m₂ < M := (Finset.mem_range.mp hm₂).trans hk_lt
    have hval := congrArg ZMod.val (add_left_cancel heq)
    rwa [ZMod.val_natCast_of_lt hm1_lt, ZMod.val_natCast_of_lt hm2_lt] at hval
  have himg_le : ∑ m ∈ Finset.range k, (f (a + (m : ZMod M) + 1) - f (a + (m : ZMod M))) ^ 2 ≤
      ∑ x : ZMod M, (f (x + 1) - f x) ^ 2 := by
    classical
    rw [← Finset.sum_image (f := fun x : ZMod M ↦ (f (x + 1) - f x) ^ 2) hinj]
    exact Finset.sum_le_univ_sum_of_nonneg fun x ↦ sq_nonneg _
  rw [← hab, htel k]
  exact hcs.trans (mul_le_mul (Nat.cast_le.mpr hk_lt.le) himg_le
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg M))

/-- Two-dimensional discrete periodic Poincaré inequality on `ZMod M × ZMod M`:
`‖v - discreteMean M v‖_{L²} ≤ 2 L ‖∇_h v‖_{L²}` for `0 < L`. -/
theorem discreteL2Norm_sub_discreteMean_le {L : ℝ} {M : ℕ} [NeZero M] (hL : 0 < L)
    (v : ZMod M × ZMod M → ℝ) :
    discreteL2Norm L M (fun p ↦ v p - discreteMean M v) ≤
      2 * L * discreteVecL2Norm L M (discreteGrad L M v) := by
  have hh : 0 < meshStep L M := meshStep_pos hL
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hM2_pos : (0 : ℝ) < (M : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos M))
  have hcard : (Fintype.card (ZMod M × ZMod M) : ℝ) = (M : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, sq]
  have hpt_mean : ∀ p : ZMod M × ZMod M,
      (v p - discreteMean M v) ^ 2 ≤
        ((M : ℝ) ^ 2)⁻¹ * ∑ q : ZMod M × ZMod M, (v p - v q) ^ 2 := fun p ↦ by
    have hrew : v p - discreteMean M v =
        ((M : ℝ) ^ 2)⁻¹ * ∑ q : ZMod M × ZMod M, (v p - v q) := by
      rw [discreteMean_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, hcard]; field_simp [hM]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ZMod M × ZMod M ↦ (1 : ℝ))
      (fun q ↦ v p - v q)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      hcard] at hcs
    rw [hrew, mul_pow]
    calc (((M : ℝ) ^ 2)⁻¹) ^ 2 * (∑ q, (v p - v q)) ^ 2
        ≤ (((M : ℝ) ^ 2)⁻¹) ^ 2 * ((M : ℝ) ^ 2 * ∑ q, (v p - v q) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = ((M : ℝ) ^ 2)⁻¹ * ∑ q, (v p - v q) ^ 2 := by field_simp [hM2_pos.ne']
  let DY : ℝ := ∑ p : ZMod M × ZMod M, (v (p.1 + 1, p.2) - v p) ^ 2
  let DX : ℝ := ∑ p : ZMod M × ZMod M, (v (p.1, p.2 + 1) - v p) ^ 2
  have hpair : ∀ p q : ZMod M × ZMod M,
      (v p - v q) ^ 2 ≤
        2 * (M : ℝ) * (∑ x : ZMod M, (v (x + 1, p.2) - v (x, p.2)) ^ 2) +
          2 * (M : ℝ) * (∑ y : ZMod M, (v (q.1, y + 1) - v (q.1, y)) ^ 2) := fun p q ↦ by
    have h2 : (v p - v q) ^ 2 ≤ 2 * (v (p.1, p.2) - v (q.1, p.2)) ^ 2 +
        2 * (v (q.1, p.2) - v (q.1, q.2)) ^ 2 := by
      have : v p - v q = (v (p.1, p.2) - v (q.1, p.2)) + (v (q.1, p.2) - v (q.1, q.2)) := by ring
      rw [this]
      nlinarith [sq_nonneg ((v (p.1, p.2) - v (q.1, p.2)) - (v (q.1, p.2) - v (q.1, q.2)))]
    linarith [zmod_sq_sub_le_mul_sum_diff_sq (fun x ↦ v (x, p.2)) q.1 p.1,
      zmod_sq_sub_le_mul_sum_diff_sq (fun y ↦ v (q.1, y)) q.2 p.2]
  have hdouble : ∑ p : ZMod M × ZMod M, ∑ q : ZMod M × ZMod M, (v p - v q) ^ 2 ≤
      2 * (M : ℝ) ^ 4 * (DY + DX) := by
    calc ∑ p : ZMod M × ZMod M, ∑ q : ZMod M × ZMod M, (v p - v q) ^ 2
        ≤ ∑ p : ZMod M × ZMod M, ∑ q : ZMod M × ZMod M,
            (2 * (M : ℝ) * (∑ x : ZMod M, (v (x + 1, p.2) - v (x, p.2)) ^ 2) +
              2 * (M : ℝ) * (∑ y : ZMod M, (v (q.1, y + 1) - v (q.1, y)) ^ 2)) :=
          Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ hpair p q
      _ = 2 * (M : ℝ) ^ 4 * (DY + DX) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            hcard]
          simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, ZMod.card,
            nsmul_eq_mul, DY, DX]
          rw [Finset.sum_comm (f := fun x j : ZMod M ↦ (v (x + 1, j) - v (x, j)) ^ 2)]
          simp only [← Finset.mul_sum]; ring
  have hsum_mean : ∑ p : ZMod M × ZMod M, (v p - discreteMean M v) ^ 2 ≤
      2 * (M : ℝ) ^ 2 * (DY + DX) := by
    calc ∑ p : ZMod M × ZMod M, (v p - discreteMean M v) ^ 2
        ≤ ((M : ℝ) ^ 2)⁻¹ * ∑ p, ∑ q, (v p - v q) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun p _ ↦ hpt_mean p
      _ ≤ ((M : ℝ) ^ 2)⁻¹ * (2 * (M : ℝ) ^ 4 * (DY + DX)) :=
          mul_le_mul_of_nonneg_left hdouble (inv_nonneg.mpr hM2_pos.le)
      _ = 2 * (M : ℝ) ^ 2 * (DY + DX) := by field_simp [hM2_pos.ne']
  have hgrad_eq : discreteVecInner L M (discreteGrad L M v) (discreteGrad L M v) = DY + DX := by
    rw [discreteVecInner_def, discreteInner_def, discreteInner_def, Finset.mul_sum, Finset.mul_sum]
    have h1 : ∑ p : ZMod M × ZMod M,
          (meshStep L M) ^ 2 * ((discreteGrad L M v p).1 * (discreteGrad L M v p).1) = DY :=
      Finset.sum_congr rfl fun p _ ↦ by rw [discreteGrad_fst]; field_simp [hh.ne']
    have h2 : ∑ p : ZMod M × ZMod M,
          (meshStep L M) ^ 2 * ((discreteGrad L M v p).2 * (discreteGrad L M v p).2) = DX :=
      Finset.sum_congr rfl fun p _ ↦ by rw [discreteGrad_snd]; field_simp [hh.ne']
    rw [h1, h2]
  rw [← Real.sqrt_sq (mul_nonneg (by linarith) (discreteVecL2Norm_nonneg L M _)),
    discreteL2Norm_def]
  apply Real.sqrt_le_sqrt
  rw [discreteInner_def, show ∑ p : ZMod M × ZMod M,
      (v p - discreteMean M v) * (v p - discreteMean M v) =
      ∑ p : ZMod M × ZMod M, (v p - discreteMean M v) ^ 2 from
    Finset.sum_congr rfl fun p _ ↦ (sq _).symm]
  calc (meshStep L M) ^ 2 * ∑ p, (v p - discreteMean M v) ^ 2
      ≤ (meshStep L M) ^ 2 * (2 * (M : ℝ) ^ 2 * (DY + DX)) :=
        mul_le_mul_of_nonneg_left hsum_mean (sq_nonneg _)
    _ = 2 * ((M : ℝ) ^ 2 * (meshStep L M) ^ 2) * (DY + DX) := by ring
    _ = 2 * L ^ 2 * (discreteVecL2Norm L M (discreteGrad L M v)) ^ 2 := by
        rw [sq_mul_meshStep_sq, ← hgrad_eq, discreteVecInner_self_eq_sq]
    _ ≤ (2 * L * discreteVecL2Norm L M (discreteGrad L M v)) ^ 2 := by
        nlinarith [sq_nonneg (L * discreteVecL2Norm L M (discreteGrad L M v))]

/-- Discrete gradient-by-Laplacian Poincaré bound (used in Lemma 3, line 858, and Lemma 5):
`‖∇_h v‖_{L²} ≤ 2 L ‖Δ_h v‖_{L²}` for `0 < L`. -/
theorem discreteVecL2Norm_discreteGrad_le_discreteLaplacian {L : ℝ} {M : ℕ} [NeZero M]
    (hL : 0 < L) (v : ZMod M × ZMod M → ℝ) :
    discreteVecL2Norm L M (discreteGrad L M v) ≤
      2 * L * discreteL2Norm L M (discreteLaplacian L M v) := by
  let w : ZMod M × ZMod M → ℝ := fun p ↦ v p - discreteMean M v
  have hw_eq : w = v - fun _ ↦ discreteMean M v := rfl
  have hgrad_w : discreteGrad L M w = discreteGrad L M v := by
    rw [hw_eq, discreteGrad_sub, discreteGrad_const, sub_zero]
  have hlap_w : discreteLaplacian L M w = discreteLaplacian L M v := by
    rw [hw_eq, discreteLaplacian_sub, discreteLaplacian_const, sub_zero]
  have hsq : (discreteVecL2Norm L M (discreteGrad L M v)) ^ 2 ≤
      discreteVecL2Norm L M (discreteGrad L M v) *
        (2 * L * discreteL2Norm L M (discreteLaplacian L M v)) := by
    calc (discreteVecL2Norm L M (discreteGrad L M v)) ^ 2
        = -discreteInner L M w (discreteLaplacian L M v) := by
          rw [← hlap_w, discreteInner_discreteLaplacian_self, hgrad_w, neg_neg]
      _ ≤ |discreteInner L M w (discreteLaplacian L M v)| := neg_le_abs _
      _ ≤ discreteL2Norm L M w * discreteL2Norm L M (discreteLaplacian L M v) :=
          abs_discreteInner_le L M w (discreteLaplacian L M v)
      _ ≤ discreteVecL2Norm L M (discreteGrad L M v) *
            (2 * L * discreteL2Norm L M (discreteLaplacian L M v)) := by
          have hp := mul_le_mul_of_nonneg_right (discreteL2Norm_sub_discreteMean_le hL v)
            (discreteL2Norm_nonneg L M (discreteLaplacian L M v))
          linarith
  rcases (discreteVecL2Norm_nonneg L M (discreteGrad L M v)).eq_or_lt with h0 | hpos
  · rw [← h0]; exact mul_nonneg (by linarith) (discreteL2Norm_nonneg L M _)
  · exact le_of_mul_le_mul_left (by simpa only [sq] using hsq) hpos
private lemma sum_sq_div_comp_le {M : ℕ} [NeZero M] {h K : ℝ} {S : Set ℝ} {g : ℝ → ℝ}
    {v : ZMod M × ZMod M → ℝ} (hh : 0 < h) (hv : ∀ p : ZMod M × ZMod M, v p ∈ S)
    (hg : ∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ K * |x - y|)
    (shift : ZMod M × ZMod M → ZMod M × ZMod M) :
    ∑ p : ZMod M × ZMod M, ((g (v (shift p)) - g (v p)) / h) * ((g (v (shift p)) - g (v p)) / h) ≤
      K ^ 2 * ∑ p : ZMod M × ZMod M, ((v (shift p) - v p) / h) * ((v (shift p) - v p) / h) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have hdiv : |(g (v (shift p)) - g (v p)) / h| ≤ K * |(v (shift p) - v p) / h| := by
    rw [abs_div, abs_div, abs_of_pos hh, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hg (v (shift p)) (hv _) (v p) (hv p)) hh.le
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hdiv 2
  rw [mul_pow, sq_abs, sq_abs] at hsq
  simpa only [sq] using hsq

/-- Lipschitz composition bound for the discrete gradient (Eq. (3.12), line 857):
if `v p ∈ S` for all `p` and `g` is `K`-Lipschitz on `S`, then
`‖∇_h (g ∘ v)‖_{L²} ≤ K ‖∇_h v‖_{L²}` for `0 < L`. -/
theorem discreteVecL2Norm_discreteGrad_comp_le {L K : ℝ} {M : ℕ} [NeZero M] {S : Set ℝ}
    {g : ℝ → ℝ} {v : ZMod M × ZMod M → ℝ} (hL : 0 < L) (hK : 0 ≤ K)
    (hv : ∀ p : ZMod M × ZMod M, v p ∈ S)
    (hg : ∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ K * |x - y|) :
    discreteVecL2Norm L M (discreteGrad L M (fun p ↦ g (v p))) ≤
      K * discreteVecL2Norm L M (discreteGrad L M v) := by
  have hh : 0 < meshStep L M := meshStep_pos hL
  rw [← Real.sqrt_sq (mul_nonneg hK (discreteVecL2Norm_nonneg L M _)), discreteVecL2Norm_def]
  apply Real.sqrt_le_sqrt
  have h1 := mul_le_mul_of_nonneg_left
    (sum_sq_div_comp_le hh hv hg (fun p ↦ (p.1 + 1, p.2))) (sq_nonneg (meshStep L M))
  have h2 := mul_le_mul_of_nonneg_left
    (sum_sq_div_comp_le hh hv hg (fun p ↦ (p.1, p.2 + 1))) (sq_nonneg (meshStep L M))
  rw [discreteVecInner_def, mul_pow, ← discreteVecInner_self_eq_sq, discreteVecInner_def,
    discreteInner_def, discreteInner_def, discreteInner_def, discreteInner_def]
  simp only [discreteGrad_fst, discreteGrad_snd]; linarith

/-- Non-vacuity witness on `ZMod 3 × ZMod 3` (`L = 1`, `a = 1`): Lemma 1
holds with equality `‖(I - Δ_h)⁻¹‖_∞ = 1`. -/
theorem norm_inv_smul_one_sub_discreteLaplacianMatrix_one_three :
    ‖((1 : ℝ) • (1 : Matrix (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) ℝ) -
      discreteLaplacianMatrix 1 3)⁻¹‖ = 1 := by
  simpa only [one_smul, inv_one] using
    norm_inv_smul_one_sub_smul_discreteLaplacianMatrix_eq (L := 1) (M := 3) (a := 1) (c := 1)
      zero_lt_one zero_lt_one zero_le_one

/-- Sharpness witness for the 2D erratum on `ZMod 3 × ZMod 3` (`L = 1`, `ε = 1`, `h = 1/3`):
at the paper's 1D threshold `c = 2 ε² / h² = 18`, the 2D matrix `∞`-norm equals
`6 ε² / h² = 54 > 18 = c`. -/
theorem norm_two_sq_div_meshStep_add_discreteLaplacianMatrix_one_three :
    ‖(18 : ℝ) • (1 : Matrix (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) ℝ) +
      (1 : ℝ) ^ 2 • discreteLaplacianMatrix 1 3‖ = 54 := by
  have hh : meshStep 1 3 = 1 / 3 := by norm_num [meshStep_def]
  have hlt : (18 : ℝ) < 4 * (1 : ℝ) ^ 2 / (meshStep 1 3) ^ 2 := by rw [hh]; norm_num
  rw [norm_smul_one_add_sq_smul_discreteLaplacianMatrix_of_lt (L := 1) (M := 3) (ε := 1)
    le_rfl hlt, hh]; norm_num

end PoincareAndGradientBounds

end Papers.arxiv_2203_06829
