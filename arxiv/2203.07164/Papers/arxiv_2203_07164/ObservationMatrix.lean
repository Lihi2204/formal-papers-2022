/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanin Al Jebawy, Abdellatif El Badia, Faouzi
   Triki, "Inverse moving point source problem for the wave equation", arXiv:2203.07164v1,
   https://arxiv.org/abs/2203.07164, DOI: https://doi.org/10.1088/1361-6420/ac9999. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Six-Point Boundary Observation Matrix and Spherical Trajectory Reconstruction

Given six boundary observation points $x_0, \dots, x_5 \in \mathbb{R}^3$ grouped into the three
pairs $(x_0, x_1), (x_2, x_3), (x_4, x_5)$, subtracting the squared light-cone sphere equations
$\|x_{2k} - p\|^2 = c^2 (t_{2k} - \tau)^2$ and $\|x_{2k+1} - p\|^2 = c^2 (t_{2k+1} - \tau)^2$
eliminates $\|p\|^2$ and yields the $3 \times 3$ linear system $X p = \frac{1}{2} A$, where row $k$
of $X$ is $x_{2k+1} - x_{2k}$ and entry $k$ of $A$ is
$\|x_{2k+1}\|^2 - \|x_{2k}\|^2 + c^2 (t_{2k} - \tau)^2 - c^2 (t_{2k+1} - \tau)^2$. When $X$ is
invertible, $p = \frac{1}{2} X^{-1} A$ uniquely recovers the source position at emission time
$\tau$.

## Main declarations

* `Papers.arxiv_2203_07164.obsPairLow`, `Papers.arxiv_2203_07164.obsPairHigh`: lower ($2k$) and
  upper ($2k + 1$) indices in `Fin 6` for $k \in \mathrm{Fin}\,3$, with parity partition
  `Papers.arxiv_2203_07164.forall_fin6_iff_obsPair`.
* `Papers.arxiv_2203_07164.obsMatrix`, `Papers.arxiv_2203_07164.obsRhsEntry`,
  `Papers.arxiv_2203_07164.obsRhsVec`, `Papers.arxiv_2203_07164.reconstructPoint`:
  observation difference matrix $X$, spherical-difference right-hand side $A$, and algebraic
  point-source reconstruction $\frac{1}{2} X^{-1} A$.
* `Papers.arxiv_2203_07164.norm_sub_sq_eq_mul_sq_of_norm_sub_eq`,
  `Papers.arxiv_2203_07164.sum_sq_sub_eq_mul_sq_of_norm_sub_eq`,
  `Papers.arxiv_2203_07164.two_mul_inner_sub_eq_obsRhsEntry`,
  `Papers.arxiv_2203_07164.sum_two_mul_sub_mul_eq_obsRhsEntry`,
  `Papers.arxiv_2203_07164.obsMatrix_mulVec_eq_half_obsRhsVec`,
  `Papers.arxiv_2203_07164.obsMatrix_mulVec_eq_half_obsRhsVec_of_norm_sub_eq`,
  `Papers.arxiv_2203_07164.eq_reconstructPoint_of_norm_sub_sq_eq`,
  `Papers.arxiv_2203_07164.eq_reconstructPoint_of_norm_sub_eq`:
  exact linear-algebraic recovery of $p$ from six light-cone distances.
* `Papers.arxiv_2203_07164.exists_frontier_sixPoints_isUnit_obsMatrix`: existence under standard
  Lean axioms of six points on `frontier Ω` with `IsUnit (obsMatrix x)` for any nonempty bounded
  open set $\Omega$.
* `Papers.arxiv_2203_07164.reconstructPoint_sub_reconstructPoint`,
  `Papers.arxiv_2203_07164.obsRhsEntry_sub_obsRhsEntry`,
  `Papers.arxiv_2203_07164.abs_obsRhsEntry_sub_le`,
  `Papers.arxiv_2203_07164.sum_abs_inv_obsMatrix_pos`,
  `Papers.arxiv_2203_07164.norm_reconstructPoint_sub_le_sum_abs`,
  `Papers.arxiv_2203_07164.norm_reconstructPoint_sub_le`:
  quantitative Lipschitz perturbation bounds for reconstructed source positions.
* `Papers.arxiv_2203_07164.rationalSphereSixPoints`,
  `Papers.arxiv_2203_07164.norm_rationalSphereSixPoints`,
  `Papers.arxiv_2203_07164.rationalSphereSixPoints_mem_frontier_ball`,
  `Papers.arxiv_2203_07164.obsMatrix_rationalSphereSixPoints`,
  `Papers.arxiv_2203_07164.isUnit_obsMatrix_rationalSphereSixPoints`,
  `Papers.arxiv_2203_07164.inv_obsMatrix_rationalSphereSixPoints`,
  `Papers.arxiv_2203_07164.abs_coord_zero_rationalSphereSixPoints_le`: rational sphere
  configurations with small transverse first-coordinate separation.

## Source correspondence

* `main.tex` (`arXiv:2203.07164v1`):
  * Section 3: Eqs. (3.12) and (3.13)
    (`Papers.arxiv_2203_07164.sum_sq_sub_eq_mul_sq_of_norm_sub_eq`,
    `Papers.arxiv_2203_07164.norm_sub_sq_eq_mul_sq_of_norm_sub_eq`), Eqs. (3.14)–(3.16)
    (`Papers.arxiv_2203_07164.two_mul_inner_sub_eq_obsRhsEntry`,
    `Papers.arxiv_2203_07164.sum_two_mul_sub_mul_eq_obsRhsEntry`), Eq. (3.17)
    (`Papers.arxiv_2203_07164.obsMatrix`), Eqs. (3.18) and (3.19)
    (`Papers.arxiv_2203_07164.obsRhsVec`, `Papers.arxiv_2203_07164.obsRhsEntry`), line 349
    boundary invertibility (`Papers.arxiv_2203_07164.exists_frontier_sixPoints_isUnit_obsMatrix`),
    and Eq. (3.20) (`Papers.arxiv_2203_07164.reconstructPoint`,
    `Papers.arxiv_2203_07164.obsMatrix_mulVec_eq_half_obsRhsVec`,
    `Papers.arxiv_2203_07164.eq_reconstructPoint_of_norm_sub_eq`).
  * Section 4: Eq. (4.24)
    (`Papers.arxiv_2203_07164.reconstructPoint_sub_reconstructPoint`) and lines 464–497
    (`Papers.arxiv_2203_07164.obsRhsEntry_sub_obsRhsEntry`,
    `Papers.arxiv_2203_07164.abs_obsRhsEntry_sub_le`,
    `Papers.arxiv_2203_07164.norm_reconstructPoint_sub_le_sum_abs`,
    `Papers.arxiv_2203_07164.norm_reconstructPoint_sub_le`).
  * In Theorem 4.3 (Eq. (4.23), Section 4, lines 445–454), the stated stability constant
    $C = C(\Omega, \lambda, T, c, c_0, D)$ omits dependence on the chosen boundary observation
    points $\{x_i\}_{1 \le i \le 6}$ (whereas line 495 incurs $\|X^{-1}\|_\infty$).
    `Papers.arxiv_2203_07164.rationalSphereSixPoints` provides an explicit rational family on
    $\partial B(0, R)$ with invertible observation matrix for all $\varepsilon > 0$ whose inverse
    entry $-(1 + \varepsilon^2) / (4 R \varepsilon)$ diverges as $\varepsilon \to 0^+$.
-/

public section

noncomputable section

open Metric Set
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2203_07164

/-! ### Observation index pairs, matrix, right-hand side vector, and reconstruction map -/

/-- Lower index $2k \in \{0, 2, 4\}$ of the $k$-th boundary observation point pair. -/
def obsPairLow (k : Fin 3) : Fin 6 := ⟨2 * k.val, by omega⟩

theorem obsPairLow_def : obsPairLow = fun k : Fin 3 ↦ (⟨2 * k.val, by omega⟩ : Fin 6) := by rfl

@[simp, grind =] theorem obsPairLow_val (k : Fin 3) : (obsPairLow k).val = 2 * k.val := by rfl
@[simp, grind =] theorem obsPairLow_zero : obsPairLow 0 = 0 := by rfl
@[simp, grind =] theorem obsPairLow_one : obsPairLow 1 = 2 := by rfl
@[simp, grind =] theorem obsPairLow_two : obsPairLow 2 = 4 := by rfl

/-- Upper index $2k + 1 \in \{1, 3, 5\}$ of the $k$-th boundary observation point pair. -/
def obsPairHigh (k : Fin 3) : Fin 6 := ⟨2 * k.val + 1, by omega⟩

theorem obsPairHigh_def : obsPairHigh = fun k : Fin 3 ↦ (⟨2 * k.val + 1, by omega⟩ : Fin 6) := by
  rfl

@[simp, grind =] theorem obsPairHigh_val (k : Fin 3) : (obsPairHigh k).val = 2 * k.val + 1 := by
  rfl
@[simp, grind =] theorem obsPairHigh_zero : obsPairHigh 0 = 1 := by rfl
@[simp, grind =] theorem obsPairHigh_one : obsPairHigh 1 = 3 := by rfl
@[simp, grind =] theorem obsPairHigh_two : obsPairHigh 2 = 5 := by rfl

/-- The lower pair-index map `k ↦ 2k` is injective. -/
theorem obsPairLow_injective : Function.Injective obsPairLow := fun k₁ k₂ h ↦ by
  have hval : (obsPairLow k₁).val = (obsPairLow k₂).val := congrArg Fin.val h
  exact Fin.ext (by simp only [obsPairLow_val] at hval; omega)

/-- The upper pair-index map `k ↦ 2k + 1` is injective. -/
theorem obsPairHigh_injective : Function.Injective obsPairHigh := fun k₁ k₂ h ↦ by
  have hval : (obsPairHigh k₁).val = (obsPairHigh k₂).val := congrArg Fin.val h
  exact Fin.ext (by simp only [obsPairHigh_val] at hval; omega)

/-- Lower and upper pair indices have opposite parity and are therefore always distinct. -/
theorem obsPairLow_ne_obsPairHigh (k₁ k₂ : Fin 3) : obsPairLow k₁ ≠ obsPairHigh k₂ := fun h ↦ by
  have hval : (obsPairLow k₁).val = (obsPairHigh k₂).val := congrArg Fin.val h
  simp only [obsPairLow_val, obsPairHigh_val] at hval
  omega

/-- A predicate holds for all six observation indices if and only if it holds on all three lower
indices and all three upper indices. -/
theorem forall_fin6_iff_obsPair {P : Fin 6 → Prop} :
    (∀ m : Fin 6, P m) ↔ (∀ k : Fin 3, P (obsPairLow k)) ∧ ∀ k : Fin 3, P (obsPairHigh k) := by
  refine ⟨fun h ↦ ⟨fun k ↦ h (obsPairLow k), fun k ↦ h (obsPairHigh k)⟩, ?_⟩
  rintro ⟨hLow, hHigh⟩ ⟨m, hm⟩
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · exact hLow ⟨k, by omega⟩
  · exact hHigh ⟨k, by omega⟩

/-- Three-by-three observation difference matrix $X$ whose $k$-th row is $x_{2k+1} - x_{2k}$. -/
def obsMatrix (x : Fin 6 → EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun k j ↦ (x (obsPairHigh k) - x (obsPairLow k)) j

theorem obsMatrix_def (x : Fin 6 → EuclideanSpace ℝ (Fin 3)) :
    obsMatrix x = Matrix.of fun k j ↦ (x (obsPairHigh k) - x (obsPairLow k)) j := by rfl

@[simp, grind =]
theorem obsMatrix_apply (x : Fin 6 → EuclideanSpace ℝ (Fin 3)) (k j : Fin 3) :
    obsMatrix x k j = x (obsPairHigh k) j - x (obsPairLow k) j := by rfl

/-- Multiplying `obsMatrix x` by the coordinate vector of $p \in \mathbb{R}^3$ yields the inner
products $\langle x_{2k+1} - x_{2k}, p \rangle_{\mathbb{R}}$ in each row $k$. -/
theorem obsMatrix_mulVec_apply (x : Fin 6 → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    (obsMatrix x *ᵥ WithLp.ofLp p) k = ⟪x (obsPairHigh k) - x (obsPairLow k), p⟫_ℝ := by
  rw [Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [obsMatrix_apply, mul_comm]

/-- Quadratic spherical-difference scalar
$\|x_j\|^2 - \|x_i\|^2 + c^2 (t_i - \tau)^2 - c^2 (t_j - \tau)^2$. -/
def obsRhsEntry (c : ℝ) (xi xj : EuclideanSpace ℝ (Fin 3)) (ti tj τ : ℝ) : ℝ :=
  ‖xj‖ ^ 2 - ‖xi‖ ^ 2 + c ^ 2 * (ti - τ) ^ 2 - c ^ 2 * (tj - τ) ^ 2

theorem obsRhsEntry_def (c : ℝ) (xi xj : EuclideanSpace ℝ (Fin 3)) (ti tj τ : ℝ) :
    obsRhsEntry c xi xj ti tj τ =
      ‖xj‖ ^ 2 - ‖xi‖ ^ 2 + c ^ 2 * (ti - τ) ^ 2 - c ^ 2 * (tj - τ) ^ 2 := by rfl

@[grind =]
theorem obsRhsEntry_apply (c : ℝ) (xi xj : EuclideanSpace ℝ (Fin 3)) (ti tj τ : ℝ) :
    obsRhsEntry c xi xj ti tj τ =
      ‖xj‖ ^ 2 - ‖xi‖ ^ 2 + c ^ 2 * (ti - τ) ^ 2 - c ^ 2 * (tj - τ) ^ 2 := by rfl

/-- Three-component spherical-difference right-hand side vector $A \in \mathbb{R}^3$ associated
with six observation points and arrival times. -/
def obsRhsVec (c : ℝ) (x : Fin 6 → EuclideanSpace ℝ (Fin 3)) (t_tau : Fin 6 → ℝ) (τ : ℝ) :
    Fin 3 → ℝ :=
  fun k ↦ obsRhsEntry c (x (obsPairLow k)) (x (obsPairHigh k))
    (t_tau (obsPairLow k)) (t_tau (obsPairHigh k)) τ

theorem obsRhsVec_def (c : ℝ) (x : Fin 6 → EuclideanSpace ℝ (Fin 3)) (t_tau : Fin 6 → ℝ) (τ : ℝ) :
    obsRhsVec c x t_tau τ = fun k ↦ obsRhsEntry c (x (obsPairLow k)) (x (obsPairHigh k))
      (t_tau (obsPairLow k)) (t_tau (obsPairHigh k)) τ := by rfl

@[simp, grind =]
theorem obsRhsVec_apply (c : ℝ) (x : Fin 6 → EuclideanSpace ℝ (Fin 3)) (t_tau : Fin 6 → ℝ)
    (τ : ℝ) (k : Fin 3) :
    obsRhsVec c x t_tau τ k = obsRhsEntry c (x (obsPairLow k)) (x (obsPairHigh k))
      (t_tau (obsPairLow k)) (t_tau (obsPairHigh k)) τ := by rfl

/-- Algebraic point-source reconstruction $\frac{1}{2} X^{-1} A \in \mathbb{R}^3$ in
`EuclideanSpace ℝ (Fin 3)`. -/
def reconstructPoint (c : ℝ) (x : Fin 6 → EuclideanSpace ℝ (Fin 3)) (t_tau : Fin 6 → ℝ)
    (τ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ((2 : ℝ)⁻¹ • ((obsMatrix x)⁻¹ *ᵥ obsRhsVec c x t_tau τ))

theorem reconstructPoint_def (c : ℝ) (x : Fin 6 → EuclideanSpace ℝ (Fin 3)) (t_tau : Fin 6 → ℝ)
    (τ : ℝ) :
    reconstructPoint c x t_tau τ =
      WithLp.toLp 2 ((2 : ℝ)⁻¹ • ((obsMatrix x)⁻¹ *ᵥ obsRhsVec c x t_tau τ)) := by rfl

@[simp, grind =]
theorem reconstructPoint_apply (c : ℝ) (x : Fin 6 → EuclideanSpace ℝ (Fin 3)) (t_tau : Fin 6 → ℝ)
    (τ : ℝ) (j : Fin 3) :
    reconstructPoint c x t_tau τ j =
      (2 : ℝ)⁻¹ * (((obsMatrix x)⁻¹ *ᵥ obsRhsVec c x t_tau τ) j) := by rfl

@[simp, grind =]
theorem ofLp_reconstructPoint (c : ℝ) (x : Fin 6 → EuclideanSpace ℝ (Fin 3)) (t_tau : Fin 6 → ℝ)
    (τ : ℝ) :
    WithLp.ofLp (reconstructPoint c x t_tau τ) =
      (2 : ℝ)⁻¹ • ((obsMatrix x)⁻¹ *ᵥ obsRhsVec c x t_tau τ) := by rfl

/-! ### Algebraic spherical-difference reconstruction identities -/

/-- Squaring $\|x_i - p\| = c (t_i - \tau)$ yields $\|x_i - p\|^2 = c^2 (t_i - \tau)^2$. -/
theorem norm_sub_sq_eq_mul_sq_of_norm_sub_eq {c ti τ : ℝ} {xi p : EuclideanSpace ℝ (Fin 3)}
    (h : ‖xi - p‖ = c * (ti - τ)) :
    ‖xi - p‖ ^ 2 = c ^ 2 * (ti - τ) ^ 2 := by
  rw [h, mul_pow]

/-- If $\|x_i - p\| = c (t_i - \tau)$ in $\mathbb{R}^3$, then the sum of squared coordinate
differences satisfies $\sum_{j=0}^2 (p_j - x_{i,j})^2 = c^2 (t_i - \tau)^2$. -/
theorem sum_sq_sub_eq_mul_sq_of_norm_sub_eq {c ti τ : ℝ} {xi p : EuclideanSpace ℝ (Fin 3)}
    (h : ‖xi - p‖ = c * (ti - τ)) :
    ∑ j : Fin 3, (p j - xi j) ^ 2 = c ^ 2 * (ti - τ) ^ 2 := by
  calc
    ∑ j : Fin 3, (p j - xi j) ^ 2 = ‖p - xi‖ ^ 2 := by
      simpa using (EuclideanSpace.real_norm_sq_eq (p - xi)).symm
    _ = ‖xi - p‖ ^ 2 := by rw [norm_sub_rev]
    _ = c ^ 2 * (ti - τ) ^ 2 := norm_sub_sq_eq_mul_sq_of_norm_sub_eq h

/-- Subtracting $\|x_i - p\|^2 = c^2 (t_i - \tau)^2$ and $\|x_j - p\|^2 = c^2 (t_j - \tau)^2$
eliminates $\|p\|^2$ and yields
$2 \langle x_j - x_i, p \rangle_{\mathbb{R}} = \mathrm{obsRhsEntry}(c, x_i, x_j, t_i, t_j, \tau)$.
-/
theorem two_mul_inner_sub_eq_obsRhsEntry {c ti tj τ : ℝ} {xi xj p : EuclideanSpace ℝ (Fin 3)}
    (hi : ‖xi - p‖ ^ 2 = c ^ 2 * (ti - τ) ^ 2) (hj : ‖xj - p‖ ^ 2 = c ^ 2 * (tj - τ) ^ 2) :
    2 * ⟪xj - xi, p⟫_ℝ = obsRhsEntry c xi xj ti tj τ := by
  have hi' : ‖xi‖ ^ 2 - 2 * ⟪xi, p⟫_ℝ + ‖p‖ ^ 2 = c ^ 2 * (ti - τ) ^ 2 := by
    rwa [norm_sub_sq_real] at hi
  have hj' : ‖xj‖ ^ 2 - 2 * ⟪xj, p⟫_ℝ + ‖p‖ ^ 2 = c ^ 2 * (tj - τ) ^ 2 := by
    rwa [norm_sub_sq_real] at hj
  rw [inner_sub_left, obsRhsEntry_def]
  linarith

/-- Coordinate expansion of the spherical-difference identity:
$\sum_{k=0}^2 2 (x_{j,k} - x_{i,k}) p_k = \mathrm{obsRhsEntry}(c, x_i, x_j, t_i, t_j, \tau)$. -/
theorem sum_two_mul_sub_mul_eq_obsRhsEntry {c ti tj τ : ℝ} {xi xj p : EuclideanSpace ℝ (Fin 3)}
    (hi : ‖xi - p‖ ^ 2 = c ^ 2 * (ti - τ) ^ 2) (hj : ‖xj - p‖ ^ 2 = c ^ 2 * (tj - τ) ^ 2) :
    ∑ k : Fin 3, 2 * (xj k - xi k) * p k = obsRhsEntry c xi xj ti tj τ := by
  rw [← two_mul_inner_sub_eq_obsRhsEntry hi hj, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_assoc, mul_comm]

/-- Matrix-vector form $X p = \frac{1}{2} A$ of the three pairwise spherical-difference identities
when $\|x_m - p\|^2 = c^2 (t_m - \tau)^2$ for all six observation indices $m$. -/
theorem obsMatrix_mulVec_eq_half_obsRhsVec {c τ : ℝ} {x : Fin 6 → EuclideanSpace ℝ (Fin 3)}
    {t_tau : Fin 6 → ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ m : Fin 6, ‖x m - p‖ ^ 2 = c ^ 2 * (t_tau m - τ) ^ 2) :
    obsMatrix x *ᵥ WithLp.ofLp p = (2 : ℝ)⁻¹ • obsRhsVec c x t_tau τ := by
  ext k
  rw [obsMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, obsRhsVec_apply,
    ← two_mul_inner_sub_eq_obsRhsEntry (h (obsPairLow k)) (h (obsPairHigh k))]
  ring

/-- Specialization of $X p = \frac{1}{2} A$ under $\|x_m - p\| = c (t_m - \tau)$ for all
$m \in \mathrm{Fin}\,6$. -/
theorem obsMatrix_mulVec_eq_half_obsRhsVec_of_norm_sub_eq {c τ : ℝ}
    {x : Fin 6 → EuclideanSpace ℝ (Fin 3)} {t_tau : Fin 6 → ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ m : Fin 6, ‖x m - p‖ = c * (t_tau m - τ)) :
    obsMatrix x *ᵥ WithLp.ofLp p = (2 : ℝ)⁻¹ • obsRhsVec c x t_tau τ :=
  obsMatrix_mulVec_eq_half_obsRhsVec fun m ↦ norm_sub_sq_eq_mul_sq_of_norm_sub_eq (h m)

/-- Unique algebraic recovery $p = \frac{1}{2} X^{-1} A$ of $p \in \mathbb{R}^3$ from squared
light-cone distances whenever `obsMatrix x` is invertible. -/
theorem eq_reconstructPoint_of_norm_sub_sq_eq {c τ : ℝ} {x : Fin 6 → EuclideanSpace ℝ (Fin 3)}
    {t_tau : Fin 6 → ℝ} {p : EuclideanSpace ℝ (Fin 3)} (hx : IsUnit (obsMatrix x))
    (h : ∀ m : Fin 6, ‖x m - p‖ ^ 2 = c ^ 2 * (t_tau m - τ) ^ 2) :
    p = reconstructPoint c x t_tau τ := by
  have hdet : IsUnit (obsMatrix x).det := (Matrix.isUnit_iff_isUnit_det (obsMatrix x)).mp hx
  have hmul := congrArg ((obsMatrix x)⁻¹ *ᵥ ·) (obsMatrix_mulVec_eq_half_obsRhsVec h)
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
    Matrix.mulVec_smul] at hmul
  exact congrArg (WithLp.toLp 2) hmul

/-- Unique algebraic recovery $p = \frac{1}{2} X^{-1} A$ of $p \in \mathbb{R}^3$ from the six
light-cone distance equations $\|x_m - p\| = c (t_m - \tau)$ whenever `obsMatrix x` is
invertible. -/
theorem eq_reconstructPoint_of_norm_sub_eq {c τ : ℝ} {x : Fin 6 → EuclideanSpace ℝ (Fin 3)}
    {t_tau : Fin 6 → ℝ} {p : EuclideanSpace ℝ (Fin 3)} (hx : IsUnit (obsMatrix x))
    (h : ∀ m : Fin 6, ‖x m - p‖ = c * (t_tau m - τ)) :
    p = reconstructPoint c x t_tau τ :=
  eq_reconstructPoint_of_norm_sub_sq_eq hx fun m ↦ norm_sub_sq_eq_mul_sq_of_norm_sub_eq (h m)

/-! ### Existence of six boundary points with invertible observation matrix -/

/-- Along any unit ray starting at $p \in \Omega$ in a bounded open set $\Omega$, the supremum of
nonnegative stay-in-$\Omega$ parameters is strictly positive and hits $\mathrm{frontier}\,\Omega$.
-/
private lemma exists_pos_ray_mem_frontier {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) {p u : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ Ω) (hu : ‖u‖ = 1) :
    ∃ s : ℝ, 0 < s ∧ p + s • u ∈ frontier Ω := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ_open p hp
  obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall p
  let S : Set ℝ := {s : ℝ | 0 ≤ s ∧ p + s • u ∈ Ω}
  have hε_mem : ε / 2 ∈ S := by
    refine ⟨by positivity, hball ?_⟩
    rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs, hu, mul_one,
      abs_of_nonneg (by positivity)]
    linarith
  have hS_bdd : BddAbove S := by
    refine ⟨R, fun s hs ↦ ?_⟩
    have hdist : dist (p + s • u) p ≤ R := mem_closedBall.mp (hR hs.2)
    rwa [dist_self_add_left, norm_smul, Real.norm_eq_abs, hu, mul_one, abs_of_nonneg hs.1] at hdist
  let s₀ : ℝ := sSup S
  have hs₀_pos : 0 < s₀ := lt_of_lt_of_le (half_pos hε) (le_csSup hS_bdd hε_mem)
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ p + s • u
  have hγ_cont : Continuous γ := by fun_prop
  have hs₀_clS : s₀ ∈ closure S := csSup_mem_closure ⟨ε / 2, hε_mem⟩ hS_bdd
  have himg : γ '' S ⊆ Ω := by rintro _ ⟨s, hs, rfl⟩; exact hs.2
  have hγ_cl : γ s₀ ∈ closure Ω :=
    closure_mono himg (mem_closure_image hγ_cont.continuousAt hs₀_clS)
  have hγ_not_in : γ s₀ ∉ Ω := by
    intro hin
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.isOpen_iff.mp hΩ_open (γ s₀) hin
    have hmem' : s₀ + δ / 2 ∈ S := by
      refine ⟨by linarith, hδ_ball ?_⟩
      have hsub : γ (s₀ + δ / 2) - γ s₀ = (δ / 2) • u := by simp only [γ, add_smul]; abel
      rw [mem_ball, dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, hu, mul_one,
        abs_of_nonneg (by positivity)]
      linarith
    linarith [le_csSup hS_bdd hmem']
  exact ⟨s₀, hs₀_pos, hΩ_open.frontier_eq ▸ ⟨hγ_cl, hγ_not_in⟩⟩

/-- Interleaves three lower points and three upper points into a six-point tuple. -/
private def interleaveSixPoints {α : Type*} (xLow xHigh : Fin 3 → α) (m : Fin 6) : α :=
  if m.val % 2 = 0 then xLow ⟨m.val / 2, by omega⟩ else xHigh ⟨m.val / 2, by omega⟩

private lemma interleaveSixPoints_obsPairLow {α : Type*} (xLow xHigh : Fin 3 → α) (k : Fin 3) :
    interleaveSixPoints xLow xHigh (obsPairLow k) = xLow k := by fin_cases k <;> rfl

private lemma interleaveSixPoints_obsPairHigh {α : Type*} (xLow xHigh : Fin 3 → α) (k : Fin 3) :
    interleaveSixPoints xLow xHigh (obsPairHigh k) = xHigh k := by fin_cases k <;> rfl

/-- Every nonempty bounded open subset $\Omega \subseteq \mathbb{R}^3$ admits six points on
$\mathrm{frontier}\,\Omega$ whose observation difference matrix `obsMatrix x` is invertible. -/
theorem exists_frontier_sixPoints_isUnit_obsMatrix
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty) :
    ∃ x : Fin 6 → EuclideanSpace ℝ (Fin 3),
      (∀ m : Fin 6, x m ∈ frontier Ω) ∧ IsUnit (obsMatrix x) := by
  obtain ⟨p, hp⟩ := hΩ_ne
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun k ↦ EuclideanSpace.single k (1 : ℝ)
  have he_norm : ∀ k : Fin 3, ‖e k‖ = 1 := fun k ↦ EuclideanSpace.orthonormal_single.1 k
  have hpos_ex : ∀ k : Fin 3, ∃ s : ℝ, 0 < s ∧ p + s • e k ∈ frontier Ω :=
    fun k ↦ exists_pos_ray_mem_frontier hΩ_open hΩ_bdd hp (he_norm k)
  have hneg_ex : ∀ k : Fin 3, ∃ s : ℝ, 0 < s ∧ p + s • (-e k) ∈ frontier Ω :=
    fun k ↦ exists_pos_ray_mem_frontier hΩ_open hΩ_bdd hp (by rw [norm_neg, he_norm k])
  choose sPlus hsPlus_pos hsPlus_mem using hpos_ex
  choose sMinus hsMinus_pos hsMinus_mem using hneg_ex
  let xLow : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun k ↦ p + sMinus k • (-e k)
  let xHigh : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun k ↦ p + sPlus k • e k
  let x : Fin 6 → EuclideanSpace ℝ (Fin 3) := interleaveSixPoints xLow xHigh
  refine ⟨x, ?_, ?_⟩
  · rw [forall_fin6_iff_obsPair]
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · dsimp only [x]; rw [interleaveSixPoints_obsPairLow]; exact hsMinus_mem k
    · dsimp only [x]; rw [interleaveSixPoints_obsPairHigh]; exact hsPlus_mem k
  · have hdiag : obsMatrix x = Matrix.diagonal (fun k : Fin 3 ↦ sPlus k + sMinus k) := by
      ext k j
      simp only [obsMatrix_apply, x, interleaveSixPoints_obsPairHigh,
        interleaveSixPoints_obsPairLow, xHigh, xLow, e, PiLp.add_apply, PiLp.smul_apply,
        PiLp.neg_apply, PiLp.single_apply, smul_eq_mul, Matrix.diagonal_apply]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj, Ne.symm hkj]
    rw [hdiag, Matrix.isUnit_diagonal, Pi.isUnit_iff]
    exact fun k ↦ isUnit_iff_ne_zero.mpr (by linarith [hsPlus_pos k, hsMinus_pos k])

/-! ### Quantitative perturbation bounds for reconstructed source positions -/

/-- Exact linear difference formula for `reconstructPoint` with fixed observation points $x$:
$\mathrm{reconstructPoint}(c, x, t, \tau) - \mathrm{reconstructPoint}(c, x, \tilde{t}, \tau)
= \frac{1}{2} X^{-1} (A - \tilde{A})$. -/
theorem reconstructPoint_sub_reconstructPoint (c : ℝ) (x : Fin 6 → EuclideanSpace ℝ (Fin 3))
    (t_tau t_tau' : Fin 6 → ℝ) (τ : ℝ) :
    reconstructPoint c x t_tau τ - reconstructPoint c x t_tau' τ =
      WithLp.toLp 2
        ((2 : ℝ)⁻¹ • ((obsMatrix x)⁻¹ *ᵥ (obsRhsVec c x t_tau τ - obsRhsVec c x t_tau' τ))) := by
  ext j
  simp [Matrix.mulVec_sub, mul_sub]

/-- Subtracting two spherical-difference scalars with the same observation pair $(x_i, x_j)$ cancels
$\|x_j\|^2 - \|x_i\|^2$ and factors as a difference of arrival-time squares. -/
theorem obsRhsEntry_sub_obsRhsEntry (c : ℝ) (xi xj : EuclideanSpace ℝ (Fin 3))
    (ti tj ti' tj' τ : ℝ) :
    obsRhsEntry c xi xj ti tj τ - obsRhsEntry c xi xj ti' tj' τ =
      c ^ 2 * (ti - ti') * (ti + ti' - 2 * τ) - c ^ 2 * (tj - tj') * (tj + tj' - 2 * τ) := by
  rw [obsRhsEntry_def, obsRhsEntry_def]
  ring

/-- Quantitative Lipschitz bound on `obsRhsEntry` with respect to the arrival times when
$t_i, \tilde{t}_i, t_j, \tilde{t}_j \in [\tau, T_{\mathrm{obs}}]$. -/
theorem abs_obsRhsEntry_sub_le (c : ℝ) (xi xj : EuclideanSpace ℝ (Fin 3))
    {ti ti' tj tj' τ T_obs : ℝ} (hti : ti ∈ Icc τ T_obs) (hti' : ti' ∈ Icc τ T_obs)
    (htj : tj ∈ Icc τ T_obs) (htj' : tj' ∈ Icc τ T_obs) :
    |obsRhsEntry c xi xj ti tj τ - obsRhsEntry c xi xj ti' tj' τ| ≤
      2 * c ^ 2 * (T_obs - τ) * (|ti - ti'| + |tj - tj'|) := by
  rw [obsRhsEntry_sub_obsRhsEntry]
  have hsum_i : |ti + ti' - 2 * τ| ≤ 2 * (T_obs - τ) := by
    rw [abs_of_nonneg (by linarith [hti.1, hti'.1])]; linarith [hti.2, hti'.2]
  have hsum_j : |tj + tj' - 2 * τ| ≤ 2 * (T_obs - τ) := by
    rw [abs_of_nonneg (by linarith [htj.1, htj'.1])]; linarith [htj.2, htj'.2]
  calc
    |c ^ 2 * (ti - ti') * (ti + ti' - 2 * τ) - c ^ 2 * (tj - tj') * (tj + tj' - 2 * τ)| ≤
        |c ^ 2 * (ti - ti') * (ti + ti' - 2 * τ)| +
          |c ^ 2 * (tj - tj') * (tj + tj' - 2 * τ)| := abs_sub _ _
    _ = c ^ 2 * |ti - ti'| * |ti + ti' - 2 * τ| +
          c ^ 2 * |tj - tj'| * |tj + tj' - 2 * τ| := by simp [abs_mul, abs_of_nonneg (sq_nonneg c)]
    _ ≤ c ^ 2 * |ti - ti'| * (2 * (T_obs - τ)) +
          c ^ 2 * |tj - tj'| * (2 * (T_obs - τ)) := by gcongr
    _ = 2 * c ^ 2 * (T_obs - τ) * (|ti - ti'| + |tj - tj'|) := by ring

private lemma norm_le_sum_abs (v : EuclideanSpace ℝ (Fin 3)) : ‖v‖ ≤ ∑ i : Fin 3, |v i| := by
  have hnonneg : 0 ≤ ∑ i : Fin 3, |v i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [← sq_le_sq₀ (norm_nonneg v) hnonneg, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three, Fin.sum_univ_three]
  nlinarith [abs_nonneg (v 0), abs_nonneg (v 1), abs_nonneg (v 2),
    sq_abs (v 0), sq_abs (v 1), sq_abs (v 2)]

/-- Whenever `obsMatrix x` is invertible, the sum of absolute values of all entries of
`(obsMatrix x)⁻¹` is strictly positive. -/
theorem sum_abs_inv_obsMatrix_pos {x : Fin 6 → EuclideanSpace ℝ (Fin 3)}
    (hx : IsUnit (obsMatrix x)) :
    0 < ∑ i : Fin 3, ∑ k : Fin 3, |(obsMatrix x)⁻¹ i k| := by
  by_contra hnot
  have hle : ∑ i : Fin 3, ∑ k : Fin 3, |(obsMatrix x)⁻¹ i k| ≤ 0 := not_lt.mp hnot
  have hzero_inv : (obsMatrix x)⁻¹ = 0 := by
    ext i k
    have hsum_i : ∑ j : Fin 3, |(obsMatrix x)⁻¹ i j| = 0 :=
      le_antisymm
        ((Finset.single_le_sum (fun m _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ i)).trans hle)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hik : |(obsMatrix x)⁻¹ i k| = 0 :=
      le_antisymm
        ((Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)).trans hsum_i.le)
        (abs_nonneg _)
    exact abs_eq_zero.mp hik
  have hdet : IsUnit (obsMatrix x).det := (Matrix.isUnit_iff_isUnit_det (obsMatrix x)).mp hx
  have hone : (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
    rw [← Matrix.nonsing_inv_mul (obsMatrix x) hdet, hzero_inv, zero_mul]
  exact one_ne_zero (congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) hone)

/-- Sharp entrywise-sum Lipschitz bound on the reconstructed point position with respect to arrival
times in $[\tau, T_{\mathrm{obs}}]$. -/
theorem norm_reconstructPoint_sub_le_sum_abs (c : ℝ) (x : Fin 6 → EuclideanSpace ℝ (Fin 3))
    (t_tau t_tau' : Fin 6 → ℝ) {τ T_obs : ℝ}
    (ht : ∀ m : Fin 6, t_tau m ∈ Icc τ T_obs ∧ t_tau' m ∈ Icc τ T_obs) :
    ‖reconstructPoint c x t_tau τ - reconstructPoint c x t_tau' τ‖ ≤
      (∑ i : Fin 3, ∑ k : Fin 3, |(obsMatrix x)⁻¹ i k|) * c ^ 2 * (T_obs - τ) *
        Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 3 ↦
          |t_tau (obsPairLow k) - t_tau' (obsPairLow k)| +
            |t_tau (obsPairHigh k) - t_tau' (obsPairHigh k)|) := by
  let S : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 3 ↦
    |t_tau (obsPairLow k) - t_tau' (obsPairLow k)| +
      |t_tau (obsPairHigh k) - t_tau' (obsPairHigh k)|)
  let ΔA : Fin 3 → ℝ := obsRhsVec c x t_tau τ - obsRhsVec c x t_tau' τ
  have hT : 0 ≤ T_obs - τ := by linarith [(ht 0).1.1, (ht 0).1.2]
  have hΔA : ∀ k : Fin 3, |ΔA k| ≤ 2 * c ^ 2 * (T_obs - τ) * S := fun k ↦ by
    have hle : |t_tau (obsPairLow k) - t_tau' (obsPairLow k)| +
        |t_tau (obsPairHigh k) - t_tau' (obsPairHigh k)| ≤ S :=
      Finset.le_sup' (fun j : Fin 3 ↦ |t_tau (obsPairLow j) - t_tau' (obsPairLow j)| +
        |t_tau (obsPairHigh j) - t_tau' (obsPairHigh j)|) (Finset.mem_univ k)
    exact (abs_obsRhsEntry_sub_le c _ _ (ht (obsPairLow k)).1 (ht (obsPairLow k)).2
      (ht (obsPairHigh k)).1 (ht (obsPairHigh k)).2).trans
        (mul_le_mul_of_nonneg_left hle (by positivity))
  have hcoord : ∀ i : Fin 3,
      |(reconstructPoint c x t_tau τ - reconstructPoint c x t_tau' τ) i| ≤
        (∑ k : Fin 3, |(obsMatrix x)⁻¹ i k|) * c ^ 2 * (T_obs - τ) * S := fun i ↦ by
    rw [reconstructPoint_sub_reconstructPoint]
    change |(2 : ℝ)⁻¹ * ∑ k : Fin 3, (obsMatrix x)⁻¹ i k * ΔA k| ≤ _
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
    calc
      (2 : ℝ)⁻¹ * |∑ k : Fin 3, (obsMatrix x)⁻¹ i k * ΔA k| ≤
          (2 : ℝ)⁻¹ * ∑ k : Fin 3, |(obsMatrix x)⁻¹ i k * ΔA k| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ = (2 : ℝ)⁻¹ * ∑ k : Fin 3, |(obsMatrix x)⁻¹ i k| * |ΔA k| := by simp_rw [abs_mul]
      _ ≤ (2 : ℝ)⁻¹ * ∑ k : Fin 3, |(obsMatrix x)⁻¹ i k| * (2 * c ^ 2 * (T_obs - τ) * S) := by
        gcongr with k _; exact hΔA k
      _ = (∑ k : Fin 3, |(obsMatrix x)⁻¹ i k|) * c ^ 2 * (T_obs - τ) * S := by
        rw [← Finset.sum_mul]; ring
  calc
    ‖reconstructPoint c x t_tau τ - reconstructPoint c x t_tau' τ‖ ≤
        ∑ i : Fin 3, |(reconstructPoint c x t_tau τ - reconstructPoint c x t_tau' τ) i| :=
      norm_le_sum_abs _
    _ ≤ ∑ i : Fin 3, (∑ k : Fin 3, |(obsMatrix x)⁻¹ i k|) * c ^ 2 * (T_obs - τ) * S :=
      Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (∑ i : Fin 3, ∑ k : Fin 3, |(obsMatrix x)⁻¹ i k|) * c ^ 2 * (T_obs - τ) * S := by
      simp_rw [← Finset.sum_mul]

/-- Unconditionally strictly positive-prefactor Lipschitz bound on the reconstructed point position
with respect to arrival times in $[\tau, T_{\mathrm{obs}}]$, with matrix factor
$(\sum_{i,k} |(X^{-1})_{ik}| + 1) > 0$. -/
theorem norm_reconstructPoint_sub_le (c : ℝ) (x : Fin 6 → EuclideanSpace ℝ (Fin 3))
    (t_tau t_tau' : Fin 6 → ℝ) {τ T_obs : ℝ}
    (ht : ∀ m : Fin 6, t_tau m ∈ Icc τ T_obs ∧ t_tau' m ∈ Icc τ T_obs) :
    ‖reconstructPoint c x t_tau τ - reconstructPoint c x t_tau' τ‖ ≤
      (∑ i : Fin 3, ∑ k : Fin 3, |(obsMatrix x)⁻¹ i k| + 1) * c ^ 2 * (T_obs - τ) *
        Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 3 ↦
          |t_tau (obsPairLow k) - t_tau' (obsPairLow k)| +
            |t_tau (obsPairHigh k) - t_tau' (obsPairHigh k)|) := by
  have hT : 0 ≤ T_obs - τ := by linarith [(ht 0).1.1, (ht 0).1.2]
  have hS : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 3 ↦
      |t_tau (obsPairLow k) - t_tau' (obsPairLow k)| +
        |t_tau (obsPairHigh k) - t_tau' (obsPairHigh k)|) :=
    le_trans (by positivity)
      (Finset.le_sup' (fun k : Fin 3 ↦ |t_tau (obsPairLow k) - t_tau' (obsPairLow k)| +
        |t_tau (obsPairHigh k) - t_tau' (obsPairHigh k)|) (Finset.mem_univ 0))
  refine (norm_reconstructPoint_sub_le_sum_abs c x t_tau t_tau' ht).trans ?_
  gcongr
  linarith

/-! ### Rational six-point sphere family with small transverse separation -/

/-- Six points on the sphere of radius $R$ centered at the origin in $\mathbb{R}^3$ parameterized
rationally by $\varepsilon$: a symmetric stereographic pair in the $(x_0, x_1)$-plane with
$|x_0| = 2 R |\varepsilon| / (1 + \varepsilon^2)$ together with the $\pm R$ poles along the second
and third coordinate axes. -/
def rationalSphereSixPoints (R ε : ℝ) : Fin 6 → EuclideanSpace ℝ (Fin 3)
  | ⟨0, _⟩ => WithLp.toLp 2 ![2 * R * ε / (1 + ε ^ 2), R * (1 - ε ^ 2) / (1 + ε ^ 2), 0]
  | ⟨1, _⟩ => WithLp.toLp 2 ![-2 * R * ε / (1 + ε ^ 2), R * (1 - ε ^ 2) / (1 + ε ^ 2), 0]
  | ⟨2, _⟩ => WithLp.toLp 2 ![0, -R, 0]
  | ⟨3, _⟩ => WithLp.toLp 2 ![0, R, 0]
  | ⟨4, _⟩ => WithLp.toLp 2 ![0, 0, -R]
  | ⟨5, _⟩ => WithLp.toLp 2 ![0, 0, R]

@[simp, grind =]
theorem rationalSphereSixPoints_zero (R ε : ℝ) :
    rationalSphereSixPoints R ε 0 =
      WithLp.toLp 2 ![2 * R * ε / (1 + ε ^ 2), R * (1 - ε ^ 2) / (1 + ε ^ 2), 0] := by rfl

@[simp, grind =]
theorem rationalSphereSixPoints_one (R ε : ℝ) :
    rationalSphereSixPoints R ε 1 =
      WithLp.toLp 2 ![-2 * R * ε / (1 + ε ^ 2), R * (1 - ε ^ 2) / (1 + ε ^ 2), 0] := by rfl

@[simp, grind =]
theorem rationalSphereSixPoints_two (R ε : ℝ) :
    rationalSphereSixPoints R ε 2 = WithLp.toLp 2 ![0, -R, 0] := by rfl

@[simp, grind =]
theorem rationalSphereSixPoints_three (R ε : ℝ) :
    rationalSphereSixPoints R ε 3 = WithLp.toLp 2 ![0, R, 0] := by rfl

@[simp, grind =]
theorem rationalSphereSixPoints_four (R ε : ℝ) :
    rationalSphereSixPoints R ε 4 = WithLp.toLp 2 ![0, 0, -R] := by rfl

@[simp, grind =]
theorem rationalSphereSixPoints_five (R ε : ℝ) :
    rationalSphereSixPoints R ε 5 = WithLp.toLp 2 ![0, 0, R] := by rfl

private lemma rationalSphereSixPoints_norm_sq (R ε : ℝ) (m : Fin 6) :
    ‖rationalSphereSixPoints R ε m‖ ^ 2 = R ^ 2 := by
  have hden : (1 + ε ^ 2) ≠ 0 := by positivity
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  fin_cases m <;> simp [rationalSphereSixPoints] <;> field_simp <;> ring

/-- Every point of `rationalSphereSixPoints R ε` has Euclidean norm $R$ when $0 \le R$. -/
theorem norm_rationalSphereSixPoints {R ε : ℝ} (hR : 0 ≤ R) (m : Fin 6) :
    ‖rationalSphereSixPoints R ε m‖ = R := by
  rw [← sq_eq_sq₀ (norm_nonneg _) hR, rationalSphereSixPoints_norm_sq]

/-- Every point of `rationalSphereSixPoints R ε` lies on $\mathrm{frontier}(B(0, R))$ when
$R > 0$. -/
theorem rationalSphereSixPoints_mem_frontier_ball {R ε : ℝ} (hR : 0 < R) :
    ∀ m : Fin 6,
      rationalSphereSixPoints R ε m ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R) := by
  intro m
  rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 3)) hR.ne', mem_sphere_zero_iff_norm]
  exact norm_rationalSphereSixPoints hR.le m

/-- The observation difference matrix of `rationalSphereSixPoints R ε` is diagonal with entries
$-4 R \varepsilon / (1 + \varepsilon^2)$, $2 R$, and $2 R$. -/
theorem obsMatrix_rationalSphereSixPoints (R ε : ℝ) :
    obsMatrix (rationalSphereSixPoints R ε) =
      Matrix.diagonal ![-4 * R * ε / (1 + ε ^ 2), 2 * R, 2 * R] := by
  ext k j
  fin_cases k <;> fin_cases j <;> simp [obsMatrix_apply, Matrix.diagonal] <;> ring

/-- For $R > 0$ and $\varepsilon > 0$, `obsMatrix (rationalSphereSixPoints R ε)` is invertible. -/
theorem isUnit_obsMatrix_rationalSphereSixPoints {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    IsUnit (obsMatrix (rationalSphereSixPoints R ε)) := by
  rw [obsMatrix_rationalSphereSixPoints, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro k
  fin_cases k
  · change IsUnit (-4 * R * ε / (1 + ε ^ 2))
    exact isUnit_iff_ne_zero.mpr (div_ne_zero (by linarith [mul_pos hR hε]) (by positivity))
  · change IsUnit (2 * R)
    exact isUnit_iff_ne_zero.mpr (by linarith)
  · change IsUnit (2 * R)
    exact isUnit_iff_ne_zero.mpr (by linarith)

/-- Explicit diagonal inverse of `obsMatrix (rationalSphereSixPoints R ε)` for $R > 0$ and
$\varepsilon > 0$. -/
theorem inv_obsMatrix_rationalSphereSixPoints {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    (obsMatrix (rationalSphereSixPoints R ε))⁻¹ =
      Matrix.diagonal ![-(1 + ε ^ 2) / (4 * R * ε), (2 * R)⁻¹, (2 * R)⁻¹] := by
  refine Matrix.inv_eq_left_inv ?_
  rw [obsMatrix_rationalSphereSixPoints, Matrix.diagonal_mul_diagonal]
  ext k j
  have hR' : R ≠ 0 := hR.ne'
  have hε' : ε ≠ 0 := hε.ne'
  have hden : 1 + ε ^ 2 ≠ 0 := by positivity
  fin_cases k <;> fin_cases j <;> simp [Matrix.diagonal] <;> field_simp; ring

/-- For $R > 0$ and $\varepsilon > 0$, the first coordinate of every point in
`rationalSphereSixPoints R ε` is bounded in absolute value by $2 R \varepsilon$. -/
theorem abs_coord_zero_rationalSphereSixPoints_le {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∀ m : Fin 6, |rationalSphereSixPoints R ε m 0| ≤ 2 * R * ε := by
  have hprod : 0 < 2 * R * ε := by positivity
  have hden : 1 ≤ 1 + ε ^ 2 := by nlinarith
  have hdiv : 2 * R * ε / (1 + ε ^ 2) ≤ 2 * R * ε := div_le_self hprod.le hden
  intro m
  fin_cases m
  · change |2 * R * ε / (1 + ε ^ 2)| ≤ 2 * R * ε
    rwa [abs_of_pos (div_pos hprod (by positivity))]
  · change |-2 * R * ε / (1 + ε ^ 2)| ≤ 2 * R * ε
    have hneg : -2 * R * ε / (1 + ε ^ 2) = -(2 * R * ε / (1 + ε ^ 2)) := by ring
    rwa [hneg, abs_neg, abs_of_pos (div_pos hprod (by positivity))]
  · simp [hprod.le]
  · simp [hprod.le]
  · simp [hprod.le]
  · simp [hprod.le]

end Papers.arxiv_2203_07164
