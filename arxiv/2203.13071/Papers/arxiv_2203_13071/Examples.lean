module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
James Guthrie, "Inner and Outer Approximations of Star-Convex Semialgebraic Sets",
arXiv:2203.13071 (v1), https://arxiv.org/abs/2203.13071.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2203_13071.Basic
public import Papers.arxiv_2203_13071.ScalingObjective
public import Papers.arxiv_2203_13071.KernelApprox
public import PaperLib.Algebra.Order.Positivstellensatz
public import PaperLib.Optimization.SumOfSquares.GramMatrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Section 6: Polynomial Examples, Non-Star-Convex Lower Bound, and Joint Non-Vacuity

This module formalizes the concrete mathematical examples from Section 6 of James Guthrie's
*Inner and Outer Approximations of Star-Convex Semialgebraic Sets* (`arXiv:2203.13071`), together
with explicit joint non-vacuity and intended-domain witnesses for the main approximation and
kernel theorems:

- **Example A (Section 6.1 — Polynomial matrix inequality, Henrion–Lasserre)**:
  $\mathcal{X}_A = \bigl\{ x \in \mathbb{R}^2 \;\big|\;
  \begin{bmatrix} 1 - 16 x_1 x_2 & x_1 \\ x_1 & 1 - x_1^2 - x_2^2 \end{bmatrix} \succeq 0 \bigr\}$,
  represented both directly via the symmetric $2 \times 2$ polynomial matrix `pmiMatrix` and
  equivalently via its principal-minor polynomial family `pmiPolys`:
  $1 - 16 x_1 x_2 \ge 0$, $1 - x_1^2 - x_2^2 \ge 0$, and
  $(1 - 16 x_1 x_2)(1 - x_1^2 - x_2^2) - x_1^2 \ge 0$ (`pmiSet_eq_semialgebraicSet`), together
  with compactness, $0 \in \mathrm{int}(\mathcal{X}_A)$, and star-convexity at $0$
  (`zero_mem_starKernel_pmiSet`).
- **Example B (Section 6.2 — Discrete-time stabilizability region)**:
  $\mathcal{X}_B = \{ x \in \mathbb{R}^2 \mid g_i(x) \le 1 \text{ for } i \in \mathrm{Fin}\, 4 \}$
  where $g_0 = -2 x_2$, $g_1 = 4 x_1 + 3 x_2 - 1$,
  $g_2 = 28 x_1 + 5 x_2 + 24 x_1 x_2 + 18 x_2^2 - 9$, and
  $g_3 = x_2 + 8 x_1^2 + 2 x_1 x_2 + x_2^2 + 8 x_1^2 x_2 + 6 x_1 x_2^2$.
  We prove compactness of $\mathcal{X}_B$, $0 \in \mathrm{int}(\mathcal{X}_B)$, and
  $0 \in \mathrm{ker}(\mathcal{X}_B)$.
- **Example E (Section 6.4 — Non-star-convex truncated annulus)**:
  $\mathcal{X}_E(r, c) = \{ x \in \mathbb{R}^2 \mid
  r^2 \le (x_1 - c)^2 + x_2^2 \le 1,\; x_1 \le c \}$
  for $0 < r < c < 1$. We prove compactness, $0 \in \mathrm{int}(\mathcal{X}_E)$, emptiness of the
  star kernel ($\mathrm{ker}(\mathcal{X}_E) = \emptyset$ via the boundary points $(c, \pm r)$),
  and the exact closed-form scaling lower bound from Footnote 5:
  $s_{\mathrm{lb}}(r, c) = (c^2 + r^2) / (c^2 - r^2) = \|p_2\| / \|p_1\|$ where
  $p_2 = (c, r)$, $p_1 = (c + r \cos \phi, r \sin \phi)$, and $\phi = \pi/2 + 2 \arctan(r/c)$
  (`nonStarConvex_ray_gap_witness` and `nonStarConvex_scale_lowerbound`).
- **Intended-domain joint inhabitation witnesses**: concrete SOS feasibility witness for
  `FindApproxFeasible` on the unit disk (`unitDisk_findApproxFeasible_witness`).

## Main declarations

- `pmiMatrix`, `pmiPolys`, `pmiSet`,
  `Papers.arxiv_2203_13071.pmiSet_eq_semialgebraicSet`, `Papers.arxiv_2203_13071.isCompact_pmiSet`,
  `zero_mem_interior_pmiSet`, `zero_mem_starKernel_pmiSet`.
- `Papers.arxiv_2203_13071.stabilizabilityPolys`, `Papers.arxiv_2203_13071.stabilizabilitySet`,
  `Papers.arxiv_2203_13071.isCompact_stabilizabilitySet`,
  `Papers.arxiv_2203_13071.zero_mem_interior_stabilizabilitySet`,
  `Papers.arxiv_2203_13071.zero_mem_starKernel_stabilizabilitySet`.
- `Papers.arxiv_2203_13071.nonStarConvexSet`, `Papers.arxiv_2203_13071.nonStarConvexPolys`,
  `Papers.arxiv_2203_13071.nonStarConvexSet_eq_semialgebraicSet`,
  `Papers.arxiv_2203_13071.isCompact_nonStarConvexSet`,
  `Papers.arxiv_2203_13071.zero_mem_interior_nonStarConvexSet`,
  `Papers.arxiv_2203_13071.starKernel_nonStarConvexSet_eq_empty`,
  `Papers.arxiv_2203_13071.nonStarConvex_ray_gap_witness`,
  `Papers.arxiv_2203_13071.nonStarConvex_scale_lowerbound`,
  `Papers.arxiv_2203_13071.nonStarConvex_footnote_ratio_eq`.
- `Papers.arxiv_2203_13071.unitDisk_findApproxFeasible_witness`.

## Source correspondence

Corresponds to `ms.tex`:
- Section 6.1 (Polynomial matrix inequality): `Papers.arxiv_2203_13071.pmiMatrix`,
  `Papers.arxiv_2203_13071.pmiPolys`, `Papers.arxiv_2203_13071.pmiSet_eq_semialgebraicSet`,
  `Papers.arxiv_2203_13071.isCompact_pmiSet`, `Papers.arxiv_2203_13071.zero_mem_interior_pmiSet`,
  `Papers.arxiv_2203_13071.zero_mem_starKernel_pmiSet`.
- Section 6.2 (Discrete-time stabilizability region): `stabilizabilityPolys`,
  `stabilizabilitySet`, `isCompact_stabilizabilitySet`,
  `Papers.arxiv_2203_13071.zero_mem_interior_stabilizabilitySet`,
  `Papers.arxiv_2203_13071.zero_mem_starKernel_stabilizabilitySet`.
- Section 6.4 (Non-star-convex set & Footnote 5): `Papers.arxiv_2203_13071.nonStarConvexSet`,
  `Papers.arxiv_2203_13071.nonStarConvexPolys`,
  `Papers.arxiv_2203_13071.nonStarConvexSet_eq_semialgebraicSet`,
  `Papers.arxiv_2203_13071.isCompact_nonStarConvexSet`,
  `Papers.arxiv_2203_13071.zero_mem_interior_nonStarConvexSet`,
  `Papers.arxiv_2203_13071.starKernel_nonStarConvexSet_eq_empty`,
  `Papers.arxiv_2203_13071.nonStarConvex_ray_gap_witness`,
  `Papers.arxiv_2203_13071.nonStarConvex_scale_lowerbound`,
  `Papers.arxiv_2203_13071.nonStarConvex_footnote_ratio_eq`.
-/

@[expose] public section

open MvPolynomial Set Metric Real
open scoped Pointwise Topology Matrix

namespace Papers.arxiv_2203_13071

/-! ### Section 6.1: Polynomial Matrix Inequality (Example A) -/

section ExamplePMI

/-- The symmetric $2 \times 2$ polynomial matrix `[[1 - 16 x₀ x₁, x₀], [x₀, 1 - x₀² - x₁²]]`. -/
noncomputable def pmiMatrix (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 1 - 16 * x.ofLp 0 * x.ofLp 1
    | ⟨0, _⟩, ⟨1, _⟩ => x.ofLp 0
    | ⟨1, _⟩, ⟨0, _⟩ => x.ofLp 0
    | ⟨1, _⟩, ⟨1, _⟩ => 1 - x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2

/-- The polynomial matrix inequality set `{ x ∈ ℝ² | pmiMatrix x ⪰ 0 }`. -/
def pmiSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (pmiMatrix x).PosSemidef}

/-- Equivalent basic closed semialgebraic representation `g_i(x) ≤ 1` of `pmiSet`:
- `g₀(x) = 16 x₀ x₁`,
- `g₁(x) = x₀² + x₁²`,
- `g₂(x) = 1 - (1 - 16 x₀ x₁)(1 - x₀² - x₁²) + x₀²`. -/
noncomputable def pmiPolys : Fin 3 → MvPolynomial (Fin 2) ℝ
  | ⟨0, _⟩ => C 16 * X 0 * X 1
  | ⟨1, _⟩ => X 0 ^ 2 + X 1 ^ 2
  | ⟨2, _⟩ => 1 - (1 - C 16 * X 0 * X 1) * (1 - X 0 ^ 2 - X 1 ^ 2) + X 0 ^ 2

/-- `pmiMatrix x` is positive semidefinite iff all three inequalities `evalPoly (pmiPolys i) x ≤ 1`
hold. -/
theorem pmiSet_eq_semialgebraicSet : pmiSet = semialgebraicSet pmiPolys := by
  ext x
  set u : ℝ := x.ofLp 0
  set v : ℝ := x.ofLp 1
  have hpoly0 : evalPoly (pmiPolys 0) x ≤ 1 ↔ 0 ≤ 1 - 16 * u * v := by
    simp only [pmiPolys, evalPoly_mul, evalPoly_C, evalPoly_X]
    constructor <;> intro h <;> linarith
  have hpoly1 : evalPoly (pmiPolys 1) x ≤ 1 ↔ 0 ≤ 1 - u ^ 2 - v ^ 2 := by
    simp only [pmiPolys, evalPoly_add, evalPoly_pow, evalPoly_X]
    constructor <;> intro h <;> linarith
  have hpoly2 : evalPoly (pmiPolys 2) x ≤ 1 ↔
      0 ≤ (1 - 16 * u * v) * (1 - u ^ 2 - v ^ 2) - u ^ 2 := by
    simp only [pmiPolys, evalPoly_add, evalPoly_sub, evalPoly_one, evalPoly_mul, evalPoly_C,
      evalPoly_pow, evalPoly_X]
    constructor <;> intro h <;> linarith
  constructor
  · intro hpsd i
    have hdiag0 : 0 ≤ (pmiMatrix x) 0 0 := by
      have hq := hpsd.dotProduct_mulVec_nonneg ![1, 0]
      simpa [pmiMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hq
    have hdiag1 : 0 ≤ (pmiMatrix x) 1 1 := by
      have hq := hpsd.dotProduct_mulVec_nonneg ![0, 1]
      simpa [pmiMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hq
    have hdet : 0 ≤ (pmiMatrix x).det := hpsd.det_nonneg
    rw [Matrix.det_fin_two] at hdet
    fin_cases i
    · exact hpoly0.mpr (by simpa [pmiMatrix, u, v, mul_assoc] using hdiag0)
    · exact hpoly1.mpr (by simpa [pmiMatrix, u, v] using hdiag1)
    · exact hpoly2.mpr (by simpa [pmiMatrix, u, v, mul_assoc, pow_two] using hdet)
  · intro hsem
    have h0 : 0 ≤ 1 - 16 * u * v := hpoly0.mp (hsem 0)
    have h1 : 0 ≤ 1 - u ^ 2 - v ^ 2 := hpoly1.mp (hsem 1)
    have h2 : 0 ≤ (1 - 16 * u * v) * (1 - u ^ 2 - v ^ 2) - u ^ 2 := hpoly2.mp (hsem 2)
    refine ⟨?_, fun w ↦ ?_⟩
    · ext a b
      fin_cases a <;> fin_cases b <;> simp [pmiMatrix]
    · simp only [star_trivial, pmiMatrix, Matrix.of_apply]
      set a := 1 - 16 * u * v
      set b := 1 - u ^ 2 - v ^ 2
      have hlhs : (w.sum fun i xi ↦ w.sum fun j xj ↦
          (xi * (match i, j with
            | ⟨0, _⟩, ⟨0, _⟩ => a
            | ⟨0, _⟩, ⟨1, _⟩ => x.ofLp 0
            | ⟨1, _⟩, ⟨0, _⟩ => x.ofLp 0
            | ⟨1, _⟩, ⟨1, _⟩ => b)) * xj) =
          a * w 0 ^ 2 + 2 * u * w 0 * w 1 + b * w 1 ^ 2 := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
        rw [Fin.sum_univ_two]
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
        rw [Fin.sum_univ_two, Fin.sum_univ_two]
        simp [u]
        ring
      rw [hlhs]
      rcases h0.eq_or_lt with ha0 | ha_pos
      · have hu0 : u = 0 := by nlinarith
        rw [← ha0, hu0]
        nlinarith [sq_nonneg (w 1)]
      · have hsq : a * (a * w 0 ^ 2 + 2 * u * w 0 * w 1 + b * w 1 ^ 2) =
            (a * w 0 + u * w 1) ^ 2 + (a * b - u ^ 2) * w 1 ^ 2 := by ring
        have hrhs : 0 ≤ (a * w 0 + u * w 1) ^ 2 + (a * b - u ^ 2) * w 1 ^ 2 :=
          add_nonneg (sq_nonneg _) (mul_nonneg h2 (sq_nonneg _))
        nlinarith

/-- `pmiSet` is compact (contained in the closed unit disk `closedBall 0 1`). -/
theorem isCompact_pmiSet : IsCompact pmiSet := by
  rw [pmiSet_eq_semialgebraicSet]
  have hsub : semialgebraicSet pmiPolys ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro x hx
    have h1 : evalPoly (pmiPolys 1) x ≤ 1 := hx 1
    simp only [pmiPolys, evalPoly_add, evalPoly_pow, evalPoly_X] at h1
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin 2, ‖x.ofLp i‖ ^ 2 ≤ 1 ^ 2 := by
      rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      linarith
    calc √(∑ i : Fin 2, ‖x.ofLp i‖ ^ 2) ≤ √(1 ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 1 := by norm_num
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).of_isClosed_subset
    (isClosed_semialgebraicSet pmiPolys) hsub

private lemma mem_interior_semialgebraicSet_of_lt {n m : ℕ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hlt : ∀ i : Fin m, evalPoly (g i) x < 1) :
    x ∈ interior (semialgebraicSet g) := by
  have hopen : IsOpen (⋂ i : Fin m, (evalPoly (g i)) ⁻¹' Iio 1) :=
    isOpen_iInter_of_finite fun i ↦ isOpen_Iio.preimage (continuous_evalPoly (g i))
  have hsub : (⋂ i : Fin m, (evalPoly (g i)) ⁻¹' Iio 1) ⊆ semialgebraicSet g := by
    intro y hy i
    simp only [mem_iInter, mem_preimage, mem_Iio] at hy
    exact (hy i).le
  refine mem_interior.mpr ⟨_, hsub, hopen, ?_⟩
  simp only [mem_iInter, mem_preimage, mem_Iio]
  exact hlt

/-- `0 ∈ interior pmiSet`. -/
theorem zero_mem_interior_pmiSet :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior pmiSet := by
  rw [pmiSet_eq_semialgebraicSet]
  refine mem_interior_semialgebraicSet_of_lt fun i ↦ ?_
  fin_cases i <;> simp [pmiPolys]

/-- The origin belongs to the star kernel of `pmiSet`. -/
theorem zero_mem_starKernel_pmiSet :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ Convex.starKernel pmiSet := by
  rw [pmiSet_eq_semialgebraicSet, Convex.mem_starKernel_iff, starConvex_zero_iff]
  intro x hx t ht0 ht1
  have hx0 : 0 ≤ 1 - 16 * x.ofLp 0 * x.ofLp 1 := by
    have h := hx 0; simp only [pmiPolys, evalPoly_mul, evalPoly_C, evalPoly_X] at h; linarith
  have hx1 : 0 ≤ 1 - x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2 := by
    have h := hx 1; simp only [pmiPolys, evalPoly_add, evalPoly_pow, evalPoly_X] at h; linarith
  have hx2 : 0 ≤ (1 - 16 * x.ofLp 0 * x.ofLp 1) * (1 - x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2) -
      x.ofLp 0 ^ 2 := by
    have h := hx 2
    simp only [pmiPolys, evalPoly_add, evalPoly_sub, evalPoly_one, evalPoly_mul, evalPoly_C,
      evalPoly_pow, evalPoly_X] at h
    linarith
  set u := x.ofLp 0
  set v := x.ofLp 1
  have ht2_le : t ^ 2 ≤ 1 := by nlinarith
  have ht0_le : 0 ≤ 1 - t ^ 2 := sub_nonneg.mpr ht2_le
  have h_a : 0 ≤ 1 - 16 * (t * u) * (t * v) := by
    have heq : 1 - 16 * (t * u) * (t * v) = (1 - t ^ 2) + t ^ 2 * (1 - 16 * u * v) := by ring
    rw [heq]
    exact add_nonneg ht0_le (mul_nonneg (sq_nonneg t) hx0)
  have h_b : 0 ≤ 1 - (t * u) ^ 2 - (t * v) ^ 2 := by
    have heq : 1 - (t * u) ^ 2 - (t * v) ^ 2 = (1 - t ^ 2) + t ^ 2 * (1 - u ^ 2 - v ^ 2) := by
      ring
    rw [heq]
    exact add_nonneg ht0_le (mul_nonneg (sq_nonneg t) hx1)
  have h_det : 0 ≤ (1 - 16 * (t * u) * (t * v)) * (1 - (t * u) ^ 2 - (t * v) ^ 2) -
      (t * u) ^ 2 := by
    have hAB_ge : u ^ 2 ≤ (1 - 16 * u * v) * (1 - u ^ 2 - v ^ 2) := by linarith
    have hu2_le1 : u ^ 2 ≤ 1 := by nlinarith [sq_nonneg v]
    have hsum_ge : u ^ 2 ≤ (1 - 16 * u * v) + (1 - u ^ 2 - v ^ 2) := by
      have h4 : 4 * u ^ 2 ≤ ((1 - 16 * u * v) + (1 - u ^ 2 - v ^ 2)) ^ 2 := by
        nlinarith [sq_nonneg ((1 - 16 * u * v) - (1 - u ^ 2 - v ^ 2))]
      have hnn : 0 ≤ (1 - 16 * u * v) + (1 - u ^ 2 - v ^ 2) := add_nonneg hx0 hx1
      have h2u : 2 * |u| ≤ (1 - 16 * u * v) + (1 - u ^ 2 - v ^ 2) := by
        nlinarith [abs_nonneg u, sq_abs u]
      have hu_le : u ^ 2 ≤ |u| := by
        rw [← sq_abs u]
        have habs1 : |u| ≤ 1 := by nlinarith [sq_abs u, abs_nonneg u]
        nlinarith [abs_nonneg u]
      linarith [abs_nonneg u]
    have hid : (1 - 16 * (t * u) * (t * v)) * (1 - (t * u) ^ 2 - (t * v) ^ 2) - (t * u) ^ 2 =
        (1 - t ^ 2) ^ 2 +
          t ^ 2 * (1 - t ^ 2) * ((1 - 16 * u * v) + (1 - u ^ 2 - v ^ 2) - u ^ 2) +
          t ^ 4 * ((1 - 16 * u * v) * (1 - u ^ 2 - v ^ 2) - u ^ 2) := by ring
    rw [hid]
    refine add_nonneg (add_nonneg (sq_nonneg _) ?_) ?_
    · exact mul_nonneg (mul_nonneg (sq_nonneg t) ht0_le) (sub_nonneg.mpr hsum_ge)
    · exact mul_nonneg (pow_nonneg ht0 4) hx2
  intro i
  fin_cases i
  · simp only [pmiPolys, evalPoly_mul, evalPoly_C, evalPoly_X, PiLp.smul_apply, smul_eq_mul]
    linarith
  · simp only [pmiPolys, evalPoly_add, evalPoly_pow, evalPoly_X, PiLp.smul_apply, smul_eq_mul]
    linarith
  · simp only [pmiPolys, evalPoly_add, evalPoly_sub, evalPoly_one, evalPoly_mul, evalPoly_C,
      evalPoly_pow, evalPoly_X, PiLp.smul_apply, smul_eq_mul]
    linarith

end ExamplePMI

/-! ### Section 6.2: Discrete-Time Stabilizability Region (Example B) -/

section ExampleStabilizability

/-- The 4 polynomials defining the discrete-time stabilizability region:
- `1 + 2 x₁ ≥ 0`  (i.e. `-2 x₁ ≤ 1`),
- `2 - 4 x₀ - 3 x₁ ≥ 0`  (i.e. `4 x₀ + 3 x₁ - 1 ≤ 1`),
- `10 - 28 x₀ - 5 x₁ - 24 x₀ x₁ - 18 x₁² ≥ 0`  (i.e. `28 x₀ + 5 x₁ + 24 x₀ x₁ + 18 x₁² - 9 ≤ 1`),
- `1 - x₁ - 8 x₀² - 2 x₀ x₁ - x₁² - 8 x₀² x₁ - 6 x₀ x₁² ≥ 0`
  (i.e. `x₁ + 8 x₀² + 2 x₀ x₁ + x₁² + 8 x₀² x₁ + 6 x₀ x₁² ≤ 1`). -/
noncomputable def stabilizabilityPolys : Fin 4 → MvPolynomial (Fin 2) ℝ
  | ⟨0, _⟩ => -C 2 * X 1
  | ⟨1, _⟩ => C 4 * X 0 + C 3 * X 1 - 1
  | ⟨2, _⟩ => C 28 * X 0 + C 5 * X 1 + C 24 * X 0 * X 1 + C 18 * X 1 ^ 2 - C 9
  | ⟨3, _⟩ => X 1 + C 8 * X 0 ^ 2 + C 2 * X 0 * X 1 + X 1 ^ 2 +
      C 8 * X 0 ^ 2 * X 1 + C 6 * X 0 * X 1 ^ 2

/-- The discrete-time stabilizability region `semialgebraicSet stabilizabilityPolys`. -/
noncomputable def stabilizabilitySet : Set (EuclideanSpace ℝ (Fin 2)) :=
  semialgebraicSet stabilizabilityPolys

/-- `0 ∈ interior stabilizabilitySet`. -/
theorem zero_mem_interior_stabilizabilitySet :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior stabilizabilitySet := by
  rw [stabilizabilitySet]
  refine mem_interior_semialgebraicSet_of_lt fun i ↦ ?_
  fin_cases i <;> simp [stabilizabilityPolys]; norm_num

private lemma stabilizability_v_bounds {u v : ℝ}
    (h0 : 0 ≤ 1 + 2 * v)
    (h1 : 0 ≤ 2 - 4 * u - 3 * v)
    (h3 : 0 ≤ 1 - v - 8 * u ^ 2 - 2 * u * v - v ^ 2 - 8 * u ^ 2 * v - 6 * u * v ^ 2) :
    -1 / 2 ≤ v ∧ v ≤ 1 := by
  have hv_lo : -1 / 2 ≤ v := by linarith
  refine ⟨hv_lo, ?_⟩
  by_contra hgt
  push Not at hgt
  have hv1 : 0 < v - 1 := sub_pos.mpr hgt
  set p₁ : ℝ := 2 - 4 * u - 3 * v
  have hp3_id :
      1 - v - 8 * u ^ 2 - 2 * u * v - v ^ 2 - 8 * u ^ 2 * v - 6 * u * v ^ 2 =
        -(v - 1) ^ 2 - p₁ * ((7 / 2 : ℝ) * (v - 1) + (3 / 2 : ℝ) * (v - 1) ^ 2) -
          (1 / 2 : ℝ) * (1 + v) * p₁ ^ 2 := by
    simp only [p₁]
    ring
  have ht1 : 0 < (v - 1) ^ 2 := sq_pos_of_pos hv1
  have ht2 : 0 ≤ p₁ * ((7 / 2 : ℝ) * (v - 1) + (3 / 2 : ℝ) * (v - 1) ^ 2) :=
    mul_nonneg h1 (by positivity)
  have ht3 : 0 ≤ (1 / 2 : ℝ) * (1 + v) * p₁ ^ 2 := by
    have hv_p : 0 ≤ 1 + v := by linarith
    positivity
  linarith

/-- Bounds on coordinates of points in `stabilizabilitySet`: `-1/2 ≤ x₁ ≤ 1` and `|x₀| ≤ 1`,
proved directly from the defining polynomial inequalities. -/
private lemma stabilizability_coord_bounds {u v : ℝ}
    (h0 : 0 ≤ 1 + 2 * v)
    (h1 : 0 ≤ 2 - 4 * u - 3 * v)
    (h3 : 0 ≤ 1 - v - 8 * u ^ 2 - 2 * u * v - v ^ 2 - 8 * u ^ 2 * v - 6 * u * v ^ 2) :
    -1 / 2 ≤ v ∧ v ≤ 1 ∧ |u| ≤ 1 ∧
      0 ≤ 3 - 2 * v - 8 * u ^ 2 - 2 * u * v - v ^ 2 := by
  obtain ⟨hv_lo, hv_hi⟩ := stabilizability_v_bounds h0 h1 h3
  have h1pv_pos : 0 < 1 + v := by linarith
  set s : ℝ := 8 * (1 + v) * u + v * (1 + 3 * v)
  set R : ℝ := 9 * v ^ 4 - 2 * v ^ 3 - 15 * v ^ 2 + 8
  have hs_sq_le : s ^ 2 ≤ R := by
    have hid : 8 * (1 + v) *
          (1 - v - 8 * u ^ 2 - 2 * u * v - v ^ 2 - 8 * u ^ 2 * v - 6 * u * v ^ 2) =
        R - s ^ 2 := by
      simp only [s, R]
      ring
    nlinarith
  have hR_le_9 : R ≤ 9 := by
    have hdiff : 9 - R = (1 - v ^ 2) * (1 + 9 * v ^ 2) + v ^ 2 * (7 + 2 * v) := by
      simp only [R]
      ring
    have hv2_le1 : v ^ 2 ≤ 1 := by nlinarith
    have hA : 0 ≤ (1 - v ^ 2) * (1 + 9 * v ^ 2) :=
      mul_nonneg (sub_nonneg.mpr hv2_le1) (by positivity)
    have hB : 0 ≤ v ^ 2 * (7 + 2 * v) := mul_nonneg (sq_nonneg v) (by linarith)
    linarith
  have hs_sq_9 : s ^ 2 ≤ 3 ^ 2 := by linarith [show (3 : ℝ) ^ 2 = 9 by norm_num]
  have hs_abs : |s| ≤ 3 := by
    rw [← sq_abs s] at hs_sq_9
    nlinarith [abs_nonneg s]
  have hu_abs : |u| ≤ 1 := by
    have hsu_abs : 8 * (1 + v) * |u| ≤ 3 + |v * (1 + 3 * v)| := by
      have heq : 8 * (1 + v) * u = s - v * (1 + 3 * v) := by simp only [s]; ring
      have habs : |8 * (1 + v) * u| ≤ |s| + |v * (1 + 3 * v)| := by
        rw [heq]; exact abs_sub s _
      rw [abs_mul, abs_of_pos (by linarith : 0 < 8 * (1 + v))] at habs
      linarith
    rcases le_total v 0 with hv_neg | hv_pos
    · have hv3 : |v * (1 + 3 * v)| ≤ 1 / 4 := by
        rw [abs_le]
        constructor
        · nlinarith [sq_nonneg (v + 1 / 6), hv_lo]
        · nlinarith [sq_nonneg (v + 1 / 2), hv_lo]
      have h4u : 4 * |u| ≤ 8 * (1 + v) * |u| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg u)
      linarith
    · have hv3 : |v * (1 + 3 * v)| ≤ 4 := by
        rw [abs_le]
        constructor <;> nlinarith [hv_hi, hv_pos]
      have h8u : 8 * |u| ≤ 8 * (1 + v) * |u| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg u)
      linarith
  have hc2 : 0 ≤ 3 - 2 * v - 8 * u ^ 2 - 2 * u * v - v ^ 2 := by
    set A : ℝ := 4 + 8 * v - 7 * v ^ 3 - 5 * v ^ 4
    have hA_nonneg : 0 ≤ A := by
      have hid : A = (1 - v) * ((2 + 3 * v) ^ 2 + v ^ 2 * (3 + 5 * v)) := by
        simp only [A]; ring
      rw [hid]
      exact mul_nonneg (sub_nonneg.mpr hv_hi)
        (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (by linarith)))
    have hAR : v ^ 4 * R ≤ A ^ 2 := by
      have hdiff : A ^ 2 - v ^ 4 * R =
          8 * (1 - v) ^ 2 * (2 * v + 1) * (v + 1) ^ 2 *
            (2 * (1 + v) ^ 2 + v ^ 2 * (2 + v)) := by
        simp only [A, R]
        ring
      have hfac1 : 0 ≤ 8 * (1 - v) ^ 2 * (2 * v + 1) * (v + 1) ^ 2 := by
        have hv0 : 0 ≤ 2 * v + 1 := by linarith
        positivity
      have hfac2 : 0 ≤ 2 * (1 + v) ^ 2 + v ^ 2 * (2 + v) :=
        add_nonneg (by positivity) (mul_nonneg (sq_nonneg v) (by linarith))
      linarith [mul_nonneg hfac1 hfac2]
    have hAv2s : 0 ≤ A + v ^ 2 * s := by
      have hsq : (v ^ 2 * s) ^ 2 ≤ A ^ 2 := by
        calc (v ^ 2 * s) ^ 2 = v ^ 4 * s ^ 2 := by ring
          _ ≤ v ^ 4 * R := mul_le_mul_of_nonneg_left hs_sq_le (by positivity)
          _ ≤ A ^ 2 := hAR
      nlinarith [sq_nonneg (A - v ^ 2 * s)]
    set c2_val : ℝ := 3 - 2 * v - 8 * u ^ 2 - 2 * u * v - v ^ 2
    set p3_val : ℝ := 1 - v - 8 * u ^ 2 - 2 * u * v - v ^ 2 - 8 * u ^ 2 * v - 6 * u * v ^ 2
    have hmain : 2 * (1 + v) ^ 2 * c2_val = 2 * (1 + v) * p3_val + (A + v ^ 2 * s) := by
      simp only [c2_val, p3_val, A, s]
      ring
    have h2p3 : 0 ≤ 2 * (1 + v) * p3_val := mul_nonneg (by positivity) h3
    have hlhs_nn : 0 ≤ 2 * (1 + v) ^ 2 * c2_val := by linarith
    have hden_pos : 0 < 2 * (1 + v) ^ 2 := by positivity
    exact nonneg_of_mul_nonneg_right hlhs_nn hden_pos
  exact ⟨hv_lo, hv_hi, hu_abs, hc2⟩

/-- `stabilizabilitySet` is compact (contained in `closedBall 0 2`). -/
theorem isCompact_stabilizabilitySet : IsCompact stabilizabilitySet := by
  have hsub : stabilizabilitySet ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
    intro x hx
    have h0 : 0 ≤ 1 + 2 * x.ofLp 1 := by
      have h := hx 0; simp only [stabilizabilityPolys, evalPoly_mul, evalPoly_neg, evalPoly_C,
        evalPoly_X] at h; linarith
    have h1 : 0 ≤ 2 - 4 * x.ofLp 0 - 3 * x.ofLp 1 := by
      have h := hx 1; simp only [stabilizabilityPolys, evalPoly_sub, evalPoly_add, evalPoly_mul,
        evalPoly_C, evalPoly_X, evalPoly_one] at h; linarith
    have h3 : 0 ≤ 1 - x.ofLp 1 - 8 * x.ofLp 0 ^ 2 - 2 * x.ofLp 0 * x.ofLp 1 - x.ofLp 1 ^ 2 -
        8 * x.ofLp 0 ^ 2 * x.ofLp 1 - 6 * x.ofLp 0 * x.ofLp 1 ^ 2 := by
      have h := hx 3
      simp only [stabilizabilityPolys, evalPoly_add, evalPoly_mul, evalPoly_C, evalPoly_X,
        evalPoly_pow] at h
      linarith
    obtain ⟨hv_lo, hv_hi, hu_abs, _⟩ := stabilizability_coord_bounds h0 h1 h3
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin 2, ‖x.ofLp i‖ ^ 2 ≤ 2 ^ 2 := by
      rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs]
      have hu2 : x.ofLp 0 ^ 2 ≤ 1 := by nlinarith [sq_abs (x.ofLp 0)]
      have hv2 : |x.ofLp 1| ^ 2 ≤ 1 := by
        rw [sq_abs]
        nlinarith [sq_nonneg (x.ofLp 1)]
      linarith
    calc √(∑ i : Fin 2, ‖x.ofLp i‖ ^ 2) ≤ √(2 ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 2 := by rw [show (2 : ℝ) ^ 2 = 2 ^ 2 from rfl, Real.sqrt_sq (by norm_num)]
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).of_isClosed_subset
    (isClosed_semialgebraicSet stabilizabilityPolys) hsub

/-- The origin belongs to the star kernel of `stabilizabilitySet`. -/
theorem zero_mem_starKernel_stabilizabilitySet :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ Convex.starKernel stabilizabilitySet := by
  rw [stabilizabilitySet, Convex.mem_starKernel_iff, starConvex_zero_iff]
  intro x hx t ht0 ht1
  have h0 : 0 ≤ 1 + 2 * x.ofLp 1 := by
    have h := hx 0; simp only [stabilizabilityPolys, evalPoly_mul, evalPoly_neg, evalPoly_C,
      evalPoly_X] at h; linarith
  have h1 : 0 ≤ 2 - 4 * x.ofLp 0 - 3 * x.ofLp 1 := by
    have h := hx 1; simp only [stabilizabilityPolys, evalPoly_sub, evalPoly_add, evalPoly_mul,
      evalPoly_C, evalPoly_X, evalPoly_one] at h; linarith
  have h2 : 0 ≤ 10 - 28 * x.ofLp 0 - 5 * x.ofLp 1 - 24 * x.ofLp 0 * x.ofLp 1 -
      18 * x.ofLp 1 ^ 2 := by
    have h := hx 2
    simp only [stabilizabilityPolys, evalPoly_sub, evalPoly_add, evalPoly_mul, evalPoly_C,
      evalPoly_X, evalPoly_pow] at h
    linarith
  have h3 : 0 ≤ 1 - x.ofLp 1 - 8 * x.ofLp 0 ^ 2 - 2 * x.ofLp 0 * x.ofLp 1 - x.ofLp 1 ^ 2 -
      8 * x.ofLp 0 ^ 2 * x.ofLp 1 - 6 * x.ofLp 0 * x.ofLp 1 ^ 2 := by
    have h := hx 3
    simp only [stabilizabilityPolys, evalPoly_add, evalPoly_mul, evalPoly_C, evalPoly_X,
      evalPoly_pow] at h
    linarith
  set u := x.ofLp 0
  set v := x.ofLp 1
  obtain ⟨_, hv_hi, hu_abs, hc2⟩ := stabilizability_coord_bounds h0 h1 h3
  have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hu2_le1 : u ^ 2 ≤ 1 := by nlinarith [sq_abs u]
  have ht0_eq : 0 ≤ 1 + 2 * (t * v) := by
    have heq : 1 + 2 * (t * v) = (1 - t) + t * (1 + 2 * v) := by ring
    rw [heq]
    exact add_nonneg h1mt (mul_nonneg ht0 h0)
  have ht1_eq : 0 ≤ 2 - 4 * (t * u) - 3 * (t * v) := by
    have heq : 2 - 4 * (t * u) - 3 * (t * v) = 2 * (1 - t) + t * (2 - 4 * u - 3 * v) := by ring
    rw [heq]
    exact add_nonneg (by positivity) (mul_nonneg ht0 h1)
  have ht2_eq : 0 ≤ 10 - 28 * (t * u) - 5 * (t * v) - 24 * (t * u) * (t * v) -
      18 * (t * v) ^ 2 := by
    have hmid : 0 ≤ 20 - 28 * u - 5 * v := by
      have hid : 20 - 28 * u - 5 * v =
          (10 - 28 * u - 5 * v - 24 * u * v - 18 * v ^ 2) +
            18 * (v + 2 * u / 3) ^ 2 + 2 + 8 * (1 - u ^ 2) := by
        ring
      rw [hid]
      nlinarith [sq_nonneg (v + 2 * u / 3)]
    have heq : 10 - 28 * (t * u) - 5 * (t * v) - 24 * (t * u) * (t * v) - 18 * (t * v) ^ 2 =
        10 * (1 - t) ^ 2 + t * (1 - t) * (20 - 28 * u - 5 * v) +
          t ^ 2 * (10 - 28 * u - 5 * v - 24 * u * v - 18 * v ^ 2) := by
      ring
    rw [heq]
    refine add_nonneg (add_nonneg (by positivity) (mul_nonneg (mul_nonneg ht0 h1mt) hmid))
      (mul_nonneg (sq_nonneg t) h2)
  have ht3_eq : 0 ≤ 1 - (t * v) - 8 * (t * u) ^ 2 - 2 * (t * u) * (t * v) - (t * v) ^ 2 -
      8 * (t * u) ^ 2 * (t * v) - 6 * (t * u) * (t * v) ^ 2 := by
    have heq : 1 - (t * v) - 8 * (t * u) ^ 2 - 2 * (t * u) * (t * v) - (t * v) ^ 2 -
          8 * (t * u) ^ 2 * (t * v) - 6 * (t * u) * (t * v) ^ 2 =
        (1 - t) ^ 3 + t * (1 - t) ^ 2 * (3 - v) +
          t ^ 2 * (1 - t) * (3 - 2 * v - 8 * u ^ 2 - 2 * u * v - v ^ 2) +
          t ^ 3 * (1 - v - 8 * u ^ 2 - 2 * u * v - v ^ 2 - 8 * u ^ 2 * v - 6 * u * v ^ 2) := by
      ring
    rw [heq]
    have hc1 : 0 ≤ 3 - v := by linarith
    refine add_nonneg (add_nonneg (add_nonneg (by positivity) ?_) ?_) ?_
    · exact mul_nonneg (mul_nonneg ht0 (sq_nonneg _)) hc1
    · exact mul_nonneg (mul_nonneg (sq_nonneg t) h1mt) hc2
    · exact mul_nonneg (pow_nonneg ht0 3) h3
  intro i
  fin_cases i
  · simp only [stabilizabilityPolys, evalPoly_mul, evalPoly_neg, evalPoly_C, evalPoly_X,
      PiLp.smul_apply, smul_eq_mul]
    linarith
  · simp only [stabilizabilityPolys, evalPoly_sub, evalPoly_add, evalPoly_mul, evalPoly_C,
      evalPoly_X, evalPoly_one, PiLp.smul_apply, smul_eq_mul]
    linarith
  · simp only [stabilizabilityPolys, evalPoly_sub, evalPoly_add, evalPoly_mul, evalPoly_C,
      evalPoly_X, evalPoly_pow, PiLp.smul_apply, smul_eq_mul]
    linarith
  · simp only [stabilizabilityPolys, evalPoly_add, evalPoly_mul, evalPoly_C, evalPoly_X,
      evalPoly_pow, PiLp.smul_apply, smul_eq_mul]
    linarith

end ExampleStabilizability

/-! ### Section 6.4: Non-Star-Convex Truncated Annulus (Example E & Footnote 5) -/

section ExampleNonStarConvex

/-- The truncated annulus `{ x ∈ ℝ² | r² ≤ (x₀ - c)² + x₁² ≤ 1 ∧ x₀ ≤ c }`. -/
def nonStarConvexSet (r c : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | r ^ 2 ≤ (x.ofLp 0 - c) ^ 2 + x.ofLp 1 ^ 2 ∧
       (x.ofLp 0 - c) ^ 2 + x.ofLp 1 ^ 2 ≤ 1 ∧
       x.ofLp 0 ≤ c}

/-- Polynomial representation `g_i(x) ≤ 1` of `nonStarConvexSet r c`:
- `g₀(x) = 1 + r² - ((x₀ - c)² + x₁²)`,
- `g₁(x) = (x₀ - c)² + x₁²`,
- `g₂(x) = x₀ - c + 1`. -/
noncomputable def nonStarConvexPolys (r c : ℝ) : Fin 3 → MvPolynomial (Fin 2) ℝ
  | ⟨0, _⟩ => C (1 + r ^ 2) - ((X 0 - C c) ^ 2 + X 1 ^ 2)
  | ⟨1, _⟩ => (X 0 - C c) ^ 2 + X 1 ^ 2
  | ⟨2, _⟩ => X 0 - C c + 1

/-- `nonStarConvexSet r c` equals the basic closed semialgebraic set defined by
`nonStarConvexPolys r c`. -/
theorem nonStarConvexSet_eq_semialgebraicSet (r c : ℝ) :
    nonStarConvexSet r c = semialgebraicSet (nonStarConvexPolys r c) := by
  ext x
  simp only [nonStarConvexSet, Set.mem_ofPred_eq, mem_semialgebraicSet_iff]
  constructor
  · rintro ⟨hlo, hhi, hle⟩ i
    fin_cases i
    · simp only [nonStarConvexPolys, evalPoly_sub, evalPoly_C, evalPoly_add, evalPoly_pow,
        evalPoly_X]; linarith
    · simp only [nonStarConvexPolys, evalPoly_add, evalPoly_sub, evalPoly_pow, evalPoly_X,
        evalPoly_C]; linarith
    · simp only [nonStarConvexPolys, evalPoly_add, evalPoly_sub, evalPoly_X, evalPoly_C,
        evalPoly_one]; linarith
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    simp only [nonStarConvexPolys, evalPoly_sub, evalPoly_C, evalPoly_add, evalPoly_pow,
      evalPoly_X, evalPoly_one] at h0 h1 h2
    exact ⟨by linarith, by linarith, by linarith⟩

/-- `nonStarConvexSet r c` is compact. -/
theorem isCompact_nonStarConvexSet (r c : ℝ) : IsCompact (nonStarConvexSet r c) := by
  rw [nonStarConvexSet_eq_semialgebraicSet]
  have hsub : semialgebraicSet (nonStarConvexPolys r c) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (|c| + 2) := by
    intro x hx
    rw [← nonStarConvexSet_eq_semialgebraicSet] at hx
    have hball : (x.ofLp 0 - c) ^ 2 + x.ofLp 1 ^ 2 ≤ 1 := hx.2.1
    have hx0 : |x.ofLp 0 - c| ≤ 1 := by
      have : (x.ofLp 0 - c) ^ 2 ≤ 1 := by linarith [sq_nonneg (x.ofLp 1)]
      nlinarith [sq_abs (x.ofLp 0 - c), abs_nonneg (x.ofLp 0 - c)]
    have hx1 : |x.ofLp 1| ≤ 1 := by
      have : x.ofLp 1 ^ 2 ≤ 1 := by linarith [sq_nonneg (x.ofLp 0 - c)]
      nlinarith [sq_abs (x.ofLp 1), abs_nonneg (x.ofLp 1)]
    have hx0' : |x.ofLp 0| ≤ |c| + 1 := by
      have htri : |x.ofLp 0 - c + c| ≤ |x.ofLp 0 - c| + |c| := abs_add_le (x.ofLp 0 - c) c
      rw [sub_add_cancel] at htri
      linarith
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    have hsq : x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 ≤ (|c| + 2) ^ 2 := by
      have h0sq : x.ofLp 0 ^ 2 ≤ (|c| + 1) ^ 2 := by
        nlinarith [sq_abs (x.ofLp 0), abs_nonneg (x.ofLp 0), abs_nonneg c]
      have h1sq : x.ofLp 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x.ofLp 0 - c)]
      have hc_diff : (|c| + 2) ^ 2 - ((|c| + 1) ^ 2 + 1) = 2 * |c| + 2 := by ring
      have hc_nn : 0 ≤ 2 * |c| + 2 := by positivity
      linarith
    calc √(x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) ≤ √((|c| + 2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = |c| + 2 := Real.sqrt_sq (by positivity)
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (|c| + 2)).of_isClosed_subset
    (isClosed_semialgebraicSet (nonStarConvexPolys r c)) hsub

/-- If `0 < r < c < 1`, then `0 ∈ interior (nonStarConvexSet r c)`. -/
theorem zero_mem_interior_nonStarConvexSet {r c : ℝ} (hr : 0 < r) (hrc : r < c) (hc : c < 1) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (nonStarConvexSet r c) := by
  rw [nonStarConvexSet_eq_semialgebraicSet]
  refine mem_interior_semialgebraicSet_of_lt fun i ↦ ?_
  fin_cases i
  · simp only [nonStarConvexPolys, evalPoly_sub, evalPoly_C, evalPoly_add, evalPoly_pow,
      evalPoly_X, PiLp.zero_apply]
    nlinarith
  · simp only [nonStarConvexPolys, evalPoly_add, evalPoly_sub, evalPoly_pow, evalPoly_X,
      evalPoly_C, PiLp.zero_apply]
    nlinarith
  · simp only [nonStarConvexPolys, evalPoly_add, evalPoly_sub, evalPoly_X, evalPoly_C,
      evalPoly_one, PiLp.zero_apply]
    linarith

/-- For `0 < r < c < 1`, sampling the two boundary points `(c, r)` and `(c, -r)` as
`BoundarySample (nonStarConvexPolys r c)` produces an empty outer kernel approximation
`outerKernelApprox [sPos, sNeg] = ∅`, certifying `¬ Convex.IsStarConvex (nonStarConvexSet r c)`
and `Convex.starKernel (nonStarConvexSet r c) = ∅`. -/
theorem starKernel_nonStarConvexSet_eq_empty {r c : ℝ} (hr : 0 < r) (hrc : r < c) (hc : c < 1) :
    Convex.starKernel (nonStarConvexSet r c) = ∅ := by
  have hrc1 : r ^ 2 ≤ 1 := by
    have : r < 1 := lt_trans hrc hc
    nlinarith
  let qPos : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![c, r]
  let qNeg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![c, -r]
  have hqPos : qPos ∈ semialgebraicSet (nonStarConvexPolys r c) := by
    rw [← nonStarConvexSet_eq_semialgebraicSet]
    simp only [nonStarConvexSet, Set.mem_ofPred_eq, qPos, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨by nlinarith, by nlinarith, le_rfl⟩
  have hqNeg : qNeg ∈ semialgebraicSet (nonStarConvexPolys r c) := by
    rw [← nonStarConvexSet_eq_semialgebraicSet]
    simp only [nonStarConvexSet, Set.mem_ofPred_eq, qNeg, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨by nlinarith, by nlinarith, le_rfl⟩
  let sPos : BoundarySample (nonStarConvexPolys r c) :=
    { point := qPos
      mem_set := hqPos
      activeIdx := {0}
      active_nonempty := ⟨0, Finset.mem_singleton_self 0⟩
      active_eq := fun i hi ↦ by
        rw [Finset.mem_singleton] at hi
        subst hi
        simp [nonStarConvexPolys, qPos] }
  let sNeg : BoundarySample (nonStarConvexPolys r c) :=
    { point := qNeg
      mem_set := hqNeg
      activeIdx := {0}
      active_nonempty := ⟨0, Finset.mem_singleton_self 0⟩
      active_eq := fun i hi ↦ by
        rw [Finset.mem_singleton] at hi
        subst hi
        simp [nonStarConvexPolys, qNeg] }
  have hpd0 : MvPolynomial.pderiv (0 : Fin 2) (nonStarConvexPolys r c 0) =
      -C 2 * (X 0 - C c) := by
    simp only [nonStarConvexPolys]
    rw [map_sub, MvPolynomial.pderiv_C, zero_sub, map_add, pow_two, MvPolynomial.pderiv_mul]
    have hx1 : MvPolynomial.pderiv (0 : Fin 2)
        (X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℝ) = 0 := by
      rw [pow_two, MvPolynomial.pderiv_mul]
      simp [MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    rw [hx1, add_zero, map_sub, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_self, sub_zero]
    rw [show (C (2 : ℝ) : MvPolynomial (Fin 2) ℝ) = 2 from map_ofNat C 2]
    ring
  have hpd1 : MvPolynomial.pderiv (1 : Fin 2) (nonStarConvexPolys r c 0) = -C 2 * X 1 := by
    simp only [nonStarConvexPolys]
    rw [map_sub, MvPolynomial.pderiv_C, zero_sub, map_add, pow_two, MvPolynomial.pderiv_mul]
    rw [map_sub, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
      sub_zero, zero_mul, mul_zero, add_zero, zero_add]
    rw [pow_two, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self]
    rw [show (C (2 : ℝ) : MvPolynomial (Fin 2) ℝ) = 2 from map_ofNat C 2]
    ring
  have hgrad_pos : polyGrad (nonStarConvexPolys r c 0) qPos = WithLp.toLp 2 ![0, -2 * r] := by
    ext j
    fin_cases j
    · simp [polyGrad_apply, hpd0, qPos]
    · simp [polyGrad_apply, hpd1, qPos]
  have hgrad_neg : polyGrad (nonStarConvexPolys r c 0) qNeg = WithLp.toLp 2 ![0, 2 * r] := by
    ext j
    fin_cases j
    · simp [polyGrad_apply, hpd0, qNeg]
    · simp [polyGrad_apply, hpd1, qNeg]
  have hempty : outerKernelApprox [sPos, sNeg] = ∅ := by
    ext p
    simp only [mem_outerKernelApprox_iff, mem_empty_iff_false, iff_false]
    intro hp
    have hdPos := hp sPos (by simp) 0 (Finset.mem_singleton_self 0)
    have hdNeg := hp sNeg (by simp) 0 (Finset.mem_singleton_self 0)
    change inner ℝ (polyGrad (nonStarConvexPolys r c 0) qPos) (p - qPos) ≤ 0 at hdPos
    change inner ℝ (polyGrad (nonStarConvexPolys r c 0) qNeg) (p - qNeg) ≤ 0 at hdNeg
    rw [hgrad_pos, PiLp.inner_apply, Fin.sum_univ_two] at hdPos
    rw [hgrad_neg, PiLp.inner_apply, Fin.sum_univ_two] at hdNeg
    simp only [PiLp.sub_apply, qPos, qNeg, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, real_inner_eq_re_inner, RCLike.re_to_real] at hdPos hdNeg
    change (p.ofLp 0 - c) * 0 + (p.ofLp 1 - r) * (-2 * r) ≤ 0 at hdPos
    change (p.ofLp 0 - c) * 0 + (p.ofLp 1 - -r) * (2 * r) ≤ 0 at hdNeg
    nlinarith
  have hnot_star := not_isStarConvex_of_outerKernelApprox_empty hempty
  rw [← nonStarConvexSet_eq_semialgebraicSet, Convex.isStarConvex_def,
    Set.not_nonempty_iff_eq_empty] at hnot_star
  exact hnot_star

/-- Ray-gap witness on `nonStarConvexSet r c`: for `0 < r < c < 1`, setting
`s = (c² + r²) / (c² - r²)` and `p₁ = s⁻¹ • (c, r)`, we have `1 < s`,
`p₁ ∈ nonStarConvexSet r c`, `s • p₁ ∈ nonStarConvexSet r c`, and `t • p₁ ∉ nonStarConvexSet r c`
for every `t ∈ (1, s)`. -/
theorem nonStarConvex_ray_gap_witness {r c : ℝ} (hr : 0 < r) (hrc : r < c) (hc : c < 1) :
    let s : ℝ := (c ^ 2 + r ^ 2) / (c ^ 2 - r ^ 2)
    let p₁ : EuclideanSpace ℝ (Fin 2) := s⁻¹ • WithLp.toLp 2 ![c, r]
    1 < s ∧
    p₁ ∈ nonStarConvexSet r c ∧
    s • p₁ ∈ nonStarConvexSet r c ∧
    ∀ t ∈ Ioo (1 : ℝ) s, t • p₁ ∉ nonStarConvexSet r c := by
  intro s p₁
  have hrc1 : r ^ 2 ≤ 1 := by
    have : r < 1 := lt_trans hrc hc
    nlinarith
  have hden_pos : 0 < c ^ 2 - r ^ 2 := by nlinarith
  have hnum_pos : 0 < c ^ 2 + r ^ 2 := by positivity
  have hs_gt : 1 < s := by
    rw [show s = (c ^ 2 + r ^ 2) / (c ^ 2 - r ^ 2) from rfl, one_lt_div hden_pos]
    nlinarith
  have hs_pos : 0 < s := lt_trans zero_lt_one hs_gt
  have hp2_mem : s • p₁ ∈ nonStarConvexSet r c := by
    have heq : s • p₁ = WithLp.toLp 2 ![c, r] := smul_inv_smul₀ hs_pos.ne' _
    rw [heq]
    simp only [nonStarConvexSet, Set.mem_ofPred_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨by nlinarith, by nlinarith, le_rfl⟩
  have hquad : ∀ u : ℝ,
      (u * c - c) ^ 2 + (u * r) ^ 2 - r ^ 2 =
        (u - 1) * ((c ^ 2 + r ^ 2) * u - (c ^ 2 - r ^ 2)) := by
    intro u; ring
  have hp1_mem : p₁ ∈ nonStarConvexSet r c := by
    simp only [nonStarConvexSet, Set.mem_ofPred_eq, p₁, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have ha_val : s⁻¹ = (c ^ 2 - r ^ 2) / (c ^ 2 + r ^ 2) := by
      simp only [s, inv_div]
    have ha_lt1 : s⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs_gt
    have ha_pos : 0 < s⁻¹ := inv_pos.mpr hs_pos
    have h_eq_r2 : (s⁻¹ * c - c) ^ 2 + (s⁻¹ * r) ^ 2 = r ^ 2 := by
      have hq := hquad s⁻¹
      rw [ha_val] at hq
      have hzero : (c ^ 2 + r ^ 2) * ((c ^ 2 - r ^ 2) / (c ^ 2 + r ^ 2)) - (c ^ 2 - r ^ 2) = 0 := by
        field_simp [hnum_pos.ne']
        ring
      rw [hzero, mul_zero, ← ha_val] at hq
      linarith
    have h_le1 : (s⁻¹ * c - c) ^ 2 + (s⁻¹ * r) ^ 2 ≤ 1 := by linarith
    exact ⟨h_eq_r2.ge, h_le1, by nlinarith⟩
  have hgap : ∀ t ∈ Ioo (1 : ℝ) s, t • p₁ ∉ nonStarConvexSet r c := by
    intro t ht hmem
    have hlo : r ^ 2 ≤ ((t • p₁).ofLp 0 - c) ^ 2 + (t • p₁).ofLp 1 ^ 2 := hmem.1
    simp only [p₁, smul_smul, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hlo
    set u : ℝ := t * s⁻¹
    have hu_gt : s⁻¹ < u := by
      simpa [u, one_mul] using mul_lt_mul_of_pos_right ht.1 (inv_pos.mpr hs_pos)
    have hu_lt : u < 1 := by
      have := mul_lt_mul_of_pos_right ht.2 (inv_pos.mpr hs_pos)
      rwa [mul_inv_cancel₀ hs_pos.ne'] at this
    have hfac1 : u - 1 < 0 := sub_neg.mpr hu_lt
    have hfac2 : 0 < (c ^ 2 + r ^ 2) * u - (c ^ 2 - r ^ 2) := by
      have hlin : (c ^ 2 - r ^ 2) < (c ^ 2 + r ^ 2) * u := by
        have h1 : (c ^ 2 - r ^ 2) / (c ^ 2 + r ^ 2) < u := by
          simpa [s, inv_div] using hu_gt
        rwa [div_lt_iff₀ hnum_pos, mul_comm] at h1
      linarith
    have hneg : (u - 1) * ((c ^ 2 + r ^ 2) * u - (c ^ 2 - r ^ 2)) < 0 :=
      mul_neg_of_neg_of_pos hfac1 hfac2
    linarith [hquad u]
  exact ⟨hs_gt, hp1_mem, hp2_mem, hgap⟩

/-- Scaling lower bound on `nonStarConvexSet r c`: for `0 < r < c < 1`, any `F` and `sStar > 1`
satisfying `F ⊆ nonStarConvexSet r c ⊆ sStar • F` satisfy
`(c² + r²) / (c² - r²) ≤ sStar`. -/
theorem nonStarConvex_scale_lowerbound {r c : ℝ} (hr : 0 < r) (hrc : r < c) (hc : c < 1)
    {F : Set (EuclideanSpace ℝ (Fin 2))} {sStar : ℝ}
    (hFX : F ⊆ nonStarConvexSet r c) (hXsF : nonStarConvexSet r c ⊆ sStar • F)
    (hsStar : 1 < sStar) :
    (c ^ 2 + r ^ 2) / (c ^ 2 - r ^ 2) ≤ sStar := by
  obtain ⟨hs_gt, _, hp2_mem, hgap⟩ := nonStarConvex_ray_gap_witness hr hrc hc
  exact Convex.le_scale_of_ray_gap hFX hXsF hsStar hs_gt hp2_mem hgap

/-- Exact trigonometric identification: for `0 < r < c`, setting
`φ = π / 2 + 2 * arctan (r / c)`, `p₂ = (c, r)`, and `p₁ = (c + r cos φ, r sin φ)`, one has
`‖p₂‖ / ‖p₁‖ = (c² + r²) / (c² - r²)`. -/
theorem nonStarConvex_footnote_ratio_eq {r c : ℝ} (hr : 0 < r) (hrc : r < c) :
    let φ : ℝ := Real.pi / 2 + 2 * Real.arctan (r / c)
    let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![c, r]
    let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![c + r * Real.cos φ, r * Real.sin φ]
    ‖p₂‖ / ‖p₁‖ = (c ^ 2 + r ^ 2) / (c ^ 2 - r ^ 2) := by
  intro φ p₂ p₁
  set θ : ℝ := Real.arctan (r / c)
  have hc_pos : 0 < c := lt_trans hr hrc
  have hcos_θ : Real.cos θ = c / √(c ^ 2 + r ^ 2) := by
    have htan : Real.tan θ = r / c := Real.tan_arctan (r / c)
    have hcos_pos : 0 < Real.cos θ := Real.cos_arctan_pos (r / c)
    have hinv_sq : Real.cos θ ^ 2 = c ^ 2 / (c ^ 2 + r ^ 2) := by
      have h1 : 1 + Real.tan θ ^ 2 = (Real.cos θ) ^ (-2 : ℤ) := by
        rw [Real.tan_eq_sin_div_cos]
        field_simp [hcos_pos.ne']
        nlinarith [Real.sin_sq_add_cos_sq θ]
      rw [htan, zpow_neg, zpow_two] at h1
      have hsum : 1 + (r / c) ^ 2 = (c ^ 2 + r ^ 2) / c ^ 2 := by
        field_simp [hc_pos.ne']
      rw [hsum] at h1
      have hinv := congrArg (·⁻¹) h1
      rw [inv_inv, inv_div] at hinv
      simpa [pow_two] using hinv.symm
    have hsqrt_pos : 0 < √(c ^ 2 + r ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [← Real.sqrt_sq hcos_pos.le, hinv_sq, Real.sqrt_div (sq_nonneg c), Real.sqrt_sq hc_pos.le]
  have hsin_θ : Real.sin θ = r / √(c ^ 2 + r ^ 2) := by
    have h1 : Real.sin θ = Real.tan θ * Real.cos θ := by
      rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ (Real.cos_arctan_pos _).ne']
    rw [h1, Real.tan_arctan, hcos_θ]
    field_simp [hc_pos.ne']
  have hcos_φ : Real.cos φ = -Real.sin (2 * θ) := by
    simp only [φ, θ]
    rw [add_comm (Real.pi / 2), Real.cos_add_pi_div_two]
  have hsin_φ : Real.sin φ = Real.cos (2 * θ) := by
    simp only [φ, θ]
    rw [add_comm (Real.pi / 2), Real.sin_add_pi_div_two]
  have hsin2 : Real.sin (2 * θ) = 2 * c * r / (c ^ 2 + r ^ 2) := by
    rw [Real.sin_two_mul, hsin_θ, hcos_θ]
    have hsq : √(c ^ 2 + r ^ 2) * √(c ^ 2 + r ^ 2) = c ^ 2 + r ^ 2 :=
      Real.mul_self_sqrt (by positivity)
    calc 2 * (r / √(c ^ 2 + r ^ 2)) * (c / √(c ^ 2 + r ^ 2))
        = (2 * c * r) / (√(c ^ 2 + r ^ 2) * √(c ^ 2 + r ^ 2)) := by ring
      _ = 2 * c * r / (c ^ 2 + r ^ 2) := by rw [hsq]
  have hcos2 : Real.cos (2 * θ) = (c ^ 2 - r ^ 2) / (c ^ 2 + r ^ 2) := by
    rw [Real.cos_two_mul, hcos_θ]
    have hsq : √(c ^ 2 + r ^ 2) ^ 2 = c ^ 2 + r ^ 2 := Real.sq_sqrt (by positivity)
    rw [div_pow, hsq]
    have hpos : (0 : ℝ) < c ^ 2 + r ^ 2 := by positivity
    field_simp [hpos.ne']
    ring
  have hp2_norm : ‖p₂‖ = √(c ^ 2 + r ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [p₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]
  have hp1_norm : ‖p₁‖ = (c ^ 2 - r ^ 2) / √(c ^ 2 + r ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [p₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]
    rw [hcos_φ, hsin_φ, hsin2, hcos2]
    have hpos : (0 : ℝ) < c ^ 2 + r ^ 2 := by positivity
    have hnum_eq : (c + r * -(2 * c * r / (c ^ 2 + r ^ 2))) ^ 2 +
        (r * ((c ^ 2 - r ^ 2) / (c ^ 2 + r ^ 2))) ^ 2 =
        ((c ^ 2 - r ^ 2) ^ 2) / (c ^ 2 + r ^ 2) := by
      field_simp [hpos.ne']
      ring
    rw [hnum_eq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by nlinarith : 0 ≤ c ^ 2 - r ^ 2)]
  rw [hp2_norm, hp1_norm]
  have hsqrt_pos : 0 < √(c ^ 2 + r ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hden_pos : 0 < c ^ 2 - r ^ 2 := by nlinarith
  rw [div_div_eq_mul_div, ← pow_two, Real.sq_sqrt (by positivity)]

end ExampleNonStarConvex

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/

section JointNonVacuityWitnesses

private lemma isSumSq_C_of_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    IsSumSq (C c : MvPolynomial (Fin n) ℝ) := by
  have heq : (C c : MvPolynomial (Fin n) ℝ) = C (Real.sqrt c) * C (Real.sqrt c) := by
    rw [← map_mul, Real.mul_self_sqrt hc]
  rw [heq]
  exact IsSumSq.mul_self _

/-- Concrete intended-domain witness for `FindApproxFeasible`: on the unit disk
`𝒳 = {x ∈ ℝ² | x₀² + x₁² ≤ 1}` (`m = 1`, `g₀ = X₀² + X₁²`), taking `ε = 1/2`, `s = 2`,
`f = (3/2) * (X₀² + X₁²)`, `f` satisfies `FindApproxFeasible g 2 (1/2) f`,
certifying `{x | f x ≤ 1} ⊆ interior 𝒳 ⊆ 𝒳 ⊆ 2 • {x | f x ≤ 1}`. -/
theorem unitDisk_findApproxFeasible_witness :
    let g : Fin 1 → MvPolynomial (Fin 2) ℝ := fun _ ↦ X 0 ^ 2 + X 1 ^ 2
    let f : MvPolynomial (Fin 2) ℝ := C (3 / 2 : ℝ) * (X 0 ^ 2 + X 1 ^ 2)
    FindApproxFeasible g 2 (1 / 2) f := by
  intro g f
  refine ⟨fun _ ↦ C (3 / 2 : ℝ), fun _ ↦ C (3 / 8 : ℝ), ?_, ?_, ?_, ?_⟩
  · intro _; exact isSumSq_C_of_nonneg (by norm_num)
  · intro _; exact isSumSq_C_of_nonneg (by norm_num)
  · intro _
    have hid : f - C (1 + 1 / 2 : ℝ) - C (3 / 2 : ℝ) * (g 0 - 1) = 0 := by
      simp only [f, g]
      rw [show (1 + 1 / 2 : ℝ) = 3 / 2 by norm_num]
      ring
    rw [hid]
    exact IsSumSq.zero
  · have hsc : scalePoly 2 f = C (3 / 8 : ℝ) * (X 0 ^ 2 + X 1 ^ 2) := by
      simp only [f, scalePoly_def, map_mul, map_add, map_pow, aeval_X, aeval_C]
      have hC32 : (algebraMap ℝ (MvPolynomial (Fin 2) ℝ)) (3 / 2 : ℝ) = C (3 / 2 : ℝ) := rfl
      have hc : (C (2⁻¹ : ℝ) : MvPolynomial (Fin 2) ℝ) ^ 2 = C (4⁻¹ : ℝ) := by
        rw [← map_pow]; norm_num
      have hmul : (C (3 / 2 : ℝ) : MvPolynomial (Fin 2) ℝ) * C (4⁻¹ : ℝ) = C (3 / 8 : ℝ) := by
        rw [← map_mul]; norm_num
      have hpow : (C (3 / 2 : ℝ) : MvPolynomial (Fin 2) ℝ) *
          ((C (2⁻¹ : ℝ) * X 0) ^ 2 + (C (2⁻¹ : ℝ) * X 1) ^ 2) =
          (C (3 / 2 : ℝ) * C (2⁻¹ : ℝ) ^ 2) * (X 0 ^ 2 + X 1 ^ 2) := by ring
      rw [hC32, hpow, hc, hmul]
    have hid : 1 - scalePoly 2 f - ∑ i : Fin 1, C (3 / 8 : ℝ) * (1 - g i) = C (5 / 8 : ℝ) := by
      rw [hsc, Fin.sum_univ_one]
      simp only [g]
      have h1 : (1 : MvPolynomial (Fin 2) ℝ) = C 1 := by simp
      have hsum : (C (1 : ℝ) : MvPolynomial (Fin 2) ℝ) - C (3 / 8 : ℝ) = C (5 / 8 : ℝ) := by
        rw [← map_sub]; norm_num
      have hcalc : (1 : MvPolynomial (Fin 2) ℝ) - C (3 / 8 : ℝ) * (X 0 ^ 2 + X 1 ^ 2) -
          C (3 / 8 : ℝ) * (1 - (X 0 ^ 2 + X 1 ^ 2)) =
          C (1 : ℝ) - C (3 / 8 : ℝ) := by
        rw [← h1]; ring
      rw [hcalc, hsum]
    rw [hid]
    exact isSumSq_C_of_nonneg (by norm_num)

end JointNonVacuityWitnesses

end Papers.arxiv_2203_13071
