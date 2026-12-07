module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajal Chakroborty, "Solving Fuzzy Quadratic
   Programming Problems with a Proposed Algorithm", arXiv:2206.07524 (v2),
   https://arxiv.org/abs/2206.07524. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2206_07524.Defs
public import PaperLib.Optimization.FirstOrder.ConvexProjection

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Star.Real

/-!
# Projected Gradient Method for Parametric Fuzzy Quadratic Programs

This module formalizes Steps 4–5 of Chakroborty's algorithm (`arXiv:2206.07524v2`, Section 4) for
solving the parametric lower and upper $\alpha$-cut quadratic programming subproblems via projected
gradient descent on `EuclideanSpace ℝ ι`:

1. **Euclidean quadratic objective and gradient**: `Papers.arxiv_2206_07524.euclidQPObj` and
   `Papers.arxiv_2206_07524.qpGrad`, exact second-order Taylor identity `euclidQPObj_sub_eq`,
   $L$-smooth quadratic upper bound `euclidQPObj_le_quadratic_upper`, and positive-semidefinite
   convexity lower bound `euclidQPObj_ge_linear_lower`.
2. **Projected gradient operator and iteration**: `Papers.arxiv_2206_07524.pgStep` and
   `Papers.arxiv_2206_07524.pgIter`, feasibility invariance (`pgStep_mem`, `pgIter_mem`),
   sufficient descent (`euclidQPObj_pgStep_le`), monotone objective decrease
   (`antitone_euclidQPObj_pgIter`), fixed-point optimality equivalence
   (`pgStep_eq_self_iff_isMinOn`), and the $O(1/k)$ ergodic/monotone suboptimality bound
   (`euclidQPObj_pgIter_sub_le`).
3. **Specialization to `FuzzyQP` $\alpha$-cut subproblems**: Euclidean feasible sets
   `FuzzyQP.euclidLowerFeasibleSet` and `FuzzyQP.euclidUpperFeasibleSet` (closedness and
   convexity), projected gradient steps and iterates (`FuzzyQP.lowerPGStep`,
   `FuzzyQP.lowerPGIter`, `FuzzyQP.upperPGStep`, `FuzzyQP.upperPGIter`), and their descent,
   fixed-point optimality, and $O(1/k)$ convergence corollaries.

## Main declarations

- `Papers.arxiv_2206_07524.euclidQPObj`, `Papers.arxiv_2206_07524.qpGrad`,
  `Papers.arxiv_2206_07524.exists_gradLipschitz`,
  `Papers.arxiv_2206_07524.not_lipschitz_euclidQPObj`,
  `Papers.arxiv_2206_07524.not_lipschitz_euclidQPObj_of_posDef`,
  `Papers.arxiv_2206_07524.euclidQPObj_sub_eq`,
  `Papers.arxiv_2206_07524.euclidQPObj_le_quadratic_upper`,
  `Papers.arxiv_2206_07524.euclidQPObj_ge_linear_lower`.
- `Papers.arxiv_2206_07524.pgStep`, `Papers.arxiv_2206_07524.pgIter`,
  `Papers.arxiv_2206_07524.pgStep_mem`, `Papers.arxiv_2206_07524.pgIter_mem`,
  `Papers.arxiv_2206_07524.euclidQPObj_pgStep_le`,
  `Papers.arxiv_2206_07524.antitone_euclidQPObj_pgIter`,
  `Papers.arxiv_2206_07524.pgStep_eq_self_iff_isMinOn`,
  `Papers.arxiv_2206_07524.euclidQPObj_pgIter_sub_le`,
  `Papers.arxiv_2206_07524.tendsto_euclidQPObj_pgIter`.
- `Papers.arxiv_2206_07524.FuzzyQP.euclidLowerFeasibleSet`,
  `Papers.arxiv_2206_07524.FuzzyQP.euclidUpperFeasibleSet`,
  `Papers.arxiv_2206_07524.FuzzyQP.isClosed_euclidLowerFeasibleSet`,
  `Papers.arxiv_2206_07524.FuzzyQP.convex_euclidLowerFeasibleSet`,
  `Papers.arxiv_2206_07524.FuzzyQP.isClosed_euclidUpperFeasibleSet`,
  `Papers.arxiv_2206_07524.FuzzyQP.convex_euclidUpperFeasibleSet`,
  `Papers.arxiv_2206_07524.FuzzyQP.lowerPGStep`, `Papers.arxiv_2206_07524.FuzzyQP.lowerPGIter`,
  `Papers.arxiv_2206_07524.FuzzyQP.upperPGStep`, `Papers.arxiv_2206_07524.FuzzyQP.upperPGIter`,
  `Papers.arxiv_2206_07524.FuzzyQP.tendsto_lowerObj_lowerPGIter`,
  `Papers.arxiv_2206_07524.FuzzyQP.tendsto_upperObj_upperPGIter`,
  `Papers.arxiv_2206_07524.FuzzyQP.exists_lowerPGIter_witness_fin2`,
  and their descent, fixed-point optimality, and $O(1/k)$ convergence corollaries.

## Source correspondence

All anchors refer to `SajalFQP.tex` (`arXiv:2206.07524v2`):

- Section 4, Step 4 (`SajalFQP.tex:209–217`, solving Eq. (6)): `euclidQPObj`,
  `qpGrad`, `exists_gradLipschitz`, `not_lipschitz_euclidQPObj`, `pgStep`, `pgIter`,
  `tendsto_euclidQPObj_pgIter`, `FuzzyQP.euclidLowerFeasibleSet`, `FuzzyQP.lowerPGStep`,
  `FuzzyQP.lowerPGIter`, `FuzzyQP.tendsto_lowerObj_lowerPGIter`,
  `FuzzyQP.exists_lowerPGIter_witness_fin2`, and their descent, fixed-point, and $O(1/k)$
  convergence theorems.
- Section 4, Step 5 (`SajalFQP.tex:219–227`, solving Eq. (7)):
  `FuzzyQP.euclidUpperFeasibleSet`, `FuzzyQP.upperPGStep`, `FuzzyQP.upperPGIter`,
  `FuzzyQP.tendsto_upperObj_upperPGIter`, and their descent, fixed-point, and $O(1/k)$
  convergence theorems.

## Formalization Notes

- Section 4, Steps 4–5 (`SajalFQP.tex:216, 226`) describe $K_\alpha$ and $M_\alpha$ as the
  Lipschitz constants of the quadratic objectives $z_\alpha^L$ and $z_\alpha^U$; in projected
  gradient descent $x_{k+1} = \mathrm{proj}(x_k - \frac{1}{L} \nabla z(x_k))$, $L$ is the
  Lipschitz constant of the gradient $\nabla z(x) = Q x + c$ (since a quadratic function with
  $Q \neq 0$ is not globally Lipschitz on $\mathbb{R}^n$, proved in `not_lipschitz_euclidQPObj`).
- Section 4, Steps 4–5 (`SajalFQP.tex:216, 226`) refer to $\mathbb{S}_L$ and $\mathbb{S}_U$ as
  "half spaces" and omit the nonnegativity constraint $x \ge 0$ present in Eqs. (6)–(7);
  the full feasible sets $S_L(\alpha)$ and $S_U(\alpha)$ are closed convex polyhedra given by
  intersecting $\{x \mid A_\alpha^{L,U} x \le b_\alpha^{L,U}\}$ with the nonnegative orthant.
-/

public section

namespace Papers.arxiv_2206_07524

open PaperLib
open scoped Matrix InnerProductSpace

/-! ### Section 4 (Steps 4–5): Euclidean Quadratic Objective, Gradient, and Taylor Bounds -/

section EuclidQP

private lemma isSymm_of_posSemidef {ι : Type*} {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) :
    Q.IsSymm := by
  ext i j
  simpa [Matrix.conjTranspose] using congr_fun (congr_fun hQ.isHermitian.eq i) j

variable {ι : Type*} [Fintype ι]

private lemma inner_eq_dotProduct (u v : EuclideanSpace ℝ ι) : ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-- Quadratic objective `cᵀ x + (1 / 2) xᵀ Q x` evaluated on `EuclideanSpace ℝ ι`. -/
@[expose] noncomputable def euclidQPObj (Q : Matrix ι ι ℝ) (c : ι → ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  Optimization.qpObj Q c x.ofLp

/-- Definitional formula for `euclidQPObj`. -/
lemma euclidQPObj_def (Q : Matrix ι ι ℝ) (c : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    euclidQPObj Q c x = Optimization.qpObj Q c x.ofLp := by
  unfold euclidQPObj; rfl

/-- Evaluation formula for `euclidQPObj`. -/
@[simp, grind =]
lemma euclidQPObj_apply (Q : Matrix ι ι ℝ) (c : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    euclidQPObj Q c x = c ⬝ᵥ x.ofLp + (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)) := by
  unfold euclidQPObj; rfl

/-- Evaluation of `euclidQPObj` at the origin. -/
lemma euclidQPObj_zero (Q : Matrix ι ι ℝ) (c : ι → ℝ) : euclidQPObj Q c 0 = 0 := by
  simp

/-- Gradient `∇(cᵀ x + (1 / 2) xᵀ Q x) = Q x + c` in `EuclideanSpace ℝ ι` for symmetric `Q`. -/
noncomputable def qpGrad (Q : Matrix ι ι ℝ) (c : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (Q *ᵥ x.ofLp + c)

/-- Definitional formula for `qpGrad`. -/
lemma qpGrad_def (Q : Matrix ι ι ℝ) (c : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    qpGrad Q c x = WithLp.toLp 2 (Q *ᵥ x.ofLp + c) := by
  unfold qpGrad; rfl

/-- Coordinate evaluation of `qpGrad`. -/
@[simp, grind =]
lemma qpGrad_apply (Q : Matrix ι ι ℝ) (c : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    (qpGrad Q c x).ofLp = Q *ᵥ x.ofLp + c := by
  unfold qpGrad; rfl

/-- Difference of gradients `qpGrad Q c y - qpGrad Q c x` equals `Q *ᵥ (y - x)`. -/
@[simp, grind =]
lemma qpGrad_sub_qpGrad (Q : Matrix ι ι ℝ) (c : ι → ℝ) (x y : EuclideanSpace ℝ ι) :
    qpGrad Q c y - qpGrad Q c x = WithLp.toLp 2 (Q *ᵥ (y - x).ofLp) := by
  ext i
  simp [Matrix.mulVec_sub]

/-- Gradient Lipschitz bound from the operator-norm bound on `Q`. -/
theorem norm_qpGrad_sub_le {Q : Matrix ι ι ℝ} {L : ℝ}
    (hLip : ∀ u : EuclideanSpace ℝ ι, ‖WithLp.toLp 2 (Q *ᵥ u.ofLp)‖ ≤ L * ‖u‖)
    (c : ι → ℝ) (x y : EuclideanSpace ℝ ι) :
    ‖qpGrad Q c y - qpGrad Q c x‖ ≤ L * ‖y - x‖ := by
  rw [qpGrad_sub_qpGrad]
  exact hLip (y - x)

/-- Every matrix `Q` admits a strictly positive gradient Lipschitz constant `L > 0` satisfying
`‖Q u‖₂ ≤ L ‖u‖₂` for all `u : EuclideanSpace ℝ ι`. -/
theorem exists_gradLipschitz (Q : Matrix ι ι ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ u : EuclideanSpace ℝ ι, ‖WithLp.toLp 2 (Q *ᵥ u.ofLp)‖ ≤ L * ‖u‖ := by
  let s : ℝ := ∑ i : ι, ∑ j : ι, (Q i j) ^ 2
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨1 + s, by linarith, fun u ↦ ?_⟩
  have hu2 : ‖u‖ ^ 2 = ∑ j : ι, (u.ofLp j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hq2 : ‖WithLp.toLp 2 (Q *ᵥ u.ofLp)‖ ^ 2 =
      ∑ i : ι, (∑ j : ι, Q i j * u.ofLp j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
  have hcs : ∀ i : ι, (∑ j : ι, Q i j * u.ofLp j) ^ 2 ≤
      (∑ j : ι, (Q i j) ^ 2) * ‖u‖ ^ 2 := fun i ↦ by
    rw [hu2]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ Q i j) (fun j ↦ u.ofLp j)
  have hsum : ‖WithLp.toLp 2 (Q *ᵥ u.ofLp)‖ ^ 2 ≤ ((1 + s) * ‖u‖) ^ 2 := by
    calc ‖WithLp.toLp 2 (Q *ᵥ u.ofLp)‖ ^ 2
        = ∑ i : ι, (∑ j : ι, Q i j * u.ofLp j) ^ 2 := hq2
      _ ≤ ∑ i : ι, (∑ j : ι, (Q i j) ^ 2) * ‖u‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hcs i
      _ = s * ‖u‖ ^ 2 := by rw [← Finset.sum_mul]
      _ ≤ (1 + s) ^ 2 * ‖u‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          nlinarith
      _ = ((1 + s) * ‖u‖) ^ 2 := by ring
  exact le_of_sq_le_sq hsum (by positivity)

/-- Counterexample showing why Steps 4–5 (`SajalFQP.tex:216, 226`) require Lipschitz constants of
the gradient rather than of the quadratic objective: whenever `uᵀ Q u ≠ 0`, `euclidQPObj Q c` is
not globally Lipschitz on `EuclideanSpace ℝ ι`. -/
theorem not_lipschitz_euclidQPObj (Q : Matrix ι ι ℝ) (c : ι → ℝ)
    {u : EuclideanSpace ℝ ι} (hu : u.ofLp ⬝ᵥ (Q *ᵥ u.ofLp) ≠ 0) (K : ℝ) :
    ∃ x y : EuclideanSpace ℝ ι, K * ‖x - y‖ < |euclidQPObj Q c x - euclidQPObj Q c y| := by
  have hu_ne : u ≠ 0 := by
    intro h0
    apply hu
    simp [h0]
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  set a : ℝ := (1 / 2 : ℝ) * (u.ofLp ⬝ᵥ (Q *ᵥ u.ofLp))
  have ha_ne : a ≠ 0 := mul_ne_zero (by norm_num) hu
  have ha_pos : 0 < |a| := abs_pos.mpr ha_ne
  set b : ℝ := c ⬝ᵥ u.ofLp
  set t : ℝ := (|K| * ‖u‖ + |b| + 1) / |a|
  have ht_pos : 0 < t := by positivity
  refine ⟨t • u, 0, ?_⟩
  have hdiff_norm : ‖t • u - (0 : EuclideanSpace ℝ ι)‖ = t * ‖u‖ := by
    rw [sub_zero, norm_smul, Real.norm_of_nonneg ht_pos.le]
  have hdiff_obj : euclidQPObj Q c (t • u) - euclidQPObj Q c 0 = t * b + t ^ 2 * a := by
    rw [euclidQPObj_zero, sub_zero, euclidQPObj_def, show (t • u).ofLp = t • u.ofLp by rfl,
      Optimization.qpObj_smul]
    dsimp [a, b]
    ring
  have hta : t * |a| = |K| * ‖u‖ + |b| + 1 := by
    dsimp [t]
    field_simp [ha_pos.ne']
  have h1 : K * ‖t • u - (0 : EuclideanSpace ℝ ι)‖ ≤ t * (|K| * ‖u‖) := by
    rw [hdiff_norm]
    have hK : K ≤ |K| := le_abs_self K
    nlinarith [mul_nonneg ht_pos.le hnorm_pos.le]
  have h2 : t * (|K| * ‖u‖) < t ^ 2 * |a| - t * |b| := by
    have hlt : |K| * ‖u‖ < t * |a| - |b| := by linarith
    have hmul := mul_lt_mul_of_pos_left hlt ht_pos
    nlinarith
  have h3 : t ^ 2 * |a| - t * |b| ≤ |t * b + t ^ 2 * a| := by
    have htri : |t ^ 2 * a| - |t * b| ≤ |t * b + t ^ 2 * a| := by
      have := abs_sub_abs_le_abs_sub (t ^ 2 * a) (-(t * b))
      simpa [sub_neg_eq_add, add_comm] using this
    have habs1 : |t ^ 2 * a| = t ^ 2 * |a| := by rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
    have habs2 : |t * b| = t * |b| := by rw [abs_mul, abs_of_nonneg ht_pos.le]
    linarith
  rw [hdiff_obj]
  linarith

/-- In particular, for any nonempty index type `ι` and positive definite `Q`, `euclidQPObj Q c` is
not globally Lipschitz on `EuclideanSpace ℝ ι`. -/
theorem not_lipschitz_euclidQPObj_of_posDef [Nonempty ι] {Q : Matrix ι ι ℝ} (hQ : Q.PosDef)
    (c : ι → ℝ) (K : ℝ) :
    ∃ x y : EuclideanSpace ℝ ι, K * ‖x - y‖ < |euclidQPObj Q c x - euclidQPObj Q c y| := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 (Pi.single i₀ 1)
  have hu_ne : u.ofLp ≠ 0 := by
    intro h0
    have := congr_fun h0 i₀
    simp [u] at this
  have hpos : 0 < u.ofLp ⬝ᵥ (Q *ᵥ u.ofLp) := by
    simpa using hQ.dotProduct_mulVec_pos hu_ne
  exact not_lipschitz_euclidQPObj Q c hpos.ne' K

/-- Exact second-order Taylor identity for `euclidQPObj` when `Q` is symmetric. -/
theorem euclidQPObj_sub_eq {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (c : ι → ℝ)
    (x y : EuclideanSpace ℝ ι) :
    euclidQPObj Q c y - euclidQPObj Q c x =
      ⟪qpGrad Q c x, y - x⟫_ℝ + (1 / 2 : ℝ) * ((y.ofLp - x.ofLp) ⬝ᵥ (Q *ᵥ (y.ofLp - x.ofLp))) := by
  rw [euclidQPObj_def, euclidQPObj_def, Optimization.qpObj_sub_eq hQ c x.ofLp y.ofLp,
    inner_eq_dotProduct, qpGrad_apply, add_comm c (Q *ᵥ x.ofLp)]
  rfl

/-- Descent-lemma quadratic upper bound for `euclidQPObj` under `L`-Lipschitz gradient. -/
theorem euclidQPObj_le_quadratic_upper {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) {L : ℝ}
    (hLip : ∀ u : EuclideanSpace ℝ ι, ‖WithLp.toLp 2 (Q *ᵥ u.ofLp)‖ ≤ L * ‖u‖)
    (c : ι → ℝ) (x y : EuclideanSpace ℝ ι) :
    euclidQPObj Q c y ≤
      euclidQPObj Q c x + ⟪qpGrad Q c x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 := by
  have htaylor := euclidQPObj_sub_eq hQ c x y
  set u : EuclideanSpace ℝ ι := y - x
  have hquad : (y.ofLp - x.ofLp) ⬝ᵥ (Q *ᵥ (y.ofLp - x.ofLp)) =
      ⟪u, WithLp.toLp 2 (Q *ᵥ u.ofLp)⟫_ℝ := by
    rw [inner_eq_dotProduct]
    rfl
  have hcs : ⟪u, WithLp.toLp 2 (Q *ᵥ u.ofLp)⟫_ℝ ≤ L * ‖u‖ ^ 2 := by
    calc ⟪u, WithLp.toLp 2 (Q *ᵥ u.ofLp)⟫_ℝ
        ≤ ‖u‖ * ‖WithLp.toLp 2 (Q *ᵥ u.ofLp)‖ := real_inner_le_norm _ _
      _ ≤ ‖u‖ * (L * ‖u‖) := mul_le_mul_of_nonneg_left (hLip u) (norm_nonneg u)
      _ = L * ‖u‖ ^ 2 := by ring
  linarith

/-- First-order convexity lower bound for `euclidQPObj` when `Q` is positive semidefinite. -/
theorem euclidQPObj_ge_linear_lower {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (c : ι → ℝ)
    (x y : EuclideanSpace ℝ ι) :
    euclidQPObj Q c x + ⟪qpGrad Q c x, y - x⟫_ℝ ≤ euclidQPObj Q c y := by
  have htaylor := euclidQPObj_sub_eq (isSymm_of_posSemidef hQ) c x y
  have hpsd : 0 ≤ (y.ofLp - x.ofLp) ⬝ᵥ (Q *ᵥ (y.ofLp - x.ofLp)) := by
    simpa using hQ.dotProduct_mulVec_nonneg (y.ofLp - x.ofLp)
  linarith

end EuclidQP

/-! ### Section 4 (Steps 4–5): Projected Gradient Operator, Descent, and Convergence -/

section ProjectedGradient

variable {ι : Type*} [Fintype ι]

/-- Single projected gradient step `proj_C (x - (1 / L) • ∇q(x))` on `EuclideanSpace ℝ ι`. -/
@[expose] noncomputable def pgStep (Q : Matrix ι ι ℝ) (c : ι → ℝ) (C : Set (EuclideanSpace ℝ ι))
    (L : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  Optimization.convexProj C (x - (1 / L) • qpGrad Q c x)

/-- Definitional formula for `pgStep`. -/
lemma pgStep_def (Q : Matrix ι ι ℝ) (c : ι → ℝ) (C : Set (EuclideanSpace ℝ ι)) (L : ℝ)
    (x : EuclideanSpace ℝ ι) :
    pgStep Q c C L x = Optimization.convexProj C (x - (1 / L) • qpGrad Q c x) := by
  unfold pgStep; rfl

/-- Projected gradient iteration sequence `x_{k+1} = pgStep Q c C L x_k` initialized at `x₀`. -/
@[expose] noncomputable def pgIter (Q : Matrix ι ι ℝ) (c : ι → ℝ) (C : Set (EuclideanSpace ℝ ι))
    (L : ℝ) (x₀ : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι
  | 0 => x₀
  | k + 1 => pgStep Q c C L (pgIter Q c C L x₀ k)

/-- Initial iterate `pgIter ... 0 = x₀`. -/
@[simp, grind =]
lemma pgIter_zero (Q : Matrix ι ι ℝ) (c : ι → ℝ) (C : Set (EuclideanSpace ℝ ι)) (L : ℝ)
    (x₀ : EuclideanSpace ℝ ι) :
    pgIter Q c C L x₀ 0 = x₀ := by
  unfold pgIter; rfl

/-- Inductive step `pgIter ... (k + 1) = pgStep ... (pgIter ... k)`. -/
@[simp, grind =]
lemma pgIter_succ (Q : Matrix ι ι ℝ) (c : ι → ℝ) (C : Set (EuclideanSpace ℝ ι)) (L : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    pgIter Q c C L x₀ (k + 1) = pgStep Q c C L (pgIter Q c C L x₀ k) := rfl

/-- Every projected gradient step lies in the nonempty closed convex constraint set `C`. -/
theorem pgStep_mem (Q : Matrix ι ι ℝ) (c : ι → ℝ) {C : Set (EuclideanSpace ℝ ι)}
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hC : Convex ℝ C) (L : ℝ)
    (x : EuclideanSpace ℝ ι) :
    pgStep Q c C L x ∈ C :=
  Optimization.convexProj_mem hCne hCcl hC _

/-- Every iterate of `pgIter` remains in `C` when initialized at `x₀ ∈ C`. -/
theorem pgIter_mem (Q : Matrix ι ι ℝ) (c : ι → ℝ) {C : Set (EuclideanSpace ℝ ι)}
    (hCcl : IsClosed C) (hC : Convex ℝ C) (L : ℝ) {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ C)
    (k : ℕ) :
    pgIter Q c C L x₀ k ∈ C := by
  induction k with
  | zero => exact hx₀
  | succ k ih => exact pgStep_mem Q c ⟨x₀, hx₀⟩ hCcl hC L _

/-- Sufficient objective decrease for a single projected gradient step:
`q(pgStep x) ≤ q(x) - (L / 2) * ‖pgStep x - x‖ ^ 2`. -/
theorem euclidQPObj_pgStep_le {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) {L : ℝ} (hL : 0 < L)
    (hLip : ∀ u : EuclideanSpace ℝ ι, ‖WithLp.toLp 2 (Q *ᵥ u.ofLp)‖ ≤ L * ‖u‖)
    {C : Set (EuclideanSpace ℝ ι)} (hCcl : IsClosed C) (hC : Convex ℝ C)
    (c : ι → ℝ) {x : EuclideanSpace ℝ ι} (hx : x ∈ C) :
    euclidQPObj Q c (pgStep Q c C L x) ≤
      euclidQPObj Q c x - (L / 2) * ‖pgStep Q c C L x - x‖ ^ 2 := by
  set x' := pgStep Q c C L x
  have hvi : ⟪(x - (1 / L) • qpGrad Q c x) - x', x - x'⟫_ℝ ≤ 0 :=
    Optimization.inner_sub_convexProj_le_zero ⟨x, hx⟩ hCcl hC _ hx
  have hvec : (x - (1 / L) • qpGrad Q c x) - x' = (x - x') - (1 / L) • qpGrad Q c x := by abel
  rw [hvec, inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
    norm_sub_rev x x', show x - x' = -(x' - x) by abel, inner_neg_right] at hvi
  have hgrad : ⟪qpGrad Q c x, x' - x⟫_ℝ ≤ -L * ‖x' - x‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hvi hL.le
    have hLne : L ≠ 0 := hL.ne'
    have hcancel : L * (‖x' - x‖ ^ 2 - 1 / L * -⟪qpGrad Q c x, x' - x⟫_ℝ) =
        L * ‖x' - x‖ ^ 2 + ⟪qpGrad Q c x, x' - x⟫_ℝ := by
      field_simp [hLne]
      ring
    linarith
  have hub := euclidQPObj_le_quadratic_upper hQ hLip c x x'
  linarith

/-- Monotone objective decrease along the projected gradient iteration sequence `pgIter`. -/
theorem antitone_euclidQPObj_pgIter {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) {L : ℝ} (hL : 0 < L)
    (hLip : ∀ u : EuclideanSpace ℝ ι, ‖WithLp.toLp 2 (Q *ᵥ u.ofLp)‖ ≤ L * ‖u‖)
    {C : Set (EuclideanSpace ℝ ι)} (hCcl : IsClosed C) (hC : Convex ℝ C)
    (c : ι → ℝ) {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ C) :
    Antitone fun k ↦ euclidQPObj Q c (pgIter Q c C L x₀ k) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hk_mem : pgIter Q c C L x₀ k ∈ C := pgIter_mem Q c hCcl hC L hx₀ k
  have hstep := euclidQPObj_pgStep_le hQ hL hLip hCcl hC c hk_mem
  have hnonneg : 0 ≤ (L / 2) * ‖pgStep Q c C L (pgIter Q c C L x₀ k) -
      pgIter Q c C L x₀ k‖ ^ 2 := by positivity
  rw [pgIter_succ]
  linarith

/-- Fixed-point optimality characterization: `pgStep x = x` if and only if `x ∈ C` is a global
minimizer of `euclidQPObj Q c` on `C`. -/
theorem pgStep_eq_self_iff_isMinOn {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) {L : ℝ} (hL : 0 < L)
    {C : Set (EuclideanSpace ℝ ι)} (hCne : C.Nonempty) (hCcl : IsClosed C) (hC : Convex ℝ C)
    (c : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    pgStep Q c C L x = x ↔ x ∈ C ∧ IsMinOn (euclidQPObj Q c) C x := by
  have hLinv : 0 < 1 / L := one_div_pos.mpr hL
  constructor
  · intro hfix
    have hx : x ∈ C := hfix ▸ pgStep_mem Q c hCne hCcl hC L x
    refine ⟨hx, fun y hy ↦ ?_⟩
    have hvi : ⟪(x - (1 / L) • qpGrad Q c x) - x, y - x⟫_ℝ ≤ 0 := by
      have h := Optimization.inner_sub_convexProj_le_zero hCne hCcl hC
        (x - (1 / L) • qpGrad Q c x) hy
      rwa [← pgStep_def, hfix] at h
    have hvec : (x - (1 / L) • qpGrad Q c x) - x = -(1 / L) • qpGrad Q c x := by
      simp [sub_eq_add_neg, neg_smul]
    rw [hvec, inner_smul_left, RCLike.conj_to_real] at hvi
    have hinner : 0 ≤ ⟪qpGrad Q c x, y - x⟫_ℝ := by nlinarith
    exact le_trans (le_add_of_nonneg_right hinner) (euclidQPObj_ge_linear_lower hQ c x y)
  · rintro ⟨hx, hmin⟩
    symm
    rw [pgStep_def, Optimization.eq_convexProj_iff_inner_le_zero hCne hCcl hC]
    refine ⟨hx, fun y hy ↦ ?_⟩
    have hvec : (x - (1 / L) • qpGrad Q c x) - x = -(1 / L) • qpGrad Q c x := by
      simp [sub_eq_add_neg, neg_smul]
    rw [hvec, inner_smul_left, RCLike.conj_to_real]
    suffices hinner : 0 ≤ ⟪qpGrad Q c x, y - x⟫_ℝ by nlinarith
    by_contra! hneg
    set g : ℝ := -⟪qpGrad Q c x, y - x⟫_ℝ
    have hg : 0 < g := neg_pos.mpr hneg
    set M : ℝ := (1 / 2 : ℝ) * ((y.ofLp - x.ofLp) ⬝ᵥ (Q *ᵥ (y.ofLp - x.ofLp)))
    have hM : 0 ≤ M := by
      have hpsd : 0 ≤ (y.ofLp - x.ofLp) ⬝ᵥ (Q *ᵥ (y.ofLp - x.ofLp)) := by
        simpa using hQ.dotProduct_mulVec_nonneg (y.ofLp - x.ofLp)
      positivity
    set t : ℝ := min (1 / 2 : ℝ) (g / (2 * (M + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
    have ht_le_bound : t ≤ g / (2 * (M + 1)) := min_le_right _ _
    have hz_mem : (1 - t) • x + t • y ∈ C :=
      hC hx hy (by linarith) ht_pos.le (sub_add_cancel 1 t)
    have hz_eq : (1 - t) • x + t • y = x + t • (y - x) := by module
    have hobj_le : euclidQPObj Q c x ≤ euclidQPObj Q c (x + t • (y - x)) := by
      rw [← hz_eq]
      exact hmin hz_mem
    have htaylor := euclidQPObj_sub_eq (isSymm_of_posSemidef hQ) c x (x + t • (y - x))
    have hdiff_lp : (x + t • (y - x)).ofLp - x.ofLp = t • (y.ofLp - x.ofLp) := by
      ext i; simp
    have hquad_t : ((x + t • (y - x)).ofLp - x.ofLp) ⬝ᵥ
        (Q *ᵥ ((x + t • (y - x)).ofLp - x.ofLp)) =
        t ^ 2 * ((y.ofLp - x.ofLp) ⬝ᵥ (Q *ᵥ (y.ofLp - x.ofLp))) := by
      rw [hdiff_lp, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
      simp only [smul_eq_mul]
      ring
    rw [add_sub_cancel_left, inner_smul_right, hquad_t] at htaylor
    have h0 : 0 ≤ t * (-g + t * M) := by
      have : t * ⟪qpGrad Q c x, y - x⟫_ℝ +
          (1 / 2 : ℝ) * (t ^ 2 * ((y.ofLp - x.ofLp) ⬝ᵥ (Q *ᵥ (y.ofLp - x.ofLp)))) =
          t * (-g + t * M) := by dsimp [g, M]; ring
      linarith
    have htM : t * M < g := by
      calc t * M ≤ (g / (2 * (M + 1))) * M := mul_le_mul_of_nonneg_right ht_le_bound hM
        _ = g * (M / (2 * (M + 1))) := by ring
        _ < g * 1 := mul_lt_mul_of_pos_left (by rw [div_lt_one (by positivity)]; linarith) hg
        _ = g := mul_one g
    have hneg_prod : t * (-g + t * M) < 0 := mul_neg_of_pos_of_neg ht_pos (by linarith)
    linarith

private lemma pgStep_sub_opt_le {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) {L : ℝ} (hL : 0 < L)
    (hLip : ∀ u : EuclideanSpace ℝ ι, ‖WithLp.toLp 2 (Q *ᵥ u.ofLp)‖ ≤ L * ‖u‖)
    {C : Set (EuclideanSpace ℝ ι)} (hCcl : IsClosed C) (hC : Convex ℝ C)
    (c : ι → ℝ) {x xStar : EuclideanSpace ℝ ι} (hx : x ∈ C) (hxStar : xStar ∈ C) :
    euclidQPObj Q c (pgStep Q c C L x) - euclidQPObj Q c xStar ≤
      (L / 2) * (‖x - xStar‖ ^ 2 - ‖pgStep Q c C L x - xStar‖ ^ 2) := by
  set x' := pgStep Q c C L x
  have hvi : ⟪(x - (1 / L) • qpGrad Q c x) - x', xStar - x'⟫_ℝ ≤ 0 :=
    Optimization.inner_sub_convexProj_le_zero ⟨x, hx⟩ hCcl hC _ hxStar
  have hvec : (x - (1 / L) • qpGrad Q c x) - x' = (x - x') - (1 / L) • qpGrad Q c x := by abel
  rw [hvec, inner_sub_left, inner_smul_left, RCLike.conj_to_real] at hvi
  have hLne : L ≠ 0 := hL.ne'
  have hvi_L : L * ⟪x - x', xStar - x'⟫_ℝ ≤ ⟪qpGrad Q c x, xStar - x'⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left hvi hL.le
    have hcancel : L * (⟪x - x', xStar - x'⟫_ℝ - 1 / L * ⟪qpGrad Q c x, xStar - x'⟫_ℝ) =
        L * ⟪x - x', xStar - x'⟫_ℝ - ⟪qpGrad Q c x, xStar - x'⟫_ℝ := by
      field_simp [hLne]
    linarith
  have hgrad_split : ⟪qpGrad Q c x, x' - xStar⟫_ℝ =
      ⟪qpGrad Q c x, x' - x⟫_ℝ - ⟪qpGrad Q c x, xStar - x⟫_ℝ := by
    rw [show x' - xStar = (x' - x) - (xStar - x) by abel, inner_sub_right]
  have hconv : ⟪qpGrad Q c x, xStar - x⟫_ℝ ≤ euclidQPObj Q c xStar - euclidQPObj Q c x := by
    linarith [euclidQPObj_ge_linear_lower hQ c x xStar]
  have hub : euclidQPObj Q c x' - euclidQPObj Q c x ≤
      ⟪qpGrad Q c x, x' - x⟫_ℝ + (L / 2) * ‖x' - x‖ ^ 2 := by
    linarith [euclidQPObj_le_quadratic_upper (isSymm_of_posSemidef hQ) hLip c x x']
  have hgrad_neg : ⟪qpGrad Q c x, x' - xStar⟫_ℝ = -⟪qpGrad Q c x, xStar - x'⟫_ℝ := by
    rw [show x' - xStar = -(xStar - x') by abel, inner_neg_right]
  have hinner_sym : ⟪x - x', xStar - x'⟫_ℝ = -⟪x' - x, xStar - x'⟫_ℝ := by
    rw [show x - x' = -(x' - x) by abel, inner_neg_left]
  have hnorm_id : ‖x - xStar‖ ^ 2 - ‖x' - xStar‖ ^ 2 =
      2 * ⟪x' - x, xStar - x'⟫_ℝ + ‖x' - x‖ ^ 2 := by
    have hsub : x - xStar = (x - x') + (x' - xStar) := by abel
    rw [hsub, norm_add_sq_real, show x - x' = -(x' - x) by abel, norm_neg, inner_neg_left,
      show x' - xStar = -(xStar - x') by abel, norm_neg, inner_neg_right]
    ring
  calc euclidQPObj Q c x' - euclidQPObj Q c xStar
      = (euclidQPObj Q c x' - euclidQPObj Q c x) - (euclidQPObj Q c xStar - euclidQPObj Q c x) := by
          ring
    _ ≤ (⟪qpGrad Q c x, x' - x⟫_ℝ + (L / 2) * ‖x' - x‖ ^ 2) - ⟪qpGrad Q c x, xStar - x⟫_ℝ :=
          sub_le_sub hub hconv
    _ = ⟪qpGrad Q c x, x' - xStar⟫_ℝ + (L / 2) * ‖x' - x‖ ^ 2 := by
          rw [hgrad_split]; ring
    _ = -⟪qpGrad Q c x, xStar - x'⟫_ℝ + (L / 2) * ‖x' - x‖ ^ 2 := by
          rw [hgrad_neg]
    _ ≤ -(L * ⟪x - x', xStar - x'⟫_ℝ) + (L / 2) * ‖x' - x‖ ^ 2 := by
          linarith
    _ = (L / 2) * (2 * ⟪x' - x, xStar - x'⟫_ℝ + ‖x' - x‖ ^ 2) := by
          rw [hinner_sym]; ring
    _ = (L / 2) * (‖x - xStar‖ ^ 2 - ‖x' - xStar‖ ^ 2) := by
          rw [hnorm_id]

/-- $O(1/k)$ convergence bound for projected gradient descent on a convex quadratic program:
`k * (q(x_k) - q(x^*)) ≤ (L / 2) * ‖x₀ - x^*‖ ^ 2`. -/
theorem euclidQPObj_pgIter_sub_le {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) {L : ℝ} (hL : 0 < L)
    (hLip : ∀ u : EuclideanSpace ℝ ι, ‖WithLp.toLp 2 (Q *ᵥ u.ofLp)‖ ≤ L * ‖u‖)
    {C : Set (EuclideanSpace ℝ ι)} (hCcl : IsClosed C) (hC : Convex ℝ C)
    (c : ι → ℝ) {x₀ xStar : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ C) (hxStar : xStar ∈ C) (k : ℕ) :
    (k : ℝ) * (euclidQPObj Q c (pgIter Q c C L x₀ k) - euclidQPObj Q c xStar) ≤
      (L / 2) * ‖x₀ - xStar‖ ^ 2 := by
  have hanti := antitone_euclidQPObj_pgIter (isSymm_of_posSemidef hQ) hL hLip hCcl hC c hx₀
  have hsum_lower :
      (k : ℝ) * (euclidQPObj Q c (pgIter Q c C L x₀ k) - euclidQPObj Q c xStar) ≤
        ∑ j ∈ Finset.range k,
          (euclidQPObj Q c (pgIter Q c C L x₀ (j + 1)) - euclidQPObj Q c xStar) := by
    calc (k : ℝ) * (euclidQPObj Q c (pgIter Q c C L x₀ k) - euclidQPObj Q c xStar)
        = ∑ _j ∈ Finset.range k,
            (euclidQPObj Q c (pgIter Q c C L x₀ k) - euclidQPObj Q c xStar) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range k,
            (euclidQPObj Q c (pgIter Q c C L x₀ (j + 1)) - euclidQPObj Q c xStar) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hle : j + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
          linarith [hanti hle]
  have hsum_upper :
      (∑ j ∈ Finset.range k,
        (euclidQPObj Q c (pgIter Q c C L x₀ (j + 1)) - euclidQPObj Q c xStar)) ≤
      (L / 2) * ‖x₀ - xStar‖ ^ 2 := by
    calc ∑ j ∈ Finset.range k,
          (euclidQPObj Q c (pgIter Q c C L x₀ (j + 1)) - euclidQPObj Q c xStar)
        ≤ ∑ j ∈ Finset.range k,
            ((L / 2) * ‖pgIter Q c C L x₀ j - xStar‖ ^ 2 -
              (L / 2) * ‖pgIter Q c C L x₀ (j + 1) - xStar‖ ^ 2) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hj_mem : pgIter Q c C L x₀ j ∈ C := pgIter_mem Q c hCcl hC L hx₀ j
          have hstep := pgStep_sub_opt_le hQ hL hLip hCcl hC c hj_mem hxStar
          rw [pgIter_succ]
          linarith
      _ = (L / 2) * ‖pgIter Q c C L x₀ 0 - xStar‖ ^ 2 -
            (L / 2) * ‖pgIter Q c C L x₀ k - xStar‖ ^ 2 :=
          Finset.sum_range_sub' (fun j ↦ (L / 2) * ‖pgIter Q c C L x₀ j - xStar‖ ^ 2) k
      _ ≤ (L / 2) * ‖x₀ - xStar‖ ^ 2 := by
          rw [pgIter_zero]
          have hnonneg : 0 ≤ (L / 2) * ‖pgIter Q c C L x₀ k - xStar‖ ^ 2 := by positivity
          linarith
  exact hsum_lower.trans hsum_upper

/-- Asymptotic convergence of objective values `euclidQPObj Q c (pgIter Q c C L x₀ k)` to the
minimum value `euclidQPObj Q c xStar` as `k → ∞`. -/
theorem tendsto_euclidQPObj_pgIter {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) {L : ℝ} (hL : 0 < L)
    (hLip : ∀ u : EuclideanSpace ℝ ι, ‖WithLp.toLp 2 (Q *ᵥ u.ofLp)‖ ≤ L * ‖u‖)
    {C : Set (EuclideanSpace ℝ ι)} (hCcl : IsClosed C) (hC : Convex ℝ C)
    (c : ι → ℝ) {x₀ xStar : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ C)
    (hxStar : xStar ∈ C) (hmin : IsMinOn (euclidQPObj Q c) C xStar) :
    Filter.Tendsto (fun k ↦ euclidQPObj Q c (pgIter Q c C L x₀ k))
      Filter.atTop (nhds (euclidQPObj Q c xStar)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (((L / 2) * ‖x₀ - xStar‖ ^ 2) / ε)
  refine ⟨max N 1, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_right N 1) hk
  have hkN : N ≤ k := le_trans (le_max_left N 1) hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk1)
  have hmem : pgIter Q c C L x₀ k ∈ C := pgIter_mem Q c hCcl hC L hx₀ k
  have hge : 0 ≤ euclidQPObj Q c (pgIter Q c C L x₀ k) - euclidQPObj Q c xStar :=
    sub_nonneg.mpr (hmin hmem)
  have hrate := euclidQPObj_pgIter_sub_le hQ hL hLip hCcl hC c hx₀ hxStar k
  have hdiv : euclidQPObj Q c (pgIter Q c C L x₀ k) - euclidQPObj Q c xStar ≤
      ((L / 2) * ‖x₀ - xStar‖ ^ 2) / k :=
    (le_div_iff₀ hk_pos).mpr (by simpa [mul_comm] using hrate)
  have hlt_k : (((L / 2) * ‖x₀ - xStar‖ ^ 2) / ε) < k :=
    lt_of_lt_of_le hN (Nat.cast_le.mpr hkN)
  have hlt_eps : ((L / 2) * ‖x₀ - xStar‖ ^ 2) / k < ε := by
    rw [div_lt_iff₀ hk_pos]
    have := (div_lt_iff₀ hε).mp hlt_k
    linarith
  rw [Real.dist_eq, abs_of_nonneg hge]
  exact lt_of_le_of_lt hdiv hlt_eps

end ProjectedGradient

/-! ### Section 4 (Steps 4–5): Specialization to `FuzzyQP` $\alpha$-Cut Subproblems -/

namespace FuzzyQP

section EuclidFeasible

variable {ι κ : Type*} [Fintype ι] (P : FuzzyQP ι κ)

/-- Euclidean feasible set `S_L(α)` in `EuclideanSpace ℝ ι` for the lower-bound QP (Eq. (6)). -/
def euclidLowerFeasibleSet (α : ℝ) : Set (EuclideanSpace ℝ ι) :=
  WithLp.toLp 2 '' P.lowerFeasibleSet α

/-- Definitional formula for `FuzzyQP.euclidLowerFeasibleSet`. -/
lemma euclidLowerFeasibleSet_def (α : ℝ) :
    P.euclidLowerFeasibleSet α = WithLp.toLp 2 '' P.lowerFeasibleSet α := by
  unfold euclidLowerFeasibleSet; rfl

/-- Membership characterization for `FuzzyQP.euclidLowerFeasibleSet`. -/
@[simp, grind =]
lemma mem_euclidLowerFeasibleSet_iff {α : ℝ} {x : EuclideanSpace ℝ ι} :
    x ∈ P.euclidLowerFeasibleSet α ↔ x.ofLp ∈ P.lowerFeasibleSet α := by
  unfold euclidLowerFeasibleSet
  exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hx ↦ ⟨x.ofLp, hx, by ext i; rfl⟩⟩

/-- Euclidean feasible set `S_U(α)` in `EuclideanSpace ℝ ι` for the upper-bound QP (Eq. (7)). -/
def euclidUpperFeasibleSet (α : ℝ) : Set (EuclideanSpace ℝ ι) :=
  WithLp.toLp 2 '' P.upperFeasibleSet α

/-- Definitional formula for `FuzzyQP.euclidUpperFeasibleSet`. -/
lemma euclidUpperFeasibleSet_def (α : ℝ) :
    P.euclidUpperFeasibleSet α = WithLp.toLp 2 '' P.upperFeasibleSet α := by
  unfold euclidUpperFeasibleSet; rfl

/-- Membership characterization for `FuzzyQP.euclidUpperFeasibleSet`. -/
@[simp, grind =]
lemma mem_euclidUpperFeasibleSet_iff {α : ℝ} {x : EuclideanSpace ℝ ι} :
    x ∈ P.euclidUpperFeasibleSet α ↔ x.ofLp ∈ P.upperFeasibleSet α := by
  unfold euclidUpperFeasibleSet
  exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hx ↦ ⟨x.ofLp, hx, by ext i; rfl⟩⟩

private lemma isClosed_nonnegQPFeasibleSet (A : Matrix κ ι ℝ) (b : κ → ℝ) :
    IsClosed (nonnegQPFeasibleSet A b) := by
  have heq : nonnegQPFeasibleSet A b =
      Optimization.qpFeasibleSet A b ∩ ⋂ j : ι, {x : ι → ℝ | 0 ≤ x j} := by
    ext x
    simp [nonnegQPFeasibleSet_def, isNonnegQPFeasible_iff]
  rw [heq]
  exact (Optimization.isClosed_qpFeasibleSet A b).inter
    (isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j))

private lemma convex_nonnegQPFeasibleSet (A : Matrix κ ι ℝ) (b : κ → ℝ) :
    Convex ℝ (nonnegQPFeasibleSet A b) := by
  intro x hx y hy a b' ha hb' hab
  rw [mem_nonnegQPFeasibleSet_iff, isNonnegQPFeasible_iff] at hx hy ⊢
  refine ⟨Optimization.convex_qpFeasibleSet A b hx.1 hy.1 ha hb' hab, fun j ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx.2 j)) (mul_nonneg hb' (hy.2 j))

/-- The Euclidean lower feasible set `P.euclidLowerFeasibleSet α` is closed. -/
theorem isClosed_euclidLowerFeasibleSet (α : ℝ) :
    IsClosed (P.euclidLowerFeasibleSet α) := by
  have heq : P.euclidLowerFeasibleSet α =
      (fun x : EuclideanSpace ℝ ι ↦ x.ofLp) ⁻¹' P.lowerFeasibleSet α := by
    ext x; simp
  rw [heq]
  exact (isClosed_nonnegQPFeasibleSet (P.lowerMat α) (P.lowerRhs α)).preimage
    (continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i)

/-- The Euclidean lower feasible set `P.euclidLowerFeasibleSet α` is convex. -/
theorem convex_euclidLowerFeasibleSet (α : ℝ) :
    Convex ℝ (P.euclidLowerFeasibleSet α) := by
  intro x hx y hy a b ha hb hab
  rw [mem_euclidLowerFeasibleSet_iff] at hx hy ⊢
  exact convex_nonnegQPFeasibleSet (P.lowerMat α) (P.lowerRhs α) hx hy ha hb hab

/-- The Euclidean upper feasible set `P.euclidUpperFeasibleSet α` is closed. -/
theorem isClosed_euclidUpperFeasibleSet (α : ℝ) :
    IsClosed (P.euclidUpperFeasibleSet α) := by
  have heq : P.euclidUpperFeasibleSet α =
      (fun x : EuclideanSpace ℝ ι ↦ x.ofLp) ⁻¹' P.upperFeasibleSet α := by
    ext x; simp
  rw [heq]
  exact (isClosed_nonnegQPFeasibleSet (P.upperMat α) (P.upperRhs α)).preimage
    (continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i)

/-- The Euclidean upper feasible set `P.euclidUpperFeasibleSet α` is convex. -/
theorem convex_euclidUpperFeasibleSet (α : ℝ) :
    Convex ℝ (P.euclidUpperFeasibleSet α) := by
  intro x hx y hy a b ha hb hab
  rw [mem_euclidUpperFeasibleSet_iff] at hx hy ⊢
  exact convex_nonnegQPFeasibleSet (P.upperMat α) (P.upperRhs α) hx hy ha hb hab

end EuclidFeasible

section LowerAndUpperPG

variable {ι κ : Type*} [Fintype ι] (P : FuzzyQP ι κ)

/-- Projected gradient step for the lower $\alpha$-cut QP (Eq. (6), Step 4). -/
@[expose] noncomputable def lowerPGStep (α L : ℝ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  pgStep (P.lowerQuad α) (P.lowerCost α) (P.euclidLowerFeasibleSet α) L x

/-- Definitional formula for `FuzzyQP.lowerPGStep`. -/
lemma lowerPGStep_def (α L : ℝ) (x : EuclideanSpace ℝ ι) :
    P.lowerPGStep α L x =
      pgStep (P.lowerQuad α) (P.lowerCost α) (P.euclidLowerFeasibleSet α) L x := by
  unfold lowerPGStep; rfl

/-- Projected gradient sequence for the lower $\alpha$-cut QP (Eq. (6), Step 4). -/
@[expose] noncomputable def lowerPGIter (α L : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    ℕ → EuclideanSpace ℝ ι :=
  pgIter (P.lowerQuad α) (P.lowerCost α) (P.euclidLowerFeasibleSet α) L x₀

/-- Definitional formula for `FuzzyQP.lowerPGIter`. -/
lemma lowerPGIter_def (α L : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    P.lowerPGIter α L x₀ =
      pgIter (P.lowerQuad α) (P.lowerCost α) (P.euclidLowerFeasibleSet α) L x₀ := by
  unfold lowerPGIter; rfl

/-- Projected gradient step for the upper $\alpha$-cut QP (Eq. (7), Step 5). -/
@[expose] noncomputable def upperPGStep (α L : ℝ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  pgStep (P.upperQuad α) (P.upperCost α) (P.euclidUpperFeasibleSet α) L x

/-- Definitional formula for `FuzzyQP.upperPGStep`. -/
lemma upperPGStep_def (α L : ℝ) (x : EuclideanSpace ℝ ι) :
    P.upperPGStep α L x =
      pgStep (P.upperQuad α) (P.upperCost α) (P.euclidUpperFeasibleSet α) L x := by
  unfold upperPGStep; rfl

/-- Projected gradient sequence for the upper $\alpha$-cut QP (Eq. (7), Step 5). -/
@[expose] noncomputable def upperPGIter (α L : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    ℕ → EuclideanSpace ℝ ι :=
  pgIter (P.upperQuad α) (P.upperCost α) (P.euclidUpperFeasibleSet α) L x₀

/-- Definitional formula for `FuzzyQP.upperPGIter`. -/
lemma upperPGIter_def (α L : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    P.upperPGIter α L x₀ =
      pgIter (P.upperQuad α) (P.upperCost α) (P.euclidUpperFeasibleSet α) L x₀ := by
  unfold upperPGIter; rfl

/-- Feasibility of `FuzzyQP.lowerPGStep` when `P.euclidLowerFeasibleSet α` is nonempty. -/
theorem lowerPGStep_mem {α : ℝ} (hne : (P.euclidLowerFeasibleSet α).Nonempty) (L : ℝ)
    (x : EuclideanSpace ℝ ι) :
    P.lowerPGStep α L x ∈ P.euclidLowerFeasibleSet α :=
  pgStep_mem _ _ hne (P.isClosed_euclidLowerFeasibleSet α) (P.convex_euclidLowerFeasibleSet α) L x

/-- Feasibility of every iterate of `FuzzyQP.lowerPGIter` initialized in `S_L(α)`. -/
theorem lowerPGIter_mem {α : ℝ} (L : ℝ) {x₀ : EuclideanSpace ℝ ι}
    (hx₀ : x₀ ∈ P.euclidLowerFeasibleSet α) (k : ℕ) :
    P.lowerPGIter α L x₀ k ∈ P.euclidLowerFeasibleSet α :=
  pgIter_mem _ _ (P.isClosed_euclidLowerFeasibleSet α) (P.convex_euclidLowerFeasibleSet α) L hx₀ k

/-- Sufficient descent of `P.lowerObj α` under a single step `P.lowerPGStep α L`. -/
theorem lowerObj_lowerPGStep_le {α L : ℝ} (hQ : (P.lowerQuad α).IsSymm) (hL : 0 < L)
    (hLip : ∀ u : EuclideanSpace ℝ ι, ‖WithLp.toLp 2 (P.lowerQuad α *ᵥ u.ofLp)‖ ≤ L * ‖u‖)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ P.euclidLowerFeasibleSet α) :
    P.lowerObj α (P.lowerPGStep α L x).ofLp ≤
      P.lowerObj α x.ofLp - (L / 2) * ‖P.lowerPGStep α L x - x‖ ^ 2 :=
  euclidQPObj_pgStep_le hQ hL hLip (P.isClosed_euclidLowerFeasibleSet α)
    (P.convex_euclidLowerFeasibleSet α) (P.lowerCost α) hx

/-- Monotone decrease of `P.lowerObj α` along `P.lowerPGIter α L x₀`. -/
theorem antitone_lowerObj_lowerPGIter {α L : ℝ} (hQ : (P.lowerQuad α).IsSymm) (hL : 0 < L)
    (hLip : ∀ u : EuclideanSpace ℝ ι, ‖WithLp.toLp 2 (P.lowerQuad α *ᵥ u.ofLp)‖ ≤ L * ‖u‖)
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ P.euclidLowerFeasibleSet α) :
    Antitone fun k ↦ P.lowerObj α (P.lowerPGIter α L x₀ k).ofLp :=
  antitone_euclidQPObj_pgIter hQ hL hLip (P.isClosed_euclidLowerFeasibleSet α)
    (P.convex_euclidLowerFeasibleSet α) (P.lowerCost α) hx₀

/-- Fixed-point optimality equivalence for the lower $\alpha$-cut projected gradient step. -/
theorem lowerPGStep_eq_self_iff_isMinOn {α L : ℝ} (hQ : (P.lowerQuad α).PosSemidef) (hL : 0 < L)
    (hne : (P.euclidLowerFeasibleSet α).Nonempty) (x : EuclideanSpace ℝ ι) :
    P.lowerPGStep α L x = x ↔
      x ∈ P.euclidLowerFeasibleSet α ∧
        IsMinOn (fun z : EuclideanSpace ℝ ι ↦ P.lowerObj α z.ofLp)
          (P.euclidLowerFeasibleSet α) x :=
  pgStep_eq_self_iff_isMinOn hQ hL hne (P.isClosed_euclidLowerFeasibleSet α)
    (P.convex_euclidLowerFeasibleSet α) (P.lowerCost α) x

/-- $O(1/k)$ convergence bound for `FuzzyQP.lowerPGIter`. -/
theorem lowerObj_lowerPGIter_sub_le {α L : ℝ} (hQ : (P.lowerQuad α).PosSemidef) (hL : 0 < L)
    (hLip : ∀ u : EuclideanSpace ℝ ι, ‖WithLp.toLp 2 (P.lowerQuad α *ᵥ u.ofLp)‖ ≤ L * ‖u‖)
    {x₀ xStar : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ P.euclidLowerFeasibleSet α)
    (hxStar : xStar ∈ P.euclidLowerFeasibleSet α) (k : ℕ) :
    (k : ℝ) * (P.lowerObj α (P.lowerPGIter α L x₀ k).ofLp - P.lowerObj α xStar.ofLp) ≤
      (L / 2) * ‖x₀ - xStar‖ ^ 2 :=
  euclidQPObj_pgIter_sub_le hQ hL hLip (P.isClosed_euclidLowerFeasibleSet α)
    (P.convex_euclidLowerFeasibleSet α) (P.lowerCost α) hx₀ hxStar k

/-- Feasibility of `FuzzyQP.upperPGStep` when `P.euclidUpperFeasibleSet α` is nonempty. -/
theorem upperPGStep_mem {α : ℝ} (hne : (P.euclidUpperFeasibleSet α).Nonempty) (L : ℝ)
    (x : EuclideanSpace ℝ ι) :
    P.upperPGStep α L x ∈ P.euclidUpperFeasibleSet α :=
  pgStep_mem _ _ hne (P.isClosed_euclidUpperFeasibleSet α) (P.convex_euclidUpperFeasibleSet α) L x

/-- Feasibility of every iterate of `FuzzyQP.upperPGIter` initialized in `S_U(α)`. -/
theorem upperPGIter_mem {α : ℝ} (L : ℝ) {x₀ : EuclideanSpace ℝ ι}
    (hx₀ : x₀ ∈ P.euclidUpperFeasibleSet α) (k : ℕ) :
    P.upperPGIter α L x₀ k ∈ P.euclidUpperFeasibleSet α :=
  pgIter_mem _ _ (P.isClosed_euclidUpperFeasibleSet α) (P.convex_euclidUpperFeasibleSet α) L hx₀ k

/-- Sufficient descent of `P.upperObj α` under a single step `P.upperPGStep α L`. -/
theorem upperObj_upperPGStep_le {α L : ℝ} (hQ : (P.upperQuad α).IsSymm) (hL : 0 < L)
    (hLip : ∀ u : EuclideanSpace ℝ ι, ‖WithLp.toLp 2 (P.upperQuad α *ᵥ u.ofLp)‖ ≤ L * ‖u‖)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ P.euclidUpperFeasibleSet α) :
    P.upperObj α (P.upperPGStep α L x).ofLp ≤
      P.upperObj α x.ofLp - (L / 2) * ‖P.upperPGStep α L x - x‖ ^ 2 :=
  euclidQPObj_pgStep_le hQ hL hLip (P.isClosed_euclidUpperFeasibleSet α)
    (P.convex_euclidUpperFeasibleSet α) (P.upperCost α) hx

/-- Monotone decrease of `P.upperObj α` along `P.upperPGIter α L x₀`. -/
theorem antitone_upperObj_upperPGIter {α L : ℝ} (hQ : (P.upperQuad α).IsSymm) (hL : 0 < L)
    (hLip : ∀ u : EuclideanSpace ℝ ι, ‖WithLp.toLp 2 (P.upperQuad α *ᵥ u.ofLp)‖ ≤ L * ‖u‖)
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ P.euclidUpperFeasibleSet α) :
    Antitone fun k ↦ P.upperObj α (P.upperPGIter α L x₀ k).ofLp :=
  antitone_euclidQPObj_pgIter hQ hL hLip (P.isClosed_euclidUpperFeasibleSet α)
    (P.convex_euclidUpperFeasibleSet α) (P.upperCost α) hx₀

/-- Fixed-point optimality equivalence for the upper $\alpha$-cut projected gradient step. -/
theorem upperPGStep_eq_self_iff_isMinOn {α L : ℝ} (hQ : (P.upperQuad α).PosSemidef) (hL : 0 < L)
    (hne : (P.euclidUpperFeasibleSet α).Nonempty) (x : EuclideanSpace ℝ ι) :
    P.upperPGStep α L x = x ↔
      x ∈ P.euclidUpperFeasibleSet α ∧
        IsMinOn (fun z : EuclideanSpace ℝ ι ↦ P.upperObj α z.ofLp)
          (P.euclidUpperFeasibleSet α) x :=
  pgStep_eq_self_iff_isMinOn hQ hL hne (P.isClosed_euclidUpperFeasibleSet α)
    (P.convex_euclidUpperFeasibleSet α) (P.upperCost α) x

/-- $O(1/k)$ convergence bound for `FuzzyQP.upperPGIter`. -/
theorem upperObj_upperPGIter_sub_le {α L : ℝ} (hQ : (P.upperQuad α).PosSemidef) (hL : 0 < L)
    (hLip : ∀ u : EuclideanSpace ℝ ι, ‖WithLp.toLp 2 (P.upperQuad α *ᵥ u.ofLp)‖ ≤ L * ‖u‖)
    {x₀ xStar : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ P.euclidUpperFeasibleSet α)
    (hxStar : xStar ∈ P.euclidUpperFeasibleSet α) (k : ℕ) :
    (k : ℝ) * (P.upperObj α (P.upperPGIter α L x₀ k).ofLp - P.upperObj α xStar.ofLp) ≤
      (L / 2) * ‖x₀ - xStar‖ ^ 2 :=
  euclidQPObj_pgIter_sub_le hQ hL hLip (P.isClosed_euclidUpperFeasibleSet α)
    (P.convex_euclidUpperFeasibleSet α) (P.upperCost α) hx₀ hxStar k

/-- Asymptotic objective convergence of `FuzzyQP.lowerPGIter` to the minimum value of
`P.lowerObj α` on `S_L(α)`. -/
theorem tendsto_lowerObj_lowerPGIter {α L : ℝ} (hQ : (P.lowerQuad α).PosSemidef) (hL : 0 < L)
    (hLip : ∀ u : EuclideanSpace ℝ ι, ‖WithLp.toLp 2 (P.lowerQuad α *ᵥ u.ofLp)‖ ≤ L * ‖u‖)
    {x₀ xStar : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ P.euclidLowerFeasibleSet α)
    (hxStar : xStar ∈ P.euclidLowerFeasibleSet α)
    (hmin : IsMinOn (fun z : EuclideanSpace ℝ ι ↦ P.lowerObj α z.ofLp)
      (P.euclidLowerFeasibleSet α) xStar) :
    Filter.Tendsto (fun k ↦ P.lowerObj α (P.lowerPGIter α L x₀ k).ofLp)
      Filter.atTop (nhds (P.lowerObj α xStar.ofLp)) :=
  tendsto_euclidQPObj_pgIter hQ hL hLip (P.isClosed_euclidLowerFeasibleSet α)
    (P.convex_euclidLowerFeasibleSet α) (P.lowerCost α) hx₀ hxStar hmin

/-- Asymptotic objective convergence of `FuzzyQP.upperPGIter` to the minimum value of
`P.upperObj α` on `S_U(α)`. -/
theorem tendsto_upperObj_upperPGIter {α L : ℝ} (hQ : (P.upperQuad α).PosSemidef) (hL : 0 < L)
    (hLip : ∀ u : EuclideanSpace ℝ ι, ‖WithLp.toLp 2 (P.upperQuad α *ᵥ u.ofLp)‖ ≤ L * ‖u‖)
    {x₀ xStar : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ P.euclidUpperFeasibleSet α)
    (hxStar : xStar ∈ P.euclidUpperFeasibleSet α)
    (hmin : IsMinOn (fun z : EuclideanSpace ℝ ι ↦ P.upperObj α z.ofLp)
      (P.euclidUpperFeasibleSet α) xStar) :
    Filter.Tendsto (fun k ↦ P.upperObj α (P.upperPGIter α L x₀ k).ofLp)
      Filter.atTop (nhds (P.upperObj α xStar.ofLp)) :=
  tendsto_euclidQPObj_pgIter hQ hL hLip (P.isClosed_euclidUpperFeasibleSet α)
    (P.convex_euclidUpperFeasibleSet α) (P.upperCost α) hx₀ hxStar hmin

end LowerAndUpperPG

/-- Non-vacuity witness for Steps 4–5 (`SajalFQP.tex:209–227`): there exist a nontrivial
two-variable `FuzzyQP`, Lipschitz constant `L > 0`, initial point `x₀`, and nonzero minimizer
`x*` satisfying every hypothesis of `lowerObj_lowerPGIter_sub_le` and
`tendsto_lowerObj_lowerPGIter`. -/
theorem exists_lowerPGIter_witness_fin2 :
    ∃ (P : FuzzyQP (Fin 2) (Fin 2)) (L : ℝ) (x₀ xStar : EuclideanSpace ℝ (Fin 2)),
      xStar ≠ 0 ∧
      (P.lowerQuad 1).PosDef ∧
      0 < L ∧
      (∀ u : EuclideanSpace ℝ (Fin 2), ‖WithLp.toLp 2 (P.lowerQuad 1 *ᵥ u.ofLp)‖ ≤ L * ‖u‖) ∧
      x₀ ∈ P.euclidLowerFeasibleSet 1 ∧
      xStar ∈ P.euclidLowerFeasibleSet 1 ∧
      IsMinOn (fun z : EuclideanSpace ℝ (Fin 2) ↦ P.lowerObj 1 z.ofLp)
        (P.euclidLowerFeasibleSet 1) xStar := by
  let c : TriangularFuzzyNum := ⟨-2, -2, -2, le_rfl, le_rfl⟩
  let q : TriangularFuzzyNum := ⟨2, 2, 2, le_rfl, le_rfl⟩
  let z0 : TriangularFuzzyNum := ⟨0, 0, 0, le_rfl, le_rfl⟩
  let o1 : TriangularFuzzyNum := ⟨1, 1, 1, le_rfl, le_rfl⟩
  let b : TriangularFuzzyNum := ⟨1, 1, 1, le_rfl, le_rfl⟩
  let P : FuzzyQP (Fin 2) (Fin 2) :=
    { cost := ![c, c]
      quad := ![![q, z0], ![z0, q]]
      mat := ![![o1, z0], ![z0, o1]]
      rhs := ![b, b] }
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hQeq : P.lowerQuad 1 = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, q, z0]
  have hQ : (P.lowerQuad 1).PosDef := by
    rw [hQeq]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hLip : ∀ u : EuclideanSpace ℝ (Fin 2),
      ‖WithLp.toLp 2 (P.lowerQuad 1 *ᵥ u.ofLp)‖ ≤ (2 : ℝ) * ‖u‖ := by
    intro u
    have hmul : WithLp.toLp 2 (P.lowerQuad 1 *ᵥ u.ofLp) = (2 : ℝ) • u := by
      ext i
      rw [hQeq]
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hmul, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hx₀ : x₀ ∈ P.euclidLowerFeasibleSet 1 := by
    rw [P.mem_euclidLowerFeasibleSet_iff, P.mem_lowerFeasibleSet_iff, isNonnegQPFeasible_iff]
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;>
        simp [P, o1, z0, b, x₀, Matrix.mulVec, dotProduct]
    · fin_cases j <;> simp [x₀]
  have hxStar : xStar ∈ P.euclidLowerFeasibleSet 1 := by
    rw [P.mem_euclidLowerFeasibleSet_iff, P.mem_lowerFeasibleSet_iff, isNonnegQPFeasible_iff]
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;>
        simp [P, o1, z0, b, xStar, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · fin_cases j <;> simp [xStar]
  have hmin : IsMinOn (fun z : EuclideanSpace ℝ (Fin 2) ↦ P.lowerObj 1 z.ofLp)
      (P.euclidLowerFeasibleSet 1) xStar := by
    intro z _
    have hc : P.lowerCost 1 = ![-2, -2] := by
      ext j; fin_cases j <;> simp [P, c]
    have hval : ∀ v : Fin 2 → ℝ, P.lowerObj 1 v = (v 0 - 1) ^ 2 + (v 1 - 1) ^ 2 - 2 := by
      intro v
      rw [lowerObj_def, Optimization.qpObj_def, hQeq, hc]
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    change P.lowerObj 1 xStar.ofLp ≤ P.lowerObj 1 z.ofLp
    rw [hval, hval]
    simp only [xStar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (z.ofLp 0 - 1), sq_nonneg (z.ofLp 1 - 1)]
  have hne : xStar ≠ 0 := by
    intro h0
    have hval := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    simp [xStar] at hval
  exact ⟨P, 2, x₀, xStar, hne, hQ, by norm_num, hLip, hx₀, hxStar, hmin⟩

end FuzzyQP

end Papers.arxiv_2206_07524
