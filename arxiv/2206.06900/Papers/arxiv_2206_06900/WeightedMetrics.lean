module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Defazio, Baoyu Zhou, Lin Xiao,
   "Grad-GradaGrad? A Non-Monotone Adaptive Stochastic Gradient Method", arXiv:2206.06900 (v1),
   https://arxiv.org/abs/2206.06900. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_06900.Algorithm
public import PaperLib.Optimization.FirstOrder.WeightedProjection.Basic
public import PaperLib.Optimization.FirstOrder.BregmanIteration

/-!
# Diagonal Weighted Inner Products and Norms

Specializes the canonical matrix-weighted inner products and squared norms
`Optimization.weightedInner` and `Optimization.weightedNormSq` from
`PaperLib.Optimization.WeightedProjection.Basic` (`⟨x, y⟩_B = x^T B y` and
`‖x‖_B² = x^T B x`, `adaptive2022.tex:169–171`) to diagonal weights `Matrix.diagonal w` for
Defazio, Zhou, and Xiao (*Grad-GradaGrad? A Non-Monotone Adaptive Stochastic Gradient Method*,
`arXiv:2206.06900v1`), together with coordinatewise Euclidean projection nonexpansiveness on
separable closed convex sets:

1. **Diagonal specialization** (`diagInner`, `diagNormSq`): transparent abbreviations of
   `Optimization.weightedInner (Matrix.diagonal w)` and
   `Optimization.weightedNormSq (Matrix.diagonal w)`, with coordinate-sum expansions
   (`diagInner_def`, `diagNormSq_def`), symmetry (`diagInner_comm`), nonnegativity
   (`diagNormSq_nonneg`), quadratic expansions (`diagNormSq_add`, `diagNormSq_sub`), and
   weight-difference identity (`diagNormSq_sub_weights`) proved via `Optimization.weightedInner`
   and `Optimization.weightedNormSq` lemmas.
2. **Diagonal inverse cancellation & separable projection nonexpansiveness**:
   inverse weight cancellation (`diagInner_diagMul_cancel`, `diagInner_inv_eq_inner_diagMul`,
   `diagNormSq_diagMul_inv`) and coordinatewise Euclidean projection nonexpansiveness
   (`diagNormSq_metricProj_productSet_sub_le`) on `X = Optimization.productSet Ω`.

## Main declarations

- `Papers.arxiv_2206_06900.diagInner`,
  `Papers.arxiv_2206_06900.diagNormSq`,
  `Papers.arxiv_2206_06900.diagInner_def`,
  `Papers.arxiv_2206_06900.diagNormSq_def`,
  `Papers.arxiv_2206_06900.diagInner_comm`,
  `Papers.arxiv_2206_06900.diagNormSq_nonneg`,
  `Papers.arxiv_2206_06900.diagNormSq_add`,
  `Papers.arxiv_2206_06900.diagNormSq_sub`,
  `Papers.arxiv_2206_06900.diagNormSq_sub_weights`,
  `Papers.arxiv_2206_06900.diagInner_diagMul_cancel`,
  `Papers.arxiv_2206_06900.diagInner_inv_eq_inner_diagMul`,
  `Papers.arxiv_2206_06900.diagNormSq_diagMul_inv`,
  `Papers.arxiv_2206_06900.diagNormSq_metricProj_productSet_sub_le`

## Source correspondence

- Matrix-weighted inner product and norm (`adaptive2022.tex:169–171`) →
  `Optimization.weightedInner`, `Optimization.weightedNormSq`
  (`PaperLib.Optimization.WeightedProjection.Basic`), specialized via `Matrix.diagonal` to
  `diagInner`, `diagNormSq`.
-/

@[expose] public section

open Finset Set
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2206_06900

/-! ### Diagonal inner products, weighted norms, and separable projection nonexpansiveness -/

section DiagGeometry

/-- Diagonal weighted inner product `⟨x, y⟩_w = ∑ i, w i * x i * y i` on
`EuclideanSpace ℝ (Fin d)`, defined as `Optimization.weightedInner (Matrix.diagonal w)`. -/
noncomputable abbrev diagInner {d : ℕ} (w : Fin d → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  PaperLib.Optimization.weightedInner (Matrix.diagonal w) x y

/-- Diagonal weighted squared norm `‖x‖_w² = ∑ i, w i * (x i)²` on
`EuclideanSpace ℝ (Fin d)`, defined as `Optimization.weightedNormSq (Matrix.diagonal w)`. -/
noncomputable abbrev diagNormSq {d : ℕ} (w : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  PaperLib.Optimization.weightedNormSq (Matrix.diagonal w) x

theorem diagInner_def {d : ℕ} (w : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    diagInner w x y = ∑ i : Fin d, w i * x i * y i :=
  PaperLib.Optimization.weightedInner_diagonal w x y

theorem diagNormSq_def {d : ℕ} (w : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    diagNormSq w x = ∑ i : Fin d, w i * (x i) ^ 2 :=
  PaperLib.Optimization.weightedNormSq_diagonal w x

theorem diagInner_comm {d : ℕ} (w : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    diagInner w x y = diagInner w y x :=
  PaperLib.Optimization.weightedInner_symm (Matrix.diagonal_transpose w) x y

theorem diagNormSq_nonneg {d : ℕ} {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ diagNormSq w x :=
  PaperLib.Optimization.weightedNormSq_nonneg (Matrix.posSemidef_diagonal_iff.mpr hw) x

theorem diagNormSq_add {d : ℕ} (w : Fin d → ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    diagNormSq w (u + v) = diagNormSq w u + 2 * diagInner w u v + diagNormSq w v :=
  PaperLib.Optimization.weightedNormSq_add_eq (Matrix.diagonal_transpose w) u v

theorem diagNormSq_sub {d : ℕ} (w : Fin d → ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    diagNormSq w (u - v) = diagNormSq w u - 2 * diagInner w u v + diagNormSq w v :=
  PaperLib.Optimization.weightedNormSq_sub_eq (Matrix.diagonal_transpose w) u v

theorem diagNormSq_sub_weights {d : ℕ} (w₁ w₂ : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    diagNormSq (fun i ↦ w₂ i - w₁ i) x = diagNormSq w₂ x - diagNormSq w₁ x := by
  change PaperLib.Optimization.weightedNormSq (Matrix.diagonal fun i ↦ w₂ i - w₁ i) x =
    PaperLib.Optimization.weightedNormSq (Matrix.diagonal w₂) x -
      PaperLib.Optimization.weightedNormSq (Matrix.diagonal w₁) x
  rw [← Matrix.diagonal_sub]
  exact PaperLib.Optimization.weightedNormSq_sub_matrix
    (Matrix.diagonal w₂) (Matrix.diagonal w₁) x

theorem diagInner_diagMul_cancel {d : ℕ} {w : Fin d → ℝ} (hw : ∀ i, w i ≠ 0)
    (u v : EuclideanSpace ℝ (Fin d)) :
    diagInner w (diagMul (diagInv w) u) v = ⟪u, v⟫_ℝ := by
  rw [diagInner_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [diagMul_apply, diagInv_apply, RCLike.inner_apply, conj_trivial]
  field_simp [hw i]

theorem diagInner_inv_eq_inner_diagMul {d : ℕ} (w : Fin d → ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    diagInner (diagInv w) u v = ⟪diagMul (diagInv w) v, u⟫_ℝ := by
  rw [diagInner_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [diagInv_apply, diagMul_apply, RCLike.inner_apply, conj_trivial]
  ring

theorem diagNormSq_diagMul_inv {d : ℕ} {w : Fin d → ℝ} (hw : ∀ i, w i ≠ 0)
    (u : EuclideanSpace ℝ (Fin d)) :
    diagNormSq w (diagMul (diagInv w) u) = diagNormSq (diagInv w) u := by
  simp only [diagNormSq_def, diagMul_apply, diagInv_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp [hw i]

/-- On any coordinatewise separable closed convex set `X = Optimization.productSet Ω` in
`EuclideanSpace ℝ (Fin d)`, the Euclidean metric projection is nonexpansive in every nonnegative
diagonal weighted norm `‖·‖_w` (`∀ i, 0 ≤ w i`). -/
theorem diagNormSq_metricProj_productSet_sub_le {d : ℕ} {Ω : Fin d → Set ℝ}
    (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i) (z' : EuclideanSpace ℝ (Fin d))
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ Optimization.productSet Ω) :
    diagNormSq w (Optimization.metricProj (Optimization.productSet Ω) z' - xStar) ≤
      diagNormSq w (z' - xStar) := by
  simp only [diagNormSq_def, PiLp.sub_apply]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw i)
  rw [Optimization.metricProj_productSet hne hclosed hconv]
  have hlip := (Optimization.lipschitzWith_one_metricProj (Ω i)).dist_le_mul (z' i) (xStar i)
  rw [Optimization.metricProj_eq_self (hxStar i), NNReal.coe_one, one_mul,
    Real.dist_eq, Real.dist_eq] at hlip
  exact sq_le_sq.mpr hlip

end DiagGeometry

end Papers.arxiv_2206_06900
