module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xu Xu, Chao Zheng, "A new proof for global rigidity of vertex scaling on polyhedral surfaces",
arXiv:2204.08172 (arXiv:2204.08172v1), https://arxiv.org/abs/2204.08172. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Geometry.DiscreteConformal.EuclideanTriangle
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Negative Semi-Definiteness and Null Space of the Euclidean Vertex-Scaling Angle Jacobian

This module formalizes the single-triangle Euclidean angle Jacobian analysis in Section 5 of Xu and
Zheng, *A new proof for global rigidity of vertex scaling on polyhedral surfaces*
(`arXiv:2204.08172v1`), establishing the Euclidean derivative cosine law, vertex-scaled edge-length
partial derivatives, chain-rule matrix factorization, explicit diagonal and off-diagonal entries,
symmetry, equilateral basepoint evaluation and spectrum, negative semi-definiteness, and exact
constant-vector null space of $\Lambda^E_{ijk} = [\partial \alpha_r / \partial u_s]_{3 \times 3}$
under $l_k = \widetilde{l}_k e^{(u_{k+1} + u_{k+2}) / 2}$.

## Main declarations

- `Papers.arxiv_2204_08172.euclidLengthCosAngle`,
  `Papers.arxiv_2204_08172.euclidLengthAngle`,
  `Papers.arxiv_2204_08172.euclidLengthArea`, `Papers.arxiv_2204_08172.euclidLengthArea_pos`,
  `Papers.arxiv_2204_08172.euclidLengthArea_eq_half_mul_mul_sin`,
  `Papers.arxiv_2204_08172.euclidLengthAngle_sum_eq_pi`: Euclidean interior angle cosines,
  interior angles, Heron area $S(l)$, sine-area identity, and angle-sum identity
  $\sum_i \alpha_i = \pi$.
- `Papers.arxiv_2204_08172.euclidLengthJacobian`,
  `Papers.arxiv_2204_08172.hasFDerivAt_euclidLengthAngle`,
  `Papers.arxiv_2204_08172.fderiv_euclidLengthAngle_self`,
  `Papers.arxiv_2204_08172.fderiv_euclidLengthAngle_of_ne`: Euclidean derivative cosine law
  $\partial \alpha_i / \partial l_i = l_i / (2 S)$ and
  $\partial \alpha_i / \partial l_j = -l_i \cos \alpha_k / (2 S)$ (`j ≠ i`, `k = -(i + j)`).
- `Papers.arxiv_2204_08172.euclidScalingEdgeLenOf`,
  `Papers.arxiv_2204_08172.euclidEdgeLenJacobian`,
  `Papers.arxiv_2204_08172.hasFDerivAt_euclidScalingEdgeLenOf`,
  `Papers.arxiv_2204_08172.fderiv_euclidScalingEdgeLenOf_self`,
  `Papers.arxiv_2204_08172.fderiv_euclidScalingEdgeLenOf_of_ne`: vertex-scaled Euclidean edge
  lengths and partial derivatives $\partial l_i / \partial u_i = 0$,
  $\partial l_i / \partial u_j = l_i / 2$.
- `Papers.arxiv_2204_08172.euclidScalingJacobian`,
  `Papers.arxiv_2204_08172.euclidScalingJacobian_apply_eq_fderiv_euclidAngle`,
  `Papers.arxiv_2204_08172.euclidScalingJacobian_eq_neg_euclidTriJacobian`,
  `Papers.arxiv_2204_08172.euclidScalingJacobian_eq_mul`,
  `Papers.arxiv_2204_08172.euclidScalingJacobian_offDiag`,
  `Papers.arxiv_2204_08172.euclidScalingJacobian_diag`,
  `Papers.arxiv_2204_08172.euclidScalingJacobian_isSymm`: angle Jacobian $\Lambda^E_{ijk}$,
  bridges to `DiscreteConformal.euclidAngle` and `-DiscreteConformal.euclidTriJacobian`, chain rule
  $\Lambda^E = J_\alpha^E J_l^E$, explicit entry formulas, and symmetry.
- `Papers.arxiv_2204_08172.isEuclidTriAdmissible_equilateral_one_zero`,
  `Papers.arxiv_2204_08172.euclidScalingJacobian_equilateral_one_zero`,
  `Papers.arxiv_2204_08172.euclidScalingJacobian_equilateral_one_zero_quadForm`,
  `Papers.arxiv_2204_08172.card_euclidScalingJacobian_equilateral_one_zero_eigenvalues_neg`:
  evaluation, quadratic form, and eigenvalue multiplicities at $p = ((1, 1, 1), (0, 0, 0))$.
- `Papers.arxiv_2204_08172.neg_euclidScalingJacobian_posSemidef`,
  `Papers.arxiv_2204_08172.euclidScalingJacobian_quadForm_nonpos`,
  `Papers.arxiv_2204_08172.euclidScalingJacobian_quadForm_neg_of_not_const`,
  `Papers.arxiv_2204_08172.euclidScalingJacobian_quadForm_eq_zero_iff`,
  `Papers.arxiv_2204_08172.euclidScalingJacobian_mulVec_const`,
  `Papers.arxiv_2204_08172.euclidScalingJacobian_mulVec_eq_zero_iff`,
  `Papers.arxiv_2204_08172.ker_toLin'_euclidScalingJacobian`,
  `Papers.arxiv_2204_08172.euclidScalingJacobian_eigenvalues_nonpos`,
  `Papers.arxiv_2204_08172.euclidScalingJacobian_quadForm_neg_of_sum_eq_zero`: negative
  semi-definiteness, exact null space $\{(t, t, t) \mid t \in \mathbb{R}\}$, eigenvalue
  nonpositivity, and strict negativity on `{v | ∑ i, v i = 0}`.

## Source correspondence

Corresponds to `main.tex`, lines 651–686:
- Theorem  (`main.tex:651-653`):
  `euclidScalingJacobian_isSymm`, `neg_euclidScalingJacobian_posSemidef`,
  `euclidScalingJacobian_quadForm_nonpos`, `euclidScalingJacobian_quadForm_neg_of_not_const`,
  `euclidScalingJacobian_quadForm_eq_zero_iff`, `euclidScalingJacobian_mulVec_const`,
  `euclidScalingJacobian_mulVec_eq_zero_iff`, `ker_toLin'_euclidScalingJacobian`,
  `euclidScalingJacobian_eigenvalues_nonpos`, `euclidScalingJacobian_quadForm_neg_of_sum_eq_zero`,
  `existsUnique_euclidScalingJacobian_eigenvalues_eq_zero`,
  `card_euclidScalingJacobian_eigenvalues_neg`.
- Closing Remark (`main.tex:655-686`): `fderiv_euclidLengthAngle_self`,
  `fderiv_euclidLengthAngle_of_ne`, `fderiv_euclidScalingEdgeLenOf_self`,
  `fderiv_euclidScalingEdgeLenOf_of_ne`, `euclidScalingJacobian_eq_mul`,
  `euclidScalingJacobian_offDiag`, `euclidScalingJacobian_diag`,
  `isEuclidTriAdmissible_equilateral_one_zero`, `euclidScalingJacobian_equilateral_one_zero`,
  `euclidScalingJacobian_equilateral_one_zero_quadForm`,
  `neg_euclidScalingJacobian_equilateral_one_zero_posSemidef`,
  `euclidScalingJacobian_equilateral_one_zero_mulVec_of_sum_eq_zero`,
  `card_euclidScalingJacobian_equilateral_one_zero_eigenvalues_neg`,
  `card_euclidScalingJacobian_equilateral_one_zero_eigenvalues_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_08172

open DiscreteConformal Set
open scoped Matrix

private lemma fin3_add_one_ne_self (i : Fin 3) : i + 1 ≠ i := by fin_cases i <;> decide
private lemma fin3_add_two_ne_self (i : Fin 3) : i + 2 ≠ i := by fin_cases i <;> decide
private lemma fin3_add_one_ne_add_two (i : Fin 3) : i + 1 ≠ i + 2 := by fin_cases i <;> decide
private lemma fin3_add_one_add_one (k : Fin 3) : k + 1 + 1 = k + 2 := by fin_cases k <;> rfl
private lemma fin3_add_one_add_two (k : Fin 3) : k + 1 + 2 = k := by fin_cases k <;> rfl
private lemma fin3_add_two_add_one (k : Fin 3) : k + 2 + 1 = k := by fin_cases k <;> rfl
private lemma fin3_add_two_add_two (k : Fin 3) : k + 2 + 2 = k + 1 := by fin_cases k <;> rfl

private lemma fin3_sum_cyclic (f : Fin 3 → ℝ) (i : Fin 3) :
    ∑ m : Fin 3, f m = f i + f (i + 1) + f (i + 2) := by
  rw [Fin.sum_univ_three]; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
      show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] <;> ring

private lemma perm_fin3_pair (σ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    (σ (k + 1) = σ k + 1 ∧ σ (k + 2) = σ k + 2) ∨
      (σ (k + 1) = σ k + 2 ∧ σ (k + 2) = σ k + 1) := by
  have h1 := σ.injective.ne (fin3_add_one_ne_self k)
  have h2 := σ.injective.ne (fin3_add_two_ne_self k)
  have h12 := σ.injective.ne (fin3_add_one_ne_add_two k)
  revert h1 h2 h12; generalize σ k = a, σ (k + 1) = b, σ (k + 2) = c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-! ### 1. Euclidean Angles and Area in Edge Lengths, and the Derivative Cosine Law -/

/-- Cosine $(l_{i+1}^2 + l_{i+2}^2 - l_i^2) / (2 l_{i+1} l_{i+2})$ of the interior angle opposite
edge `l i` of a Euclidean triangle with edge lengths `l : Fin 3 → ℝ`. -/
noncomputable def euclidLengthCosAngle (l : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (l (i + 1) ^ 2 + l (i + 2) ^ 2 - l i ^ 2) / (2 * l (i + 1) * l (i + 2))
lemma euclidLengthCosAngle_def (l : Fin 3 → ℝ) (i : Fin 3) :
    euclidLengthCosAngle l i =
      (l (i + 1) ^ 2 + l (i + 2) ^ 2 - l i ^ 2) / (2 * l (i + 1) * l (i + 2)) := rfl
@[simp, grind =] lemma euclidLengthCosAngle_perm (σ : Equiv.Perm (Fin 3)) (l : Fin 3 → ℝ)
    (i : Fin 3) : euclidLengthCosAngle (l ∘ σ) i = euclidLengthCosAngle l (σ i) := by
  simp only [euclidLengthCosAngle_def, Function.comp_apply]
  rcases perm_fin3_pair σ i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]; ring
lemma euclidLengthCosAngle_euclidEdgeLen {ε η u : Fin 3 → ℝ}
    (hs : ∀ k, 0 ≤ euclidEdgeLenSq ε η u k) (i : Fin 3) :
    euclidLengthCosAngle (euclidEdgeLen ε η u) i = euclidCosAngle ε η u i := by
  rw [euclidLengthCosAngle_def, sq_euclidEdgeLen (hs (i + 1)), sq_euclidEdgeLen (hs (i + 2)),
    sq_euclidEdgeLen (hs i)]; rfl

/-- Interior angle $\alpha_i = \arccos(\mathrm{euclidLengthCosAngle}(l, i)) \in [0, \pi]$ opposite
edge `l i` of a Euclidean triangle with edge lengths `l : Fin 3 → ℝ`. -/
noncomputable def euclidLengthAngle (l : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  Real.arccos (euclidLengthCosAngle l i)
lemma euclidLengthAngle_def (l : Fin 3 → ℝ) (i : Fin 3) :
    euclidLengthAngle l i = Real.arccos (euclidLengthCosAngle l i) := rfl
@[simp, grind =] lemma euclidLengthAngle_perm (σ : Equiv.Perm (Fin 3)) (l : Fin 3 → ℝ)
    (i : Fin 3) : euclidLengthAngle (l ∘ σ) i = euclidLengthAngle l (σ i) := by
  rw [euclidLengthAngle_def, euclidLengthAngle_def, euclidLengthCosAngle_perm]
lemma euclidLengthAngle_euclidEdgeLen {ε η u : Fin 3 → ℝ}
    (hs : ∀ k, 0 ≤ euclidEdgeLenSq ε η u k) (i : Fin 3) :
    euclidLengthAngle (euclidEdgeLen ε η u) i = euclidAngle ε η u i := by
  rw [euclidLengthAngle_def, euclidAngle_def, euclidLengthCosAngle_euclidEdgeLen hs]

/-- Euclidean Heron area
$S(l) = \frac{1}{4}\sqrt{(l_0 + l_1 + l_2)(l_0 + l_1 - l_2)(l_0 - l_1 + l_2)(-l_0 + l_1 + l_2)}$. -/
noncomputable def euclidLengthArea (l : Fin 3 → ℝ) : ℝ :=
  Real.sqrt ((l 0 + l 1 + l 2) * (l 0 + l 1 - l 2) * (l 0 - l 1 + l 2) * (-l 0 + l 1 + l 2)) / 4
lemma euclidLengthArea_def (l : Fin 3 → ℝ) :
    euclidLengthArea l =
      Real.sqrt ((l 0 + l 1 + l 2) * (l 0 + l 1 - l 2) * (l 0 - l 1 + l 2) * (-l 0 + l 1 + l 2)) /
        4 := rfl
@[simp, grind =] lemma euclidLengthArea_perm (σ : Equiv.Perm (Fin 3)) (l : Fin 3 → ℝ) :
    euclidLengthArea (l ∘ σ) = euclidLengthArea l := by
  simp only [euclidLengthArea_def, Function.comp_apply]; congr 2
  have h01 := σ.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have h02 := σ.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  have h12 := σ.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  revert h01 h02 h12; generalize σ 0 = a, σ 1 = b, σ 2 = d
  fin_cases a <;> fin_cases b <;> fin_cases d <;> intros <;>
    (try contradiction) <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring
lemma euclidLengthArea_euclidEdgeLen {ε η u : Fin 3 → ℝ}
    (hs : ∀ k, 0 ≤ euclidEdgeLenSq ε η u k) :
    euclidLengthArea (euclidEdgeLen ε η u) = Real.sqrt (euclidHeronSq ε η u) / 2 := by
  have hmul : (euclidEdgeLen ε η u 0 + euclidEdgeLen ε η u 1 + euclidEdgeLen ε η u 2) *
      (euclidEdgeLen ε η u 0 + euclidEdgeLen ε η u 1 - euclidEdgeLen ε η u 2) *
      (euclidEdgeLen ε η u 0 - euclidEdgeLen ε η u 1 + euclidEdgeLen ε η u 2) *
      (-euclidEdgeLen ε η u 0 + euclidEdgeLen ε η u 1 + euclidEdgeLen ε η u 2) =
      4 * euclidHeronSq ε η u := by rw [euclidHeronSq_eq_mul hs]; ring
  rw [euclidLengthArea_def, hmul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; ring

private lemma edge_pos_of_strictTriangleIneq {l : Fin 3 → ℝ}
    (htri : ∀ k, l k < l (k + 1) + l (k + 2)) (k : Fin 3) : 0 < l k := by
  have h0 : l 0 < l 1 + l 2 := htri 0; have h1 : l 1 < l 2 + l 0 := htri 1
  have h2 : l 2 < l 0 + l 1 := htri 2; fin_cases k <;> dsimp <;> linarith

private lemma heronProd_pos_of_strictTriangleIneq {l : Fin 3 → ℝ}
    (htri : ∀ k, l k < l (k + 1) + l (k + 2)) :
    0 < (l 0 + l 1 + l 2) * (l 0 + l 1 - l 2) * (l 0 - l 1 + l 2) * (-l 0 + l 1 + l 2) := by
  have hl0 := edge_pos_of_strictTriangleIneq htri 0
  have h0 : l 0 < l 1 + l 2 := htri 0; have h1 : l 1 < l 2 + l 0 := htri 1
  have h2 : l 2 < l 0 + l 1 := htri 2
  exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)

private lemma isEuclidTriAdmissible_of_strictTriangleIneq {l : Fin 3 → ℝ}
    (htri : ∀ k, l k < l (k + 1) + l (k + 2)) :
    IsEuclidTriAdmissible (fun _ ↦ 0) (fun k ↦ l k ^ 2 / 2) (fun _ ↦ 0) := by
  have hsq : ∀ k, euclidEdgeLenSq (fun _ ↦ 0) (fun m ↦ l m ^ 2 / 2) (fun _ ↦ 0) k = l k ^ 2 := by
    intro k; rw [euclidEdgeLenSq_def]; simp; ring
  have hl_eq : euclidEdgeLen (fun _ ↦ 0) (fun m ↦ l m ^ 2 / 2) (fun _ ↦ 0) = l := by
    ext k; rw [euclidEdgeLen_def, hsq k, Real.sqrt_sq (edge_pos_of_strictTriangleIneq htri k).le]
  rw [isEuclidTriAdmissible_iff]
  exact ⟨fun k ↦ by rw [hsq k]; exact sq_pos_of_pos (edge_pos_of_strictTriangleIneq htri k),
    fun k ↦ by simpa [hl_eq] using htri k⟩

/-- Under the strict triangle inequalities, `euclidLengthArea` is strictly positive. -/
theorem euclidLengthArea_pos {l : Fin 3 → ℝ}
    (htri : ∀ k, l k < l (k + 1) + l (k + 2)) : 0 < euclidLengthArea l :=
  div_pos (Real.sqrt_pos.mpr (heronProd_pos_of_strictTriangleIneq htri)) (by norm_num)

private lemma one_sub_euclidLengthCosAngle_sq {l : Fin 3 → ℝ}
    (htri : ∀ k, l k < l (k + 1) + l (k + 2)) (i : Fin 3) :
    1 - euclidLengthCosAngle l i ^ 2 =
      4 * euclidLengthArea l ^ 2 / (l (i + 1) * l (i + 2)) ^ 2 := by
  have hl1 := (edge_pos_of_strictTriangleIneq htri (i + 1)).ne'
  have hl2 := (edge_pos_of_strictTriangleIneq htri (i + 2)).ne'
  have hsq : 16 * euclidLengthArea l ^ 2 =
      (l 0 + l 1 + l 2) * (l 0 + l 1 - l 2) * (l 0 - l 1 + l 2) * (-l 0 + l 1 + l 2) := by
    rw [euclidLengthArea_def, div_pow, Real.sq_sqrt (heronProd_pos_of_strictTriangleIneq htri).le]
    ring
  have hden := pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (two_ne_zero' ℝ) hl1) hl2)
  rw [euclidLengthCosAngle_def, div_pow, one_sub_div hden,
    show 4 * euclidLengthArea l ^ 2 / (l (i + 1) * l (i + 2)) ^ 2 =
      16 * euclidLengthArea l ^ 2 / (2 * l (i + 1) * l (i + 2)) ^ 2 by field_simp; ring, hsq]
  congr 1; fin_cases i <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
      show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]; ring)

lemma abs_euclidLengthCosAngle_lt_one {l : Fin 3 → ℝ}
    (htri : ∀ k, l k < l (k + 1) + l (k + 2)) (i : Fin 3) : |euclidLengthCosAngle l i| < 1 := by
  rw [← sq_lt_one_iff_abs_lt_one]
  have hS := euclidLengthArea_pos htri; have hl1 := edge_pos_of_strictTriangleIneq htri (i + 1)
  have hl2 := edge_pos_of_strictTriangleIneq htri (i + 2)
  have hp : 0 < 1 - euclidLengthCosAngle l i ^ 2 := by
    rw [one_sub_euclidLengthCosAngle_sq htri i]; positivity
  linarith

/-- Every interior angle of a nondegenerate Euclidean triangle is strictly positive. -/
theorem euclidLengthAngle_pos {l : Fin 3 → ℝ}
    (htri : ∀ k, l k < l (k + 1) + l (k + 2)) (i : Fin 3) : 0 < euclidLengthAngle l i :=
  Real.arccos_pos.mpr (abs_lt.mp (abs_euclidLengthCosAngle_lt_one htri i)).2
/-- Every interior angle of a nondegenerate Euclidean triangle is strictly less than $\pi$. -/
theorem euclidLengthAngle_lt_pi {l : Fin 3 → ℝ}
    (htri : ∀ k, l k < l (k + 1) + l (k + 2)) (i : Fin 3) : euclidLengthAngle l i < Real.pi :=
  Real.arccos_lt_pi.mpr (abs_lt.mp (abs_euclidLengthCosAngle_lt_one htri i)).1
lemma cos_euclidLengthAngle {l : Fin 3 → ℝ}
    (htri : ∀ k, l k < l (k + 1) + l (k + 2)) (i : Fin 3) :
    Real.cos (euclidLengthAngle l i) = euclidLengthCosAngle l i := by
  have habs := abs_lt.mp (abs_euclidLengthCosAngle_lt_one htri i)
  exact Real.cos_arccos habs.1.le habs.2.le
lemma sin_euclidLengthAngle {l : Fin 3 → ℝ}
    (htri : ∀ k, l k < l (k + 1) + l (k + 2)) (i : Fin 3) :
    Real.sin (euclidLengthAngle l i) = 2 * euclidLengthArea l / (l (i + 1) * l (i + 2)) := by
  have hS := euclidLengthArea_pos htri; have hl1 := edge_pos_of_strictTriangleIneq htri (i + 1)
  have hl2 := edge_pos_of_strictTriangleIneq htri (i + 2)
  rw [euclidLengthAngle_def, Real.sin_arccos, one_sub_euclidLengthCosAngle_sq htri i,
    show 4 * euclidLengthArea l ^ 2 = (2 * euclidLengthArea l) ^ 2 by ring,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_sq (mul_pos hl1 hl2).le]

/-- Euclidean sine-area formula $S(l) = \frac{1}{2} l_{i+1} l_{i+2} \sin \alpha_i$ on any
nondegenerate Euclidean triangle. -/
theorem euclidLengthArea_eq_half_mul_mul_sin {l : Fin 3 → ℝ}
    (htri : ∀ k, l k < l (k + 1) + l (k + 2)) (i : Fin 3) :
    euclidLengthArea l =
      (1 / 2 : ℝ) * l (i + 1) * l (i + 2) * Real.sin (euclidLengthAngle l i) := by
  have hl1 := (edge_pos_of_strictTriangleIneq htri (i + 1)).ne'
  have hl2 := (edge_pos_of_strictTriangleIneq htri (i + 2)).ne'
  rw [sin_euclidLengthAngle htri i]; field_simp
/-- Euclidean sine-area formula $S(l) = \frac{1}{2} l_j l_k \sin \alpha_{-(j + k)}$ for `j ≠ k`. -/
theorem euclidLengthArea_eq_half_mul_mul_sin_of_ne {l : Fin 3 → ℝ}
    (htri : ∀ m, l m < l (m + 1) + l (m + 2)) {j k : Fin 3} (hjk : j ≠ k) :
    euclidLengthArea l =
      (1 / 2 : ℝ) * l j * l k * Real.sin (euclidLengthAngle l (-(j + k))) := by
  rw [euclidLengthArea_eq_half_mul_mul_sin htri (-(j + k))]
  have hcases : (-(j + k) + 1 = j ∧ -(j + k) + 2 = k) ∨
      (-(j + k) + 1 = k ∧ -(j + k) + 2 = j) := by revert hjk; fin_cases j <;> fin_cases k <;> decide
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]; ring

/-- Angle-sum identity $\alpha_0 + \alpha_1 + \alpha_2 = \pi$ under strict triangle inequalities. -/
theorem euclidLengthAngle_sum_eq_pi {l : Fin 3 → ℝ}
    (htri : ∀ k, l k < l (k + 1) + l (k + 2)) : ∑ i : Fin 3, euclidLengthAngle l i = Real.pi := by
  have hadm := isEuclidTriAdmissible_of_strictTriangleIneq htri
  have hsq := fun k ↦ (hadm.edgeLenSq_pos k).le
  have hl_eq : euclidEdgeLen (fun _ ↦ 0) (fun m ↦ l m ^ 2 / 2) (fun _ ↦ 0) = l := by
    ext k
    have hsqk : euclidEdgeLenSq (fun _ ↦ 0) (fun m ↦ l m ^ 2 / 2) (fun _ ↦ 0) k = l k ^ 2 := by
      rw [euclidEdgeLenSq_def]; simp; ring
    rw [euclidEdgeLen_def, hsqk, Real.sqrt_sq (edge_pos_of_strictTriangleIneq htri k).le]
  rw [← euclidAngleSum_eq_pi hadm]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← euclidLengthAngle_euclidEdgeLen hsq, hl_eq]

/-- Jacobian matrix $J_\alpha^E(l) = [\partial \alpha_i / \partial l_j]_{3 \times 3}$ of the
Euclidean interior angles with respect to edge lengths `l : Fin 3 → ℝ`. -/
noncomputable def euclidLengthJacobian (l : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun x ↦ euclidLengthAngle x i) l (Pi.single j 1)
lemma euclidLengthJacobian_def (l : Fin 3 → ℝ) :
    euclidLengthJacobian l =
      Matrix.of fun i j ↦ fderiv ℝ (fun x ↦ euclidLengthAngle x i) l (Pi.single j 1) := rfl
lemma euclidLengthJacobian_apply (l : Fin 3 → ℝ) (i j : Fin 3) :
    euclidLengthJacobian l i j = fderiv ℝ (fun x ↦ euclidLengthAngle x i) l (Pi.single j 1) := rfl

private lemma hasFDerivAt_euclidLengthAngle_zero {l : Fin 3 → ℝ}
    (htri : ∀ k, l k < l (k + 1) + l (k + 2)) :
    let S := euclidLengthArea l
    let proj := fun a : Fin 3 ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) a
    HasFDerivAt (fun x ↦ euclidLengthAngle x 0)
      ((l 0 / (2 * S)) • proj 0 +
        (-(l 0 * Real.cos (euclidLengthAngle l 2)) / (2 * S)) • proj 1 +
        (-(l 0 * Real.cos (euclidLengthAngle l 1)) / (2 * S)) • proj 2) l := by
  intro S proj
  have hl0 := edge_pos_of_strictTriangleIneq htri 0
  have hl1 := edge_pos_of_strictTriangleIneq htri 1
  have hl2 := edge_pos_of_strictTriangleIneq htri 2
  have hS := euclidLengthArea_pos htri
  have hd_sq : ∀ a : Fin 3, HasFDerivAt (fun x : Fin 3 → ℝ ↦ x a ^ 2) ((2 * l a) • proj a) l :=
    fun a ↦ (((proj a).hasFDerivAt.fun_mul (proj a).hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ sq (x a))).congr_fderiv (by ext h; simp [proj]; ring)
  have hd_den : HasFDerivAt (fun x : Fin 3 → ℝ ↦ 2 * x 1 * x 2)
      ((2 * l 2) • proj 1 + (2 * l 1) • proj 2) l :=
    (((proj 1).hasFDerivAt.const_mul 2).fun_mul (proj 2).hasFDerivAt).congr_fderiv
      (by ext h; simp [proj]; ring)
  have hd_cos := ((((hd_sq 1).fun_add (hd_sq 2)).fun_sub (hd_sq 0)).fun_mul
    ((hasDerivAt_inv (by positivity : 2 * l 1 * l 2 ≠ 0)).comp_hasFDerivAt l
      hd_den)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ show euclidLengthCosAngle x 0 = _ by
      simp only [euclidLengthCosAngle_def, show (0 : Fin 3) + 1 = 1 from rfl,
        show (0 : Fin 3) + 2 = 2 from rfl, Function.comp_apply, div_eq_mul_inv])
  have habs := abs_lt.mp (abs_euclidLengthCosAngle_lt_one htri 0)
  have harccos := (Real.hasDerivAt_arccos habs.1.ne' habs.2.ne).comp_hasFDerivAt l hd_cos
  change HasFDerivAt (fun x ↦ euclidLengthAngle x 0) _ l at harccos
  refine harccos.congr_fderiv ?_; ext h
  have hsin0 : Real.sqrt (1 - euclidLengthCosAngle l 0 ^ 2) = 2 * S / (l 1 * l 2) := by
    rw [← Real.sin_arccos, ← euclidLengthAngle_def, sin_euclidLengthAngle htri 0,
      show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl]
  rw [hsin0, cos_euclidLengthAngle htri 1, cos_euclidLengthAngle htri 2,
    euclidLengthCosAngle_def, euclidLengthCosAngle_def]
  simp only [proj, add_apply, smul_apply, sub_apply, ContinuousLinearMap.proj_apply,
    Function.comp_apply, smul_eq_mul,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  have hl0_ne := hl0.ne'; have hl1_ne := hl1.ne'; have hl2_ne := hl2.ne'; have hS_ne := hS.ne'
  field_simp; ring

/-- Fréchet differentiability and Euclidean derivative cosine law for `l ↦ euclidLengthAngle l i`
under strict triangle inequalities. -/
theorem hasFDerivAt_euclidLengthAngle {l : Fin 3 → ℝ}
    (htri : ∀ k, l k < l (k + 1) + l (k + 2)) (i : Fin 3) :
    let S := euclidLengthArea l
    let proj := fun a : Fin 3 ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) a
    HasFDerivAt (fun x ↦ euclidLengthAngle x i)
      ((l i / (2 * S)) • proj i +
        (-(l i * Real.cos (euclidLengthAngle l (i + 2))) / (2 * S)) • proj (i + 1) +
        (-(l i * Real.cos (euclidLengthAngle l (i + 1))) / (2 * S)) • proj (i + 2)) l := by
  intro S proj
  let σ : Equiv.Perm (Fin 3) := match i with
    | 0 => 1 | 1 => Equiv.swap 0 2 * Equiv.swap 0 1 | 2 => Equiv.swap 0 1 * Equiv.swap 0 2
  have htriσ : ∀ k, (l ∘ σ) k < (l ∘ σ) (k + 1) + (l ∘ σ) (k + 2) := fun k ↦ by
    simp only [Function.comp_apply]
    rcases perm_fin3_pair σ k with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact htri (σ k)
    · rw [h1, h2, add_comm]; exact htri (σ k)
  let Lσ : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi fun a ↦ proj (σ a)
  have hcomp := (hasFDerivAt_euclidLengthAngle_zero htriσ).comp l Lσ.hasFDerivAt
  have hσ0 : σ 0 = i := by fin_cases i <;> decide
  have hσ1 : σ 1 = i + 1 := by fin_cases i <;> decide
  have hσ2 : σ 2 = i + 2 := by fin_cases i <;> decide
  have hfun : ((fun x ↦ euclidLengthAngle x 0) ∘ Lσ) = (fun x ↦ euclidLengthAngle x i) := by
    ext x; change euclidLengthAngle (x ∘ σ) 0 = _; rw [euclidLengthAngle_perm, hσ0]
  rw [hfun] at hcomp; refine hcomp.congr_fderiv ?_; ext h
  simp only [S, Lσ, proj, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, Function.comp_apply,
    euclidLengthArea_perm, euclidLengthAngle_perm, hσ0, hσ1, hσ2, smul_eq_mul]

/-- Euclidean derivative cosine law (diagonal): $\frac{\partial \alpha_i}{\partial l_i} =
\frac{l_i}{2 S}$. -/
theorem fderiv_euclidLengthAngle_self {l : Fin 3 → ℝ}
    (htri : ∀ k, l k < l (k + 1) + l (k + 2)) (i : Fin 3) :
    fderiv ℝ (fun x ↦ euclidLengthAngle x i) l (Pi.single i 1) =
      l i / (2 * euclidLengthArea l) := by
  rw [(hasFDerivAt_euclidLengthAngle htri i).fderiv]; simp

/-- Euclidean derivative cosine law (off-diagonal): for `j ≠ i` with `k = -(i + j)`,
$\frac{\partial \alpha_i}{\partial l_j} = -\frac{l_i \cos \alpha_k}{2 S}$. -/
theorem fderiv_euclidLengthAngle_of_ne {l : Fin 3 → ℝ}
    (htri : ∀ m, l m < l (m + 1) + l (m + 2)) {i j : Fin 3} (hij : j ≠ i) :
    fderiv ℝ (fun x ↦ euclidLengthAngle x i) l (Pi.single j 1) =
      -(l i * Real.cos (euclidLengthAngle l (-(i + j)))) / (2 * euclidLengthArea l) := by
  rw [(hasFDerivAt_euclidLengthAngle htri i).fderiv]
  have hcases : (j = i + 1 ∧ -(i + j) = i + 2) ∨ (j = i + 2 ∧ -(i + j) = i + 1) := by
    revert hij; fin_cases i <;> fin_cases j <;> decide
  rcases hcases with ⟨rfl, ho⟩ | ⟨rfl, ho⟩ <;> rw [ho] <;> simp

private lemma hasDerivAt_update_coord (x : Fin 3 → ℝ) (j : Fin 3) :
    HasDerivAt (Function.update x j) (Pi.single j 1) (x j) := by
  have hfun : Function.update x j = fun t ↦ x + (t - x j) • Pi.single j (1 : ℝ) := by
    ext t a; by_cases ha : a = j
    · subst ha; simp
    · simp [Function.update_of_ne ha, Pi.single_eq_of_ne ha]
  rw [hfun]; simpa using (((hasDerivAt_id (x j)).sub_const (x j)).smul_const
    (Pi.single j (1 : ℝ))).const_add x

/-- Coordinate 1D derivative form of $\frac{\partial \alpha_i}{\partial l_i} = \frac{l_i}{2 S}$. -/
theorem hasDerivAt_euclidLengthAngle_self {l : Fin 3 → ℝ}
    (htri : ∀ k, l k < l (k + 1) + l (k + 2)) (i : Fin 3) :
    HasDerivAt (fun t ↦ euclidLengthAngle (Function.update l i t) i)
      (l i / (2 * euclidLengthArea l)) (l i) := by
  have hf := hasFDerivAt_euclidLengthAngle htri i
  refine (HasFDerivAt.comp_hasDerivAt (f := Function.update l i) (l i)
    (by simpa only [Function.update_eq_self] using hf) (hasDerivAt_update_coord l i)).congr_deriv ?_
  rw [← hf.fderiv, fderiv_euclidLengthAngle_self htri i]

/-- Coordinate 1D derivative form of $\frac{\partial \alpha_i}{\partial l_j} =
-\frac{l_i \cos \alpha_k}{2 S}$ (`j ≠ i`, `k = -(i + j)`). -/
theorem hasDerivAt_euclidLengthAngle_of_ne {l : Fin 3 → ℝ}
    (htri : ∀ m, l m < l (m + 1) + l (m + 2)) {i j : Fin 3} (hij : j ≠ i) :
    HasDerivAt (fun t ↦ euclidLengthAngle (Function.update l j t) i)
      (-(l i * Real.cos (euclidLengthAngle l (-(i + j)))) / (2 * euclidLengthArea l)) (l j) := by
  have hf := hasFDerivAt_euclidLengthAngle htri i
  refine (HasFDerivAt.comp_hasDerivAt (f := Function.update l j) (l j)
    (by simpa only [Function.update_eq_self] using hf) (hasDerivAt_update_coord l j)).congr_deriv ?_
  rw [← hf.fderiv, fderiv_euclidLengthAngle_of_ne htri hij]

lemma euclidLengthJacobian_diag {l : Fin 3 → ℝ}
    (htri : ∀ k, l k < l (k + 1) + l (k + 2)) (i : Fin 3) :
    euclidLengthJacobian l i i = l i / (2 * euclidLengthArea l) := by
  rw [euclidLengthJacobian_apply, fderiv_euclidLengthAngle_self htri i]
lemma euclidLengthJacobian_offDiag {l : Fin 3 → ℝ}
    (htri : ∀ m, l m < l (m + 1) + l (m + 2)) {i j : Fin 3} (hij : i ≠ j) :
    euclidLengthJacobian l i j =
      -(l i * Real.cos (euclidLengthAngle l (-(i + j)))) / (2 * euclidLengthArea l) := by
  rw [euclidLengthJacobian_apply, fderiv_euclidLengthAngle_of_ne htri hij.symm]

/-! ### 2. Vertex-Scaled Euclidean Edge Lengths and Partial Derivatives -/

/-- Euclidean vertex-scaled edge length $l_k(u) = \widetilde{l}_k e^{(u_{k+1} + u_{k+2}) / 2}$
opposite vertex `k : Fin 3`. -/
noncomputable def euclidScalingEdgeLenOf (ltilde u : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  ltilde k * Real.exp ((u (k + 1) + u (k + 2)) / 2)
lemma euclidScalingEdgeLenOf_def (ltilde u : Fin 3 → ℝ) (k : Fin 3) :
    euclidScalingEdgeLenOf ltilde u k =
      ltilde k * Real.exp ((u (k + 1) + u (k + 2)) / 2) := rfl
@[simp, grind =] lemma euclidScalingEdgeLenOf_zero (ltilde : Fin 3 → ℝ) (k : Fin 3) :
    euclidScalingEdgeLenOf ltilde (fun _ ↦ 0) k = ltilde k := by simp [euclidScalingEdgeLenOf_def]
@[simp, grind =] lemma euclidScalingEdgeLenOf_perm (σ : Equiv.Perm (Fin 3)) (ltilde u : Fin 3 → ℝ)
    (k : Fin 3) :
    euclidScalingEdgeLenOf (ltilde ∘ σ) (u ∘ σ) k = euclidScalingEdgeLenOf ltilde u (σ k) := by
  simp only [euclidScalingEdgeLenOf_def, Function.comp_apply]
  rcases perm_fin3_pair σ k with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, add_comm]
lemma euclidScalingEdgeLenOf_add_const (ltilde u : Fin 3 → ℝ) (c : ℝ) (k : Fin 3) :
    euclidScalingEdgeLenOf ltilde (fun i ↦ u i + c) k =
      Real.exp c * euclidScalingEdgeLenOf ltilde u k := by
  rw [euclidScalingEdgeLenOf_def, euclidScalingEdgeLenOf_def,
    show (u (k + 1) + c + (u (k + 2) + c)) / 2 = (u (k + 1) + u (k + 2)) / 2 + c by ring,
    Real.exp_add]; ring
lemma euclidScalingEdgeLenOf_pos {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) (u : Fin 3 → ℝ)
    (k : Fin 3) : 0 < euclidScalingEdgeLenOf ltilde u k := mul_pos (hl k) (Real.exp_pos _)
lemma sq_euclidScalingEdgeLenOf (ltilde u : Fin 3 → ℝ) (k : Fin 3) :
    euclidScalingEdgeLenOf ltilde u k ^ 2 =
      euclidEdgeLenSq (fun _ ↦ 0) (fun m ↦ ltilde m ^ 2 / 2) u k := by
  rw [euclidScalingEdgeLenOf_def, mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat,
    show 2 * ((u (k + 1) + u (k + 2)) / 2) = u (k + 1) + u (k + 2) by ring,
    euclidEdgeLenSq_def]; ring

/-- For nonnegative `ltilde`, `euclidScalingEdgeLenOf ltilde u` agrees with
`euclidEdgeLen (fun _ ↦ 0) (ltilde ^ 2 / 2) u`. -/
lemma euclidScalingEdgeLenOf_eq_euclidEdgeLen {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 ≤ ltilde k)
    (u : Fin 3 → ℝ) (k : Fin 3) :
    euclidScalingEdgeLenOf ltilde u k =
      euclidEdgeLen (fun _ ↦ 0) (fun m ↦ ltilde m ^ 2 / 2) u k := by
  have hnn : 0 ≤ euclidScalingEdgeLenOf ltilde u k := mul_nonneg (hl k) (Real.exp_pos _).le
  rw [euclidEdgeLen_def, ← sq_euclidScalingEdgeLenOf, Real.sqrt_sq hnn]

private lemma euclidTriStructCond_of_pos_ltilde {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) :
    EuclidTriStructCond (fun _ ↦ 0) (fun k ↦ ltilde k ^ 2 / 2) := by
  rw [euclidTriStructCond_iff]
  exact ⟨fun _ ↦ Or.inl rfl, fun k ↦ by have hk := hl k; positivity, fun _ ↦ by positivity⟩

/-- For positive `ltilde`, `IsEuclidTriAdmissible` with `ε ≡ 0` and `η k = ltilde k ^ 2 / 2` is
equivalent to the strict triangle inequalities for `euclidScalingEdgeLenOf ltilde u`. -/
theorem isEuclidTriAdmissible_iff_euclidScalingEdgeLenOf_lt {ltilde : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k) (u : Fin 3 → ℝ) :
    IsEuclidTriAdmissible (fun _ ↦ 0) (fun k ↦ ltilde k ^ 2 / 2) u ↔
      ∀ k, euclidScalingEdgeLenOf ltilde u k <
        euclidScalingEdgeLenOf ltilde u (k + 1) + euclidScalingEdgeLenOf ltilde u (k + 2) := by
  have hstruct := euclidTriStructCond_of_pos_ltilde hl
  have heq : euclidEdgeLen (fun _ ↦ 0) (fun m ↦ ltilde m ^ 2 / 2) u =
      euclidScalingEdgeLenOf ltilde u :=
    funext fun k ↦ (euclidScalingEdgeLenOf_eq_euclidEdgeLen (fun m ↦ (hl m).le) u k).symm
  rw [isEuclidTriAdmissible_iff, and_iff_right (fun k ↦ hstruct.edgeLenSq_pos u k), heq]

lemma euclidLengthAngle_euclidScalingEdgeLenOf_eq {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 ≤ ltilde k)
    (u : Fin 3 → ℝ) (i : Fin 3) :
    euclidLengthAngle (euclidScalingEdgeLenOf ltilde u) i =
      euclidAngle (fun _ ↦ 0) (fun k ↦ ltilde k ^ 2 / 2) u i := by
  have hs : ∀ k, 0 ≤ euclidEdgeLenSq (fun _ ↦ 0) (fun m ↦ ltilde m ^ 2 / 2) u k := fun k ↦ by
    rw [← sq_euclidScalingEdgeLenOf]; exact sq_nonneg _
  rw [funext (euclidScalingEdgeLenOf_eq_euclidEdgeLen hl u), euclidLengthAngle_euclidEdgeLen hs]

/-- Jacobian matrix $J_l^E(\widetilde{l}, u) = [\partial l_i / \partial u_j]_{3 \times 3}$ of the
vertex-scaled Euclidean edge lengths with respect to `u : Fin 3 → ℝ`. -/
noncomputable def euclidEdgeLenJacobian (ltilde u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun v ↦ euclidScalingEdgeLenOf ltilde v i) u (Pi.single j 1)
lemma euclidEdgeLenJacobian_def (ltilde u : Fin 3 → ℝ) :
    euclidEdgeLenJacobian ltilde u =
      Matrix.of fun i j ↦ fderiv ℝ (fun v ↦ euclidScalingEdgeLenOf ltilde v i) u (Pi.single j 1) :=
  rfl
lemma euclidEdgeLenJacobian_apply (ltilde u : Fin 3 → ℝ) (i j : Fin 3) :
    euclidEdgeLenJacobian ltilde u i j =
      fderiv ℝ (fun v ↦ euclidScalingEdgeLenOf ltilde v i) u (Pi.single j 1) := rfl

/-- Fréchet derivative of `v ↦ euclidScalingEdgeLenOf ltilde v i` at any `u : Fin 3 → ℝ`. -/
theorem hasFDerivAt_euclidScalingEdgeLenOf (ltilde u : Fin 3 → ℝ) (i : Fin 3) :
    let proj := fun a : Fin 3 ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) a
    HasFDerivAt (fun v ↦ euclidScalingEdgeLenOf ltilde v i)
      ((euclidScalingEdgeLenOf ltilde u i / 2) • (proj (i + 1) + proj (i + 2))) u := by
  intro proj
  have hlin : HasFDerivAt (fun v : Fin 3 → ℝ ↦ (v (i + 1) + v (i + 2)) / 2)
      ((1 / 2 : ℝ) • (proj (i + 1) + proj (i + 2))) u :=
    (((proj (i + 1)).hasFDerivAt.fun_add
      (proj (i + 2)).hasFDerivAt).const_smul (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v ↦ by simp [proj]; ring)
  have hexp := hlin.exp.const_mul (ltilde i)
  change HasFDerivAt (fun v ↦ euclidScalingEdgeLenOf ltilde v i) _ u at hexp
  exact hexp.congr_fderiv (by
    ext h; simp only [euclidScalingEdgeLenOf_def, smul_apply, add_apply, smul_eq_mul]; ring)

/-- Partial derivative $\frac{\partial l_i}{\partial u_i} = 0$ opposite vertex `i`. -/
theorem fderiv_euclidScalingEdgeLenOf_self (ltilde u : Fin 3 → ℝ) (i : Fin 3) :
    fderiv ℝ (fun v ↦ euclidScalingEdgeLenOf ltilde v i) u (Pi.single i 1) = 0 := by
  rw [(hasFDerivAt_euclidScalingEdgeLenOf ltilde u i).fderiv]; simp

/-- Partial derivative $\frac{\partial l_i}{\partial u_j} = \frac{l_i}{2}$ for `j ≠ i`. -/
theorem fderiv_euclidScalingEdgeLenOf_of_ne (ltilde u : Fin 3 → ℝ) {i j : Fin 3} (hij : j ≠ i) :
    fderiv ℝ (fun v ↦ euclidScalingEdgeLenOf ltilde v i) u (Pi.single j 1) =
      euclidScalingEdgeLenOf ltilde u i / 2 := by
  rw [(hasFDerivAt_euclidScalingEdgeLenOf ltilde u i).fderiv]
  have hcases : j = i + 1 ∨ j = i + 2 := by revert hij; fin_cases i <;> fin_cases j <;> decide
  rcases hcases with rfl | rfl <;> simp

/-- Coordinate 1D derivative form of $\frac{\partial l_i}{\partial u_i} = 0$. -/
theorem hasDerivAt_euclidScalingEdgeLenOf_self (ltilde u : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun t ↦ euclidScalingEdgeLenOf ltilde (Function.update u i t) i) 0 (u i) := by
  have hf := hasFDerivAt_euclidScalingEdgeLenOf ltilde u i
  refine (HasFDerivAt.comp_hasDerivAt (f := Function.update u i) (u i)
    (by simpa only [Function.update_eq_self] using hf) (hasDerivAt_update_coord u i)).congr_deriv ?_
  rw [← hf.fderiv, fderiv_euclidScalingEdgeLenOf_self]
/-- Coordinate 1D derivative form of $\frac{\partial l_i}{\partial u_j} = \frac{l_i}{2}$
(`j ≠ i`). -/
theorem hasDerivAt_euclidScalingEdgeLenOf_of_ne (ltilde u : Fin 3 → ℝ) {i j : Fin 3}
    (hij : j ≠ i) :
    HasDerivAt (fun t ↦ euclidScalingEdgeLenOf ltilde (Function.update u j t) i)
      (euclidScalingEdgeLenOf ltilde u i / 2) (u j) := by
  have hf := hasFDerivAt_euclidScalingEdgeLenOf ltilde u i
  refine (HasFDerivAt.comp_hasDerivAt (f := Function.update u j) (u j)
    (by simpa only [Function.update_eq_self] using hf) (hasDerivAt_update_coord u j)).congr_deriv ?_
  rw [← hf.fderiv, fderiv_euclidScalingEdgeLenOf_of_ne ltilde u hij]
@[simp, grind =] lemma euclidEdgeLenJacobian_diag (ltilde u : Fin 3 → ℝ) (i : Fin 3) :
    euclidEdgeLenJacobian ltilde u i i = 0 := by
  rw [euclidEdgeLenJacobian_apply, fderiv_euclidScalingEdgeLenOf_self]
lemma euclidEdgeLenJacobian_offDiag (ltilde u : Fin 3 → ℝ) {i j : Fin 3} (hij : i ≠ j) :
    euclidEdgeLenJacobian ltilde u i j = euclidScalingEdgeLenOf ltilde u i / 2 := by
  rw [euclidEdgeLenJacobian_apply, fderiv_euclidScalingEdgeLenOf_of_ne ltilde u hij.symm]

/-! ### 3. Angle Jacobian $\Lambda^E_{ijk}$, Chain Rule, Entry Formulas, and Basepoint Evaluation -/

/-- Single-triangle Euclidean vertex-scaling angle Jacobian matrix
$\Lambda^E_{ijk} = [\partial \alpha_i / \partial u_j]_{3 \times 3}$. -/
noncomputable def euclidScalingJacobian (ltilde u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fun v ↦ euclidLengthAngle (euclidScalingEdgeLenOf ltilde v) i) u (Pi.single j 1)
lemma euclidScalingJacobian_def (ltilde u : Fin 3 → ℝ) :
    euclidScalingJacobian ltilde u = Matrix.of fun i j ↦
      fderiv ℝ (fun v ↦ euclidLengthAngle (euclidScalingEdgeLenOf ltilde v) i) u (Pi.single j 1) :=
  rfl
lemma euclidScalingJacobian_apply (ltilde u : Fin 3 → ℝ) (i j : Fin 3) :
    euclidScalingJacobian ltilde u i j =
      fderiv ℝ (fun v ↦ euclidLengthAngle (euclidScalingEdgeLenOf ltilde v) i) u (Pi.single j 1) :=
  rfl

/-- Identification of `euclidScalingJacobian ltilde u i j` with the directional Fréchet derivative
of `DiscreteConformal.euclidAngle (fun _ ↦ 0) (fun k ↦ ltilde k ^ 2 / 2)`. -/
theorem euclidScalingJacobian_apply_eq_fderiv_euclidAngle {ltilde : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k) (u : Fin 3 → ℝ) (i j : Fin 3) :
    euclidScalingJacobian ltilde u i j =
      fderiv ℝ (fun v ↦ euclidAngle (fun _ ↦ 0) (fun k ↦ ltilde k ^ 2 / 2) v i)
        u (Pi.single j 1) := by
  rw [euclidScalingJacobian_apply]; congr 2; ext v
  exact euclidLengthAngle_euclidScalingEdgeLenOf_eq (fun k ↦ (hl k).le) v i

lemma euclidScalingJacobian_apply_eq_neg_euclidTriJacobian {ltilde u : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k)
    (hu : IsEuclidTriAdmissible (fun _ ↦ 0) (fun k ↦ ltilde k ^ 2 / 2) u) (i j : Fin 3) :
    euclidScalingJacobian ltilde u i j =
      -euclidTriJacobian (fun _ ↦ 0) (fun k ↦ ltilde k ^ 2 / 2) u i j := by
  rw [euclidScalingJacobian_apply_eq_fderiv_euclidAngle hl u i j,
    fderiv_euclidAngle_apply hu i (Pi.single j 1), dotProduct_single, mul_one]

/-- Matrix identity $\Lambda^E_{ijk}(u) = -M^E(0, \widetilde{l}^2 / 2, u)$ on admissible `u`. -/
theorem euclidScalingJacobian_eq_neg_euclidTriJacobian {ltilde u : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k)
    (hu : IsEuclidTriAdmissible (fun _ ↦ 0) (fun k ↦ ltilde k ^ 2 / 2) u) :
    euclidScalingJacobian ltilde u =
      -euclidTriJacobian (fun _ ↦ 0) (fun k ↦ ltilde k ^ 2 / 2) u := by
  ext i j; rw [Matrix.neg_apply, euclidScalingJacobian_apply_eq_neg_euclidTriJacobian hl hu i j]

/-- Fréchet derivative of `v ↦ euclidLengthAngle (euclidScalingEdgeLenOf ltilde v) i` via the rows
of `euclidScalingJacobian ltilde u`. -/
theorem hasFDerivAt_euclidLengthAngle_euclidScalingEdgeLenOf {ltilde u : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k)
    (hu : IsEuclidTriAdmissible (fun _ ↦ 0) (fun k ↦ ltilde k ^ 2 / 2) u) (i : Fin 3) :
    HasFDerivAt (fun v ↦ euclidLengthAngle (euclidScalingEdgeLenOf ltilde v) i)
      (∑ j : Fin 3, euclidScalingJacobian ltilde u i j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) u := by
  have hf := hasFDerivAt_euclidAngle hu i
  have hfun : (fun v ↦ euclidAngle (fun _ ↦ 0) (fun k ↦ ltilde k ^ 2 / 2) v i) =
      (fun v ↦ euclidLengthAngle (euclidScalingEdgeLenOf ltilde v) i) :=
    funext fun v ↦ (euclidLengthAngle_euclidScalingEdgeLenOf_eq (fun k ↦ (hl k).le) v i).symm
  rw [hfun] at hf; refine hf.congr_fderiv ?_; ext h
  simp only [neg_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul,
    euclidScalingJacobian_apply_eq_neg_euclidTriJacobian hl hu, neg_mul, Finset.sum_neg_distrib]

/-- Shift invariance of `euclidScalingJacobian` under $u \mapsto u + c\mathbf{1}$. -/
theorem euclidScalingJacobian_add_const {ltilde u : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k)
    (hu : IsEuclidTriAdmissible (fun _ ↦ 0) (fun k ↦ ltilde k ^ 2 / 2) u) (c : ℝ) :
    euclidScalingJacobian ltilde (fun i ↦ u i + c) = euclidScalingJacobian ltilde u := by
  have huc := (isEuclidTriAdmissible_add_const_iff _ _ u c).mpr hu
  rw [euclidScalingJacobian_eq_neg_euclidTriJacobian hl huc,
    euclidScalingJacobian_eq_neg_euclidTriJacobian hl hu, euclidTriJacobian_add_const]

/-- Chain-rule factorization $\Lambda^E(\widetilde{l}, u) = J_\alpha^E(l(u)) \cdot
J_l^E(\widetilde{l}, u)$ on admissible conformal factors. -/
theorem euclidScalingJacobian_eq_mul {ltilde u : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k)
    (hu : IsEuclidTriAdmissible (fun _ ↦ 0) (fun k ↦ ltilde k ^ 2 / 2) u) :
    euclidScalingJacobian ltilde u =
      euclidLengthJacobian (euclidScalingEdgeLenOf ltilde u) * euclidEdgeLenJacobian ltilde u := by
  have htri := (isEuclidTriAdmissible_iff_euclidScalingEdgeLenOf_lt hl u).mp hu
  let proj := fun a : Fin 3 ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) a
  let glin : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi fun k ↦
    (euclidScalingEdgeLenOf ltilde u k / 2) • (proj (k + 1) + proj (k + 2))
  have hg : HasFDerivAt (euclidScalingEdgeLenOf ltilde) glin u :=
    hasFDerivAt_pi.mpr fun k ↦ hasFDerivAt_euclidScalingEdgeLenOf ltilde u k
  ext i j; have hf := hasFDerivAt_euclidLengthAngle htri i
  rw [euclidScalingJacobian_apply]
  change fderiv ℝ ((fun x ↦ euclidLengthAngle x i) ∘ euclidScalingEdgeLenOf ltilde) u
      (Pi.single j 1) = _
  rw [(hf.comp u hg).fderiv, ContinuousLinearMap.comp_apply, Matrix.mul_apply]
  have hvec : glin (Pi.single j 1) =
      ∑ k : Fin 3, euclidEdgeLenJacobian ltilde u k j • Pi.single k (1 : ℝ) := by
    ext m; rw [Finset.sum_apply]
    simp only [glin, ContinuousLinearMap.pi_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      euclidEdgeLenJacobian_apply, (hasFDerivAt_euclidScalingEdgeLenOf ltilde u m).fderiv]; rfl
  rw [← hf.fderiv, hvec, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [map_smul, smul_eq_mul, mul_comm, euclidLengthJacobian_apply]

/-- Cotangent formula $\frac{\partial \alpha_i}{\partial u_j} = \frac{1}{2} \cot \alpha_{-(i + j)}$
for off-diagonal entries (`i ≠ j`) of `euclidScalingJacobian`. -/
theorem euclidScalingJacobian_offDiag_eq_half_cot {ltilde u : Fin 3 → ℝ}
    (hl : ∀ m, 0 < ltilde m)
    (hu : IsEuclidTriAdmissible (fun _ ↦ 0) (fun m ↦ ltilde m ^ 2 / 2) u)
    {i j : Fin 3} (hij : i ≠ j) :
    euclidScalingJacobian ltilde u i j =
      (1 / 2 : ℝ) * Real.cot (euclidLengthAngle (euclidScalingEdgeLenOf ltilde u) (-(i + j))) := by
  rw [euclidScalingJacobian_apply_eq_neg_euclidTriJacobian hl hu i j,
    euclidTriJacobian_vertexScaling_offDiag hu hij,
    euclidLengthAngle_euclidScalingEdgeLenOf_eq (fun m ↦ (hl m).le)]; ring

/-- Off-diagonal entry formula: for `i ≠ j` with `k = -(i + j)` and
`l = euclidScalingEdgeLenOf ltilde u`,
$\frac{\partial \alpha_i}{\partial u_j} = \frac{l_i l_j \cos \alpha_k}{4 S(l)}$. -/
theorem euclidScalingJacobian_offDiag {ltilde u : Fin 3 → ℝ}
    (hl : ∀ m, 0 < ltilde m)
    (hu : IsEuclidTriAdmissible (fun _ ↦ 0) (fun m ↦ ltilde m ^ 2 / 2) u)
    {i j : Fin 3} (hij : i ≠ j) :
    let l := euclidScalingEdgeLenOf ltilde u
    euclidScalingJacobian ltilde u i j =
      l i * l j * Real.cos (euclidLengthAngle l (-(i + j))) / (4 * euclidLengthArea l) := by
  intro l; dsimp only [l]
  have htri := (isEuclidTriAdmissible_iff_euclidScalingEdgeLenOf_lt hl u).mp hu
  have hli := (euclidScalingEdgeLenOf_pos hl u i).ne'
  have hlj := (euclidScalingEdgeLenOf_pos hl u j).ne'
  have hS := (euclidLengthArea_pos htri).ne'
  have harea := euclidLengthArea_eq_half_mul_mul_sin_of_ne htri hij
  have hsin : Real.sin (euclidLengthAngle (euclidScalingEdgeLenOf ltilde u) (-(i + j))) ≠ 0 :=
    fun h0 ↦ hS (by rw [h0, mul_zero] at harea; exact harea)
  rw [euclidScalingJacobian_offDiag_eq_half_cot hl hu hij, Real.cot_eq_cos_div_sin, harea]
  field_simp; ring

/-- Diagonal entry formula: with `l = euclidScalingEdgeLenOf ltilde u`,
$\frac{\partial \alpha_i}{\partial u_i} = -\frac{l_i^2}{4 S(l)}$. -/
theorem euclidScalingJacobian_diag {ltilde u : Fin 3 → ℝ}
    (hl : ∀ m, 0 < ltilde m)
    (hu : IsEuclidTriAdmissible (fun _ ↦ 0) (fun m ↦ ltilde m ^ 2 / 2) u) (i : Fin 3) :
    let l := euclidScalingEdgeLenOf ltilde u
    euclidScalingJacobian ltilde u i i = -(l i ^ 2) / (4 * euclidLengthArea l) := by
  intro l; dsimp only [l]
  have htri := (isEuclidTriAdmissible_iff_euclidScalingEdgeLenOf_lt hl u).mp hu
  have hli := (euclidScalingEdgeLenOf_pos hl u i).ne'
  have hl1 := (euclidScalingEdgeLenOf_pos hl u (i + 1)).ne'
  have hl2 := (euclidScalingEdgeLenOf_pos hl u (i + 2)).ne'
  have hS := (euclidLengthArea_pos htri).ne'
  have ho1 : -(i + (i + 1)) = i + 2 := by fin_cases i <;> decide
  have ho2 : -(i + (i + 2)) = i + 1 := by fin_cases i <;> decide
  rw [euclidScalingJacobian_eq_mul hl hu, Matrix.mul_apply, fin3_sum_cyclic _ i,
    euclidEdgeLenJacobian_diag, mul_zero, zero_add,
    euclidLengthJacobian_offDiag htri (fin3_add_one_ne_self i).symm,
    euclidEdgeLenJacobian_offDiag _ _ (fin3_add_one_ne_self i),
    euclidLengthJacobian_offDiag htri (fin3_add_two_ne_self i).symm,
    euclidEdgeLenJacobian_offDiag _ _ (fin3_add_two_ne_self i),
    ho1, ho2, cos_euclidLengthAngle htri (i + 2), cos_euclidLengthAngle htri (i + 1),
    euclidLengthCosAngle_def, euclidLengthCosAngle_def,
    fin3_add_one_add_one, fin3_add_one_add_two, fin3_add_two_add_one, fin3_add_two_add_two]
  field_simp; ring

/-- Symmetry of $\Lambda^E_{ijk}$ on admissible conformal factors for positive `ltilde`. -/
theorem euclidScalingJacobian_isSymm {ltilde u : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k)
    (hu : IsEuclidTriAdmissible (fun _ ↦ 0) (fun k ↦ ltilde k ^ 2 / 2) u) :
    (euclidScalingJacobian ltilde u).IsSymm := by
  rw [euclidScalingJacobian_eq_neg_euclidTriJacobian hl hu]
  exact (euclidTriJacobian_isSymm _ _ _).neg

lemma euclidScalingJacobian_symm_apply {ltilde u : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k)
    (hu : IsEuclidTriAdmissible (fun _ ↦ 0) (fun k ↦ ltilde k ^ 2 / 2) u) (i j : Fin 3) :
    euclidScalingJacobian ltilde u i j = euclidScalingJacobian ltilde u j i :=
  (euclidScalingJacobian_isSymm hl hu).apply j i

/-- Hermitian symmetry of `euclidScalingJacobian ltilde u` over `ℝ` on admissible `u`. -/
lemma euclidScalingJacobian_isHermitian {ltilde u : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k)
    (hu : IsEuclidTriAdmissible (fun _ ↦ 0) (fun k ↦ ltilde k ^ 2 / 2) u) :
    (euclidScalingJacobian ltilde u).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact euclidScalingJacobian_isSymm hl hu

/-- Admissibility of the equilateral basepoint $p = ((1, 1, 1), (0, 0, 0))$. -/
theorem isEuclidTriAdmissible_equilateral_one_zero :
    IsEuclidTriAdmissible (fun _ ↦ 0) (fun _ ↦ (1 : ℝ) ^ 2 / 2) (fun _ ↦ 0) := by
  rw [isEuclidTriAdmissible_iff_euclidScalingEdgeLenOf_lt (fun _ ↦ zero_lt_one)]; intro k; simp

@[simp, grind =] lemma euclidLengthArea_equilateral_one :
    euclidLengthArea (fun _ ↦ 1) = Real.sqrt 3 / 4 := by rw [euclidLengthArea_def]; norm_num
@[simp, grind =] lemma euclidLengthCosAngle_equilateral_one (i : Fin 3) :
    euclidLengthCosAngle (fun _ ↦ 1) i = 1 / 2 := by rw [euclidLengthCosAngle_def]; norm_num
@[simp, grind =] lemma euclidLengthAngle_equilateral_one (i : Fin 3) :
    euclidLengthAngle (fun _ ↦ 1) i = Real.pi / 3 := by
  rw [euclidLengthAngle_def, euclidLengthCosAngle_equilateral_one,
    show (1 / 2 : ℝ) = Real.cos (Real.pi / 3) by rw [Real.cos_pi_div_three],
    Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

/-- Explicit evaluation at $p = ((1, 1, 1), (0, 0, 0))$:
$\Lambda^E_{ijk}(p) = \frac{-\sqrt{3}}{6} (2 \text{ on diagonal, } -1 \text{ off diagonal})$. -/
theorem euclidScalingJacobian_equilateral_one_zero :
    euclidScalingJacobian (fun _ ↦ 1) (fun _ ↦ 0) =
      (-Real.sqrt 3 / 6) • Matrix.of fun i j : Fin 3 ↦ if i = j then 2 else -1 := by
  have hl : ∀ k : Fin 3, 0 < (1 : ℝ) := fun _ ↦ zero_lt_one
  have hu := isEuclidTriAdmissible_equilateral_one_zero
  have hl_eq : euclidScalingEdgeLenOf (fun _ ↦ 1) (fun _ ↦ 0) = fun _ ↦ 1 := by ext k; simp
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i j; rw [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; rw [euclidScalingJacobian_diag hl hu i]
    simp only [hl_eq, euclidLengthArea_equilateral_one, ↓reduceIte]
    field_simp; ring_nf; rw [hsq3]; norm_num
  · rw [euclidScalingJacobian_offDiag hl hu hij]
    simp only [hl_eq, euclidLengthAngle_equilateral_one, Real.cos_pi_div_three,
      euclidLengthArea_equilateral_one, hij, ↓reduceIte]
    field_simp; ring_nf; rw [hsq3]; norm_num

/-- Difference-square quadratic form identity at $p = ((1, 1, 1), (0, 0, 0))$:
$v^T \Lambda^E_{ijk}(p) v = \frac{-\sqrt{3}}{6}\bigl((v_0 - v_1)^2 + (v_1 - v_2)^2 +
(v_2 - v_0)^2\bigr)$. -/
theorem euclidScalingJacobian_equilateral_one_zero_quadForm (v : Fin 3 → ℝ) :
    dotProduct v (euclidScalingJacobian (fun _ ↦ 1) (fun _ ↦ 0) *ᵥ v) =
      (-Real.sqrt 3 / 6) * ((v 0 - v 1) ^ 2 + (v 1 - v 2) ^ 2 + (v 2 - v 0) ^ 2) := by
  rw [euclidScalingJacobian_equilateral_one_zero]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, ↓reduceIte, Fin.isValue,
    (by decide : (0 : Fin 3) ≠ 1), (by decide : (1 : Fin 3) ≠ 0),
    (by decide : (0 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 0),
    (by decide : (1 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 1)]; ring

/-- Direct negative semi-definiteness (`(-Λ^E(p)).PosSemidef`) at $p = ((1, 1, 1), (0, 0, 0))$. -/
theorem neg_euclidScalingJacobian_equilateral_one_zero_posSemidef :
    (-euclidScalingJacobian (fun _ ↦ 1) (fun _ ↦ 0)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(euclidScalingJacobian_isSymm (fun _ ↦ zero_lt_one)
      isEuclidTriAdmissible_equilateral_one_zero).neg, fun v ↦ ?_⟩
  simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg,
    euclidScalingJacobian_equilateral_one_zero_quadForm]
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 1 - v 2), sq_nonneg (v 2 - v 0)]

lemma euclidScalingJacobian_equilateral_one_zero_mulVec_apply (v : Fin 3 → ℝ) (i : Fin 3) :
    (euclidScalingJacobian (fun _ ↦ 1) (fun _ ↦ 0) *ᵥ v) i =
      (-Real.sqrt 3 / 2) * v i + (Real.sqrt 3 / 6) * (v 0 + v 1 + v 2) := by
  rw [euclidScalingJacobian_equilateral_one_zero]; fin_cases i <;>
    (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      (by decide : (0 : Fin 3) ≠ 1), (by decide : (1 : Fin 3) ≠ 0),
      (by decide : (0 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 0),
      (by decide : (1 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 1)]; ring)

/-- Exact kernel at $p = ((1, 1, 1), (0, 0, 0))$: $\Lambda^E_{ijk}(p) v = 0 \iff \exists t,\,
v = (t, t, t)$. -/
theorem euclidScalingJacobian_equilateral_one_zero_mulVec_eq_zero_iff (v : Fin 3 → ℝ) :
    euclidScalingJacobian (fun _ ↦ 1) (fun _ ↦ 0) *ᵥ v = 0 ↔ ∃ t : ℝ, v = fun _ ↦ t := by
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · intro h0
    have hq := euclidScalingJacobian_equilateral_one_zero_quadForm v
    rw [h0, dotProduct_zero] at hq
    have hsum : (v 0 - v 1) ^ 2 + (v 1 - v 2) ^ 2 + (v 2 - v 0) ^ 2 = 0 := by
      nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 1 - v 2), sq_nonneg (v 2 - v 0)]
    have hv01 : v 0 = v 1 := by
      nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 1 - v 2), sq_nonneg (v 2 - v 0)]
    have hv12 : v 1 = v 2 := by
      nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 1 - v 2), sq_nonneg (v 2 - v 0)]
    exact ⟨v 0, funext fun i ↦ by fin_cases i <;> simp [hv01, hv12]⟩
  · rintro ⟨t, rfl⟩; ext i
    rw [euclidScalingJacobian_equilateral_one_zero_mulVec_apply, Pi.zero_apply]; ring

/-- Every zero-sum vector `∑ i, v i = 0` is an eigenvector of $\Lambda^E_{ijk}(p)$ at
$p = ((1, 1, 1), (0, 0, 0))$ with eigenvalue $-\sqrt{3} / 2$. -/
theorem euclidScalingJacobian_equilateral_one_zero_mulVec_of_sum_eq_zero {v : Fin 3 → ℝ}
    (hsum : ∑ i : Fin 3, v i = 0) :
    euclidScalingJacobian (fun _ ↦ 1) (fun _ ↦ 0) *ᵥ v = (-Real.sqrt 3 / 2) • v := by
  rw [Fin.sum_univ_three] at hsum; ext i
  rw [euclidScalingJacobian_equilateral_one_zero_mulVec_apply, hsum, mul_zero, add_zero,
    Pi.smul_apply, smul_eq_mul]

/-- Every eigenvalue of $\Lambda^E_{ijk}(p)$ at $p = ((1, 1, 1), (0, 0, 0))$ is $0$ or
$-\sqrt{3} / 2$. -/
theorem euclidScalingJacobian_equilateral_one_zero_eigenvalues_eq_or_eq
    {hsym : (euclidScalingJacobian (fun _ ↦ 1) (fun _ ↦ 0)).IsHermitian} (i : Fin 3) :
    hsym.eigenvalues i = 0 ∨ hsym.eigenvalues i = -Real.sqrt 3 / 2 := by
  set w : Fin 3 → ℝ := ⇑(hsym.eigenvectorBasis i)
  have heig := hsym.mulVec_eigenvectorBasis i
  have hne : w ≠ 0 := fun h0 ↦ by
    have hnorm := hsym.eigenvectorBasis.orthonormal.1 i
    have hz : hsym.eigenvectorBasis i = 0 := by ext a; exact congrFun h0 a
    rw [hz, norm_zero] at hnorm; exact zero_ne_one hnorm
  by_cases hsum : ∑ k : Fin 3, w k = 0
  · right; rw [euclidScalingJacobian_equilateral_one_zero_mulVec_of_sum_eq_zero hsum] at heig
    rcases Function.ne_iff.mp hne with ⟨a, ha⟩
    have hca := congrFun heig a; simp only [Pi.smul_apply, smul_eq_mul] at hca
    exact (mul_right_cancel₀ ha hca).symm
  · left
    have hsum_eig : ∑ k : Fin 3, (euclidScalingJacobian (fun _ ↦ 1) (fun _ ↦ 0) *ᵥ w) k = 0 := by
      simp only [Fin.sum_univ_three, euclidScalingJacobian_equilateral_one_zero_mulVec_apply]; ring
    rw [heig] at hsum_eig; simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hsum_eig
    exact (mul_eq_zero.mp hsum_eig).resolve_right hsum

private lemma sum_eigenvalues_equilateral_one_zero
    {hsym : (euclidScalingJacobian (fun _ ↦ 1) (fun _ ↦ 0)).IsHermitian} :
    ∑ i : Fin 3, hsym.eigenvalues i = -Real.sqrt 3 := by
  have htr : (euclidScalingJacobian (fun _ ↦ 1) (fun _ ↦ 0)).trace = -Real.sqrt 3 := by
    rw [Matrix.trace, Fin.sum_univ_three, euclidScalingJacobian_equilateral_one_zero]
    simp only [Matrix.diag_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ↓reduceIte]; ring
  have h1 := hsym.trace_eq_sum_eigenvalues; rw [htr] at h1; exact_mod_cast h1.symm

/-- At $p = ((1, 1, 1), (0, 0, 0))$, $\Lambda^E_{ijk}(p)$ has two strictly negative eigenvalues. -/
theorem card_euclidScalingJacobian_equilateral_one_zero_eigenvalues_neg
    {hsym : (euclidScalingJacobian (fun _ ↦ 1) (fun _ ↦ 0)).IsHermitian} :
    Finset.card {i : Fin 3 | hsym.eigenvalues i < 0} = 2 := by
  have htr := sum_eigenvalues_equilateral_one_zero (hsym := hsym); rw [Fin.sum_univ_three] at htr
  have h0 := euclidScalingJacobian_equilateral_one_zero_eigenvalues_eq_or_eq (hsym := hsym) 0
  have h1 := euclidScalingJacobian_equilateral_one_zero_eigenvalues_eq_or_eq (hsym := hsym) 1
  have h2 := euclidScalingJacobian_equilateral_one_zero_eigenvalues_eq_or_eq (hsym := hsym) 2
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hneg : -Real.sqrt 3 / 2 < 0 := by linarith
  classical
  rw [show ({i : Fin 3 | hsym.eigenvalues i < 0} : Finset (Fin 3)) =
      Finset.univ.filter (fun i ↦ hsym.eigenvalues i < 0) from rfl,
    Finset.card_filter, Fin.sum_univ_three]
  rcases h0 with e0 | e0 <;> rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2 <;>
    (rw [e0, e1, e2] at htr ⊢; try linarith) <;> simp [hneg]
/-- At $p = ((1, 1, 1), (0, 0, 0))$, $\Lambda^E_{ijk}(p)$ has one zero eigenvalue. -/
theorem card_euclidScalingJacobian_equilateral_one_zero_eigenvalues_zero
    {hsym : (euclidScalingJacobian (fun _ ↦ 1) (fun _ ↦ 0)).IsHermitian} :
    Finset.card {i : Fin 3 | hsym.eigenvalues i = 0} = 1 := by
  have htr := sum_eigenvalues_equilateral_one_zero (hsym := hsym); rw [Fin.sum_univ_three] at htr
  have h0 := euclidScalingJacobian_equilateral_one_zero_eigenvalues_eq_or_eq (hsym := hsym) 0
  have h1 := euclidScalingJacobian_equilateral_one_zero_eigenvalues_eq_or_eq (hsym := hsym) 1
  have h2 := euclidScalingJacobian_equilateral_one_zero_eigenvalues_eq_or_eq (hsym := hsym) 2
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hne : -Real.sqrt 3 / 2 ≠ 0 := by linarith
  classical
  rw [show ({i : Fin 3 | hsym.eigenvalues i = 0} : Finset (Fin 3)) =
      Finset.univ.filter (fun i ↦ hsym.eigenvalues i = 0) from rfl,
    Finset.card_filter, Fin.sum_univ_three]
  rcases h0 with e0 | e0 <;> rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2 <;>
    (rw [e0, e1, e2] at htr ⊢; try linarith) <;> simp [hne]

/-! ### 4. Negative Semi-Definiteness and Exact Null Space on $\Omega^E_{ijk}(\widetilde{l})$ -/

/-- Negative semi-definiteness (`(-euclidScalingJacobian ltilde u).PosSemidef`) for all positive
initial edge lengths `ltilde` and admissible conformal factors `u`. -/
theorem neg_euclidScalingJacobian_posSemidef {ltilde u : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k)
    (hu : IsEuclidTriAdmissible (fun _ ↦ 0) (fun k ↦ ltilde k ^ 2 / 2) u) :
    (-euclidScalingJacobian ltilde u).PosSemidef := by
  rw [euclidScalingJacobian_eq_neg_euclidTriJacobian hl hu, neg_neg]
  exact euclidTriJacobian_posSemidef (euclidTriStructCond_of_pos_ltilde hl) hu
/-- Nonpositivity $v^T \Lambda^E_{ijk}(u) v \le 0$ on admissible conformal factors. -/
theorem euclidScalingJacobian_quadForm_nonpos {ltilde u : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k)
    (hu : IsEuclidTriAdmissible (fun _ ↦ 0) (fun k ↦ ltilde k ^ 2 / 2) u) (v : Fin 3 → ℝ) :
    dotProduct v (euclidScalingJacobian ltilde u *ᵥ v) ≤ 0 := by
  have hnn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
    (neg_euclidScalingJacobian_posSemidef hl hu)).2 v
  simpa only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, Left.nonneg_neg_iff] using hnn
/-- Strict negativity $v^T \Lambda^E_{ijk}(u) v < 0$ for every non-constant `v : Fin 3 → ℝ`. -/
theorem euclidScalingJacobian_quadForm_neg_of_not_const {ltilde u v : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k)
    (hu : IsEuclidTriAdmissible (fun _ ↦ 0) (fun k ↦ ltilde k ^ 2 / 2) u)
    (hv : ¬ ∃ t : ℝ, v = fun _ ↦ t) :
    dotProduct v (euclidScalingJacobian ltilde u *ᵥ v) < 0 := by
  have hex : ∃ i j : Fin 3, v i ≠ v j := by
    by_contra hconst; push Not at hconst; exact hv ⟨v 0, funext fun i ↦ hconst i 0⟩
  rw [euclidScalingJacobian_eq_neg_euclidTriJacobian hl hu, Matrix.neg_mulVec, dotProduct_neg,
    neg_lt_zero]
  exact euclidTriJacobian_quadForm_pos_of_not_const (euclidTriStructCond_of_pos_ltilde hl) hu hex
/-- Quadratic form null cone: $v^T \Lambda^E_{ijk}(u) v = 0 \iff \exists t,\, v = (t, t, t)$. -/
theorem euclidScalingJacobian_quadForm_eq_zero_iff {ltilde u : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k)
    (hu : IsEuclidTriAdmissible (fun _ ↦ 0) (fun k ↦ ltilde k ^ 2 / 2) u) (v : Fin 3 → ℝ) :
    dotProduct v (euclidScalingJacobian ltilde u *ᵥ v) = 0 ↔ ∃ t : ℝ, v = fun _ ↦ t := by
  rw [euclidScalingJacobian_eq_neg_euclidTriJacobian hl hu, Matrix.neg_mulVec, dotProduct_neg,
    neg_eq_zero, euclidTriJacobian_quadForm_eq_zero_iff (euclidTriStructCond_of_pos_ltilde hl) hu v]
  exact ⟨fun h ↦ ⟨v 0, funext fun i ↦ h i 0⟩, fun ⟨t, ht⟩ i j ↦ by simp [ht]⟩
/-- Constant vectors `(t, t, t)` lie in $\ker \Lambda^E_{ijk}(u)$ on admissible `u`. -/
theorem euclidScalingJacobian_mulVec_const {ltilde u : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k)
    (hu : IsEuclidTriAdmissible (fun _ ↦ 0) (fun k ↦ ltilde k ^ 2 / 2) u) (t : ℝ) :
    euclidScalingJacobian ltilde u *ᵥ (fun _ ↦ t) = 0 := by
  rw [euclidScalingJacobian_eq_neg_euclidTriJacobian hl hu,
    show (fun _ : Fin 3 ↦ t) = t • (fun _ : Fin 3 ↦ (1 : ℝ)) by ext; simp,
    Matrix.neg_mulVec, Matrix.mulVec_smul, euclidTriJacobian_mulVec_one, smul_zero, neg_zero]
/-- Exact null space: $\Lambda^E_{ijk}(u) v = 0 \iff \exists t,\, v = (t, t, t)$. -/
theorem euclidScalingJacobian_mulVec_eq_zero_iff {ltilde u : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k)
    (hu : IsEuclidTriAdmissible (fun _ ↦ 0) (fun k ↦ ltilde k ^ 2 / 2) u) (v : Fin 3 → ℝ) :
    euclidScalingJacobian ltilde u *ᵥ v = 0 ↔ ∃ t : ℝ, v = fun _ ↦ t :=
  ⟨fun h0 ↦ (euclidScalingJacobian_quadForm_eq_zero_iff hl hu v).mp (by rw [h0, dotProduct_zero]),
    fun ⟨t, ht⟩ ↦ ht ▸ euclidScalingJacobian_mulVec_const hl hu t⟩
/-- Submodule null-space identity $\ker(\Lambda^E_{ijk}(u)) = \mathbb{R} \cdot (1, 1, 1)$. -/
theorem ker_toLin'_euclidScalingJacobian {ltilde u : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k)
    (hu : IsEuclidTriAdmissible (fun _ ↦ 0) (fun k ↦ ltilde k ^ 2 / 2) u) :
    LinearMap.ker (Matrix.toLin' (euclidScalingJacobian ltilde u)) =
      Submodule.span ℝ {(fun _ : Fin 3 ↦ (1 : ℝ))} := by
  ext v; rw [LinearMap.mem_ker, Matrix.toLin'_apply, euclidScalingJacobian_mulVec_eq_zero_iff hl hu,
    Submodule.mem_span_singleton]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, by ext i; simp [ht]⟩, fun ⟨t, ht⟩ ↦ ⟨t, by ext i; simp [← ht]⟩⟩
/-- Singularity $\det \Lambda^E_{ijk}(u) = 0$ on admissible conformal factors. -/
theorem det_euclidScalingJacobian_eq_zero {ltilde u : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k)
    (hu : IsEuclidTriAdmissible (fun _ ↦ 0) (fun k ↦ ltilde k ^ 2 / 2) u) :
    (euclidScalingJacobian ltilde u).det = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨fun _ ↦ 1, fun h0 ↦ one_ne_zero (congrFun h0 0), euclidScalingJacobian_mulVec_const hl hu 1⟩
/-- Every eigenvalue of `euclidScalingJacobian ltilde u` is nonpositive on admissible `u`. -/
theorem euclidScalingJacobian_eigenvalues_nonpos {ltilde u : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k)
    (hu : IsEuclidTriAdmissible (fun _ ↦ 0) (fun k ↦ ltilde k ^ 2 / 2) u)
    {hsym : (euclidScalingJacobian ltilde u).IsHermitian} (i : Fin 3) :
    hsym.eigenvalues i ≤ 0 := by
  rw [hsym.eigenvalues_eq i]; simp only [star_trivial, RCLike.re_to_real]
  exact euclidScalingJacobian_quadForm_nonpos hl hu _
/-- Strict negativity $v^T \Lambda^E_{ijk}(u) v < 0$ for every nonzero `v` satisfying
`∑ i, v i = 0`. -/
theorem euclidScalingJacobian_quadForm_neg_of_sum_eq_zero {ltilde u v : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k)
    (hu : IsEuclidTriAdmissible (fun _ ↦ 0) (fun k ↦ ltilde k ^ 2 / 2) u)
    (hsum : ∑ i : Fin 3, v i = 0) (hv : v ≠ 0) :
    dotProduct v (euclidScalingJacobian ltilde u *ᵥ v) < 0 := by
  refine euclidScalingJacobian_quadForm_neg_of_not_const hl hu ?_
  rintro ⟨t, rfl⟩; rw [Fin.sum_univ_three] at hsum
  have ht : t = 0 := by linarith
  exact hv (funext fun _ ↦ ht)
/-- For every nonzero `v` satisfying `∑ i, v i = 0`, `euclidScalingJacobian ltilde u *ᵥ v ≠ 0`. -/
theorem euclidScalingJacobian_mulVec_ne_zero_of_sum_eq_zero {ltilde u v : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k)
    (hu : IsEuclidTriAdmissible (fun _ ↦ 0) (fun k ↦ ltilde k ^ 2 / 2) u)
    (hsum : ∑ i : Fin 3, v i = 0) (hv : v ≠ 0) :
    euclidScalingJacobian ltilde u *ᵥ v ≠ 0 := fun h0 ↦ by
  have hneg := euclidScalingJacobian_quadForm_neg_of_sum_eq_zero hl hu hsum hv
  rw [h0, dotProduct_zero] at hneg; exact lt_irrefl 0 hneg
/-- On admissible `u` for positive `ltilde`, `euclidScalingJacobian ltilde u` has a unique zero
eigenvalue. -/
theorem existsUnique_euclidScalingJacobian_eigenvalues_eq_zero {ltilde u : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k)
    (hu : IsEuclidTriAdmissible (fun _ ↦ 0) (fun k ↦ ltilde k ^ 2 / 2) u)
    {hsym : (euclidScalingJacobian ltilde u).IsHermitian} :
    ∃! i : Fin 3, hsym.eigenvalues i = 0 := by
  have hdet : ∏ i : Fin 3, hsym.eigenvalues i = 0 := by
    have hd := hsym.det_eq_prod_eigenvalues
    rw [det_euclidScalingJacobian_eq_zero hl hu] at hd; exact_mod_cast hd.symm
  obtain ⟨i₀, _, hi₀⟩ := Finset.prod_eq_zero_iff.mp hdet
  have hconst : ∀ k : Fin 3, hsym.eigenvalues k = 0 →
      ∃ t ≠ 0, (⇑(hsym.eigenvectorBasis k) : Fin 3 → ℝ) = fun _ ↦ t := fun k hk ↦ by
    have he := hsym.eigenvalues_eq k; simp only [star_trivial, RCLike.re_to_real] at he
    obtain ⟨t, ht⟩ := (euclidScalingJacobian_quadForm_eq_zero_iff hl hu _).mp (by linarith)
    refine ⟨t, fun h0 ↦ ?_, ht⟩; subst h0
    have hnorm := hsym.eigenvectorBasis.orthonormal.1 k
    have hz : hsym.eigenvectorBasis k = 0 := by ext a; exact congrFun ht a
    rw [hz, norm_zero] at hnorm; exact zero_ne_one hnorm
  refine ⟨i₀, hi₀, fun j hj ↦ ?_⟩; by_contra hne
  obtain ⟨ti, hti_ne, hti⟩ := hconst i₀ hi₀; obtain ⟨tj, htj_ne, htj⟩ := hconst j hj
  have horth : inner ℝ (hsym.eigenvectorBasis j) (hsym.eigenvectorBasis i₀) = 0 :=
    hsym.eigenvectorBasis.orthonormal.2 hne
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hti, htj, dotProduct,
    Fin.sum_univ_three] at horth
  have hprod : 3 * (ti * tj) = 0 := by linarith
  exact mul_ne_zero hti_ne htj_ne ((mul_eq_zero.mp hprod).resolve_left (by norm_num))
/-- On admissible `u` for positive `ltilde`, `euclidScalingJacobian ltilde u` has two strictly
negative eigenvalues. -/
theorem card_euclidScalingJacobian_eigenvalues_neg {ltilde u : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k)
    (hu : IsEuclidTriAdmissible (fun _ ↦ 0) (fun k ↦ ltilde k ^ 2 / 2) u)
    {hsym : (euclidScalingJacobian ltilde u).IsHermitian} :
    Finset.card {i : Fin 3 | hsym.eigenvalues i < 0} = 2 := by
  obtain ⟨i₀, hi₀, huniq⟩ :=
    existsUnique_euclidScalingJacobian_eigenvalues_eq_zero hl hu (hsym := hsym)
  classical
  have hpart : ({i : Fin 3 | hsym.eigenvalues i < 0} : Finset (Fin 3)) =
      Finset.univ.erase i₀ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
    exact ⟨fun hlt h_eq ↦ by subst h_eq; linarith, fun hne ↦
      lt_of_le_of_ne (euclidScalingJacobian_eigenvalues_nonpos hl hu i) (fun hz ↦ hne (huniq i hz))⟩
  rw [hpart, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]

end Papers.arxiv_2204_08172
