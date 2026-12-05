module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xu Xu, Chao Zheng, "A new proof for global rigidity of vertex scaling on polyhedral surfaces",
arXiv:2204.08172 (arXiv:2204.08172v1), https://arxiv.org/abs/2204.08172. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Geometry.DiscreteConformal.HyperbolicJacobian
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Negative Definiteness of the Hyperbolic Vertex-Scaling Angle Jacobian

This module formalizes Section 3 of Xu and Zheng, *A new proof for global rigidity of vertex
scaling on polyhedral surfaces* (`arXiv:2204.08172v1`), establishing the explicit entries,
chain-rule matrix factorization, determinant sign, equilateral basepoint evaluation, symmetry, and
strict negative definiteness of the single-triangle inner-angle Jacobian matrix
$\Lambda^H_{ijk} = \frac{\partial (\alpha_0, \alpha_1, \alpha_2)}{\partial (u_0, u_1, u_2)}$
under hyperbolic vertex scaling
$\sinh(l_k / 2) = \sinh(\widetilde{l}_k / 2) e^{(u_{\mathrm{next}(k)} + u_{\mathrm{prev}(k)}) / 2}$.

## Main declarations

- `Papers.arxiv_2204_08172.hyperLengthCosAngle`,
  `Papers.arxiv_2204_08172.hyperLengthAngle`,
  `Papers.arxiv_2204_08172.hyperLengthAreaFactor`: hyperbolic interior angle cosines, interior
  angles, and symmetric sine-area factor $A(l) = \sinh l_j \sinh l_k \sin \alpha_i$ as functions of
  edge lengths `l : Fin 3 → ℝ`.
- `Papers.arxiv_2204_08172.fderiv_hyperLengthAngle_self`,
  `Papers.arxiv_2204_08172.fderiv_hyperLengthAngle_of_ne`: hyperbolic derivative cosine law
  $\partial \alpha_i / \partial l_i = \sinh l_i / A$ and
  $\partial \alpha_i / \partial l_j = -\sinh l_i \cos \alpha_k / A$.
- `Papers.arxiv_2204_08172.hyperScalingEdgeLenOf`,
  `Papers.arxiv_2204_08172.fderiv_hyperScalingEdgeLenOf_self`,
  `Papers.arxiv_2204_08172.fderiv_hyperScalingEdgeLenOf_of_ne`: vertex-scaled hyperbolic edge
  lengths and their partial derivatives $\partial l_i / \partial u_i = 0$ and
  $\partial l_i / \partial u_j = \tanh(l_i / 2)$.
- `Papers.arxiv_2204_08172.hyperScalingJacobian`,
  `Papers.arxiv_2204_08172.hyperScalingJacobian_apply_eq_fderiv_hyperAngle`,
  `Papers.arxiv_2204_08172.hyperScalingJacobian_eq_neg_hyperTriJacobian`,
  `Papers.arxiv_2204_08172.hyperScalingJacobian_offDiag`,
  `Papers.arxiv_2204_08172.hyperScalingJacobian_diag`,
  `Papers.arxiv_2204_08172.hyperScalingJacobian_isSymm`: the angle Jacobian $\Lambda^H_{ijk}$, its
  bridge to `DiscreteConformal.hyperAngle` and `-DiscreteConformal.hyperTriJacobian`, explicit
  diagonal and off-diagonal formulas, and symmetry.
- `Papers.arxiv_2204_08172.hyperPhiMatrix`, `Papers.arxiv_2204_08172.hyperRMatrix`,
  `Papers.arxiv_2204_08172.hyperLengthJacobian`,
  `Papers.arxiv_2204_08172.hyperEdgeLenJacobian`,
  `Papers.arxiv_2204_08172.hyperScalingJacobian_eq_mul`,
  `Papers.arxiv_2204_08172.det_hyperPhiMatrix_eq`,
  `Papers.arxiv_2204_08172.det_hyperRMatrix_eq`,
  `Papers.arxiv_2204_08172.det_hyperScalingJacobian_neg`: chain-rule factorization
  $\Lambda^H = J_\alpha J_l$, half-angle cosine factorization of $\det \Phi > 0$,
  $\det \mathcal{R} = 2$, and $\det \Lambda^H < 0$.
- `Papers.arxiv_2204_08172.hyperScalingJacobian_equilateral_one_zero`,
  `Papers.arxiv_2204_08172.neg_hyperScalingJacobian_equilateral_one_zero_posDef`: explicit
  evaluation and strict negative definiteness at the equilateral basepoint $p = (1, 1, 1, 0, 0, 0)$.
- `Papers.arxiv_2204_08172.neg_hyperScalingJacobian_posDef`,
  `Papers.arxiv_2204_08172.hyperScalingJacobian_quadForm_neg`,
  `Papers.arxiv_2204_08172.hyperScalingJacobian_eigenvalues_neg`: strict negative definiteness of
  $\Lambda^H_{ijk}$ (`(-Λ^H).PosDef`, negative quadratic form, and strictly negative eigenvalues)
  for all positive initial edge lengths and admissible conformal factors.

## Source correspondence

Corresponds to `main.tex`, lines 374–535:
- Lemma  and Eq.
  (`main.tex:376-435`): `fderiv_hyperLengthAngle_self`, `fderiv_hyperLengthAngle_of_ne`,
  `fderiv_hyperScalingEdgeLenOf_self`, `fderiv_hyperScalingEdgeLenOf_of_ne`,
  `hyperScalingJacobian_offDiag`, `hyperScalingJacobian_diag`, `hyperScalingJacobian_isSymm`.
- Theorem  and Eqs. ,
   (`main.tex:437-524`): `hyperPhiMatrix`, `hyperRMatrix`,
  `hyperLengthJacobian`, `hyperEdgeLenJacobian`, `hyperLengthJacobian_eq_mul_hyperPhiMatrix`,
  `hyperEdgeLenJacobian_eq_mul_hyperRMatrix`, `hyperScalingJacobian_eq_mul`,
  `det_hyperPhiMatrix_eq`, `det_hyperPhiMatrix_pos`, `det_hyperRMatrix_eq`,
  `det_hyperScalingJacobian_neg`, `hyperScalingJacobian_equilateral_one_zero`,
  `neg_hyperScalingJacobian_equilateral_one_zero_posDef`, `neg_hyperScalingJacobian_posDef`,
  `hyperScalingJacobian_quadForm_neg`, `hyperScalingJacobian_eigenvalues_neg`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_08172

open DiscreteConformal Set
open scoped Matrix

/-! ### 1. Hyperbolic Triangle Angles in Edge Lengths and the Derivative Cosine Law -/

/-- Cosine of the interior angle $\alpha_i$ opposite edge `l i` of a hyperbolic triangle with edge
lengths `l : Fin 3 → ℝ`, given by
$(\cosh l_{\mathrm{next}(i)} \cosh l_{\mathrm{prev}(i)} - \cosh l_i) /
(\sinh l_{\mathrm{next}(i)} \sinh l_{\mathrm{prev}(i)})$. -/
noncomputable def hyperLengthCosAngle (l : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (Real.cosh (l (triNext i)) * Real.cosh (l (triPrev i)) - Real.cosh (l i)) /
    (Real.sinh (l (triNext i)) * Real.sinh (l (triPrev i)))
lemma hyperLengthCosAngle_def (l : Fin 3 → ℝ) (i : Fin 3) :
    hyperLengthCosAngle l i =
      (Real.cosh (l (triNext i)) * Real.cosh (l (triPrev i)) - Real.cosh (l i)) /
        (Real.sinh (l (triNext i)) * Real.sinh (l (triPrev i))) := rfl
@[simp, grind =] lemma hyperLengthCosAngle_perm (σ : Equiv.Perm (Fin 3)) (l : Fin 3 → ℝ)
    (i : Fin 3) : hyperLengthCosAngle (l ∘ σ) i = hyperLengthCosAngle l (σ i) := by
  simp only [hyperLengthCosAngle_def, Function.comp_apply]
  rcases unordered_triNext_triPrev_perm σ i with ⟨hn, hp⟩ | ⟨hn, hp⟩
  · rw [hn, hp]
  · rw [hn, hp]; ring
@[simp, grind =] lemma hyperLengthCosAngle_hyperEdgeLen (ε η u : Fin 3 → ℝ) (i : Fin 3) :
    hyperLengthCosAngle (hyperEdgeLen ε η u) i = hyperCosAngle ε η u i := by
  rw [hyperLengthCosAngle_def, hyperCosAngle_def]

/-- Interior angle $\alpha_i = \arccos(\mathrm{hyperLengthCosAngle}(l, i)) \in [0, \pi]$ opposite
edge `l i` of a hyperbolic triangle with edge lengths `l : Fin 3 → ℝ`. -/
noncomputable def hyperLengthAngle (l : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  Real.arccos (hyperLengthCosAngle l i)
lemma hyperLengthAngle_def (l : Fin 3 → ℝ) (i : Fin 3) :
    hyperLengthAngle l i = Real.arccos (hyperLengthCosAngle l i) := rfl
@[simp, grind =] lemma hyperLengthAngle_perm (σ : Equiv.Perm (Fin 3)) (l : Fin 3 → ℝ)
    (i : Fin 3) : hyperLengthAngle (l ∘ σ) i = hyperLengthAngle l (σ i) := by
  rw [hyperLengthAngle_def, hyperLengthAngle_def, hyperLengthCosAngle_perm]
@[simp, grind =] lemma hyperLengthAngle_hyperEdgeLen (ε η u : Fin 3 → ℝ) (i : Fin 3) :
    hyperLengthAngle (hyperEdgeLen ε η u) i = hyperAngle ε η u i := by
  rw [hyperLengthAngle_def, hyperAngle_def, hyperLengthCosAngle_hyperEdgeLen]

/-- Symmetric hyperbolic sine-area factor
$A(l) = \sqrt{1 + 2\cosh l_0 \cosh l_1 \cosh l_2 - \cosh^2 l_0 - \cosh^2 l_1 - \cosh^2 l_2}$
for edge lengths `l : Fin 3 → ℝ`. -/
noncomputable def hyperLengthAreaFactor (l : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (1 + 2 * Real.cosh (l 0) * Real.cosh (l 1) * Real.cosh (l 2) -
    Real.cosh (l 0) ^ 2 - Real.cosh (l 1) ^ 2 - Real.cosh (l 2) ^ 2)
lemma hyperLengthAreaFactor_def (l : Fin 3 → ℝ) :
    hyperLengthAreaFactor l =
      Real.sqrt (1 + 2 * Real.cosh (l 0) * Real.cosh (l 1) * Real.cosh (l 2) -
        Real.cosh (l 0) ^ 2 - Real.cosh (l 1) ^ 2 - Real.cosh (l 2) ^ 2) := rfl
@[simp, grind =] lemma hyperLengthAreaFactor_perm (σ : Equiv.Perm (Fin 3)) (l : Fin 3 → ℝ) :
    hyperLengthAreaFactor (l ∘ σ) = hyperLengthAreaFactor l := by
  simp only [hyperLengthAreaFactor_def, Function.comp_apply]; congr 1
  have h01 := σ.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have h02 := σ.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  have h12 := σ.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  revert h01 h02 h12; generalize σ 0 = a, σ 1 = b, σ 2 = d
  fin_cases a <;> fin_cases b <;> fin_cases d <;> intros <;>
    (try contradiction) <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

private lemma edge_pos_of_strictTriangleIneq {l : Fin 3 → ℝ}
    (htri : ∀ k, l k < l (triNext k) + l (triPrev k)) (k : Fin 3) : 0 < l k := by
  have h0 := htri 0; have h1 := htri 1; have h2 := htri 2
  simp only [triNext_zero, triPrev_zero, triNext_one, triPrev_one, triNext_two, triPrev_two]
    at h0 h1 h2
  fin_cases k <;> dsimp <;> linarith

private lemma hyperGram_cosh_pos_of_strictTriangleIneq {l : Fin 3 → ℝ}
    (htri : ∀ k, l k < l (triNext k) + l (triPrev k)) :
    0 < 1 + 2 * Real.cosh (l 0) * Real.cosh (l 1) * Real.cosh (l 2) -
      Real.cosh (l 0) ^ 2 - Real.cosh (l 1) ^ 2 - Real.cosh (l 2) ^ 2 :=
  (strictTriangleIneq_iff_hyperGram_cosh_pos fun k ↦ edge_pos_of_strictTriangleIneq htri k).mp htri

private lemma isHyperTriAdmissible_of_strictTriangleIneq {l : Fin 3 → ℝ}
    (htri : ∀ k, l k < l (triNext k) + l (triPrev k)) :
    IsHyperTriAdmissible (fun _ ↦ 0) (fun k ↦ Real.cosh (l k) - 1) (fun _ ↦ 0) := by
  have hc_eq : ∀ k, hyperCoshEdgeLen (fun _ ↦ 0) (fun m ↦ Real.cosh (l m) - 1) (fun _ ↦ 0) k =
      Real.cosh (l k) := fun k ↦ by simp [hyperCoshEdgeLen_def]
  have hl_eq : hyperEdgeLen (fun _ ↦ 0) (fun m ↦ Real.cosh (l m) - 1) (fun _ ↦ 0) = l := by
    ext k; rw [hyperEdgeLen_def, hc_eq, Real.arcosh_cosh (edge_pos_of_strictTriangleIneq htri k).le]
  rw [isHyperTriAdmissible_iff]
  refine ⟨fun _ h ↦ absurd h zero_ne_one, fun k ↦ ?_, fun k ↦ by simpa [hl_eq] using htri k⟩
  rw [hc_eq]; exact (Real.one_lt_cosh).mpr (edge_pos_of_strictTriangleIneq htri k).ne'

/-- On any hyperbolic triangle satisfying the strict triangle inequalities, `hyperLengthAreaFactor`
is strictly positive. -/
theorem hyperLengthAreaFactor_pos {l : Fin 3 → ℝ}
    (htri : ∀ k, l k < l (triNext k) + l (triPrev k)) : 0 < hyperLengthAreaFactor l :=
  Real.sqrt_pos.mpr (hyperGram_cosh_pos_of_strictTriangleIneq htri)

private lemma one_sub_hyperLengthCosAngle_sq {l : Fin 3 → ℝ}
    (htri : ∀ k, l k < l (triNext k) + l (triPrev k)) (i : Fin 3) :
    1 - hyperLengthCosAngle l i ^ 2 =
      (1 + 2 * Real.cosh (l 0) * Real.cosh (l 1) * Real.cosh (l 2) -
        Real.cosh (l 0) ^ 2 - Real.cosh (l 1) ^ 2 - Real.cosh (l 2) ^ 2) /
      (Real.sinh (l (triNext i)) * Real.sinh (l (triPrev i))) ^ 2 := by
  have hs1 : Real.sinh (l (triNext i)) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (edge_pos_of_strictTriangleIneq htri (triNext i))).ne'
  have hs2 : Real.sinh (l (triPrev i)) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (edge_pos_of_strictTriangleIneq htri (triPrev i))).ne'
  rw [hyperLengthCosAngle_def, div_pow, one_sub_div (pow_ne_zero 2 (mul_ne_zero hs1 hs2))]
  congr 1
  have hid1 := Real.cosh_sq_sub_sinh_sq (l (triNext i))
  have hid2 := Real.cosh_sq_sub_sinh_sq (l (triPrev i))
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    triNext_zero, triPrev_zero, triNext_one, triPrev_one, triNext_two, triPrev_two] at hid1 hid2 ⊢
  · linear_combination -(Real.sinh (l 2) ^ 2) * hid1 - (Real.cosh (l 1) ^ 2 - 1) * hid2
  · linear_combination -(Real.sinh (l 0) ^ 2) * hid1 - (Real.cosh (l 2) ^ 2 - 1) * hid2
  · linear_combination -(Real.sinh (l 1) ^ 2) * hid1 - (Real.cosh (l 0) ^ 2 - 1) * hid2

lemma abs_hyperLengthCosAngle_lt_one {l : Fin 3 → ℝ}
    (htri : ∀ k, l k < l (triNext k) + l (triPrev k)) (i : Fin 3) :
    |hyperLengthCosAngle l i| < 1 := by
  rw [← sq_lt_one_iff_abs_lt_one]
  have hG := hyperGram_cosh_pos_of_strictTriangleIneq htri
  have hs1 := Real.sinh_pos_iff.mpr (edge_pos_of_strictTriangleIneq htri (triNext i))
  have hs2 := Real.sinh_pos_iff.mpr (edge_pos_of_strictTriangleIneq htri (triPrev i))
  have hp : 0 < 1 - hyperLengthCosAngle l i ^ 2 := by
    rw [one_sub_hyperLengthCosAngle_sq htri i]; positivity
  linarith

/-- Every interior angle of a hyperbolic triangle is strictly positive. -/
theorem hyperLengthAngle_pos {l : Fin 3 → ℝ}
    (htri : ∀ k, l k < l (triNext k) + l (triPrev k)) (i : Fin 3) :
    0 < hyperLengthAngle l i :=
  Real.arccos_pos.mpr (abs_lt.mp (abs_hyperLengthCosAngle_lt_one htri i)).2

/-- Every interior angle of a hyperbolic triangle is strictly less than $\pi$. -/
theorem hyperLengthAngle_lt_pi {l : Fin 3 → ℝ}
    (htri : ∀ k, l k < l (triNext k) + l (triPrev k)) (i : Fin 3) :
    hyperLengthAngle l i < Real.pi :=
  Real.arccos_lt_pi.mpr (abs_lt.mp (abs_hyperLengthCosAngle_lt_one htri i)).1

lemma cos_hyperLengthAngle {l : Fin 3 → ℝ}
    (htri : ∀ k, l k < l (triNext k) + l (triPrev k)) (i : Fin 3) :
    Real.cos (hyperLengthAngle l i) = hyperLengthCosAngle l i := by
  have habs := abs_lt.mp (abs_hyperLengthCosAngle_lt_one htri i)
  exact Real.cos_arccos habs.1.le habs.2.le

lemma sin_hyperLengthAngle {l : Fin 3 → ℝ}
    (htri : ∀ k, l k < l (triNext k) + l (triPrev k)) (i : Fin 3) :
    Real.sin (hyperLengthAngle l i) =
      hyperLengthAreaFactor l /
        (Real.sinh (l (triNext i)) * Real.sinh (l (triPrev i))) := by
  have hG := hyperGram_cosh_pos_of_strictTriangleIneq htri
  have hs1 := Real.sinh_pos_iff.mpr (edge_pos_of_strictTriangleIneq htri (triNext i))
  have hs2 := Real.sinh_pos_iff.mpr (edge_pos_of_strictTriangleIneq htri (triPrev i))
  rw [hyperLengthAngle_def, Real.sin_arccos, one_sub_hyperLengthCosAngle_sq htri i,
    Real.sqrt_div hG.le, Real.sqrt_sq (mul_pos hs1 hs2).le, hyperLengthAreaFactor_def]

/-- Hyperbolic sine-area identity $A(l) = \sinh l_{\mathrm{next}(i)} \sinh l_{\mathrm{prev}(i)}
\sin \alpha_i$ on any nondegenerate hyperbolic triangle. -/
theorem hyperLengthAreaFactor_eq_sinh_mul_sin {l : Fin 3 → ℝ}
    (htri : ∀ k, l k < l (triNext k) + l (triPrev k)) (i : Fin 3) :
    hyperLengthAreaFactor l =
      Real.sinh (l (triNext i)) * Real.sinh (l (triPrev i)) *
        Real.sin (hyperLengthAngle l i) := by
  have hs1 := (Real.sinh_pos_iff.mpr (edge_pos_of_strictTriangleIneq htri (triNext i))).ne'
  have hs2 := (Real.sinh_pos_iff.mpr (edge_pos_of_strictTriangleIneq htri (triPrev i))).ne'
  rw [sin_hyperLengthAngle htri i]
  field_simp

/-- Hyperbolic sine-area identity $A(l) = \sinh l_j \sinh l_k \sin \alpha_{\mathrm{other}(j, k)}$
for any two distinct edges `j ≠ k`. -/
theorem hyperLengthAreaFactor_eq_sinh_mul_sin_other {l : Fin 3 → ℝ}
    (htri : ∀ m, l m < l (triNext m) + l (triPrev m)) {j k : Fin 3} (hjk : j ≠ k) :
    hyperLengthAreaFactor l =
      Real.sinh (l j) * Real.sinh (l k) * Real.sin (hyperLengthAngle l (triOther j k)) := by
  rw [hyperLengthAreaFactor_eq_sinh_mul_sin htri (triOther j k)]
  have hcases : (triNext (triOther j k) = j ∧ triPrev (triOther j k) = k) ∨
      (triNext (triOther j k) = k ∧ triPrev (triOther j k) = j) := by
    revert hjk; fin_cases j <;> fin_cases k <;> decide
  rcases hcases with ⟨hn, hp⟩ | ⟨hn, hp⟩
  · rw [hn, hp]
  · rw [hn, hp]; ring

/-- Gauss–Bonnet angle-sum bound $\alpha_0 + \alpha_1 + \alpha_2 < \pi$ for edge lengths of a
nondegenerate hyperbolic triangle. -/
theorem hyperLengthAngle_sum_lt_pi {l : Fin 3 → ℝ}
    (htri : ∀ k, l k < l (triNext k) + l (triPrev k)) :
    ∑ i : Fin 3, hyperLengthAngle l i < Real.pi := by
  have hadm := isHyperTriAdmissible_of_strictTriangleIneq htri
  have hl_eq : hyperEdgeLen (fun _ ↦ 0) (fun m ↦ Real.cosh (l m) - 1) (fun _ ↦ 0) = l := by
    ext k
    rw [hyperEdgeLen_def]
    simp [hyperCoshEdgeLen_def, Real.arcosh_cosh (edge_pos_of_strictTriangleIneq htri k).le]
  have harea := hyperArea_pos hadm
  rw [hyperArea_def] at harea
  have hsum : ∑ i : Fin 3, hyperLengthAngle l i =
      ∑ i : Fin 3, hyperAngle (fun _ ↦ 0) (fun m ↦ Real.cosh (l m) - 1) (fun _ ↦ 0) i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hyperLengthAngle_hyperEdgeLen, hl_eq]
  linarith

/-- Jacobian matrix $J_\alpha(l) = \bigl(\frac{\partial \alpha_i}{\partial l_j}\bigr)_{i, j}$ of
the hyperbolic interior angles with respect to the edge lengths `l : Fin 3 → ℝ`. -/
noncomputable def hyperLengthJacobian (l : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun x ↦ hyperLengthAngle x i) l (Pi.single j 1)
lemma hyperLengthJacobian_def (l : Fin 3 → ℝ) :
    hyperLengthJacobian l =
      Matrix.of fun i j ↦ fderiv ℝ (fun x ↦ hyperLengthAngle x i) l (Pi.single j 1) := rfl
lemma hyperLengthJacobian_apply (l : Fin 3 → ℝ) (i j : Fin 3) :
    hyperLengthJacobian l i j = fderiv ℝ (fun x ↦ hyperLengthAngle x i) l (Pi.single j 1) := rfl

private lemma hasFDerivAt_hyperLengthAngle_zero {l : Fin 3 → ℝ}
    (htri : ∀ k, l k < l (triNext k) + l (triPrev k)) :
    let A := hyperLengthAreaFactor l
    let proj := fun a : Fin 3 ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) a
    HasFDerivAt (fun x ↦ hyperLengthAngle x 0)
      ((Real.sinh (l 0) / A) • proj 0 +
        (-(Real.sinh (l 0) * Real.cos (hyperLengthAngle l 2)) / A) • proj 1 +
        (-(Real.sinh (l 0) * Real.cos (hyperLengthAngle l 1)) / A) • proj 2) l := by
  intro A proj
  have hs1_pos := Real.sinh_pos_iff.mpr (edge_pos_of_strictTriangleIneq htri 1)
  have hs2_pos := Real.sinh_pos_iff.mpr (edge_pos_of_strictTriangleIneq htri 2)
  have hA_pos := hyperLengthAreaFactor_pos htri
  have hdc : ∀ a : Fin 3, HasFDerivAt (fun x : Fin 3 → ℝ ↦ Real.cosh (x a))
      (Real.sinh (l a) • proj a) l := fun a ↦ by
    convert (Real.hasDerivAt_cosh (l a)).comp_hasFDerivAt l (proj a).hasFDerivAt using 1
    ext h; simp [proj]
  have hds : ∀ a : Fin 3, HasFDerivAt (fun x : Fin 3 → ℝ ↦ Real.sinh (x a))
      (Real.cosh (l a) • proj a) l := fun a ↦ by
    convert (Real.hasDerivAt_sinh (l a)).comp_hasFDerivAt l (proj a).hasFDerivAt using 1
    ext h; simp [proj]
  have hd_cos := ((((hdc 1).fun_mul (hdc 2)).fun_sub (hdc 0)).fun_mul
    ((hasDerivAt_inv (mul_ne_zero hs1_pos.ne' hs2_pos.ne')).comp_hasFDerivAt l
      ((hds 1).fun_mul (hds 2)))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ show hyperLengthCosAngle x 0 = _ by
      simp only [hyperLengthCosAngle_def, triNext_zero, triPrev_zero, Function.comp_apply,
        div_eq_mul_inv])
  have habs := abs_lt.mp (abs_hyperLengthCosAngle_lt_one htri 0)
  have harccos := (Real.hasDerivAt_arccos habs.1.ne' habs.2.ne).comp_hasFDerivAt l hd_cos
  change HasFDerivAt (fun x ↦ hyperLengthAngle x 0) _ l at harccos
  refine harccos.congr_fderiv ?_
  ext h
  have hsin0 : Real.sqrt (1 - hyperLengthCosAngle l 0 ^ 2) =
      A / (Real.sinh (l 1) * Real.sinh (l 2)) := by
    rw [← Real.sin_arccos, ← hyperLengthAngle_def, sin_hyperLengthAngle htri 0,
      triNext_zero, triPrev_zero]
  rw [hsin0, cos_hyperLengthAngle htri 1, cos_hyperLengthAngle htri 2,
    hyperLengthCosAngle_def, hyperLengthCosAngle_def]
  simp only [proj, add_apply, smul_apply, sub_apply, ContinuousLinearMap.proj_apply,
    Function.comp_apply, smul_eq_mul, triNext_one, triPrev_one, triNext_two, triPrev_two]
  have hs0_ne : Real.sinh (l 0) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (edge_pos_of_strictTriangleIneq htri 0)).ne'
  have hs1_ne : Real.sinh (l 1) ≠ 0 := hs1_pos.ne'
  have hs2_ne : Real.sinh (l 2) ≠ 0 := hs2_pos.ne'
  have hA_ne : A ≠ 0 := hA_pos.ne'
  field_simp
  linear_combination
    h 1 * Real.cosh (l 2) * Real.sinh (l 2) * Real.cosh_sq_sub_sinh_sq (l 1) +
    h 2 * Real.cosh (l 1) * Real.sinh (l 1) * Real.cosh_sq_sub_sinh_sq (l 2)

/-- Fréchet differentiability and explicit derivative cosine law for `l ↦ hyperLengthAngle l i` on
any hyperbolic triangle satisfying the strict triangle inequalities. -/
theorem hasFDerivAt_hyperLengthAngle {l : Fin 3 → ℝ}
    (htri : ∀ k, l k < l (triNext k) + l (triPrev k)) (i : Fin 3) :
    let A := hyperLengthAreaFactor l
    let proj := fun a : Fin 3 ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) a
    HasFDerivAt (fun x ↦ hyperLengthAngle x i)
      ((Real.sinh (l i) / A) • proj i +
        (-(Real.sinh (l i) * Real.cos (hyperLengthAngle l (triPrev i))) / A) • proj (triNext i) +
        (-(Real.sinh (l i) * Real.cos (hyperLengthAngle l (triNext i))) / A) • proj (triPrev i))
      l := by
  intro A proj
  let σ : Equiv.Perm (Fin 3) := match i with
    | 0 => 1 | 1 => Equiv.swap 0 2 * Equiv.swap 0 1 | 2 => Equiv.swap 0 1 * Equiv.swap 0 2
  have htriσ : ∀ k, (l ∘ σ) k < (l ∘ σ) (triNext k) + (l ∘ σ) (triPrev k) := by
    intro k; simp only [Function.comp_apply]
    rcases unordered_triNext_triPrev_perm σ k with ⟨hn, hp⟩ | ⟨hn, hp⟩
    · rw [← hn, ← hp]; exact htri (σ k)
    · rw [← hn, ← hp, add_comm]; exact htri (σ k)
  let Lσ : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi fun a ↦ proj (σ a)
  have hcomp := (hasFDerivAt_hyperLengthAngle_zero htriσ).comp l Lσ.hasFDerivAt
  have hσ0 : σ 0 = i := by fin_cases i <;> decide
  have hσ1 : σ 1 = triNext i := by fin_cases i <;> decide
  have hσ2 : σ 2 = triPrev i := by fin_cases i <;> decide
  have hfun : ((fun x ↦ hyperLengthAngle x 0) ∘ Lσ) = (fun x ↦ hyperLengthAngle x i) := by
    ext x; change hyperLengthAngle (x ∘ σ) 0 = _; rw [hyperLengthAngle_perm, hσ0]
  rw [hfun] at hcomp
  refine hcomp.congr_fderiv ?_
  ext h
  simp only [A, Lσ, proj, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, Function.comp_apply,
    hyperLengthAreaFactor_perm, hyperLengthAngle_perm, hσ0, hσ1, hσ2, smul_eq_mul]

/-- Hyperbolic derivative cosine law (diagonal entry):
$\frac{\partial \alpha_i}{\partial l_i} = \frac{\sinh l_i}{A}$. -/
theorem fderiv_hyperLengthAngle_self {l : Fin 3 → ℝ}
    (htri : ∀ k, l k < l (triNext k) + l (triPrev k)) (i : Fin 3) :
    fderiv ℝ (fun x ↦ hyperLengthAngle x i) l (Pi.single i 1) =
      Real.sinh (l i) / hyperLengthAreaFactor l := by
  rw [(hasFDerivAt_hyperLengthAngle htri i).fderiv]
  simp [Pi.single_eq_of_ne (triNext_ne_self i), Pi.single_eq_of_ne (triPrev_ne_self i)]

/-- Hyperbolic derivative cosine law (off-diagonal entry): for `j ≠ i` with `k = triOther i j`,
$\frac{\partial \alpha_i}{\partial l_j} = \frac{-\sinh l_i \cos \alpha_k}{A}$. -/
theorem fderiv_hyperLengthAngle_of_ne {l : Fin 3 → ℝ}
    (htri : ∀ m, l m < l (triNext m) + l (triPrev m)) {i j : Fin 3} (hij : j ≠ i) :
    fderiv ℝ (fun x ↦ hyperLengthAngle x i) l (Pi.single j 1) =
      -(Real.sinh (l i) * Real.cos (hyperLengthAngle l (triOther i j))) /
        hyperLengthAreaFactor l := by
  rw [(hasFDerivAt_hyperLengthAngle htri i).fderiv]
  have hcases : (j = triNext i ∧ triOther i j = triPrev i) ∨
      (j = triPrev i ∧ triOther i j = triNext i) := by
    revert hij; fin_cases i <;> fin_cases j <;> decide
  rcases hcases with ⟨rfl, ho⟩ | ⟨rfl, ho⟩
  · rw [ho]
    simp [Pi.single_eq_of_ne (triNext_ne_self i).symm,
      Pi.single_eq_of_ne (triNext_ne_triPrev i).symm]
  · rw [ho]
    simp [Pi.single_eq_of_ne (triPrev_ne_self i).symm, Pi.single_eq_of_ne (triNext_ne_triPrev i)]

private lemma hasDerivAt_update_coord (x : Fin 3 → ℝ) (j : Fin 3) :
    HasDerivAt (Function.update x j) (Pi.single j 1) (x j) := by
  have hfun : Function.update x j = fun t ↦ x + (t - x j) • Pi.single j (1 : ℝ) := by
    ext t a
    by_cases ha : a = j
    · subst ha; simp
    · simp [Function.update_of_ne ha, Pi.single_eq_of_ne ha]
  rw [hfun]
  simpa using (((hasDerivAt_id (x j)).sub_const (x j)).smul_const
    (Pi.single j (1 : ℝ))).const_add x

/-- Coordinate 1D derivative form of $\frac{\partial \alpha_i}{\partial l_i} = \frac{\sinh l_i}{A}$
along `Function.update l i`. -/
theorem hasDerivAt_hyperLengthAngle_self {l : Fin 3 → ℝ}
    (htri : ∀ k, l k < l (triNext k) + l (triPrev k)) (i : Fin 3) :
    HasDerivAt (fun t ↦ hyperLengthAngle (Function.update l i t) i)
      (Real.sinh (l i) / hyperLengthAreaFactor l) (l i) := by
  have hf := hasFDerivAt_hyperLengthAngle htri i
  have hcomp := HasFDerivAt.comp_hasDerivAt (f := Function.update l i) (l i)
    (by simpa only [Function.update_eq_self] using hf) (hasDerivAt_update_coord l i)
  refine hcomp.congr_deriv ?_
  rw [← hf.fderiv, fderiv_hyperLengthAngle_self htri i]

/-- Coordinate 1D derivative form of
$\frac{\partial \alpha_i}{\partial l_j} = \frac{-\sinh l_i \cos \alpha_k}{A}$ (`j ≠ i`) along
`Function.update l j`. -/
theorem hasDerivAt_hyperLengthAngle_of_ne {l : Fin 3 → ℝ}
    (htri : ∀ m, l m < l (triNext m) + l (triPrev m)) {i j : Fin 3} (hij : j ≠ i) :
    HasDerivAt (fun t ↦ hyperLengthAngle (Function.update l j t) i)
      (-(Real.sinh (l i) * Real.cos (hyperLengthAngle l (triOther i j))) /
        hyperLengthAreaFactor l) (l j) := by
  have hf := hasFDerivAt_hyperLengthAngle htri i
  have hcomp := HasFDerivAt.comp_hasDerivAt (f := Function.update l j) (l j)
    (by simpa only [Function.update_eq_self] using hf) (hasDerivAt_update_coord l j)
  refine hcomp.congr_deriv ?_
  rw [← hf.fderiv, fderiv_hyperLengthAngle_of_ne htri hij]

lemma hyperLengthJacobian_diag {l : Fin 3 → ℝ}
    (htri : ∀ k, l k < l (triNext k) + l (triPrev k)) (i : Fin 3) :
    hyperLengthJacobian l i i = Real.sinh (l i) / hyperLengthAreaFactor l := by
  rw [hyperLengthJacobian_apply, fderiv_hyperLengthAngle_self htri i]

lemma hyperLengthJacobian_offDiag {l : Fin 3 → ℝ}
    (htri : ∀ m, l m < l (triNext m) + l (triPrev m)) {i j : Fin 3} (hij : i ≠ j) :
    hyperLengthJacobian l i j =
      -(Real.sinh (l i) * Real.cos (hyperLengthAngle l (triOther i j))) /
        hyperLengthAreaFactor l := by
  rw [hyperLengthJacobian_apply, fderiv_hyperLengthAngle_of_ne htri hij.symm]

/-! ### 2. Hyperbolic Vertex-Scaled Edge Lengths and Partial Derivatives -/

/-- Hyperbolic vertex-scaled edge length $l_k(u)$ opposite vertex `k : Fin 3` for initial metric
`ltilde : Fin 3 → ℝ` and conformal factor `u : Fin 3 → ℝ`, given by
$2\,\mathrm{arsinh}\bigl(\sinh(\widetilde{l}_k / 2)
e^{(u_{\mathrm{next}(k)} + u_{\mathrm{prev}(k)}) / 2}\bigr)$. -/
noncomputable def hyperScalingEdgeLenOf (ltilde u : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  2 * Real.arsinh (Real.sinh (ltilde k / 2) * Real.exp ((u (triNext k) + u (triPrev k)) / 2))
lemma hyperScalingEdgeLenOf_def (ltilde u : Fin 3 → ℝ) (k : Fin 3) :
    hyperScalingEdgeLenOf ltilde u k =
      2 * Real.arsinh (Real.sinh (ltilde k / 2) *
        Real.exp ((u (triNext k) + u (triPrev k)) / 2)) := rfl

/-- Exact hyperbolic vertex-scaling relation
$\sinh(l_k / 2) = \sinh(\widetilde{l}_k / 2)
e^{(u_{\mathrm{next}(k)} + u_{\mathrm{prev}(k)}) / 2}$. -/
@[simp, grind =] lemma sinh_half_hyperScalingEdgeLenOf (ltilde u : Fin 3 → ℝ) (k : Fin 3) :
    Real.sinh (hyperScalingEdgeLenOf ltilde u k / 2) =
      Real.sinh (ltilde k / 2) * Real.exp ((u (triNext k) + u (triPrev k)) / 2) := by
  rw [hyperScalingEdgeLenOf_def, mul_div_cancel_left₀ _ two_ne_zero, Real.sinh_arsinh]
@[simp, grind =] lemma hyperScalingEdgeLenOf_zero (ltilde : Fin 3 → ℝ) (k : Fin 3) :
    hyperScalingEdgeLenOf ltilde (fun _ ↦ 0) k = ltilde k := by
  simp [hyperScalingEdgeLenOf_def]; ring
@[simp, grind =] lemma hyperScalingEdgeLenOf_perm (σ : Equiv.Perm (Fin 3)) (ltilde u : Fin 3 → ℝ)
    (k : Fin 3) :
    hyperScalingEdgeLenOf (ltilde ∘ σ) (u ∘ σ) k = hyperScalingEdgeLenOf ltilde u (σ k) := by
  simp only [hyperScalingEdgeLenOf_def, Function.comp_apply]
  rcases unordered_triNext_triPrev_perm σ k with ⟨hn, hp⟩ | ⟨hn, hp⟩
  · rw [hn, hp]
  · rw [hn, hp, add_comm]

lemma hyperScalingEdgeLenOf_pos {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) (u : Fin 3 → ℝ)
    (k : Fin 3) : 0 < hyperScalingEdgeLenOf ltilde u k := by
  have hs : 0 < Real.sinh (ltilde k / 2) := Real.sinh_pos_iff.mpr (by linarith [hl k])
  rw [hyperScalingEdgeLenOf_def]
  exact mul_pos zero_lt_two (Real.arsinh_pos_iff.mpr (mul_pos hs (Real.exp_pos _)))

lemma cosh_hyperScalingEdgeLenOf (ltilde u : Fin 3 → ℝ) (k : Fin 3) :
    Real.cosh (hyperScalingEdgeLenOf ltilde u k) =
      hyperCoshEdgeLen (fun _ ↦ 0) (fun m ↦ 2 * Real.sinh (ltilde m / 2) ^ 2) u k := by
  set x := Real.arsinh (Real.sinh (ltilde k / 2) * Real.exp ((u (triNext k) + u (triPrev k)) / 2))
  have hcosh : Real.cosh (2 * x) = 1 + 2 * Real.sinh x ^ 2 := by
    rw [Real.cosh_two_mul]; linarith [Real.cosh_sq_sub_sinh_sq x]
  rw [hyperScalingEdgeLenOf_def, hcosh, Real.sinh_arsinh, hyperCoshEdgeLen_def]
  simp only [hyperVertexCosh_zero, hyperVertexSinh_zero, mul_pow, ← Real.exp_nat_mul,
    Nat.cast_ofNat]
  rw [show 2 * ((u (triNext k) + u (triPrev k)) / 2) = u (triNext k) + u (triPrev k) by ring,
    Real.exp_add]; ring

/-- For nonnegative initial edge lengths, `hyperScalingEdgeLenOf ltilde u` coincides with the
unified discrete conformal edge length `hyperEdgeLen (fun _ ↦ 0) (2 sinh²(ltilde / 2)) u`. -/
lemma hyperScalingEdgeLenOf_eq_hyperEdgeLen {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 ≤ ltilde k)
    (u : Fin 3 → ℝ) (k : Fin 3) :
    hyperScalingEdgeLenOf ltilde u k =
      hyperEdgeLen (fun _ ↦ 0) (fun m ↦ 2 * Real.sinh (ltilde m / 2) ^ 2) u k := by
  have hnonneg : 0 ≤ hyperScalingEdgeLenOf ltilde u k := by
    have hs : 0 ≤ Real.sinh (ltilde k / 2) := Real.sinh_nonneg_iff.mpr (by linarith [hl k])
    rw [hyperScalingEdgeLenOf_def]
    exact mul_nonneg zero_le_two (Real.arsinh_nonneg_iff.mpr (mul_nonneg hs (Real.exp_pos _).le))
  rw [hyperEdgeLen_def, ← cosh_hyperScalingEdgeLenOf, Real.arcosh_cosh hnonneg]

private lemma hyperTriStructCond_of_pos_ltilde {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k) :
    HyperTriStructCond (fun _ ↦ 0) (fun k ↦ 2 * Real.sinh (ltilde k / 2) ^ 2) := by
  refine HyperTriStructCond.of_mul_pos_and_face_nonneg (fun _ ↦ Or.inl rfl)
    (fun k ↦ ?_) (fun _ ↦ by positivity)
  have hs : 0 < Real.sinh (ltilde k / 2) := Real.sinh_pos_iff.mpr (by linarith [hl k])
  positivity

/-- For positive initial edge lengths `ltilde`, `IsHyperTriAdmissible` with `ε ≡ 0` and
`η k = 2 sinh²(ltilde k / 2)` is equivalent to the strict triangle inequalities for
`hyperScalingEdgeLenOf ltilde u`. -/
theorem isHyperTriAdmissible_iff_hyperScalingEdgeLenOf_lt {ltilde : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k) (u : Fin 3 → ℝ) :
    IsHyperTriAdmissible (fun _ ↦ 0) (fun k ↦ 2 * Real.sinh (ltilde k / 2) ^ 2) u ↔
      ∀ k, hyperScalingEdgeLenOf ltilde u k <
        hyperScalingEdgeLenOf ltilde u (triNext k) +
          hyperScalingEdgeLenOf ltilde u (triPrev k) := by
  have hstruct := hyperTriStructCond_of_pos_ltilde hl
  have hparam : HyperParamValid (fun _ ↦ 0) u := fun _ h ↦ absurd h zero_ne_one
  have heq : hyperEdgeLen (fun _ ↦ 0) (fun m ↦ 2 * Real.sinh (ltilde m / 2) ^ 2) u =
      hyperScalingEdgeLenOf ltilde u :=
    funext fun k ↦ (hyperScalingEdgeLenOf_eq_hyperEdgeLen (fun m ↦ (hl m).le) u k).symm
  rw [isHyperTriAdmissible_iff, and_iff_right hparam,
    and_iff_right (fun k ↦ hstruct.one_lt_hyperCoshEdgeLen hparam k), heq]

lemma hyperLengthAngle_hyperScalingEdgeLenOf_eq {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 ≤ ltilde k)
    (u : Fin 3 → ℝ) (i : Fin 3) :
    hyperLengthAngle (hyperScalingEdgeLenOf ltilde u) i =
      hyperAngle (fun _ ↦ 0) (fun k ↦ 2 * Real.sinh (ltilde k / 2) ^ 2) u i := by
  rw [show hyperScalingEdgeLenOf ltilde u =
      hyperEdgeLen (fun _ ↦ 0) (fun k ↦ 2 * Real.sinh (ltilde k / 2) ^ 2) u from
    funext (hyperScalingEdgeLenOf_eq_hyperEdgeLen hl u), hyperLengthAngle_hyperEdgeLen]

lemma hyperLengthAreaFactor_hyperScalingEdgeLenOf_eq (ltilde u : Fin 3 → ℝ) :
    hyperLengthAreaFactor (hyperScalingEdgeLenOf ltilde u) =
      Real.sqrt (hyperGramDet (fun _ ↦ 0) (fun k ↦ 2 * Real.sinh (ltilde k / 2) ^ 2) u) := by
  simp only [hyperLengthAreaFactor_def, hyperGramDet_def, cosh_hyperScalingEdgeLenOf]

/-- Jacobian matrix $J_l(\widetilde{l}, u) = \bigl(\frac{\partial l_i}{\partial u_j}\bigr)_{i, j}$
of the vertex-scaled hyperbolic edge lengths with respect to `u : Fin 3 → ℝ`. -/
noncomputable def hyperEdgeLenJacobian (ltilde u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun v ↦ hyperScalingEdgeLenOf ltilde v i) u (Pi.single j 1)
lemma hyperEdgeLenJacobian_def (ltilde u : Fin 3 → ℝ) :
    hyperEdgeLenJacobian ltilde u =
      Matrix.of fun i j ↦ fderiv ℝ (fun v ↦ hyperScalingEdgeLenOf ltilde v i) u (Pi.single j 1) :=
  rfl
lemma hyperEdgeLenJacobian_apply (ltilde u : Fin 3 → ℝ) (i j : Fin 3) :
    hyperEdgeLenJacobian ltilde u i j =
      fderiv ℝ (fun v ↦ hyperScalingEdgeLenOf ltilde v i) u (Pi.single j 1) := rfl

/-- Fréchet derivative of `v ↦ hyperScalingEdgeLenOf ltilde v i` at any `u : Fin 3 → ℝ`. -/
theorem hasFDerivAt_hyperScalingEdgeLenOf (ltilde u : Fin 3 → ℝ) (i : Fin 3) :
    let proj := fun a : Fin 3 ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) a
    HasFDerivAt (fun v ↦ hyperScalingEdgeLenOf ltilde v i)
      (Real.tanh (hyperScalingEdgeLenOf ltilde u i / 2) •
        (proj (triNext i) + proj (triPrev i))) u := by
  intro proj
  set g0 := Real.sinh (ltilde i / 2) * Real.exp ((u (triNext i) + u (triPrev i)) / 2)
  have hlin : HasFDerivAt (fun v : Fin 3 → ℝ ↦ (v (triNext i) + v (triPrev i)) / 2)
      ((1 / 2 : ℝ) • (proj (triNext i) + proj (triPrev i))) u := by
    convert (((proj (triNext i)).hasFDerivAt.add
      (proj (triPrev i)).hasFDerivAt).const_smul (1 / 2 : ℝ)) using 1
    ext v; simp [proj]; ring
  have hg : HasFDerivAt
      (fun v : Fin 3 → ℝ ↦ Real.sinh (ltilde i / 2) *
        Real.exp ((v (triNext i) + v (triPrev i)) / 2))
      ((g0 / 2) • (proj (triNext i) + proj (triPrev i))) u := by
    convert (hlin.exp.const_mul (Real.sinh (ltilde i / 2))) using 1
    ext h; simp only [g0, smul_apply, add_apply, smul_eq_mul]; ring
  have harsinh := ((Real.hasStrictDerivAt_arsinh g0).hasDerivAt.comp_hasFDerivAt u hg).const_mul 2
  change HasFDerivAt (fun v ↦ hyperScalingEdgeLenOf ltilde v i) _ u at harsinh
  refine harsinh.congr_fderiv ?_
  ext h
  have htanh : Real.tanh (hyperScalingEdgeLenOf ltilde u i / 2) =
      g0 / Real.sqrt (1 + g0 ^ 2) := by
    rw [hyperScalingEdgeLenOf_def, mul_div_cancel_left₀ _ two_ne_zero, Real.tanh_arsinh]
  rw [htanh]
  simp only [smul_apply, add_apply, smul_eq_mul]
  ring

/-- Partial derivative $\frac{\partial l_i}{\partial u_i} = 0$ of the vertex-scaled hyperbolic
edge length with respect to the opposite vertex conformal factor. -/
theorem fderiv_hyperScalingEdgeLenOf_self (ltilde u : Fin 3 → ℝ) (i : Fin 3) :
    fderiv ℝ (fun v ↦ hyperScalingEdgeLenOf ltilde v i) u (Pi.single i 1) = 0 := by
  rw [(hasFDerivAt_hyperScalingEdgeLenOf ltilde u i).fderiv]
  simp [Pi.single_eq_of_ne (triNext_ne_self i), Pi.single_eq_of_ne (triPrev_ne_self i)]

/-- Partial derivative $\frac{\partial l_i}{\partial u_j} = \tanh(l_i / 2)$ (`j ≠ i`) of the
vertex-scaled hyperbolic edge length with respect to an incident vertex conformal factor. -/
theorem fderiv_hyperScalingEdgeLenOf_of_ne (ltilde u : Fin 3 → ℝ) {i j : Fin 3} (hij : j ≠ i) :
    fderiv ℝ (fun v ↦ hyperScalingEdgeLenOf ltilde v i) u (Pi.single j 1) =
      Real.tanh (hyperScalingEdgeLenOf ltilde u i / 2) := by
  rw [(hasFDerivAt_hyperScalingEdgeLenOf ltilde u i).fderiv]
  have hcases : j = triNext i ∨ j = triPrev i := by
    revert hij; fin_cases i <;> fin_cases j <;> decide
  rcases hcases with rfl | rfl
  · simp [Pi.single_eq_of_ne (triNext_ne_triPrev i).symm]
  · simp [Pi.single_eq_of_ne (triNext_ne_triPrev i)]

/-- Coordinate 1D derivative form of $\frac{\partial l_i}{\partial u_i} = 0$ along
`Function.update u i`. -/
theorem hasDerivAt_hyperScalingEdgeLenOf_self (ltilde u : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun t ↦ hyperScalingEdgeLenOf ltilde (Function.update u i t) i) 0 (u i) := by
  have hf := hasFDerivAt_hyperScalingEdgeLenOf ltilde u i
  have hcomp := HasFDerivAt.comp_hasDerivAt (f := Function.update u i) (u i)
    (by simpa only [Function.update_eq_self] using hf) (hasDerivAt_update_coord u i)
  refine hcomp.congr_deriv ?_
  rw [← hf.fderiv, fderiv_hyperScalingEdgeLenOf_self]

/-- Coordinate 1D derivative form of $\frac{\partial l_i}{\partial u_j} = \tanh(l_i / 2)$ (`j ≠ i`)
along `Function.update u j`. -/
theorem hasDerivAt_hyperScalingEdgeLenOf_of_ne (ltilde u : Fin 3 → ℝ) {i j : Fin 3}
    (hij : j ≠ i) :
    HasDerivAt (fun t ↦ hyperScalingEdgeLenOf ltilde (Function.update u j t) i)
      (Real.tanh (hyperScalingEdgeLenOf ltilde u i / 2)) (u j) := by
  have hf := hasFDerivAt_hyperScalingEdgeLenOf ltilde u i
  have hcomp := HasFDerivAt.comp_hasDerivAt (f := Function.update u j) (u j)
    (by simpa only [Function.update_eq_self] using hf) (hasDerivAt_update_coord u j)
  refine hcomp.congr_deriv ?_
  rw [← hf.fderiv, fderiv_hyperScalingEdgeLenOf_of_ne ltilde u hij]

@[simp, grind =] lemma hyperEdgeLenJacobian_diag (ltilde u : Fin 3 → ℝ) (i : Fin 3) :
    hyperEdgeLenJacobian ltilde u i i = 0 := by
  rw [hyperEdgeLenJacobian_apply, fderiv_hyperScalingEdgeLenOf_self]

lemma hyperEdgeLenJacobian_offDiag (ltilde u : Fin 3 → ℝ) {i j : Fin 3} (hij : i ≠ j) :
    hyperEdgeLenJacobian ltilde u i j =
      Real.tanh (hyperScalingEdgeLenOf ltilde u i / 2) := by
  rw [hyperEdgeLenJacobian_apply, fderiv_hyperScalingEdgeLenOf_of_ne ltilde u hij.symm]

/-! ### 3. The Angle Jacobian Matrix $\Lambda^H_{ijk}$ and Explicit Entry Formulas -/

/-- Single-triangle hyperbolic vertex-scaling angle Jacobian matrix
$\Lambda^H_{ijk} = \bigl(\frac{\partial \alpha_i}{\partial u_j}\bigr)_{i, j \in \mathrm{Fin}\, 3}$
for initial edge lengths `ltilde : Fin 3 → ℝ` and conformal factor `u : Fin 3 → ℝ`. -/
noncomputable def hyperScalingJacobian (ltilde u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fun v ↦ hyperLengthAngle (hyperScalingEdgeLenOf ltilde v) i) u (Pi.single j 1)
lemma hyperScalingJacobian_def (ltilde u : Fin 3 → ℝ) :
    hyperScalingJacobian ltilde u = Matrix.of fun i j ↦
      fderiv ℝ (fun v ↦ hyperLengthAngle (hyperScalingEdgeLenOf ltilde v) i) u (Pi.single j 1) :=
  rfl
lemma hyperScalingJacobian_apply (ltilde u : Fin 3 → ℝ) (i j : Fin 3) :
    hyperScalingJacobian ltilde u i j =
      fderiv ℝ (fun v ↦ hyperLengthAngle (hyperScalingEdgeLenOf ltilde v) i) u (Pi.single j 1) :=
  rfl

/-- Direct identification of `hyperScalingJacobian ltilde u i j` with the directional Fréchet
derivative of
`DiscreteConformal.hyperAngle (fun _ ↦ 0) (fun k ↦ 2 * Real.sinh (ltilde k / 2) ^ 2)`. -/
theorem hyperScalingJacobian_apply_eq_fderiv_hyperAngle {ltilde : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k) (u : Fin 3 → ℝ) (i j : Fin 3) :
    hyperScalingJacobian ltilde u i j =
      fderiv ℝ (fun v ↦ hyperAngle (fun _ ↦ 0) (fun k ↦ 2 * Real.sinh (ltilde k / 2) ^ 2) v i)
        u (Pi.single j 1) := by
  rw [hyperScalingJacobian_apply]
  congr 2
  ext v
  exact hyperLengthAngle_hyperScalingEdgeLenOf_eq (fun k ↦ (hl k).le) v i

/-- On any admissible conformal factor `u` for positive initial edge lengths `ltilde`, each entry
of `hyperScalingJacobian ltilde u` equals `-hyperTriJacobian ... u i j`. -/
theorem hyperScalingJacobian_apply_eq_neg_hyperTriJacobian {ltilde u : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k)
    (hu : IsHyperTriAdmissible (fun _ ↦ 0) (fun k ↦ 2 * Real.sinh (ltilde k / 2) ^ 2) u)
    (i j : Fin 3) :
    hyperScalingJacobian ltilde u i j =
      -hyperTriJacobian (fun _ ↦ 0) (fun k ↦ 2 * Real.sinh (ltilde k / 2) ^ 2) u i j := by
  rw [hyperScalingJacobian_apply_eq_fderiv_hyperAngle hl u i j,
    (hasFDerivAt_hyperAngle (fun _ ↦ Or.inl rfl) hu i).fderiv, hyperAngleFDeriv_apply,
    dotProduct_single, mul_one]

/-- Matrix identity $\Lambda^H_{ijk}(u) = -L_{\triangle}^H(0, 2\sinh^2(\widetilde{l}/2), u)$ on
admissible conformal factors for positive initial edge lengths. -/
theorem hyperScalingJacobian_eq_neg_hyperTriJacobian {ltilde u : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k)
    (hu : IsHyperTriAdmissible (fun _ ↦ 0) (fun k ↦ 2 * Real.sinh (ltilde k / 2) ^ 2) u) :
    hyperScalingJacobian ltilde u =
      -hyperTriJacobian (fun _ ↦ 0) (fun k ↦ 2 * Real.sinh (ltilde k / 2) ^ 2) u := by
  ext i j
  rw [Matrix.neg_apply, hyperScalingJacobian_apply_eq_neg_hyperTriJacobian hl hu i j]

/-- Fréchet derivative of `v ↦ hyperLengthAngle (hyperScalingEdgeLenOf ltilde v) i` in terms of
the rows of `hyperScalingJacobian ltilde u`. -/
theorem hasFDerivAt_hyperLengthAngle_hyperScalingEdgeLenOf {ltilde u : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k)
    (hu : IsHyperTriAdmissible (fun _ ↦ 0) (fun k ↦ 2 * Real.sinh (ltilde k / 2) ^ 2) u)
    (i : Fin 3) :
    HasFDerivAt (fun v ↦ hyperLengthAngle (hyperScalingEdgeLenOf ltilde v) i)
      (∑ j : Fin 3, hyperScalingJacobian ltilde u i j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) u := by
  have hf := hasFDerivAt_hyperAngle (ε := fun _ ↦ 0)
    (η := fun k ↦ 2 * Real.sinh (ltilde k / 2) ^ 2) (fun _ ↦ Or.inl rfl) hu i
  have hfun : (fun v ↦ hyperAngle (fun _ ↦ 0) (fun k ↦ 2 * Real.sinh (ltilde k / 2) ^ 2) v i) =
      (fun v ↦ hyperLengthAngle (hyperScalingEdgeLenOf ltilde v) i) :=
    funext fun v ↦ (hyperLengthAngle_hyperScalingEdgeLenOf_eq (fun k ↦ (hl k).le) v i).symm
  rw [hfun] at hf
  refine hf.congr_fderiv ?_
  ext h
  rw [hyperAngleFDeriv_apply, dotProduct]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, hyperScalingJacobian_apply_eq_neg_hyperTriJacobian hl hu, neg_mul,
    Finset.sum_neg_distrib]

private lemma hyperEdgeWeight_zero_eq {ltilde u : Fin 3 → ℝ}
    (hu : IsHyperTriAdmissible (fun _ ↦ 0) (fun m ↦ 2 * Real.sinh (ltilde m / 2) ^ 2) u)
    (k : Fin 3) :
    let l := hyperScalingEdgeLenOf ltilde u
    hyperEdgeWeight (fun _ ↦ 0) (fun m ↦ 2 * Real.sinh (ltilde m / 2) ^ 2) u k =
      (Real.cosh (l (triNext k)) + Real.cosh (l (triPrev k)) - Real.cosh (l k) - 1) /
        (hyperLengthAreaFactor l * (Real.cosh (l k) + 1)) := by
  intro l
  have hparam : HyperParamValid (fun _ ↦ 0) u := fun _ h ↦ absurd h zero_ne_one
  rw [hyperEdgeWeight_def, hyperEdgeWeightNum_eq_cosLaw (fun _ ↦ Or.inl rfl) hparam k]
  dsimp only
  simp only [hyperVertexCosh_zero, ← cosh_hyperScalingEdgeLenOf,
    ← hyperLengthAreaFactor_hyperScalingEdgeLenOf_eq]
  have hck_gt : 1 < Real.cosh (l k) := by
    rw [cosh_hyperScalingEdgeLenOf]; exact hu.2.1 k
  have hsub_ne : Real.cosh (l k) - 1 ≠ 0 := by linarith
  have hadd_ne : Real.cosh (l k) + 1 ≠ 0 := by linarith
  have hA_ne : hyperLengthAreaFactor l ≠ 0 := by
    rw [hyperLengthAreaFactor_hyperScalingEdgeLenOf_eq]
    exact (Real.sqrt_pos.mpr hu.hyperGramDet_pos).ne'
  rw [show 1 * (Real.cosh (l k) * Real.cosh (l (triNext k)) - Real.cosh (l (triPrev k))) +
        1 * (Real.cosh (l k) * Real.cosh (l (triPrev k)) - Real.cosh (l (triNext k))) +
        1 * (1 - Real.cosh (l k) ^ 2) =
      (Real.cosh (l k) - 1) *
        (Real.cosh (l (triNext k)) + Real.cosh (l (triPrev k)) - Real.cosh (l k) - 1) by ring,
    show (Real.cosh (l k) ^ 2 - 1) * hyperLengthAreaFactor l =
      (Real.cosh (l k) - 1) * (hyperLengthAreaFactor l * (Real.cosh (l k) + 1)) by ring,
    mul_div_mul_left _ _ hsub_ne]

/-- Off-diagonal entry formula for the hyperbolic angle Jacobian: for `i ≠ j` and
`k = triOther i j`,
$\frac{\partial \alpha_i}{\partial u_j} =
\frac{\cosh l_i + \cosh l_j - \cosh l_k - 1}{A (\cosh l_k + 1)}$. -/
theorem hyperScalingJacobian_offDiag {ltilde u : Fin 3 → ℝ}
    (hl : ∀ m, 0 < ltilde m)
    (hu : IsHyperTriAdmissible (fun _ ↦ 0) (fun m ↦ 2 * Real.sinh (ltilde m / 2) ^ 2) u)
    {i j : Fin 3} (hij : i ≠ j) :
    let l := hyperScalingEdgeLenOf ltilde u
    hyperScalingJacobian ltilde u i j =
      (Real.cosh (l i) + Real.cosh (l j) - Real.cosh (l (triOther i j)) - 1) /
        (hyperLengthAreaFactor l * (Real.cosh (l (triOther i j)) + 1)) := by
  intro l
  rw [hyperScalingJacobian_apply_eq_neg_hyperTriJacobian hl hu i j,
    hyperTriJacobian_offDiag _ _ _ hij, neg_neg, hyperEdgeWeight_zero_eq hu (triOther i j)]
  have hcases : (triNext (triOther i j) = i ∧ triPrev (triOther i j) = j) ∨
      (triNext (triOther i j) = j ∧ triPrev (triOther i j) = i) := by
    revert hij; fin_cases i <;> fin_cases j <;> decide
  rcases hcases with ⟨hn, hp⟩ | ⟨hn, hp⟩
  · rw [hn, hp]
  · rw [hn, hp, add_comm (Real.cosh (l j)) (Real.cosh (l i))]

/-- Diagonal entry formula for the hyperbolic angle Jacobian: with `j = triNext i` and
`k = triPrev i`,
$\frac{\partial \alpha_i}{\partial u_i} =
\frac{\cosh^2 l_j + \cosh^2 l_k - 2 \cosh l_i \cosh l_j \cosh l_k +
(1 - \cosh l_i)(\cosh l_j + \cosh l_k)}{A (1 + \cosh l_j)(1 + \cosh l_k)}$. -/
theorem hyperScalingJacobian_diag {ltilde u : Fin 3 → ℝ}
    (hl : ∀ m, 0 < ltilde m)
    (hu : IsHyperTriAdmissible (fun _ ↦ 0) (fun m ↦ 2 * Real.sinh (ltilde m / 2) ^ 2) u)
    (i : Fin 3) :
    let l := hyperScalingEdgeLenOf ltilde u
    let j := triNext i
    let k := triPrev i
    hyperScalingJacobian ltilde u i i =
      (Real.cosh (l j) ^ 2 + Real.cosh (l k) ^ 2 -
          2 * Real.cosh (l i) * Real.cosh (l j) * Real.cosh (l k) +
          (1 - Real.cosh (l i)) * (Real.cosh (l j) + Real.cosh (l k))) /
        (hyperLengthAreaFactor l * (1 + Real.cosh (l j)) * (1 + Real.cosh (l k))) := by
  intro l j k
  rw [hyperScalingJacobian_apply_eq_neg_hyperTriJacobian hl hu i i, hyperTriJacobian_diag,
    hyperEdgeWeight_zero_eq hu j, hyperEdgeWeight_zero_eq hu k,
    ← cosh_hyperScalingEdgeLenOf, ← cosh_hyperScalingEdgeLenOf]
  dsimp only [l, j, k]
  rw [triNext_triNext, triPrev_triNext, triNext_triPrev, triPrev_triPrev]
  set ci := Real.cosh (hyperScalingEdgeLenOf ltilde u i)
  set cj := Real.cosh (hyperScalingEdgeLenOf ltilde u (triNext i))
  set ck := Real.cosh (hyperScalingEdgeLenOf ltilde u (triPrev i))
  set A := hyperLengthAreaFactor (hyperScalingEdgeLenOf ltilde u)
  have hcj_pos : 0 < 1 + cj := by
    linarith [Real.cosh_pos (hyperScalingEdgeLenOf ltilde u (triNext i))]
  have hck_pos : 0 < 1 + ck := by
    linarith [Real.cosh_pos (hyperScalingEdgeLenOf ltilde u (triPrev i))]
  have hcj_ne : cj + 1 ≠ 0 := by linarith
  have hck_ne : ck + 1 ≠ 0 := by linarith
  have hcj_ne' : 1 + cj ≠ 0 := hcj_pos.ne'
  have hck_ne' : 1 + ck ≠ 0 := hck_pos.ne'
  have hA_ne : A ≠ 0 := by
    rw [show A = hyperLengthAreaFactor (hyperScalingEdgeLenOf ltilde u) from rfl,
      hyperLengthAreaFactor_hyperScalingEdgeLenOf_eq]
    exact (Real.sqrt_pos.mpr hu.hyperGramDet_pos).ne'
  field_simp
  ring

/-- Symmetry of the hyperbolic angle Jacobian matrix $\Lambda^H_{ijk}$ on admissible conformal
factors for positive initial edge lengths. -/
theorem hyperScalingJacobian_isSymm {ltilde u : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k)
    (hu : IsHyperTriAdmissible (fun _ ↦ 0) (fun k ↦ 2 * Real.sinh (ltilde k / 2) ^ 2) u) :
    (hyperScalingJacobian ltilde u).IsSymm := by
  rw [hyperScalingJacobian_eq_neg_hyperTriJacobian hl hu]
  exact (hyperTriJacobian_isSymm _ _ _).neg

lemma hyperScalingJacobian_symm_apply {ltilde u : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k)
    (hu : IsHyperTriAdmissible (fun _ ↦ 0) (fun k ↦ 2 * Real.sinh (ltilde k / 2) ^ 2) u)
    (i j : Fin 3) :
    hyperScalingJacobian ltilde u i j = hyperScalingJacobian ltilde u j i :=
  (hyperScalingJacobian_isSymm hl hu).apply j i

/-! ### 4. Chain-Rule Matrix Factorizations, Determinants, and Basepoint Evaluation -/

/-- Symmetric cosine Gram-type matrix $\Phi(\alpha) \in M_3(\mathbb{R})$ with $-1$ on the diagonal
and $\cos \alpha_{\mathrm{other}(i, j)}$ off the diagonal. -/
noncomputable def hyperPhiMatrix (α : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then -1 else Real.cos (α (triOther i j))
lemma hyperPhiMatrix_def (α : Fin 3 → ℝ) :
    hyperPhiMatrix α = Matrix.of fun i j ↦ if i = j then -1 else Real.cos (α (triOther i j)) := rfl
lemma hyperPhiMatrix_apply (α : Fin 3 → ℝ) (i j : Fin 3) :
    hyperPhiMatrix α i j = if i = j then -1 else Real.cos (α (triOther i j)) := rfl
@[simp, grind =] lemma hyperPhiMatrix_diag (α : Fin 3 → ℝ) (i : Fin 3) :
    hyperPhiMatrix α i i = -1 := by simp [hyperPhiMatrix_apply]
lemma hyperPhiMatrix_offDiag (α : Fin 3 → ℝ) {i j : Fin 3} (hij : i ≠ j) :
    hyperPhiMatrix α i j = Real.cos (α (triOther i j)) := by simp [hyperPhiMatrix_apply, hij]
lemma hyperPhiMatrix_isSymm (α : Fin 3 → ℝ) : (hyperPhiMatrix α).IsSymm := by
  ext i j; rw [Matrix.transpose_apply, hyperPhiMatrix_apply, hyperPhiMatrix_apply]
  by_cases hij : j = i
  · subst hij; simp
  · simp [hij, Ne.symm hij, triOther_comm]

/-- Off-diagonal vertex-edge incidence matrix $\mathcal{R} \in M_3(\mathbb{R})$ with $0$ on the
diagonal and $1$ off the diagonal. -/
def hyperRMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1
lemma hyperRMatrix_def : hyperRMatrix = Matrix.of fun i j ↦ if i = j then 0 else 1 := rfl
lemma hyperRMatrix_apply (i j : Fin 3) : hyperRMatrix i j = if i = j then 0 else 1 := rfl
@[simp, grind =] lemma hyperRMatrix_diag (i : Fin 3) : hyperRMatrix i i = 0 := by
  simp [hyperRMatrix_apply]
lemma hyperRMatrix_offDiag {i j : Fin 3} (hij : i ≠ j) : hyperRMatrix i j = 1 := by
  simp [hyperRMatrix_apply, hij]
lemma hyperRMatrix_isSymm : hyperRMatrix.IsSymm := by
  ext i j; rw [Matrix.transpose_apply, hyperRMatrix_apply, hyperRMatrix_apply]
  by_cases hij : j = i
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- Matrix factorization $J_\alpha(l) = -\frac{1}{A(l)} \mathrm{diag}(\sinh l_0, \sinh l_1,
\sinh l_2) \Phi(\alpha(l))$ of the angle-to-length Jacobian on any hyperbolic triangle. -/
theorem hyperLengthJacobian_eq_mul_hyperPhiMatrix {l : Fin 3 → ℝ}
    (htri : ∀ k, l k < l (triNext k) + l (triPrev k)) :
    hyperLengthJacobian l =
      -(1 / hyperLengthAreaFactor l) •
        (Matrix.diagonal (fun i ↦ Real.sinh (l i)) * hyperPhiMatrix (hyperLengthAngle l)) := by
  ext i j
  rw [Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [hyperLengthJacobian_diag htri i, hyperPhiMatrix_diag]; ring
  · rw [hyperLengthJacobian_offDiag htri hij, hyperPhiMatrix_offDiag _ hij]; ring

/-- Matrix factorization $J_l(\widetilde{l}, u) = \mathrm{diag}(\tanh(l_0 / 2), \tanh(l_1 / 2),
\tanh(l_2 / 2)) \mathcal{R}$ of the length-to-conformal-factor Jacobian. -/
theorem hyperEdgeLenJacobian_eq_mul_hyperRMatrix (ltilde u : Fin 3 → ℝ) :
    hyperEdgeLenJacobian ltilde u =
      Matrix.diagonal (fun i ↦ Real.tanh (hyperScalingEdgeLenOf ltilde u i / 2)) *
        hyperRMatrix := by
  ext i j
  rw [Matrix.diagonal_mul]
  by_cases hij : i = j
  · subst hij
    rw [hyperEdgeLenJacobian_diag, hyperRMatrix_diag, mul_zero]
  · rw [hyperEdgeLenJacobian_offDiag _ _ hij, hyperRMatrix_offDiag hij, mul_one]

/-- Multivariable chain-rule matrix factorization $\Lambda^H(\widetilde{l}, u) =
J_\alpha(l(u)) \cdot J_l(\widetilde{l}, u)$ on admissible conformal factors for positive initial
edge lengths. -/
theorem hyperScalingJacobian_eq_mul {ltilde u : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k)
    (hu : IsHyperTriAdmissible (fun _ ↦ 0) (fun k ↦ 2 * Real.sinh (ltilde k / 2) ^ 2) u) :
    hyperScalingJacobian ltilde u =
      hyperLengthJacobian (hyperScalingEdgeLenOf ltilde u) * hyperEdgeLenJacobian ltilde u := by
  have htri := (isHyperTriAdmissible_iff_hyperScalingEdgeLenOf_lt hl u).mp hu
  let proj := fun a : Fin 3 ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) a
  let glin : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi fun k ↦
    Real.tanh (hyperScalingEdgeLenOf ltilde u k / 2) • (proj (triNext k) + proj (triPrev k))
  have hg : HasFDerivAt (hyperScalingEdgeLenOf ltilde) glin u :=
    hasFDerivAt_pi.mpr fun k ↦ hasFDerivAt_hyperScalingEdgeLenOf ltilde u k
  ext i j
  have hf := hasFDerivAt_hyperLengthAngle htri i
  have hcomp := hf.comp u hg
  rw [hyperScalingJacobian_apply]
  change fderiv ℝ ((fun x ↦ hyperLengthAngle x i) ∘ hyperScalingEdgeLenOf ltilde) u
      (Pi.single j 1) = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, Matrix.mul_apply]
  have hvec : glin (Pi.single j 1) =
      ∑ k : Fin 3, hyperEdgeLenJacobian ltilde u k j • Pi.single k (1 : ℝ) := by
    ext m
    rw [Finset.sum_apply]
    simp only [glin, ContinuousLinearMap.pi_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      hyperEdgeLenJacobian_apply, (hasFDerivAt_hyperScalingEdgeLenOf ltilde u m).fderiv]
    rfl
  rw [← hf.fderiv, hvec, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm, hyperLengthJacobian_apply]

/-- Polynomial expansion $\det \Phi(\alpha) = -1 + \cos^2 \alpha_0 + \cos^2 \alpha_1 +
\cos^2 \alpha_2 + 2 \cos \alpha_0 \cos \alpha_1 \cos \alpha_2$. -/
lemma det_hyperPhiMatrix_eq_sum_cos (α : Fin 3 → ℝ) :
    (hyperPhiMatrix α).det =
      -1 + Real.cos (α 0) ^ 2 + Real.cos (α 1) ^ 2 + Real.cos (α 2) ^ 2 +
        2 * Real.cos (α 0) * Real.cos (α 1) * Real.cos (α 2) := by
  simp only [Matrix.det_fin_three, hyperPhiMatrix_apply, ↓reduceIte, Fin.isValue,
    (by decide : (0 : Fin 3) ≠ 1), (by decide : (1 : Fin 3) ≠ 0),
    (by decide : (0 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 0),
    (by decide : (1 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 1),
    show triOther 0 1 = 2 from rfl, show triOther 1 0 = 2 from rfl,
    show triOther 0 2 = 1 from rfl, show triOther 2 0 = 1 from rfl,
    show triOther 1 2 = 0 from rfl, show triOther 2 1 = 0 from rfl]
  ring

private lemma two_mul_cos_half_add_mul_cos_half_sub (a b : ℝ) :
    2 * Real.cos ((a + b) / 2) * Real.cos ((a - b) / 2) = Real.cos a + Real.cos b := by
  have h1 := Real.cos_add ((a + b) / 2) ((a - b) / 2)
  have h2 := Real.cos_sub ((a + b) / 2) ((a - b) / 2)
  rw [show (a + b) / 2 + (a - b) / 2 = a by ring] at h1
  rw [show (a + b) / 2 - (a - b) / 2 = b by ring] at h2
  linarith

/-- Half-angle cosine product identity for $\det \Phi(\alpha)$:
$\det \Phi(\alpha) = 4 \cos\frac{\alpha_0 + \alpha_1 - \alpha_2}{2}
\cos\frac{\alpha_0 - \alpha_1 + \alpha_2}{2}
\cos\frac{\alpha_0 + \alpha_1 + \alpha_2}{2}
\cos\frac{\alpha_0 - \alpha_1 - \alpha_2}{2}$. -/
theorem det_hyperPhiMatrix_eq (α : Fin 3 → ℝ) :
    (hyperPhiMatrix α).det =
      4 * Real.cos ((α 0 + α 1 - α 2) / 2) * Real.cos ((α 0 - α 1 + α 2) / 2) *
        Real.cos ((α 0 + α 1 + α 2) / 2) * Real.cos ((α 0 - α 1 - α 2) / 2) := by
  rw [det_hyperPhiMatrix_eq_sum_cos]
  have h1 := two_mul_cos_half_add_mul_cos_half_sub (α 0) (α 1 - α 2)
  have h2 := two_mul_cos_half_add_mul_cos_half_sub (α 0) (α 1 + α 2)
  rw [show (α 0 + (α 1 - α 2)) / 2 = (α 0 + α 1 - α 2) / 2 by ring,
      show (α 0 - (α 1 - α 2)) / 2 = (α 0 - α 1 + α 2) / 2 by ring] at h1
  rw [show (α 0 + (α 1 + α 2)) / 2 = (α 0 + α 1 + α 2) / 2 by ring,
      show (α 0 - (α 1 + α 2)) / 2 = (α 0 - α 1 - α 2) / 2 by ring] at h2
  rw [show 4 * Real.cos ((α 0 + α 1 - α 2) / 2) * Real.cos ((α 0 - α 1 + α 2) / 2) *
        Real.cos ((α 0 + α 1 + α 2) / 2) * Real.cos ((α 0 - α 1 - α 2) / 2) =
      (2 * Real.cos ((α 0 + α 1 - α 2) / 2) * Real.cos ((α 0 - α 1 + α 2) / 2)) *
        (2 * Real.cos ((α 0 + α 1 + α 2) / 2) * Real.cos ((α 0 - α 1 - α 2) / 2)) by ring,
    h1, h2, Real.cos_sub, Real.cos_add]
  linear_combination (1 - Real.cos (α 2) ^ 2) * Real.sin_sq_add_cos_sq (α 1) +
    Real.sin (α 1) ^ 2 * Real.sin_sq_add_cos_sq (α 2)

/-- Positivity of $\det \Phi(\alpha)$ whenever $\alpha_0, \alpha_1, \alpha_2 > 0$ and
$\alpha_0 + \alpha_1 + \alpha_2 < \pi$. -/
theorem det_hyperPhiMatrix_pos_of_angles {α : Fin 3 → ℝ}
    (hpos : ∀ i, 0 < α i) (hsum : α 0 + α 1 + α 2 < Real.pi) :
    0 < (hyperPhiMatrix α).det := by
  have h0 := hpos 0; have h1 := hpos 1; have h2 := hpos 2
  rw [det_hyperPhiMatrix_eq]
  have hc1 : 0 < Real.cos ((α 0 + α 1 - α 2) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hc2 : 0 < Real.cos ((α 0 - α 1 + α 2) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hc3 : 0 < Real.cos ((α 0 + α 1 + α 2) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hc4 : 0 < Real.cos ((α 0 - α 1 - α 2) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  positivity

/-- Positivity of $\det \Phi(\alpha(l))$ for any hyperbolic triangle with edge lengths satisfying
the strict triangle inequalities. -/
theorem det_hyperPhiMatrix_hyperLengthAngle_pos {l : Fin 3 → ℝ}
    (htri : ∀ k, l k < l (triNext k) + l (triPrev k)) :
    0 < (hyperPhiMatrix (hyperLengthAngle l)).det := by
  refine det_hyperPhiMatrix_pos_of_angles (hyperLengthAngle_pos htri) ?_
  simpa [Fin.sum_univ_three] using hyperLengthAngle_sum_lt_pi htri

/-- Positivity of $\det \Phi(\alpha(l(u)))$ for any admissible hyperbolic conformal factor `u` and
positive initial edge lengths `ltilde`. -/
theorem det_hyperPhiMatrix_pos {ltilde u : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k)
    (hu : IsHyperTriAdmissible (fun _ ↦ 0) (fun k ↦ 2 * Real.sinh (ltilde k / 2) ^ 2) u) :
    0 < (hyperPhiMatrix (hyperLengthAngle (hyperScalingEdgeLenOf ltilde u))).det :=
  det_hyperPhiMatrix_hyperLengthAngle_pos
    ((isHyperTriAdmissible_iff_hyperScalingEdgeLenOf_lt hl u).mp hu)

/-- Exact determinant $\det \mathcal{R} = 2$ of the incidence matrix `hyperRMatrix`. -/
@[simp, grind =] theorem det_hyperRMatrix_eq : hyperRMatrix.det = 2 := by
  simp [Matrix.det_fin_three, hyperRMatrix_apply]
  norm_num

/-- Strict negativity $\det J_\alpha(l) < 0$ of the angle-to-length Jacobian determinant on any
nondegenerate hyperbolic triangle. -/
theorem det_hyperLengthJacobian_neg {l : Fin 3 → ℝ}
    (htri : ∀ k, l k < l (triNext k) + l (triPrev k)) :
    (hyperLengthJacobian l).det < 0 := by
  rw [hyperLengthJacobian_eq_mul_hyperPhiMatrix htri, Matrix.det_smul, Fintype.card_fin,
    Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_three]
  have hA := hyperLengthAreaFactor_pos htri
  have hs0 := Real.sinh_pos_iff.mpr (edge_pos_of_strictTriangleIneq htri 0)
  have hs1 := Real.sinh_pos_iff.mpr (edge_pos_of_strictTriangleIneq htri 1)
  have hs2 := Real.sinh_pos_iff.mpr (edge_pos_of_strictTriangleIneq htri 2)
  have hΦ := det_hyperPhiMatrix_hyperLengthAngle_pos htri
  have hpow : (-(1 / hyperLengthAreaFactor l)) ^ 3 < 0 := by
    rw [show (-(1 / hyperLengthAreaFactor l)) ^ 3 = -((1 / hyperLengthAreaFactor l) ^ 3) by ring]
    exact neg_lt_zero.mpr (by positivity)
  exact mul_neg_of_neg_of_pos hpow (by positivity)

/-- Strict positivity $\det J_l(\widetilde{l}, u) > 0$ of the edge-length Jacobian determinant for
positive initial edge lengths `ltilde`. -/
theorem det_hyperEdgeLenJacobian_pos {ltilde : Fin 3 → ℝ} (hl : ∀ k, 0 < ltilde k)
    (u : Fin 3 → ℝ) :
    0 < (hyperEdgeLenJacobian ltilde u).det := by
  rw [hyperEdgeLenJacobian_eq_mul_hyperRMatrix, Matrix.det_mul, Matrix.det_diagonal,
    det_hyperRMatrix_eq, Fin.prod_univ_three]
  have ht : ∀ k : Fin 3, 0 < Real.tanh (hyperScalingEdgeLenOf ltilde u k / 2) := fun k ↦ by
    have hpos : 0 < hyperScalingEdgeLenOf ltilde u k / 2 :=
      half_pos (hyperScalingEdgeLenOf_pos hl u k)
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hpos) (Real.cosh_pos _)
  have h0 := ht 0; have h1 := ht 1; have h2 := ht 2
  positivity

/-- Strict negativity $\det \Lambda^H_{ijk} < 0$ of the hyperbolic angle Jacobian determinant on
admissible conformal factors for positive initial edge lengths. -/
theorem det_hyperScalingJacobian_neg {ltilde u : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k)
    (hu : IsHyperTriAdmissible (fun _ ↦ 0) (fun k ↦ 2 * Real.sinh (ltilde k / 2) ^ 2) u) :
    (hyperScalingJacobian ltilde u).det < 0 := by
  have htri := (isHyperTriAdmissible_iff_hyperScalingEdgeLenOf_lt hl u).mp hu
  rw [hyperScalingJacobian_eq_mul hl hu, Matrix.det_mul]
  exact mul_neg_of_neg_of_pos (det_hyperLengthJacobian_neg htri)
    (det_hyperEdgeLenJacobian_pos hl u)

/-- Nonsingularity (`IsUnit` of determinant) of `hyperScalingJacobian ltilde u` on admissible
conformal factors for positive initial edge lengths. -/
theorem isUnit_det_hyperScalingJacobian {ltilde u : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k)
    (hu : IsHyperTriAdmissible (fun _ ↦ 0) (fun k ↦ 2 * Real.sinh (ltilde k / 2) ^ 2) u) :
    IsUnit (hyperScalingJacobian ltilde u).det :=
  isUnit_iff_ne_zero.mpr (det_hyperScalingJacobian_neg hl hu).ne

/-- Admissibility of the equilateral reference point $p = (\widetilde{l}, u) =
((1, 1, 1), (0, 0, 0))$ in the parameterized admissible space $\Omega^H_{ijk}$. -/
theorem isHyperTriAdmissible_equilateral_one_zero :
    IsHyperTriAdmissible (fun _ ↦ 0) (fun _ ↦ 2 * Real.sinh ((1 : ℝ) / 2) ^ 2) (fun _ ↦ 0) := by
  rw [isHyperTriAdmissible_iff_hyperScalingEdgeLenOf_lt (fun _ ↦ zero_lt_one)]
  intro k
  simp

/-- Explicit evaluation of $\Lambda^H_{ijk}$ at the equilateral basepoint
$p = ((1, 1, 1), (0, 0, 0))$:
$\Lambda^H_{ijk}(p) = \frac{-(\cosh 1 - 1)}{A(1, 1, 1)(1 + \cosh 1)}
\bigl(2\cosh 1 \text{ on diagonal, } -1 \text{ off diagonal}\bigr)$. -/
theorem hyperScalingJacobian_equilateral_one_zero :
    hyperScalingJacobian (fun _ ↦ 1) (fun _ ↦ 0) =
      ((-(Real.cosh 1 - 1)) /
          (hyperLengthAreaFactor (fun _ ↦ 1) * (1 + Real.cosh 1))) •
        Matrix.of fun i j : Fin 3 ↦ if i = j then 2 * Real.cosh 1 else -1 := by
  have hl : ∀ k : Fin 3, 0 < (1 : ℝ) := fun _ ↦ zero_lt_one
  have hu := isHyperTriAdmissible_equilateral_one_zero
  have hl_eq : hyperScalingEdgeLenOf (fun _ ↦ 1) (fun _ ↦ 0) = fun _ ↦ 1 := by
    ext k; simp
  have hc_pos : 1 + Real.cosh (1 : ℝ) ≠ 0 := by linarith [Real.cosh_pos (1 : ℝ)]
  have hA_ne : hyperLengthAreaFactor (fun _ ↦ 1) ≠ 0 :=
    (hyperLengthAreaFactor_pos (l := fun _ ↦ 1) (by intro k; norm_num)).ne'
  ext i j
  rw [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [hyperScalingJacobian_diag hl hu i]
    simp only [hl_eq, ↓reduceIte]
    field_simp
    ring
  · rw [hyperScalingJacobian_offDiag hl hu hij]
    simp only [hl_eq, hij, ↓reduceIte]
    field_simp
    ring

/-- Direct strict negative definiteness (`(-Λ^H(p)).PosDef`) of the hyperbolic angle Jacobian at
the equilateral basepoint $p = ((1, 1, 1), (0, 0, 0))$. -/
theorem neg_hyperScalingJacobian_equilateral_one_zero_posDef :
    (-hyperScalingJacobian (fun _ ↦ 1) (fun _ ↦ 0)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(hyperScalingJacobian_isSymm (fun _ ↦ zero_lt_one)
      isHyperTriAdmissible_equilateral_one_zero).neg, fun v hv ↦ ?_⟩
  simp only [star_trivial]
  rw [hyperScalingJacobian_equilateral_one_zero]
  have hc_gt : 1 < Real.cosh (1 : ℝ) := Real.one_lt_cosh.mpr one_ne_zero
  have hA_pos : 0 < hyperLengthAreaFactor (fun _ ↦ 1) :=
    hyperLengthAreaFactor_pos (by intro k; norm_num)
  set c := (Real.cosh 1 - 1) / (hyperLengthAreaFactor (fun _ ↦ 1) * (1 + Real.cosh 1))
  have hc_pos : 0 < c := by
    have : 0 < Real.cosh (1 : ℝ) - 1 := by linarith
    have : 0 < 1 + Real.cosh (1 : ℝ) := by linarith
    positivity
  have hv_sq : 0 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    by_contra! hle
    exact hv (funext fun i ↦ by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply] <;>
        nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)])
  have hquad : dotProduct v ((-((-(Real.cosh 1 - 1) /
          (hyperLengthAreaFactor (fun _ ↦ 1) * (1 + Real.cosh 1))) •
        Matrix.of fun i j : Fin 3 ↦ if i = j then 2 * Real.cosh 1 else -1)) *ᵥ v) =
      c * (2 * (Real.cosh 1 - 1) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) +
        (v 0 - v 1) ^ 2 + (v 1 - v 2) ^ 2 + (v 2 - v 0) ^ 2) := by
    simp only [c, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.neg_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ↓reduceIte, Fin.isValue,
      (by decide : (0 : Fin 3) ≠ 1), (by decide : (1 : Fin 3) ≠ 0),
      (by decide : (0 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 0),
      (by decide : (1 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 1)]
    ring
  rw [hquad]
  have h1 : 0 < Real.cosh (1 : ℝ) - 1 := by linarith
  positivity

/-! ### 5. Negative Definiteness of $\Lambda^H_{ijk}$ on Admissible Conformal Factors -/

/-- Strict negative definiteness of the single-triangle hyperbolic vertex-scaling angle Jacobian
(`(-hyperScalingJacobian ltilde u).PosDef`) for all positive initial edge lengths `ltilde` and
admissible conformal factors `u`. -/
theorem neg_hyperScalingJacobian_posDef {ltilde u : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k)
    (hu : IsHyperTriAdmissible (fun _ ↦ 0) (fun k ↦ 2 * Real.sinh (ltilde k / 2) ^ 2) u) :
    (-hyperScalingJacobian ltilde u).PosDef := by
  rw [hyperScalingJacobian_eq_neg_hyperTriJacobian hl hu, neg_neg]
  exact hyperTriJacobian_posDef (hyperTriStructCond_of_pos_ltilde hl) hu

/-- Negative-definite quadratic form inequality $v^T \Lambda^H_{ijk}(u) v < 0$ for every nonzero
vector `v : Fin 3 → ℝ` on admissible hyperbolic conformal factors. -/
theorem hyperScalingJacobian_quadForm_neg {ltilde u v : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k)
    (hu : IsHyperTriAdmissible (fun _ ↦ 0) (fun k ↦ 2 * Real.sinh (ltilde k / 2) ^ 2) u)
    (hv : v ≠ 0) :
    dotProduct v ((hyperScalingJacobian ltilde u) *ᵥ v) < 0 := by
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp
    (neg_hyperScalingJacobian_posDef hl hu)).2 hv
  simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, Left.neg_pos_iff] at hpos
  exact hpos

/-- Hermitian symmetry of `hyperScalingJacobian ltilde u` over `ℝ` on admissible conformal factors
for positive initial edge lengths. -/
lemma hyperScalingJacobian_isHermitian {ltilde u : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k)
    (hu : IsHyperTriAdmissible (fun _ ↦ 0) (fun k ↦ 2 * Real.sinh (ltilde k / 2) ^ 2) u) :
    (hyperScalingJacobian ltilde u).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hyperScalingJacobian_isSymm hl hu

/-- Every eigenvalue of the symmetric hyperbolic angle Jacobian matrix
`hyperScalingJacobian ltilde u` is strictly negative on admissible conformal factors for positive
initial edge lengths. -/
theorem hyperScalingJacobian_eigenvalues_neg {ltilde u : Fin 3 → ℝ}
    (hl : ∀ k, 0 < ltilde k)
    (hu : IsHyperTriAdmissible (fun _ ↦ 0) (fun k ↦ 2 * Real.sinh (ltilde k / 2) ^ 2) u)
    {hsym : (hyperScalingJacobian ltilde u).IsHermitian} (i : Fin 3) :
    hsym.eigenvalues i < 0 := by
  rw [hsym.eigenvalues_eq i]
  simp only [star_trivial, RCLike.re_to_real]
  have hne : (⇑(hsym.eigenvectorBasis i) : Fin 3 → ℝ) ≠ 0 := by
    intro h0
    have hnorm := hsym.eigenvectorBasis.orthonormal.1 i
    have hz : hsym.eigenvectorBasis i = 0 := by ext a; exact congrFun h0 a
    rw [hz, norm_zero] at hnorm
    exact zero_ne_one hnorm
  exact hyperScalingJacobian_quadForm_neg hl hu hne

end Papers.arxiv_2204_08172
