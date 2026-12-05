module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Zhang, Shashank Vatedka, "Multiple
   Packing:Lower Bounds via Infinite Constellations", arXiv:2211.04407,
   https://arxiv.org/abs/2211.04407, DOI: https://doi.org/10.1109/tit.2023.3260950. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04407.Radius

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Centering Quadratic Form and Helmert Matrix

This module formalizes the centering quadratic form and orthogonal Helmert matrix from Section 8
(lines 1299–1420) of Yihan Zhang and Shashank Vatedka, *Multiple Packing: Lower Bounds via
Infinite Constellations* (`arXiv:2211.04407`,
`multipack-ppp-journal-mod2.tex`). The orthogonal change of
variables, fiber bounds, and Laplace asymptotic (Section 8, lines 1421–1508) live in
`Papers/arxiv_2211_04407/HelmertLaplace.lean`.

## Mathematical overview

1. **Centering quadratic form $g$ and matrix $A = I_L - \frac{1}{L} J_L$ (`\eqref{eqn:def-g}`)**:
   - Coordinate decomposition
     $L\,\overline{\mathrm{rad}}^2(x) = \sum_{j=1}^n g(x_1(j), \dots, x_L(j))$
     (`\eqref{eqn:apply-avg-rad-alternative}`–`\eqref{eqn:avg-rad-bd-g}`).
   - Quadratic-form identity $g(\vec{t}) = \vec{t}^\top A \vec{t}$, off-diagonal expansion,
     symmetry $A^\top = A$, idempotency $A^2 = A$, and singularity $\det A = 0$ ($L \ge 1$).
2. **Eigenvector matrix $P$, diagonal matrix $D$, and Helmert matrix $U$ (`\eqref{eqn:matrix-u}`)**:
   - Explicit non-orthogonal eigenbasis $P$ satisfying $A P = P D$ and
     $\det P \in \mathbb{R}^\times$.
   - Explicit orthogonal Helmert matrix $U$ satisfying $U^\top U = I_L = U U^\top$, $|\det U| = 1$,
     $U^\top A U = D$, $A = U D U^\top$, and $g(U y) = \sum_{i < L - 1} y_i^2$ ($L \ge 1$).

## Main declarations

- `Papers.arxiv_2211_04407.centeringQuadForm`,
  `Papers.arxiv_2211_04407.centeringQuadForm_nonneg`,
  `Papers.arxiv_2211_04407.centeringMatrix`,
  `Papers.arxiv_2211_04407.listAvgRadSq_mul_eq_sum_centeringQuadForm`,
  `Papers.arxiv_2211_04407.centeringQuadForm_eq_dotProduct_centeringMatrix`,
  `Papers.arxiv_2211_04407.centeringQuadForm_eq_offDiag`,
  `Papers.arxiv_2211_04407.centeringMatrix_transpose`,
  `Papers.arxiv_2211_04407.centeringMatrix_mul_self`,
  `Papers.arxiv_2211_04407.det_centeringMatrix`
- `Papers.arxiv_2211_04407.centeringEigenvectorMatrix`,
  `Papers.arxiv_2211_04407.centeringDiagMatrix`,
  `Papers.arxiv_2211_04407.centeringMatrix_mul_eigenvectorMatrix`,
  `Papers.arxiv_2211_04407.isUnit_det_centeringEigenvectorMatrix`,
  `Papers.arxiv_2211_04407.helmertMatrix`,
  `Papers.arxiv_2211_04407.helmertMatrix_transpose_mul_self`,
  `Papers.arxiv_2211_04407.helmertMatrix_mul_transpose_self`,
  `Papers.arxiv_2211_04407.helmertMatrix_mem_orthogonalGroup`,
  `Papers.arxiv_2211_04407.abs_det_helmertMatrix`,
  `Papers.arxiv_2211_04407.helmertMatrix_transpose_mul_centeringMatrix_mul`,
  `Papers.arxiv_2211_04407.centeringMatrix_eq_helmertMatrix_mul_diag`,
  `Papers.arxiv_2211_04407.centeringQuadForm_helmertMatrix_mulVec`

## Source correspondence

- `\eqref{eqn:apply-avg-rad-alternative}`–`\eqref{eqn:avg-rad-bd-g}`:
  `centeringQuadForm`, `listAvgRadSq_mul_eq_sum_centeringQuadForm`
- `\eqref{eqn:def-g}`–`\eqref{eqn:ppp-to-bound-clean}`:
  `centeringMatrix`, `centeringQuadForm_eq_dotProduct_centeringMatrix`,
  `centeringQuadForm_eq_offDiag`, `centeringMatrix_transpose`, `centeringMatrix_mul_self`,
  `det_centeringMatrix`
- Eigendecomposition & `\eqref{eqn:matrix-u}`:
  `centeringEigenvectorMatrix`, `centeringDiagMatrix`, `centeringMatrix_mul_eigenvectorMatrix`,
  `isUnit_det_centeringEigenvectorMatrix`, `helmertMatrix`,
  `helmertMatrix_transpose_mul_self`, `helmertMatrix_mul_transpose_self`,
  `helmertMatrix_mem_orthogonalGroup`, `abs_det_helmertMatrix`,
  `helmertMatrix_transpose_mul_centeringMatrix_mul`, `centeringMatrix_eq_helmertMatrix_mul_diag`,
  `centeringQuadForm_helmertMatrix_mulVec`

## Formalization Notes

None for the matrix algebra in this module; see `Papers/arxiv_2211_04407/QuadFormLDP.lean` and
`README.md#formalization-notes` for Lemma .
-/

public section

noncomputable section

namespace Papers.arxiv_2211_04407

open Asymptotics Filter MeasureTheory Metric Real Set Topology
open scoped BigOperators Matrix

/-! ### 1. Centering Quadratic Form and Centering Matrix -/

section CenteringQuadForm

/-- The centering quadratic form $g(t_1, \dots, t_L) = \sum_{i=1}^L t_i^2 -
\frac{1}{L}\left(\sum_{i=1}^L t_i\right)^2$ (`\eqref{eqn:def-g}`). -/
def centeringQuadForm {L : ℕ} (t : Fin L → ℝ) : ℝ :=
  (∑ i : Fin L, t i ^ 2) - (L : ℝ)⁻¹ * (∑ i : Fin L, t i) ^ 2

/-- Definitional unfolding of `centeringQuadForm`. -/
theorem centeringQuadForm_def {L : ℕ} (t : Fin L → ℝ) :
    centeringQuadForm t =
      (∑ i : Fin L, t i ^ 2) - (L : ℝ)⁻¹ * (∑ i : Fin L, t i) ^ 2 := by rfl

/-- `centeringQuadForm` is nonnegative for every $L$ and $t : \mathrm{Fin}\,L \to \mathbb{R}$. -/
theorem centeringQuadForm_nonneg {L : ℕ} (t : Fin L → ℝ) : 0 ≤ centeringQuadForm t := by
  rw [centeringQuadForm_def]
  by_cases hL : L = 0
  · subst hL
    simp
  · have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL)
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin L))) (f := t)
    simp only [Finset.card_univ, Fintype.card_fin] at hcs
    have h1 := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hL_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hL_pos.ne', one_mul] at h1
    linarith

/-- The centering matrix $A = I_L - \frac{1}{L} J_L \in \mathbb{R}^{L \times L}$
(`\eqref{eqn:def-g}`). -/
def centeringMatrix (L : ℕ) : Matrix (Fin L) (Fin L) ℝ :=
  1 - (L : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ 1)

/-- Definitional unfolding of `centeringMatrix`. -/
theorem centeringMatrix_def (L : ℕ) :
    centeringMatrix L = 1 - (L : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ 1) := by rfl

/-- Coordinatewise decomposition of `listAvgRadSq` into coordinate centering quadratic forms
(`\eqref{eqn:apply-avg-rad-alternative}`–`\eqref{eqn:avg-rad-bd-g}`):
for $L \ge 1$ and $x : \mathrm{Fin}\,L \to \mathbb{R}^n$,
$L\,\overline{\mathrm{rad}}^2(x) = \sum_{j=1}^n g(x_1(j), \dots, x_L(j))$. -/
theorem listAvgRadSq_mul_eq_sum_centeringQuadForm {n L : ℕ} (hL : 1 ≤ L)
    (x : Fin L → EuclideanSpace ℝ (Fin n)) :
    (L : ℝ) * listAvgRadSq x = ∑ j : Fin n, centeringQuadForm (fun i : Fin L ↦ x i j) := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  rw [listAvgRadSq_eq_mean_norm_sq_sub_centroid_norm_sq hL, mul_sub]
  rw [← mul_assoc, mul_inv_cancel₀ hL_pos.ne', one_mul]
  have hnorm_sq : ∀ i : Fin L, ‖x i‖ ^ 2 = ∑ j : Fin n, (x i j) ^ 2 := fun i ↦ by
    simpa [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq (x i)
  have hcent_sq : ‖listCentroid x‖ ^ 2 =
      ∑ j : Fin n, ((L : ℝ)⁻¹ * ∑ i : Fin L, x i j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, listCentroid_apply]
  simp_rw [hnorm_sq, hcent_sq]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [centeringQuadForm_def, mul_pow, inv_pow]
  field_simp [hL_pos.ne']

/-- Quadratic-form identity $g(t) = t^\top A t$ (`\eqref{eqn:def-g}`). -/
theorem centeringQuadForm_eq_dotProduct_centeringMatrix {L : ℕ} (t : Fin L → ℝ) :
    centeringQuadForm t = dotProduct t ((centeringMatrix L).mulVec t) := by
  rw [centeringQuadForm_def, centeringMatrix_def]
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul]
  have hdot : dotProduct t t = ∑ i : Fin L, t i ^ 2 := by
    simp [dotProduct, sq]
  have hJ : dotProduct t ((Matrix.of (fun _ _ : Fin L ↦ (1 : ℝ))).mulVec t) =
      (∑ i : Fin L, t i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul]
    rw [sq, Finset.sum_mul]
  rw [hdot, hJ]

/-- Off-diagonal expansion of `centeringQuadForm` (`\eqref{eqn:def-g}`):
$g(t) = \left(1 - \frac{1}{L}\right) \sum_i t_i^2 -
\frac{2}{L} \sum_{i < j} t_i t_j$. -/
theorem centeringQuadForm_eq_offDiag {L : ℕ} (t : Fin L → ℝ) :
    centeringQuadForm t =
      (1 - (L : ℝ)⁻¹) * (∑ i : Fin L, t i ^ 2) -
        2 * (L : ℝ)⁻¹ *
          ∑ i : Fin L, ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ i < j), t i * t j := by
  rw [centeringQuadForm_def]
  have hsq : (∑ i : Fin L, t i) ^ 2 =
      (∑ i : Fin L, t i ^ 2) +
        2 * ∑ i : Fin L, ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ i < j), t i * t j := by
    have hprod : (∑ i : Fin L, t i) ^ 2 = ∑ i : Fin L, ∑ j : Fin L, t i * t j := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    have hpart : ∀ i : Fin L, (∑ j : Fin L, t i * t j) =
        t i ^ 2 +
          (∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ i < j), t i * t j) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j < i), t i * t j) := fun i ↦ by
      have hsplit : (Finset.univ : Finset (Fin L)) =
          insert i ((Finset.univ.filter (fun j : Fin L ↦ i < j)) ∪
            (Finset.univ.filter (fun j : Fin L ↦ j < i))) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
          true_and, true_iff]
        rcases lt_trichotomy j i with h1 | rfl | h2
        · exact Or.inr (Or.inr h1)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl h2)
      have hdisj1 : i ∉ (Finset.univ.filter (fun j : Fin L ↦ i < j)) ∪
          (Finset.univ.filter (fun j : Fin L ↦ j < i)) := by
        simp
      have hdisj2 : Disjoint (Finset.univ.filter (fun j : Fin L ↦ i < j))
          (Finset.univ.filter (fun j : Fin L ↦ j < i)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
        exact (hj1.trans hj2).false
      conv_lhs => rw [hsplit, Finset.sum_insert hdisj1, Finset.sum_union hdisj2]
      rw [sq]
      ring
    rw [hprod]
    simp_rw [hpart, Finset.sum_add_distrib]
    have hswap : (∑ i : Fin L, ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j < i), t i * t j) =
        ∑ i : Fin L, ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ i < j), t i * t j := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp_all [mul_comm]
    rw [hswap]
    ring
  rw [hsq]
  ring

/-- Symmetry of the centering matrix: $(A)^\top = A$. -/
@[simp]
theorem centeringMatrix_transpose (L : ℕ) : (centeringMatrix L)ᵀ = centeringMatrix L := by
  ext i j
  simp [centeringMatrix_def, Matrix.one_apply, eq_comm]

/-- Idempotency of the centering matrix: $A^2 = A$ for $L \ge 1$. -/
theorem centeringMatrix_mul_self {L : ℕ} (hL : 1 ≤ L) :
    centeringMatrix L * centeringMatrix L = centeringMatrix L := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  rw [centeringMatrix_def, sub_mul, one_mul, mul_sub, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.mul_apply, Matrix.of_apply, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring_nf
  have hinv : (L : ℝ) * (L : ℝ)⁻¹ ^ 2 = (L : ℝ)⁻¹ := by
    field_simp [hL_pos.ne']
  linarith

/-- Singularity of the centering matrix: $\det A = 0$ for $L \ge 1$
(since $A \mathbf{1} = 0$). -/
theorem det_centeringMatrix {L : ℕ} (hL : 1 ≤ L) : (centeringMatrix L).det = 0 := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun _ ↦ 1, ?_, ?_⟩
  · intro h
    have h0 := congrFun h ⟨0, hL⟩
    simp at h0
  · ext i
    simp [centeringMatrix_def, Matrix.mulVec, dotProduct, Finset.sum_sub_distrib,
      Matrix.one_apply, Finset.mem_univ, mul_inv_cancel₀ hL_pos.ne']

end CenteringQuadForm

/-! ### 2. Eigenvector Matrix P, Diagonal Matrix D, and Helmert Matrix U -/

section HelmertMatrix

/-- The non-orthogonal eigenvector matrix $P \in \mathbb{R}^{L \times L}$ (lines 1360–1366):
column $L - 1$ is the all-ones vector, and column $c$ ($c < L - 1$) has $-1$ at row $0$,
$+1$ at row $L - 1 - c$, and $0$ elsewhere. -/
def centeringEigenvectorMatrix (L : ℕ) : Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of fun r c ↦
    if c.1 + 1 = L then 1
    else if r.1 = 0 then -1
    else if r.1 + c.1 + 1 = L then 1
    else 0

/-- Definitional unfolding of `centeringEigenvectorMatrix`. -/
theorem centeringEigenvectorMatrix_def (L : ℕ) :
    centeringEigenvectorMatrix L = Matrix.of fun r c ↦
      if c.1 + 1 = L then 1
      else if r.1 = 0 then -1
      else if r.1 + c.1 + 1 = L then 1
      else 0 := by rfl

/-- The diagonal eigenvalue matrix $D = \mathrm{diag}(1, \dots, 1, 0) \in \mathbb{R}^{L \times L}$
(lines 1370–1375). -/
def centeringDiagMatrix (L : ℕ) : Matrix (Fin L) (Fin L) ℝ :=
  Matrix.diagonal fun i : Fin L ↦ if i.1 + 1 = L then 0 else 1

/-- Definitional unfolding of `centeringDiagMatrix`. -/
theorem centeringDiagMatrix_def (L : ℕ) :
    centeringDiagMatrix L =
      Matrix.diagonal fun i : Fin L ↦ if i.1 + 1 = L then 0 else 1 := by rfl

/-- Column sums of `centeringEigenvectorMatrix`: $L$ on the last column and $0$ on all other
columns ($L \ge 2$). -/
private lemma sum_col_centeringEigenvectorMatrix {L : ℕ} (hL : 2 ≤ L) (c : Fin L) :
    ∑ r : Fin L, centeringEigenvectorMatrix L r c = if c.1 + 1 = L then (L : ℝ) else 0 := by
  simp_rw [centeringEigenvectorMatrix_def, Matrix.of_apply]
  by_cases hc : c.1 + 1 = L
  · simp [hc]
  · have hc_lt : c.1 + 1 < L := lt_of_le_of_ne c.2 hc
    let r₀ : Fin L := ⟨0, by omega⟩
    let r₁ : Fin L := ⟨L - 1 - c.1, by omega⟩
    have hr₁_ne0 : r₁ ≠ r₀ := by
      intro h0
      have hval := congrArg Fin.val h0
      change L - 1 - c.1 = 0 at hval
      omega
    have hr₁_cond : r₁.1 + c.1 + 1 = L := by dsimp [r₁]; omega
    let f : Fin L → ℝ := fun r ↦
      if r.1 = 0 then -1
      else if r.1 + c.1 + 1 = L then 1
      else 0
    have hsplit : (∑ r : Fin L, f r) =
        f r₀ + f r₁ + ∑ r ∈ (Finset.univ.erase r₀).erase r₁, f r := by
      have h1 := (Finset.add_sum_erase Finset.univ f (Finset.mem_univ r₀)).symm
      have h2 := (Finset.add_sum_erase (Finset.univ.erase r₀) f
        (Finset.mem_erase.mpr ⟨hr₁_ne0, Finset.mem_univ r₁⟩)).symm
      linarith
    simp only [hc, ↓reduceIte]
    change (∑ r : Fin L, f r) = 0
    rw [hsplit]
    have h0_val : f r₀ = -1 := by simp [f, r₀]
    have hr₁_val : f r₁ = 1 := by
      have h0' : r₁.1 ≠ 0 := by intro h; exact hr₁_ne0 (Fin.ext h)
      simp [f, h0', hr₁_cond]
    have hrest : ∑ r ∈ (Finset.univ.erase r₀).erase r₁, f r = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr1 : r ≠ r₁ := (Finset.mem_erase.mp hr).1
      have hr0 : r ≠ r₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      have h0' : r.1 ≠ 0 := fun h ↦ hr0 (Fin.ext h)
      have hr₁' : r.1 + c.1 + 1 ≠ L := fun h ↦ hr1 (Fin.ext (by dsimp [r₁]; omega))
      simp [f, h0', hr₁']
    rw [h0_val, hr₁_val, hrest]
    ring

/-- Eigenvector relation $A P = P D$ for $L \ge 2$. -/
theorem centeringMatrix_mul_eigenvectorMatrix {L : ℕ} (hL : 2 ≤ L) :
    centeringMatrix L * centeringEigenvectorMatrix L =
      centeringEigenvectorMatrix L * centeringDiagMatrix L := by
  have hL_pos : (0 : ℝ) < L := by positivity
  rw [centeringMatrix_def, sub_mul, one_mul, Matrix.smul_mul, centeringDiagMatrix_def]
  ext r c
  rw [Matrix.mul_diagonal]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply,
    smul_eq_mul, one_mul]
  rw [sum_col_centeringEigenvectorMatrix hL c]
  by_cases hc : c.1 + 1 = L
  · simp [hc, centeringEigenvectorMatrix_def, inv_mul_cancel₀ hL_pos.ne']
  · simp [hc]

/-- Invertibility of $P$: $\det P$ is a unit for $L \ge 1$. -/
theorem isUnit_det_centeringEigenvectorMatrix {L : ℕ} (hL : 1 ≤ L) :
    IsUnit (centeringEigenvectorMatrix L).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hlast_zero : ∀ i : Fin L, i.1 ≠ 0 →
      v ⟨L - 1 - i.1, by omega⟩ + v ⟨L - 1, by omega⟩ = 0 := fun i hi0 ↦ by
    have hrow := congrFun hv_zero i
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct] at hrow
    let c₀ : Fin L := ⟨L - 1 - i.1, by omega⟩
    let cL : Fin L := ⟨L - 1, by omega⟩
    have hc₀_ne : c₀ ≠ cL := by
      intro heq
      have h1 := congrArg Fin.val heq
      dsimp [c₀, cL] at h1
      omega
    let f : Fin L → ℝ := fun c ↦ centeringEigenvectorMatrix L i c * v c
    have hsplit : (∑ c : Fin L, f c) =
        f cL + f c₀ + ∑ c ∈ (Finset.univ.erase cL).erase c₀, f c := by
      have h1 := (Finset.add_sum_erase Finset.univ f (Finset.mem_univ cL)).symm
      have h2 := (Finset.add_sum_erase (Finset.univ.erase cL) f
        (Finset.mem_erase.mpr ⟨hc₀_ne, Finset.mem_univ c₀⟩)).symm
      linarith
    have hcL_val : centeringEigenvectorMatrix L i cL = 1 := by
      rw [centeringEigenvectorMatrix_def, Matrix.of_apply]
      have h : cL.1 + 1 = L := by dsimp [cL]; omega
      simp [h]
    have hc₀_val : centeringEigenvectorMatrix L i c₀ = 1 := by
      rw [centeringEigenvectorMatrix_def, Matrix.of_apply]
      have h1 : c₀.1 + 1 ≠ L := by dsimp [c₀]; omega
      have h2 : i.1 + c₀.1 + 1 = L := by dsimp [c₀]; omega
      simp [h1, hi0, h2]
    have hrest : ∑ c ∈ (Finset.univ.erase cL).erase c₀, f c = 0 := by
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      have hc1 : c ≠ c₀ := (Finset.mem_erase.mp hc).1
      have hc2 : c ≠ cL := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      have h1 : c.1 + 1 ≠ L := fun h ↦ hc2 (Fin.ext (by dsimp [cL]; omega))
      have h2 : i.1 + c.1 + 1 ≠ L := fun h ↦ hc1 (Fin.ext (by dsimp [c₀]; omega))
      dsimp [f]
      rw [centeringEigenvectorMatrix_def, Matrix.of_apply]
      simp [h1, hi0, h2]
    change (∑ c : Fin L, f c) = 0 at hrow
    rw [hsplit] at hrow
    dsimp [f] at hrow
    rw [hcL_val, hc₀_val, hrest, one_mul, one_mul, add_zero] at hrow
    change v c₀ + v cL = 0
    linarith
  have hrow0 := congrFun hv_zero ⟨0, hL⟩
  rw [Pi.zero_apply, Matrix.mulVec, dotProduct] at hrow0
  let cL : Fin L := ⟨L - 1, by omega⟩
  have hrow0_sum : (∑ c : Fin L, centeringEigenvectorMatrix L ⟨0, hL⟩ c * v c) =
      v cL - ∑ c ∈ Finset.univ.erase cL, v c := by
    let g : Fin L → ℝ := fun c ↦ centeringEigenvectorMatrix L ⟨0, hL⟩ c * v c
    change (∑ c : Fin L, g c) = v cL - ∑ c ∈ Finset.univ.erase cL, v c
    rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ cL)]
    have hcL_val : centeringEigenvectorMatrix L ⟨0, hL⟩ cL = 1 := by
      rw [centeringEigenvectorMatrix_def, Matrix.of_apply]
      have h : cL.1 + 1 = L := by dsimp [cL]; omega
      simp [h]
    have hother : ∀ c ∈ Finset.univ.erase cL, g c = -v c := fun c hc ↦ by
      have hne : c ≠ cL := (Finset.mem_erase.mp hc).1
      have h1 : c.1 + 1 ≠ L := fun h ↦ hne (Fin.ext (by dsimp [cL]; omega))
      dsimp [g]
      rw [centeringEigenvectorMatrix_def, Matrix.of_apply]
      simp [h1]
    dsimp [g]
    rw [hcL_val, one_mul, Finset.sum_congr rfl hother, Finset.sum_neg_distrib, sub_eq_add_neg]
  have hvc_eq : ∀ c : Fin L, c ≠ cL → v c = -v cL := fun c hc ↦ by
    have hc_lt : c.1 + 1 < L := by
      have : c.1 ≠ cL.1 := fun h ↦ hc (Fin.ext h)
      dsimp [cL] at this
      omega
    let i : Fin L := ⟨L - 1 - c.1, by omega⟩
    have hi0 : i.1 ≠ 0 := by dsimp [i]; omega
    have heq := hlast_zero i hi0
    have hi_idx : (⟨L - 1 - i.1, by omega⟩ : Fin L) = c := by
      ext; dsimp [i]; omega
    rw [hi_idx] at heq
    linarith
  rw [hrow0_sum] at hrow0
  have hsum_neg : (∑ c ∈ Finset.univ.erase cL, v c) = ((L - 1 : ℕ) : ℝ) * (-v cL) := by
    rw [Finset.sum_congr rfl fun c hc ↦ hvc_eq c (Finset.mem_erase.mp hc).1, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ cL), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hsum_neg] at hrow0
  have hL_ge1 : (L : ℝ) * v cL = 0 := by
    have hcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
      rw [Nat.cast_sub hL, Nat.cast_one]
    rw [hcast] at hrow0
    linarith
  have hvL_zero : v cL = 0 := (mul_eq_zero.mp hL_ge1).resolve_left (Nat.cast_pos.mpr hL).ne'
  apply hv_ne
  ext c
  by_cases hc : c = cL
  · subst hc; exact hvL_zero
  · simp [hvc_eq c hc, hvL_zero]

/-- The orthogonal **Helmert matrix** $U \in \mathbb{R}^{L \times L}$ (`\eqref{eqn:matrix-u}`,
lines 1384–1394):
for $c + 1 = L$, every row entry is $1 / \sqrt{L}$; for $c + 1 < L$, with $k = c + 1$:
at $r = 0$ or $r > L - 1 - c$, the entry is $-1 / \sqrt{k(k+1)}$; at $r = L - 1 - c$,
the entry is $\sqrt{k / (k+1)}$; and at $0 < r < L - 1 - c$, the entry is $0$. -/
def helmertMatrix (L : ℕ) : Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of fun r c ↦
    if c.1 + 1 = L then (Real.sqrt L)⁻¹
    else
      let k : ℝ := (c.1 : ℝ) + 1
      if r.1 = 0 ∨ L - 1 < r.1 + c.1 then -(Real.sqrt (k * (k + 1)))⁻¹
      else if r.1 + c.1 + 1 = L then Real.sqrt (k / (k + 1))
      else 0

/-- Definitional unfolding of `helmertMatrix`. -/
theorem helmertMatrix_def (L : ℕ) :
    helmertMatrix L = Matrix.of fun r c ↦
      if c.1 + 1 = L then (Real.sqrt L)⁻¹
      else
        let k : ℝ := (c.1 : ℝ) + 1
        if r.1 = 0 ∨ L - 1 < r.1 + c.1 then -(Real.sqrt (k * (k + 1)))⁻¹
        else if r.1 + c.1 + 1 = L then Real.sqrt (k / (k + 1))
        else 0 := by rfl

/-- Column $c$ of `helmertMatrix L` ($c + 1 < L$) expressed as a scalar multiple of the
partial-sum vector whose entries are $-1$ at $0$ and at $r > L - 1 - c$, $+k$ at $r = L - 1 - c$,
and $0$ otherwise. -/
private lemma helmertMatrix_col_formula {L : ℕ} (r c : Fin L) (hc : c.1 + 1 < L) :
    helmertMatrix L r c =
      (Real.sqrt ((c.1 + 1 : ℝ) * (c.1 + 2 : ℝ)))⁻¹ *
        (if r.1 = 0 ∨ L - 1 < r.1 + c.1 then -1
         else if r.1 + c.1 + 1 = L then (c.1 : ℝ) + 1
         else 0) := by
  have hc_ne : c.1 + 1 ≠ L := hc.ne
  have hk_pos : (0 : ℝ) < (c.1 : ℝ) + 1 := by positivity
  have hsqrt_id : Real.sqrt (((c.1 : ℝ) + 1) / ((c.1 : ℝ) + 1 + 1)) =
      (Real.sqrt (((c.1 : ℝ) + 1) * ((c.1 : ℝ) + 2)))⁻¹ * ((c.1 : ℝ) + 1) := by
    have h2 : (c.1 : ℝ) + 1 + 1 = (c.1 : ℝ) + 2 := by ring
    rw [h2, Real.sqrt_div hk_pos.le, Real.sqrt_mul hk_pos.le, mul_inv, div_eq_mul_inv]
    calc Real.sqrt ((c.1 : ℝ) + 1) * (Real.sqrt ((c.1 : ℝ) + 2))⁻¹
      _ = (Real.sqrt ((c.1 : ℝ) + 1))⁻¹ * (Real.sqrt ((c.1 : ℝ) + 1) *
            Real.sqrt ((c.1 : ℝ) + 1)) * (Real.sqrt ((c.1 : ℝ) + 2))⁻¹ := by
          rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hk_pos).ne', one_mul]
      _ = (Real.sqrt ((c.1 : ℝ) + 1))⁻¹ * ((c.1 : ℝ) + 1) *
            (Real.sqrt ((c.1 : ℝ) + 2))⁻¹ := by
          rw [Real.mul_self_sqrt hk_pos.le]
      _ = (Real.sqrt ((c.1 : ℝ) + 1))⁻¹ * (Real.sqrt ((c.1 : ℝ) + 2))⁻¹ *
            ((c.1 : ℝ) + 1) := by ring
  rw [helmertMatrix_def, Matrix.of_apply]
  simp only [hc_ne, ↓reduceIte]
  have hsum2 : (c.1 : ℝ) + 1 + 1 = (c.1 : ℝ) + 2 := by ring
  split_ifs with h1 h2
  · rw [hsum2]; ring
  · exact hsqrt_id
  · ring

/-- Helper: cardinality of `{r : Fin L | L - 1 < r.1 + c.1}` equals `c.1` when `c.1 + 1 ≤ L`. -/
private lemma card_filter_gt_add {L : ℕ} (c : Fin L) :
    (Finset.univ.filter (fun r : Fin L ↦ L - 1 < r.1 + c.1)).card = c.1 := by
  have hcard := Finset.card_bij
    (s := Finset.univ.filter (fun r : Fin L ↦ L - 1 < r.1 + c.1))
    (t := Finset.Ico (L - c.1) L)
    (fun r _ ↦ r.1)
    (fun r hr ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact Finset.mem_Ico.mpr ⟨by omega, r.2⟩)
    (fun r₁ _ r₂ _ h ↦ Fin.ext h)
    (fun x hx ↦ by
      obtain ⟨hx1, hx2⟩ := Finset.mem_Ico.mp hx
      refine ⟨⟨x, hx2⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega)
  rw [hcard, Nat.card_Ico]
  omega

/-- Unnormalized piecewise column vector of `helmertMatrix L` for `c.1 + 1 < L`. -/
private def helmertColRaw {L : ℕ} (c r : Fin L) : ℝ :=
  if r.1 = 0 ∨ L - 1 < r.1 + c.1 then (-1 : ℝ)
  else if r.1 + c.1 + 1 = L then (c.1 : ℝ) + 1
  else 0

/-- Evaluation of `helmertColRaw c r` at `r = 0`, `r = L - 1 - c`, and `L - 1 < r + c`. -/
private lemma helmertColRaw_eval {L : ℕ} {c : Fin L} (hc : c.1 + 1 < L) :
    helmertColRaw c ⟨0, by omega⟩ = -1 ∧
    helmertColRaw c ⟨L - 1 - c.1, by omega⟩ = (c.1 : ℝ) + 1 ∧
    ∀ r : Fin L, L - 1 < r.1 + c.1 → helmertColRaw c r = -1 := by
  refine ⟨?_, ?_, fun r hr ↦ ?_⟩
  · simp [helmertColRaw]
  · have h1 : ¬ (L - 1 - c.1 = 0 ∨ L - 1 < (L - 1 - c.1) + c.1) := by omega
    have h2 : L - 1 - c.1 + c.1 + 1 = L := by omega
    simp [helmertColRaw, h1, h2]
  · have h : r.1 = 0 ∨ L - 1 < r.1 + c.1 := Or.inr hr
    simp [helmertColRaw, h]

/-- Weighted row-sum decomposition for `helmertColRaw c r * f r` when `c.1 + 1 < L` and `f` takes
constants `v₀`, `v_diag`, `v_gt` on `{0}`, `{L - 1 - c}`, and `{r | L - 1 < r + c}`. -/
private lemma sum_helmertColRaw_weighted {L : ℕ} {c : Fin L} (hc : c.1 + 1 < L) (f : Fin L → ℝ)
    (v₀ v_diag v_gt : ℝ) (hf₀ : f ⟨0, by omega⟩ = v₀)
    (hf_diag : f ⟨L - 1 - c.1, by omega⟩ = v_diag)
    (hf_gt : ∀ r : Fin L, L - 1 < r.1 + c.1 → f r = v_gt) :
    (∑ r : Fin L, helmertColRaw c r * f r) =
      -v₀ + ((c.1 : ℝ) + 1) * v_diag - (c.1 : ℝ) * v_gt := by
  let r₀ : Fin L := ⟨0, by omega⟩
  let r₁ : Fin L := ⟨L - 1 - c.1, by omega⟩
  have hterm : ∀ r : Fin L, helmertColRaw c r * f r =
      (if r = r₀ then -v₀ else 0) +
      (if r = r₁ then ((c.1 : ℝ) + 1) * v_diag else 0) +
      (if L - 1 < r.1 + c.1 then -v_gt else 0) := fun r ↦ by
    dsimp only [helmertColRaw]
    by_cases h0 : r = r₀
    · have hne1 : r₀ ≠ r₁ := fun h ↦ by
        have := congrArg Fin.val h; dsimp [r₀, r₁] at this; omega
      have hite0 : (if L - 1 < r₀.1 + c.1 then -v_gt else 0) = 0 := by
        split_ifs with hgt
        · exfalso; dsimp [r₀] at hgt; omega
        · rfl
      have hr0_val : r₀.1 = 0 := rfl
      subst h0
      rw [hite0]
      simp only [hr0_val, hne1, ite_true, ite_false, show f r₀ = v₀ from hf₀, true_or]
      ring
    · by_cases h1 : r = r₁
      · have hne0 : r₁.1 ≠ 0 := by dsimp [r₁]; omega
        have hnot_gt : ¬ (L - 1 < r₁.1 + c.1) := by dsimp [r₁]; omega
        have heq : r₁.1 + c.1 + 1 = L := by dsimp [r₁]; omega
        subst h1
        simp only [hne0, hnot_gt, heq, h0, ite_true, ite_false, show f r₁ = v_diag from hf_diag,
          or_self]
        ring
      · by_cases hgt : L - 1 < r.1 + c.1
        · simp only [hgt, h0, h1, ite_true, ite_false, or_true, hf_gt r hgt]
          ring
        · have hne0 : r.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
          have hne_eq : r.1 + c.1 + 1 ≠ L := fun h ↦ h1 (Fin.ext (by dsimp [r₁]; omega))
          simp only [hne0, hgt, hne_eq, h0, h1, ite_false, or_self]
          ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hgt_sum : (∑ r : Fin L, if L - 1 < r.1 + c.1 then -v_gt else 0) = -(c.1 : ℝ) * v_gt := by
    rw [← Finset.sum_filter, Finset.sum_const, card_filter_gt_add c, nsmul_eq_mul]
    ring
  rw [hgt_sum]
  ring

/-- Inner product between column `c` and the last column `L - 1` of `helmertMatrix L`. -/
private lemma helmert_col_dot_last {L : ℕ} (hL : 1 ≤ L) (c : Fin L) :
    (∑ r : Fin L, helmertMatrix L r c * helmertMatrix L r ⟨L - 1, by omega⟩) =
      if c.1 + 1 = L then 1 else 0 := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hlast : ∀ r : Fin L, helmertMatrix L r ⟨L - 1, by omega⟩ = (Real.sqrt L)⁻¹ := fun r ↦ by
    rw [helmertMatrix_def, Matrix.of_apply]
    have hcond : L - 1 + 1 = L := by omega
    simp [hcond]
  simp_rw [hlast, ← Finset.sum_mul]
  by_cases hc : c.1 + 1 = L
  · have hcol : ∀ r : Fin L, helmertMatrix L r c = (Real.sqrt L)⁻¹ := fun r ↦ by
      rw [helmertMatrix_def, Matrix.of_apply]
      simp [hc]
    simp only [hcol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc,
      ↓reduceIte]
    rw [mul_assoc, ← mul_inv, Real.mul_self_sqrt hL_pos.le, mul_inv_cancel₀ hL_pos.ne']
  · have hc_lt : c.1 + 1 < L := lt_of_le_of_ne c.2 hc
    simp only [hc, ↓reduceIte, mul_eq_zero]
    left
    simp_rw [helmertMatrix_col_formula _ c hc_lt, ← Finset.mul_sum]
    rw [mul_eq_zero]
    right
    have hsum := sum_helmertColRaw_weighted hc_lt (fun _ ↦ (1 : ℝ)) 1 1 1 rfl rfl (fun _ _ ↦ rfl)
    simpa [helmertColRaw, mul_one] using hsum.trans (by ring)

/-- Inner product between two columns of `helmertMatrix L` with $c_1 < c_2 < L - 1$. -/
private lemma helmert_col_dot_lt {L : ℕ} {c₁ c₂ : Fin L} (hc12 : c₁.1 < c₂.1) (hc2 : c₂.1 + 1 < L) :
    (∑ r : Fin L, helmertMatrix L r c₁ * helmertMatrix L r c₂) = 0 := by
  have hc1 : c₁.1 + 1 < L := lt_trans (by omega) hc2
  simp_rw [helmertMatrix_col_formula _ c₁ hc1, helmertMatrix_col_formula _ c₂ hc2]
  have hpull : (∑ r : Fin L,
      ((Real.sqrt ((c₁.1 + 1 : ℝ) * (c₁.1 + 2 : ℝ)))⁻¹ * helmertColRaw c₁ r) *
      ((Real.sqrt ((c₂.1 + 1 : ℝ) * (c₂.1 + 2 : ℝ)))⁻¹ * helmertColRaw c₂ r)) =
      ((Real.sqrt ((c₁.1 + 1 : ℝ) * (c₁.1 + 2 : ℝ)))⁻¹ *
        (Real.sqrt ((c₂.1 + 1 : ℝ) * (c₂.1 + 2 : ℝ)))⁻¹) *
      ∑ r : Fin L, helmertColRaw c₁ r * helmertColRaw c₂ r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  change (∑ r : Fin L,
      ((Real.sqrt ((c₁.1 + 1 : ℝ) * (c₁.1 + 2 : ℝ)))⁻¹ * helmertColRaw c₁ r) *
      ((Real.sqrt ((c₂.1 + 1 : ℝ) * (c₂.1 + 2 : ℝ)))⁻¹ * helmertColRaw c₂ r)) = 0
  rw [hpull, mul_eq_zero]
  right
  have hc2_eval := helmertColRaw_eval hc2
  have hf_diag : helmertColRaw c₂ ⟨L - 1 - c₁.1, by omega⟩ = -1 :=
    hc2_eval.2.2 ⟨L - 1 - c₁.1, by omega⟩ (by dsimp; omega)
  have hf_gt : ∀ r : Fin L, L - 1 < r.1 + c₁.1 → helmertColRaw c₂ r = -1 := fun r hr ↦
    hc2_eval.2.2 r (lt_of_lt_of_le hr (by omega))
  exact (sum_helmertColRaw_weighted hc1 (helmertColRaw c₂) (-1) (-1) (-1)
    hc2_eval.1 hf_diag hf_gt).trans (by ring)

/-- Squared norm of column $c$ ($c + 1 < L$) of `helmertMatrix L`. -/
private lemma helmert_col_dot_self {L : ℕ} {c : Fin L} (hc : c.1 + 1 < L) :
    (∑ r : Fin L, helmertMatrix L r c * helmertMatrix L r c) = 1 := by
  have hk_pos : (0 : ℝ) < (c.1 : ℝ) + 1 := by positivity
  have hk2_pos : (0 : ℝ) < (c.1 : ℝ) + 2 := by positivity
  have hden_pos : (0 : ℝ) < ((c.1 : ℝ) + 1) * ((c.1 : ℝ) + 2) := mul_pos hk_pos hk2_pos
  simp_rw [helmertMatrix_col_formula _ c hc]
  change (∑ r : Fin L,
      ((Real.sqrt ((c.1 + 1 : ℝ) * (c.1 + 2 : ℝ)))⁻¹ * helmertColRaw c r) *
      ((Real.sqrt ((c.1 + 1 : ℝ) * (c.1 + 2 : ℝ)))⁻¹ * helmertColRaw c r)) = 1
  have hpull : (∑ r : Fin L,
      ((Real.sqrt ((c.1 + 1 : ℝ) * (c.1 + 2 : ℝ)))⁻¹ * helmertColRaw c r) *
      ((Real.sqrt ((c.1 + 1 : ℝ) * (c.1 + 2 : ℝ)))⁻¹ * helmertColRaw c r)) =
      ((Real.sqrt (((c.1 : ℝ) + 1) * ((c.1 : ℝ) + 2)))⁻¹) ^ 2 *
      ∑ r : Fin L, helmertColRaw c r * helmertColRaw c r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  have hc_eval := helmertColRaw_eval hc
  have hsum := sum_helmertColRaw_weighted hc (helmertColRaw c) (-1) ((c.1 : ℝ) + 1) (-1)
    hc_eval.1 hc_eval.2.1 hc_eval.2.2
  rw [hpull, hsum, inv_pow, Real.sq_sqrt hden_pos.le]
  have hfac : -(-1 : ℝ) + ((c.1 : ℝ) + 1) * ((c.1 : ℝ) + 1) - (c.1 : ℝ) * (-1) =
      ((c.1 : ℝ) + 1) * ((c.1 : ℝ) + 2) := by ring
  rw [hfac, inv_mul_cancel₀ hden_pos.ne']


/-- Orthogonality of the Helmert matrix: $U^\top U = I_L$. -/
@[simp]
theorem helmertMatrix_transpose_mul_self (L : ℕ) :
    (helmertMatrix L)ᵀ * helmertMatrix L = 1 := by
  by_cases hL : L = 0
  · subst hL; ext i; exact Fin.elim0 i
  · have hL_ge1 : 1 ≤ L := Nat.pos_of_ne_zero hL
    have hLm1 : L - 1 < L := Nat.sub_lt hL_ge1 zero_lt_one
    ext c₁ c₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [Matrix.transpose_apply]
    by_cases hc2 : c₂.1 + 1 = L
    · have hc2_eq : c₂ = ⟨L - 1, hLm1⟩ := Fin.ext (by dsimp; omega)
      rw [hc2_eq]
      have hdot := helmert_col_dot_last hL_ge1 c₁
      have heq_iff : (c₁ = ⟨L - 1, hLm1⟩) ↔ (c₁.1 + 1 = L) := by
        constructor
        · intro h; rw [h]; dsimp; omega
        · intro h; ext; dsimp; omega
      simp only [heq_iff]
      exact hdot
    · by_cases hc1 : c₁.1 + 1 = L
      · have hc1_eq : c₁ = ⟨L - 1, hLm1⟩ := Fin.ext (by dsimp; omega)
        have hdot := helmert_col_dot_last hL_ge1 c₂
        have hcomm : (∑ r : Fin L, helmertMatrix L r c₁ * helmertMatrix L r c₂) =
            ∑ r : Fin L, helmertMatrix L r c₂ * helmertMatrix L r ⟨L - 1, hLm1⟩ := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [hc1_eq, mul_comm]
        rw [hcomm, hdot]
        have hne : c₁ ≠ c₂ := fun h ↦ hc2 (by rw [← h]; exact hc1)
        simp [hc2, hne]
      · have hc1_lt : c₁.1 + 1 < L := lt_of_le_of_ne c₁.2 hc1
        have hc2_lt : c₂.1 + 1 < L := lt_of_le_of_ne c₂.2 hc2
        rcases lt_trichotomy c₁.1 c₂.1 with hlt | heq | hgt
        · have hne : c₁ ≠ c₂ := fun h ↦ hlt.ne (congrArg Fin.val h)
          simp only [hne, ↓reduceIte]
          exact helmert_col_dot_lt hlt hc2_lt
        · have heqc : c₁ = c₂ := Fin.ext heq
          subst heqc
          simp only [↓reduceIte]
          exact helmert_col_dot_self hc1_lt
        · have hne : c₁ ≠ c₂ := fun h ↦ hgt.ne' (congrArg Fin.val h)
          simp only [hne, ↓reduceIte]
          have hcomm : (∑ r : Fin L, helmertMatrix L r c₁ * helmertMatrix L r c₂) =
              ∑ r : Fin L, helmertMatrix L r c₂ * helmertMatrix L r c₁ :=
            Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
          rw [hcomm]
          exact helmert_col_dot_lt hgt hc1_lt

/-- Right-orthogonality of the Helmert matrix: $U U^\top = I_L$. -/
@[simp]
theorem helmertMatrix_mul_transpose_self (L : ℕ) :
    helmertMatrix L * (helmertMatrix L)ᵀ = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin L))).mp
    (helmertMatrix_transpose_mul_self L)

/-- Membership of `helmertMatrix L` in `Matrix.orthogonalGroup (Fin L) ℝ`. -/
theorem helmertMatrix_mem_orthogonalGroup (L : ℕ) :
    helmertMatrix L ∈ Matrix.orthogonalGroup (Fin L) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  exact helmertMatrix_mul_transpose_self L

/-- Unimodularity of the Helmert matrix: $|\det U| = 1$. -/
@[simp]
theorem abs_det_helmertMatrix (L : ℕ) : |(helmertMatrix L).det| = 1 := by
  have hmul : (helmertMatrix L).det ^ 2 = 1 := by
    calc (helmertMatrix L).det ^ 2
      _ = (helmertMatrix L)ᵀ.det * (helmertMatrix L).det := by
          rw [Matrix.det_transpose, sq]
      _ = ((helmertMatrix L)ᵀ * helmertMatrix L).det := (Matrix.det_mul _ _).symm
      _ = (1 : Matrix (Fin L) (Fin L) ℝ).det := by rw [helmertMatrix_transpose_mul_self]
      _ = 1 := Matrix.det_one
  have hsq : |(helmertMatrix L).det| ^ 2 = 1 ^ 2 := by
    rw [sq_abs, hmul, one_pow]
  exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp hsq

/-- Diagonalization of $A$ by $U$: $U^\top A U = D$ for $L \ge 1$. -/
theorem helmertMatrix_transpose_mul_centeringMatrix_mul {L : ℕ} (hL : 1 ≤ L) :
    (helmertMatrix L)ᵀ * centeringMatrix L * helmertMatrix L = centeringDiagMatrix L := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hcol_sum : ∀ c : Fin L,
      ∑ r : Fin L, helmertMatrix L r c = if c.1 + 1 = L then Real.sqrt L else 0 := fun c ↦ by
    have hlast := helmert_col_dot_last hL c
    have hconst : ∀ r : Fin L, helmertMatrix L r ⟨L - 1, by omega⟩ = (Real.sqrt L)⁻¹ := fun r ↦ by
      rw [helmertMatrix_def, Matrix.of_apply]
      have hc : L - 1 + 1 = L := by omega
      simp [hc]
    simp_rw [hconst, ← Finset.sum_mul] at hlast
    have hsqrt_ne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
    have hinv_ne : (Real.sqrt L)⁻¹ ≠ 0 := inv_ne_zero hsqrt_ne
    by_cases hc : c.1 + 1 = L
    · simp only [hc, ↓reduceIte] at hlast ⊢
      have heq := congrArg (· * Real.sqrt L) hlast
      rw [mul_assoc, inv_mul_cancel₀ hsqrt_ne, mul_one, one_mul] at heq
      exact heq
    · simp only [hc, ↓reduceIte] at hlast ⊢
      exact (mul_eq_zero.mp hlast).resolve_right hinv_ne
  rw [centeringMatrix_def, mul_sub, sub_mul, Matrix.mul_one, helmertMatrix_transpose_mul_self]
  ext c₁ c₂
  rw [Matrix.sub_apply, Matrix.one_apply, centeringDiagMatrix_def, Matrix.diagonal_apply]
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    Matrix.transpose_apply]
  have hprod : (∑ j : Fin L, (∑ k : Fin L, helmertMatrix L k c₁ * ((L : ℝ)⁻¹ * 1)) *
        helmertMatrix L j c₂) =
      (L : ℝ)⁻¹ * (∑ k : Fin L, helmertMatrix L k c₁) * (∑ j : Fin L, helmertMatrix L j c₂) := by
    simp_rw [mul_one, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  rw [hprod, hcol_sum c₁, hcol_sum c₂]
  by_cases hc1 : c₁.1 + 1 = L <;> by_cases hc2 : c₂.1 + 1 = L
  · have hcc : c₁ = c₂ := Fin.ext (by omega)
    subst hcc
    simp only [hc1, ↓reduceIte]
    rw [mul_assoc, Real.mul_self_sqrt hL_pos.le, inv_mul_cancel₀ hL_pos.ne', sub_self]
  · have hcc : c₁ ≠ c₂ := fun h ↦ hc2 (h ▸ hc1)
    simp [hc1, hc2, hcc]
  · have hcc : c₁ ≠ c₂ := fun h ↦ hc1 (h.symm ▸ hc2)
    simp [hc1, hc2, hcc]
  · by_cases hcc : c₁ = c₂ <;> simp [hc1, hc2, hcc]

/-- Spectral decomposition of $A$: $A = U D U^\top$ for $L \ge 1$. -/
theorem centeringMatrix_eq_helmertMatrix_mul_diag {L : ℕ} (hL : 1 ≤ L) :
    centeringMatrix L = helmertMatrix L * centeringDiagMatrix L * (helmertMatrix L)ᵀ := by
  calc centeringMatrix L
    _ = 1 * centeringMatrix L * 1 := by rw [one_mul, mul_one]
    _ = (helmertMatrix L * (helmertMatrix L)ᵀ) * centeringMatrix L *
          (helmertMatrix L * (helmertMatrix L)ᵀ) := by
        rw [helmertMatrix_mul_transpose_self]
    _ = helmertMatrix L * ((helmertMatrix L)ᵀ * centeringMatrix L * helmertMatrix L) *
          (helmertMatrix L)ᵀ := by
        simp only [Matrix.mul_assoc]
    _ = helmertMatrix L * centeringDiagMatrix L * (helmertMatrix L)ᵀ := by
        rw [helmertMatrix_transpose_mul_centeringMatrix_mul hL]

/-- Quadratic-form diagonalization: for $L \ge 1$ and $y : \mathrm{Fin}\,L \to \mathbb{R}$,
$g(U y) = \sum_{i : \mathrm{Fin}(L - 1)} y_i^2$. -/
theorem centeringQuadForm_helmertMatrix_mulVec {L : ℕ} (hL : 1 ≤ L) (y : Fin L → ℝ) :
    centeringQuadForm ((helmertMatrix L).mulVec y) =
      ∑ i : Fin (L - 1), y ⟨i.1, by omega⟩ ^ 2 := by
  rw [centeringQuadForm_eq_dotProduct_centeringMatrix, Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_mul,
    centeringMatrix_transpose, Matrix.mulVec_mulVec,
    helmertMatrix_transpose_mul_centeringMatrix_mul hL, centeringDiagMatrix_def]
  simp only [Matrix.mulVec_diagonal, dotProduct]
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, L = d + 1 := ⟨L - 1, by omega⟩
  rw [Fin.sum_univ_castSucc]
  have hlast : (if (Fin.last d).1 + 1 = d + 1 then (0 : ℝ) else 1) *
      y (Fin.last d) * y (Fin.last d) = 0 := by
    simp
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : i.1 ≠ d := i.2.ne
  simp [hi, sq]
  rfl

end HelmertMatrix

end Papers.arxiv_2211_04407
