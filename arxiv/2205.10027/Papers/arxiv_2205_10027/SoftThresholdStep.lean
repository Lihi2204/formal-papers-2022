module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gal Shalom, Eran Treister, Irad Yavneh,
   "pISTA: Preconditioned Iterative Soft Thresholding Algorithm for Graphical Lasso",
   arXiv:2205.10027, https://arxiv.org/abs/2205.10027, DOI: https://doi.org/10.1137/22m1496128.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SubspaceProximal
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Papers.arxiv_2205_10027.PreconditionedSubproblem

/-!
# Soft-Thresholding Coordinate Step and Minimum-Norm Subgradient

Formalizes Section 4.3 (`\ref{eq:d_sol}`, `\ref{eq:c}`, `\ref{eq:b}`, `\ref{G+}`,
`\ref{alg:pista_impl}`, `ex_article.tex` lines 272–359) and Appendix A (`\ref{appendix:d_sol}`,
`\ref{appendix:sol_1d_all}`, `\ref{eq:G_comp}`, `\ref{appendix:g_1d_eq_2}`, `ex_article.tex`
lines 1195–1302) of Shalom, Treister, and Yavneh (`arXiv:2205.10027` v2):

1. **Scalar 1D subdifferential equation** (`\ref{appendix:sol_1d_all}`, lines 1195–1246):
   `l1ScalarSubdiff`, `eq_neg_add_softThreshold_iff_exists_l1ScalarSubdiff`, and
   `softThreshold_piecewise_repaired`.
2. **Preconditioned diagonal scale, excluded block, and coordinate decoupling** (`\ref{eq:c}`,
   `\ref{eq:G_comp}`, `\ref{eq:b}`, `\ref{appendix:g_1d_eq_2}`): `pistaDiagScale`,
   `pistaDiagScale_pos`, `pistaBlockExcl`, `pistaAuxB`, `pistaAuxB_apply_eq_excl`,
   `pistaCoordEq_iff_softThreshold`, and `pistaExactDir_apply_of_mem_freeSet`.
3. **Approximate subgradient and soft-thresholding step** (`\ref{G+}`, `\ref{eq:d_sol}`,
   `\ref{alg:pista_impl}`): `pistaApproxSubgrad`, the minimum-Frobenius-norm subgradient
   theorem `pistaApproxSubgrad_minNorm_subgrad`, `pistaSoftThresholdDir`, `pistaApproxDir`,
   `pistaApproxStep`, their symmetry preservation, and agreement with `pistaExactDir` on
   `freeSet S A α` when evaluated at `pistaExactSubgrad`.

## Main declarations

- `Papers.arxiv_2205_10027.l1ScalarSubdiff`,
  `Papers.arxiv_2205_10027.eq_neg_add_softThreshold_iff_exists_l1ScalarSubdiff`,
  `Papers.arxiv_2205_10027.softThreshold_piecewise_repaired`.
- `Papers.arxiv_2205_10027.pistaDiagScale`,
  `Papers.arxiv_2205_10027.pistaDiagScale_pos`,
  `Papers.arxiv_2205_10027.pistaBlockExcl`,
  `Papers.arxiv_2205_10027.pistaAuxB`,
  `Papers.arxiv_2205_10027.pistaAuxB_apply_eq_excl`,
  `Papers.arxiv_2205_10027.pistaCoordEq_iff_softThreshold`,
  `Papers.arxiv_2205_10027.pistaExactDir_apply_of_mem_freeSet`.
- `Papers.arxiv_2205_10027.pistaApproxSubgrad`,
  `Papers.arxiv_2205_10027.exists_l1SubdiffSet_eq_pistaApproxSubgrad_hadamard_freeMask`,
  `Papers.arxiv_2205_10027.norm_pistaApproxSubgrad_hadamard_freeMask_le`,
  `Papers.arxiv_2205_10027.pistaApproxSubgrad_minNorm_subgrad`,
  `Papers.arxiv_2205_10027.pistaSoftThresholdDir`,
  `Papers.arxiv_2205_10027.pistaApproxDir`,
  `Papers.arxiv_2205_10027.pistaApproxStep`,
  `Papers.arxiv_2205_10027.isSymm_pistaApproxDir`,
  `Papers.arxiv_2205_10027.isSymm_pistaApproxStep`,
  `Papers.arxiv_2205_10027.pistaExactDir_eq_pistaSoftThresholdDir_on_freeSet`.

## Source correspondence

- `ex_article.tex`:
  - Appendix A.1 (`\ref{appendix:sol_1d_all}`, lines 1195–1246): `l1ScalarSubdiff`,
    `eq_neg_add_softThreshold_iff_exists_l1ScalarSubdiff`, `softThreshold_piecewise_repaired`.
  - Section 4.3 (`\ref{eq:c}`, `\ref{eq:b}`, lines 276–288) and Appendix A.2 (`\ref{eq:G_comp}`,
    `\ref{appendix:g_1d_eq_2}`, lines 1263–1302): `pistaDiagScale`, `pistaBlockExcl`,
    `pistaAuxB`, `pistaAuxB_apply_eq_excl`, `pistaCoordEq_iff_softThreshold`,
    `pistaExactDir_apply_of_mem_freeSet`.
  - Section 4.3 (`\ref{G+}`, `\ref{eq:d_sol}`, `\ref{alg:pista_impl}`, lines 272–275, 314–359):
    `pistaApproxSubgrad`, `pistaApproxSubgrad_minNorm_subgrad`, `pistaSoftThresholdDir`,
    `pistaApproxDir`, `pistaApproxStep`.

## Formalization notes

- In Appendix A.1 (`\ref{appendix:sol_1d_all}`, lines 1202–1207), the piecewise display writes
  strict `c > |b - a|` in the middle branch (leaving the boundary `|b - a| = c` uncovered) and
  the proof at line 1243 reverses the inequality as `c ≤ |b - a|`;
  `softThreshold_piecewise_repaired` repairs the condition to `|b - a| ≤ c`.
- In Eq. `\ref{eq:d_sol}` (line 273), the first argument of the soft-thresholding operator omits
  the `(i, j)` subscript on `A^{(k)}`; Eq. `\ref{eq:scalar_sol}` in Appendix A.2 (lines 1281–1286)
  writes `A_{i,j}` explicitly.
-/

public section

noncomputable section

open Matrix Set

namespace Papers.arxiv_2205_10027

/-! ### 1. Scalar $\ell_1$ Subdifferential and 1D Soft-Thresholding Equation -/

section Scalar1D

/-- Elementwise scalar subdifferential of `|·|` at `y`: `g = Real.sign y` when `y ≠ 0`, and
`g ∈ [-1, 1]` when `y = 0`. -/
def l1ScalarSubdiff (y g : ℝ) : Prop :=
  (y ≠ 0 → g = Real.sign y) ∧ (y = 0 → g ∈ Set.Icc (-1 : ℝ) 1)

/-- Unfolded definition of `l1ScalarSubdiff`. -/
theorem l1ScalarSubdiff_def (y g : ℝ) :
    l1ScalarSubdiff y g = ((y ≠ 0 → g = Real.sign y) ∧ (y = 0 → g ∈ Set.Icc (-1 : ℝ) 1)) := by
  rfl

/-- Logical equivalence unfolding `l1ScalarSubdiff`. -/
theorem l1ScalarSubdiff_iff (y g : ℝ) :
    l1ScalarSubdiff y g ↔ (y ≠ 0 → g = Real.sign y) ∧ (y = 0 → g ∈ Set.Icc (-1 : ℝ) 1) := by
  rfl

/-- Every scalar $\ell_1$ subgradient satisfies `|g| ≤ 1`. -/
theorem l1ScalarSubdiff_abs_le {y g : ℝ} (hg : l1ScalarSubdiff y g) : |g| ≤ 1 := by
  rw [l1ScalarSubdiff_iff] at hg
  by_cases hy : y = 0
  · exact abs_le.mpr (hg.2 hy)
  · rw [hg.1 hy]
    rcases Real.sign_apply_eq_of_ne_zero y hy with h | h <;> simp [h]

/-- Complementarity identity for scalar $\ell_1$ subgradients: `g * y = |y|`. -/
theorem l1ScalarSubdiff_mul_eq_abs {y g : ℝ} (hg : l1ScalarSubdiff y g) : g * y = |y| := by
  rw [l1ScalarSubdiff_iff] at hg
  by_cases hy : y = 0
  · simp [hy]
  · rw [hg.1 hy]
    rcases lt_trichotomy y 0 with hlt | h0 | hgt
    · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
    · exact absurd h0 hy
    · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring

/-- Entrywise equivalence between `l1SubdiffSet` and `l1ScalarSubdiff`. -/
theorem mem_l1SubdiffSet_iff_l1ScalarSubdiff {n : Type*} {A D G : Matrix n n ℝ} :
    G ∈ l1SubdiffSet A D ↔ ∀ i j : n, l1ScalarSubdiff (A i j + D i j) (G i j) := by
  simp only [mem_l1SubdiffSet_iff, l1ScalarSubdiff_iff]

/-- Exact characterization of the scalar sign-derivative equation `x + b + c * g = 0` with
`g ∈ ∂|x + a|` for `0 < c`: solutions are uniquely given by `-a + Real.softThreshold c (a - b)`. -/
theorem eq_neg_add_softThreshold_iff_exists_l1ScalarSubdiff {c : ℝ} (hc : 0 < c) (x a b : ℝ) :
    (∃ g : ℝ, l1ScalarSubdiff (x + a) g ∧ x + b + c * g = 0) ↔
      x = -a + Real.softThreshold c (a - b) := by
  constructor
  · rintro ⟨g, hg, heq⟩
    rw [l1ScalarSubdiff_iff] at hg
    rcases lt_trichotomy (x + a) 0 with hlt | h0 | hgt
    · have hgval : g = -1 := by rw [hg.1 hlt.ne, Real.sign_of_neg hlt]
      have hx : x = -b + c := by rw [hgval] at heq; linarith
      have hle : a - b ≤ -c := by linarith
      rw [Real.softThreshold_of_le_neg hc.le hle]
      linarith
    · have hx : x = -a := by linarith
      obtain ⟨hg1, hg2⟩ := hg.2 h0
      have hprod : a - b = c * g := by linarith
      have habs : |a - b| ≤ c := by
        rw [hprod]
        exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      rw [Real.softThreshold_of_abs_le habs]
      linarith
    · have hgval : g = 1 := by rw [hg.1 hgt.ne', Real.sign_of_pos hgt]
      have hx : x = -b - c := by rw [hgval] at heq; linarith
      have hge : c ≤ a - b := by linarith
      rw [Real.softThreshold_of_ge hc.le hge]
      linarith
  · intro hx
    rcases le_or_gt |a - b| c with habs | habs
    · have hx' : x = -a := by rwa [Real.softThreshold_of_abs_le habs, add_zero] at hx
      refine ⟨(a - b) / c, ?_, ?_⟩
      · rw [l1ScalarSubdiff_iff]
        refine ⟨fun hne ↦ absurd (by linarith) hne, fun _ ↦ ?_⟩
        rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hc]
        exact (div_le_one hc).mpr habs
      · rw [hx']
        field_simp [hc.ne']
        ring
    · rcases lt_abs.mp habs with hgt | hneg
      · have hx' : x = -b - c := by
          rw [Real.softThreshold_of_ge hc.le hgt.le] at hx
          linarith
        refine ⟨1, ?_, ?_⟩
        · rw [l1ScalarSubdiff_iff]
          have hpos : 0 < x + a := by linarith
          exact ⟨fun _ ↦ (Real.sign_of_pos hpos).symm, fun h0 ↦ absurd h0 hpos.ne'⟩
        · linarith
      · have hle : a - b ≤ -c := by linarith
        have hx' : x = -b + c := by
          rw [Real.softThreshold_of_le_neg hc.le hle] at hx
          linarith
        refine ⟨-1, ?_, ?_⟩
        · rw [l1ScalarSubdiff_iff]
          have hlt : x + a < 0 := by linarith
          exact ⟨fun _ ↦ (Real.sign_of_neg hlt).symm, fun h0 ↦ absurd h0 hlt.ne⟩
        · linarith

/-- Repaired piecewise equivalence for the 1D soft-thresholding solution with closed middle branch
`|b - a| ≤ c` when `0 < c`. -/
theorem softThreshold_piecewise_repaired {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    (if c < b - a then -b + c else if |b - a| ≤ c then -a else -b - c) =
      -a + Real.softThreshold c (a - b) := by
  split_ifs with h1 h2
  · rw [Real.softThreshold_of_le_neg hc.le (by linarith)]
    ring
  · have h2' : |a - b| ≤ c := by simpa only [abs_sub_comm] using h2
    rw [Real.softThreshold_of_abs_le h2', add_zero]
  · push Not at h1 h2
    have hlt : c < a - b := by
      rcases lt_abs.mp h2 with h | h <;> linarith
    rw [Real.softThreshold_of_ge hc.le hlt.le]
    ring

end Scalar1D

/-! ### 2. Preconditioned Diagonal Scale, Excluded Block, and Coordinate Decoupling -/

section CoordDecoupling

section ScaleAndExcl

variable {n : Type*} [DecidableEq n]

/-- Preconditioned diagonal scaling matrix `C` capturing the contribution of the `(i, j)` and
`(j, i)` subgradient entries inside `α • A * (G ⊙ M) * A`. -/
def pistaDiagScale (α : ℝ) (A : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦
    if i = j then α * (A i i * A j j) else α * (A i i * A j j + A i j * A j i)

/-- Unfolded definition of `pistaDiagScale`. -/
theorem pistaDiagScale_def (α : ℝ) (A : Matrix n n ℝ) :
    pistaDiagScale α A = Matrix.of fun i j ↦
      if i = j then α * (A i i * A j j) else α * (A i i * A j j + A i j * A j i) := by rfl

/-- Entrywise evaluation of `pistaDiagScale`. -/
@[simp, grind =]
theorem pistaDiagScale_apply (α : ℝ) (A : Matrix n n ℝ) (i j : n) :
    pistaDiagScale α A i j =
      if i = j then α * (A i i * A j j) else α * (A i i * A j j + A i j * A j i) := by rfl

/-- `pistaDiagScale α A` is symmetric for any matrix `A`. -/
theorem isSymm_pistaDiagScale (α : ℝ) (A : Matrix n n ℝ) : (pistaDiagScale α A).IsSymm := by
  ext i j
  simp only [transpose_apply, pistaDiagScale_apply]
  by_cases hij : j = i
  · subst hij; simp
  · have hji : i ≠ j := Ne.symm hij
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij, ite_eq_right_iff.mpr fun h ↦ absurd h hji]
    ring

/-- Strict positivity of every entry of `pistaDiagScale α A` when `0 < α` and `A.PosDef`. -/
theorem pistaDiagScale_pos {α : ℝ} (hα : 0 < α) {A : Matrix n n ℝ} (hA : A.PosDef) (i j : n) :
    0 < pistaDiagScale α A i j := by
  have hAsymm : A.IsSymm := isHermitian_iff_isSymm.mp hA.isHermitian
  have hAji : A j i = A i j := by
    simpa [transpose_apply] using (congrFun (congrFun hAsymm.eq j) i).symm
  have hii : 0 < A i i := hA.diag_pos
  have hjj : 0 < A j j := hA.diag_pos
  rw [pistaDiagScale_apply]
  split_ifs
  · positivity
  · rw [hAji]
    have hsq : 0 ≤ A i j * A i j := mul_self_nonneg _
    positivity

/-- Symmetric coordinate-block exclusion `G^{-i,-j}`, zeroing out `(i, j)` and `(j, i)`. -/
def pistaBlockExcl (G : Matrix n n ℝ) (i j : n) : Matrix n n ℝ :=
  Matrix.of fun k l ↦ if (k = i ∧ l = j) ∨ (k = j ∧ l = i) then 0 else G k l

/-- Unfolded definition of `pistaBlockExcl`. -/
theorem pistaBlockExcl_def (G : Matrix n n ℝ) (i j : n) :
    pistaBlockExcl G i j =
      Matrix.of fun k l ↦ if (k = i ∧ l = j) ∨ (k = j ∧ l = i) then 0 else G k l := by rfl

/-- Entrywise evaluation of `pistaBlockExcl`. -/
@[simp, grind =]
theorem pistaBlockExcl_apply (G : Matrix n n ℝ) (i j k l : n) :
    pistaBlockExcl G i j k l =
      if (k = i ∧ l = j) ∨ (k = j ∧ l = i) then 0 else G k l := by rfl

/-- `pistaBlockExcl G i j` is symmetric whenever `G` is symmetric. -/
theorem isSymm_pistaBlockExcl {G : Matrix n n ℝ} (hG : G.IsSymm) (i j : n) :
    (pistaBlockExcl G i j).IsSymm := by
  ext k l
  have hGkl : G l k = G k l := by
    simpa [transpose_apply] using (congrFun (congrFun hG.eq l) k).symm
  simp only [transpose_apply, pistaBlockExcl_apply]
  split_ifs with h1 h2
  · rfl
  · exfalso; tauto
  · exfalso; tauto
  · exact hGkl

end ScaleAndExcl

section AuxBAndExactFormula

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Off-diagonal decoupled linear term
`B = A * (g ⊙ M) * A + α • A * (G ⊙ M) * A - C ⊙ (G ⊙ M)` for coordinate soft thresholding. -/
def pistaAuxB (S A : Matrix n n ℝ) (α : ℝ) (G : Matrix n n ℝ) : Matrix n n ℝ :=
  A * (glassoGrad S A ⊙ freeMask S A α) * A + α • (A * (G ⊙ freeMask S A α) * A) -
    pistaDiagScale α A ⊙ (G ⊙ freeMask S A α)

/-- Unfolded definition of `pistaAuxB`. -/
theorem pistaAuxB_def (S A : Matrix n n ℝ) (α : ℝ) (G : Matrix n n ℝ) :
    pistaAuxB S A α G =
      A * (glassoGrad S A ⊙ freeMask S A α) * A + α • (A * (G ⊙ freeMask S A α) * A) -
        pistaDiagScale α A ⊙ (G ⊙ freeMask S A α) := by rfl

/-- Symmetry preservation for `pistaAuxB` when `S`, `A`, and `G ⊙ freeMask S A α` are
symmetric. -/
theorem isSymm_pistaAuxB {S A G : Matrix n n ℝ} (hS : S.IsSymm) (hA : A.IsSymm) (α : ℝ)
    (hG : (G ⊙ freeMask S A α).IsSymm) : (pistaAuxB S A α G).IsSymm := by
  have hg : (glassoGrad S A ⊙ freeMask S A α).IsSymm := by
    rw [IsSymm, transpose_hadamard, (isSymm_glassoGrad hS hA).eq, (isSymm_freeMask hS hA α).eq]
  have h1 : (A * (glassoGrad S A ⊙ freeMask S A α) * A).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, hA.eq, hg.eq, Matrix.mul_assoc]
  have h2 : (α • (A * (G ⊙ freeMask S A α) * A)).IsSymm := by
    rw [IsSymm, transpose_smul, transpose_mul, transpose_mul, hA.eq, hG.eq, Matrix.mul_assoc]
  have h3 : (pistaDiagScale α A ⊙ (G ⊙ freeMask S A α)).IsSymm := by
    rw [IsSymm, transpose_hadamard, (isSymm_pistaDiagScale α A).eq, hG.eq]
  exact (h1.add h2).sub h3

omit [Fintype n] in
private lemma pistaBlockExcl_hadamard (G M : Matrix n n ℝ) (i j : n) :
    pistaBlockExcl G i j ⊙ M = pistaBlockExcl (G ⊙ M) i j := by
  ext k l
  simp only [hadamard_apply, pistaBlockExcl_apply]
  split_ifs <;> ring

private lemma alpha_mul_sandwich_diff_excl {A H : Matrix n n ℝ} (hA : A.IsSymm) (hH : H.IsSymm)
    (α : ℝ) (i j : n) :
    α * (A * (H - pistaBlockExcl H i j) * A) i j = pistaDiagScale α A i j * H i j := by
  let X : Matrix n n ℝ := H - pistaBlockExcl H i j
  have hX : ∀ k l : n, X k l = if (k = i ∧ l = j) ∨ (k = j ∧ l = i) then H k l else 0 :=
    fun k l ↦ by
      simp only [X, Matrix.sub_apply, pistaBlockExcl_apply]
      split_ifs <;> ring
  have hsum : (A * X * A) i j = ∑ l : n, ∑ k : n, A i k * X k l * A l j := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
  have hAji : A j i = A i j := by
    simpa [transpose_apply] using (congrFun (congrFun hA.eq j) i).symm
  have hHji : H j i = H i j := by
    simpa [transpose_apply] using (congrFun (congrFun hH.eq j) i).symm
  rw [hsum]
  rcases eq_or_ne i j with rfl | hij
  · have hquad : (∑ l : n, ∑ k : n, A i k * X k l * A l i) = A i i * H i i * A i i := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · rw [hX, ite_eq_left_iff.mpr fun h ↦ False.elim (h (Or.inl ⟨rfl, rfl⟩))]
        · intro k _ hki
          rw [hX, ite_eq_right_iff.mpr fun h ↦
              False.elim (h.elim (fun h1 ↦ hki h1.1) (fun h2 ↦ hki h2.1)),
            mul_zero, zero_mul]
        · exact fun hi ↦ absurd (Finset.mem_univ i) hi
      · intro l _ hli
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [hX, ite_eq_right_iff.mpr fun h ↦
            False.elim (h.elim (fun h1 ↦ hli h1.2) (fun h2 ↦ hli h2.2)),
          mul_zero, zero_mul]
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
    rw [hquad, pistaDiagScale_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
    ring
  · have hg_j : (∑ k : n, A i k * X k j * A j j) = A i i * H i j * A j j := by
      rw [Finset.sum_eq_single i]
      · rw [hX, ite_eq_left_iff.mpr fun h ↦ False.elim (h (Or.inl ⟨rfl, rfl⟩))]
      · intro k _ hki
        rw [hX, ite_eq_right_iff.mpr fun h ↦
            False.elim (h.elim (fun h1 ↦ hki h1.1) (fun h2 ↦ hij h2.2.symm)),
          mul_zero, zero_mul]
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
    have hg_i : (∑ k : n, A i k * X k i * A i j) = A i j * H j i * A i j := by
      rw [Finset.sum_eq_single j]
      · rw [hX, ite_eq_left_iff.mpr fun h ↦ False.elim (h (Or.inr ⟨rfl, rfl⟩))]
      · intro k _ hkj
        rw [hX, ite_eq_right_iff.mpr fun h ↦
            False.elim (h.elim (fun h1 ↦ hij h1.2) (fun h2 ↦ hkj h2.1)),
          mul_zero, zero_mul]
      · exact fun hj ↦ absurd (Finset.mem_univ j) hj
    have hquad : (∑ l : n, ∑ k : n, A i k * X k l * A l j) =
        A i i * H i j * A j j + A i j * H j i * A i j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hg_j]
      have hrest : (∑ l ∈ Finset.univ.erase j, ∑ k : n, A i k * X k l * A l j) =
          A i j * H j i * A i j := by
        rw [Finset.sum_eq_single i]
        · exact hg_i
        · intro l hl hli
          have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [hX, ite_eq_right_iff.mpr fun h ↦
              False.elim (h.elim (fun h1 ↦ hlj h1.2) (fun h2 ↦ hli h2.2)),
            mul_zero, zero_mul]
        · intro hi
          exact False.elim (hi (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩))
      rw [hrest]
    rw [hquad, hHji, pistaDiagScale_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hij h), hAji]
    ring

/-- Exact decomposition relating `pistaAuxB S A α G i j` to the excluded-block sandwich
`A * (pistaBlockExcl G i j ⊙ freeMask S A α) * A`. -/
theorem pistaAuxB_apply_eq_excl {S A G : Matrix n n ℝ} (hA : A.IsSymm) (α : ℝ)
    (hG : (G ⊙ freeMask S A α).IsSymm) (i j : n) :
    pistaAuxB S A α G i j =
      (A * (glassoGrad S A ⊙ freeMask S A α) * A +
        α • (A * (pistaBlockExcl G i j ⊙ freeMask S A α) * A)) i j := by
  let H : Matrix n n ℝ := G ⊙ freeMask S A α
  have hdiff := alpha_mul_sandwich_diff_excl hA hG α i j
  have hmat : A * (H - pistaBlockExcl H i j) * A = A * H * A - A * pistaBlockExcl H i j * A := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hmat, Matrix.sub_apply] at hdiff
  rw [pistaAuxB_def, Matrix.sub_apply, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul, hadamard_apply, pistaBlockExcl_hadamard]
  change (A * (glassoGrad S A ⊙ freeMask S A α) * A) i j + α * (A * H * A) i j -
      pistaDiagScale α A i j * H i j =
    (A * (glassoGrad S A ⊙ freeMask S A α) * A) i j + α * (A * pistaBlockExcl H i j * A) i j
  linarith

/-- Scalar coordinate equation characterization for the `(i, j)` subgradient optimality equation
in terms of `Real.softThreshold`. -/
theorem pistaCoordEq_iff_softThreshold {S A : Matrix n n ℝ} (hA : A.PosDef) {α t : ℝ}
    (hα : 0 < α) (ht : 0 < t) (G : Matrix n n ℝ) (i j : n) (x : ℝ) :
    (∃ g : ℝ, l1ScalarSubdiff (A i j + x) g ∧
      (1 / t) * x + (A * (glassoGrad S A ⊙ freeMask S A α) * A +
        α • (A * (pistaBlockExcl G i j ⊙ freeMask S A α) * A)) i j +
        pistaDiagScale α A i j * g = 0) ↔
      x = -A i j + Real.softThreshold (t * pistaDiagScale α A i j)
        (A i j - t * (A * (glassoGrad S A ⊙ freeMask S A α) * A +
          α • (A * (pistaBlockExcl G i j ⊙ freeMask S A α) * A)) i j) := by
  let b : ℝ := (A * (glassoGrad S A ⊙ freeMask S A α) * A +
    α • (A * (pistaBlockExcl G i j ⊙ freeMask S A α) * A)) i j
  have hc_pos : 0 < t * pistaDiagScale α A i j := mul_pos ht (pistaDiagScale_pos hα hA i j)
  have heq_iff : ∀ g : ℝ,
      (1 / t) * x + b + pistaDiagScale α A i j * g = 0 ↔
        x + t * b + (t * pistaDiagScale α A i j) * g = 0 := fun g ↦ by
    constructor <;> intro h
    · have ht_mul := congrArg (t * ·) h
      rw [mul_zero] at ht_mul
      have hid : t * ((1 / t) * x + b + pistaDiagScale α A i j * g) =
          x + t * b + (t * pistaDiagScale α A i j) * g := by
        field_simp [ht.ne']
      linarith
    · have ht_div := congrArg (· / t) h
      rw [zero_div] at ht_div
      have hid : (x + t * b + (t * pistaDiagScale α A i j) * g) / t =
          (1 / t) * x + b + pistaDiagScale α A i j * g := by
        field_simp [ht.ne']
      linarith
  have hiff : (∃ g : ℝ, l1ScalarSubdiff (A i j + x) g ∧
        (1 / t) * x + b + pistaDiagScale α A i j * g = 0) ↔
      (∃ g : ℝ, l1ScalarSubdiff (x + A i j) g ∧
        x + t * b + (t * pistaDiagScale α A i j) * g = 0) := by
    refine exists_congr fun g ↦ and_congr ?_ (heq_iff g)
    rw [add_comm (A i j) x]
  rw [hiff]
  exact eq_neg_add_softThreshold_iff_exists_l1ScalarSubdiff hc_pos x (A i j) (t * b)

/-- Closed-form soft-thresholding identity satisfied by the exact pISTA direction
`pistaExactDir S A α t` on every free-set coordinate `(i, j) ∈ freeSet S A α`. -/
theorem pistaExactDir_apply_of_mem_freeSet {S A : Matrix n n ℝ} (hS : S.IsSymm)
    (hA : A.PosDef) {α t : ℝ} (hα : 0 < α) (ht : 0 < t) {i j : n}
    (hij : (i, j) ∈ freeSet S A α) :
    pistaExactDir S A α t i j =
      -A i j + Real.softThreshold (t * pistaDiagScale α A i j)
        (A i j - t * pistaAuxB S A α (pistaExactSubgrad S A α t) i j) := by
  let D := pistaExactDir S A α t
  let G := pistaExactSubgrad S A α t
  have hAsymm : A.IsSymm := isHermitian_iff_isSymm.mp hA.isHermitian
  obtain ⟨hG_mem, hres⟩ := pistaExactSubgrad_spec (S := S) hA hα ht
  have hG_symm : (G ⊙ freeMask S A α).IsSymm :=
    isSymm_pistaExactSubgrad_hadamard_freeMask hS hA hα ht
  have hB := pistaAuxB_apply_eq_excl hAsymm α hG_symm i j
  have hM1 : freeMask S A α i j = 1 := freeMask_apply_of_mem hij
  have hsub : l1ScalarSubdiff (A i j + D i j) (G i j) := by
    have h := (mem_l1SubdiffSet_iff_l1ScalarSubdiff.mp hG_mem) i j
    rwa [hadamard_apply, hM1, one_mul] at h
  have hres_ij := congrFun (congrFun hres i) j
  rw [pistaResidual_def, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.zero_apply] at hres_ij
  have hBdef := congrFun (congrFun (pistaAuxB_def S A α G) i) j
  rw [Matrix.sub_apply, Matrix.add_apply, hadamard_apply, hadamard_apply, hM1, mul_one] at hBdef
  have heq : (1 / t) * D i j + (A * (glassoGrad S A ⊙ freeMask S A α) * A +
      α • (A * (pistaBlockExcl G i j ⊙ freeMask S A α) * A)) i j +
      pistaDiagScale α A i j * G i j = 0 := by
    rw [← hB]
    change (1 / t) * D i j + (A * (glassoGrad S A ⊙ freeMask S A α) * A) i j +
      (α • (A * (G ⊙ freeMask S A α) * A)) i j = 0 at hres_ij
    linarith
  have hsol := (pistaCoordEq_iff_softThreshold hA hα ht G i j (D i j)).mp ⟨G i j, hsub, heq⟩
  rwa [← hB] at hsol

end AuxBAndExactFormula

end CoordDecoupling

/-! ### 3. Approximate Subgradient, Minimum-Norm Property, and Soft-Thresholding Step -/

section ApproxSubgradAndStep

open scoped Matrix.Norms.Frobenius

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Predictive $\ell_1$ subgradient approximation `G^+`: uses `Real.sign (A i j)` when
`A i j ≠ 0`, and `-Real.sign (glassoGrad S A i j)` when `A i j = 0`. -/
def pistaApproxSubgrad (S A : Matrix n n ℝ) : Matrix n n ℝ := by
  classical
  exact Matrix.of fun i j ↦
    if A i j ≠ 0 then Real.sign (A i j) else -Real.sign (glassoGrad S A i j)

/-- Entrywise evaluation of `pistaApproxSubgrad`. -/
theorem pistaApproxSubgrad_apply (S A : Matrix n n ℝ) (i j : n) [Decidable (A i j ≠ 0)] :
    pistaApproxSubgrad S A i j =
      if A i j ≠ 0 then Real.sign (A i j) else -Real.sign (glassoGrad S A i j) := by
  classical
  dsimp [pistaApproxSubgrad]
  split_ifs <;> rfl

/-- Unfolded definition of `pistaApproxSubgrad`. -/
theorem pistaApproxSubgrad_def (S A : Matrix n n ℝ)
    [∀ i j : n, Decidable (A i j ≠ 0)] :
    pistaApproxSubgrad S A = Matrix.of fun i j ↦
      if A i j ≠ 0 then Real.sign (A i j) else -Real.sign (glassoGrad S A i j) := by
  ext i j
  rw [pistaApproxSubgrad_apply, Matrix.of_apply]

/-- Entrywise evaluation of `pistaApproxSubgrad` at nonzero entries of `A`. -/
@[simp, grind =]
theorem pistaApproxSubgrad_apply_of_ne_zero {S A : Matrix n n ℝ} {i j : n} (h : A i j ≠ 0) :
    pistaApproxSubgrad S A i j = Real.sign (A i j) := by
  classical
  rw [pistaApproxSubgrad_apply, ite_eq_left_iff]
  exact fun h' ↦ False.elim (h' h)

/-- Entrywise evaluation of `pistaApproxSubgrad` at zero entries of `A`. -/
@[simp, grind =]
theorem pistaApproxSubgrad_apply_of_eq_zero {S A : Matrix n n ℝ} {i j : n} (h : A i j = 0) :
    pistaApproxSubgrad S A i j = -Real.sign (glassoGrad S A i j) := by
  classical
  rw [pistaApproxSubgrad_apply, ite_eq_right_iff]
  exact fun h' ↦ False.elim (h' h)

/-- Symmetry preservation for `pistaApproxSubgrad` when `S` and `A` are symmetric. -/
theorem isSymm_pistaApproxSubgrad {S A : Matrix n n ℝ} (hS : S.IsSymm) (hA : A.IsSymm) :
    (pistaApproxSubgrad S A).IsSymm := by
  classical
  have hG := isSymm_glassoGrad hS hA
  ext i j
  have hAji : A j i = A i j := by
    simpa [transpose_apply] using (congrFun (congrFun hA.eq j) i).symm
  have hGji : glassoGrad S A j i = glassoGrad S A i j := by
    simpa [transpose_apply] using (congrFun (congrFun hG.eq j) i).symm
  simp only [transpose_apply, pistaApproxSubgrad_apply, hAji, hGji]

/-- Every entry of `pistaApproxSubgrad S A` lies in `[-1, 1]`. -/
theorem abs_pistaApproxSubgrad_le_one (S A : Matrix n n ℝ) (i j : n) :
    |pistaApproxSubgrad S A i j| ≤ 1 := by
  classical
  rw [pistaApproxSubgrad_apply]
  split_ifs
  · rcases Real.sign_apply_eq (A i j) with h | h | h <;> simp [h]
  · rcases Real.sign_apply_eq (glassoGrad S A i j) with h | h | h <;> simp [h]

private lemma frobenius_norm_sq_eq_sum_sq (X : Matrix n n ℝ) :
    ‖X‖ ^ 2 = ∑ i : n, ∑ j : n, X i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The masked gradient-plus-subgradient `(glassoGrad S A + α • pistaApproxSubgrad S A) ⊙
freeMask S A α` is realized by `glassoGrad S A + α • G_min` for some `G_min ∈ l1SubdiffSet A 0`. -/
theorem exists_l1SubdiffSet_eq_pistaApproxSubgrad_hadamard_freeMask {S A : Matrix n n ℝ}
    {α : ℝ} (hα : 0 < α) :
    ∃ Gmin ∈ l1SubdiffSet A 0,
      (glassoGrad S A + α • pistaApproxSubgrad S A) ⊙ freeMask S A α =
        glassoGrad S A + α • Gmin := by
  classical
  let Gmin : Matrix n n ℝ := Matrix.of fun i j ↦
    if (i, j) ∈ freeSet S A α then pistaApproxSubgrad S A i j else -(glassoGrad S A i j) / α
  refine ⟨Gmin, ?_, ?_⟩
  · rw [mem_l1SubdiffSet_iff]
    intro i j
    simp only [Matrix.zero_apply, add_zero]
    refine ⟨fun hne ↦ ?_, fun h0 ↦ ?_⟩
    · have hmem : (i, j) ∈ freeSet S A α := mem_freeSet_iff.mpr (Or.inl hne)
      simp only [Gmin, Matrix.of_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h hmem)]
      exact pistaApproxSubgrad_apply_of_ne_zero hne
    · by_cases hmem : (i, j) ∈ freeSet S A α
      · simp only [Gmin, Matrix.of_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h hmem)]
        exact abs_le.mp (abs_pistaApproxSubgrad_le_one S A i j)
      · have hnot := hmem
        rw [mem_freeSet_iff, not_or, not_not, not_lt] at hnot
        simp only [Gmin, Matrix.of_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hmem h)]
        rw [Set.mem_Icc, ← abs_le, abs_div, abs_neg, abs_of_pos hα]
        exact (div_le_one hα).mpr hnot.2
  · ext i j
    simp only [hadamard_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Gmin,
      Matrix.of_apply]
    by_cases hmem : (i, j) ∈ freeSet S A α
    · rw [freeMask_apply_of_mem hmem, mul_one, ite_eq_left_iff.mpr fun h ↦ False.elim (h hmem)]
    · rw [freeMask_apply_of_notMem hmem, mul_zero, ite_eq_right_iff.mpr fun h ↦ False.elim (hmem h)]
      field_simp [hα.ne']
      ring

/-- Every subgradient `G ∈ l1SubdiffSet A 0` has Frobenius norm of `glassoGrad S A + α • G`
bounded below by `‖(glassoGrad S A + α • pistaApproxSubgrad S A) ⊙ freeMask S A α‖`. -/
theorem norm_pistaApproxSubgrad_hadamard_freeMask_le {S A : Matrix n n ℝ} {α : ℝ} (hα : 0 < α)
    {G : Matrix n n ℝ} (hG : G ∈ l1SubdiffSet A 0) :
    ‖(glassoGrad S A + α • pistaApproxSubgrad S A) ⊙ freeMask S A α‖ ≤
      ‖glassoGrad S A + α • G‖ := by
  classical
  have hsq :
      ‖(glassoGrad S A + α • pistaApproxSubgrad S A) ⊙ freeMask S A α‖ ^ 2 ≤
        ‖glassoGrad S A + α • G‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hent := (mem_l1SubdiffSet_iff.mp hG) i j
    simp only [Matrix.zero_apply, add_zero] at hent
    simp only [hadamard_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hmem : (i, j) ∈ freeSet S A α
    · rw [freeMask_apply_of_mem hmem, mul_one]
      by_cases hA0 : A i j = 0
      · have hgt : α < |glassoGrad S A i j| :=
          (mem_freeSet_iff.mp hmem).resolve_left (not_not.mpr hA0)
        have hG_bd : -1 ≤ G i j ∧ G i j ≤ 1 := hent.2 hA0
        rw [pistaApproxSubgrad_apply_of_eq_zero hA0]
        rcases lt_trichotomy (glassoGrad S A i j) 0 with hlt | h0 | hgt0
        · rw [Real.sign_of_neg hlt]
          have hVneg : glassoGrad S A i j + α * -(-1) < 0 := by
            rw [abs_of_neg hlt] at hgt
            linarith
          have hWle : glassoGrad S A i j + α * G i j ≤ glassoGrad S A i j + α * -(-1) := by
            nlinarith
          nlinarith
        · rw [h0, abs_zero] at hgt
          exact absurd hgt (not_lt_of_ge hα.le)
        · rw [Real.sign_of_pos hgt0]
          have hVpos : 0 < glassoGrad S A i j + α * -(1 : ℝ) := by
            rw [abs_of_pos hgt0] at hgt
            linarith
          have hWge : glassoGrad S A i j + α * -(1 : ℝ) ≤ glassoGrad S A i j + α * G i j := by
            nlinarith
          nlinarith
      · rw [pistaApproxSubgrad_apply_of_ne_zero hA0, hent.1 hA0]
    · rw [freeMask_apply_of_notMem hmem, mul_zero, zero_pow two_ne_zero]
      exact sq_nonneg _
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Minimum-Frobenius-norm subgradient theorem**: for `0 < α`,
`(glassoGrad S A + α • pistaApproxSubgrad S A) ⊙ freeMask S A α` is a subgradient in
`glassoGrad S A + α • l1SubdiffSet A 0` attaining the minimum Frobenius norm among all elements
`glassoGrad S A + α • G` with `G ∈ l1SubdiffSet A 0`. -/
theorem pistaApproxSubgrad_minNorm_subgrad {S A : Matrix n n ℝ} {α : ℝ} (hα : 0 < α) :
    (∃ Gmin ∈ l1SubdiffSet A 0,
      (glassoGrad S A + α • pistaApproxSubgrad S A) ⊙ freeMask S A α =
        glassoGrad S A + α • Gmin) ∧
      ∀ G ∈ l1SubdiffSet A 0,
        ‖(glassoGrad S A + α • pistaApproxSubgrad S A) ⊙ freeMask S A α‖ ≤
          ‖glassoGrad S A + α • G‖ :=
  ⟨exists_l1SubdiffSet_eq_pistaApproxSubgrad_hadamard_freeMask hα,
    fun _ hG ↦ norm_pistaApproxSubgrad_hadamard_freeMask_le hα hG⟩

/-- Coordinatewise soft-thresholding step direction parameterized by a subgradient matrix `G`:
`D_{i,j} = -A_{i,j} + Real.softThreshold (t * C_{i,j}) (A_{i,j} - t * B_{i,j})`. -/
def pistaSoftThresholdDir (S A : Matrix n n ℝ) (α t : ℝ) (G : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦
    -A i j + Real.softThreshold (t * pistaDiagScale α A i j) (A i j - t * pistaAuxB S A α G i j)

/-- Unfolded definition of `pistaSoftThresholdDir`. -/
theorem pistaSoftThresholdDir_def (S A : Matrix n n ℝ) (α t : ℝ) (G : Matrix n n ℝ) :
    pistaSoftThresholdDir S A α t G = Matrix.of fun i j ↦
      -A i j +
        Real.softThreshold (t * pistaDiagScale α A i j) (A i j - t * pistaAuxB S A α G i j) := by
  rfl

/-- Entrywise evaluation of `pistaSoftThresholdDir`. -/
@[simp, grind =]
theorem pistaSoftThresholdDir_apply (S A : Matrix n n ℝ) (α t : ℝ) (G : Matrix n n ℝ)
    (i j : n) :
    pistaSoftThresholdDir S A α t G i j =
      -A i j +
        Real.softThreshold (t * pistaDiagScale α A i j) (A i j - t * pistaAuxB S A α G i j) := by
  rfl

/-- Approximate pISTA descent direction computed using `pistaApproxSubgrad S A`. -/
def pistaApproxDir (S A : Matrix n n ℝ) (α t : ℝ) : Matrix n n ℝ :=
  pistaSoftThresholdDir S A α t (pistaApproxSubgrad S A)

/-- Unfolded definition of `pistaApproxDir`. -/
theorem pistaApproxDir_def (S A : Matrix n n ℝ) (α t : ℝ) :
    pistaApproxDir S A α t = pistaSoftThresholdDir S A α t (pistaApproxSubgrad S A) := by rfl

/-- Entrywise evaluation of `pistaApproxDir`. -/
@[simp, grind =]
theorem pistaApproxDir_apply (S A : Matrix n n ℝ) (α t : ℝ) (i j : n) :
    pistaApproxDir S A α t i j =
      -A i j + Real.softThreshold (t * pistaDiagScale α A i j)
        (A i j - t * pistaAuxB S A α (pistaApproxSubgrad S A) i j) := by
  rfl

/-- Approximate pISTA update `A + freeMask S A α ⊙ pistaApproxDir S A α t`. -/
def pistaApproxStep (S A : Matrix n n ℝ) (α t : ℝ) : Matrix n n ℝ :=
  A + freeMask S A α ⊙ pistaApproxDir S A α t

/-- Unfolded definition of `pistaApproxStep`. -/
theorem pistaApproxStep_def (S A : Matrix n n ℝ) (α t : ℝ) :
    pistaApproxStep S A α t = A + freeMask S A α ⊙ pistaApproxDir S A α t := by rfl

/-- Entrywise evaluation of `pistaApproxStep`. -/
@[simp, grind =]
theorem pistaApproxStep_apply (S A : Matrix n n ℝ) (α t : ℝ) (i j : n) :
    pistaApproxStep S A α t i j = A i j + freeMask S A α i j * pistaApproxDir S A α t i j := by
  rfl

/-- Symmetry preservation for `pistaSoftThresholdDir` when `S`, `A`, and `G ⊙ freeMask S A α`
are symmetric. -/
theorem isSymm_pistaSoftThresholdDir {S A G : Matrix n n ℝ} (hS : S.IsSymm) (hA : A.IsSymm)
    (α t : ℝ) (hG : (G ⊙ freeMask S A α).IsSymm) :
    (pistaSoftThresholdDir S A α t G).IsSymm := by
  have hC := isSymm_pistaDiagScale α A
  have hB := isSymm_pistaAuxB hS hA α hG
  ext i j
  have hAji : A j i = A i j := by
    simpa [transpose_apply] using (congrFun (congrFun hA.eq j) i).symm
  have hCji : pistaDiagScale α A j i = pistaDiagScale α A i j := by
    simpa [transpose_apply] using (congrFun (congrFun hC.eq j) i).symm
  have hBji : pistaAuxB S A α G j i = pistaAuxB S A α G i j := by
    simpa [transpose_apply] using (congrFun (congrFun hB.eq j) i).symm
  simp only [transpose_apply, pistaSoftThresholdDir_apply, hAji, hCji, hBji]

/-- Symmetry preservation for `pistaApproxDir` when `S` and `A` are symmetric. -/
theorem isSymm_pistaApproxDir {S A : Matrix n n ℝ} (hS : S.IsSymm) (hA : A.IsSymm)
    (α t : ℝ) : (pistaApproxDir S A α t).IsSymm := by
  have hG : (pistaApproxSubgrad S A ⊙ freeMask S A α).IsSymm := by
    rw [IsSymm, transpose_hadamard, (isSymm_pistaApproxSubgrad hS hA).eq,
      (isSymm_freeMask hS hA α).eq]
  exact isSymm_pistaSoftThresholdDir hS hA α t hG

/-- Symmetry preservation for `pistaApproxStep` when `S` and `A` are symmetric. -/
theorem isSymm_pistaApproxStep {S A : Matrix n n ℝ} (hS : S.IsSymm) (hA : A.IsSymm)
    (α t : ℝ) : (pistaApproxStep S A α t).IsSymm := by
  rw [pistaApproxStep_def]
  refine hA.add ?_
  rw [IsSymm, transpose_hadamard, (isSymm_freeMask hS hA α).eq,
    (isSymm_pistaApproxDir hS hA α t).eq]

/-- On every coordinate `(i, j) ∈ freeSet S A α`, the exact pISTA direction
`pistaExactDir S A α t` agrees with `pistaSoftThresholdDir S A α t (pistaExactSubgrad S A α t)`. -/
theorem pistaExactDir_eq_pistaSoftThresholdDir_on_freeSet {S A : Matrix n n ℝ} (hS : S.IsSymm)
    (hA : A.PosDef) {α t : ℝ} (hα : 0 < α) (ht : 0 < t) {i j : n}
    (hij : (i, j) ∈ freeSet S A α) :
    pistaExactDir S A α t i j =
      pistaSoftThresholdDir S A α t (pistaExactSubgrad S A α t) i j := by
  rw [pistaExactDir_apply_of_mem_freeSet hS hA hα ht hij, pistaSoftThresholdDir_apply]

/-- After applying the free-set mask, `freeMask S A α ⊙ pistaExactDir S A α t` equals
`freeMask S A α ⊙ pistaSoftThresholdDir S A α t (pistaExactSubgrad S A α t)`. -/
theorem freeMask_hadamard_pistaExactDir_eq_softThreshold {S A : Matrix n n ℝ} (hS : S.IsSymm)
    (hA : A.PosDef) {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    freeMask S A α ⊙ pistaExactDir S A α t =
      freeMask S A α ⊙ pistaSoftThresholdDir S A α t (pistaExactSubgrad S A α t) := by
  classical
  ext i j
  simp only [hadamard_apply]
  by_cases hij : (i, j) ∈ freeSet S A α
  · rw [pistaExactDir_eq_pistaSoftThresholdDir_on_freeSet hS hA hα ht hij]
  · simp [freeMask_apply_of_notMem hij]

end ApproxSubgradAndStep

end Papers.arxiv_2205_10027
