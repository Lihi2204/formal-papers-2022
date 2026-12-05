/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannis Voet, Espen Sande, Annalisa Buffa,
   "A mathematical theory for mass lumping and its generalization with applications to
   isogeometric analysis", arXiv:2212.03614 (v1), https://arxiv.org/abs/2212.03614, DOI:
   https://doi.org/10.1016/j.cma.2023.116033. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.BandedSylvester
public import Papers.arxiv_2212_03614.VariationalBounds

import PaperLib.LinearAlgebra.Matrix.DiagDominant

/-!
# Row-Sum Mass Lumping and Banded Lumped Preconditioners `P_i`

Formalization of the row-sum mass lumping operator `\mathcal{L}`, its spectral enclosure
`\Lambda(B, \mathcal{L}(B)) \subset (0, 1]`, the Loewner sandwich
`-\mathcal{L}(B) \preceq B \preceq \mathcal{L}(B)` for arbitrary symmetric matrices `B`,
null-space containment and zero-row singularity characterizations, the banded preconditioner
sequence `P_i = D_i + \mathcal{L}(R_i)`, and monotonic spectral convergence chains.

## Main declarations

- **Row-sum lumping**: `Papers.arxiv_2212_03614.lumpingOperator`,
  `Papers.arxiv_2212_03614.PosDef.lumpingOperator`,
  `Papers.arxiv_2212_03614.lumpingOperator_posDef_of_exists_ne_zero`,
  `Papers.arxiv_2212_03614.lumpingOperator_loewner_bounds`,
  `Papers.arxiv_2212_03614.ker_lumpingOperator_le_ker`,
  `Papers.arxiv_2212_03614.finrank_ker_lumpingOperator_pos_iff`,
  `Papers.arxiv_2212_03614.abs_pencilEigenvalues_lumpingOperator_le_one`,
  `Papers.arxiv_2212_03614.pencilSpectrum_lumpingOperator_subset_Icc_of_exists_ne_zero`,
  `Papers.arxiv_2212_03614.one_le_finrank_ker_sub_lumpingOperator_of_nonneg`,
  `Papers.arxiv_2212_03614.pencilSpectrum_lumpingOperator_subset_Ioc`,
  `Papers.arxiv_2212_03614.pencilEigenvalues_last_lumpingOperator_eq_one`,
  `Papers.arxiv_2212_03614.pencilEigenvalues_lumpingOperator_le`,
  `Papers.arxiv_2212_03614.pencilEigenvalues_le_lumpingOperator_left`.
- **Banded lumped preconditioners `P_i`**:
  `Papers.arxiv_2212_03614.bandedDiagPart`,
  `Papers.arxiv_2212_03614.bandedRemPart`,
  `Papers.arxiv_2212_03614.lumpedPrecond`,
  `Papers.arxiv_2212_03614.lumpedPrecond_one_of_posDef`,
  `Papers.arxiv_2212_03614.lumpedPrecond_of_le`,
  `Papers.arxiv_2212_03614.isBanded_lumpedPrecond`,
  `Papers.arxiv_2212_03614.loewner_lumpedPrecond_antitone`,
  `Papers.arxiv_2212_03614.PosDef.lumpedPrecond`,
  `Papers.arxiv_2212_03614.pencilSpectrum_lumpedPrecond_subset_Ioc`,
  `Papers.arxiv_2212_03614.pencilEigenvalues_lumpedPrecond_mono`,
  `Papers.arxiv_2212_03614.pencilEigenvalues_last_lumpedPrecond_eq_one`,
  `Papers.arxiv_2212_03614.pencilEigenvalues_lumpedPrecond_right_chain`,
  `Papers.arxiv_2212_03614.pencilEigenvalues_lumpedPrecond_left_antitone`.

## Source correspondence

Corresponds to `Article.tex` (`arXiv:2212.03614v1`), Sections 3.2
and 3.3 (`\label{def: lumping}`, `\label{lem:spectrum_row_sum_prec}`, `\label{cor:eig_interlacing}`,
stiffness lumping remark, `\label{lem:negative_semidefiniteness}`, `\label{def:preconditioners_Pi}`,
`\label{th:family_lumped_mass_prec}`, and right/left monotonicity chains).
-/

public section

noncomputable section

open scoped ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2212_03614

/-! ### 1. Row-Sum Lumping Operator and Spectral Bounds -/

section RowSumLumping

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The row-sum lumping operator `\mathcal{L}(B) = \mathrm{diag}(d_1, \dots, d_n)` with
`d_i = \sum_{j} |B_{ij}|`. -/
def lumpingOperator (B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal fun i ↦ ∑ j : ι, |B i j|

/-- Definitional unfolding of `lumpingOperator`. -/
theorem lumpingOperator_def (B : Matrix ι ι ℝ) :
    lumpingOperator B = Matrix.diagonal fun i ↦ ∑ j : ι, |B i j| := by rfl

@[simp, grind =]
theorem lumpingOperator_apply_diag (B : Matrix ι ι ℝ) (i : ι) :
    lumpingOperator B i i = ∑ j : ι, |B i j| := by
  rw [lumpingOperator_def, Matrix.diagonal_apply_eq]

@[simp, grind =]
theorem lumpingOperator_apply_ne (B : Matrix ι ι ℝ) {i j : ι} (hij : i ≠ j) :
    lumpingOperator B i j = 0 := by
  rw [lumpingOperator_def, Matrix.diagonal_apply_ne _ hij]

@[simp, grind =]
theorem lumpingOperator_zero : lumpingOperator (0 : Matrix ι ι ℝ) = 0 := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

@[simp]
theorem isSymm_lumpingOperator (B : Matrix ι ι ℝ) : (lumpingOperator B).IsSymm := by
  rw [lumpingOperator_def]
  exact Matrix.isSymm_diagonal _

/-- When `B` has nonnegative entries, `lumpingOperator B` equals `diag(∑_j B_{ij})`. -/
theorem lumpingOperator_eq_diagonal_rowSum_of_nonneg {B : Matrix ι ι ℝ}
    (hB : ∀ i j, 0 ≤ B i j) : lumpingOperator B = Matrix.diagonal fun i ↦ ∑ j : ι, B i j := by
  rw [lumpingOperator_def]
  congr 1
  ext i
  exact Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hB i j)

/-- When `B` has nonnegative entries, `lumpingOperator B` and `B` agree on the all-ones vector. -/
theorem lumpingOperator_mulVec_one_of_nonneg {B : Matrix ι ι ℝ} (hB : ∀ i j, 0 ≤ B i j) :
    lumpingOperator B *ᵥ (fun _ ↦ 1) = B *ᵥ (fun _ ↦ 1) := by
  rw [lumpingOperator_eq_diagonal_rowSum_of_nonneg hB]
  ext i
  rw [Matrix.mulVec_diagonal]
  simp [Matrix.mulVec, dotProduct]

/-- Every entry of `lumpingOperator B` is nonnegative. -/
theorem lumpingOperator_nonneg (B : Matrix ι ι ℝ) (i j : ι) : 0 ≤ lumpingOperator B i j := by
  by_cases hij : i = j
  · subst hij
    rw [lumpingOperator_apply_diag]
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  · rw [lumpingOperator_apply_ne B hij]

/-- `lumpingOperator B` is always symmetric positive semidefinite. -/
theorem lumpingOperator_posSemidef (B : Matrix ι ι ℝ) : (lumpingOperator B).PosSemidef :=
  Matrix.PosSemidef.diagonal fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- If no row of `B` is identically zero, then `lumpingOperator B` is positive definite. -/
theorem lumpingOperator_posDef_of_exists_ne_zero {B : Matrix ι ι ℝ}
    (hB : ∀ i, ∃ j, B i j ≠ 0) : (lumpingOperator B).PosDef :=
  Matrix.PosDef.diagonal fun i ↦
    let ⟨j, hj⟩ := hB i
    Finset.sum_pos' (fun k _ ↦ abs_nonneg (B i k)) ⟨j, Finset.mem_univ j, abs_pos.mpr hj⟩

/-- If `B` is positive definite, then `lumpingOperator B` is positive definite. -/
theorem PosDef.lumpingOperator {B : Matrix ι ι ℝ} (hB : B.PosDef) : (lumpingOperator B).PosDef :=
  lumpingOperator_posDef_of_exists_ne_zero fun i ↦ ⟨i, (hB.diag_pos (i := i)).ne'⟩

private lemma posSemidef_lumpingOperator_sub {B : Matrix ι ι ℝ} (hB : B.IsSymm) :
    (lumpingOperator B - B).PosSemidef := by
  have hH : (lumpingOperator B - B).IsHermitian :=
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_lumpingOperator B)).sub
      (Matrix.isHermitian_iff_isSymm.mpr hB)
  have hdiag : ∀ i, 0 ≤ RCLike.re ((lumpingOperator B - B) i i) := fun i ↦ by
    simp only [RCLike.re_to_real, Matrix.sub_apply, lumpingOperator_apply_diag]
    have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ |B i j|) (Finset.mem_univ i)
    have hsum : 0 ≤ ∑ j ∈ Finset.univ.erase i, |B i j| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith [le_abs_self (B i i)]
  refine hH.posSemidef_of_isRowDiagDominant hdiag ?_
  rw [Matrix.isRowDiagDominant_iff]
  intro i
  rw [Matrix.offDiagRowSum_def, Real.norm_of_nonneg (by simpa using hdiag i)]
  rw [Finset.sum_congr rfl fun j hj ↦ show ‖(lumpingOperator B - B) i j‖ = |B i j| by
    simp [Matrix.sub_apply, lumpingOperator_apply_ne B (Finset.mem_erase.mp hj).1.symm]]
  rw [Matrix.sub_apply, lumpingOperator_apply_diag]
  have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ |B i j|) (Finset.mem_univ i)
  linarith [le_abs_self (B i i)]

/-- **Loewner bounds for row-sum lumping**: for every symmetric matrix `B`,
`-\mathcal{L}(B) \preceq B \preceq \mathcal{L}(B)`. -/
theorem lumpingOperator_loewner_bounds {B : Matrix ι ι ℝ} (hB : B.IsSymm) :
    -(lumpingOperator B) ≤ B ∧ B ≤ lumpingOperator B := by
  have hneg_eq : lumpingOperator (-B) = lumpingOperator B := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  exact ⟨Matrix.le_iff.mpr (by simpa only [sub_neg_eq_add, add_comm, ← hneg_eq] using
      posSemidef_lumpingOperator_sub hB.neg),
    Matrix.le_iff.mpr (posSemidef_lumpingOperator_sub hB)⟩

/-- For a symmetric matrix `B`, `\ker(\mathcal{L}(B)) \subseteq \ker(B)`. -/
theorem ker_lumpingOperator_le_ker {B : Matrix ι ι ℝ} (hB : B.IsSymm) :
    LinearMap.ker (lumpingOperator B).toLin' ≤ LinearMap.ker B.toLin' := by
  intro x hx
  rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hx ⊢
  have hzero : ∀ i, x i ≠ 0 → ∀ j, B i j = 0 := fun i hxi j ↦ by
    have hi := congrFun hx i
    rw [lumpingOperator_def, Matrix.mulVec_diagonal, Pi.zero_apply, mul_eq_zero] at hi
    rcases hi with hsum | h0
    · have hrow : |B i j| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)).mp hsum j (Finset.mem_univ j)
      exact abs_eq_zero.mp hrow
    · exact absurd h0 hxi
  ext j
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hxi : x i = 0
  · simp [hxi]
  · have hji : B j i = 0 := by
      have hsym := congr_fun₂ hB.eq i j
      rw [Matrix.transpose_apply, hzero i hxi j] at hsym
      exact hsym
    simp [hji]

/-- `\dim \ker(\mathcal{L}(B)) > 0` if and only if `B` contains a row of zeros. -/
theorem finrank_ker_lumpingOperator_pos_iff {B : Matrix ι ι ℝ} :
    0 < Module.finrank ℝ (LinearMap.ker (lumpingOperator B).toLin') ↔
      ∃ i : ι, ∀ j : ι, B i j = 0 := by
  constructor
  · intro hpos
    by_contra hno
    push Not at hno
    have hpd := lumpingOperator_posDef_of_exists_ne_zero hno
    have hbot : LinearMap.ker (lumpingOperator B).toLin' = ⊥ :=
      LinearMap.ker_eq_bot.mpr (Matrix.mulVec_injective_of_isUnit hpd.isUnit)
    rw [hbot, finrank_bot] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨i₀, hi₀⟩
    have he_ker : Pi.single i₀ (1 : ℝ) ∈ LinearMap.ker (lumpingOperator B).toLin' := by
      rw [LinearMap.mem_ker, Matrix.toLin'_apply]
      ext i
      rw [lumpingOperator_def, Matrix.mulVec_diagonal, Pi.zero_apply]
      by_cases hi : i = i₀
      · subst hi
        simp [hi₀]
      · simp [Pi.single_eq_of_ne hi]
    have hne : (Pi.single i₀ (1 : ℝ) : ι → ℝ) ≠ 0 := fun h0 ↦ by
      have := congrFun h0 i₀
      simp at this
    have : Nontrivial (LinearMap.ker (lumpingOperator B).toLin') :=
      ⟨⟨⟨Pi.single i₀ 1, he_ker⟩, 0, fun h ↦ hne (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos

/-- If symmetric `B` has a row of zeros, then `(B, \mathcal{L}(B))` is a singular pencil. -/
theorem isSingularPencil_lumpingOperator_of_exists_row_zero {B : Matrix ι ι ℝ} (hB : B.IsSymm)
    (hrow : ∃ i : ι, ∀ j : ι, B i j = 0) :
    IsSingularPencil B (lumpingOperator B) := by
  have hpos := finrank_ker_lumpingOperator_pos_iff.mpr hrow
  have hne_bot : LinearMap.ker (lumpingOperator B).toLin' ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨y, hy_ker, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hBy : B *ᵥ y = 0 := by
    have := ker_lumpingOperator_le_ker hB hy_ker
    rwa [LinearMap.mem_ker, Matrix.toLin'_apply] at this
  have hLy : lumpingOperator B *ᵥ y = 0 := by
    rwa [LinearMap.mem_ker, Matrix.toLin'_apply] at hy_ker
  exact isSingularPencil_of_ker_nontrivial ⟨y, hy0, hBy, hLy⟩

/-- For symmetric `B` with no zero rows, `\Lambda(B, \mathcal{L}(B)) \subset [-1, 1]` and
`|\lambda_k(B, \mathcal{L}(B))| \leq 1`. -/
theorem abs_pencilEigenvalues_lumpingOperator_le_one {B : Matrix ι ι ℝ} (hB : B.IsSymm)
    (hrow : ∀ i, ∃ j, B i j ≠ 0) (k : Fin (Fintype.card ι)) :
    |pencilEigenvalues B (lumpingOperator B) hB
      (lumpingOperator_posDef_of_exists_ne_zero hrow) k| ≤ 1 := by
  let L := lumpingOperator B
  let hL := lumpingOperator_posDef_of_exists_ne_zero hrow
  obtain ⟨u, _, heig, -, -⟩ := exists_pencilEigenpairs_basis hB hL
  have hposL : 0 < u k ⬝ᵥ L *ᵥ u k := by
    simpa only [star_trivial] using hL.dotProduct_mulVec_pos (heig k).ne_zero
  obtain ⟨hlo, hhi⟩ := lumpingOperator_loewner_bounds hB
  have hsub1 : 0 ≤ u k ⬝ᵥ (L - B) *ᵥ u k := by
    simpa only [star_trivial] using (Matrix.le_iff.mp hhi).dotProduct_mulVec_nonneg (u k)
  have hsub2 : 0 ≤ u k ⬝ᵥ (B - (-L)) *ᵥ u k := by
    simpa only [star_trivial] using (Matrix.le_iff.mp hlo).dotProduct_mulVec_nonneg (u k)
  rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hsub1
  rw [sub_neg_eq_add, Matrix.add_mulVec, dotProduct_add] at hsub2
  rw [(heig k).eq_rayleigh_div_of_posDef hL, abs_le]
  exact ⟨(le_div_iff₀ hposL).mpr (by linarith), (div_le_one hposL).mpr hsub1⟩

/-- If `B` is symmetric and has no zero rows, `\Lambda(B, \mathcal{L}(B)) \subset [-1, 1]`. -/
theorem pencilSpectrum_lumpingOperator_subset_Icc_of_exists_ne_zero {B : Matrix ι ι ℝ}
    (hB : B.IsSymm) (hrow : ∀ i, ∃ j, B i j ≠ 0) :
    pencilSpectrum B (lumpingOperator B) ⊆ Complex.ofReal '' Set.Icc (-1) 1 := by
  rw [pencilSpectrum_eq_ofReal_range_pencilEigenvalues hB
    (lumpingOperator_posDef_of_exists_ne_zero hrow)]
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  exact ⟨_, abs_le.mp (abs_pencilEigenvalues_lumpingOperator_le_one hB hrow k), rfl⟩

/-- If `B` is entrywise nonnegative on a nonempty finite index set, then
`\dim \ker(B - \mathcal{L}(B)) \geq 1`. -/
theorem one_le_finrank_ker_sub_lumpingOperator_of_nonneg [Nonempty ι] {B : Matrix ι ι ℝ}
    (hB : ∀ i j, 0 ≤ B i j) :
    1 ≤ Module.finrank ℝ (LinearMap.ker (B - lumpingOperator B).toLin') := by
  let e : ι → ℝ := fun _ ↦ 1
  have he_ne : e ≠ 0 := fun h0 ↦ by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hi := congrFun h0 i
    norm_num [e] at hi
  have he_ker : e ∈ LinearMap.ker (B - lumpingOperator B).toLin' := by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec,
      lumpingOperator_mulVec_one_of_nonneg hB, sub_self]
  have : Nontrivial (LinearMap.ker (B - lumpingOperator B).toLin') :=
    ⟨⟨⟨e, he_ker⟩, 0, fun h ↦ he_ne (congrArg Subtype.val h)⟩⟩
  exact Module.finrank_pos

/-- If `B` is symmetric positive definite, then `\Lambda(B, \mathcal{L}(B)) \subset (0, 1]`. -/
theorem pencilSpectrum_lumpingOperator_subset_Ioc {B : Matrix ι ι ℝ} (hB : B.PosDef) :
    pencilSpectrum B (lumpingOperator B) ⊆ Complex.ofReal '' Set.Ioc 0 1 :=
  (loewner_iff_pencilSpectrum_subset_Ioc hB (PosDef.lumpingOperator hB)).2.mp
    (lumpingOperator_loewner_bounds hB.isHermitian.isSymm).2

/-- If `A, B` are symmetric positive definite with `A \preceq B` and `B e = A e` on the all-ones
vector `e`, then `\lambda_n(A, B) = 1`. -/
theorem pencilEigenvalues_last_eq_one_of_le_of_mulVec_one [Nonempty ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) (hle : A ≤ B)
    (hmul : B *ᵥ (fun _ ↦ 1) = A *ᵥ (fun _ ↦ 1)) :
    pencilEigenvalues A B hA.isHermitian.isSymm hB
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = 1 := by
  let last : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hmem : ((pencilEigenvalues A B hA.isHermitian.isSymm hB last : ℝ) : ℂ) ∈
      pencilSpectrum A B := by
    rw [pencilSpectrum_eq_ofReal_range_pencilEigenvalues hA.isHermitian.isSymm hB]
    exact ⟨_, ⟨last, rfl⟩, rfl⟩
  obtain ⟨r, hr, hcr⟩ := (loewner_iff_pencilSpectrum_subset_Ioc hA hB).2.mp hle hmem
  let e : ι → ℝ := fun _ ↦ 1
  have he_ne : e ≠ 0 := fun h0 ↦ by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hi := congrFun h0 i
    norm_num [e] at hi
  have hposB : 0 < e ⬝ᵥ B *ᵥ e := by
    simpa only [star_trivial] using hB.dotProduct_mulVec_pos he_ne
  have hray1 : rayleighPencil A B e = 1 := by rw [rayleighPencil_def, ← hmul, div_self hposB.ne']
  exact le_antisymm (Complex.ofReal_injective hcr ▸ hr.2)
    (hray1 ▸ rayleighPencil_le_pencilEigenvalues_last hA.isHermitian.isSymm hB he_ne)

/-- If `B` is symmetric positive definite and entrywise nonnegative, then
`\lambda_n(B, \mathcal{L}(B)) = 1`. -/
theorem pencilEigenvalues_last_lumpingOperator_eq_one [Nonempty ι] {B : Matrix ι ι ℝ}
    (hB : B.PosDef) (hnonneg : ∀ i j, 0 ≤ B i j) :
    pencilEigenvalues B (lumpingOperator B) hB.isHermitian.isSymm (PosDef.lumpingOperator hB)
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = 1 :=
  pencilEigenvalues_last_eq_one_of_le_of_mulVec_one hB (PosDef.lumpingOperator hB)
    (lumpingOperator_loewner_bounds hB.isHermitian.isSymm).2
    (lumpingOperator_mulVec_one_of_nonneg hnonneg)

/-- Row-sum mass lumping underestimates every generalized eigenvalue:
`\lambda_k(A, \mathcal{L}(B)) \leq \lambda_k(A, B)`. -/
theorem pencilEigenvalues_lumpingOperator_le {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (k : Fin (Fintype.card ι)) :
    pencilEigenvalues A (lumpingOperator B) hA.isHermitian.isSymm (PosDef.lumpingOperator hB) k ≤
      pencilEigenvalues A B hA.isHermitian.isSymm hB k :=
  loewner_imp_pencilEigenvalues_le hA hB (PosDef.lumpingOperator hB)
    (lumpingOperator_loewner_bounds hB.isHermitian.isSymm).2 k

/-- Left-hand Loewner monotonicity of generalized eigenvalues: if `A \preceq \tilde{A}`, then
`\lambda_k(A, B) \leq \lambda_k(\tilde{A}, B)`. -/
theorem loewner_left_imp_pencilEigenvalues_le {A At B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hAt : At.PosDef) (hB : B.PosDef) (hAAt : A ≤ At)
    (k : Fin (Fintype.card ι)) :
    pencilEigenvalues A B hA.isHermitian.isSymm hB k ≤
      pencilEigenvalues At B hAt.isHermitian.isSymm hB k := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le k.1) k.2)
  let last : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hmem : ((pencilEigenvalues A At hA.isHermitian.isSymm hAt last : ℝ) : ℂ) ∈
      pencilSpectrum A At := by
    rw [pencilSpectrum_eq_ofReal_range_pencilEigenvalues hA.isHermitian.isSymm hAt]
    exact ⟨_, ⟨last, rfl⟩, rfl⟩
  obtain ⟨r, hr, hcr⟩ := (loewner_iff_pencilSpectrum_subset_Ioc hA hAt).2.mp hAAt hmem
  exact (pencilEigenvalues_le_mul hA hB hAt k).2.trans
    (mul_le_of_le_one_left (posDef_pencilEigenvalues_pos hAt hB k).le
      (Complex.ofReal_injective hcr ▸ hr.2))

/-- Lumping the left (stiffness) matrix overestimates every generalized eigenvalue:
`\lambda_k(A, B) \leq \lambda_k(\mathcal{L}(A), B)`. -/
theorem pencilEigenvalues_le_lumpingOperator_left {A B : Matrix ι ι ℝ} (hA : A.PosDef)
    (hB : B.PosDef) (k : Fin (Fintype.card ι)) :
    pencilEigenvalues A B hA.isHermitian.isSymm hB k ≤
      pencilEigenvalues (lumpingOperator A) B
        (PosDef.lumpingOperator hA).isHermitian.isSymm hB k :=
  loewner_left_imp_pencilEigenvalues_le hA (PosDef.lumpingOperator hA) hB
    (lumpingOperator_loewner_bounds hA.isHermitian.isSymm).2 k

end RowSumLumping

/-! ### 2. Banded Lumped Preconditioners `P_i` -/

section BandedLumpedPreconditioners

/-- The banded principal part `D_i` of `B : Matrix (Fin n) (Fin n) ℝ`, keeping diagonals at
distance `< i` (with `D_0 = 0`). -/
def bandedDiagPart {n : ℕ} (i : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  if i = 0 then 0 else Matrix.bandedPart (i - 1) B

/-- Definitional unfolding of `bandedDiagPart`. -/
theorem bandedDiagPart_def {n : ℕ} (i : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) :
    bandedDiagPart i B = if i = 0 then 0 else Matrix.bandedPart (i - 1) B := by rfl

@[simp, grind =]
theorem bandedDiagPart_zero {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    bandedDiagPart 0 B = 0 := by simp [bandedDiagPart_def]

@[simp, grind =]
theorem bandedDiagPart_apply {n : ℕ} (i : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) :
    bandedDiagPart i B p q =
      if i = 0 then 0 else if Nat.dist p.val q.val ≤ i - 1 then B p q else 0 := by
  rw [bandedDiagPart_def]
  by_cases hi : i = 0 <;> simp [hi, Matrix.bandedPart_apply]

/-- The banded remainder `R_i = B - D_i`. -/
def bandedRemPart {n : ℕ} (i : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  B - bandedDiagPart i B

/-- Definitional unfolding of `bandedRemPart`. -/
theorem bandedRemPart_def {n : ℕ} (i : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) :
    bandedRemPart i B = B - bandedDiagPart i B := by rfl

@[simp, grind =]
theorem bandedRemPart_zero {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    bandedRemPart 0 B = B := by rw [bandedRemPart_def, bandedDiagPart_zero, sub_zero]

@[simp, grind =]
theorem bandedRemPart_apply {n : ℕ} (i : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) :
    bandedRemPart i B p q =
      if i = 0 ∨ i - 1 < Nat.dist p.val q.val then B p q else 0 := by
  rw [bandedRemPart_def, Matrix.sub_apply, bandedDiagPart_apply]
  by_cases hi : i = 0
  · simp [hi]
  · by_cases hd : Nat.dist p.val q.val ≤ i - 1
    · simp [hi, hd, show ¬ i - 1 < Nat.dist p.val q.val by omega]
    · simp [hi, hd, show i - 1 < Nat.dist p.val q.val by omega]

/-- Decomposition `D_i + R_i = B`. -/
theorem bandedDiagPart_add_bandedRemPart {n : ℕ} (i : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) :
    bandedDiagPart i B + bandedRemPart i B = B := by rw [bandedRemPart_def, add_sub_cancel]

/-- Symmetry preservation for `bandedDiagPart`. -/
theorem isSymm_bandedDiagPart {n : ℕ} (i : ℕ) {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) :
    (bandedDiagPart i B).IsSymm := by
  rw [bandedDiagPart_def]
  split_ifs
  exacts [Matrix.isSymm_zero, Matrix.isSymm_bandedPart hB]

/-- Symmetry preservation for `bandedRemPart`. -/
theorem isSymm_bandedRemPart {n : ℕ} (i : ℕ) {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) :
    (bandedRemPart i B).IsSymm := hB.sub (isSymm_bandedDiagPart i hB)

/-- Bandedness of `bandedDiagPart i B` for `1 ≤ i`. -/
theorem isBanded_bandedDiagPart {n i : ℕ} (hi : 1 ≤ i) (B : Matrix (Fin n) (Fin n) ℝ) :
    (bandedDiagPart i B).IsBanded (i - 1) (i - 1) := by
  have hi0 : i ≠ 0 := by omega
  simp [bandedDiagPart_def, hi0, Matrix.isBanded_bandedPart]

/-- The banded lumped preconditioner `P_i = D_i + \mathcal{L}(R_i)`. -/
def lumpedPrecond {n : ℕ} (i : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  bandedDiagPart i B + lumpingOperator (bandedRemPart i B)

/-- Definitional unfolding of `lumpedPrecond`. -/
theorem lumpedPrecond_def {n : ℕ} (i : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) :
    lumpedPrecond i B = bandedDiagPart i B + lumpingOperator (bandedRemPart i B) := by rfl

@[simp, grind =]
theorem lumpedPrecond_apply {n : ℕ} (i : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) :
    lumpedPrecond i B p q =
      bandedDiagPart i B p q + if p = q then ∑ r : Fin n, |bandedRemPart i B p r| else 0 := by
  rw [lumpedPrecond_def, Matrix.add_apply]
  split_ifs with hpq
  · subst hpq; rw [lumpingOperator_apply_diag]
  · rw [lumpingOperator_apply_ne _ hpq]

/-- Diagonal entries of `lumpedPrecond i B`. -/
theorem lumpedPrecond_apply_diag {n : ℕ} (i : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) (p : Fin n) :
    lumpedPrecond i B p p = bandedDiagPart i B p p + ∑ r : Fin n, |bandedRemPart i B p r| := by
  simp

/-- Off-diagonal entries of `lumpedPrecond i B`. -/
theorem lumpedPrecond_apply_ne {n : ℕ} (i : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) {p q : Fin n}
    (hpq : p ≠ q) : lumpedPrecond i B p q = bandedDiagPart i B p q := by simp [hpq]

@[simp, grind =]
theorem lumpedPrecond_zero {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    lumpedPrecond 0 B = lumpingOperator B := by
  rw [lumpedPrecond_def, bandedDiagPart_zero, bandedRemPart_zero, zero_add]

/-- When all diagonal entries of `B` are nonnegative, `P_1 = \mathcal{L}(B)`. -/
theorem lumpedPrecond_one_of_diag_nonneg {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hdiag : ∀ p : Fin n, 0 ≤ B p p) : lumpedPrecond 1 B = lumpingOperator B := by
  ext p q
  rw [lumpedPrecond_apply]
  by_cases hpq : p = q
  · subst hpq
    have hrem : ∑ r : Fin n, |bandedRemPart 1 B p r| = ∑ r ∈ Finset.univ.erase p, |B p r| := by
      rw [← Finset.add_sum_erase Finset.univ (fun r ↦ |bandedRemPart 1 B p r|) (Finset.mem_univ p),
        show bandedRemPart 1 B p p = 0 by simp [Nat.dist_self], abs_zero, zero_add]
      exact Finset.sum_congr rfl fun r hr ↦ by
        have hne : (p : ℕ) ≠ (r : ℕ) := Fin.val_ne_of_ne (Finset.mem_erase.mp hr).1.symm
        simp [bandedRemPart_apply,
          show 0 < Nat.dist p.val r.val by rw [Nat.dist_eq_max_sub_min]; omega]
    simp only [↓reduceIte, lumpingOperator_apply_diag,
      show bandedDiagPart 1 B p p = B p p by simp [Nat.dist_self], hrem]
    rw [← abs_of_nonneg (hdiag p),
      Finset.add_sum_erase Finset.univ (fun r ↦ |B p r|) (Finset.mem_univ p)]
  · have hne : (p : ℕ) ≠ (q : ℕ) := Fin.val_ne_of_ne hpq
    simp [hpq, show ¬ Nat.dist p.val q.val = 0 by rw [Nat.dist_eq_max_sub_min]; omega]

/-- For positive-definite `B`, `P_1` agrees with the row-sum lumping operator `\mathcal{L}(B)`. -/
theorem lumpedPrecond_one_of_posDef {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) :
    lumpedPrecond 1 B = lumpingOperator B :=
  lumpedPrecond_one_of_diag_nonneg fun p ↦ (hB.diag_pos (i := p)).le

/-- For `0 < n` and `n ≤ i`, `P_i = B` (in particular, `P_n = B`). -/
theorem lumpedPrecond_of_le {n i : ℕ} (hn : 0 < n) (hi : n ≤ i) (B : Matrix (Fin n) (Fin n) ℝ) :
    lumpedPrecond i B = B := by
  have hi0 : i ≠ 0 := by omega
  have hD : bandedDiagPart i B = B := by
    ext p q
    have hp := p.isLt
    have hq := q.isLt
    simp [bandedDiagPart_apply, hi0,
      show Nat.dist p.val q.val ≤ i - 1 by rw [Nat.dist_eq_max_sub_min]; omega]
  rw [lumpedPrecond_def, hD, bandedRemPart_def, hD, sub_self, lumpingOperator_zero, add_zero]

/-- For `1 ≤ i`, the preconditioner `P_i` is `(i - 1, i - 1)`-banded. -/
theorem isBanded_lumpedPrecond {n i : ℕ} (hi : 1 ≤ i) (B : Matrix (Fin n) (Fin n) ℝ) :
    (lumpedPrecond i B).IsBanded (i - 1) (i - 1) := by
  rw [lumpedPrecond_def]
  exact (isBanded_bandedDiagPart hi B).add (Matrix.IsBanded.diagonal (i - 1) (i - 1) _)

/-- Symmetry preservation for `lumpedPrecond`. -/
theorem isSymm_lumpedPrecond {n : ℕ} (i : ℕ) {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) :
    (lumpedPrecond i B).IsSymm := (isSymm_bandedDiagPart i hB).add (isSymm_lumpingOperator _)

/-- If `B` is entrywise nonnegative, then every `P_i` is entrywise nonnegative. -/
theorem lumpedPrecond_nonneg_of_nonneg {n : ℕ} (i : ℕ) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ p q, 0 ≤ B p q) (p q : Fin n) : 0 ≤ lumpedPrecond i B p q := by
  rw [lumpedPrecond_def, Matrix.add_apply]
  refine add_nonneg ?_ (lumpingOperator_nonneg _ p q)
  rw [bandedDiagPart_apply]
  split_ifs
  exacts [le_rfl, hB p q, le_rfl]

/-- If `B` is entrywise nonnegative, then every `P_i` preserves the row sums of `B`. -/
theorem lumpedPrecond_mulVec_one_of_nonneg {n : ℕ} (i : ℕ) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ p q, 0 ≤ B p q) : lumpedPrecond i B *ᵥ (fun _ ↦ 1) = B *ᵥ (fun _ ↦ 1) := by
  have hR : ∀ p q, 0 ≤ bandedRemPart i B p q := fun p q ↦ by
    rw [bandedRemPart_apply]
    split_ifs
    exacts [hB p q, le_rfl]
  rw [lumpedPrecond_def, Matrix.add_mulVec, lumpingOperator_mulVec_one_of_nonneg hR,
    ← Matrix.add_mulVec, bandedDiagPart_add_bandedRemPart]

private lemma lumpingOperator_bandedRemPart_eq {n i j : ℕ} (hij : i ≤ j)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    lumpingOperator (bandedRemPart i B) = lumpingOperator (bandedRemPart j B) +
      lumpingOperator (bandedDiagPart j B - bandedDiagPart i B) := by
  ext p q
  by_cases hpq : p = q
  · subst hpq
    rw [Matrix.add_apply, lumpingOperator_apply_diag, lumpingOperator_apply_diag,
      lumpingOperator_apply_diag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [bandedRemPart_apply, bandedRemPart_apply, Matrix.sub_apply,
      bandedDiagPart_apply, bandedDiagPart_apply]
    split_ifs <;> simp_all <;> omega
  · simp [Matrix.add_apply, lumpingOperator_apply_ne _ hpq]

/-- **Loewner monotonicity of the preconditioner sequence**: for symmetric `B` and `i ≤ j`,
`P_j \preceq P_i` and `B \preceq P_i`. -/
theorem loewner_lumpedPrecond_antitone {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm)
    {i j : ℕ} (hij : i ≤ j) :
    lumpedPrecond j B ≤ lumpedPrecond i B ∧ B ≤ lumpedPrecond i B := by
  have hΔ : (bandedDiagPart j B - bandedDiagPart i B).IsSymm :=
    (isSymm_bandedDiagPart j hB).sub (isSymm_bandedDiagPart i hB)
  refine ⟨?_, ?_⟩
  · rw [Matrix.le_iff, show lumpedPrecond i B - lumpedPrecond j B =
        lumpingOperator (bandedDiagPart j B - bandedDiagPart i B) -
          (bandedDiagPart j B - bandedDiagPart i B) by
      rw [lumpedPrecond_def, lumpedPrecond_def, lumpingOperator_bandedRemPart_eq hij B]; abel]
    exact Matrix.le_iff.mp (lumpingOperator_loewner_bounds hΔ).2
  · rw [Matrix.le_iff, show lumpedPrecond i B - B =
        lumpingOperator (bandedRemPart i B) - bandedRemPart i B by
      rw [lumpedPrecond_def, bandedRemPart_def]; abel]
    exact Matrix.le_iff.mp (lumpingOperator_loewner_bounds (isSymm_bandedRemPart i hB)).2

/-- Every preconditioner `P_i` constructed from positive-definite `B` is positive definite. -/
theorem PosDef.lumpedPrecond {n : ℕ} (i : ℕ) {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) :
    (lumpedPrecond i B).PosDef := by
  have hle := (loewner_lumpedPrecond_antitone hB.isHermitian.isSymm (le_refl i)).2
  simpa only [add_sub_cancel] using hB.add_posSemidef (Matrix.le_iff.mp hle)

/-- For symmetric positive-definite `B`, `\Lambda(B, P_i) \subset (0, 1]`. -/
theorem pencilSpectrum_lumpedPrecond_subset_Ioc {n : ℕ} (i : ℕ) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) :
    pencilSpectrum B (lumpedPrecond i B) ⊆ Complex.ofReal '' Set.Ioc 0 1 :=
  (loewner_iff_pencilSpectrum_subset_Ioc hB (PosDef.lumpedPrecond i hB)).2.mp
    (loewner_lumpedPrecond_antitone hB.isHermitian.isSymm (le_refl i)).2

/-- Monotonicity of `\lambda_k(B, P_i) \leq \lambda_k(B, P_j)` for `i ≤ j`. -/
theorem pencilEigenvalues_lumpedPrecond_mono {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) {i j : ℕ} (hij : i ≤ j) (k : Fin (Fintype.card (Fin n))) :
    pencilEigenvalues B (lumpedPrecond i B) hB.isHermitian.isSymm (PosDef.lumpedPrecond i hB) k ≤
      pencilEigenvalues B (lumpedPrecond j B) hB.isHermitian.isSymm (PosDef.lumpedPrecond j hB) k :=
  loewner_imp_pencilEigenvalues_le hB (PosDef.lumpedPrecond j hB) (PosDef.lumpedPrecond i hB)
    (loewner_lumpedPrecond_antitone hB.isHermitian.isSymm hij).1 k

/-- Single-step monotonicity `\lambda_k(B, P_i) \leq \lambda_k(B, P_{i+1})`. -/
theorem pencilEigenvalues_lumpedPrecond_succ_le {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) (i : ℕ) (k : Fin (Fintype.card (Fin n))) :
    pencilEigenvalues B (lumpedPrecond i B) hB.isHermitian.isSymm (PosDef.lumpedPrecond i hB) k ≤
      pencilEigenvalues B (lumpedPrecond (i + 1) B)
        hB.isHermitian.isSymm (PosDef.lumpedPrecond (i + 1) hB) k :=
  pencilEigenvalues_lumpedPrecond_mono hB (Nat.le_succ i) k

/-- For `0 < n` and `i ≤ j`, `\lambda_n(P_j, P_i) \leq 1`. -/
theorem pencilEigenvalues_last_lumpedPrecond_pair_le_one {n : ℕ} (hn : 0 < n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) {i j : ℕ} (hij : i ≤ j) :
    pencilEigenvalues (lumpedPrecond j B) (lumpedPrecond i B)
        (PosDef.lumpedPrecond j hB).isHermitian.isSymm (PosDef.lumpedPrecond i hB)
        ⟨Fintype.card (Fin n) - 1, Nat.sub_lt (by simpa using hn) Nat.one_pos⟩ ≤ 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let last : Fin (Fintype.card (Fin n)) :=
    ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hmem : ((pencilEigenvalues (lumpedPrecond j B) (lumpedPrecond i B)
      (PosDef.lumpedPrecond j hB).isHermitian.isSymm (PosDef.lumpedPrecond i hB) last : ℝ) : ℂ) ∈
      pencilSpectrum (lumpedPrecond j B) (lumpedPrecond i B) := by
    rw [pencilSpectrum_eq_ofReal_range_pencilEigenvalues
      (PosDef.lumpedPrecond j hB).isHermitian.isSymm (PosDef.lumpedPrecond i hB)]
    exact ⟨_, ⟨last, rfl⟩, rfl⟩
  obtain ⟨r, hr, hcr⟩ := ((loewner_iff_pencilSpectrum_subset_Ioc (PosDef.lumpedPrecond j hB)
    (PosDef.lumpedPrecond i hB)).2.mp
    (loewner_lumpedPrecond_antitone hB.isHermitian.isSymm hij).1) hmem
  exact Complex.ofReal_injective hcr ▸ hr.2

/-- If `B` is symmetric positive definite and entrywise nonnegative with `0 < n`, then
`\lambda_n(B, P_i) = 1`. -/
theorem pencilEigenvalues_last_lumpedPrecond_eq_one {n : ℕ} (hn : 0 < n) (i : ℕ)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) (hnonneg : ∀ p q, 0 ≤ B p q) :
    pencilEigenvalues B (lumpedPrecond i B) hB.isHermitian.isSymm (PosDef.lumpedPrecond i hB)
      ⟨Fintype.card (Fin n) - 1, Nat.sub_lt (by simpa using hn) Nat.one_pos⟩ = 1 :=
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  pencilEigenvalues_last_eq_one_of_le_of_mulVec_one hB (PosDef.lumpedPrecond i hB)
    (loewner_lumpedPrecond_antitone hB.isHermitian.isSymm (le_refl i)).2
    (lumpedPrecond_mulVec_one_of_nonneg i hnonneg)

/-- If `B` is symmetric positive definite and entrywise nonnegative with `0 < n`, then
`\lambda_n(P_j, P_i) = 1` for all `i ≤ j`. -/
theorem pencilEigenvalues_last_lumpedPrecond_pair_eq_one {n : ℕ} (hn : 0 < n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) (hnonneg : ∀ p q, 0 ≤ B p q)
    {i j : ℕ} (hij : i ≤ j) :
    pencilEigenvalues (lumpedPrecond j B) (lumpedPrecond i B)
      (PosDef.lumpedPrecond j hB).isHermitian.isSymm (PosDef.lumpedPrecond i hB)
      ⟨Fintype.card (Fin n) - 1, Nat.sub_lt (by simpa using hn) Nat.one_pos⟩ = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine pencilEigenvalues_last_eq_one_of_le_of_mulVec_one (PosDef.lumpedPrecond j hB)
    (PosDef.lumpedPrecond i hB) (loewner_lumpedPrecond_antitone hB.isHermitian.isSymm hij).1 ?_
  rw [lumpedPrecond_mulVec_one_of_nonneg i hnonneg, lumpedPrecond_mulVec_one_of_nonneg j hnonneg]

/-- Monotonicity of `\lambda_k(A, P_i(B))` in the preconditioner bandwidth index `i ≤ j`. -/
theorem pencilEigenvalues_lumpedPrecond_right_mono {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {i j : ℕ} (hij : i ≤ j) (k : Fin (Fintype.card (Fin n))) :
    pencilEigenvalues A (lumpedPrecond i B) hA.isHermitian.isSymm (PosDef.lumpedPrecond i hB) k ≤
      pencilEigenvalues A (lumpedPrecond j B) hA.isHermitian.isSymm (PosDef.lumpedPrecond j hB) k :=
  loewner_imp_pencilEigenvalues_le hA (PosDef.lumpedPrecond j hB) (PosDef.lumpedPrecond i hB)
    (loewner_lumpedPrecond_antitone hB.isHermitian.isSymm hij).1 k

/-- Monotonic convergence chain from row-sum lumping to the consistent mass matrix:
`\lambda_k(A, \mathcal{L}(B)) = \lambda_k(A, P_1) \leq \lambda_k(A, P_i) \leq
  \lambda_k(A, P_n) = \lambda_k(A, B)` for `1 ≤ i ≤ n`. -/
theorem pencilEigenvalues_lumpedPrecond_right_chain {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n)
    (k : Fin (Fintype.card (Fin n))) :
    pencilEigenvalues A (lumpingOperator B) hA.isHermitian.isSymm (PosDef.lumpingOperator hB) k =
      pencilEigenvalues A (lumpedPrecond 1 B) hA.isHermitian.isSymm (PosDef.lumpedPrecond 1 hB) k ∧
    pencilEigenvalues A (lumpedPrecond 1 B) hA.isHermitian.isSymm (PosDef.lumpedPrecond 1 hB) k ≤
      pencilEigenvalues A (lumpedPrecond i B) hA.isHermitian.isSymm (PosDef.lumpedPrecond i hB) k ∧
    pencilEigenvalues A (lumpedPrecond i B) hA.isHermitian.isSymm (PosDef.lumpedPrecond i hB) k ≤
      pencilEigenvalues A (lumpedPrecond n B) hA.isHermitian.isSymm (PosDef.lumpedPrecond n hB) k ∧
    pencilEigenvalues A (lumpedPrecond n B) hA.isHermitian.isSymm (PosDef.lumpedPrecond n hB) k =
      pencilEigenvalues A B hA.isHermitian.isSymm hB k :=
  have hn : 0 < n := Fintype.card_fin n ▸ lt_of_le_of_lt (Nat.zero_le k.1) k.isLt
  ⟨congrFun (pencilEigenvalues_congr rfl (lumpedPrecond_one_of_posDef hB).symm
      hA.isHermitian.isSymm (PosDef.lumpingOperator hB)
      hA.isHermitian.isSymm (PosDef.lumpedPrecond 1 hB)) k,
    pencilEigenvalues_lumpedPrecond_right_mono hA hB hi1 k,
    pencilEigenvalues_lumpedPrecond_right_mono hA hB hin k,
    congrFun (pencilEigenvalues_congr rfl (lumpedPrecond_of_le hn (le_refl n) B)
      hA.isHermitian.isSymm (PosDef.lumpedPrecond n hB) hA.isHermitian.isSymm hB) k⟩

/-- Monotonic convergence from above when lumping the left (stiffness) matrix for `1 ≤ i ≤ j`:
`\lambda_k(A, B) \leq \lambda_k(P_j(A), B) \leq \lambda_k(P_i(A), B)
  \leq \lambda_k(\mathcal{L}(A), B)`. -/
theorem pencilEigenvalues_lumpedPrecond_left_antitone {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j)
    (k : Fin (Fintype.card (Fin n))) :
    pencilEigenvalues A B hA.isHermitian.isSymm hB k ≤
      pencilEigenvalues (lumpedPrecond j A) B
        (PosDef.lumpedPrecond j hA).isHermitian.isSymm hB k ∧
    pencilEigenvalues (lumpedPrecond j A) B
        (PosDef.lumpedPrecond j hA).isHermitian.isSymm hB k ≤
      pencilEigenvalues (lumpedPrecond i A) B
        (PosDef.lumpedPrecond i hA).isHermitian.isSymm hB k ∧
    pencilEigenvalues (lumpedPrecond i A) B
        (PosDef.lumpedPrecond i hA).isHermitian.isSymm hB k ≤
      pencilEigenvalues (lumpingOperator A) B
        (PosDef.lumpingOperator hA).isHermitian.isSymm hB k := by
  have hle : lumpedPrecond i A ≤ lumpingOperator A := by
    rw [← lumpedPrecond_one_of_posDef hA]
    exact (loewner_lumpedPrecond_antitone hA.isHermitian.isSymm hi1).1
  exact ⟨loewner_left_imp_pencilEigenvalues_le hA (PosDef.lumpedPrecond j hA) hB
      (loewner_lumpedPrecond_antitone hA.isHermitian.isSymm (le_refl j)).2 k,
    loewner_left_imp_pencilEigenvalues_le (PosDef.lumpedPrecond j hA) (PosDef.lumpedPrecond i hA)
      hB (loewner_lumpedPrecond_antitone hA.isHermitian.isSymm hij).1 k,
    loewner_left_imp_pencilEigenvalues_le (PosDef.lumpedPrecond i hA) (PosDef.lumpingOperator hA)
      hB hle k⟩

end BandedLumpedPreconditioners

end Papers.arxiv_2212_03614
