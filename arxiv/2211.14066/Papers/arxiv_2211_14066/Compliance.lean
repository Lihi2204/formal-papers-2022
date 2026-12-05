module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Tyburec, Michal Kočvara, Martin
   Kružík, "Global weight optimization of frame structures with polynomial programming",
   arXiv:2211.14066, https://arxiv.org/abs/2211.14066, DOI:
   https://doi.org/10.1007/s00158-023-03715-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14066.Formulation

/-!
# Structural Compliance Function and Monotonicity

This module formalizes the Moore–Penrose pseudoinverse representation and global antitonicity of
the structural compliance function `c_j(a) = f_jᵀ K_j(a)† f_j` on the nonnegative design orthant,
following the first part of Section 3.2 (`sec:complprop`) of Tyburec, Kočvara, and Kružík
(`arXiv:2211.14066v2`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_14066.range_mulVecLin_le_of_posSemidef_sub` and
  `Papers.arxiv_2211_14066.dotProduct_covariancePseudoInverse_anti`: Loewner-order range
  monotonicity and quadratic-form antitonicity of the Moore–Penrose pseudoinverse on
  positive-semidefinite matrices.
* `Papers.arxiv_2211_14066.StructuralFrame.compliance` and
  `Papers.arxiv_2211_14066.StructuralFrame.InStiffnessRange`: Moore–Penrose compliance functional
  and static-equilibrium range condition.
* `Papers.arxiv_2211_14066.StructuralFrame.pmiMatrix_posSemidef_iff_compliance`: equivalence
  between positive semidefiniteness of the compliance PMI block and `f_j ∈ Im(K_j(a)) ∧ c_j(a) ≤ c`.
* `Papers.arxiv_2211_14066.StructuralFrame.inStiffnessRange_and_compliance_anti`,
  `Papers.arxiv_2211_14066.StructuralFrame.inStiffnessRange_mono`, and
  `Papers.arxiv_2211_14066.StructuralFrame.compliance_anti`: global nonincreasingness of
  compliance across all nonnegative designs satisfying equilibrium solvability.

## Source correspondence

* Section `sec:complprop`, equation `eq:complfun` and range condition `eq:inimi`:
  `StructuralFrame.compliance`, `StructuralFrame.InStiffnessRange`, and
  `StructuralFrame.pmiMatrix_posSemidef_iff_compliance`.
* Proposition `prop:quasiconvex`: `StructuralFrame.inStiffnessRange_and_compliance_anti` and
  `StructuralFrame.compliance_anti`.

## Formalization notes

Proposition `prop:quasiconvex` itself is proved globally on `0 ≤ a ≤ b` via Loewner
monotonicity of the compliance PMI block (see `ComplianceSensitivity.lean` and
`README.md#formalization-notes` for the boundary rank-jump analysis of the derivative formula used
in the paper's proof).
-/

@[expose] public section

open scoped Matrix MatrixOrder

namespace Papers.arxiv_2211_14066

section LoewnerHelpers

private theorem transpose_eq_of_posSemidef {n : Type*} {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    Mᵀ = M := by simpa using hM.isHermitian.eq

private theorem posSemidef_fromBlocks_zero_bottomRight {m n : Type*} [Finite m] [Finite n]
    {D : Matrix n n ℝ} (hD : D.PosSemidef) :
    (Matrix.fromBlocks (0 : Matrix m m ℝ) 0 0 D).PosSemidef := by
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun z ↦ ?_⟩
  · ext (_ | i) (_ | j) <;> simp [Matrix.conjTranspose_apply, star_trivial]
    simpa using hD.isHermitian.apply _ _
  · rw [star_trivial, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
    simpa [Matrix.zero_mulVec] using hD.dotProduct_mulVec_nonneg (z ∘ Sum.inr)

/-- If `A` and `B - A` are positive semidefinite, then the column space of `A` is contained in
the column space of `B`. -/
theorem range_mulVecLin_le_of_posSemidef_sub {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : (B - A).PosSemidef) :
    LinearMap.range A.mulVecLin ≤ LinearMap.range B.mulVecLin := by
  classical
  have hB_psd : B.PosSemidef := sub_add_cancel B A ▸ hB.add hA
  have hS : (Matrix.fromBlocks A A A B).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun z ↦ ?_⟩
    · ext (_ | i) (_ | j) <;>
        (simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂];
         first | simpa using hA.isHermitian.apply _ _ | simpa using hB_psd.isHermitian.apply _ _)
    · rw [star_trivial, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
      have h1 : (z ∘ Sum.inl) ⬝ᵥ (A *ᵥ (z ∘ Sum.inr)) =
          (z ∘ Sum.inr) ⬝ᵥ (A *ᵥ (z ∘ Sum.inl)) := by
        rw [← Matrix.dotProduct_transpose_mulVec, transpose_eq_of_posSemidef hA, dotProduct_comm]
      have hBsplit : B *ᵥ (z ∘ Sum.inr) = (B - A) *ᵥ (z ∘ Sum.inr) + A *ᵥ (z ∘ Sum.inr) := by
        rw [← Matrix.add_mulVec, sub_add_cancel]
      have hsum : (z ∘ Sum.inl + z ∘ Sum.inr) ⬝ᵥ (A *ᵥ (z ∘ Sum.inl + z ∘ Sum.inr)) =
          (z ∘ Sum.inl) ⬝ᵥ (A *ᵥ (z ∘ Sum.inl)) + (z ∘ Sum.inl) ⬝ᵥ (A *ᵥ (z ∘ Sum.inr)) +
            ((z ∘ Sum.inr) ⬝ᵥ (A *ᵥ (z ∘ Sum.inl)) + (z ∘ Sum.inr) ⬝ᵥ (A *ᵥ (z ∘ Sum.inr))) := by
        simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]; ring
      rw [hBsplit, dotProduct_add, dotProduct_add, dotProduct_add]
      have hnn1 := hA.dotProduct_mulVec_nonneg (z ∘ Sum.inl + z ∘ Sum.inr)
      have hnn2 := hB.dotProduct_mulVec_nonneg (z ∘ Sum.inr)
      simp only [star_trivial] at hnn1 hnn2; linarith
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := hS.range_toEuclideanLin_toBlocks₂₁_le ⟨WithLp.toLp 2 x, rfl⟩
  exact ⟨y.ofLp, congrArg WithLp.ofLp hy⟩

/-- Loewner-order antitonicity of the Moore–Penrose pseudoinverse quadratic form: if `A` and
`B - A` are positive semidefinite and `f ∈ range A.mulVecLin`, then
`f ⬝ᵥ (B† *ᵥ f) ≤ f ⬝ᵥ (A† *ᵥ f)`. -/
theorem dotProduct_covariancePseudoInverse_anti {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : (B - A).PosSemidef)
    {f : ι → ℝ} (hf : f ∈ LinearMap.range A.mulVecLin) :
    dotProduct f (B.covariancePseudoInverse.mulVec f) ≤
      dotProduct f (A.covariancePseudoInverse.mulVec f) := by
  let c := dotProduct f (A.covariancePseudoInverse.mulVec f)
  let blk := fun M : Matrix ι ι ℝ ↦ Matrix.fromBlocks
    (Matrix.of fun _ _ : Unit ↦ c) (-Matrix.replicateRow Unit f) (-Matrix.replicateCol Unit f) M
  have hSA : (blk A).PosSemidef := (fromBlocks_scalar_posSemidef_iff hA f c).mpr ⟨hf, le_rfl⟩
  have hdiff : blk B - blk A = Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) 0 0 (B - A) := by
    ext (_ | i) (_ | j) <;> simp [blk]
  have hSB : (blk B).PosSemidef := sub_add_cancel (blk B) (blk A) ▸
    hdiff ▸ (posSemidef_fromBlocks_zero_bottomRight hB).add hSA
  exact ((fromBlocks_scalar_posSemidef_iff (sub_add_cancel B A ▸ hB.add hA) f c).mp hSB).2

/-- For a positive-semidefinite matrix `M`, any solution `u` to `M *ᵥ u = f` satisfies
`f ⬝ᵥ (M† *ᵥ f) = f ⬝ᵥ u`. -/
theorem dotProduct_covariancePseudoInverse_eq_of_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {f u : ι → ℝ} (hu : M *ᵥ u = f) :
    dotProduct f (M.covariancePseudoInverse *ᵥ f) = dotProduct f u := by
  calc
    f ⬝ᵥ (M.covariancePseudoInverse *ᵥ f)
        = (M.covariancePseudoInverse *ᵥ (M *ᵥ u)) ⬝ᵥ (M *ᵥ u) := by rw [hu, dotProduct_comm]
    _ = u ⬝ᵥ (Mᵀ *ᵥ (M.covariancePseudoInverse *ᵥ (M *ᵥ u))) :=
          (Matrix.dotProduct_transpose_mulVec M u _).symm
    _ = ((Mᵀ * M.covariancePseudoInverse * M) *ᵥ u) ⬝ᵥ u := by
          rw [dotProduct_comm]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = f ⬝ᵥ u := by
          rw [transpose_eq_of_posSemidef hM, Matrix.mul_covariancePseudoInverse_mul hM, hu]

end LoewnerHelpers

namespace StructuralFrame

/-- Structural compliance `c_j(a) = f_jᵀ K_j(a)† f_j` for load case `j` at design `a`. -/
noncomputable def compliance (P : StructuralFrame) (j : Fin P.nlc) (a : Fin P.ne → ℝ) : ℝ :=
  dotProduct (P.force j) ((P.stiffnessMat j a).covariancePseudoInverse.mulVec (P.force j))

theorem compliance_def (P : StructuralFrame) (j : Fin P.nlc) (a : Fin P.ne → ℝ) :
    P.compliance j a =
      dotProduct (P.force j) ((P.stiffnessMat j a).covariancePseudoInverse.mulVec (P.force j)) :=
  rfl

/-- Static-equilibrium range condition `f_j ∈ Im(K_j(a))` for load case `j` at design `a`. -/
def InStiffnessRange (P : StructuralFrame) (j : Fin P.nlc) (a : Fin P.ne → ℝ) : Prop :=
  P.force j ∈ LinearMap.range (P.stiffnessMat j a).mulVecLin

theorem inStiffnessRange_def (P : StructuralFrame) (j : Fin P.nlc) (a : Fin P.ne → ℝ) :
    P.InStiffnessRange j a = (P.force j ∈ LinearMap.range (P.stiffnessMat j a).mulVecLin) := rfl

@[simp, grind =]
theorem inStiffnessRange_iff (P : StructuralFrame) (j : Fin P.nlc) (a : Fin P.ne → ℝ) :
    P.InStiffnessRange j a ↔
      ∃ u : Fin (P.ndof j) → ℝ, (P.stiffnessMat j a).mulVec u = P.force j := Iff.rfl

/-- Structural compliance is nonnegative for every design vector. -/
theorem compliance_nonneg (P : StructuralFrame) (j : Fin P.nlc) (a : Fin P.ne → ℝ) :
    0 ≤ P.compliance j a := by
  simpa [compliance_def] using
    (Matrix.posSemidef_covariancePseudoInverse (P.stiffnessMat j a)).dotProduct_mulVec_nonneg
      (P.force j)

/-- Positive semidefiniteness of the compliance PMI block on `a ≥ 0` is equivalent to
`f_j ∈ Im(K_j(a))` together with `c_j(a) ≤ c`. -/
theorem pmiMatrix_posSemidef_iff_compliance {P : StructuralFrame} (hP : P.IsAdmissible)
    (j : Fin P.nlc) (c : ℝ) {a : Fin P.ne → ℝ} (ha : ∀ e, 0 ≤ a e) :
    (P.pmiMatrix j c a).PosSemidef ↔ P.InStiffnessRange j a ∧ P.compliance j a ≤ c :=
  P.pmiMatrix_posSemidef_iff hP j c ha

/-- Semidefinite feasibility of `a` is equivalent to nonnegativity of `a` together with
equilibrium range membership and `c_j(a) ≤ c̄_j` across all load cases. -/
theorem isSDPFeasible_iff_compliance {P : StructuralFrame} (hP : P.IsAdmissible)
    (a : Fin P.ne → ℝ) :
    P.IsSDPFeasible a ↔
      (∀ e, 0 ≤ a e) ∧ ∀ j, P.InStiffnessRange j a ∧ P.compliance j a ≤ P.compBound j := by
  rw [isSDPFeasible_iff]
  exact and_congr_right fun ha ↦ forall_congr' fun j ↦
    P.pmiMatrix_posSemidef_iff_compliance hP j (P.compBound j) ha

/-- For any equilibrium displacement `u` solving `K_j(a) u = f_j` on `a ≥ 0`, `c_j(a) = f_jᵀ u`. -/
theorem compliance_eq_dotProduct_of_mulVec {P : StructuralFrame} (hP : P.IsAdmissible)
    (j : Fin P.nlc) {a : Fin P.ne → ℝ} (ha : ∀ e, 0 ≤ a e)
    {u : Fin (P.ndof j) → ℝ} (hu : (P.stiffnessMat j a).mulVec u = P.force j) :
    P.compliance j a = dotProduct (P.force j) u :=
  dotProduct_covariancePseudoInverse_eq_of_mulVec (P.stiffnessMat_posSemidef hP j ha) hu

/-- On strictly positive designs under `IsPosDefOnPos`, every load vector lies in `Im(K_j(a))`. -/
theorem inStiffnessRange_of_posDef {P : StructuralFrame} (hpos : P.IsPosDefOnPos)
    {a : Fin P.ne → ℝ} (ha : ∀ e, 0 < a e) (j : Fin P.nlc) : P.InStiffnessRange j a := by
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (hpos.posDef ha j).isUnit
  exact ⟨(P.stiffnessMat j a)⁻¹.mulVec (P.force j), by
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit,
      Matrix.one_mulVec]⟩

/-- On strictly positive designs under `IsPosDefOnPos`, `c_j(a) = f_jᵀ K_j(a)⁻¹ f_j`. -/
theorem compliance_eq_dotProduct_inv_of_posDef {P : StructuralFrame} (hpos : P.IsPosDefOnPos)
    {a : Fin P.ne → ℝ} (ha : ∀ e, 0 < a e) (j : Fin P.nlc) :
    P.compliance j a = dotProduct (P.force j) ((P.stiffnessMat j a)⁻¹.mulVec (P.force j)) := by
  rw [compliance_def, Matrix.covariancePseudoInverse_of_posDef (hpos.posDef ha j)]

/-- On the nonnegative orthant, increasing cross-section areas preserves `f_j ∈ Im(K_j(a))` and
cannot increase compliance `c_j(a)`. -/
theorem inStiffnessRange_and_compliance_anti {P : StructuralFrame} (hP : P.IsAdmissible)
    (j : Fin P.nlc) {a b : Fin P.ne → ℝ} (ha : ∀ e, 0 ≤ a e) (hab : ∀ e, a e ≤ b e)
    (hfa : P.InStiffnessRange j a) :
    P.InStiffnessRange j b ∧ P.compliance j b ≤ P.compliance j a := by
  let c := P.compliance j a
  have hpmi_a : (P.pmiMatrix j c a).PosSemidef :=
    (P.pmiMatrix_posSemidef_iff_compliance hP j c ha).mpr ⟨hfa, le_rfl⟩
  have hdiff : P.pmiMatrix j c b - P.pmiMatrix j c a =
      Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) 0 0 (P.stiffnessMat j b - P.stiffnessMat j a) := by
    ext (_ | r) (_ | s) <;> simp [pmiMatrix_def]
  have hpmi_b : (P.pmiMatrix j c b).PosSemidef := by
    rw [← sub_add_cancel (P.pmiMatrix j c b) (P.pmiMatrix j c a), hdiff]
    exact (posSemidef_fromBlocks_zero_bottomRight (P.stiffnessMat_mono hP j ha hab)).add hpmi_a
  exact (P.pmiMatrix_posSemidef_iff_compliance hP j c fun e ↦ (ha e).trans (hab e)).mp hpmi_b

/-- Monotonicity of stiffness range inclusion on nonnegative designs. -/
theorem inStiffnessRange_mono {P : StructuralFrame} (hP : P.IsAdmissible)
    (j : Fin P.nlc) {a b : Fin P.ne → ℝ} (ha : ∀ e, 0 ≤ a e) (hab : ∀ e, a e ≤ b e)
    (hfa : P.InStiffnessRange j a) : P.InStiffnessRange j b :=
  (P.inStiffnessRange_and_compliance_anti hP j ha hab hfa).1

/-- Antitonicity of structural compliance on nonnegative designs whenever `f_j ∈ Im(K_j(a))`. -/
theorem compliance_anti {P : StructuralFrame} (hP : P.IsAdmissible)
    (j : Fin P.nlc) {a b : Fin P.ne → ℝ} (ha : ∀ e, 0 ≤ a e) (hab : ∀ e, a e ≤ b e)
    (hfa : P.InStiffnessRange j a) : P.compliance j b ≤ P.compliance j a :=
  (P.inStiffnessRange_and_compliance_anti hP j ha hab hfa).2

end StructuralFrame

end Papers.arxiv_2211_14066
