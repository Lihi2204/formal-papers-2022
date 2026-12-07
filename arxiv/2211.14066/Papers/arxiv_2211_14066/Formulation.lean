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

public import TauCeti.Analysis.Matrix.SchurComplement

/-!
# Global Weight Optimization of Frame Structures: Problem Formulation

This module formalizes the mathematical optimization problem of minimizing the weight of a
linear-elastic bending-resistant frame structure subject to compliance bounds across multiple
loading scenarios, following Section 3.1 of Tyburec, Kočvara, and Kružík (`arXiv:2211.14066v2`)
under standard Lean axioms.

For a structural frame with `ne` design elements and `nlc` load cases, each load case `j` has a
stiffness matrix `K_j(a)` depending polynomially (up to degree 3) on the nonnegative element
cross-section variables `a : Fin ne → ℝ` via positive-semidefinite coefficient matrices. Using
block-matrix Schur complements and the Moore–Penrose pseudoinverse
(`Matrix.covariancePseudoInverse`), the original equilibrium-constrained compliance formulation
`(eq:original)` is proved equivalent to the nonlinear semidefinite program `(eq:sdp)` for all
nonnegative design vectors, including those at which `K_j(a)` is singular. We further establish
closedness of the semidefinite feasible set, compactness of weight sublevel sets, and existence of
global minimizers whenever the feasible set is nonempty.

## Main declarations

* `Papers.arxiv_2211_14066.fromBlocks_scalar_posSemidef_iff` and
  `Papers.arxiv_2211_14066.fromBlocks_scalar_posSemidef_iff_exists`: generalized Schur complement
  characterization of positive semidefiniteness for `(1 + ι) × (1 + ι)` block matrices with
  possibly singular lower-right block `K`.
* `Papers.arxiv_2211_14066.fromBlocks_scalar_add_posSemidef_iff`: positive off-diagonal variant
  used for the partitioned matrix condition.
* `Papers.arxiv_2211_14066.StructuralFrame`: pure-data representation of a frame
  weight-optimization instance.
* `Papers.arxiv_2211_14066.StructuralFrame.IsAdmissible`,
  `Papers.arxiv_2211_14066.StructuralFrame.IsPosDefOnPos`: standing problem admissibility and
  positive definiteness on strictly positive designs.
* `Papers.arxiv_2211_14066.StructuralFrame.weight`,
  `Papers.arxiv_2211_14066.StructuralFrame.stiffnessPolyPart`,
  `Papers.arxiv_2211_14066.StructuralFrame.stiffnessMat`,
  `Papers.arxiv_2211_14066.StructuralFrame.pmiMatrix`:
  objective and polynomial stiffness assembly.
* `Papers.arxiv_2211_14066.StructuralFrame.IsEquilibriumFeasible`,
  `Papers.arxiv_2211_14066.StructuralFrame.IsSDPFeasible`,
  `Papers.arxiv_2211_14066.StructuralFrame.isEquilibriumFeasible_iff_isSDPFeasible`,
  `Papers.arxiv_2211_14066.StructuralFrame.sInf_weight_isEquilibriumFeasible_eq_optWeight`:
  equivalence between the equilibrium formulation and the nonlinear SDP formulation.
* `Papers.arxiv_2211_14066.StructuralFrame.isClosed_isSDPFeasible`,
  `Papers.arxiv_2211_14066.StructuralFrame.optWeight`,
  `Papers.arxiv_2211_14066.StructuralFrame.globalMinSet`,
  `Papers.arxiv_2211_14066.StructuralFrame.exists_globalMinimizer_of_nonempty`:
  topological closedness, sublevel compactness, and global minimizer attainment.
* `Papers.arxiv_2211_14066.unitBarFrame`: concrete single-element frame witness satisfying all
  standing hypotheses.

## Source correspondence

* Section `sec:optproblem`, problem `eq:original` (`eq:original_weight`, `eq:original_equilibrium`,
  `eq:original_compliances`, `eq:original_areas`): `StructuralFrame.weight` and
  `StructuralFrame.IsEquilibriumFeasible`.
* Equation `eq:polydep`: `StructuralFrame.stiffnessPolyPart` and `StructuralFrame.stiffnessMat`.
* Assumption `ass:posdef`: `StructuralFrame.IsPosDefOnPos`.
* Problem `eq:sdp` (`eq:pmi`, `eq:nonneg`): `StructuralFrame.pmiMatrix` and
  `StructuralFrame.IsSDPFeasible`.
* Equivalence `eq:original ↔ eq:sdp`: `StructuralFrame.isEquilibriumFeasible_iff_isSDPFeasible`
  and `StructuralFrame.sInf_weight_isEquilibriumFeasible_eq_optWeight`.
* Equation `eq:constant` sign convention: `fromBlocks_scalar_add_posSemidef_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix MatrixOrder

namespace Papers.arxiv_2211_14066

section BlockSchur

private theorem isHermitian_fromBlocks_scalar {ι : Type*} {K : Matrix ι ι ℝ}
    (hK : K.IsHermitian) (f : ι → ℝ) (c : ℝ) :
    (Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ c) (-Matrix.replicateRow Unit f)
      (-Matrix.replicateCol Unit f) K).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_neg,
    Matrix.conjTranspose_neg, Matrix.conjTranspose_replicateCol,
    Matrix.conjTranspose_replicateRow, hK.eq]
  ext (_ | i) (_ | j) <;> simp

private theorem mulVec_covariancePseudoInverse_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : K.PosSemidef) {f u : ι → ℝ} (hu : K *ᵥ u = f) :
    K *ᵥ (K.covariancePseudoInverse *ᵥ f) = f := by
  calc
    K *ᵥ (K.covariancePseudoInverse *ᵥ f)
        = K *ᵥ (K.covariancePseudoInverse *ᵥ (K *ᵥ u)) := by rw [hu]
    _ = (K * K.covariancePseudoInverse * K) *ᵥ u := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = f := by rw [Matrix.mul_covariancePseudoInverse_mul hK, hu]

private theorem dotProduct_eq_covariancePseudoInverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : K.PosSemidef) {f u : ι → ℝ} (hu : K *ᵥ u = f) :
    f ⬝ᵥ (K.covariancePseudoInverse *ᵥ f) = f ⬝ᵥ u := by
  have hKt : Kᵀ = K := by simpa using hK.isHermitian.eq
  calc
    f ⬝ᵥ (K.covariancePseudoInverse *ᵥ f)
        = (K *ᵥ u) ⬝ᵥ (K.covariancePseudoInverse *ᵥ (K *ᵥ u)) := by rw [hu]
    _ = (u ᵥ* Kᵀ) ⬝ᵥ ((K.covariancePseudoInverse * K) *ᵥ u) := by
        rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
    _ = u ⬝ᵥ ((Kᵀ * (K.covariancePseudoInverse * K)) *ᵥ u) := by
        rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    _ = u ⬝ᵥ (K *ᵥ u) := by
        rw [hKt, ← Matrix.mul_assoc, Matrix.mul_covariancePseudoInverse_mul hK]
    _ = f ⬝ᵥ u := by rw [hu]; exact dotProduct_comm _ _

private theorem dotProduct_fromBlocks_scalar_mulVec {ι : Type*} [Fintype ι]
    {K : Matrix ι ι ℝ} (hK : K.IsHermitian) {f u : ι → ℝ} (hu : K *ᵥ u = f) (c : ℝ)
    (z : Unit ⊕ ι → ℝ) :
    z ⬝ᵥ (Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ c) (-Matrix.replicateRow Unit f)
        (-Matrix.replicateCol Unit f) K *ᵥ z) =
      (z (Sum.inl ()) • u - z ∘ Sum.inr) ⬝ᵥ K *ᵥ (z (Sum.inl ()) • u - z ∘ Sum.inr) +
        (c - f ⬝ᵥ u) * z (Sum.inl ()) ^ 2 := by
  have hKt : Kᵀ = K := by simpa using hK.eq
  have huKv : u ⬝ᵥ K *ᵥ (z ∘ Sum.inr) = f ⬝ᵥ (z ∘ Sum.inr) := by
    rw [← Matrix.dotProduct_transpose_mulVec, hKt, hu]
    exact dotProduct_comm _ _
  have hvKu : (z ∘ Sum.inr) ⬝ᵥ K *ᵥ u = f ⬝ᵥ (z ∘ Sum.inr) := by
    rw [hu]; exact dotProduct_comm _ _
  have huKu : u ⬝ᵥ K *ᵥ u = f ⬝ᵥ u := by rw [hu]; exact dotProduct_comm _ _
  have hA : (Matrix.of fun _ _ : Unit ↦ c) *ᵥ (z ∘ Sum.inl) = fun _ ↦ c * z (Sum.inl ()) := by
    ext; simp [Matrix.mulVec, dotProduct]
  have hrow : (-Matrix.replicateRow Unit f) *ᵥ (z ∘ Sum.inr) =
      fun _ ↦ -(f ⬝ᵥ (z ∘ Sum.inr)) := by
    ext; simp [Matrix.mulVec, dotProduct]
  have hcol : (-Matrix.replicateCol Unit f) *ᵥ (z ∘ Sum.inl) = -(z (Sum.inl ()) • f) := by
    ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
  have h1 : (z ∘ Sum.inl) ⬝ᵥ (fun _ : Unit ↦ c * z (Sum.inl ()) - f ⬝ᵥ (z ∘ Sum.inr)) =
      c * z (Sum.inl ()) ^ 2 - z (Sum.inl ()) * (f ⬝ᵥ (z ∘ Sum.inr)) := by
    simp [dotProduct]; ring
  have h2 : (z ∘ Sum.inr) ⬝ᵥ (-(z (Sum.inl ()) • f) + K *ᵥ (z ∘ Sum.inr)) =
      -(z (Sum.inl ()) * (f ⬝ᵥ (z ∘ Sum.inr))) + (z ∘ Sum.inr) ⬝ᵥ K *ᵥ (z ∘ Sum.inr) := by
    simp [dotProduct_add, dotProduct_neg, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  have h3 : (z (Sum.inl ()) • u - z ∘ Sum.inr) ⬝ᵥ K *ᵥ (z (Sum.inl ()) • u - z ∘ Sum.inr) =
      z (Sum.inl ()) ^ 2 * (f ⬝ᵥ u) - 2 * z (Sum.inl ()) * (f ⬝ᵥ (z ∘ Sum.inr)) +
        (z ∘ Sum.inr) ⬝ᵥ K *ᵥ (z ∘ Sum.inr) := by
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, huKv, hvKu, huKu]
    ring
  rw [Matrix.fromBlocks_mulVec, Matrix.dotProduct_block, hA, hrow, hcol]
  change (z ∘ Sum.inl) ⬝ᵥ (fun _ : Unit ↦ c * z (Sum.inl ()) - f ⬝ᵥ (z ∘ Sum.inr)) +
      (z ∘ Sum.inr) ⬝ᵥ (-(z (Sum.inl ()) • f) + K *ᵥ (z ∘ Sum.inr)) = _
  rw [h1, h2, h3]
  ring

/-- A `(1 + ι) × (1 + ι)` real symmetric block matrix `[c, -fᵀ; -f, K]` with positive-semidefinite
lower-right block `K` is positive semidefinite if and only if `f` lies in the range of `K` and
`f ⬝ᵥ (K⁺ *ᵥ f) ≤ c`. This holds without requiring `K` to be nonsingular. -/
theorem fromBlocks_scalar_posSemidef_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : K.PosSemidef) (f : ι → ℝ) (c : ℝ) :
    (Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ c) (-Matrix.replicateRow Unit f)
        (-Matrix.replicateCol Unit f) K).PosSemidef ↔
      f ∈ LinearMap.range K.mulVecLin ∧ dotProduct f (K.covariancePseudoInverse.mulVec f) ≤ c := by
  set S := Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ c) (-Matrix.replicateRow Unit f)
    (-Matrix.replicateCol Unit f) K
  constructor
  · intro hS
    refine ⟨?_, ?_⟩
    · have hrange := hS.range_toEuclideanLin_toBlocks₂₁_le
      have hx : WithLp.toLp 2 f ∈ LinearMap.range S.toBlocks₂₁.toEuclideanLin := by
        refine ⟨WithLp.toLp 2 fun _ : Unit ↦ (-1 : ℝ), ?_⟩
        ext i
        simp [S, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      obtain ⟨y, hy⟩ := hrange hx
      refine ⟨y.ofLp, ?_⟩
      simpa [S, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrArg WithLp.ofLp hy
    · have hS' : (Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ c)
          (-Matrix.replicateRow Unit f) (-Matrix.replicateRow Unit f)ᴴ K).PosSemidef := by
        simpa [Matrix.conjTranspose_neg, Matrix.conjTranspose_replicateRow] using hS
      have hdiag : 0 ≤ ((Matrix.of fun _ _ : Unit ↦ c) -
          (-Matrix.replicateRow Unit f) * K.covariancePseudoInverse *
            (-Matrix.replicateRow Unit f)ᴴ) () () :=
        hS'.schur_complement₂₂_covariancePseudoInverse.diag_nonneg
      have hmul : (-Matrix.replicateRow Unit f) * K.covariancePseudoInverse *
          (-Matrix.replicateRow Unit f)ᴴ =
          Matrix.of fun _ _ : Unit ↦ f ⬝ᵥ (K.covariancePseudoInverse *ᵥ f) := by
        rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_replicateRow, star_trivial,
          Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul, neg_neg, Matrix.mul_assoc,
          ← Matrix.replicateCol_mulVec, Matrix.replicateRow_mul_replicateCol]
      rw [hmul] at hdiag
      simpa using hdiag
  · rintro ⟨⟨u, hu⟩, hle⟩
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_fromBlocks_scalar hK.isHermitian f c, fun z ↦ ?_⟩
    rw [star_trivial, dotProduct_fromBlocks_scalar_mulVec hK.isHermitian
      (mulVec_covariancePseudoInverse_self hK hu) c z]
    exact add_nonneg (by simpa using hK.dotProduct_mulVec_nonneg (z (Sum.inl ()) •
      (K.covariancePseudoInverse *ᵥ f) - z ∘ Sum.inr))
      (mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg _))

/-- A `(1 + ι) × (1 + ι)` real symmetric block matrix `[c, -fᵀ; -f, K]` with positive-semidefinite
lower-right block `K` is positive semidefinite if and only if there exists `u : ι → ℝ` solving
`K *ᵥ u = f` with `f ⬝ᵥ u ≤ c`. -/
theorem fromBlocks_scalar_posSemidef_iff_exists {ι : Type*} [Fintype ι]
    {K : Matrix ι ι ℝ} (hK : K.PosSemidef) (f : ι → ℝ) (c : ℝ) :
    (Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ c) (-Matrix.replicateRow Unit f)
        (-Matrix.replicateCol Unit f) K).PosSemidef ↔
      ∃ u : ι → ℝ, K.mulVec u = f ∧ dotProduct f u ≤ c := by
  classical
  rw [fromBlocks_scalar_posSemidef_iff hK]
  constructor
  · rintro ⟨⟨v, hv⟩, hle⟩
    exact ⟨K.covariancePseudoInverse *ᵥ f, mulVec_covariancePseudoInverse_self hK hv, hle⟩
  · rintro ⟨u, hu, hle⟩
    refine ⟨⟨u, hu⟩, ?_⟩
    rwa [dotProduct_eq_covariancePseudoInverse hK hu]

/-- Positive off-diagonal variant of `fromBlocks_scalar_posSemidef_iff` for `[c, fᵀ; f, K]`. -/
theorem fromBlocks_scalar_add_posSemidef_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : K.PosSemidef) (f : ι → ℝ) (c : ℝ) :
    (Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ c) (Matrix.replicateRow Unit f)
        (Matrix.replicateCol Unit f) K).PosSemidef ↔
      f ∈ LinearMap.range K.mulVecLin ∧ dotProduct f (K.covariancePseudoInverse.mulVec f) ≤ c := by
  have hrew : Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ c) (Matrix.replicateRow Unit f)
      (Matrix.replicateCol Unit f) K =
      Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ c) (-Matrix.replicateRow Unit (-f))
        (-Matrix.replicateCol Unit (-f)) K := by
    ext (_ | i) (_ | j) <;> simp
  rw [hrew, fromBlocks_scalar_posSemidef_iff hK (-f) c]
  simp [Matrix.mulVec_neg, dotProduct_neg]

end BlockSchur

/-- Data defining a frame structure weight-optimization problem with multiple load cases and
degree-at-most-three polynomial stiffness dependence on element cross-section parameters. -/
@[ext]
structure StructuralFrame where
  /-- Number of structural elements (design variables). -/
  ne : ℕ
  /-- Number of loading scenarios. -/
  nlc : ℕ
  /-- Number of degrees of freedom in each load case. -/
  ndof : Fin nlc → ℕ
  /-- Element material densities `ρ_e`. -/
  density : Fin ne → ℝ
  /-- Element volume multipliers `ℓ_e`. -/
  volMult : Fin ne → ℝ
  /-- Upper compliance bounds `c̄_j` for each load case. -/
  compBound : Fin nlc → ℝ
  /-- Generalized nodal force vectors `f_j` for each load case. -/
  force : (j : Fin nlc) → (Fin (ndof j) → ℝ)
  /-- Design-independent stiffness matrix `K_{j,0}` for each load case. -/
  stiffnessConst : (j : Fin nlc) → Matrix (Fin (ndof j)) (Fin (ndof j)) ℝ
  /-- Element polynomial stiffness coefficients `K^{(k+1)}_{j,e}` for `k ∈ {0, 1, 2}`. -/
  stiffnessCoeff : (j : Fin nlc) → Fin ne → Fin 3 → Matrix (Fin (ndof j)) (Fin (ndof j)) ℝ

namespace StructuralFrame

/-- Standing admissibility predicate for a frame structure problem: positive densities, volume
multipliers, and compliance bounds, nonzero load vectors, and positive-semidefinite constant and
element-coefficient stiffness matrices. -/
def IsAdmissible (P : StructuralFrame) : Prop :=
  (∀ e, 0 < P.density e) ∧ (∀ e, 0 < P.volMult e) ∧ (∀ j, 0 < P.compBound j) ∧
    (∀ j, P.force j ≠ 0) ∧ (∀ j, (P.stiffnessConst j).PosSemidef) ∧
    (∀ j e k, (P.stiffnessCoeff j e k).PosSemidef)

theorem isAdmissible_def (P : StructuralFrame) :
    P.IsAdmissible =
      ((∀ e, 0 < P.density e) ∧ (∀ e, 0 < P.volMult e) ∧ (∀ j, 0 < P.compBound j) ∧
        (∀ j, P.force j ≠ 0) ∧ (∀ j, (P.stiffnessConst j).PosSemidef) ∧
        (∀ j e k, (P.stiffnessCoeff j e k).PosSemidef)) :=
  rfl

@[simp, grind =]
theorem isAdmissible_iff (P : StructuralFrame) :
    P.IsAdmissible ↔
      (∀ e, 0 < P.density e) ∧ (∀ e, 0 < P.volMult e) ∧ (∀ j, 0 < P.compBound j) ∧
        (∀ j, P.force j ≠ 0) ∧ (∀ j, (P.stiffnessConst j).PosSemidef) ∧
        (∀ j e k, (P.stiffnessCoeff j e k).PosSemidef) :=
  Iff.rfl

/-- Element densities are strictly positive in an admissible frame. -/
theorem IsAdmissible.density_pos {P : StructuralFrame} (hP : P.IsAdmissible) (e : Fin P.ne) :
    0 < P.density e := hP.1 e

/-- Element volume multipliers are strictly positive in an admissible frame. -/
theorem IsAdmissible.volMult_pos {P : StructuralFrame} (hP : P.IsAdmissible) (e : Fin P.ne) :
    0 < P.volMult e := hP.2.1 e

/-- Compliance upper bounds are strictly positive in an admissible frame. -/
theorem IsAdmissible.compBound_pos {P : StructuralFrame} (hP : P.IsAdmissible) (j : Fin P.nlc) :
    0 < P.compBound j := hP.2.2.1 j

/-- Generalized force vectors are nonzero in an admissible frame. -/
theorem IsAdmissible.force_ne_zero {P : StructuralFrame} (hP : P.IsAdmissible) (j : Fin P.nlc) :
    P.force j ≠ 0 := hP.2.2.2.1 j

/-- Constant stiffness matrices are positive semidefinite in an admissible frame. -/
theorem IsAdmissible.stiffnessConst_posSemidef {P : StructuralFrame} (hP : P.IsAdmissible)
    (j : Fin P.nlc) : (P.stiffnessConst j).PosSemidef := hP.2.2.2.2.1 j

/-- Element polynomial stiffness coefficient matrices are positive semidefinite in an admissible
frame. -/
theorem IsAdmissible.stiffnessCoeff_posSemidef {P : StructuralFrame} (hP : P.IsAdmissible)
    (j : Fin P.nlc) (e : Fin P.ne) (k : Fin 3) : (P.stiffnessCoeff j e k).PosSemidef :=
  hP.2.2.2.2.2 j e k

/-- Total structural weight `∑ e, ρ_e * ℓ_e * a_e` for design vector `a`. -/
def weight (P : StructuralFrame) (a : Fin P.ne → ℝ) : ℝ :=
  ∑ e, P.density e * P.volMult e * a e

theorem weight_def (P : StructuralFrame) (a : Fin P.ne → ℝ) :
    P.weight a = ∑ e, P.density e * P.volMult e * a e := rfl

@[simp]
theorem weight_zero (P : StructuralFrame) : P.weight 0 = 0 := by simp [weight]

@[simp]
theorem weight_add (P : StructuralFrame) (a b : Fin P.ne → ℝ) :
    P.weight (a + b) = P.weight a + P.weight b := by
  simp [weight, mul_add, Finset.sum_add_distrib]

@[simp]
theorem weight_sub (P : StructuralFrame) (a b : Fin P.ne → ℝ) :
    P.weight (a - b) = P.weight a - P.weight b := by
  simp [weight, mul_sub, Finset.sum_sub_distrib]

@[simp]
theorem weight_smul (P : StructuralFrame) (c : ℝ) (a : Fin P.ne → ℝ) :
    P.weight (c • a) = c * P.weight a := by
  simp only [weight, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  ring

@[simp]
theorem weight_neg (P : StructuralFrame) (a : Fin P.ne → ℝ) : P.weight (-a) = -P.weight a := by
  simp [weight]

/-- Weight is nonnegative on nonnegative designs for admissible frames. -/
theorem weight_nonneg {P : StructuralFrame} (hP : P.IsAdmissible) {a : Fin P.ne → ℝ}
    (ha : ∀ e, 0 ≤ a e) : 0 ≤ P.weight a :=
  Finset.sum_nonneg fun e _ ↦
    mul_nonneg (mul_nonneg (hP.density_pos e).le (hP.volMult_pos e).le) (ha e)

/-- Weight is monotone in the design variables for admissible frames. -/
theorem weight_mono {P : StructuralFrame} (hP : P.IsAdmissible) {a b : Fin P.ne → ℝ}
    (hab : ∀ e, a e ≤ b e) : P.weight a ≤ P.weight b := by
  rw [← sub_nonneg, ← weight_sub]
  exact weight_nonneg hP fun e ↦ sub_nonneg.mpr (hab e)

/-- Every nonnegative design variable is bounded above by the structural weight divided by
`ρ_e * ℓ_e`. -/
theorem le_weight_div {P : StructuralFrame} (hP : P.IsAdmissible) {a : Fin P.ne → ℝ}
    (ha : ∀ e, 0 ≤ a e) (e : Fin P.ne) :
    a e ≤ P.weight a / (P.density e * P.volMult e) := by
  have hpos : 0 < P.density e * P.volMult e := mul_pos (hP.density_pos e) (hP.volMult_pos e)
  refine (le_div_iff₀' hpos).mpr ?_
  exact Finset.single_le_sum (f := fun i ↦ P.density i * P.volMult i * a i)
    (fun i _ ↦ mul_nonneg (mul_nonneg (hP.density_pos i).le (hP.volMult_pos i).le) (ha i))
    (Finset.mem_univ e)

@[continuity, fun_prop]
theorem continuous_weight (P : StructuralFrame) : Continuous P.weight := by unfold weight; fun_prop

/-- Design-dependent polynomial portion of the stiffness matrix for load case `j`. -/
def stiffnessPolyPart (P : StructuralFrame) (j : Fin P.nlc) (a : Fin P.ne → ℝ) :
    Matrix (Fin (P.ndof j)) (Fin (P.ndof j)) ℝ :=
  ∑ e, ∑ k : Fin 3, (a e ^ (k.1 + 1)) • P.stiffnessCoeff j e k

theorem stiffnessPolyPart_def (P : StructuralFrame) (j : Fin P.nlc) (a : Fin P.ne → ℝ) :
    P.stiffnessPolyPart j a = ∑ e, ∑ k : Fin 3, (a e ^ (k.1 + 1)) • P.stiffnessCoeff j e k :=
  rfl

@[simp]
theorem stiffnessPolyPart_zero (P : StructuralFrame) (j : Fin P.nlc) :
    P.stiffnessPolyPart j 0 = 0 := by simp [stiffnessPolyPart]

/-- The polynomial stiffness part is Hermitian for every design vector when `P` is admissible. -/
theorem stiffnessPolyPart_isHermitian {P : StructuralFrame} (hP : P.IsAdmissible)
    (j : Fin P.nlc) (a : Fin P.ne → ℝ) : (P.stiffnessPolyPart j a).IsHermitian := by
  rw [stiffnessPolyPart_def, Matrix.isHermitian_iff_isSelfAdjoint]
  refine isSelfAdjoint_sum _ fun e _ ↦ isSelfAdjoint_sum _ fun k _ ↦ ?_
  exact IsSelfAdjoint.smul (IsSelfAdjoint.all _) (hP.stiffnessCoeff_posSemidef j e k).isHermitian

/-- The polynomial stiffness part is symmetric for every design vector when `P` is admissible. -/
theorem stiffnessPolyPart_isSymm {P : StructuralFrame} (hP : P.IsAdmissible)
    (j : Fin P.nlc) (a : Fin P.ne → ℝ) : (P.stiffnessPolyPart j a).IsSymm := by
  simpa only [← Matrix.isHermitian_iff_isSymm] using stiffnessPolyPart_isHermitian hP j a

/-- The polynomial stiffness part is positive semidefinite on nonnegative designs. -/
theorem stiffnessPolyPart_posSemidef {P : StructuralFrame} (hP : P.IsAdmissible)
    (j : Fin P.nlc) {a : Fin P.ne → ℝ} (ha : ∀ e, 0 ≤ a e) :
    (P.stiffnessPolyPart j a).PosSemidef := by
  apply Matrix.posSemidef_sum; intro e _; apply Matrix.posSemidef_sum; intro k _
  exact (hP.stiffnessCoeff_posSemidef j e k).smul (pow_nonneg (ha e) _)

@[continuity, fun_prop]
theorem continuous_stiffnessPolyPart (P : StructuralFrame) (j : Fin P.nlc) :
    Continuous (P.stiffnessPolyPart j) := by unfold stiffnessPolyPart; fun_prop

/-- Total assembled stiffness matrix `K_j(a) = K_{j,0} + ∑_e ∑_{k=1}^3 a_e^k K^{(k)}_{j,e}`. -/
def stiffnessMat (P : StructuralFrame) (j : Fin P.nlc) (a : Fin P.ne → ℝ) :
    Matrix (Fin (P.ndof j)) (Fin (P.ndof j)) ℝ :=
  P.stiffnessConst j + P.stiffnessPolyPart j a

theorem stiffnessMat_def (P : StructuralFrame) (j : Fin P.nlc) (a : Fin P.ne → ℝ) :
    P.stiffnessMat j a = P.stiffnessConst j + P.stiffnessPolyPart j a := rfl

@[simp]
theorem stiffnessMat_zero (P : StructuralFrame) (j : Fin P.nlc) :
    P.stiffnessMat j 0 = P.stiffnessConst j := by simp [stiffnessMat]

/-- The assembled stiffness matrix is Hermitian for every design vector when `P` is admissible. -/
theorem stiffnessMat_isHermitian {P : StructuralFrame} (hP : P.IsAdmissible)
    (j : Fin P.nlc) (a : Fin P.ne → ℝ) : (P.stiffnessMat j a).IsHermitian :=
  (hP.stiffnessConst_posSemidef j).isHermitian.add (stiffnessPolyPart_isHermitian hP j a)

/-- The assembled stiffness matrix is symmetric for every design vector when `P` is admissible. -/
theorem stiffnessMat_isSymm {P : StructuralFrame} (hP : P.IsAdmissible)
    (j : Fin P.nlc) (a : Fin P.ne → ℝ) : (P.stiffnessMat j a).IsSymm := by
  simpa only [← Matrix.isHermitian_iff_isSymm] using stiffnessMat_isHermitian hP j a

/-- The assembled stiffness matrix is positive semidefinite on nonnegative designs. -/
theorem stiffnessMat_posSemidef {P : StructuralFrame} (hP : P.IsAdmissible)
    (j : Fin P.nlc) {a : Fin P.ne → ℝ} (ha : ∀ e, 0 ≤ a e) :
    (P.stiffnessMat j a).PosSemidef :=
  (hP.stiffnessConst_posSemidef j).add (stiffnessPolyPart_posSemidef hP j ha)

/-- Polynomial scaling identity for `K_j(c • a)` as a sum of degree `1, 2, 3` terms in `c`. -/
theorem stiffnessMat_smul_add (P : StructuralFrame) (j : Fin P.nlc) (c : ℝ) (a : Fin P.ne → ℝ) :
    P.stiffnessMat j (c • a) =
      P.stiffnessConst j +
        ∑ k : Fin 3, (c ^ (k.1 + 1)) • ∑ e, (a e ^ (k.1 + 1)) • P.stiffnessCoeff j e k := by
  simp only [stiffnessMat, stiffnessPolyPart, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

/-- Stiffness matrices are Loewner-monotone on the nonnegative orthant: `0 ≤ a ≤ b` implies
`K_j(b) - K_j(a)` is positive semidefinite. -/
theorem stiffnessMat_mono {P : StructuralFrame} (hP : P.IsAdmissible) (j : Fin P.nlc)
    {a b : Fin P.ne → ℝ} (ha : ∀ e, 0 ≤ a e) (hab : ∀ e, a e ≤ b e) :
    (P.stiffnessMat j b - P.stiffnessMat j a).PosSemidef := by
  have hdiff : P.stiffnessMat j b - P.stiffnessMat j a =
      ∑ e, ∑ k : Fin 3, (b e ^ (k.1 + 1) - a e ^ (k.1 + 1)) • P.stiffnessCoeff j e k := by
    simp only [stiffnessMat, stiffnessPolyPart, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
      ← sub_smul]
  rw [hdiff]
  apply Matrix.posSemidef_sum; intro e _; apply Matrix.posSemidef_sum; intro k _
  exact (hP.stiffnessCoeff_posSemidef j e k).smul
    (sub_nonneg.mpr (pow_le_pow_left₀ (ha e) (hab e) _))

/-- Stiffness matrices are monotone in the Loewner order on nonnegative designs. -/
theorem stiffnessMat_le_stiffnessMat {P : StructuralFrame} (hP : P.IsAdmissible) (j : Fin P.nlc)
    {a b : Fin P.ne → ℝ} (ha : ∀ e, 0 ≤ a e) (hab : ∀ e, a e ≤ b e) :
    P.stiffnessMat j a ≤ P.stiffnessMat j b :=
  Matrix.le_iff.mpr (stiffnessMat_mono hP j ha hab)

@[continuity, fun_prop]
theorem continuous_stiffnessMat (P : StructuralFrame) (j : Fin P.nlc) :
    Continuous (P.stiffnessMat j) :=
  continuous_const.add (continuous_stiffnessPolyPart P j)

/-- Every strictly positive design vector produces positive-definite stiffness matrices across all
load cases. -/
def IsPosDefOnPos (P : StructuralFrame) : Prop :=
  ∀ a : Fin P.ne → ℝ, (∀ e, 0 < a e) → ∀ j, (P.stiffnessMat j a).PosDef

theorem isPosDefOnPos_def (P : StructuralFrame) :
    P.IsPosDefOnPos = (∀ a : Fin P.ne → ℝ, (∀ e, 0 < a e) → ∀ j, (P.stiffnessMat j a).PosDef) :=
  rfl

@[simp, grind =]
theorem isPosDefOnPos_iff (P : StructuralFrame) :
    P.IsPosDefOnPos ↔ ∀ a : Fin P.ne → ℝ, (∀ e, 0 < a e) → ∀ j, (P.stiffnessMat j a).PosDef :=
  Iff.rfl

/-- Positive definiteness of `K_j(a)` on strictly positive designs from `IsPosDefOnPos`. -/
theorem IsPosDefOnPos.posDef {P : StructuralFrame} (hpos : P.IsPosDefOnPos) {a : Fin P.ne → ℝ}
    (ha : ∀ e, 0 < a e) (j : Fin P.nlc) : (P.stiffnessMat j a).PosDef :=
  hpos a ha j

/-- Feasibility predicate for the equilibrium-constrained compliance problem: nonnegative design
variables `a` and displacement fields `u_j` satisfying `K_j(a) u_j = f_j` and `f_jᵀ u_j ≤ c̄_j`. -/
def IsEquilibriumFeasible (P : StructuralFrame) (a : Fin P.ne → ℝ) : Prop :=
  (∀ e, 0 ≤ a e) ∧
    ∀ j, ∃ u : Fin (P.ndof j) → ℝ, (P.stiffnessMat j a).mulVec u = P.force j ∧
      dotProduct (P.force j) u ≤ P.compBound j

theorem isEquilibriumFeasible_def (P : StructuralFrame) (a : Fin P.ne → ℝ) :
    P.IsEquilibriumFeasible a =
      ((∀ e, 0 ≤ a e) ∧ ∀ j, ∃ u : Fin (P.ndof j) → ℝ,
        (P.stiffnessMat j a).mulVec u = P.force j ∧ dotProduct (P.force j) u ≤ P.compBound j) :=
  rfl

@[simp, grind =]
theorem isEquilibriumFeasible_iff (P : StructuralFrame) (a : Fin P.ne → ℝ) :
    P.IsEquilibriumFeasible a ↔
      (∀ e, 0 ≤ a e) ∧ ∀ j, ∃ u : Fin (P.ndof j) → ℝ,
        (P.stiffnessMat j a).mulVec u = P.force j ∧ dotProduct (P.force j) u ≤ P.compBound j :=
  Iff.rfl

/-- Polynomial matrix inequality block `[c, -f_jᵀ; -f_j, K_j(a)]` for load case `j`. -/
def pmiMatrix (P : StructuralFrame) (j : Fin P.nlc) (c : ℝ) (a : Fin P.ne → ℝ) :
    Matrix (Unit ⊕ Fin (P.ndof j)) (Unit ⊕ Fin (P.ndof j)) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ c) (-Matrix.replicateRow Unit (P.force j))
    (-Matrix.replicateCol Unit (P.force j)) (P.stiffnessMat j a)

theorem pmiMatrix_def (P : StructuralFrame) (j : Fin P.nlc) (c : ℝ) (a : Fin P.ne → ℝ) :
    P.pmiMatrix j c a =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ c) (-Matrix.replicateRow Unit (P.force j))
        (-Matrix.replicateCol Unit (P.force j)) (P.stiffnessMat j a) :=
  rfl

theorem pmiMatrix_posSemidef_iff {P : StructuralFrame} (hP : P.IsAdmissible) (j : Fin P.nlc)
    (c : ℝ) {a : Fin P.ne → ℝ} (ha : ∀ e, 0 ≤ a e) :
    (P.pmiMatrix j c a).PosSemidef ↔
      P.force j ∈ LinearMap.range (P.stiffnessMat j a).mulVecLin ∧
        dotProduct (P.force j) ((P.stiffnessMat j a).covariancePseudoInverse.mulVec (P.force j)) ≤
          c :=
  fromBlocks_scalar_posSemidef_iff (P.stiffnessMat_posSemidef hP j ha) (P.force j) c

theorem pmiMatrix_posSemidef_iff_exists {P : StructuralFrame} (hP : P.IsAdmissible)
    (j : Fin P.nlc) (c : ℝ) {a : Fin P.ne → ℝ} (ha : ∀ e, 0 ≤ a e) :
    (P.pmiMatrix j c a).PosSemidef ↔
      ∃ u : Fin (P.ndof j) → ℝ, (P.stiffnessMat j a).mulVec u = P.force j ∧
        dotProduct (P.force j) u ≤ c :=
  fromBlocks_scalar_posSemidef_iff_exists (P.stiffnessMat_posSemidef hP j ha) (P.force j) c

@[continuity, fun_prop]
theorem continuous_pmiMatrix (P : StructuralFrame) (j : Fin P.nlc) (c : ℝ) :
    Continuous (P.pmiMatrix j c) := by
  refine continuous_matrix fun i k ↦ ?_
  rcases i with _ | i <;> rcases k with _ | k
  · simpa [pmiMatrix] using continuous_const
  · simpa [pmiMatrix] using continuous_const
  · simpa [pmiMatrix] using continuous_const
  · simpa [pmiMatrix] using (P.continuous_stiffnessMat j).matrix_elem i k

/-- Feasibility predicate for the nonlinear semidefinite program: nonnegative design variables `a`
and positive-semidefinite compliance PMI blocks across all load cases. -/
def IsSDPFeasible (P : StructuralFrame) (a : Fin P.ne → ℝ) : Prop :=
  (∀ e, 0 ≤ a e) ∧ ∀ j, (P.pmiMatrix j (P.compBound j) a).PosSemidef

theorem isSDPFeasible_def (P : StructuralFrame) (a : Fin P.ne → ℝ) :
    P.IsSDPFeasible a = ((∀ e, 0 ≤ a e) ∧ ∀ j, (P.pmiMatrix j (P.compBound j) a).PosSemidef) :=
  rfl

@[simp, grind =]
theorem isSDPFeasible_iff (P : StructuralFrame) (a : Fin P.ne → ℝ) :
    P.IsSDPFeasible a ↔ (∀ e, 0 ≤ a e) ∧ ∀ j, (P.pmiMatrix j (P.compBound j) a).PosSemidef :=
  Iff.rfl

/-- Equivalence between the equilibrium-constrained compliance formulation and the nonlinear
semidefinite programming formulation for every nonnegative design. -/
theorem isEquilibriumFeasible_iff_isSDPFeasible {P : StructuralFrame} (hP : P.IsAdmissible)
    (a : Fin P.ne → ℝ) : P.IsEquilibriumFeasible a ↔ P.IsSDPFeasible a := by
  rw [isEquilibriumFeasible_iff, isSDPFeasible_iff]
  refine and_congr_right fun ha ↦ forall_congr' fun j ↦ ?_
  exact (P.pmiMatrix_posSemidef_iff_exists hP j (P.compBound j) ha).symm

/-- The feasible set of the nonlinear semidefinite program is closed in `Fin P.ne → ℝ`. -/
theorem isClosed_isSDPFeasible (P : StructuralFrame) : IsClosed {a | P.IsSDPFeasible a} := by
  rw [show {a | P.IsSDPFeasible a} =
      (⋂ e : Fin P.ne, {a : Fin P.ne → ℝ | 0 ≤ a e}) ∩
        ⋂ j : Fin P.nlc, {a | (P.pmiMatrix j (P.compBound j) a).PosSemidef} by
    ext a; simp [isSDPFeasible_iff]]
  refine (isClosed_iInter fun e ↦ isClosed_le continuous_const (continuous_apply e)).inter ?_
  exact isClosed_iInter fun j ↦
    isClosed_setOfPred_posSemidef.preimage (P.continuous_pmiMatrix j (P.compBound j))

/-- Optimal structural weight `inf {weight a | IsSDPFeasible a}`. -/
noncomputable def optWeight (P : StructuralFrame) : ℝ :=
  sInf (P.weight '' {a | P.IsSDPFeasible a})

theorem optWeight_def (P : StructuralFrame) :
    P.optWeight = sInf (P.weight '' {a | P.IsSDPFeasible a}) := rfl

/-- The infimal weight over equilibrium-feasible designs equals `optWeight`. -/
theorem sInf_weight_isEquilibriumFeasible_eq_optWeight {P : StructuralFrame}
    (hP : P.IsAdmissible) :
    sInf (P.weight '' {a | P.IsEquilibriumFeasible a}) = P.optWeight := by
  rw [optWeight_def]
  congr 2
  ext a
  exact P.isEquilibriumFeasible_iff_isSDPFeasible hP a

/-- Set of global minimizers attaining `optWeight` on the semidefinite feasible set. -/
def globalMinSet (P : StructuralFrame) : Set (Fin P.ne → ℝ) :=
  {a | P.IsSDPFeasible a ∧ P.weight a = P.optWeight}

theorem globalMinSet_def (P : StructuralFrame) :
    P.globalMinSet = {a | P.IsSDPFeasible a ∧ P.weight a = P.optWeight} := rfl

@[simp, grind =]
theorem globalMinSet_iff (P : StructuralFrame) (a : Fin P.ne → ℝ) :
    a ∈ P.globalMinSet ↔ P.IsSDPFeasible a ∧ P.weight a = P.optWeight := Iff.rfl

/-- Weight sublevel sets of the semidefinite feasible set are compact for admissible frames. -/
theorem isCompact_isSDPFeasible_weight_le {P : StructuralFrame} (hP : P.IsAdmissible) (W : ℝ) :
    IsCompact {a | P.IsSDPFeasible a ∧ P.weight a ≤ W} := by
  have hclosed : IsClosed {a | P.IsSDPFeasible a ∧ P.weight a ≤ W} := by
    rw [show {a | P.IsSDPFeasible a ∧ P.weight a ≤ W} =
      {a | P.IsSDPFeasible a} ∩ {a | P.weight a ≤ W} by ext a; simp]
    exact P.isClosed_isSDPFeasible.inter (isClosed_le P.continuous_weight continuous_const)
  have hbox : IsCompact
      (Set.univ.pi fun e : Fin P.ne ↦ Set.Icc (0 : ℝ) (W / (P.density e * P.volMult e))) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset hclosed fun a ha e _ ↦ ?_
  exact ⟨ha.1.1 e, (P.le_weight_div hP ha.1.1 e).trans
    (div_le_div_of_nonneg_right ha.2 (mul_pos (hP.density_pos e) (hP.volMult_pos e)).le)⟩

/-- For an admissible frame, the image of the feasible set under `weight` is bounded below
by `0`. -/
theorem bddBelow_weight_image_isSDPFeasible {P : StructuralFrame} (hP : P.IsAdmissible) :
    BddBelow (P.weight '' {a | P.IsSDPFeasible a}) :=
  ⟨0, by rintro _ ⟨a, ha, rfl⟩; exact P.weight_nonneg hP ha.1⟩

/-- Optimal weight of an admissible frame is nonnegative. -/
theorem optWeight_nonneg {P : StructuralFrame} (hP : P.IsAdmissible) : 0 ≤ P.optWeight := by
  rcases {a | P.IsSDPFeasible a}.eq_empty_or_nonempty with hemp | hne
  · rw [optWeight_def, hemp]; simp
  · refine le_csInf (hne.image P.weight) ?_
    rintro _ ⟨a, ha, rfl⟩
    exact P.weight_nonneg hP ha.1

/-- Every semidefinite-feasible design has weight at least `optWeight`. -/
theorem optWeight_le_of_isSDPFeasible {P : StructuralFrame} (hP : P.IsAdmissible)
    {a : Fin P.ne → ℝ} (ha : P.IsSDPFeasible a) : P.optWeight ≤ P.weight a :=
  csInf_le (P.bddBelow_weight_image_isSDPFeasible hP) ⟨a, ha, rfl⟩

/-- The set of global minimizers of an admissible frame is compact. -/
theorem isCompact_globalMinSet {P : StructuralFrame} (hP : P.IsAdmissible) :
    IsCompact P.globalMinSet := by
  have hclosed : IsClosed P.globalMinSet := by
    rw [show P.globalMinSet = {a | P.IsSDPFeasible a} ∩ {a | P.weight a = P.optWeight} by
      ext a; simp [globalMinSet]]
    exact P.isClosed_isSDPFeasible.inter (isClosed_eq P.continuous_weight continuous_const)
  refine (P.isCompact_isSDPFeasible_weight_le hP P.optWeight).of_isClosed_subset hclosed ?_
  exact fun a ha ↦ ⟨ha.1, ha.2.le⟩

/-- Whenever an admissible frame has a nonempty semidefinite feasible set, its optimal weight is
attained by a global minimizer, so `globalMinSet` is nonempty. -/
theorem exists_globalMinimizer_of_nonempty {P : StructuralFrame} (hP : P.IsAdmissible)
    (hne : {a | P.IsSDPFeasible a}.Nonempty) : P.globalMinSet.Nonempty := by
  obtain ⟨a₀, ha₀⟩ := hne
  let S₀ : Set (Fin P.ne → ℝ) := {a | P.IsSDPFeasible a ∧ P.weight a ≤ P.weight a₀}
  have hS₀_comp : IsCompact S₀ := P.isCompact_isSDPFeasible_weight_le hP (P.weight a₀)
  obtain ⟨a, haS₀, haMin⟩ := hS₀_comp.exists_isMinOn ⟨a₀, ha₀, le_rfl⟩
    P.continuous_weight.continuousOn
  have hle_all : ∀ b, P.IsSDPFeasible b → P.weight a ≤ P.weight b := fun b hb ↦ by
    by_cases hwb : P.weight b ≤ P.weight a₀
    · exact haMin ⟨hb, hwb⟩
    · exact (haMin ⟨ha₀, le_rfl⟩).trans (lt_of_not_ge hwb).le
  have hopt : P.optWeight = P.weight a := by
    refine le_antisymm (P.optWeight_le_of_isSDPFeasible hP haS₀.1) ?_
    refine le_csInf ⟨P.weight a₀, a₀, ha₀, rfl⟩ ?_
    rintro _ ⟨b, hb, rfl⟩
    exact hle_all b hb
  exact ⟨a, haS₀.1, hopt.symm⟩

/-- If `0` is not semidefinite-feasible and the feasible set is nonempty, then the optimal weight of
an admissible frame is strictly positive. -/
theorem optWeight_pos_of_not_isSDPFeasible_zero {P : StructuralFrame} (hP : P.IsAdmissible)
    (hne : {a | P.IsSDPFeasible a}.Nonempty) (h0 : ¬ P.IsSDPFeasible 0) : 0 < P.optWeight := by
  obtain ⟨a, ha, hwa⟩ := P.exists_globalMinimizer_of_nonempty hP hne
  refine lt_of_le_of_ne (P.optWeight_nonneg hP) fun heq ↦ ?_
  have hsum : ∑ e, P.density e * P.volMult e * a e = 0 := by simpa [weight, ← heq] using hwa
  have hzero_terms := (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦
    mul_nonneg (mul_nonneg (hP.density_pos e).le (hP.volMult_pos e).le) (ha.1 e)).mp hsum
  have ha0 : a = 0 := by
    ext e
    have hpos : P.density e * P.volMult e ≠ 0 :=
      (mul_pos (hP.density_pos e) (hP.volMult_pos e)).ne'
    exact (mul_eq_zero.mp (hzero_terms e (Finset.mem_univ e))).resolve_left hpos
  exact h0 (ha0 ▸ ha)

end StructuralFrame

/-- Single-element, single-load-case, single-DOF benchmark frame with `K_0 = 0`, `K^{(1)} = 1`,
`f = 1`, and compliance bound `c̄ = 1`. -/
def unitBarFrame : StructuralFrame where
  ne := 1
  nlc := 1
  ndof := fun _ ↦ 1
  density := fun _ ↦ 1
  volMult := fun _ ↦ 1
  compBound := fun _ ↦ 1
  force := fun _ _ ↦ 1
  stiffnessConst := fun _ ↦ 0
  stiffnessCoeff := fun _ _ k ↦ if k = 0 then 1 else 0

/-- The benchmark `unitBarFrame` satisfies all standing admissibility conditions. -/
theorem unitBarFrame_isAdmissible : unitBarFrame.IsAdmissible := by
  refine ⟨fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, ?_,
    fun _ ↦ Matrix.PosSemidef.zero, fun _ _ k ↦ ?_⟩
  · intro j h
    exact one_ne_zero (congrFun h ⟨0, Nat.zero_lt_one⟩)
  · by_cases hk : k = 0
    · simp [unitBarFrame, hk, Matrix.PosSemidef.one]
    · simp [unitBarFrame, hk, Matrix.PosSemidef.zero]

private theorem fin_one_sum_eq {n : ℕ} (hn : n = 1) {α : Type*} [AddCommMonoid α]
    (f : Fin n → α) : (∑ i, f i) = f ⟨0, hn ▸ Nat.zero_lt_one⟩ := by
  refine Finset.sum_eq_single (⟨0, hn ▸ Nat.zero_lt_one⟩ : Fin n) (fun i _ hne ↦ ?_)
    (fun h ↦ ?_)
  · exfalso; apply hne; ext; omega
  · exact (h (Finset.mem_univ _)).elim

private theorem unitBarFrame_stiffnessMat (j : Fin unitBarFrame.nlc)
    (a : Fin unitBarFrame.ne → ℝ) :
    unitBarFrame.stiffnessMat j a = a ⟨0, Nat.zero_lt_one⟩ • 1 := by
  ext r s
  have hr : r = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp r.isLt)
  have hs : s = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp s.isLt)
  rw [StructuralFrame.stiffnessMat_def, StructuralFrame.stiffnessPolyPart_def,
    Matrix.add_apply, show unitBarFrame.stiffnessConst j r s = 0 from rfl, zero_add,
    fin_one_sum_eq (rfl : unitBarFrame.ne = 1)
      (fun e ↦ ∑ k : Fin 3, (a e ^ (k.1 + 1)) • unitBarFrame.stiffnessCoeff j e k),
    Matrix.sum_apply, Fin.sum_univ_three]
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [show unitBarFrame.stiffnessCoeff j ⟨0, Nat.zero_lt_one⟩ 0 = 1 from rfl,
    show unitBarFrame.stiffnessCoeff j ⟨0, Nat.zero_lt_one⟩ 1 = 0 from rfl,
    show unitBarFrame.stiffnessCoeff j ⟨0, Nat.zero_lt_one⟩ 2 = 0 from rfl, hr, hs]
  simp

private theorem unitBarFrame_weight (a : Fin unitBarFrame.ne → ℝ) :
    unitBarFrame.weight a = a ⟨0, Nat.zero_lt_one⟩ := by
  rw [StructuralFrame.weight_def, fin_one_sum_eq (rfl : unitBarFrame.ne = 1)]
  change (1 : ℝ) * 1 * a ⟨0, Nat.zero_lt_one⟩ = a ⟨0, Nat.zero_lt_one⟩
  ring

/-- The benchmark `unitBarFrame` has positive-definite stiffness matrices on strictly positive
designs. -/
theorem unitBarFrame_isPosDefOnPos : unitBarFrame.IsPosDefOnPos := by
  intro a ha j
  rw [unitBarFrame_stiffnessMat j a]
  exact Matrix.PosDef.one.smul (ha ⟨0, Nat.zero_lt_one⟩)

/-- The zero design is not semidefinite-feasible for `unitBarFrame`. -/
theorem unitBarFrame_not_isSDPFeasible_zero : ¬ unitBarFrame.IsSDPFeasible 0 := by
  intro h0
  let j₀ : Fin unitBarFrame.nlc := ⟨0, Nat.zero_lt_one⟩
  let i₀ : Fin (unitBarFrame.ndof j₀) := ⟨0, Nat.zero_lt_one⟩
  have hpmi : (unitBarFrame.pmiMatrix j₀ (unitBarFrame.compBound j₀) 0).PosSemidef := h0.2 j₀
  obtain ⟨u, hu, _⟩ := (unitBarFrame.pmiMatrix_posSemidef_iff_exists unitBarFrame_isAdmissible j₀
    (unitBarFrame.compBound j₀) (fun _ ↦ le_rfl)).mp hpmi
  change unitBarFrame.stiffnessMat j₀ 0 *ᵥ u = unitBarFrame.force j₀ at hu
  rw [StructuralFrame.stiffnessMat_zero, show unitBarFrame.stiffnessConst j₀ = 0 from rfl,
    Matrix.zero_mulVec] at hu
  exact zero_ne_one (congrFun hu i₀)

/-- Equilibrium feasibility and semidefinite feasibility coincide for `unitBarFrame`. -/
theorem unitBarFrame_isEquilibriumFeasible_iff_isSDPFeasible (a : Fin unitBarFrame.ne → ℝ) :
    unitBarFrame.IsEquilibriumFeasible a ↔ unitBarFrame.IsSDPFeasible a :=
  unitBarFrame.isEquilibriumFeasible_iff_isSDPFeasible unitBarFrame_isAdmissible a

private theorem unitBarFrame_one_isSDPFeasible : unitBarFrame.IsSDPFeasible (fun _ ↦ 1) := by
  rw [← unitBarFrame_isEquilibriumFeasible_iff_isSDPFeasible]
  refine ⟨fun _ ↦ zero_le_one, fun j ↦ ⟨fun _ ↦ 1, ?_, ?_⟩⟩
  · rw [unitBarFrame_stiffnessMat j _, one_smul, Matrix.one_mulVec]
    rfl
  · rw [dotProduct, fin_one_sum_eq (rfl : unitBarFrame.ndof j = 1)]
    change (1 : ℝ) * 1 ≤ 1
    norm_num

/-- The benchmark `unitBarFrame` has a nonempty semidefinite feasible set, witnessed by `a ≡ 1`. -/
theorem unitBarFrame_nonempty_isSDPFeasible : {a | unitBarFrame.IsSDPFeasible a}.Nonempty :=
  ⟨fun _ ↦ 1, unitBarFrame_one_isSDPFeasible⟩

/-- The optimal weight of `unitBarFrame` equals `1`. -/
theorem unitBarFrame_optWeight_eq_one : unitBarFrame.optWeight = 1 := by
  let e₀ : Fin unitBarFrame.ne := ⟨0, Nat.zero_lt_one⟩
  let j₀ : Fin unitBarFrame.nlc := ⟨0, Nat.zero_lt_one⟩
  let i₀ : Fin (unitBarFrame.ndof j₀) := ⟨0, Nat.zero_lt_one⟩
  have hge : ∀ a, unitBarFrame.IsSDPFeasible a → 1 ≤ unitBarFrame.weight a := by
    intro a ha
    rw [← unitBarFrame_isEquilibriumFeasible_iff_isSDPFeasible] at ha
    obtain ⟨u, hu, hle⟩ := ha.2 j₀
    rw [unitBarFrame_stiffnessMat j₀ a, Matrix.smul_mulVec, Matrix.one_mulVec] at hu
    have hf : unitBarFrame.force j₀ i₀ = 1 := rfl
    have hc : unitBarFrame.compBound j₀ = 1 := rfl
    have hu0 : a e₀ * u i₀ = 1 := by simpa [Pi.smul_apply, smul_eq_mul, hf] using congrFun hu i₀
    have hle0 : u i₀ ≤ 1 := by
      rw [dotProduct, fin_one_sum_eq (rfl : unitBarFrame.ndof j₀ = 1)] at hle
      simpa [hf, hc, i₀] using hle
    have ha0 : 0 < a e₀ := by
      refine lt_of_le_of_ne (ha.1 e₀) fun heq ↦ ?_
      rw [← heq, zero_mul] at hu0
      exact zero_ne_one hu0
    rw [unitBarFrame_weight a]
    nlinarith
  refine le_antisymm ?_ ?_
  · calc
      unitBarFrame.optWeight ≤ unitBarFrame.weight (fun _ ↦ 1) :=
        unitBarFrame.optWeight_le_of_isSDPFeasible unitBarFrame_isAdmissible
          unitBarFrame_one_isSDPFeasible
      _ = 1 := unitBarFrame_weight (fun _ ↦ 1)
  · refine le_csInf (unitBarFrame_nonempty_isSDPFeasible.image unitBarFrame.weight) ?_
    rintro _ ⟨a, ha, rfl⟩
    exact hge a ha

/-- The optimal weight of `unitBarFrame` is strictly positive. -/
theorem unitBarFrame_optWeight_pos : 0 < unitBarFrame.optWeight :=
  unitBarFrame.optWeight_pos_of_not_isSDPFeasible_zero unitBarFrame_isAdmissible
    unitBarFrame_nonempty_isSDPFeasible unitBarFrame_not_isSDPFeasible_zero

end Papers.arxiv_2211_14066
