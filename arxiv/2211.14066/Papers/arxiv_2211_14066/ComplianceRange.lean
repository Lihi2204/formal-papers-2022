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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2211_14066.Compliance

/-!
# Orthogonal Stiffness Partitioning and Compliance Infimum / Supremum

This module formalizes the range–kernel orthogonal partitioning, Schur-complement condensation,
and exact compliance infimum and supremum characterizations from the second part of Section 3.2
(`sec:complprop`) of Tyburec, Kočvara, and Kružík (`arXiv:2211.14066v1`) under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2211_14066.StructuralFrame.kernelSubspace`,
  `Papers.arxiv_2211_14066.StructuralFrame.rangeSubspace`,
  `Papers.arxiv_2211_14066.StructuralFrame.rangeBasisMat`,
  `Papers.arxiv_2211_14066.StructuralFrame.kernelBasisMat`: orthogonal range–kernel basis
  matrices `U_{R,j}` and `U_{N,j}` of the design-dependent stiffness assembly.
* `Papers.arxiv_2211_14066.StructuralFrame.partStiffnessA`,
  `Papers.arxiv_2211_14066.StructuralFrame.partStiffnessA0`,
  `Papers.arxiv_2211_14066.StructuralFrame.partStiffnessPolyA`,
  `Papers.arxiv_2211_14066.StructuralFrame.partStiffnessAB`,
  `Papers.arxiv_2211_14066.StructuralFrame.partStiffnessB`,
  `Papers.arxiv_2211_14066.StructuralFrame.schurForce`,
  `Papers.arxiv_2211_14066.StructuralFrame.schurStiffnessMat`,
  `Papers.arxiv_2211_14066.StructuralFrame.schurStiffnessMat0`,
  `Papers.arxiv_2211_14066.StructuralFrame.compConstLowerBound`: partitioned blocks and
  Schur-complement condensed stiffness/force/compliance quantities.
* `Papers.arxiv_2211_14066.StructuralFrame.pmiMatrix_posSemidef_iff_partBlock` and
  `Papers.arxiv_2211_14066.StructuralFrame.pmiMatrix_posSemidef_iff_schurBlock`: block-PMI
  equivalences for the orthogonally partitioned (`eq:constant`) and Schur-condensed (`eq:schl`)
  matrices.
* `Papers.arxiv_2211_14066.StructuralFrame.sInf_complianceSet_eq`,
  `Papers.arxiv_2211_14066.StructuralFrame.tendsto_compliance_uniform_atTop`, and
  `Papers.arxiv_2211_14066.StructuralFrame.sInf_complianceSet_eq_zero_of_finrank_kernel_eq_zero`:
  exact compliance infimum, asymptotic convergence as `a → ∞`, and zero-dimension specialization.
* `Papers.arxiv_2211_14066.StructuralFrame.sSup_complianceSet_eq_of_mem_range`,
  `Papers.arxiv_2211_14066.StructuralFrame.exists_compliance_gt_of_not_mem_range`,
  `Papers.arxiv_2211_14066.StructuralFrame.not_bddAbove_complianceSet_of_not_mem_range`, and
  `Papers.arxiv_2211_14066.twoDofSuppFrame_sSup_gt_schur_term`: exact compliance supremum and
  two-DOF counterexample witnessing the required constant offset `f_{B,j}ᵀ K_{B,j}⁻¹ f_{B,j}`.

## Source correspondence

* Equations `eq:posdef`, `eq:constant`, `eq:schl`, and `eq:schur` (`eq:cschur`):
  `StructuralFrame.partStiffnessPolyA_posDef`,
  `StructuralFrame.pmiMatrix_posSemidef_iff_partBlock`,
  `StructuralFrame.pmiMatrix_posSemidef_iff_schurBlock`,
  `StructuralFrame.inStiffnessRange_iff_schur`, and
  `StructuralFrame.compliance_eq_const_add_schur`.
* Proposition `prop:inf`: `StructuralFrame.sInf_complianceSet_eq` and
  `StructuralFrame.tendsto_compliance_uniform_atTop`.
* Remark `rem:inf0`: `StructuralFrame.sInf_complianceSet_eq_zero_of_finrank_kernel_eq_zero`.
* Proposition `prop:sup`: `StructuralFrame.bddAbove_complianceSet_of_mem_range`,
  `StructuralFrame.sSup_complianceSet_eq_of_mem_range`,
  `StructuralFrame.exists_compliance_gt_of_not_mem_range`, and
  `StructuralFrame.not_bddAbove_complianceSet_of_not_mem_range`.

## Formalization Notes

In Proposition 3(1) (`prop:sup`, `document.tex` line 316), the printed formula
`f_{sch,j}ᵀ (K_{A,j,0} - K_{AB,j}ᵀ K_{B,j}⁻¹ K_{AB,j})⁻¹ f_{sch,j}` omits the additive constant
term `f_{B,j}ᵀ K_{B,j}⁻¹ f_{B,j}` from `(eq:cschur)` (`document.tex` line 283) and writes the
ordinary inverse `⁻¹` rather than the Moore–Penrose pseudoinverse `†` on the range condition
`f_{sch,j} ∈ Im(K_{sch,j,0})`. `twoDofSuppFrame_sSup_gt_schur_term` provides a concrete admissible
positive-definite frame with invertible `K_{sch,0,0}` on which `sSup c_0 = 2 > 1`, and
`StructuralFrame.sSup_complianceSet_eq_of_mem_range` proves the sharp corrected formula. See
`README.md#formalization-notes`.
-/

@[expose] public section

open scoped Matrix MatrixOrder InnerProductSpace Topology

namespace Papers.arxiv_2211_14066

section MatrixHelpers

private theorem transpose_eq_of_posSemidef {n : Type*} {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    Mᵀ = M := by simpa using hM.isHermitian.eq

private theorem posSemidef_conj_mul {m n : Type*} [Fintype m] [Finite n]
    {M : Matrix m m ℝ} (hM : M.PosSemidef) (U : Matrix m n ℝ) :
    (Uᵀ * M * U).PosSemidef := by
  have := Fintype.ofFinite n; simpa using hM.conjTranspose_mul_mul_same U

private theorem toEuclideanLin_eq_zero_of_inner_eq_zero {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    {x : EuclideanSpace ℝ (Fin n)} (hx : inner ℝ x (M.toEuclideanLin x) = 0) :
    M.toEuclideanLin x = 0 := by
  have hsymm : ∀ u v : EuclideanSpace ℝ (Fin n),
      inner ℝ (M.toEuclideanLin u) v = inner ℝ u (M.toEuclideanLin v) := fun u v ↦ by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
    conv_lhs =>
      rw [← Matrix.dotProduct_transpose_mulVec, transpose_eq_of_posSemidef hM]
      exact dotProduct_comm _ _
  set y := M.toEuclideanLin x
  have hquad : ∀ t : ℝ, 0 ≤ -2 * t * inner ℝ y y + t ^ 2 * inner ℝ y (M.toEuclideanLin y) :=
    fun t ↦ by
      have h0 : 0 ≤ inner ℝ (x - t • y) (M.toEuclideanLin (x - t • y)) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
          dotProduct_comm]
        simpa using hM.dotProduct_mulVec_nonneg (x - t • y).ofLp
      simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real] at h0
      have hxy : inner ℝ x (M.toEuclideanLin y) = inner ℝ y y := by rw [← hsymm]
      change 0 ≤ inner ℝ x y - t * inner ℝ y y -
        t * (inner ℝ x (M.toEuclideanLin y) - t * inner ℝ y (M.toEuclideanLin y)) at h0
      rw [hx, hxy] at h0; linarith
  refine inner_self_eq_zero.mp (le_antisymm ?_ real_inner_self_nonneg)
  by_contra! hpos
  set a := inner ℝ y y; set b := inner ℝ y (M.toEuclideanLin y)
  have hq := hquad (a / (|b| + 1))
  have h1 : (a / (|b| + 1)) ^ 2 * b ≤ (a / (|b| + 1)) ^ 2 * (|b| + 1) :=
    mul_le_mul_of_nonneg_left
      ((le_abs_self b).trans (le_add_of_nonneg_right zero_le_one)) (sq_nonneg _)
  have h2 : (a / (|b| + 1)) ^ 2 * (|b| + 1) = a * (a / (|b| + 1)) := by field_simp
  have hprod : 0 < a * (a / (|b| + 1)) := mul_pos hpos (div_pos hpos (by positivity))
  linarith

private theorem posSemidef_sub_of_posSemidef {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hquad : ∀ w : Fin n → ℝ, dotProduct w (B *ᵥ w) ≤ dotProduct w (A *ᵥ w)) :
    (A - B).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun w ↦ ?_⟩
  · ext p q; simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.sub_apply]
    exact congrArg₂ (· - ·) (by simpa using hA.isHermitian.apply p q)
      (by simpa using hB.isHermitian.apply p q)
  · rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]; exact hquad w

private theorem exists_pos_mul_dotProduct_le_of_posDef {r : ℕ}
    {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.PosDef) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ w : Fin r → ℝ, μ * dotProduct w w ≤ dotProduct w (M *ᵥ w) := by
  by_cases hr : r = 0
  · refine ⟨1, zero_lt_one, fun w ↦ ?_⟩
    have hw0 : w = 0 := funext fun i ↦ by have := i.2; omega
    simp [hw0]
  · have : Nonempty (Fin r) := ⟨⟨0, Nat.pos_of_ne_zero hr⟩⟩
    let S : Set (EuclideanSpace ℝ (Fin r)) := Metric.sphere 0 1
    have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin r) ↦ inner ℝ w (M.toEuclideanLin w)) :=
      continuous_id.inner M.toEuclideanLin.continuous_of_finiteDimensional
    obtain ⟨w₀, hw₀S, hw₀_min⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin r)) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) hcont.continuousOn
    have hw₀_ne : w₀.ofLp ≠ 0 := fun h0 ↦ by
      have hn : ‖w₀‖ = 1 := by simpa [S] using hw₀S
      simp [WithLp.ofLp_injective _ h0] at hn
    refine ⟨inner ℝ w₀ (M.toEuclideanLin w₀), ?_, fun w ↦ ?_⟩
    · simpa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
        dotProduct_comm] using hM.dotProduct_mulVec_pos hw₀_ne
    · by_cases hw : w = 0
      · simp [hw]
      · let x : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 w
        have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr fun h ↦ hw (congrArg WithLp.ofLp h)
        have hmin_u : inner ℝ w₀ (M.toEuclideanLin w₀) ≤
            ‖x‖⁻¹ * (‖x‖⁻¹ * inner ℝ x (M.toEuclideanLin x)) := by
          simpa [S, norm_smul, inv_mul_cancel₀ hxn, map_smul, inner_smul_left, inner_smul_right,
            RCLike.conj_to_real] using hw₀_min (show ‖x‖⁻¹ • x ∈ S by simp [S, norm_smul,
            inv_mul_cancel₀ hxn])
        have hsq : ‖x‖ ^ 2 = dotProduct w w := by
          rw [EuclideanSpace.norm_sq_eq]; simp [x, dotProduct, sq]
        have hbound := mul_le_mul_of_nonneg_left hmin_u (sq_nonneg ‖x‖)
        have hleft : ‖x‖ ^ 2 * (‖x‖⁻¹ * (‖x‖⁻¹ * inner ℝ x (M.toEuclideanLin x))) =
            inner ℝ x (M.toEuclideanLin x) := by field_simp
        rw [hleft, hsq, mul_comm] at hbound
        simpa [x, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
          dotProduct_comm] using hbound

end MatrixHelpers

namespace StructuralFrame

/-! ### 1. Orthogonal Range–Kernel Partitioning and Schur Condensation -/

/-- Common kernel subspace `⋂_{e, k} ker(K^{(k)}_{j,e})` of design-dependent stiffness terms. -/
noncomputable def kernelSubspace (P : StructuralFrame) (j : Fin P.nlc) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (P.ndof j))) :=
  ⨅ (e : Fin P.ne) (k : Fin 3), LinearMap.ker (P.stiffnessCoeff j e k).toEuclideanLin

theorem kernelSubspace_def (P : StructuralFrame) (j : Fin P.nlc) :
    P.kernelSubspace j =
      ⨅ (e : Fin P.ne) (k : Fin 3), LinearMap.ker (P.stiffnessCoeff j e k).toEuclideanLin := rfl

/-- Orthogonal complement `(kernelSubspace P j)ᗮ`, spanning `Im(K_j(a) - K_{j,0})` for `a > 0`. -/
noncomputable def rangeSubspace (P : StructuralFrame) (j : Fin P.nlc) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (P.ndof j))) :=
  (P.kernelSubspace j)ᗮ

theorem rangeSubspace_def (P : StructuralFrame) (j : Fin P.nlc) :
    P.rangeSubspace j = (P.kernelSubspace j)ᗮ := rfl

private noncomputable abbrev rangeDim (P : StructuralFrame) (j : Fin P.nlc) : ℕ :=
  Module.finrank ℝ (P.rangeSubspace j)

private noncomputable abbrev kernelDim (P : StructuralFrame) (j : Fin P.nlc) : ℕ :=
  Module.finrank ℝ (P.kernelSubspace j)

/-- For every `a > 0`, `ker(K_j(a) - K_{j,0}) = kernelSubspace P j`. -/
theorem ker_stiffnessPolyPart_toEuclideanLin {P : StructuralFrame} (hP : P.IsAdmissible)
    (j : Fin P.nlc) {a : Fin P.ne → ℝ} (ha : ∀ e, 0 < a e) :
    LinearMap.ker (P.stiffnessPolyPart j a).toEuclideanLin = P.kernelSubspace j := by
  ext x; simp only [LinearMap.mem_ker, kernelSubspace_def, Submodule.mem_iInf]
  refine ⟨fun hx e k ↦ ?_, fun hx ↦ ?_⟩
  · have hinner0 : ∑ e' : Fin P.ne, ∑ k' : Fin 3,
        a e' ^ (k'.1 + 1) * inner ℝ x ((P.stiffnessCoeff j e' k').toEuclideanLin x) = 0 := by
      have h0 : inner ℝ x ((P.stiffnessPolyPart j a).toEuclideanLin x) = 0 := by
        rw [hx, inner_zero_right]
      simpa [stiffnessPolyPart_def, map_sum, inner_sum, inner_smul_right] using h0
    have hnn : ∀ e' k', 0 ≤ a e' ^ (k'.1 + 1) *
        inner ℝ x ((P.stiffnessCoeff j e' k').toEuclideanLin x) := fun e' k' ↦
      mul_nonneg (pow_nonneg (ha e').le _) (by
        simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
          (hP.stiffnessCoeff_posSemidef j e' k').dotProduct_mulVec_nonneg x.ofLp)
    have he := (Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦
      Finset.sum_nonneg fun k' _ ↦ hnn e' k').mp hinner0 e (Finset.mem_univ e)
    have hk := (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦ hnn e k').mp he k (Finset.mem_univ k)
    exact toEuclideanLin_eq_zero_of_inner_eq_zero (hP.stiffnessCoeff_posSemidef j e k)
      ((mul_eq_zero.mp hk).resolve_left (pow_ne_zero _ (ha e).ne'))
  · ext i
    have hsum : (∑ e : Fin P.ne, ∑ k : Fin 3,
        (a e ^ (k.1 + 1)) • ((P.stiffnessCoeff j e k).mulVec x.ofLp)) i = 0 := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      have hxk : (P.stiffnessCoeff j e k).mulVec x.ofLp = 0 := congrArg WithLp.ofLp (hx e k)
      simp [hxk]
    simpa [stiffnessPolyPart_def, Matrix.toLpLin_apply, Matrix.sum_mulVec, Matrix.smul_mulVec]
      using hsum

/-- For every `a > 0`, `Im(K_j(a) - K_{j,0}) = rangeSubspace P j`. -/
theorem range_stiffnessPolyPart_toEuclideanLin {P : StructuralFrame} (hP : P.IsAdmissible)
    (j : Fin P.nlc) {a : Fin P.ne → ℝ} (ha : ∀ e, 0 < a e) :
    LinearMap.range (P.stiffnessPolyPart j a).toEuclideanLin = P.rangeSubspace j := by
  rw [rangeSubspace_def, ← P.ker_stiffnessPolyPart_toEuclideanLin hP j ha]
  have hle : LinearMap.range (P.stiffnessPolyPart j a).toEuclideanLin ≤
      (LinearMap.ker (P.stiffnessPolyPart j a).toEuclideanLin)ᗮ := by
    rintro _ ⟨x, rfl⟩ y hy; rw [LinearMap.mem_ker] at hy; rw [real_inner_comm]
    have hinner : inner ℝ ((P.stiffnessPolyPart j a).toEuclideanLin x) y =
        inner ℝ x ((P.stiffnessPolyPart j a).toEuclideanLin y) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
      conv_lhs =>
        rw [← Matrix.dotProduct_transpose_mulVec, (P.stiffnessPolyPart_isSymm hP j a).eq]
        exact dotProduct_comm _ _
    rw [hinner, hy, inner_zero_right]
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have h1 := LinearMap.finrank_range_add_finrank_ker (P.stiffnessPolyPart j a).toEuclideanLin
  have h2 := Submodule.finrank_add_finrank_orthogonal
    (LinearMap.ker (P.stiffnessPolyPart j a).toEuclideanLin)
  omega

/-- Orthonormal basis matrix `U_{R,j}` of `rangeSubspace P j`. -/
noncomputable def rangeBasisMat (P : StructuralFrame) (j : Fin P.nlc) :
    Matrix (Fin (P.ndof j)) (Fin (Module.finrank ℝ (P.rangeSubspace j))) ℝ :=
  Matrix.of fun i p ↦
    ((stdOrthonormalBasis ℝ (P.rangeSubspace j) p : EuclideanSpace ℝ (Fin (P.ndof j))).ofLp i)

/-- Orthonormal basis matrix `U_{N,j}` of `kernelSubspace P j`. -/
noncomputable def kernelBasisMat (P : StructuralFrame) (j : Fin P.nlc) :
    Matrix (Fin (P.ndof j)) (Fin (Module.finrank ℝ (P.kernelSubspace j))) ℝ :=
  Matrix.of fun i q ↦
    ((stdOrthonormalBasis ℝ (P.kernelSubspace j) q : EuclideanSpace ℝ (Fin (P.ndof j))).ofLp i)

/-- Projected range-space block `K_{A,j}(a) = U_{R,j}ᵀ K_j(a) U_{R,j}`. -/
noncomputable def partStiffnessA (P : StructuralFrame) (j : Fin P.nlc) (a : Fin P.ne → ℝ) :
    Matrix (Fin (Module.finrank ℝ (P.rangeSubspace j)))
      (Fin (Module.finrank ℝ (P.rangeSubspace j))) ℝ :=
  (P.rangeBasisMat j)ᵀ * P.stiffnessMat j a * P.rangeBasisMat j

/-- Projected design-independent range-space block `K_{A,j,0} = U_{R,j}ᵀ K_{j,0} U_{R,j}`. -/
noncomputable def partStiffnessA0 (P : StructuralFrame) (j : Fin P.nlc) :
    Matrix (Fin (Module.finrank ℝ (P.rangeSubspace j)))
      (Fin (Module.finrank ℝ (P.rangeSubspace j))) ℝ :=
  (P.rangeBasisMat j)ᵀ * P.stiffnessConst j * P.rangeBasisMat j

/-- Projected design-dependent range block `M_{A,j}(a) = U_{R,j}ᵀ (K_j(a) - K_{j,0}) U_{R,j}`. -/
noncomputable def partStiffnessPolyA (P : StructuralFrame) (j : Fin P.nlc) (a : Fin P.ne → ℝ) :
    Matrix (Fin (Module.finrank ℝ (P.rangeSubspace j)))
      (Fin (Module.finrank ℝ (P.rangeSubspace j))) ℝ :=
  (P.rangeBasisMat j)ᵀ * P.stiffnessPolyPart j a * P.rangeBasisMat j

/-- Projected coupling block `K_{AB,j} = U_{N,j}ᵀ K_{j,0} U_{R,j}`. -/
noncomputable def partStiffnessAB (P : StructuralFrame) (j : Fin P.nlc) :
    Matrix (Fin (Module.finrank ℝ (P.kernelSubspace j)))
      (Fin (Module.finrank ℝ (P.rangeSubspace j))) ℝ :=
  (P.kernelBasisMat j)ᵀ * P.stiffnessConst j * P.rangeBasisMat j

/-- Projected kernel-space block `K_{B,j} = U_{N,j}ᵀ K_{j,0} U_{N,j}`. -/
noncomputable def partStiffnessB (P : StructuralFrame) (j : Fin P.nlc) :
    Matrix (Fin (Module.finrank ℝ (P.kernelSubspace j)))
      (Fin (Module.finrank ℝ (P.kernelSubspace j))) ℝ :=
  (P.kernelBasisMat j)ᵀ * P.stiffnessConst j * P.kernelBasisMat j

/-- Projected range-space force component `f_{A,j} = U_{R,j}ᵀ f_j`. -/
noncomputable def partForceA (P : StructuralFrame) (j : Fin P.nlc) :
    Fin (Module.finrank ℝ (P.rangeSubspace j)) → ℝ := (P.rangeBasisMat j)ᵀ.mulVec (P.force j)

/-- Projected kernel-space force component `f_{B,j} = U_{N,j}ᵀ f_j`. -/
noncomputable def partForceB (P : StructuralFrame) (j : Fin P.nlc) :
    Fin (Module.finrank ℝ (P.kernelSubspace j)) → ℝ := (P.kernelBasisMat j)ᵀ.mulVec (P.force j)

/-- Schur-condensed force vector `f_{sch,j} = f_{A,j} - K_{AB,j}ᵀ K_{B,j}⁻¹ f_{B,j}`. -/
noncomputable def schurForce (P : StructuralFrame) (j : Fin P.nlc) :
    Fin (Module.finrank ℝ (P.rangeSubspace j)) → ℝ :=
  P.partForceA j - (P.partStiffnessAB j)ᵀ.mulVec ((P.partStiffnessB j)⁻¹.mulVec (P.partForceB j))

/-- Schur-condensed stiffness matrix `K_{sch,j}(a) = K_{A,j}(a) - K_{AB,j}ᵀ K_{B,j}⁻¹ K_{AB,j}`. -/
noncomputable def schurStiffnessMat (P : StructuralFrame) (j : Fin P.nlc) (a : Fin P.ne → ℝ) :
    Matrix (Fin (Module.finrank ℝ (P.rangeSubspace j)))
      (Fin (Module.finrank ℝ (P.rangeSubspace j))) ℝ :=
  P.partStiffnessA j a - (P.partStiffnessAB j)ᵀ * (P.partStiffnessB j)⁻¹ * P.partStiffnessAB j

/-- Design-independent Schur-condensed stiffness matrix `K_{sch,j,0}`. -/
noncomputable def schurStiffnessMat0 (P : StructuralFrame) (j : Fin P.nlc) :
    Matrix (Fin (Module.finrank ℝ (P.rangeSubspace j)))
      (Fin (Module.finrank ℝ (P.rangeSubspace j))) ℝ :=
  P.partStiffnessA0 j - (P.partStiffnessAB j)ᵀ * (P.partStiffnessB j)⁻¹ * P.partStiffnessAB j

/-- Constant condensed-compliance offset `f_{B,j}ᵀ K_{B,j}⁻¹ f_{B,j}`. -/
noncomputable def compConstLowerBound (P : StructuralFrame) (j : Fin P.nlc) : ℝ :=
  dotProduct (P.partForceB j) ((P.partStiffnessB j)⁻¹.mulVec (P.partForceB j))

private theorem rangeBasisMat_mulVec_eq (P : StructuralFrame) (j : Fin P.nlc)
    (w : Fin (P.rangeDim j) → ℝ) :
    (P.rangeBasisMat j).mulVec w =
      (∑ p, w p • (stdOrthonormalBasis ℝ (P.rangeSubspace j) p :
        EuclideanSpace ℝ (Fin (P.ndof j)))).ofLp := by
  ext i; simp [rangeBasisMat, Matrix.mulVec, dotProduct, mul_comm]

private theorem kernelBasisMat_mulVec_eq (P : StructuralFrame) (j : Fin P.nlc)
    (z : Fin (P.kernelDim j) → ℝ) :
    (P.kernelBasisMat j).mulVec z =
      (∑ q, z q • (stdOrthonormalBasis ℝ (P.kernelSubspace j) q :
        EuclideanSpace ℝ (Fin (P.ndof j)))).ofLp := by
  ext i; simp [kernelBasisMat, Matrix.mulVec, dotProduct, mul_comm]

private theorem stiffnessPolyPart_mul_kernelBasisMat (P : StructuralFrame) (j : Fin P.nlc)
    (a : Fin P.ne → ℝ) : P.stiffnessPolyPart j a * P.kernelBasisMat j = 0 := by
  ext i q
  have hmem := (Submodule.mem_iInf _).mp (stdOrthonormalBasis ℝ (P.kernelSubspace j) q).2
  simp only [Matrix.mul_apply, kernelBasisMat, Matrix.of_apply, Matrix.zero_apply,
    stiffnessPolyPart_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hxk := congrFun (congrArg WithLp.ofLp ((Submodule.mem_iInf _).mp (hmem e) k)) i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_zero, Pi.zero_apply]
    at hxk
  have hfact : ∑ x : Fin (P.ndof j), a e ^ (k.1 + 1) * P.stiffnessCoeff j e k i x *
      (stdOrthonormalBasis ℝ (P.kernelSubspace j) q :
        EuclideanSpace ℝ (Fin (P.ndof j))).ofLp x =
      a e ^ (k.1 + 1) * ∑ x : Fin (P.ndof j), P.stiffnessCoeff j e k i x *
        (stdOrthonormalBasis ℝ (P.kernelSubspace j) q :
          EuclideanSpace ℝ (Fin (P.ndof j))).ofLp x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hfact, hxk, mul_zero]

private theorem kernelBasisMat_transpose_mul_stiffnessPolyPart {P : StructuralFrame}
    (hP : P.IsAdmissible) (j : Fin P.nlc) (a : Fin P.ne → ℝ) :
    (P.kernelBasisMat j)ᵀ * P.stiffnessPolyPart j a = 0 := by
  rw [← Matrix.transpose_transpose (P.stiffnessPolyPart j a),
    (P.stiffnessPolyPart_isSymm hP j a).eq, ← Matrix.transpose_mul,
    P.stiffnessPolyPart_mul_kernelBasisMat, Matrix.transpose_zero]

/-- Decomposition `K_{A,j}(a) = K_{A,j,0} + M_{A,j}(a)`. -/
theorem partStiffnessA_eq_add (P : StructuralFrame) (j : Fin P.nlc) (a : Fin P.ne → ℝ) :
    P.partStiffnessA j a = P.partStiffnessA0 j + P.partStiffnessPolyA j a := by
  simp [partStiffnessA, partStiffnessA0, partStiffnessPolyA, stiffnessMat_def, Matrix.mul_add,
    Matrix.add_mul]

/-- Decomposition `K_{sch,j}(a) = K_{sch,j,0} + M_{A,j}(a)`. -/
theorem schurStiffnessMat_eq_add (P : StructuralFrame) (j : Fin P.nlc) (a : Fin P.ne → ℝ) :
    P.schurStiffnessMat j a = P.schurStiffnessMat0 j + P.partStiffnessPolyA j a := by
  simp [schurStiffnessMat, schurStiffnessMat0, partStiffnessA_eq_add]; abel

@[simp]
theorem schurStiffnessMat_zero (P : StructuralFrame) (j : Fin P.nlc) :
    P.schurStiffnessMat j 0 = P.schurStiffnessMat0 j := by
  simp [schurStiffnessMat, schurStiffnessMat0, partStiffnessA, partStiffnessA0]

/-- The projected polynomial stiffness matrix `M_{A,j}(a)` is positive semidefinite for `a ≥ 0`. -/
theorem partStiffnessPolyA_posSemidef {P : StructuralFrame} (hP : P.IsAdmissible)
    (j : Fin P.nlc) {a : Fin P.ne → ℝ} (ha : ∀ e, 0 ≤ a e) :
    (P.partStiffnessPolyA j a).PosSemidef :=
  posSemidef_conj_mul (P.stiffnessPolyPart_posSemidef hP j ha) (P.rangeBasisMat j)

/-- For every strictly positive design `a > 0`, the projected polynomial stiffness matrix
`M_{A,j}(a)` is positive definite. -/
theorem partStiffnessPolyA_posDef {P : StructuralFrame} (hP : P.IsAdmissible)
    (j : Fin P.nlc) {a : Fin P.ne → ℝ} (ha : ∀ e, 0 < a e) :
    (P.partStiffnessPolyA j a).PosDef := by
  have hpsd := P.partStiffnessPolyA_posSemidef hP j fun e ↦ (ha e).le
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hpsd.isHermitian, fun w hw ↦ ?_⟩
  rw [star_trivial]; refine lt_of_le_of_ne (hpsd.dotProduct_mulVec_nonneg w) fun heq ↦ ?_
  let bR := stdOrthonormalBasis ℝ (P.rangeSubspace j)
  let x : EuclideanSpace ℝ (Fin (P.ndof j)) :=
    ∑ p, w p • (bR p : EuclideanSpace ℝ (Fin (P.ndof j)))
  have hx_quad : inner ℝ x ((P.stiffnessPolyPart j a).toEuclideanLin x) = 0 := by
    have hrew : dotProduct w ((P.partStiffnessPolyA j a).mulVec w) =
        dotProduct x.ofLp ((P.stiffnessPolyPart j a).mulVec x.ofLp) := by
      rw [partStiffnessPolyA, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.dotProduct_transpose_mulVec, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec,
        P.rangeBasisMat_mulVec_eq j w]
      dsimp only [x, bR]; exact dotProduct_comm _ _
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
      dotProduct_comm, ← hrew, ← heq]
  have hx_ker : x ∈ P.kernelSubspace j := by
    rw [← P.ker_stiffnessPolyPart_toEuclideanLin hP j ha, LinearMap.mem_ker]
    exact toEuclideanLin_eq_zero_of_inner_eq_zero
      (P.stiffnessPolyPart_posSemidef hP j fun e ↦ (ha e).le) hx_quad
  have hx_sub : (∑ p, w p • bR p) = 0 := Subtype.ext (by
    simpa [x] using Submodule.disjoint_def.mp (P.kernelSubspace j).orthogonal_disjoint x hx_ker
      (Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (bR p).2))
  exact hw (funext fun p ↦ Fintype.linearIndependent_iff.mp bR.toBasis.linearIndependent w hx_sub p)

/-- Under `IsPosDefOnPos`, `K_{B,j} = U_{N,j}ᵀ K_{j,0} U_{N,j}` is positive definite. -/
theorem partStiffnessB_posDef {P : StructuralFrame} (hpos : P.IsPosDefOnPos) (j : Fin P.nlc) :
    (P.partStiffnessB j).PosDef := by
  have hK1 : (P.stiffnessMat j (fun _ ↦ 1)).PosDef := hpos.posDef (fun _ ↦ zero_lt_one) j
  have hKB_eq : P.partStiffnessB j =
      (P.kernelBasisMat j)ᵀ * P.stiffnessMat j (fun _ ↦ 1) * P.kernelBasisMat j := by
    rw [stiffnessMat_def, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_assoc (P.kernelBasisMat j)ᵀ (P.stiffnessPolyPart j (fun _ ↦ 1)),
      P.stiffnessPolyPart_mul_kernelBasisMat j (fun _ ↦ 1), Matrix.mul_zero, add_zero]; rfl
  have hpsd := posSemidef_conj_mul hK1.posSemidef (P.kernelBasisMat j)
  rw [hKB_eq, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hKB_eq ▸ hpsd.isHermitian, fun z hz ↦ ?_⟩
  rw [star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.dotProduct_transpose_mulVec, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec]
  have hpos' := hK1.dotProduct_mulVec_pos (x := P.kernelBasisMat j *ᵥ z) fun hzero ↦ ?_
  · simp only [star_trivial] at hpos'; rwa [dotProduct_comm]
  · let bN := stdOrthonormalBasis ℝ (P.kernelSubspace j)
    rw [P.kernelBasisMat_mulVec_eq j z] at hzero
    have hz_sub : (∑ q, z q • bN q) = 0 := Subtype.ext (by
      apply WithLp.ofLp_injective 2; simpa [bN] using hzero)
    exact hz (funext fun q ↦
      Fintype.linearIndependent_iff.mp bN.toBasis.linearIndependent z hz_sub q)

/-- Orthogonal basis matrix `[U_{R,j}, U_{N,j}]` spanning all degrees of freedom in load
case `j`. -/
noncomputable def orthPartMat (P : StructuralFrame) (j : Fin P.nlc) :
    Matrix (Fin (P.ndof j))
      (Fin (Module.finrank ℝ (P.rangeSubspace j)) ⊕
        Fin (Module.finrank ℝ (P.kernelSubspace j))) ℝ :=
  Matrix.fromCols (P.rangeBasisMat j) (P.kernelBasisMat j)

/-- Left orthogonality `(orthPartMat j)ᵀ * orthPartMat j = 1`. -/
theorem orthPartMat_transpose_mul_self (P : StructuralFrame) (j : Fin P.nlc) :
    (P.orthPartMat j)ᵀ * P.orthPartMat j = 1 := by
  let bR := stdOrthonormalBasis ℝ (P.rangeSubspace j)
  let bN := stdOrthonormalBasis ℝ (P.kernelSubspace j)
  have horth : ∀ p q,
      dotProduct (fun i ↦ (P.rangeBasisMat j) i p) (fun i ↦ (P.kernelBasisMat j) i q) = 0 := by
    intro p q; have h := (bR p).2 (bN q : EuclideanSpace ℝ (Fin (P.ndof j))) (bN q).2
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simp only [rangeBasisMat, kernelBasisMat, Matrix.of_apply, dotProduct, star_trivial] at h ⊢
    convert h using 1
  ext α β; rw [Matrix.mul_apply]; rcases α with p₁ | q₁ <;> rcases β with p₂ | q₂
  · simp only [Matrix.one_apply, Sum.inl.injEq]
    conv_rhs => rw [← orthonormal_iff_ite.mp bR.orthonormal p₁ p₂, Submodule.coe_inner,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [orthPartMat, rangeBasisMat, Matrix.fromCols_apply_inl, Matrix.transpose_apply,
      Matrix.of_apply, dotProduct, star_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · exact horth p₁ q₂
  · change dotProduct (fun i ↦ (P.kernelBasisMat j) i q₁) (fun i ↦ (P.rangeBasisMat j) i p₂) = 0
    rw [dotProduct_comm]; exact horth p₂ q₁
  · simp only [Matrix.one_apply, Sum.inr.injEq]
    conv_rhs => rw [← orthonormal_iff_ite.mp bN.orthonormal q₁ q₂, Submodule.coe_inner,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [orthPartMat, kernelBasisMat, Matrix.fromCols_apply_inr, Matrix.transpose_apply,
      Matrix.of_apply, dotProduct, star_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Right orthogonality `orthPartMat j * (orthPartMat j)ᵀ = 1`. -/
theorem orthPartMat_mul_transpose_self (P : StructuralFrame) (j : Fin P.nlc) :
    P.orthPartMat j * (P.orthPartMat j)ᵀ = 1 := by
  have hleft := P.orthPartMat_transpose_mul_self j
  have hinj : Function.Injective (P.orthPartMat j).mulVecLin := fun x y hxy ↦ by
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec] using
      congrArg (P.orthPartMat j)ᵀ.mulVec hxy
  have hfinrank : Module.finrank ℝ ((Fin (P.rangeDim j) ⊕ Fin (P.kernelDim j)) → ℝ) =
      Module.finrank ℝ (Fin (P.ndof j) → ℝ) := by
    simp only [Module.finrank_pi, Fintype.card_sum, Fintype.card_fin]
    have hsum := Submodule.finrank_add_finrank_orthogonal (P.kernelSubspace j)
    rw [finrank_euclideanSpace_fin, add_comm] at hsum; exact hsum
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp hinj
  ext i k; obtain ⟨x, hx⟩ := hsurj (Pi.single k 1)
  have hmul : (P.orthPartMat j * (P.orthPartMat j)ᵀ).mulVec (Pi.single k 1) = Pi.single k 1 := by
    rw [← hx, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc, hleft, Matrix.mul_one]
  simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using congrFun hmul i

/-- Block partitioning of `K_j(a)` under conjugation by `orthPartMat j`. -/
theorem orthPartMat_conj_stiffnessMat {P : StructuralFrame} (hP : P.IsAdmissible)
    (j : Fin P.nlc) (a : Fin P.ne → ℝ) :
    (P.orthPartMat j)ᵀ * P.stiffnessMat j a * P.orthPartMat j =
      Matrix.fromBlocks (P.partStiffnessA j a) (P.partStiffnessAB j)ᵀ
        (P.partStiffnessAB j) (P.partStiffnessB j) := by
  have hKN : P.stiffnessMat j a * P.kernelBasisMat j = P.stiffnessConst j * P.kernelBasisMat j := by
    rw [stiffnessMat_def, Matrix.add_mul, P.stiffnessPolyPart_mul_kernelBasisMat j a, add_zero]
  have hABt : (P.rangeBasisMat j)ᵀ * P.stiffnessMat j a * P.kernelBasisMat j =
      (P.partStiffnessAB j)ᵀ := by
    rw [Matrix.mul_assoc, hKN, ← Matrix.mul_assoc, partStiffnessAB, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose,
      transpose_eq_of_posSemidef (hP.stiffnessConst_posSemidef j), Matrix.mul_assoc]
  have hAB : (P.kernelBasisMat j)ᵀ * P.stiffnessMat j a * P.rangeBasisMat j =
      P.partStiffnessAB j := by
    rw [stiffnessMat_def, Matrix.mul_add, Matrix.add_mul,
      P.kernelBasisMat_transpose_mul_stiffnessPolyPart hP j a, Matrix.zero_mul, add_zero,
      partStiffnessAB]
  have hB : (P.kernelBasisMat j)ᵀ * P.stiffnessMat j a * P.kernelBasisMat j =
      P.partStiffnessB j := by
    rw [Matrix.mul_assoc, hKN, ← Matrix.mul_assoc, partStiffnessB]
  ext α β; rcases α with p₁ | p₁ <;> rcases β with q₂ | q₂
  · simp [orthPartMat, partStiffnessA, Matrix.mul_apply]
  · simpa [orthPartMat, Matrix.mul_apply] using congrFun (congrFun hABt p₁) q₂
  · simpa [orthPartMat, Matrix.mul_apply] using congrFun (congrFun hAB p₁) q₂
  · simpa [orthPartMat, Matrix.mul_apply] using congrFun (congrFun hB p₁) q₂

/-- Decomposition of the force vector `f_j` into `(f_{A,j}, f_{B,j})` under `(orthPartMat j)ᵀ`. -/
theorem orthPartMat_transpose_mulVec_force (P : StructuralFrame) (j : Fin P.nlc) :
    (P.orthPartMat j)ᵀ.mulVec (P.force j) = Sum.elim (P.partForceA j) (P.partForceB j) := by
  ext (_ | q) <;> simp [orthPartMat, partForceA, partForceB, Matrix.mulVec, dotProduct]

private theorem stiffnessMat_mulVec_orthPartMat_iff {P : StructuralFrame} (hP : P.IsAdmissible)
    (hpos : P.IsPosDefOnPos) (j : Fin P.nlc) (a : Fin P.ne → ℝ)
    (uA : Fin (P.rangeDim j) → ℝ) (uB : Fin (P.kernelDim j) → ℝ) :
    P.stiffnessMat j a *ᵥ (P.orthPartMat j *ᵥ Sum.elim uA uB) = P.force j ↔
      P.schurStiffnessMat j a *ᵥ uA = P.schurForce j ∧
        uB = (P.partStiffnessB j)⁻¹ *ᵥ (P.partForceB j - P.partStiffnessAB j *ᵥ uA) := by
  have hKB_unit := (Matrix.isUnit_iff_isUnit_det _).mp (P.partStiffnessB_posDef hpos j).isUnit
  have hconj : ((P.orthPartMat j)ᵀ * P.stiffnessMat j a * P.orthPartMat j) *ᵥ Sum.elim uA uB =
      (P.orthPartMat j)ᵀ *ᵥ P.force j ↔
      P.partStiffnessA j a *ᵥ uA + (P.partStiffnessAB j)ᵀ *ᵥ uB = P.partForceA j ∧
        P.partStiffnessAB j *ᵥ uA + P.partStiffnessB j *ᵥ uB = P.partForceB j := by
    rw [P.orthPartMat_conj_stiffnessMat hP j a, P.orthPartMat_transpose_mulVec_force j,
      Matrix.fromBlocks_mulVec]; simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    exact ⟨fun h ↦ ⟨congrArg (· ∘ Sum.inl) h, congrArg (· ∘ Sum.inr) h⟩,
      fun ⟨h1, h2⟩ ↦ by ext (_ | q) <;> [exact congrFun h1 _; exact congrFun h2 q]⟩
  have hlin : P.stiffnessMat j a *ᵥ (P.orthPartMat j *ᵥ Sum.elim uA uB) = P.force j ↔
      ((P.orthPartMat j)ᵀ * P.stiffnessMat j a * P.orthPartMat j) *ᵥ Sum.elim uA uB =
        (P.orthPartMat j)ᵀ *ᵥ P.force j := by
    refine ⟨fun h ↦ by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h], fun h ↦ ?_⟩
    have h' := congrArg (P.orthPartMat j).mulVec h
    have hL : (P.orthPartMat j) *ᵥ
        (((P.orthPartMat j)ᵀ * P.stiffnessMat j a * P.orthPartMat j) *ᵥ Sum.elim uA uB) =
        P.stiffnessMat j a *ᵥ (P.orthPartMat j *ᵥ Sum.elim uA uB) := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        P.orthPartMat_mul_transpose_self j, Matrix.one_mul, Matrix.mulVec_mulVec]
    have hR : (P.orthPartMat j) *ᵥ ((P.orthPartMat j)ᵀ *ᵥ P.force j) = P.force j := by
      rw [Matrix.mulVec_mulVec, P.orthPartMat_mul_transpose_self j, Matrix.one_mulVec]
    rwa [hL, hR] at h'
  rw [hlin, hconj]
  have huB_iff : P.partStiffnessAB j *ᵥ uA + P.partStiffnessB j *ᵥ uB = P.partForceB j ↔
      uB = (P.partStiffnessB j)⁻¹ *ᵥ (P.partForceB j - P.partStiffnessAB j *ᵥ uA) := by
    have hmulB : (P.partStiffnessB j)⁻¹ *ᵥ (P.partStiffnessB j *ᵥ uB) = uB := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hKB_unit, Matrix.one_mulVec]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 := congrArg (P.partStiffnessB j)⁻¹.mulVec h
      rw [Matrix.mulVec_add, hmulB] at h1; rw [Matrix.mulVec_sub, ← h1]; abel
    · rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hKB_unit, Matrix.one_mulVec]; abel
  rw [huB_iff]; refine and_congr_left fun huB ↦ ?_
  rw [huB, schurStiffnessMat, schurForce, Matrix.sub_mulVec, Matrix.mulVec_sub,
    Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]
  constructor <;> intro h <;> {
    ext p; have hp := congrFun h p; dsimp only [Pi.add_apply, Pi.sub_apply] at hp ⊢; linarith
  }

/-- Schur-complement range equivalence: `f_j ∈ Im(K_j(a)) ↔ f_{sch,j} ∈ Im(K_{sch,j}(a))`. -/
theorem inStiffnessRange_iff_schur {P : StructuralFrame} (hP : P.IsAdmissible)
    (hpos : P.IsPosDefOnPos) (j : Fin P.nlc) (a : Fin P.ne → ℝ) :
    P.InStiffnessRange j a ↔
      P.schurForce j ∈ LinearMap.range (P.schurStiffnessMat j a).mulVecLin := by
  rw [inStiffnessRange_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨u, hu⟩; let u_tilde := (P.orthPartMat j)ᵀ.mulVec u
    have hu_orth : P.orthPartMat j *ᵥ Sum.elim (u_tilde ∘ Sum.inl) (u_tilde ∘ Sum.inr) = u := by
      have helim : Sum.elim (u_tilde ∘ Sum.inl) (u_tilde ∘ Sum.inr) = u_tilde := by
        ext (_ | q) <;> rfl
      rw [helim, Matrix.mulVec_mulVec, P.orthPartMat_mul_transpose_self j, Matrix.one_mulVec]
    rw [← hu_orth, P.stiffnessMat_mulVec_orthPartMat_iff hP hpos j a] at hu
    exact ⟨u_tilde ∘ Sum.inl, hu.1⟩
  · rintro ⟨uA, huA⟩
    let uB := (P.partStiffnessB j)⁻¹ *ᵥ (P.partForceB j - P.partStiffnessAB j *ᵥ uA)
    exact ⟨P.orthPartMat j *ᵥ Sum.elim uA uB,
      (P.stiffnessMat_mulVec_orthPartMat_iff hP hpos j a uA uB).mpr ⟨huA, rfl⟩⟩

/-- Schur-condensed stiffness matrix `K_{sch,j}(a)` is positive semidefinite for `a ≥ 0`. -/
theorem schurStiffnessMat_posSemidef {P : StructuralFrame} (hP : P.IsAdmissible)
    (hpos : P.IsPosDefOnPos) (j : Fin P.nlc) {a : Fin P.ne → ℝ} (ha : ∀ e, 0 ≤ a e) :
    (P.schurStiffnessMat j a).PosSemidef := by
  have hconj_psd := posSemidef_conj_mul (P.stiffnessMat_posSemidef hP j ha) (P.orthPartMat j)
  rw [P.orthPartMat_conj_stiffnessMat hP j a] at hconj_psd
  have hsch := hconj_psd.schur_complement₂₂_covariancePseudoInverse
  have hAB_herm : (P.partStiffnessAB j)ᵀᴴ = P.partStiffnessAB j := by ext p q; simp
  rwa [hAB_herm, Matrix.covariancePseudoInverse_of_posDef (P.partStiffnessB_posDef hpos j)]
    at hsch

/-- Design-independent Schur-condensed stiffness matrix `K_{sch,j,0}` is positive semidefinite. -/
theorem schurStiffnessMat0_posSemidef {P : StructuralFrame} (hP : P.IsAdmissible)
    (hpos : P.IsPosDefOnPos) (j : Fin P.nlc) : (P.schurStiffnessMat0 j).PosSemidef :=
  schurStiffnessMat_zero P j ▸ P.schurStiffnessMat_posSemidef hP hpos j (fun _ ↦ le_rfl)

/-- Exact Schur-complement compliance decomposition: whenever `a ≥ 0` and `f_j ∈ Im(K_j(a))`,
`c_j(a) = f_{B,j}ᵀ K_{B,j}⁻¹ f_{B,j} + f_{sch,j}ᵀ K_{sch,j}(a)† f_{sch,j}`. -/
theorem compliance_eq_const_add_schur {P : StructuralFrame} (hP : P.IsAdmissible)
    (hpos : P.IsPosDefOnPos) (j : Fin P.nlc) {a : Fin P.ne → ℝ} (ha : ∀ e, 0 ≤ a e)
    (hfa : P.InStiffnessRange j a) :
    P.compliance j a = P.compConstLowerBound j + dotProduct (P.schurForce j)
      ((P.schurStiffnessMat j a).covariancePseudoInverse.mulVec (P.schurForce j)) := by
  have hKB_inv_t : (P.partStiffnessB j)⁻¹ᵀ = (P.partStiffnessB j)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv,
      transpose_eq_of_posSemidef (P.partStiffnessB_posDef hpos j).posSemidef]
  obtain ⟨uA, huA⟩ := (P.inStiffnessRange_iff_schur hP hpos j a).mp hfa
  change P.schurStiffnessMat j a *ᵥ uA = P.schurForce j at huA
  let uB := (P.partStiffnessB j)⁻¹ *ᵥ (P.partForceB j - P.partStiffnessAB j *ᵥ uA)
  let u := P.orthPartMat j *ᵥ Sum.elim uA uB
  have hu : P.stiffnessMat j a *ᵥ u = P.force j :=
    (P.stiffnessMat_mulVec_orthPartMat_iff hP hpos j a uA uB).mpr ⟨huA, rfl⟩
  rw [P.compliance_eq_dotProduct_of_mulVec hP j ha hu,
    dotProduct_covariancePseudoInverse_eq_of_mulVec (P.schurStiffnessMat_posSemidef hP hpos j ha)
      huA]
  have hdot : dotProduct (P.force j) u =
      dotProduct ((P.orthPartMat j)ᵀ.mulVec (P.force j)) (Sum.elim uA uB) := by
    simp only [u, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
  rw [hdot, P.orthPartMat_transpose_mulVec_force j, Matrix.dotProduct_block]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, uB, Matrix.mulVec_sub, dotProduct_sub,
    compConstLowerBound, schurForce, sub_dotProduct]
  have hcross : P.partForceB j ⬝ᵥ ((P.partStiffnessB j)⁻¹ *ᵥ (P.partStiffnessAB j *ᵥ uA)) =
      ((P.partStiffnessAB j)ᵀ *ᵥ ((P.partStiffnessB j)⁻¹ *ᵥ P.partForceB j)) ⬝ᵥ uA := by
    calc
      P.partForceB j ⬝ᵥ ((P.partStiffnessB j)⁻¹ *ᵥ (P.partStiffnessAB j *ᵥ uA))
        = (P.partStiffnessAB j *ᵥ uA) ⬝ᵥ ((P.partStiffnessB j)⁻¹ᵀ *ᵥ P.partForceB j) :=
            (Matrix.dotProduct_transpose_mulVec _ _ _).symm
      _ = ((P.partStiffnessB j)⁻¹ *ᵥ P.partForceB j) ⬝ᵥ (P.partStiffnessAB j *ᵥ uA) := by
            rw [hKB_inv_t, dotProduct_comm]
      _ = ((P.partStiffnessAB j)ᵀ *ᵥ ((P.partStiffnessB j)⁻¹ *ᵥ P.partForceB j)) ⬝ᵥ uA := by
            rw [← Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
  rw [hcross]; ring

/-- Equivalence between positive semidefiniteness of `pmiMatrix j c a` and positive
semidefiniteness of the orthogonally partitioned `3 × 3` block matrix
`[c, f_{A,j}ᵀ, f_{B,j}ᵀ; f_{A,j}, K_{A,j}(a), K_{AB,j}ᵀ; f_{B,j}, K_{AB,j}, K_{B,j}]`. -/
theorem pmiMatrix_posSemidef_iff_partBlock {P : StructuralFrame} (hP : P.IsAdmissible)
    (j : Fin P.nlc) (c : ℝ) {a : Fin P.ne → ℝ} (ha : ∀ e, 0 ≤ a e) :
    (P.pmiMatrix j c a).PosSemidef ↔
      (Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ c)
        (Matrix.replicateRow Unit (Sum.elim (P.partForceA j) (P.partForceB j)))
        (Matrix.replicateCol Unit (Sum.elim (P.partForceA j) (P.partForceB j)))
        (Matrix.fromBlocks (P.partStiffnessA j a) (P.partStiffnessAB j)ᵀ
          (P.partStiffnessAB j) (P.partStiffnessB j))).PosSemidef := by
  have hKpart_psd : (Matrix.fromBlocks (P.partStiffnessA j a) (P.partStiffnessAB j)ᵀ
      (P.partStiffnessAB j) (P.partStiffnessB j)).PosSemidef := by
    rw [← P.orthPartMat_conj_stiffnessMat hP j a]
    exact posSemidef_conj_mul (P.stiffnessMat_posSemidef hP j ha) (P.orthPartMat j)
  rw [P.pmiMatrix_posSemidef_iff_exists hP j c ha, fromBlocks_scalar_add_posSemidef_iff hKpart_psd,
    ← fromBlocks_scalar_posSemidef_iff hKpart_psd,
    fromBlocks_scalar_posSemidef_iff_exists hKpart_psd]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, hle⟩
    refine ⟨(P.orthPartMat j)ᵀ.mulVec u, ?_, ?_⟩
    · rw [← P.orthPartMat_conj_stiffnessMat hP j a, ← P.orthPartMat_transpose_mulVec_force j,
        Matrix.mulVec_mulVec, Matrix.mul_assoc, P.orthPartMat_mul_transpose_self j,
        Matrix.mul_one, ← Matrix.mulVec_mulVec, hu]
    · rw [← P.orthPartMat_transpose_mulVec_force j, Matrix.dotProduct_transpose_mulVec,
        Matrix.mulVec_mulVec, P.orthPartMat_mul_transpose_self j, Matrix.one_mulVec,
        dotProduct_comm]
      exact hle
  · rintro ⟨v, hv, hle⟩
    refine ⟨(P.orthPartMat j).mulVec v, ?_, ?_⟩
    · have hv' := congrArg (P.orthPartMat j).mulVec hv
      rwa [← P.orthPartMat_conj_stiffnessMat hP j a, ← P.orthPartMat_transpose_mulVec_force j,
        Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        P.orthPartMat_mul_transpose_self j, Matrix.one_mul, Matrix.mulVec_mulVec,
        P.orthPartMat_mul_transpose_self j, Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at hv'
    · rwa [← P.orthPartMat_transpose_mulVec_force j, dotProduct_comm,
        Matrix.dotProduct_transpose_mulVec] at hle

/-- Equivalence between positive semidefiniteness of `pmiMatrix j c a` and positive
semidefiniteness of the Schur-condensed compliance block
`[c - f_{B,j}ᵀ K_{B,j}⁻¹ f_{B,j}, -f_{sch,j}ᵀ; -f_{sch,j}, K_{sch,j}(a)]`. -/
theorem pmiMatrix_posSemidef_iff_schurBlock {P : StructuralFrame} (hP : P.IsAdmissible)
    (hpos : P.IsPosDefOnPos) (j : Fin P.nlc) (c : ℝ) {a : Fin P.ne → ℝ} (ha : ∀ e, 0 ≤ a e) :
    (P.pmiMatrix j c a).PosSemidef ↔
      (Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ c - P.compConstLowerBound j)
        (-Matrix.replicateRow Unit (P.schurForce j))
        (-Matrix.replicateCol Unit (P.schurForce j))
        (P.schurStiffnessMat j a)).PosSemidef := by
  rw [P.pmiMatrix_posSemidef_iff_compliance hP j c ha,
    fromBlocks_scalar_posSemidef_iff (P.schurStiffnessMat_posSemidef hP hpos j ha)]
  refine ⟨fun ⟨hfa, hle⟩ ↦ ⟨(P.inStiffnessRange_iff_schur hP hpos j a).mp hfa, ?_⟩,
    fun ⟨hsch, hle⟩ ↦ ?_⟩
  · rw [P.compliance_eq_const_add_schur hP hpos j ha hfa] at hle; linarith
  · have hfa := (P.inStiffnessRange_iff_schur hP hpos j a).mpr hsch
    refine ⟨hfa, ?_⟩
    rw [P.compliance_eq_const_add_schur hP hpos j ha hfa]; linarith

/-! ### 2. Infimum and Supremum of Compliance -/

/-- Set of attainable compliance values `{c_j(a) | a ≥ 0, f_j ∈ Im(K_j(a))}`. -/
def complianceSet (P : StructuralFrame) (j : Fin P.nlc) : Set ℝ :=
  {P.compliance j a | (a : Fin P.ne → ℝ) (_ : ∀ e, 0 ≤ a e) (_ : P.InStiffnessRange j a)}

theorem complianceSet_nonempty {P : StructuralFrame} (hpos : P.IsPosDefOnPos) (j : Fin P.nlc) :
    (P.complianceSet j).Nonempty :=
  ⟨P.compliance j (fun _ ↦ 1), fun _ ↦ 1, fun _ ↦ zero_le_one,
    P.inStiffnessRange_of_posDef hpos (fun _ ↦ zero_lt_one) j, rfl⟩

/-- Along uniform scaling `t • 1`, structural compliance converges to `f_{B,j}ᵀ K_{B,j}⁻¹ f_{B,j}`
as `t → ∞`. -/
theorem tendsto_compliance_uniform_atTop {P : StructuralFrame} (hP : P.IsAdmissible)
    (hpos : P.IsPosDefOnPos) (j : Fin P.nlc) :
    Filter.Tendsto (fun t : ℝ ↦ P.compliance j (fun _ ↦ t)) Filter.atTop
      (nhds (P.compConstLowerBound j)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let r := P.rangeDim j; let M₁ := P.partStiffnessPolyA j (fun _ ↦ 1)
  have hM₁ : M₁.PosDef := P.partStiffnessPolyA_posDef hP j (fun _ ↦ zero_lt_one)
  obtain ⟨μ, hμ, hM₁_lb⟩ := exists_pos_mul_dotProduct_le_of_posDef hM₁
  let fsch := P.schurForce j; let T : ℝ := max 1 ((dotProduct fsch fsch + 1) / (μ * (ε / 2)))
  refine ⟨T, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  let a_t : Fin P.ne → ℝ := fun _ ↦ t
  have hfa_t : P.InStiffnessRange j a_t := P.inStiffnessRange_of_posDef hpos (fun _ ↦ ht_pos) j
  have hMt_sub : (P.partStiffnessPolyA j a_t - t • M₁).PosSemidef := by
    refine posSemidef_sub_of_posSemidef
      (P.partStiffnessPolyA_posDef hP j (fun _ ↦ ht_pos)).posSemidef
      (hM₁.posSemidef.smul ht_pos.le) fun w ↦ ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hrew : ∀ s : ℝ, dotProduct w ((P.partStiffnessPolyA j (fun _ ↦ s)).mulVec w) =
        ∑ e : Fin P.ne, ∑ k : Fin 3,
          s ^ (k.1 + 1) * dotProduct w (((P.rangeBasisMat j)ᵀ * P.stiffnessCoeff j e k *
            P.rangeBasisMat j).mulVec w) := fun s ↦ by
      simp [partStiffnessPolyA, stiffnessPolyPart_def, Matrix.mul_sum, Matrix.sum_mul,
        Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hrew t, hrew 1, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hterm_nn : 0 ≤ dotProduct w
        (((P.rangeBasisMat j)ᵀ * P.stiffnessCoeff j e k * P.rangeBasisMat j).mulVec w) := by
      simpa using (posSemidef_conj_mul (hP.stiffnessCoeff_posSemidef j e k)
        (P.rangeBasisMat j)).dotProduct_mulVec_nonneg w
    have hpow : t * 1 ^ (k.1 + 1) ≤ t ^ (k.1 + 1) := by
      simpa using pow_le_pow_right₀ ht1 (Nat.succ_le_succ (Nat.zero_le k.1))
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hpow hterm_nn
  have htμ_pos : 0 < t * μ := mul_pos ht_pos hμ
  have hscaled_pd : ((t * μ) • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef :=
    Matrix.PosDef.one.smul htμ_pos
  have hsch_lb :
      ((P.schurStiffnessMat j a_t) - (t * μ) • (1 : Matrix (Fin r) (Fin r) ℝ)).PosSemidef := by
    refine posSemidef_sub_of_posSemidef
      (P.schurStiffnessMat_posSemidef hP hpos j (fun _ ↦ ht_pos.le))
      hscaled_pd.posSemidef fun w ↦ ?_
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      P.schurStiffnessMat_eq_add j a_t, Matrix.add_mulVec, dotProduct_add]
    have h0_nn := (P.schurStiffnessMat0_posSemidef hP hpos j).dotProduct_mulVec_nonneg w
    simp only [star_trivial] at h0_nn
    have h1_ge : t * dotProduct w (M₁ *ᵥ w) ≤ dotProduct w (P.partStiffnessPolyA j a_t *ᵥ w) := by
      simpa [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul] using hMt_sub.dotProduct_mulVec_nonneg w
    have h2_ge := mul_le_mul_of_nonneg_left (hM₁_lb w) ht_pos.le
    nlinarith
  have hanti := dotProduct_covariancePseudoInverse_anti hscaled_pd.posSemidef hsch_lb (f := fsch)
    ⟨(t * μ)⁻¹ • fsch, by
      rw [Matrix.mulVecLin_apply, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.one_mulVec,
        smul_smul, mul_inv_cancel₀ htμ_pos.ne', one_smul]⟩
  have hscaled_inv : ((t * μ) • (1 : Matrix (Fin r) (Fin r) ℝ)).covariancePseudoInverse =
      (t * μ)⁻¹ • (1 : Matrix (Fin r) (Fin r) ℝ) := by
    rw [Matrix.covariancePseudoInverse_smul _ htμ_pos.le,
      Matrix.covariancePseudoInverse_of_posDef Matrix.PosDef.one, inv_one]
  rw [hscaled_inv, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at hanti
  have hsch_nn :
      0 ≤ dotProduct fsch ((P.schurStiffnessMat j a_t).covariancePseudoInverse *ᵥ fsch) :=
    by simpa using (Matrix.posSemidef_covariancePseudoInverse
      (P.schurStiffnessMat j a_t)).dotProduct_mulVec_nonneg fsch
  have hterm_le : (t * μ)⁻¹ * dotProduct fsch fsch ≤ ε / 2 := by
    rw [inv_mul_eq_div, div_le_iff₀ htμ_pos]
    have h1 : dotProduct fsch fsch + 1 ≤ t * (μ * (ε / 2)) :=
      (div_le_iff₀ (mul_pos hμ (half_pos hε))).mp ((le_max_right _ _).trans ht)
    nlinarith
  rw [Real.dist_eq, P.compliance_eq_const_add_schur hP hpos j (fun _ ↦ ht_pos.le) hfa_t,
    add_sub_cancel_left, abs_of_nonneg hsch_nn]
  linarith

/-- The infimum of compliance across all nonnegative designs equals `f_{B,j}ᵀ K_{B,j}⁻¹ f_{B,j}`. -/
theorem sInf_complianceSet_eq {P : StructuralFrame} (hP : P.IsAdmissible)
    (hpos : P.IsPosDefOnPos) (j : Fin P.nlc) :
    sInf (P.complianceSet j) = P.compConstLowerBound j := by
  have hge : ∀ c ∈ P.complianceSet j, P.compConstLowerBound j ≤ c := by
    rintro _ ⟨a, ha, hfa, rfl⟩; rw [P.compliance_eq_const_add_schur hP hpos j ha hfa]
    have hnn := (Matrix.posSemidef_covariancePseudoInverse
      (P.schurStiffnessMat j a)).dotProduct_mulVec_nonneg (P.schurForce j)
    simp only [star_trivial] at hnn; linarith
  refine le_antisymm ?_ (le_csInf (P.complianceSet_nonempty hpos j) hge)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp (P.tendsto_compliance_uniform_atTop hP hpos j) ε hε
  let t : ℝ := max 1 T
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hdist := hT t (le_max_right _ _)
  rw [Real.dist_eq, abs_lt] at hdist
  have hcsinf : sInf (P.complianceSet j) ≤ P.compliance j (fun _ ↦ t) :=
    csInf_le ⟨P.compConstLowerBound j, hge⟩
      ⟨fun _ ↦ t, fun _ ↦ ht_pos.le, P.inStiffnessRange_of_posDef hpos (fun _ ↦ ht_pos) j, rfl⟩
  linarith

/-- When `kernelSubspace P j` has dimension `0`, the compliance infimum equals `0`. -/
theorem sInf_complianceSet_eq_zero_of_finrank_kernel_eq_zero {P : StructuralFrame}
    (hP : P.IsAdmissible) (hpos : P.IsPosDefOnPos) (j : Fin P.nlc)
    (hker : Module.finrank ℝ (P.kernelSubspace j) = 0) :
    sInf (P.complianceSet j) = 0 := by
  rw [P.sInf_complianceSet_eq hP hpos j, compConstLowerBound]
  have hfB : P.partForceB j = 0 := funext fun i ↦ by have := i.2; omega
  simp [hfB]

/-- Boundedness of the compliance set when `f_{sch,j} ∈ Im(K_{sch,j,0})`. -/
theorem bddAbove_complianceSet_of_mem_range {P : StructuralFrame} (hP : P.IsAdmissible)
    (hpos : P.IsPosDefOnPos) (j : Fin P.nlc)
    (hsch0 : P.schurForce j ∈ LinearMap.range (P.schurStiffnessMat0 j).mulVecLin) :
    BddAbove (P.complianceSet j) := by
  have hf0 : P.InStiffnessRange j 0 := by
    rw [P.inStiffnessRange_iff_schur hP hpos j 0, schurStiffnessMat_zero]; exact hsch0
  exact ⟨P.compliance j 0, by
    rintro _ ⟨a, ha, _, rfl⟩; exact P.compliance_anti hP j (fun _ ↦ le_rfl) ha hf0⟩

/-- Exact compliance supremum when `f_{sch,j} ∈ Im(K_{sch,j,0})`:
`sup c_j(a) = f_{B,j}ᵀ K_{B,j}⁻¹ f_{B,j} + f_{sch,j}ᵀ K_{sch,j,0}† f_{sch,j}`. -/
theorem sSup_complianceSet_eq_of_mem_range {P : StructuralFrame} (hP : P.IsAdmissible)
    (hpos : P.IsPosDefOnPos) (j : Fin P.nlc)
    (hsch0 : P.schurForce j ∈ LinearMap.range (P.schurStiffnessMat0 j).mulVecLin) :
    sSup (P.complianceSet j) = P.compConstLowerBound j + dotProduct (P.schurForce j)
      ((P.schurStiffnessMat0 j).covariancePseudoInverse.mulVec (P.schurForce j)) := by
  have hf0 : P.InStiffnessRange j 0 := by
    rw [P.inStiffnessRange_iff_schur hP hpos j 0, schurStiffnessMat_zero]; exact hsch0
  have heq0 : P.compliance j 0 = P.compConstLowerBound j + dotProduct (P.schurForce j)
      ((P.schurStiffnessMat0 j).covariancePseudoInverse.mulVec (P.schurForce j)) := by
    rw [P.compliance_eq_const_add_schur hP hpos j (a := 0) (fun _ ↦ le_rfl) hf0,
      schurStiffnessMat_zero]
  refine le_antisymm ?_
    (heq0 ▸ le_csSup (P.bddAbove_complianceSet_of_mem_range hP hpos j hsch0)
      ⟨0, fun _ ↦ le_rfl, hf0, rfl⟩)
  rw [← heq0]; refine csSup_le (P.complianceSet_nonempty hpos j) ?_
  rintro _ ⟨a, ha, _, rfl⟩; exact P.compliance_anti hP j (fun _ ↦ le_rfl) ha hf0

/-- Unboundedness of compliance on strictly positive designs when `f_{sch,j} ∉ Im(K_{sch,j,0})`. -/
theorem exists_compliance_gt_of_not_mem_range {P : StructuralFrame} (hP : P.IsAdmissible)
    (hpos : P.IsPosDefOnPos) (j : Fin P.nlc)
    (hsch0 : P.schurForce j ∉ LinearMap.range (P.schurStiffnessMat0 j).mulVecLin) (M : ℝ) :
    ∃ a : Fin P.ne → ℝ, (∀ e, 0 < a e) ∧ M < P.compliance j a := by
  by_contra! hle
  let fsch := P.schurForce j
  let S : ℝ → Matrix (Unit ⊕ Fin (P.rangeDim j)) (Unit ⊕ Fin (P.rangeDim j)) ℝ :=
    fun t ↦ Matrix.fromBlocks (Matrix.of fun _ _ ↦ M) (-Matrix.replicateRow Unit fsch)
      (-Matrix.replicateCol Unit fsch) (P.schurStiffnessMat j (fun _ ↦ t))
  have hS_pos : ∀ n : ℕ, (S (1 / ((n : ℝ) + 1))).PosSemidef := by
    intro n; let t : ℝ := 1 / ((n : ℝ) + 1); have ht : 0 < t := one_div_pos.mpr (by positivity)
    have hfa := P.inStiffnessRange_of_posDef hpos (fun _ ↦ ht) j
    rw [fromBlocks_scalar_posSemidef_iff
      (P.schurStiffnessMat_posSemidef hP hpos j (fun _ ↦ ht.le)) fsch M]
    refine ⟨(P.inStiffnessRange_iff_schur hP hpos j (fun _ ↦ t)).mp hfa, ?_⟩
    have hcomp := hle (fun _ ↦ t) (fun _ ↦ ht)
    rw [P.compliance_eq_const_add_schur hP hpos j (fun _ ↦ ht.le) hfa] at hcomp
    have hKB_inv_nn : 0 ≤ P.compConstLowerBound j := by
      simpa [compConstLowerBound] using
        (P.partStiffnessB_posDef hpos j).inv.posSemidef.dotProduct_mulVec_nonneg (P.partForceB j)
    linarith
  have hS_cont : Continuous S := by
    refine continuous_matrix fun p q ↦ ?_
    rcases p with _ | p <;> rcases q with _ | q
    · simpa [S] using continuous_const
    · simpa [S] using continuous_const
    · simpa [S] using continuous_const
    · simp only [S, Matrix.fromBlocks_apply₂₂, schurStiffnessMat, Matrix.sub_apply,
        partStiffnessA, Matrix.mul_apply]
      have hstiff : Continuous (fun t : ℝ ↦ P.stiffnessMat j (fun _ ↦ t)) :=
        (P.continuous_stiffnessMat j).comp (continuous_pi fun _ ↦ continuous_id)
      have hentry : ∀ x y, Continuous (fun t : ℝ ↦ P.stiffnessMat j (fun _ ↦ t) y x) :=
        fun x y ↦ hstiff.matrix_elem y x
      fun_prop
  have hS0 : (S 0).PosSemidef := isClosed_setOfPred_posSemidef.isSeqClosed hS_pos
    (hS_cont.tendsto 0 |>.comp tendsto_one_div_add_atTop_nhds_zero_nat)
  have hS0_eq : S 0 = Matrix.fromBlocks (Matrix.of fun _ _ ↦ M) (-Matrix.replicateRow Unit fsch)
      (-Matrix.replicateCol Unit fsch) (P.schurStiffnessMat0 j) := by
    have h0 : P.schurStiffnessMat j (fun _ ↦ 0) = P.schurStiffnessMat0 j :=
      schurStiffnessMat_zero P j
    ext (_ | p) (_ | q) <;> simp [S, h0]
  rw [hS0_eq, fromBlocks_scalar_posSemidef_iff
    (P.schurStiffnessMat0_posSemidef hP hpos j) fsch M] at hS0
  exact hsch0 hS0.1

/-- Unboundedness above of `complianceSet` when `f_{sch,j} ∉ Im(K_{sch,j,0})`. -/
theorem not_bddAbove_complianceSet_of_not_mem_range {P : StructuralFrame} (hP : P.IsAdmissible)
    (hpos : P.IsPosDefOnPos) (j : Fin P.nlc)
    (hsch0 : P.schurForce j ∉ LinearMap.range (P.schurStiffnessMat0 j).mulVecLin) :
    ¬ BddAbove (P.complianceSet j) := by
  rintro ⟨M, hM⟩
  obtain ⟨a, ha, hgt⟩ := P.exists_compliance_gt_of_not_mem_range hP hpos j hsch0 M
  linarith [hM ⟨a, fun e ↦ (ha e).le, P.inStiffnessRange_of_posDef hpos ha j, rfl⟩]

end StructuralFrame

/-! ### 3. Two-DOF Witness for the Constant Offset in the Compliance Supremum -/

/-- Two-DOF single-element frame with `K_0 = I_2`, `K^{(1)} = diag(1, 0)`, and `f = (1, 1)ᵀ`. -/
def twoDofSuppFrame : StructuralFrame where
  ne := 1; nlc := 1; ndof := fun _ ↦ 2; density := fun _ ↦ 1; volMult := fun _ ↦ 1
  compBound := fun _ ↦ 1; force := fun _ ↦ ![1, 1]; stiffnessConst := fun _ ↦ 1
  stiffnessCoeff := fun _ _ k ↦ if k = 0 then Matrix.diagonal ![1, 0] else 0

private theorem twoDofSuppFrame_stiffnessMat (j : Fin twoDofSuppFrame.nlc)
    (a : Fin twoDofSuppFrame.ne → ℝ) :
    twoDofSuppFrame.stiffnessMat j a = Matrix.diagonal ![1 + a ⟨0, Nat.zero_lt_one⟩, 1] := by
  rw [StructuralFrame.stiffnessMat_def, StructuralFrame.stiffnessPolyPart_def]
  have hsum1 : ∀ g : Fin twoDofSuppFrame.ne → Matrix (Fin (twoDofSuppFrame.ndof j))
      (Fin (twoDofSuppFrame.ndof j)) ℝ,
      (∑ x : Fin twoDofSuppFrame.ne, g x) = g ⟨0, Nat.zero_lt_one⟩ := fun g ↦
    Finset.sum_eq_single ⟨0, Nat.zero_lt_one⟩ (fun b _ hb ↦ False.elim (hb (Fin.ext (by omega))))
      (fun h ↦ False.elim (h (Finset.mem_univ _)))
  simp only [hsum1, Fin.sum_univ_three, Fin.isValue]
  change (1 : Matrix (Fin 2) (Fin 2) ℝ) +
    (a ⟨0, Nat.zero_lt_one⟩ ^ 1 • (Matrix.diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ) +
      a ⟨0, Nat.zero_lt_one⟩ ^ 2 • (0 : Matrix (Fin 2) (Fin 2) ℝ) +
      a ⟨0, Nat.zero_lt_one⟩ ^ 3 • (0 : Matrix (Fin 2) (Fin 2) ℝ)) =
    (Matrix.diagonal ![1 + a ⟨0, Nat.zero_lt_one⟩, 1] : Matrix (Fin 2) (Fin 2) ℝ)
  ext r s; fin_cases r <;> fin_cases s <;> simp

/-- `twoDofSuppFrame` satisfies all standing admissibility hypotheses. -/
theorem twoDofSuppFrame_isAdmissible : twoDofSuppFrame.IsAdmissible := by
  refine ⟨fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one,
    fun _ h ↦ one_ne_zero (congrFun h ⟨0, Nat.zero_lt_two⟩),
    fun _ ↦ Matrix.PosSemidef.one, fun _ _ k ↦ ?_⟩
  by_cases hk : k = 0
  · simp only [twoDofSuppFrame, hk, ↓reduceIte]
    exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  · simp [twoDofSuppFrame, hk, Matrix.PosSemidef.zero]

/-- `twoDofSuppFrame` satisfies `IsPosDefOnPos`. -/
theorem twoDofSuppFrame_isPosDefOnPos : twoDofSuppFrame.IsPosDefOnPos := by
  intro a ha j; rw [twoDofSuppFrame_stiffnessMat j a]
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  fin_cases i
  · change 0 < 1 + a ⟨0, Nat.zero_lt_one⟩; linarith [ha ⟨0, Nat.zero_lt_one⟩]
  · change (0 : ℝ) < 1; exact zero_lt_one

/-- On `twoDofSuppFrame`, `K_{sch,0,0}` is invertible, `f_{sch,0} ∈ Im(K_{sch,0,0})`, and
`sSup c_0 = 2 > 1 = f_{sch,0}ᵀ K_{sch,0,0}⁻¹ f_{sch,0}`, witnessing that the compliance supremum
requires the additive constant term `f_{B,j}ᵀ K_{B,j}⁻¹ f_{B,j}`. -/
theorem twoDofSuppFrame_sSup_gt_schur_term :
    let j₀ : Fin twoDofSuppFrame.nlc := ⟨0, Nat.zero_lt_one⟩
    IsUnit (twoDofSuppFrame.schurStiffnessMat0 j₀) ∧
      twoDofSuppFrame.schurForce j₀ ∈
        LinearMap.range (twoDofSuppFrame.schurStiffnessMat0 j₀).mulVecLin ∧
      0 < twoDofSuppFrame.compConstLowerBound j₀ ∧
      dotProduct (twoDofSuppFrame.schurForce j₀)
        ((twoDofSuppFrame.schurStiffnessMat0 j₀)⁻¹.mulVec (twoDofSuppFrame.schurForce j₀)) <
        sSup (twoDofSuppFrame.complianceSet j₀) := by
  intro j₀; let e₀ : Fin twoDofSuppFrame.ne := ⟨0, Nat.zero_lt_one⟩
  have hf : twoDofSuppFrame.force j₀ = ![1, 1] := rfl
  have hK_pd : ∀ a : Fin twoDofSuppFrame.ne → ℝ, (∀ e, 0 ≤ a e) →
      (twoDofSuppFrame.stiffnessMat j₀ a).PosDef := fun a ha ↦ by
    rw [twoDofSuppFrame_stiffnessMat j₀ a]; refine Matrix.PosDef.diagonal fun i ↦ ?_; fin_cases i
    · change 0 < 1 + a e₀; linarith [ha e₀]
    · change (0 : ℝ) < 1; exact zero_lt_one
  have hsch0_pd : (twoDofSuppFrame.schurStiffnessMat0 j₀).PosDef := by
    have hconj : ((twoDofSuppFrame.orthPartMat j₀)ᵀ * twoDofSuppFrame.stiffnessMat j₀ 0 *
        twoDofSuppFrame.orthPartMat j₀).PosDef := by
      have hpsd := posSemidef_conj_mul (hK_pd 0 fun _ ↦ le_rfl).posSemidef
        (twoDofSuppFrame.orthPartMat j₀)
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hpsd.isHermitian, fun v hv ↦ ?_⟩
      have hw : twoDofSuppFrame.orthPartMat j₀ *ᵥ v ≠ 0 := fun h0 ↦ hv <| by
        have h1 := congrArg (twoDofSuppFrame.orthPartMat j₀)ᵀ.mulVec h0
        rwa [Matrix.mulVec_mulVec, twoDofSuppFrame.orthPartMat_transpose_mul_self j₀,
          Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      rw [star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.dotProduct_transpose_mulVec, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec,
        dotProduct_comm]
      simpa only [star_trivial] using (hK_pd 0 fun _ ↦ le_rfl).dotProduct_mulVec_pos hw
    rw [twoDofSuppFrame.orthPartMat_conj_stiffnessMat twoDofSuppFrame_isAdmissible j₀ 0] at hconj
    have hsch : (twoDofSuppFrame.schurStiffnessMat j₀ 0).PosDef := by
      have hpsd := twoDofSuppFrame.schurStiffnessMat_posSemidef twoDofSuppFrame_isAdmissible
        twoDofSuppFrame_isPosDefOnPos j₀ (a := 0) (fun _ ↦ le_rfl)
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hpsd.isHermitian, fun uA huA ↦ ?_⟩
      let uB := -((twoDofSuppFrame.partStiffnessB j₀)⁻¹ *ᵥ
        (twoDofSuppFrame.partStiffnessAB j₀ *ᵥ uA))
      have hne : Sum.elim uA uB ≠ 0 := fun h0 ↦ huA (funext fun p ↦ congrFun h0 (Sum.inl p))
      have hpos_v := hconj.dotProduct_mulVec_pos hne
      have hKB_unit := (Matrix.isUnit_iff_isUnit_det _).mp
        (twoDofSuppFrame.partStiffnessB_posDef twoDofSuppFrame_isPosDefOnPos j₀).isUnit
      have hmul : Matrix.fromBlocks (twoDofSuppFrame.partStiffnessA j₀ 0)
          (twoDofSuppFrame.partStiffnessAB j₀)ᵀ (twoDofSuppFrame.partStiffnessAB j₀)
          (twoDofSuppFrame.partStiffnessB j₀) *ᵥ Sum.elim uA uB =
          Sum.elim (twoDofSuppFrame.schurStiffnessMat j₀ 0 *ᵥ uA) 0 := by
        rw [Matrix.fromBlocks_mulVec]
        simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, uB, Matrix.mulVec_neg,
          Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hKB_unit,
          Matrix.one_mul, StructuralFrame.schurStiffnessMat, Matrix.sub_mulVec,
          ← sub_eq_add_neg, sub_self]
      rw [star_trivial, hmul, Matrix.dotProduct_block] at hpos_v
      simpa [star_trivial] using hpos_v
    rwa [StructuralFrame.schurStiffnessMat_zero] at hsch
  have hcomp_val : ∀ a : Fin twoDofSuppFrame.ne → ℝ, (∀ e, 0 ≤ a e) →
      twoDofSuppFrame.compliance j₀ a = (1 + a e₀)⁻¹ + 1 := fun a ha ↦ by
    have hK_inv : (twoDofSuppFrame.stiffnessMat j₀ a)⁻¹ =
        Matrix.diagonal ![(1 + a e₀)⁻¹, 1] := by
      have hpos0 : 0 < 1 + a e₀ := by linarith [ha e₀]
      rw [twoDofSuppFrame_stiffnessMat j₀ a]; refine Matrix.inv_eq_right_inv ?_
      change Matrix.diagonal ![1 + a e₀, 1] * Matrix.diagonal ![(1 + a e₀)⁻¹, 1] =
        (1 : Matrix (Fin 2) (Fin 2) ℝ)
      ext r s; fin_cases r <;> fin_cases s <;> simp [mul_inv_cancel₀ hpos0.ne']
    rw [StructuralFrame.compliance_def, Matrix.covariancePseudoInverse_of_posDef (hK_pd a ha),
      hK_inv, hf]
    change dotProduct (![1, 1] : Fin 2 → ℝ)
      ((Matrix.diagonal ![(1 + a e₀)⁻¹, 1]).mulVec ![1, 1]) = (1 + a e₀)⁻¹ + 1
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hfa0 : twoDofSuppFrame.InStiffnessRange j₀ 0 := by
    refine ⟨![1, 1], ?_⟩; rw [twoDofSuppFrame_stiffnessMat j₀ 0, hf]
    change (Matrix.diagonal ![1 + (0 : Fin twoDofSuppFrame.ne → ℝ) e₀, 1] :
      Matrix (Fin 2) (Fin 2) ℝ).mulVecLin ![1, 1] = ![1, 1]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hsch0_mem : twoDofSuppFrame.schurForce j₀ ∈
      LinearMap.range (twoDofSuppFrame.schurStiffnessMat0 j₀).mulVecLin := by
    rw [← twoDofSuppFrame.schurStiffnessMat_zero j₀,
      ← twoDofSuppFrame.inStiffnessRange_iff_schur twoDofSuppFrame_isAdmissible
        twoDofSuppFrame_isPosDefOnPos j₀ 0]
    exact hfa0
  have hsup : sSup (twoDofSuppFrame.complianceSet j₀) = 2 := by
    have hub : ∀ c ∈ twoDofSuppFrame.complianceSet j₀, c ≤ 2 := by
      rintro _ ⟨a, ha, _, rfl⟩; rw [hcomp_val a ha]
      have h1 : (1 + a e₀)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [ha e₀])
      linarith
    refine le_antisymm
      (csSup_le (twoDofSuppFrame.complianceSet_nonempty twoDofSuppFrame_isPosDefOnPos j₀) hub) ?_
    have h0 : twoDofSuppFrame.compliance j₀ 0 = 2 := by rw [hcomp_val 0 (fun _ ↦ le_rfl)]; norm_num
    exact h0 ▸ le_csSup ⟨2, hub⟩ ⟨0, fun _ ↦ le_rfl, hfa0, rfl⟩
  have hinf : sInf (twoDofSuppFrame.complianceSet j₀) = 1 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (le_csInf (twoDofSuppFrame.complianceSet_nonempty twoDofSuppFrame_isPosDefOnPos j₀)
        (by rintro _ ⟨a, ha, _, rfl⟩; rw [hcomp_val a ha]
            have hnn : 0 ≤ (1 + a e₀)⁻¹ := inv_nonneg.mpr (by linarith [ha e₀]); linarith))
    have hbdd : BddBelow (twoDofSuppFrame.complianceSet j₀) := ⟨0, by
      rintro _ ⟨a, _, _, rfl⟩; exact twoDofSuppFrame.compliance_nonneg j₀ a⟩
    have hle := csInf_le hbdd ⟨fun _ ↦ ε⁻¹, fun _ ↦ inv_nonneg.mpr hε.le,
      twoDofSuppFrame.inStiffnessRange_of_posDef twoDofSuppFrame_isPosDefOnPos
        (fun _ ↦ inv_pos.mpr hε) j₀, rfl⟩
    rw [hcomp_val (fun _ ↦ ε⁻¹) (fun _ ↦ inv_nonneg.mpr hε.le)] at hle
    have hinv : (1 + ε⁻¹)⁻¹ ≤ ε :=
      (inv_anti₀ (inv_pos.mpr hε) (by linarith)).trans_eq (inv_inv ε)
    linarith
  have hconst_eq : twoDofSuppFrame.compConstLowerBound j₀ = 1 := by
    rw [← twoDofSuppFrame.sInf_complianceSet_eq twoDofSuppFrame_isAdmissible
      twoDofSuppFrame_isPosDefOnPos j₀, hinf]
  have hsch_eq : dotProduct (twoDofSuppFrame.schurForce j₀)
      ((twoDofSuppFrame.schurStiffnessMat0 j₀)⁻¹.mulVec (twoDofSuppFrame.schurForce j₀)) = 1 := by
    have h0 := twoDofSuppFrame.compliance_eq_const_add_schur twoDofSuppFrame_isAdmissible
      twoDofSuppFrame_isPosDefOnPos j₀ (a := 0) (fun _ ↦ le_rfl) hfa0
    rw [hcomp_val 0 (fun _ ↦ le_rfl), hconst_eq, StructuralFrame.schurStiffnessMat_zero,
      Matrix.covariancePseudoInverse_of_posDef hsch0_pd] at h0
    simp only [Pi.zero_apply, add_zero, inv_one] at h0; linarith
  rw [hconst_eq, hsch_eq, hsup]
  exact ⟨hsch0_pd.isUnit, hsch0_mem, zero_lt_one, one_lt_two⟩

end Papers.arxiv_2211_14066
