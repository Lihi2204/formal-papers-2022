module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Guo, Jing-Mei Qiu, "A conservative low
   rank tensor method for the Vlasov dynamics", arXiv:2201.10397,
   https://arxiv.org/abs/2201.10397, DOI: https://doi.org/10.1137/22m1473960. Original paper
   copyright (c) 2022 Wei Guo, Jing-Mei Qiu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD
public import Papers.arxiv_2201_10397.Discrete1D1V
public import Papers.arxiv_2201_10397.HTFormat2D2V
public import Papers.arxiv_2201_10397.HTFormatDefs
public import Papers.arxiv_2201_10397.HTInner2D2V

/-!
# Conservative 2D2V HT Truncation (Proposition 4.2) and Algorithm 2

Hierarchical HOSVD truncation (`hosvdTrunc4D`), post-projection conservative 2D2V HT truncation
`postProjTrunc2D2V` / `consTrunc2D2V` (`eq: widetilde_T`, `eq: Tc2d2v`, Section 4.2),
Proposition 4.2 (`postProjTrunc2D2V_moments_eq_zero`, `consTrunc2D2V_moments_eq`, `prop_2d2v_cons`),
and Algorithm 2 (`alg: low_rank2d`) from `algorithm.tex`
(Section 4.2).

## Main declarations

- `leftSvdProj`, `posSingularValueSet_transpose`, `leftSvdProj_eq_of_svd`,
  `leftSvdProj_eq_zero_of_forall_lt`.
- `unfoldBipartitionInv`, `bipartitionTrunc`, `hosvdTrunc4D`, `naiveWeightedHosvd2D2V`.
- `postProjTrunc2D2V`, `consTrunc2D2V`, `alg2ConsTrunc`, `alg2ConsTrunc_eq_consTrunc2D2V`.
- `postProjTrunc2D2V_moments_eq_zero`, `consTrunc2D2V_moments_eq`, `prop_2d2v_cons`.

## Source Notes

- Builds on the pointwise weight convention and explicit positivity/odd-moment symmetry
  hypotheses recorded in `Discrete1D1V` (`Source Notes 3–4`).
-/

@[expose] public section

namespace Papers.arxiv_2201_10397

open scoped BigOperators Matrix

/-! ### 1. Hierarchical HOSVD, Conservative Truncation `consTrunc2D2V`, and Algorithm 2 -/

section HOSVDAndConsTrunc

section LeftProj

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]

/-- Left-singular tolerance-truncated spectral projector `(Aᵀ).truncSvdProj tol` onto the left
singular subspace of `A : Matrix m n ℝ` with singular values `σ ≥ tol`. -/
noncomputable def leftSvdProj (A : Matrix m n ℝ) (tol : ℝ) : Matrix m m ℝ :=
  (Aᵀ).truncSvdProj tol

theorem leftSvdProj_def (A : Matrix m n ℝ) (tol : ℝ) :
    leftSvdProj A tol = (Aᵀ).truncSvdProj tol := rfl

private lemma mem_spectrum_real_iff_mulVec {p : Type*} [Fintype p] [DecidableEq p]
    (M : Matrix p p ℝ) (μ : ℝ) :
    μ ∈ spectrum ℝ M ↔ ∃ x : p → ℝ, x ≠ 0 ∧ M *ᵥ x = μ • x := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, ← Matrix.mulVec_injective_iff_isUnit]
  have hinj : Function.Injective ((μ • (1 : Matrix p p ℝ) - M).mulVec) ↔
      ∀ x : p → ℝ, (μ • (1 : Matrix p p ℝ) - M) *ᵥ x = 0 → x = 0 := by
    rw [← Matrix.coe_mulVecLin, injective_iff_map_eq_zero]
  rw [hinj]; push Not
  refine exists_congr fun x ↦ ?_
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]
  exact and_comm

/-- Transpose invariance of `Matrix.posSingularValueSet` over `ℝ`. -/
theorem posSingularValueSet_transpose [DecidableEq n] (A : Matrix m n ℝ) :
    (Aᵀ).posSingularValueSet = A.posSingularValueSet := by
  ext s
  by_cases hs : 0 < s
  · have hs2 : s ^ 2 ≠ 0 := (sq_pos_of_pos hs).ne'
    rw [Matrix.mem_posSingularValueSet_iff_sq_mem_spectrum _ hs,
      Matrix.mem_posSingularValueSet_iff_sq_mem_spectrum _ hs,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_transpose, mem_spectrum_real_iff_mulVec, mem_spectrum_real_iff_mulVec]
    constructor
    · rintro ⟨x, hx0, hmul⟩
      refine ⟨Aᵀ *ᵥ x, fun h0 ↦ hx0 ?_, ?_⟩
      · have hAx : (A * Aᵀ) *ᵥ x = 0 := by rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
        rw [hAx] at hmul; exact (smul_eq_zero.mp hmul.symm).resolve_left hs2
      · rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec (M := A) (N := Aᵀ), hmul,
          Matrix.mulVec_smul]
    · rintro ⟨y, hy0, hmul⟩
      refine ⟨A *ᵥ y, fun h0 ↦ hy0 ?_, ?_⟩
      · have hAy : (Aᵀ * A) *ᵥ y = 0 := by rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
        rw [hAy] at hmul; exact (smul_eq_zero.mp hmul.symm).resolve_left hs2
      · rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec (M := Aᵀ) (N := A), hmul,
          Matrix.mulVec_smul]
  · simp [Matrix.posSingularValueSet_def, hs]

/-- Compact SVD formula for `leftSvdProj`: if `A = U * diagonal σ * Vᴴ` (`Uᴴ * U = 1`,
`Vᴴ * V = 1`, `0 ≤ σ`), then
`leftSvdProj A tol = U * diagonal (if 0 < σ k ∧ tol ≤ σ k then 1 else 0) * Uᵀ`. -/
theorem leftSvdProj_eq_of_svd {r : Type*} [Fintype r] [DecidableEq r]
    {A : Matrix m n ℝ} {U : Matrix m r ℝ} {V : Matrix n r ℝ} {σ : r → ℝ}
    (hA : A = U * Matrix.diagonal σ * Vᴴ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hσ : ∀ k, 0 ≤ σ k) (tol : ℝ) :
    leftSvdProj A tol =
      U * Matrix.diagonal (fun k ↦ if 0 < σ k ∧ tol ≤ σ k then (1 : ℝ) else 0) * Uᵀ := by
  classical
  have hAT : Aᵀ = V * Matrix.diagonal σ * Uᴴ := by
    rw [hA, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]
  rw [leftSvdProj_def, Matrix.truncSvdProj_eq_of_svd hAT hV hU hσ tol,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- If every positive singular value of `A` is strictly below `tol`, `leftSvdProj A tol = 0`. -/
theorem leftSvdProj_eq_zero_of_forall_lt [DecidableEq n] {A : Matrix m n ℝ} {tol : ℝ}
    (h : ∀ s ∈ A.posSingularValueSet, s < tol) : leftSvdProj A tol = 0 := by
  rw [leftSvdProj_def]; refine Matrix.truncSvdProj_eq_zero_of_forall_lt fun s hs ↦ ?_
  rw [posSingularValueSet_transpose] at hs; exact h s hs

end LeftProj

section TruncDefs

/-- Inverse of `Matrix.bipartitionUnfold (fun k : Fin 4 ↦ k.1 < 2)` recovering
`Tensor4D N1 N2 N3 N4`. -/
def unfoldBipartitionInv {N1 N2 N3 N4 : ℕ}
    (M : Matrix ((j : {j : Fin 4 // j.1 < 2}) → Fin (shape4D N1 N2 N3 N4 j))
      ((j : {j : Fin 4 // ¬ j.1 < 2}) → Fin (shape4D N1 N2 N3 N4 j)) ℝ) :
    Tensor4D N1 N2 N3 N4 :=
  fun x ↦ M (fun j ↦ x j.1) (fun j ↦ x j.1)

theorem unfoldBipartitionInv_def {N1 N2 N3 N4 : ℕ}
    (M : Matrix ((j : {j : Fin 4 // j.1 < 2}) → Fin (shape4D N1 N2 N3 N4 j))
      ((j : {j : Fin 4 // ¬ j.1 < 2}) → Fin (shape4D N1 N2 N3 N4 j)) ℝ) :
    unfoldBipartitionInv M = fun x ↦ M (fun j ↦ x j.1) (fun j ↦ x j.1) := rfl

@[simp, grind =] theorem unfoldBipartitionInv_bipartitionUnfold {N1 N2 N3 N4 : ℕ}
    (X : Tensor4D N1 N2 N3 N4) :
    unfoldBipartitionInv (Matrix.bipartitionUnfold (fun k : Fin 4 ↦ k.1 < 2) X) = X := by
  ext x; simp [unfoldBipartitionInv_def, Matrix.bipartitionUnfold_apply]

@[simp, grind =] theorem bipartitionUnfold_unfoldBipartitionInv {N1 N2 N3 N4 : ℕ}
    (M : Matrix ((j : {j : Fin 4 // j.1 < 2}) → Fin (shape4D N1 N2 N3 N4 j))
      ((j : {j : Fin 4 // ¬ j.1 < 2}) → Fin (shape4D N1 N2 N3 N4 j)) ℝ) :
    Matrix.bipartitionUnfold (fun k : Fin 4 ↦ k.1 < 2) (unfoldBipartitionInv M) = M := by
  ext i1 i2; simp only [Matrix.bipartitionUnfold_apply, unfoldBipartitionInv_def]
  congr 1 <;> ext j <;> simp [j.2]

/-- Root bipartition `(π₁₂ ⊗ π₃₄)` truncation on the `{(0, 1), (2, 3)}` matricization of
`X : Tensor4D N1 N2 N3 N4`. -/
noncomputable def bipartitionTrunc {N1 N2 N3 N4 : ℕ} (tol : ℝ) (X : Tensor4D N1 N2 N3 N4) :
    Tensor4D N1 N2 N3 N4 :=
  let A := Matrix.bipartitionUnfold (fun k : Fin 4 ↦ k.1 < 2) X
  unfoldBipartitionInv (leftSvdProj A tol * A * A.truncSvdProj tol)

theorem bipartitionTrunc_def {N1 N2 N3 N4 : ℕ} (tol : ℝ) (X : Tensor4D N1 N2 N3 N4) :
    bipartitionTrunc tol X =
      let A := Matrix.bipartitionUnfold (fun k : Fin 4 ↦ k.1 < 2) X
      unfoldBipartitionInv (leftSvdProj A tol * A * A.truncSvdProj tol) := rfl

/-- Full hierarchical HOSVD truncation operator `T_ε` (`\label{eq: f2_2d2v}`):
`(π₁ ⊗ π₂ ⊗ π₃ ⊗ π₄)(π₁₂ ⊗ π₃₄) X`. -/
noncomputable def hosvdTrunc4D {N1 N2 N3 N4 : ℕ} (tol : ℝ) (X : Tensor4D N1 N2 N3 N4) :
    Tensor4D N1 N2 N3 N4 :=
  Matrix.multilinearContract (fun k ↦ leftSvdProj (Matrix.modeUnfold k X) tol)
    (bipartitionTrunc tol X)

theorem hosvdTrunc4D_def {N1 N2 N3 N4 : ℕ} (tol : ℝ) (X : Tensor4D N1 N2 N3 N4) :
    hosvdTrunc4D tol X =
      Matrix.multilinearContract (fun k ↦ leftSvdProj (Matrix.modeUnfold k X) tol)
        (bipartitionTrunc tol X) := rfl

/-- Naive weighted hierarchical HOSVD truncation `\sqrt{w} ⋆ T_ε(w⁻¹/² ⋆ f₂)`
(`\label{eq: f2_2d2v}`). -/
noncomputable def naiveWeightedHosvd2D2V {N1 N2 Nv : ℕ} (w : Fin Nv → ℝ)
    (f₂ : Tensor4D N1 N2 Nv Nv) (tol : ℝ) : Tensor4D N1 N2 Nv Nv :=
  fun x ↦ Real.sqrt (w (x 2)) * Real.sqrt (w (x 3)) *
    hosvdTrunc4D tol (fun y ↦ f₂ y / (Real.sqrt (w (y 2)) * Real.sqrt (w (y 3)))) x

theorem naiveWeightedHosvd2D2V_def {N1 N2 Nv : ℕ} (w : Fin Nv → ℝ)
    (f₂ : Tensor4D N1 N2 Nv Nv) (tol : ℝ) :
    naiveWeightedHosvd2D2V w f₂ tol = fun x ↦ Real.sqrt (w (x 2)) * Real.sqrt (w (x 3)) *
      hosvdTrunc4D tol (fun y ↦ f₂ y / (Real.sqrt (w (y 2)) * Real.sqrt (w (y 3)))) x := rfl

@[simp, grind =] theorem naiveWeightedHosvd2D2V_one {N1 N2 Nv : ℕ}
    (f₂ : Tensor4D N1 N2 Nv Nv) (tol : ℝ) :
    naiveWeightedHosvd2D2V (fun _ ↦ 1) f₂ tol = hosvdTrunc4D tol f₂ := by
  ext x; simp [naiveWeightedHosvd2D2V_def]

/-- Post-projected conservative remainder truncation
`\widetilde{T_ε}(f₂) = (I - \tilde{P})(\sqrt{w} ⋆ T_ε(w⁻¹/² ⋆ f₂))`
(`\label{eq: widetilde_T}`). -/
noncomputable def postProjTrunc2D2V {N1 N2 Nv : ℕ} (hv : ℝ) (w v : Fin Nv → ℝ)
    (f₂ : Tensor4D N1 N2 Nv Nv) (tol : ℝ) : Tensor4D N1 N2 Nv Nv :=
  let g := naiveWeightedHosvd2D2V w f₂ tol
  g - htLiftProj2D2V hv w v g

theorem postProjTrunc2D2V_def {N1 N2 Nv : ℕ} (hv : ℝ) (w v : Fin Nv → ℝ)
    (f₂ : Tensor4D N1 N2 Nv Nv) (tol : ℝ) :
    postProjTrunc2D2V hv w v f₂ tol =
      naiveWeightedHosvd2D2V w f₂ tol - htLiftProj2D2V hv w v (naiveWeightedHosvd2D2V w f₂ tol) :=
  rfl

/-- Conservative 2D2V HT truncation `T_c(f) = \tilde{P}(f) + \widetilde{T_ε}(f - \tilde{P}(f))`
(`\label{eq: Tc2d2v}`). -/
noncomputable def consTrunc2D2V {N1 N2 Nv : ℕ} (hv : ℝ) (w v : Fin Nv → ℝ)
    (f : Tensor4D N1 N2 Nv Nv) (tol : ℝ) : Tensor4D N1 N2 Nv Nv :=
  let f₁ := htLiftProj2D2V hv w v f
  f₁ + postProjTrunc2D2V hv w v (f - f₁) tol

theorem consTrunc2D2V_def {N1 N2 Nv : ℕ} (hv : ℝ) (w v : Fin Nv → ℝ)
    (f : Tensor4D N1 N2 Nv Nv) (tol : ℝ) :
    consTrunc2D2V hv w v f tol =
      htLiftProj2D2V hv w v f + postProjTrunc2D2V hv w v (f - htLiftProj2D2V hv w v f) tol := rfl

/-- Exact Algorithm 2 (`\label{alg: low_rank2d}`) conservative truncation on `HTTensor4D`:
Step 1 forms `f₁ = (htF1 H hv w v).eval` (exact conservation holds without the practical
`10⁻¹⁵` node-`(1,2)` truncation noted in Remark 4.4 / Step 1; note Step 1 prints `U_1^{(3)}`
twice for `U_1^{(3)}` and `U_1^{(4)}`); Steps 2(a)–(c) rescale `f₂ = f - f₁`, apply HOSVD and
`\sqrt{w}`, and project via `I - \tilde{P}`; Step 3 returns `f₁ + \widetilde{T_ε}(f₂)`. -/
noncomputable def alg2ConsTrunc {N1 N2 Nv r1 r2 r3 r4 r12 r34 : ℕ}
    (H : HTTensor4D N1 N2 Nv Nv r1 r2 r3 r4 r12 r34) (hv : ℝ) (w v : Fin Nv → ℝ)
    (tol : ℝ) : Tensor4D N1 N2 Nv Nv :=
  let f₁ := (htF1 H hv w v).eval
  let f₂ := H.eval - f₁
  let f₂Rescaled : Tensor4D N1 N2 Nv Nv :=
    fun x ↦ f₂ x / (Real.sqrt (w (x 2)) * Real.sqrt (w (x 3)))
  let g : Tensor4D N1 N2 Nv Nv :=
    fun x ↦ Real.sqrt (w (x 2)) * Real.sqrt (w (x 3)) * hosvdTrunc4D tol f₂Rescaled x
  let f₂Trunc := g - htLiftProj2D2V hv w v g
  f₁ + f₂Trunc

theorem alg2ConsTrunc_def {N1 N2 Nv r1 r2 r3 r4 r12 r34 : ℕ}
    (H : HTTensor4D N1 N2 Nv Nv r1 r2 r3 r4 r12 r34) (hv : ℝ) (w v : Fin Nv → ℝ)
    (tol : ℝ) :
    alg2ConsTrunc H hv w v tol =
      (htF1 H hv w v).eval +
        postProjTrunc2D2V hv w v (H.eval - (htF1 H hv w v).eval) tol := rfl

/-- Exact equivalence between `alg2ConsTrunc` and `consTrunc2D2V` on `H.eval` whenever weights
never vanish. -/
theorem alg2ConsTrunc_eq_consTrunc2D2V {N1 N2 Nv r1 r2 r3 r4 r12 r34 : ℕ}
    (H : HTTensor4D N1 N2 Nv Nv r1 r2 r3 r4 r12 r34) (hv : ℝ) {w : Fin Nv → ℝ}
    (hw : ∀ j, w j ≠ 0) (v : Fin Nv → ℝ) (tol : ℝ) :
    alg2ConsTrunc H hv w v tol = consTrunc2D2V hv w v H.eval tol := by
  rw [alg2ConsTrunc_def, consTrunc2D2V_def, htF1_eval_eq_htLiftProj2D2V H hv hw v]

end TruncDefs

section Conservation2D2V

variable {N1 N2 Nv r1 r2 r3 r4 r12 r34 : ℕ}

/-- Zero macroscopic moments `(ρ, J₁, J₂, κ)` of `postProjTrunc2D2V` (Proposition 4.2, Section 4.2,
`\label{eq: widetilde_T}`). -/
theorem postProjTrunc2D2V_moments_eq_zero {hv : ℝ} {w v : Fin Nv → ℝ} (hhv : 0 < hv)
    (hw : ∀ j, 0 < w j) (hsum : 0 < ∑ j : Fin Nv, w j * (v j) ^ 2)
    (hv3 : 0 < discWeightedInner hv w (discV3 hv w v) (discV3 hv w v))
    (h1v : discWeightedInner hv w 1 v = 0) (hv2v : discWeightedInner hv w (v ^ 2) v = 0)
    (f₂ : Tensor4D N1 N2 Nv Nv) (tol : ℝ) :
    discRho2D hv hv (postProjTrunc2D2V hv w v f₂ tol) = 0 ∧
    discJ1_2D hv hv v (postProjTrunc2D2V hv w v f₂ tol) = 0 ∧
    discJ2_2D hv hv v (postProjTrunc2D2V hv w v f₂ tol) = 0 ∧
    discKappa2D hv hv v v (postProjTrunc2D2V hv w v f₂ tol) = 0 := by
  obtain ⟨hr, hj1, hj2, hk⟩ :=
    htLiftProj2D2V_moments_eq hhv hw hsum hv3 h1v hv2v (naiveWeightedHosvd2D2V w f₂ tol)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [postProjTrunc2D2V_def, discRho2D_sub, hr, sub_self]
  · rw [postProjTrunc2D2V_def, discJ1_2D_sub, hj1, sub_self]
  · rw [postProjTrunc2D2V_def, discJ2_2D_sub, hj2, sub_self]
  · rw [postProjTrunc2D2V_def, discKappa2D_sub, hk, sub_self]

/-- Moment conservation of `consTrunc2D2V` (Proposition 4.2, Section 4.2, `\label{eq: Tc2d2v}`). -/
theorem consTrunc2D2V_moments_eq {hv : ℝ} {w v : Fin Nv → ℝ} (hhv : 0 < hv)
    (hw : ∀ j, 0 < w j) (hsum : 0 < ∑ j : Fin Nv, w j * (v j) ^ 2)
    (hv3 : 0 < discWeightedInner hv w (discV3 hv w v) (discV3 hv w v))
    (h1v : discWeightedInner hv w 1 v = 0) (hv2v : discWeightedInner hv w (v ^ 2) v = 0)
    (f : Tensor4D N1 N2 Nv Nv) (tol : ℝ) :
    discRho2D hv hv (consTrunc2D2V hv w v f tol) = discRho2D hv hv f ∧
    discJ1_2D hv hv v (consTrunc2D2V hv w v f tol) = discJ1_2D hv hv v f ∧
    discJ2_2D hv hv v (consTrunc2D2V hv w v f tol) = discJ2_2D hv hv v f ∧
    discKappa2D hv hv v v (consTrunc2D2V hv w v f tol) = discKappa2D hv hv v v f := by
  obtain ⟨hr1, hj11, hj21, hk1⟩ := htLiftProj2D2V_moments_eq hhv hw hsum hv3 h1v hv2v f
  obtain ⟨hr2, hj12, hj22, hk2⟩ := postProjTrunc2D2V_moments_eq_zero hhv hw hsum hv3 h1v hv2v
    (f - htLiftProj2D2V hv w v f) tol
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [consTrunc2D2V_def, discRho2D_add, hr1, hr2, add_zero]
  · rw [consTrunc2D2V_def, discJ1_2D_add, hj11, hj12, add_zero]
  · rw [consTrunc2D2V_def, discJ2_2D_add, hj21, hj22, add_zero]
  · rw [consTrunc2D2V_def, discKappa2D_add, hk1, hk2, add_zero]

/-- **Proposition 4.2 (Conservative 2D2V Truncation, Section 4.2, `\label{eq: widetilde_T}`,
`\label{eq: Tc2d2v}`, `\label{alg: low_rank2d}`)**: Under the Source Note 4 symmetry and positivity
hypotheses, `postProjTrunc2D2V` has zero `(discRho2D, discJ1_2D, discJ2_2D, discKappa2D)`, and
both `consTrunc2D2V` and `alg2ConsTrunc` preserve `(discRho2D, discJ1_2D, discJ2_2D, discKappa2D)`
identically. -/
theorem prop_2d2v_cons (H : HTTensor4D N1 N2 Nv Nv r1 r2 r3 r4 r12 r34) {hv : ℝ}
    {w v : Fin Nv → ℝ} (hhv : 0 < hv) (hw : ∀ j, 0 < w j)
    (hsum : 0 < ∑ j : Fin Nv, w j * (v j) ^ 2)
    (hv3 : 0 < discWeightedInner hv w (discV3 hv w v) (discV3 hv w v))
    (h1v : discWeightedInner hv w 1 v = 0) (hv2v : discWeightedInner hv w (v ^ 2) v = 0)
    (f f₂ : Tensor4D N1 N2 Nv Nv) (tol : ℝ) :
    discRho2D hv hv (postProjTrunc2D2V hv w v f₂ tol) = 0 ∧
    discJ1_2D hv hv v (postProjTrunc2D2V hv w v f₂ tol) = 0 ∧
    discJ2_2D hv hv v (postProjTrunc2D2V hv w v f₂ tol) = 0 ∧
    discKappa2D hv hv v v (postProjTrunc2D2V hv w v f₂ tol) = 0 ∧
    discRho2D hv hv (consTrunc2D2V hv w v f tol) = discRho2D hv hv f ∧
    discJ1_2D hv hv v (consTrunc2D2V hv w v f tol) = discJ1_2D hv hv v f ∧
    discJ2_2D hv hv v (consTrunc2D2V hv w v f tol) = discJ2_2D hv hv v f ∧
    discKappa2D hv hv v v (consTrunc2D2V hv w v f tol) = discKappa2D hv hv v v f ∧
    discRho2D hv hv (alg2ConsTrunc H hv w v tol) = discRho2D hv hv H.eval ∧
    discJ1_2D hv hv v (alg2ConsTrunc H hv w v tol) = discJ1_2D hv hv v H.eval ∧
    discJ2_2D hv hv v (alg2ConsTrunc H hv w v tol) = discJ2_2D hv hv v H.eval ∧
    discKappa2D hv hv v v (alg2ConsTrunc H hv w v tol) = discKappa2D hv hv v v H.eval := by
  obtain ⟨h0, h1, h2, h3⟩ := postProjTrunc2D2V_moments_eq_zero hhv hw hsum hv3 h1v hv2v f₂ tol
  obtain ⟨c0, c1, c2, c3⟩ := consTrunc2D2V_moments_eq hhv hw hsum hv3 h1v hv2v f tol
  obtain ⟨a0, a1, a2, a3⟩ := consTrunc2D2V_moments_eq hhv hw hsum hv3 h1v hv2v H.eval tol
  rw [alg2ConsTrunc_eq_consTrunc2D2V H hv (fun j ↦ (hw j).ne') v tol]
  exact ⟨h0, h1, h2, h3, c0, c1, c2, c3, a0, a1, a2, a3⟩

end Conservation2D2V

end HOSVDAndConsTrunc

end Papers.arxiv_2201_10397
