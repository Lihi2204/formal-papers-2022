module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting-Chun Lin, Isaac H. Kim, Min-Hsiu
   Hsieh, "A new operator extension of strong subadditivity of quantum entropy",
   arXiv:2211.13372 (v3), https://arxiv.org/abs/2211.13372, DOI:
   https://doi.org/10.1007/s11005-023-01688-6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_13372.Basic

import PaperLib.Analysis.Matrix.LiebConcavity
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Papers.arxiv_2211_13372.KeyLemma
import TauCeti.Analysis.Matrix.Entropy
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Kronecker
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Operator Extensions of Weak Monotonicity, Rényi Generalization, and Two-Qubit Witnesses

This module formalizes Theorems 1 and 2, the single-state operator extension of weak monotonicity,
scalar weak monotonicity for general density matrices, and concrete two-qubit witnesses of Lin,
Kim, and Hsieh (*Lett. Math. Phys.* 113, 68 (2023), `arXiv:2211.13372v3`, Sections 1–2):

1. `operator_weak_monotonicity_two_state`: Theorem 1 (`\label{thm:main}`, Eq. (3)), proving
   $\log \rho_{AB} - \log \rho_A + \log \sigma_{BC} - \log \sigma_C \leq 0$ for independent
   strictly positive definite density matrices $\rho_{AB}$ and $\sigma_{BC}$.
2. `operator_weak_monotonicity`: single-state operator extension of weak monotonicity (Eq. (2)).
3. `weak_monotonicity_of_isStrictDensityMatrix` and `weak_monotonicity`: scalar weak monotonicity
   (Eq. (1)) proved for strictly positive definite states by trace expectation and extended to all
   tripartite density matrices by depolarizing regularization (see `StrongSubadditivity` for the
   purification equivalence with Lieb–Ruskai strong subadditivity and `OperatorExtensionSSA` for
   Corollary 1).
4. `renyi_operator_weak_monotonicity`: Theorem 2, the Rényi operator inequality
   $\rho_A^{-\alpha} \otimes \sigma_{BC}^\alpha \leq \rho_{AB}^{-\alpha} \otimes \sigma_C^\alpha$
   for $\alpha \in [0, 1]$.
5. `eprVector`, `eprPair`, `eprPair_vonNeumannEntropy_sub_partialTraceLeft_neg`, and
   `not_cfc_log_sub_partialTraceRight_nonpos_fin_two`: concrete two-qubit witnesses for negative
   conditional von Neumann entropy and positive eigenvalues of $\log \rho_{AB} - \log \rho_A$.

## Main declarations

- `Papers.arxiv_2211_13372.operator_weak_monotonicity_two_state`: two-state operator weak
  monotonicity.
- `Papers.arxiv_2211_13372.operator_weak_monotonicity`: single-state tripartite operator weak
  monotonicity.
- `Papers.arxiv_2211_13372.weak_monotonicity_of_isStrictDensityMatrix`,
  `Papers.arxiv_2211_13372.weak_monotonicity`: scalar weak monotonicity of von Neumann entropy.
- `Papers.arxiv_2211_13372.renyi_operator_weak_monotonicity`: Rényi operator extension of weak
  monotonicity for $\alpha \in [0, 1]$.
- `Papers.arxiv_2211_13372.eprVector`, `Papers.arxiv_2211_13372.eprPair`,
  `Papers.arxiv_2211_13372.isDensityMatrix_eprPair`,
  `Papers.arxiv_2211_13372.eprPair_vonNeumannEntropy_sub_partialTraceLeft_neg`,
  `Papers.arxiv_2211_13372.not_cfc_log_sub_partialTraceRight_nonpos_fin_two`: concrete two-qubit
  EPR and positive-eigenvalue witnesses.

## Source correspondence

- `main_arxiv3.tex` (`arXiv:2211.13372v3`, `\label{sec:introduction}`
  and `\label{sec:operator_inequality}`, lines 47–65, 249–259, 284–291):
  - Two-qubit EPR pair example $S(\rho_{AB}) - S(\rho_B) < 0$ (lines 47–48):
    `eprVector`, `eprPair`, `isDensityMatrix_eprPair`, `partialTraceLeft_eprPair`,
    `partialTraceRight_eprPair`, `vonNeumannEntropy_eprPair`,
    `eprPair_vonNeumannEntropy_sub_partialTraceLeft_neg`.
  - Scalar weak monotonicity (`\label{eq:weak_mono}`, Eq. (1), lines 50–51, 58, 258):
    `weak_monotonicity_of_isStrictDensityMatrix` and `weak_monotonicity`.
  - Single-state operator weak monotonicity (`\label{eq:wm_operator1}`, Eq. (2), lines 56, 258):
    `operator_weak_monotonicity`.
  - Two-state operator weak monotonicity (`\label{eq:wm_operator2}`, Eq. (3), line 60, and
    Theorem 1, lines 250–256): `operator_weak_monotonicity_two_state`.
  - Positive eigenvalues of $\log \rho_{AB} - \log \rho_A \otimes I_B$ (lines 64–65):
    `not_cfc_log_sub_partialTraceRight_nonpos_fin_two`.
  - Theorem 2 (Rényi generalization, lines 285–291): `renyi_operator_weak_monotonicity`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_13372

open Filter Matrix Topology
open scoped ComplexOrder Kronecker MatrixOrder

/-! ### Functional Calculus and Trace Helpers -/

section Helpers

private lemma re_trace_mul_nonneg {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    {A B : Matrix m m 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ RCLike.re (A * B).trace := by
  classical
  have hsqrt_herm : (CFC.sqrt A).IsHermitian :=
    isHermitian_iff_isSelfAdjoint.mpr (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A))
  have hconj : (CFC.sqrt A * B * CFC.sqrt A).PosSemidef := by
    simpa [hsqrt_herm.eq] using hB.conjTranspose_mul_mul_same (CFC.sqrt A)
  have htr : (CFC.sqrt A * B * CFC.sqrt A).trace = (A * B).trace := by
    rw [hA.trace_sqrt_mul_mul_sqrt B, Matrix.trace_mul_comm B A]
  have hnn : 0 ≤ (CFC.sqrt A * B * CFC.sqrt A).trace := hconj.trace_nonneg
  rw [← htr]
  exact (RCLike.nonneg_iff.mp hnn).1

private lemma continuousOn_vonNeumannEntropy {𝕜 m : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] :
    ContinuousOn (Matrix.vonNeumannEntropy : Matrix m m 𝕜 → ℝ) {M | M.IsHermitian} := by
  have htr : Continuous (fun M : Matrix m m 𝕜 ↦ RCLike.re M.trace) :=
    RCLike.continuous_re.comp (continuous_id.matrix_trace)
  have hcfc : ContinuousOn (cfc Real.negMulLog : Matrix m m 𝕜 → Matrix m m 𝕜)
      {M | M.IsHermitian} :=
    TauCeti.continuousOn_matrix_cfc Real.continuous_negMulLog
  exact (htr.comp_continuousOn hcfc).congr fun M _ ↦ Matrix.vonNeumannEntropy_def M

private def toComplexStarAlgHom (𝕜 : Type*) [RCLike 𝕜] : 𝕜 →⋆ₐ[ℝ] ℂ where
  toFun x := (RCLike.re x : ℂ) + (RCLike.im x : ℂ) * Complex.I
  map_one' := by simp
  map_mul' x y := by
    simp only [RCLike.mul_re, Complex.ofReal_sub, Complex.ofReal_mul, RCLike.mul_im,
      Complex.ofReal_add]
    ring_nf
    rw [Complex.I_sq]
    ring
  map_zero' := by simp
  map_add' x y := by simp only [map_add, Complex.ofReal_add]; ring
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, RCLike.real_smul_eq_coe_mul, mul_one]
    simp
  map_star' x := by
    rw [← starRingEnd_apply, RCLike.conj_re, RCLike.conj_im, ← starRingEnd_apply]
    simp only [Complex.ofReal_neg, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring

private lemma toComplexStarAlgHom_injective (𝕜 : Type*) [RCLike 𝕜] :
    Function.Injective (toComplexStarAlgHom 𝕜) := by
  intro x y hxy
  have hsub : toComplexStarAlgHom 𝕜 (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have hnorm : ‖x - y‖ = 0 := by
    rw [← RCLike.norm_to_complex (x - y)]
    simpa [toComplexStarAlgHom] using congrArg norm hsub
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

private def matrixToComplexStarAlgHom (𝕜 m : Type*) [RCLike 𝕜] [Fintype m] [DecidableEq m] :
    Matrix m m 𝕜 →⋆ₐ[ℝ] Matrix m m ℂ where
  toFun M := M.map (toComplexStarAlgHom 𝕜)
  map_one' := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  map_mul' M N := by
    ext i j
    simp [Matrix.mul_apply]
  map_zero' := by ext i j; simp
  map_add' M N := by ext i j; simp
  commutes' r := by
    ext i j
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    by_cases h : i = j
    · subst h
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq]
      rw [RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul, mul_one, mul_one]
      change (RCLike.re (r : 𝕜) : ℂ) + (RCLike.im (r : 𝕜) : ℂ) * Complex.I = (r : ℂ)
      simp
    · simp [h]
  map_star' M := by
    ext i j
    simp only [Matrix.star_eq_conjTranspose, Matrix.map_apply, Matrix.conjTranspose_apply,
      ← starRingEnd_apply]
    exact map_star (toComplexStarAlgHom 𝕜) (M j i)

private lemma continuous_matrixToComplexStarAlgHom (𝕜 m : Type*) [RCLike 𝕜]
    [Fintype m] [DecidableEq m] : Continuous (matrixToComplexStarAlgHom 𝕜 m) := by
  have hc : Continuous (toComplexStarAlgHom 𝕜) := by
    change Continuous (fun x : 𝕜 ↦ (RCLike.re x : ℂ) + (RCLike.im x : ℂ) * Complex.I)
    fun_prop
  change Continuous (fun M : Matrix m m 𝕜 ↦ M.map (toComplexStarAlgHom 𝕜))
  exact continuous_pi fun i ↦ continuous_pi fun j ↦
    hc.comp ((continuous_apply j).comp (continuous_apply i))

private lemma posSemidef_iff_matrixToComplex (𝕜 m : Type*) [RCLike 𝕜]
    [Fintype m] [DecidableEq m] {M : Matrix m m 𝕜} :
    M.PosSemidef ↔ (matrixToComplexStarAlgHom 𝕜 m M).PosSemidef := by
  constructor
  · intro hM
    have hsqrt_sa : IsSelfAdjoint (CFC.sqrt M) := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg M)
    have hsqrt_herm : (CFC.sqrt M).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr hsqrt_sa
    have hfac : M = (CFC.sqrt M)ᴴ * CFC.sqrt M := by
      rw [hsqrt_herm.eq, CFC.sqrt_mul_sqrt_self M hM.nonneg]
    have hmap : matrixToComplexStarAlgHom 𝕜 m M =
        (matrixToComplexStarAlgHom 𝕜 m (CFC.sqrt M))ᴴ *
          matrixToComplexStarAlgHom 𝕜 m (CFC.sqrt M) := by
      calc matrixToComplexStarAlgHom 𝕜 m M
          = matrixToComplexStarAlgHom 𝕜 m ((CFC.sqrt M)ᴴ * CFC.sqrt M) :=
              congrArg (matrixToComplexStarAlgHom 𝕜 m) hfac
        _ = (matrixToComplexStarAlgHom 𝕜 m (CFC.sqrt M))ᴴ *
              matrixToComplexStarAlgHom 𝕜 m (CFC.sqrt M) := by
              rw [map_mul, ← Matrix.star_eq_conjTranspose, map_star,
                Matrix.star_eq_conjTranspose]
    rw [hmap]
    exact posSemidef_conjTranspose_mul_self _
  · intro hC
    have hM_herm : M.IsHermitian := by
      have hstar : matrixToComplexStarAlgHom 𝕜 m Mᴴ = matrixToComplexStarAlgHom 𝕜 m M := by
        rw [← Matrix.star_eq_conjTranspose, map_star, Matrix.star_eq_conjTranspose,
          hC.isHermitian.eq]
      ext i j
      exact toComplexStarAlgHom_injective 𝕜 (congr_fun₂ hstar i j)
    refine PosSemidef.of_dotProduct_mulVec_nonneg hM_herm fun v ↦ ?_
    let w : m → ℂ := fun i ↦ toComplexStarAlgHom 𝕜 (v i)
    have hdot : toComplexStarAlgHom 𝕜 (star v ⬝ᵥ M *ᵥ v) =
        star w ⬝ᵥ matrixToComplexStarAlgHom 𝕜 m M *ᵥ w := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, map_sum, map_mul, map_star, w]
      rfl
    have hw : 0 ≤ star w ⬝ᵥ matrixToComplexStarAlgHom 𝕜 m M *ᵥ w :=
      hC.dotProduct_mulVec_nonneg w
    rw [← hdot] at hw
    exact RCLike.to_complex_nonneg_iff.mp hw

private lemma matrix_rpow_le_rpow {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {A B : Matrix m m 𝕜} (hA : 0 ≤ A) (hab : A ≤ B) :
    A ^ α ≤ B ^ α := by
  have hB : 0 ≤ B := hA.trans hab
  have hA_psd : A.PosSemidef := by simpa [Matrix.le_iff] using hA
  have hB_psd : B.PosSemidef := by simpa [Matrix.le_iff] using hB
  let φ := matrixToComplexStarAlgHom 𝕜 m
  have hmap_rpow : ∀ {M : Matrix m m 𝕜}, M.PosSemidef → φ (M ^ α) = (φ M) ^ α := by
    intro M hM
    have hM_sa : IsSelfAdjoint M := isHermitian_iff_isSelfAdjoint.mp hM.isHermitian
    have hφM_psd : (φ M).PosSemidef := (posSemidef_iff_matrixToComplex 𝕜 m).mp hM
    rw [CFC.rpow_eq_cfc_real hM.nonneg, CFC.rpow_eq_cfc_real hφM_psd.nonneg]
    exact StarAlgHom.map_cfc φ (fun x : ℝ ↦ x ^ α) M
      (M.finite_real_spectrum.continuousOn _) (continuous_matrixToComplexStarAlgHom 𝕜 m)
      hM_sa (hM_sa.map φ)
  have hab_C : φ A ≤ φ B := by
    rw [Matrix.le_iff, ← map_sub]
    exact (posSemidef_iff_matrixToComplex 𝕜 m).mp (Matrix.le_iff.mp hab)
  have hrpow_C : (φ A) ^ α ≤ (φ B) ^ α := by
    open scoped Matrix.Norms.L2Operator in
    exact CFC.rpow_le_rpow hα hab_C
  rw [← hmap_rpow hA_psd, ← hmap_rpow hB_psd, Matrix.le_iff, ← map_sub] at hrpow_C
  exact Matrix.le_iff.mpr ((posSemidef_iff_matrixToComplex 𝕜 m).mpr hrpow_C)

private lemma isStrictDensityMatrix_convex_inv_card {𝕜 m : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Nonempty m]
    {P : Matrix m m 𝕜} (hP : P.IsDensityMatrix) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    IsStrictDensityMatrix ((1 - ε) • P + ε • ((Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m 𝕜))) := by
  have hu : IsStrictDensityMatrix ((Fintype.card m : ℝ)⁻¹ • (1 : Matrix m m 𝕜)) :=
    isStrictDensityMatrix_inv_card_smul_one
  refine isStrictDensityMatrix_iff.mpr ⟨?_, ?_⟩
  · rw [add_comm]
    exact (hu.posDef.smul hε.1).add_posSemidef (hP.posSemidef.smul (sub_nonneg.mpr hε.2.le))
  · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hP.trace, hu.trace,
      RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul, mul_one, mul_one,
      ← RCLike.ofReal_add]
    norm_num

end Helpers

/-! ### Theorem 1, Operator Weak Monotonicity, Scalar Weak Monotonicity, and Theorem 2 -/

section MainTheorems

variable {𝕜 A B C : Type*} [RCLike 𝕜]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

/-- Two-state operator extension of weak monotonicity: for any two independent strictly positive
definite density matrices `ρ : Matrix (A × B) (A × B) 𝕜` and `σ : Matrix (B × C) (B × C) 𝕜` over an
`RCLike` scalar field `𝕜`,
$$\log \rho_{AB} - \log \rho_A + \log \sigma_{BC} - \log \sigma_C \leq 0$$
in the Loewner order on `(A × B) × C`. -/
theorem operator_weak_monotonicity_two_state
    {ρ : Matrix (A × B) (A × B) 𝕜} (hρ : IsStrictDensityMatrix ρ)
    {σ : Matrix (B × C) (B × C) 𝕜} (hσ : IsStrictDensityMatrix σ) :
    (cfc Real.log ρ ⊗ₖ (1 : Matrix C C 𝕜)) -
        kronAssocLeft (cfc Real.log (Matrix.partialTraceRight ρ)) (1 : Matrix (B × C) (B × C) 𝕜) +
        kronAssocLeft (1 : Matrix A A 𝕜) (cfc Real.log σ) -
        ((1 : Matrix (A × B) (A × B) 𝕜) ⊗ₖ cfc Real.log (Matrix.partialTraceLeft σ)) ≤ 0 := by
  have hρA : (Matrix.partialTraceRight ρ).PosDef := hρ.partialTraceRight.posDef
  have hσC : (Matrix.partialTraceLeft σ).PosDef := hσ.partialTraceLeft.posDef
  have hkey := key_marginal_inequality hρ hσ
  have hlog := Matrix.cfc_log_le_cfc_log_of_le (posDef_kronAssocLeft hρA.inv hσ.posDef) hkey
  have hneg_kron : (-cfc Real.log ρ) ⊗ₖ (1 : Matrix C C 𝕜) =
      -(cfc Real.log ρ ⊗ₖ (1 : Matrix C C 𝕜)) := by ext p q; simp
  rw [posDef_cfc_log_kronAssocLeft hρA.inv hσ.posDef, posDef_cfc_log_inv hρA,
    kronAssocLeft_neg_left, PosDef.cfc_log_kronecker hρ.posDef.inv hσC,
    posDef_cfc_log_inv hρ.posDef, hneg_kron] at hlog
  rw [Matrix.le_iff] at hlog ⊢
  have heq :
      (0 : Matrix ((A × B) × C) ((A × B) × C) 𝕜) -
          ((cfc Real.log ρ ⊗ₖ (1 : Matrix C C 𝕜)) -
            kronAssocLeft (cfc Real.log (Matrix.partialTraceRight ρ))
              (1 : Matrix (B × C) (B × C) 𝕜) +
            kronAssocLeft (1 : Matrix A A 𝕜) (cfc Real.log σ) -
            ((1 : Matrix (A × B) (A × B) 𝕜) ⊗ₖ cfc Real.log (Matrix.partialTraceLeft σ))) =
        (-(cfc Real.log ρ ⊗ₖ (1 : Matrix C C 𝕜)) +
          ((1 : Matrix (A × B) (A × B) 𝕜) ⊗ₖ cfc Real.log (Matrix.partialTraceLeft σ))) -
        (-kronAssocLeft (cfc Real.log (Matrix.partialTraceRight ρ))
            (1 : Matrix (B × C) (B × C) 𝕜) +
          kronAssocLeft (1 : Matrix A A 𝕜) (cfc Real.log σ)) := by abel
  rwa [heq]

/-- Single-state operator extension of weak monotonicity: for any strictly positive definite
tripartite density matrix `ρ : Matrix ((A × B) × C) ((A × B) × C) 𝕜` over an `RCLike` scalar field
`𝕜`,
$$\log \rho_{AB} - \log \rho_A + \log \rho_{BC} - \log \rho_C \leq 0.$$ -/
theorem operator_weak_monotonicity
    {ρ : Matrix ((A × B) × C) ((A × B) × C) 𝕜} (hρ : IsStrictDensityMatrix ρ) :
    (cfc Real.log (marginalAB ρ) ⊗ₖ (1 : Matrix C C 𝕜)) -
        kronAssocLeft (cfc Real.log (marginalA ρ)) (1 : Matrix (B × C) (B × C) 𝕜) +
        kronAssocLeft (1 : Matrix A A 𝕜) (cfc Real.log (marginalBC ρ)) -
        ((1 : Matrix (A × B) (A × B) 𝕜) ⊗ₖ cfc Real.log (marginalC ρ)) ≤ 0 := by
  have h := operator_weak_monotonicity_two_state hρ.marginalAB hρ.marginalBC
  rwa [← marginalA_def ρ, ← marginalC_def ρ] at h

/-- Scalar weak monotonicity of von Neumann entropy for strictly positive definite tripartite
density matrices `ρ`, obtained by taking the trace expectation of `operator_weak_monotonicity`. -/
theorem weak_monotonicity_of_isStrictDensityMatrix
    {ρ : Matrix ((A × B) × C) ((A × B) × C) 𝕜} (hρ : IsStrictDensityMatrix ρ) :
    0 ≤ (marginalAB ρ).vonNeumannEntropy - (marginalA ρ).vonNeumannEntropy +
      (marginalBC ρ).vonNeumannEntropy - (marginalC ρ).vonNeumannEntropy := by
  have hop := Matrix.le_iff.mp (operator_weak_monotonicity hρ)
  have htr := re_trace_mul_nonneg hρ.posDef.posSemidef hop
  rw [zero_sub, Matrix.mul_neg, Matrix.trace_neg, map_neg] at htr
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add,
    map_sub, map_add, trace_mul_kronecker_one, trace_mul_kronAssocLeft_one,
    trace_mul_one_kronAssocLeft, trace_mul_one_kronecker] at htr
  have hAB :=
    hρ.marginalAB.isDensityMatrix.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log
  have hA := hρ.marginalA.isDensityMatrix.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log
  have hBC :=
    hρ.marginalBC.isDensityMatrix.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log
  have hC := hρ.marginalC.isDensityMatrix.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log
  linarith

/-- Rényi operator extension of weak monotonicity: for any strictly positive definite density
matrices `ρ : Matrix (A × B) (A × B) 𝕜` and `σ : Matrix (B × C) (B × C) 𝕜` over an `RCLike` scalar
field `𝕜`, and any exponent `α ∈ [0, 1]`,
$$\rho_A^{-\alpha} \otimes \sigma_{BC}^\alpha \leq \rho_{AB}^{-\alpha} \otimes \sigma_C^\alpha.$$ -/
theorem renyi_operator_weak_monotonicity
    {ρ : Matrix (A × B) (A × B) 𝕜} (hρ : IsStrictDensityMatrix ρ)
    {σ : Matrix (B × C) (B × C) 𝕜} (hσ : IsStrictDensityMatrix σ)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    kronAssocLeft ((Matrix.partialTraceRight ρ) ^ (-α)) (σ ^ α) ≤
      (ρ ^ (-α)) ⊗ₖ ((Matrix.partialTraceLeft σ) ^ α) := by
  have hρA : (Matrix.partialTraceRight ρ).PosDef := hρ.partialTraceRight.posDef
  have hσC : (Matrix.partialTraceLeft σ).PosDef := hσ.partialTraceLeft.posDef
  have hlhs_nn : 0 ≤ kronAssocLeft (Matrix.partialTraceRight ρ)⁻¹ σ :=
    (posDef_kronAssocLeft hρA.inv hσ.posDef).posSemidef.nonneg
  have hrpow := matrix_rpow_le_rpow hα hlhs_nn (key_marginal_inequality hρ hσ)
  rwa [posDef_rpow_kronAssocLeft hρA.inv hσ.posDef α, posDef_rpow_inv hρA α,
    posDef_rpow_kronecker hρ.posDef.inv hσC α, posDef_rpow_inv hρ.posDef α] at hrpow

end MainTheorems

/-! ### Weak Monotonicity for General Density Matrices -/

section WeakMonotonicity

private lemma continuous_marginalAB_local {𝕜 A B C : Type*} [RCLike 𝕜] [Fintype C] :
    Continuous (marginalAB : Matrix ((A × B) × C) ((A × B) × C) 𝕜 → Matrix (A × B) (A × B) 𝕜) := by
  refine continuous_pi fun p ↦ continuous_pi fun q ↦ ?_; simp only [marginalAB_apply]; fun_prop

private lemma continuous_marginalBC_local {𝕜 A B C : Type*} [RCLike 𝕜] [Fintype A] :
    Continuous (marginalBC : Matrix ((A × B) × C) ((A × B) × C) 𝕜 → Matrix (B × C) (B × C) 𝕜) := by
  refine continuous_pi fun p ↦ continuous_pi fun q ↦ ?_; simp only [marginalBC_apply]; fun_prop

private lemma continuous_marginalA_local {𝕜 A B C : Type*} [RCLike 𝕜] [Fintype B] [Fintype C] :
    Continuous (marginalA : Matrix ((A × B) × C) ((A × B) × C) 𝕜 → Matrix A A 𝕜) := by
  refine continuous_pi fun a ↦ continuous_pi fun a' ↦ ?_; simp only [marginalA_apply]; fun_prop

private lemma continuous_marginalC_local {𝕜 A B C : Type*} [RCLike 𝕜] [Fintype A] [Fintype B] :
    Continuous (marginalC : Matrix ((A × B) × C) ((A × B) × C) 𝕜 → Matrix C C 𝕜) := by
  refine continuous_pi fun c ↦ continuous_pi fun c' ↦ ?_; simp only [marginalC_apply]; fun_prop

private lemma tendsto_vonNeumannEntropy_of_tendsto {𝕜 m : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] {f : ℝ → Matrix m m 𝕜} {M₀ : Matrix m m 𝕜}
    (hf : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 M₀)) (hM₀ : M₀.IsHermitian)
    (hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (f ε).IsHermitian) :
    Tendsto (fun ε ↦ (f ε).vonNeumannEntropy) (𝓝[>] (0 : ℝ)) (𝓝 M₀.vonNeumannEntropy) := by
  have hwithin : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝[{M | M.IsHermitian}] M₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within f hf hev
  exact (continuousOn_vonNeumannEntropy.continuousWithinAt hM₀).tendsto.comp hwithin

variable {𝕜 A B C : Type*} [RCLike 𝕜]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

/-- Weak monotonicity of von Neumann entropy: for every tripartite density matrix
`ρ : Matrix ((A × B) × C) ((A × B) × C) 𝕜` over an `RCLike` scalar field `𝕜`,
$$S(\rho_{AB}) - S(\rho_A) + S(\rho_{BC}) - S(\rho_C) \geq 0.$$ -/
theorem weak_monotonicity
    {ρ : Matrix ((A × B) × C) ((A × B) × C) 𝕜} (hρ : ρ.IsDensityMatrix) :
    0 ≤ (marginalAB ρ).vonNeumannEntropy - (marginalA ρ).vonNeumannEntropy +
      (marginalBC ρ).vonNeumannEntropy - (marginalC ρ).vonNeumannEntropy := by
  have : Nonempty ((A × B) × C) := hρ.nonempty
  let ρ_reg : ℝ → Matrix ((A × B) × C) ((A × B) × C) 𝕜 :=
    fun ε ↦ (1 - ε) • ρ + ε • ((Fintype.card ((A × B) × C) : ℝ)⁻¹ • 1)
  have hreg_strict : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, IsStrictDensityMatrix (ρ_reg ε) :=
    fun _ hε ↦ isStrictDensityMatrix_convex_inv_card hρ hε
  have hcont_reg : Continuous ρ_reg := by dsimp only [ρ_reg]; fun_prop
  have htend_reg : Tendsto ρ_reg (𝓝[>] (0 : ℝ)) (𝓝 ρ) := by
    have h0 : ρ_reg 0 = ρ := by simp [ρ_reg]
    exact h0 ▸ (hcont_reg.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev_Ioo : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo (0 : ℝ) 1 :=
    eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun _ h ↦ h
  have htAB : Tendsto (fun ε ↦ (marginalAB (ρ_reg ε)).vonNeumannEntropy) (𝓝[>] (0 : ℝ))
      (𝓝 (marginalAB ρ).vonNeumannEntropy) :=
    tendsto_vonNeumannEntropy_of_tendsto (continuous_marginalAB_local.tendsto ρ |>.comp htend_reg)
      (isDensityMatrix_marginalAB hρ).isHermitian
      (hev_Ioo.mono fun ε hε ↦ (hreg_strict ε hε).marginalAB.isDensityMatrix.isHermitian)
  have htA : Tendsto (fun ε ↦ (marginalA (ρ_reg ε)).vonNeumannEntropy) (𝓝[>] (0 : ℝ))
      (𝓝 (marginalA ρ).vonNeumannEntropy) :=
    tendsto_vonNeumannEntropy_of_tendsto (continuous_marginalA_local.tendsto ρ |>.comp htend_reg)
      (isDensityMatrix_marginalA hρ).isHermitian
      (hev_Ioo.mono fun ε hε ↦ (hreg_strict ε hε).marginalA.isDensityMatrix.isHermitian)
  have htBC : Tendsto (fun ε ↦ (marginalBC (ρ_reg ε)).vonNeumannEntropy) (𝓝[>] (0 : ℝ))
      (𝓝 (marginalBC ρ).vonNeumannEntropy) :=
    tendsto_vonNeumannEntropy_of_tendsto (continuous_marginalBC_local.tendsto ρ |>.comp htend_reg)
      (isDensityMatrix_marginalBC hρ).isHermitian
      (hev_Ioo.mono fun ε hε ↦ (hreg_strict ε hε).marginalBC.isDensityMatrix.isHermitian)
  have htC : Tendsto (fun ε ↦ (marginalC (ρ_reg ε)).vonNeumannEntropy) (𝓝[>] (0 : ℝ))
      (𝓝 (marginalC ρ).vonNeumannEntropy) :=
    tendsto_vonNeumannEntropy_of_tendsto (continuous_marginalC_local.tendsto ρ |>.comp htend_reg)
      (isDensityMatrix_marginalC hρ).isHermitian
      (hev_Ioo.mono fun ε hε ↦ (hreg_strict ε hε).marginalC.isDensityMatrix.isHermitian)
  exact ge_of_tendsto (((htAB.sub htA).add htBC).sub htC)
    (hev_Ioo.mono fun ε hε ↦ weak_monotonicity_of_isStrictDensityMatrix (hreg_strict ε hε))

end WeakMonotonicity

/-! ### Concrete Two-Qubit Witnesses (`Fin 2`) -/

section Witnesses

private lemma cfc_log_affine_of_isHermitian {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {P : Matrix n n 𝕜} (hP : P.IsHermitian) (a b : ℝ) :
    cfc Real.log (a • P + b • (1 : Matrix n n 𝕜)) =
      cfc (fun t : ℝ ↦ Real.log (a * t + b)) P := by
  have hP_sa : IsSelfAdjoint P := isHermitian_iff_isSelfAdjoint.mp hP
  have haff : a • P + b • (1 : Matrix n n 𝕜) = cfc (fun t : ℝ ↦ a * t + b) P := by
    have hadd := cfc_add (f := fun t : ℝ ↦ a * t) (g := fun _ : ℝ ↦ b) P
      (P.finite_real_spectrum.continuousOn _) (P.finite_real_spectrum.continuousOn _)
    rw [cfc_const_mul a (fun t : ℝ ↦ t) P, cfc_id' ℝ P hP_sa, cfc_const b P,
      Algebra.algebraMap_eq_smul_one] at hadd
    exact hadd.symm
  rw [haff, ← cfc_comp (g := Real.log) (f := fun t : ℝ ↦ a * t + b) P
    (hg := (P.finite_real_spectrum.image _).continuousOn _)
    (hf := P.finite_real_spectrum.continuousOn _)]
  rfl

private lemma cpx_inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (2⁻¹ : ℂ) := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

/-- Normalized Bell / EPR state vector
$|\Phi^+\rangle = \frac{1}{\sqrt{2}}(|00\rangle + |11\rangle)$ on two qubits (`Fin 2 × Fin 2`). -/
def eprVector : Fin 2 × Fin 2 → ℂ :=
  fun p ↦ if p.1 = p.2 then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else 0

/-- Definitional expansion of `eprVector`. -/
theorem eprVector_def :
    eprVector = fun p : Fin 2 × Fin 2 ↦
      if p.1 = p.2 then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else 0 := by rfl

/-- Entrywise evaluation of `eprVector`. -/
@[simp]
theorem eprVector_apply (p : Fin 2 × Fin 2) :
    eprVector p = if p.1 = p.2 then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else 0 := by rfl

/-- Two-qubit EPR density matrix $|\Phi^+\rangle\langle\Phi^+|$ on `Fin 2 × Fin 2`. -/
def eprPair : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  vecMulVec eprVector (star eprVector)

/-- Definitional expansion of `eprPair`. -/
theorem eprPair_def : eprPair = vecMulVec eprVector (star eprVector) := by rfl

/-- `eprPair` is a two-qubit density matrix. -/
theorem isDensityMatrix_eprPair : eprPair.IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨posSemidef_vecMulVec_self_star eprVector, ?_⟩
  simp only [eprPair_def, Matrix.trace, Matrix.diag_apply, vecMulVec_apply, Pi.star_apply,
    eprVector_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue]
  simp [cpx_inv_sqrt_two_mul_self]
  norm_num

/-- Left single-qubit marginal of `eprPair` is the maximally mixed qubit state $\frac{1}{2} I_2$. -/
theorem partialTraceLeft_eprPair :
    eprPair.partialTraceLeft = (Fintype.card (Fin 2) : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eprPair_def, Matrix.partialTraceLeft_apply, vecMulVec_apply,
      RCLike.real_smul_eq_coe_mul, cpx_inv_sqrt_two_mul_self]

/-- Right single-qubit marginal of `eprPair` is also $\frac{1}{2} I_2$. -/
theorem partialTraceRight_eprPair :
    eprPair.partialTraceRight = (Fintype.card (Fin 2) : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eprPair_def, Matrix.partialTraceRight_apply, vecMulVec_apply,
      RCLike.real_smul_eq_coe_mul, cpx_inv_sqrt_two_mul_self]

/-- Global von Neumann entropy of the pure state `eprPair` vanishes: $S(\rho_{AB}) = 0$. -/
theorem vonNeumannEntropy_eprPair : eprPair.vonNeumannEntropy = 0 := by
  let W : Matrix (Fin 2 × Fin 2) (Fin 1) ℂ := Matrix.of fun p _ ↦ eprVector p
  have hW : Wᴴ * W = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [W, Matrix.mul_apply, Fintype.sum_prod_type, cpx_inv_sqrt_two_mul_self]
  have heq : W * (1 : Matrix (Fin 1) (Fin 1) ℂ) * Wᴴ = eprPair := by
    ext p q; simp [W, eprPair_def, Matrix.mul_apply, vecMulVec_apply]
  rw [← heq, Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hW,
    Matrix.vonNeumannEntropy_one]

/-- Negative conditional von Neumann entropy witness: for the two-qubit EPR pair,
$S(\rho_{AB}) - S(\rho_B) = -\log 2 < 0$. -/
theorem eprPair_vonNeumannEntropy_sub_partialTraceLeft_neg :
    eprPair.vonNeumannEntropy - eprPair.partialTraceLeft.vonNeumannEntropy = -Real.log 2 ∧
      eprPair.vonNeumannEntropy - eprPair.partialTraceLeft.vonNeumannEntropy < 0 := by
  rw [vonNeumannEntropy_eprPair, partialTraceLeft_eprPair,
    Matrix.vonNeumannEntropy_inv_card_smul_one, Fintype.card_fin, Nat.cast_ofNat, zero_sub]
  exact ⟨rfl, neg_lt_zero.mpr (Real.log_pos one_lt_two)⟩

/-- Positive-eigenvalue witness for $\log \rho_{AB} - \log \rho_A \otimes I_B$: there exists a
strictly positive definite two-qubit density matrix
$\rho \in \mathcal{S}(\mathbb{C}^2 \otimes \mathbb{C}^2)_{++}$ for which
$\log \rho_{AB} - \log \rho_A \otimes I_B$ is not negative semidefinite
(`¬ (cfc Real.log ρ - (cfc Real.log ρ.partialTraceRight ⊗ₖ 1) ≤ 0)`). -/
theorem not_cfc_log_sub_partialTraceRight_nonpos_fin_two :
    ∃ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      IsStrictDensityMatrix ρ ∧
      ¬ (cfc Real.log ρ - (cfc Real.log ρ.partialTraceRight ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ≤
          0) := by
  set U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    (Fintype.card (Fin 2 × Fin 2) : ℝ)⁻¹ • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
  set ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := (2 / 3 : ℝ) • eprPair + (1 / 3 : ℝ) • U
  have hρ : IsStrictDensityMatrix ρ := by
    have h := isStrictDensityMatrix_convex_inv_card isDensityMatrix_eprPair
      (ε := 1 / 3) ⟨by norm_num, by norm_num⟩
    have h23 : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
    simpa only [ρ, U, h23] using h
  refine ⟨ρ, hρ, fun hle ↦ ?_⟩
  let W : Matrix (Fin 2 × Fin 2) (Fin 1) ℂ := Matrix.of fun p _ ↦ eprVector p
  have hW_iso : Wᴴ * W = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [W, Matrix.mul_apply, Fintype.sum_prod_type, cpx_inv_sqrt_two_mul_self]
  have hWW : W * Wᴴ = eprPair := by
    ext p q; simp [W, eprPair_def, Matrix.mul_apply, vecMulVec_apply]
  have hρW : ρ * W = W * ((3 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    have hUW : U * W = (1 / 4 : ℝ) • W := by
      ext p j; simp [U, Fintype.card_prod, Fintype.card_fin, RCLike.real_smul_eq_coe_mul]
    have heprW : eprPair * W = W := by rw [← hWW, Matrix.mul_assoc, hW_iso, Matrix.mul_one]
    have hlin : ρ * W = (2 / 3 : ℝ) • (eprPair * W) + (1 / 3 : ℝ) • (U * W) := by
      ext p j
      simp only [ρ, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
        RCLike.real_smul_eq_coe_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [hlin, heprW, hUW]
    ext p j; fin_cases j; simp [Matrix.mul_apply, RCLike.real_smul_eq_coe_mul]; ring
  have h34_herm : (((3 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))).IsHermitian :=
    (PosDef.one.posSemidef.smul (by norm_num : (0 : ℝ) ≤ 3 / 4)).isHermitian
  have hlog_ρW : cfc Real.log ρ * W = Real.log (3 / 4) • W := by
    have hcfc := hρ.posDef.isHermitian.cfc_mul_eq_mul_cfc h34_herm hρW Real.log
    have h34_log : cfc Real.log ((3 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
        Real.log (3 / 4) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      simpa [cfc_const, Algebra.algebraMap_eq_smul_one] using
        cfc_log_affine_of_isHermitian (Matrix.isHermitian_zero (n := Fin 1) (α := ℂ)) 0 (3 / 4)
    rw [h34_log] at hcfc
    rw [hcfc]
    ext p j; fin_cases j; simp [Matrix.mul_apply, RCLike.real_smul_eq_coe_mul, mul_comm]
  have hρA : ρ.partialTraceRight = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hUA : U.partialTraceRight = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      simp only [U, Matrix.partialTraceRight_smul, Matrix.partialTraceRight_one,
        Fintype.card_prod, Fintype.card_fin]
      ext i j; by_cases h : i = j <;> simp [RCLike.real_smul_eq_coe_mul, h]; norm_num
    simp only [ρ, Matrix.partialTraceRight_add, Matrix.partialTraceRight_smul,
      partialTraceRight_eprPair, hUA, Fintype.card_fin]
    ext i j; by_cases h : i = j <;> simp [RCLike.real_smul_eq_coe_mul, h]; norm_num
  have hlog_ρA : cfc Real.log ρ.partialTraceRight ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      Real.log (1 / 2) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
    have h12_log : cfc Real.log ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        Real.log (1 / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      simpa [cfc_const, Algebra.algebraMap_eq_smul_one] using
        cfc_log_affine_of_isHermitian (Matrix.isHermitian_zero (n := Fin 2) (α := ℂ)) 0 (1 / 2)
    rw [hρA, h12_log]
    ext ⟨p1, p2⟩ ⟨q1, q2⟩
    by_cases h1 : p1 = q1 <;> by_cases h2 : p2 = q2 <;>
      simp [kroneckerMap_apply, RCLike.real_smul_eq_coe_mul, h1, h2]
  have hpsd := (Matrix.le_iff.mp hle).conjTranspose_mul_mul_same W
  have hval : Wᴴ * (0 - (cfc Real.log ρ -
        (cfc Real.log ρ.partialTraceRight ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)))) * W =
      (Real.log (1 / 2) - Real.log (3 / 4)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    have h12W : Real.log (1 / 2) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) * W =
        Real.log (1 / 2) • W := by ext p j; simp [RCLike.real_smul_eq_coe_mul]
    have hmul_smul : ∀ r : ℝ, Wᴴ * (r • W) = r • (Wᴴ * W) := fun r ↦ by
      ext i j; simp [Matrix.mul_apply, RCLike.real_smul_eq_coe_mul, Finset.mul_sum, mul_left_comm]
    rw [zero_sub, hlog_ρA, neg_sub, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc Wᴴ (cfc Real.log ρ) W, hlog_ρW,
      Matrix.mul_assoc Wᴴ (Real.log (1 / 2) • 1) W, h12W, hmul_smul, hmul_smul, hW_iso, sub_smul]
  rw [hval] at hpsd
  have hnn := (RCLike.nonneg_iff.mp hpsd.trace_nonneg).1
  simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_one,
    RCLike.real_smul_eq_coe_mul, mul_one, RCLike.ofReal_re] at hnn
  linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 3 / 4)]

end Witnesses

end Papers.arxiv_2211_13372
