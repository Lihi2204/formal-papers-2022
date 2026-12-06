module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Rogerson, Frank Pollmann, Ananda Roy,
   "Entanglement entropy and negativity in the Ising model with defects", arXiv:2204.03601 (v1),
   https://arxiv.org/abs/2204.03601, DOI: https://doi.org/10.1007/JHEP06(2022)165. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.LinearAlgebra.TraceNorm.DaySo
public import Papers.arxiv_2204_03601.PartialTranspose

import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Quantum Entanglement Negativity and Pure-State Rényi-1/2 Reduction

For finite-dimensional bipartite matrix algebras `Matrix (m × n) (m × n) 𝕜` over `[RCLike 𝕜]`
(`ℝ` or `ℂ`), this module develops isometric conjugation invariance of the Hermitian trace norm,
entanglement negativity (`negativity`) and logarithmic negativity (`logNegativity`), nonnegativity
and subsystem-exchange symmetry, the Peres–Horodecki positive-partial-transpose (PPT) criterion and
vanishing on product and separable states, local isometric and unitary invariance, the exact
pure-state identity relating logarithmic negativity to the Rényi-1/2 entropy of the reduced density
matrix, and concrete `Fin 2 × Fin 2` Bell-state and product-state witnesses.

## Main declarations

- **Isometric trace-norm invariance**: `traceNorm_eq_re_trace_cfc_abs`,
  `traceNorm_conj_of_conjTranspose_mul_self`, `traceNorm_partialTransposeLeft`.
- **Negativity, PPT criterion, and local isometric invariance**:
  `Papers.arxiv_2204_03601.negativity`, `Papers.arxiv_2204_03601.logNegativity`,
  `negativity_eq_of_isDensityMatrix`, `re_trace_le_traceNorm_partialTransposeRight`,
  `negativity_nonneg`, `one_le_traceNorm_partialTransposeRight`, `logNegativity_nonneg`,
  `negativity_symm`, `logNegativity_symm`,
  `negativity_eq_zero_of_posSemidef_partialTransposeRight`,
  `logNegativity_eq_zero_of_posSemidef_partialTransposeRight`, `negativity_kronecker`,
  `logNegativity_kronecker`, `traceNorm_partialTransposeRight_kronecker_isometry`,
  `negativity_kronecker_isometry`, `logNegativity_kronecker_isometry`,
  `negativity_kronecker_unitary`, `logNegativity_kronecker_unitary`.
- **Pure bipartite states and Rényi-1/2 entropy**:
  `Papers.arxiv_2204_03601.pureBipartiteKet`, `Papers.arxiv_2204_03601.pureBipartiteState`,
  `posSemidef_pureBipartiteState`, `trace_pureBipartiteState`, `isDensityMatrix_pureBipartiteState`,
  `partialTraceRight_pureBipartiteState`, `partialTraceLeft_pureBipartiteState`,
  `partialTransposeRight_pureBipartiteState_mul_self`,
  `traceNorm_partialTransposeRight_pureBipartiteState`, `Papers.arxiv_2204_03601.renyiEntropy`,
  `Papers.arxiv_2204_03601.renyiHalfEntropy`, `renyiEntropy_one_div_two_eq`,
  `logNegativity_pureBipartiteState_eq_renyiHalfEntropy`,
  `exists_bellState_and_productState_negativity_witnesses`.

## Source correspondence

Supports Sections 1, 4, and Appendix A of `EE_EN_TFI_defect.tex`
(`arXiv:2204.03601v1`), providing the definitions and exact properties of bipartite entanglement
negativity, logarithmic negativity, local isometric invariance, and the pure-state Rényi-1/2
identity.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix
open scoped ComplexOrder Kronecker

namespace Papers.arxiv_2204_03601

/-! ### Section 1: Isometric Conjugation Invariance and Partial-Transpose Trace-Norm Symmetry -/

section TraceNormInvariance

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]

private lemma cfc_diagonal_ofReal [DecidableEq m] (d : m → ℝ) (f : ℝ → ℝ) :
    cfc f (diagonal (RCLike.ofReal ∘ d : m → 𝕜)) =
      diagonal (RCLike.ofReal ∘ f ∘ d : m → 𝕜) := by
  refine toEuclideanLin.injective ((EuclideanSpace.basisFun m 𝕜).toBasis.ext fun k ↦ ?_)
  have hdiag : (diagonal (RCLike.ofReal ∘ d : m → 𝕜)).IsHermitian := by
    ext i j
    by_cases h : i = j <;> simp [h, eq_comm]
  have heig : toEuclideanLin (diagonal (RCLike.ofReal ∘ d : m → 𝕜))
      (EuclideanSpace.basisFun m 𝕜 k) =
      (d k : 𝕜) • EuclideanSpace.basisFun m 𝕜 k := by
    ext j
    simp only [toEuclideanLin, toLpLin_apply, mulVec_diagonal, Function.comp_apply,
      PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply, PiLp.ofLp_single,
      Pi.single_apply, mul_ite, mul_one, mul_zero]
    by_cases hjk : j = k <;> simp [hjk]
  simp only [OrthonormalBasis.coe_toBasis]
  rw [hdiag.toEuclideanLin_cfc_apply_of_apply_eq_smul f heig]
  ext j
  simp only [toEuclideanLin, toLpLin_apply, mulVec_diagonal, Function.comp_apply,
    PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply, PiLp.ofLp_single,
    Pi.single_apply, mul_ite, mul_one, mul_zero]
  by_cases hjk : j = k <;> simp [hjk]

private lemma trace_cfc_conj_of_conjTranspose_mul_self [DecidableEq m] [Fintype n] [DecidableEq n]
    {W : Matrix m n 𝕜} (hW : Wᴴ * W = 1) (d : n → ℝ) {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    (cfc f (W * diagonal (RCLike.ofReal ∘ d : n → 𝕜) * Wᴴ)).trace = ∑ i : n, (f (d i) : 𝕜) := by
  rw [cfc_conj_of_conjTranspose_mul_self hW hf0 (diagonal (RCLike.ofReal ∘ d : n → 𝕜)),
    trace_conj_of_conjTranspose_mul_self hW, cfc_diagonal_ofReal, trace_diagonal]
  rfl

/-- For a Hermitian matrix `A`, its trace norm equals `RCLike.re (cfc abs A).trace`. -/
theorem traceNorm_eq_re_trace_cfc_abs [DecidableEq m]
    {A : Matrix m m 𝕜} (hA : A.IsHermitian) :
    A.traceNorm = RCLike.re (cfc (abs : ℝ → ℝ) A).trace := by
  rw [hA.traceNorm_eq_sum_abs_eigenvalues, hA.trace_cfc abs, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.ofReal_re]

/-- Conjugating a Hermitian matrix `A` by an isometry `W` (`Wᴴ * W = 1`) preserves its trace
norm: `(W * A * Wᴴ).traceNorm = A.traceNorm`. -/
theorem traceNorm_conj_of_conjTranspose_mul_self [DecidableEq m] [Fintype n]
    {W : Matrix n m 𝕜} (hW : Wᴴ * W = 1) {A : Matrix m m 𝕜} (hA : A.IsHermitian) :
    (W * A * Wᴴ).traceNorm = A.traceNorm := by
  classical
  have hWAW : (W * A * Wᴴ).IsHermitian :=
    (isHermitian_conj_iff_of_conjTranspose_mul_self hW).mpr hA
  rw [traceNorm_eq_re_trace_cfc_abs hWAW, traceNorm_eq_re_trace_cfc_abs hA,
    cfc_conj_of_conjTranspose_mul_self hW abs_zero A,
    trace_conj_of_conjTranspose_mul_self hW]

/-- For any Hermitian bipartite matrix `Y`, left and right partial transpositions have the same
trace norm: `(partialTransposeLeft Y).traceNorm = (partialTransposeRight Y).traceNorm`. -/
theorem traceNorm_partialTransposeLeft [Fintype n]
    {Y : Matrix (m × n) (m × n) 𝕜} (hY : Y.IsHermitian) :
    (partialTransposeLeft Y).traceNorm = (partialTransposeRight Y).traceNorm := by
  classical
  have hR : (partialTransposeRight Y).IsHermitian :=
    PaperLib.Matrix.isHermitian_partialTransposeRight_iff.mpr hY
  set R : Matrix (m × n) (m × n) 𝕜 := partialTransposeRight Y
  set U : Matrix (m × n) (m × n) 𝕜 := ↑hR.eigenvectorUnitary
  set V : Matrix (m × n) (m × n) 𝕜 := U.map star
  have hU_mul : U * Uᴴ = 1 := Unitary.coe_mul_star_self hR.eigenvectorUnitary
  have hV_mem : V ∈ unitaryGroup (m × n) 𝕜 := by
    rw [mem_unitaryGroup_iff]
    ext p q
    have h := congr_fun₂ hU_mul q p
    simpa [V, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, eq_comm, mul_comm] using h
  let W : unitaryGroup (m × n) 𝕜 := ⟨V, hV_mem⟩
  have hL : partialTransposeLeft Y =
      (W : Matrix _ _ 𝕜) * diagonal (RCLike.ofReal ∘ hR.eigenvalues) *
        ((star W : unitaryGroup _ 𝕜) : Matrix _ _ 𝕜) := by
    have hspec : R = U * diagonal (RCLike.ofReal ∘ hR.eigenvalues) * Uᴴ := by
      simpa only [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hR.spectral_theorem
    rw [partialTransposeLeft_eq, ← PaperLib.Matrix.transpose_partialTransposeRight Y]
    change Rᵀ = _
    conv_lhs => rw [hspec]
    ext p q
    simp [W, V, Matrix.mul_apply, conjTranspose_apply, diagonal_apply, mul_assoc, mul_comm]
  rw [hL, traceNorm_mul_unitary _ (star W), traceNorm_unitary_mul W,
    hR.traceNorm_eq_sum_abs_eigenvalues, traceNorm_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

end TraceNormInvariance

/-! ### Section 2: Negativity, Logarithmic Negativity, PPT Criterion, and Local Isometries -/

section Negativity

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- The **entanglement negativity** of a bipartite matrix `ρ : Matrix (m × n) (m × n) 𝕜`, defined
by `((partialTransposeRight ρ).traceNorm - RCLike.re ρ.trace) / 2`. -/
def negativity (ρ : Matrix (m × n) (m × n) 𝕜) : ℝ :=
  ((partialTransposeRight ρ).traceNorm - RCLike.re ρ.trace) / 2

/-- The **logarithmic negativity** of a bipartite matrix `ρ : Matrix (m × n) (m × n) 𝕜`, defined by
`Real.log (partialTransposeRight ρ).traceNorm`. -/
def logNegativity (ρ : Matrix (m × n) (m × n) 𝕜) : ℝ :=
  Real.log (partialTransposeRight ρ).traceNorm

/-- Definitional expansion of `negativity`. -/
theorem negativity_def (ρ : Matrix (m × n) (m × n) 𝕜) :
    negativity ρ = ((partialTransposeRight ρ).traceNorm - RCLike.re ρ.trace) / 2 := by
  rfl

/-- Definitional expansion of `logNegativity`. -/
theorem logNegativity_def (ρ : Matrix (m × n) (m × n) 𝕜) :
    logNegativity ρ = Real.log (partialTransposeRight ρ).traceNorm := by
  rfl

/-- For a bipartite density matrix `ρ`,
`negativity ρ = ((partialTransposeRight ρ).traceNorm - 1) / 2`. -/
theorem negativity_eq_of_isDensityMatrix {ρ : Matrix (m × n) (m × n) 𝕜} (hρ : ρ.IsDensityMatrix) :
    negativity ρ = ((partialTransposeRight ρ).traceNorm - 1) / 2 := by
  rw [negativity_def, hρ.re_trace]

/-- For a positive semidefinite bipartite matrix `ρ`,
`RCLike.re ρ.trace ≤ (partialTransposeRight ρ).traceNorm`. -/
theorem re_trace_le_traceNorm_partialTransposeRight
    {ρ : Matrix (m × n) (m × n) 𝕜} (hρ : ρ.PosSemidef) :
    RCLike.re ρ.trace ≤ (partialTransposeRight ρ).traceNorm := by
  classical
  have hpt : (partialTransposeRight ρ).IsHermitian :=
    PaperLib.Matrix.isHermitian_partialTransposeRight_iff.mpr hρ.isHermitian
  rw [← PaperLib.Matrix.trace_partialTransposeRight ρ, hpt.trace_eq_sum_eigenvalues,
    hpt.traceNorm_eq_sum_abs_eigenvalues, map_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa only [RCLike.ofReal_re] using le_abs_self (hpt.eigenvalues i)

/-- The entanglement negativity of any positive semidefinite bipartite matrix is nonnegative. -/
theorem negativity_nonneg {ρ : Matrix (m × n) (m × n) 𝕜} (hρ : ρ.PosSemidef) :
    0 ≤ negativity ρ := by
  rw [negativity_def]
  exact div_nonneg (sub_nonneg.mpr (re_trace_le_traceNorm_partialTransposeRight hρ)) (by norm_num)

/-- For any bipartite density matrix `ρ`, `1 ≤ (partialTransposeRight ρ).traceNorm`. -/
theorem one_le_traceNorm_partialTransposeRight
    {ρ : Matrix (m × n) (m × n) 𝕜} (hρ : ρ.IsDensityMatrix) :
    1 ≤ (partialTransposeRight ρ).traceNorm := by
  simpa only [hρ.re_trace] using re_trace_le_traceNorm_partialTransposeRight hρ.posSemidef

/-- The logarithmic negativity of any bipartite density matrix is nonnegative. -/
theorem logNegativity_nonneg
    {ρ : Matrix (m × n) (m × n) 𝕜} (hρ : ρ.IsDensityMatrix) :
    0 ≤ logNegativity ρ := by
  rw [logNegativity_def]
  exact Real.log_nonneg (one_le_traceNorm_partialTransposeRight hρ)

/-- Subsystem-exchange symmetry of entanglement negativity for Hermitian matrices: swapping the two
subsystems via `Prod.swap` preserves `negativity`. -/
theorem negativity_symm {ρ : Matrix (m × n) (m × n) 𝕜} (hρ : ρ.IsHermitian) :
    negativity (ρ.submatrix Prod.swap Prod.swap) = negativity ρ := by
  have htr : (ρ.submatrix Prod.swap Prod.swap).trace = ρ.trace := by
    simp only [trace, diag_apply, submatrix_apply]
    exact Equiv.sum_comp (Equiv.prodComm n m) fun p ↦ ρ p p
  have hpt : partialTransposeRight (ρ.submatrix Prod.swap Prod.swap) =
      (partialTransposeLeft ρ).submatrix (Equiv.prodComm n m) (Equiv.prodComm n m) := by
    have h := (PaperLib.Matrix.blockSwap_partialTransposeLeft ρ).symm
    rw [PaperLib.Matrix.blockSwap_def, PaperLib.Matrix.blockSwap_def] at h
    simpa only [Equiv.coe_prodComm] using h
  rw [negativity_def, negativity_def, hpt, traceNorm_submatrix_equiv,
    traceNorm_partialTransposeLeft hρ, htr]

/-- Subsystem-exchange symmetry of logarithmic negativity for Hermitian matrices: swapping the two
subsystems via `Prod.swap` preserves `logNegativity`. -/
theorem logNegativity_symm {ρ : Matrix (m × n) (m × n) 𝕜} (hρ : ρ.IsHermitian) :
    logNegativity (ρ.submatrix Prod.swap Prod.swap) = logNegativity ρ := by
  have hpt : partialTransposeRight (ρ.submatrix Prod.swap Prod.swap) =
      (partialTransposeLeft ρ).submatrix (Equiv.prodComm n m) (Equiv.prodComm n m) := by
    have h := (PaperLib.Matrix.blockSwap_partialTransposeLeft ρ).symm
    rw [PaperLib.Matrix.blockSwap_def, PaperLib.Matrix.blockSwap_def] at h
    simpa only [Equiv.coe_prodComm] using h
  rw [logNegativity_def, logNegativity_def, hpt, traceNorm_submatrix_equiv,
    traceNorm_partialTransposeLeft hρ]

omit [Fintype m] [Fintype n] in
/-- Right partial transposition of a Kronecker product of positive semidefinite matrices is
positive semidefinite. -/
theorem posSemidef_partialTransposeRight_kronecker
    {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (partialTransposeRight (A ⊗ₖ B)).PosSemidef :=
  (PaperLib.Matrix.IsPPT.kronecker hA hB).posSemidef_partialTransposeRight

omit [Fintype m] [Fintype n] in
/-- Left partial transposition of a Kronecker product of positive semidefinite matrices is
positive semidefinite. -/
theorem posSemidef_partialTransposeLeft_kronecker
    {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (partialTransposeLeft (A ⊗ₖ B)).PosSemidef :=
  (PaperLib.Matrix.IsPPT.kronecker hA hB).posSemidef_partialTransposeLeft

/-- **Peres–Horodecki PPT criterion (negativity)**: if `partialTransposeRight ρ` is positive
semidefinite, then `negativity ρ = 0`. -/
theorem negativity_eq_zero_of_posSemidef_partialTransposeRight
    {ρ : Matrix (m × n) (m × n) 𝕜} (hPPT : (partialTransposeRight ρ).PosSemidef) :
    negativity ρ = 0 := by
  rw [negativity_def, hPPT.traceNorm_eq_re_trace, PaperLib.Matrix.trace_partialTransposeRight,
    sub_self, zero_div]

/-- **Peres–Horodecki PPT criterion (logarithmic negativity)**: if `ρ` is a density matrix whose
partial transpose `partialTransposeRight ρ` is positive semidefinite, then `logNegativity ρ = 0`.
-/
theorem logNegativity_eq_zero_of_posSemidef_partialTransposeRight
    {ρ : Matrix (m × n) (m × n) 𝕜} (hρ : ρ.IsDensityMatrix)
    (hPPT : (partialTransposeRight ρ).PosSemidef) :
    logNegativity ρ = 0 := by
  rw [logNegativity_def, hPPT.traceNorm_eq_re_trace, PaperLib.Matrix.trace_partialTransposeRight,
    hρ.re_trace, Real.log_one]

/-- The Kronecker product of two density matrices is a density matrix. -/
theorem isDensityMatrix_kronecker {A : Matrix m m 𝕜} {B : Matrix n n 𝕜}
    (hA : A.IsDensityMatrix) (hB : B.IsDensityMatrix) : (A ⊗ₖ B).IsDensityMatrix :=
  isDensityMatrix_iff.mpr
    ⟨hA.posSemidef.kronecker hB.posSemidef, by rw [trace_kronecker, hA.trace, hB.trace, mul_one]⟩

/-- Every product of positive semidefinite matrices has zero entanglement negativity. -/
theorem negativity_kronecker {A : Matrix m m 𝕜} {B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : negativity (A ⊗ₖ B) = 0 :=
  negativity_eq_zero_of_posSemidef_partialTransposeRight
    (PaperLib.Matrix.IsPPT.kronecker hA hB).posSemidef_partialTransposeRight

/-- Every product of density matrices has zero logarithmic negativity. -/
theorem logNegativity_kronecker {A : Matrix m m 𝕜} {B : Matrix n n 𝕜}
    (hA : A.IsDensityMatrix) (hB : B.IsDensityMatrix) : logNegativity (A ⊗ₖ B) = 0 :=
  logNegativity_eq_zero_of_posSemidef_partialTransposeRight (isDensityMatrix_kronecker hA hB)
    (PaperLib.Matrix.IsPPT.kronecker hA.posSemidef hB.posSemidef).posSemidef_partialTransposeRight

omit [Fintype m] [Fintype n] in
/-- Any nonnegative finite sum of Kronecker products of positive semidefinite matrices has
positive semidefinite partial transpose (PPT). -/
theorem posSemidef_partialTransposeRight_sum_smul_kronecker
    {ι : Type*} (s : Finset ι)
    (p : ι → ℝ) (A : ι → Matrix m m 𝕜) (B : ι → Matrix n n 𝕜)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hA : ∀ i ∈ s, (A i).PosSemidef)
    (hB : ∀ i ∈ s, (B i).PosSemidef) :
    (partialTransposeRight (∑ i ∈ s, p i • (A i ⊗ₖ B i))).PosSemidef := by
  classical
  have hsum : partialTransposeRight (∑ i ∈ s, p i • (A i ⊗ₖ B i)) =
      ∑ i ∈ s, p i • partialTransposeRight (A i ⊗ₖ B i) := by
    simp_rw [partialTransposeRight_eq]
    induction s using Finset.induction_on with
    | empty => simp [PaperLib.Matrix.partialTransposeRight_zero]
    | insert a t hat ih =>
      rw [Finset.sum_insert hat, Finset.sum_insert hat,
        PaperLib.Matrix.partialTransposeRight_add, PaperLib.Matrix.partialTransposeRight_smul,
        ih (fun i hi ↦ hp i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hB i (Finset.mem_insert_of_mem hi))]
  rw [hsum]
  exact posSemidef_sum s fun i hi ↦
    (PaperLib.Matrix.IsPPT.kronecker (hA i hi) (hB i hi)).posSemidef_partialTransposeRight.smul
      (hp i hi)

/-- Every separable positive semidefinite operator has zero entanglement negativity. -/
theorem negativity_sum_smul_kronecker_eq_zero {ι : Type*} (s : Finset ι)
    (p : ι → ℝ) (A : ι → Matrix m m 𝕜) (B : ι → Matrix n n 𝕜)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hA : ∀ i ∈ s, (A i).PosSemidef)
    (hB : ∀ i ∈ s, (B i).PosSemidef) :
    negativity (∑ i ∈ s, p i • (A i ⊗ₖ B i)) = 0 :=
  negativity_eq_zero_of_posSemidef_partialTransposeRight
    (posSemidef_partialTransposeRight_sum_smul_kronecker s p A B hp hA hB)

/-- Subadditivity of entanglement negativity:
`negativity (ρ₁ + ρ₂) ≤ negativity ρ₁ + negativity ρ₂`. -/
theorem negativity_add_le (ρ₁ ρ₂ : Matrix (m × n) (m × n) 𝕜) :
    negativity (ρ₁ + ρ₂) ≤ negativity ρ₁ + negativity ρ₂ := by
  rw [negativity_def, negativity_def, negativity_def]
  simp_rw [partialTransposeRight_eq]
  rw [PaperLib.Matrix.partialTransposeRight_add, trace_add, map_add]
  linarith [traceNorm_add_le (PaperLib.Matrix.partialTransposeRight ρ₁)
    (PaperLib.Matrix.partialTransposeRight ρ₂)]

/-- Local isometric conjugation `(W₁ ⊗ₖ W₂) * ρ * (W₁ ⊗ₖ W₂)ᴴ` (`W₁ᴴ * W₁ = 1`, `W₂ᴴ * W₂ = 1`)
preserves the trace norm of `partialTransposeRight ρ` for any Hermitian `ρ`. -/
theorem traceNorm_partialTransposeRight_kronecker_isometry
    [DecidableEq m] [DecidableEq n] {m' n' : Type*} [Fintype m'] [Fintype n']
    {W₁ : Matrix m' m 𝕜} {W₂ : Matrix n' n 𝕜} (hW₁ : W₁ᴴ * W₁ = 1) (hW₂ : W₂ᴴ * W₂ = 1)
    {ρ : Matrix (m × n) (m × n) 𝕜} (hρ : ρ.IsHermitian) :
    (partialTransposeRight ((W₁ ⊗ₖ W₂) * ρ * (W₁ ⊗ₖ W₂)ᴴ)).traceNorm =
      (partialTransposeRight ρ).traceNorm := by
  classical
  rw [conjTranspose_kronecker, partialTransposeRight_kronecker_mul]
  let V : Matrix (m' × n') (m × n) 𝕜 := W₁ ⊗ₖ W₂ᴴᵀ
  have hV_adj : W₁ᴴ ⊗ₖ W₂ᵀ = Vᴴ := by
    ext ⟨i, j⟩ ⟨a, b⟩
    simp [V]
  have hW₂_iso : W₂ᵀ * W₂ᴴᵀ = 1 := by
    rw [← transpose_mul, hW₂, transpose_one]
  have hV : Vᴴ * V = 1 := by
    rw [← hV_adj, ← mul_kronecker_mul, hW₁, hW₂_iso, one_kronecker_one]
  rw [hV_adj]
  exact traceNorm_conj_of_conjTranspose_mul_self hV
    (PaperLib.Matrix.isHermitian_partialTransposeRight_iff.mpr hρ)

/-- Local isometric conjugation `(W₁ ⊗ₖ W₂) * ρ * (W₁ ⊗ₖ W₂)ᴴ` preserves entanglement negativity
for any Hermitian `ρ`. -/
theorem negativity_kronecker_isometry
    [DecidableEq m] [DecidableEq n] {m' n' : Type*} [Fintype m'] [Fintype n']
    {W₁ : Matrix m' m 𝕜} {W₂ : Matrix n' n 𝕜} (hW₁ : W₁ᴴ * W₁ = 1) (hW₂ : W₂ᴴ * W₂ = 1)
    {ρ : Matrix (m × n) (m × n) 𝕜} (hρ : ρ.IsHermitian) :
    negativity ((W₁ ⊗ₖ W₂) * ρ * (W₁ ⊗ₖ W₂)ᴴ) = negativity ρ := by
  classical
  have hW : (W₁ ⊗ₖ W₂)ᴴ * (W₁ ⊗ₖ W₂) = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hW₁, hW₂, one_kronecker_one]
  rw [negativity_def, negativity_def,
    traceNorm_partialTransposeRight_kronecker_isometry hW₁ hW₂ hρ,
    trace_conj_of_conjTranspose_mul_self hW]

/-- Local isometric conjugation `(W₁ ⊗ₖ W₂) * ρ * (W₁ ⊗ₖ W₂)ᴴ` preserves logarithmic negativity
for any Hermitian `ρ`. -/
theorem logNegativity_kronecker_isometry
    [DecidableEq m] [DecidableEq n] {m' n' : Type*} [Fintype m'] [Fintype n']
    {W₁ : Matrix m' m 𝕜} {W₂ : Matrix n' n 𝕜} (hW₁ : W₁ᴴ * W₁ = 1) (hW₂ : W₂ᴴ * W₂ = 1)
    {ρ : Matrix (m × n) (m × n) 𝕜} (hρ : ρ.IsHermitian) :
    logNegativity ((W₁ ⊗ₖ W₂) * ρ * (W₁ ⊗ₖ W₂)ᴴ) = logNegativity ρ := by
  rw [logNegativity_def, logNegativity_def,
    traceNorm_partialTransposeRight_kronecker_isometry hW₁ hW₂ hρ]

/-- Local unitary conjugation `(U₁ ⊗ₖ U₂) * ρ * (U₁ ⊗ₖ U₂)ᴴ` preserves entanglement negativity for
any Hermitian `ρ`. -/
theorem negativity_kronecker_unitary [DecidableEq m] [DecidableEq n]
    (U₁ : unitaryGroup m 𝕜) (U₂ : unitaryGroup n 𝕜)
    {ρ : Matrix (m × n) (m × n) 𝕜} (hρ : ρ.IsHermitian) :
    negativity (((U₁ : Matrix m m 𝕜) ⊗ₖ (U₂ : Matrix n n 𝕜)) * ρ *
      ((U₁ : Matrix m m 𝕜) ⊗ₖ (U₂ : Matrix n n 𝕜))ᴴ) = negativity ρ :=
  negativity_kronecker_isometry
    (Unitary.coe_star_mul_self U₁) (Unitary.coe_star_mul_self U₂) hρ

/-- Local unitary conjugation `(U₁ ⊗ₖ U₂) * ρ * (U₁ ⊗ₖ U₂)ᴴ` preserves logarithmic negativity for
any Hermitian `ρ`. -/
theorem logNegativity_kronecker_unitary [DecidableEq m] [DecidableEq n]
    (U₁ : unitaryGroup m 𝕜) (U₂ : unitaryGroup n 𝕜)
    {ρ : Matrix (m × n) (m × n) 𝕜} (hρ : ρ.IsHermitian) :
    logNegativity (((U₁ : Matrix m m 𝕜) ⊗ₖ (U₂ : Matrix n n 𝕜)) * ρ *
      ((U₁ : Matrix m m 𝕜) ⊗ₖ (U₂ : Matrix n n 𝕜))ᴴ) = logNegativity ρ :=
  logNegativity_kronecker_isometry
    (Unitary.coe_star_mul_self U₁) (Unitary.coe_star_mul_self U₂) hρ

end Negativity

/-! ### Section 3: Pure Bipartite States and the Rényi-1/2 Entropy Identity -/

section PureStatesBasic

variable {𝕜 m n : Type*}

/-- The bipartite vector `m × n → 𝕜` associated to a coefficient matrix `M : Matrix m n 𝕜`. -/
def pureBipartiteKet (M : Matrix m n 𝕜) : m × n → 𝕜 :=
  fun p ↦ M p.1 p.2

/-- Definitional expansion of `pureBipartiteKet`. -/
theorem pureBipartiteKet_def (M : Matrix m n 𝕜) :
    pureBipartiteKet M = fun p ↦ M p.1 p.2 := by
  rfl

/-- Entrywise evaluation of `pureBipartiteKet`. -/
@[simp, grind =]
theorem pureBipartiteKet_apply (M : Matrix m n 𝕜) (p : m × n) :
    pureBipartiteKet M p = M p.1 p.2 := by
  rfl

/-- The rank-one bipartite operator `|ψ_M⟩⟨ψ_M|` associated to a coefficient matrix
`M : Matrix m n 𝕜`. -/
def pureBipartiteState [Mul 𝕜] [Star 𝕜] (M : Matrix m n 𝕜) : Matrix (m × n) (m × n) 𝕜 :=
  Matrix.vecMulVec (pureBipartiteKet M) (star (pureBipartiteKet M))

/-- Definitional expansion of `pureBipartiteState`. -/
theorem pureBipartiteState_def [Mul 𝕜] [Star 𝕜] (M : Matrix m n 𝕜) :
    pureBipartiteState M = Matrix.vecMulVec (pureBipartiteKet M) (star (pureBipartiteKet M)) := by
  rfl

/-- Entrywise evaluation of `pureBipartiteState`. -/
@[simp, grind =]
theorem pureBipartiteState_apply [Mul 𝕜] [Star 𝕜] (M : Matrix m n 𝕜) (p q : m × n) :
    pureBipartiteState M p q = M p.1 p.2 * star (M q.1 q.2) := by
  rfl

/-- For any coefficient matrix `M`, `pureBipartiteState M` is positive semidefinite. -/
theorem posSemidef_pureBipartiteState [RCLike 𝕜] (M : Matrix m n 𝕜) :
    (pureBipartiteState M).PosSemidef := by
  simpa only [pureBipartiteState_def, star_star] using
    Matrix.posSemidef_vecMulVec_star_self (star (pureBipartiteKet M))

end PureStatesBasic

section PureStatesAndRenyi

variable {𝕜 m n : Type*} [RCLike 𝕜]

/-- The reduced density matrix on the first subsystem of `pureBipartiteState M` is `M * Mᴴ`. -/
@[simp]
theorem partialTraceRight_pureBipartiteState [Fintype n] (M : Matrix m n 𝕜) :
    partialTraceRight (pureBipartiteState M) = M * Mᴴ := by
  ext i j
  simp [partialTraceRight_apply, Matrix.mul_apply]

/-- The reduced density matrix on the second subsystem of `pureBipartiteState M` is `(Mᴴ * M)ᵀ`.
-/
@[simp]
theorem partialTraceLeft_pureBipartiteState [Fintype m] (M : Matrix m n 𝕜) :
    partialTraceLeft (pureBipartiteState M) = (Mᴴ * M)ᵀ := by
  ext i j
  simp [partialTraceLeft_apply, Matrix.mul_apply, mul_comm]

variable [Fintype m] [Fintype n]

/-- The trace of `pureBipartiteState M` equals `(M * Mᴴ).trace`. -/
theorem trace_pureBipartiteState (M : Matrix m n 𝕜) :
    (pureBipartiteState M).trace = (M * Mᴴ).trace := by
  simp only [trace, diag_apply, pureBipartiteState_apply, Matrix.mul_apply, conjTranspose_apply,
    Fintype.sum_prod_type]

/-- If `(M * Mᴴ).trace = 1`, then `pureBipartiteState M` is a density matrix. -/
theorem isDensityMatrix_pureBipartiteState {M : Matrix m n 𝕜} (hM : (M * Mᴴ).trace = 1) :
    (pureBipartiteState M).IsDensityMatrix :=
  isDensityMatrix_iff.mpr ⟨posSemidef_pureBipartiteState M, (trace_pureBipartiteState M).trans hM⟩

/-- If `RCLike.re (M * Mᴴ).trace = 1`, then `pureBipartiteState M` is a density matrix. -/
theorem isDensityMatrix_pureBipartiteState_of_re_trace {M : Matrix m n 𝕜}
    (hM : RCLike.re (M * Mᴴ).trace = 1) : (pureBipartiteState M).IsDensityMatrix := by
  refine isDensityMatrix_pureBipartiteState ?_
  have him : RCLike.im (M * Mᴴ).trace = 0 := by
    simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, map_sum,
      RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_im,
      Finset.sum_const_zero]
  exact RCLike.ext (by simp [hM]) (by simp [him])

/-- The square of the right partial transpose of `pureBipartiteState M` factors as the Kronecker
product `(M * Mᴴ) ⊗ₖ (Mᴴ * M)`:
`partialTransposeRight (pureBipartiteState M) * partialTransposeRight (pureBipartiteState M) =
(M * Mᴴ) ⊗ₖ (Mᴴ * M)`. -/
theorem partialTransposeRight_pureBipartiteState_mul_self (M : Matrix m n 𝕜) :
    partialTransposeRight (pureBipartiteState M) * partialTransposeRight (pureBipartiteState M) =
      (M * Mᴴ) ⊗ₖ (Mᴴ * M) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply,
    Finset.sum_mul, Finset.mul_sum, PaperLib.Matrix.partialTransposeRight_apply,
    pureBipartiteState_apply, conjTranspose_apply]
  refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
  ring

private lemma trace_cfc_conjTranspose_mul_self_eq [DecidableEq m] [DecidableEq n]
    (M : Matrix m n 𝕜) (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    (cfc f (Mᴴ * M)).trace = (cfc f (M * Mᴴ)).trace := by
  have h1 := isHermitian_conjTranspose_mul_self M
  have h2 := isHermitian_mul_conjTranspose_self M
  rw [h1.trace_cfc, h2.trace_cfc, ← RCLike.ofReal_sum, ← RCLike.ofReal_sum]
  congr 1
  rcases le_total (Fintype.card m) (Fintype.card n) with hle | hle
  · have hsum := h1.sum_comp_eigenvalues_of_charpoly_eq_X_pow_mul h2
      (charpoly_mul_comm_of_le Mᴴ M hle) f
    simpa [hf0] using hsum
  · have hsum := h2.sum_comp_eigenvalues_of_charpoly_eq_X_pow_mul h1
      (charpoly_mul_comm_of_le M Mᴴ hle) f
    simpa [hf0] using hsum.symm

private lemma trace_cfc_sqrt_kronecker [DecidableEq m] [DecidableEq n]
    {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (cfc Real.sqrt (A ⊗ₖ B)).trace = (cfc Real.sqrt A).trace * (cfc Real.sqrt B).trace := by
  set UA : Matrix m m 𝕜 := ↑hA.1.eigenvectorUnitary
  set UB : Matrix n n 𝕜 := ↑hB.1.eigenvectorUnitary
  set U : Matrix (m × n) (m × n) 𝕜 := UA ⊗ₖ UB
  have hUA : UAᴴ * UA = 1 := Unitary.coe_star_mul_self hA.1.eigenvectorUnitary
  have hUB : UBᴴ * UB = 1 := Unitary.coe_star_mul_self hB.1.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hUA, hUB, one_kronecker_one]
  have hspecA : A = UA * diagonal (RCLike.ofReal ∘ hA.1.eigenvalues) * UAᴴ := by
    simpa only [UA, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hA.1.spectral_theorem
  have hspecB : B = UB * diagonal (RCLike.ofReal ∘ hB.1.eigenvalues) * UBᴴ := by
    simpa only [UB, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hB.1.spectral_theorem
  have hAB : A ⊗ₖ B =
      U * diagonal (RCLike.ofReal ∘ fun pq : m × n ↦
        hA.1.eigenvalues pq.1 * hB.1.eigenvalues pq.2) * Uᴴ := by
    conv_lhs => rw [hspecA, hspecB]
    rw [mul_kronecker_mul, mul_kronecker_mul, conjTranspose_kronecker]
    congr 2
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    by_cases h1 : i₁ = i₂ <;> by_cases h2 : j₁ = j₂ <;>
      simp [h1, h2, RCLike.ofReal_mul]
  rw [hAB, trace_cfc_conj_of_conjTranspose_mul_self hU _ Real.sqrt_zero,
    hA.1.trace_cfc Real.sqrt, hB.1.trace_cfc Real.sqrt, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.sqrt_mul (hA.eigenvalues_nonneg i), RCLike.ofReal_mul]

/-- Exact formula for the trace norm of the partial transpose of a pure bipartite state
`pureBipartiteState M`:
`(partialTransposeRight (pureBipartiteState M)).traceNorm =
(RCLike.re (cfc Real.sqrt (M * Mᴴ)).trace) ^ 2`. -/
theorem traceNorm_partialTransposeRight_pureBipartiteState [DecidableEq m]
    (M : Matrix m n 𝕜) :
    (partialTransposeRight (pureBipartiteState M)).traceNorm =
      (RCLike.re (cfc Real.sqrt (M * Mᴴ)).trace) ^ 2 := by
  classical
  set T : Matrix (m × n) (m × n) 𝕜 := partialTransposeRight (pureBipartiteState M)
  have hT : T.IsHermitian :=
    PaperLib.Matrix.isHermitian_partialTransposeRight_iff.mpr
      (posSemidef_pureBipartiteState M).isHermitian
  set UT : Matrix (m × n) (m × n) 𝕜 := ↑hT.eigenvectorUnitary
  have hUT : UTᴴ * UT = 1 := Unitary.coe_star_mul_self hT.eigenvectorUnitary
  have hTT_spec :
      T * T = UT * diagonal (RCLike.ofReal ∘ fun p ↦ hT.eigenvalues p ^ 2) * UTᴴ := by
    have hspec : T = UT * diagonal (RCLike.ofReal ∘ hT.eigenvalues) * UTᴴ := by
      simpa only [UT, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hT.spectral_theorem
    conv_lhs => rw [hspec]
    calc (UT * diagonal (RCLike.ofReal ∘ hT.eigenvalues) * UTᴴ) *
          (UT * diagonal (RCLike.ofReal ∘ hT.eigenvalues) * UTᴴ)
        = UT * (diagonal (RCLike.ofReal ∘ hT.eigenvalues) * (UTᴴ * UT) *
            diagonal (RCLike.ofReal ∘ hT.eigenvalues)) * UTᴴ := by simp only [Matrix.mul_assoc]
      _ = UT * (diagonal (RCLike.ofReal ∘ hT.eigenvalues) *
            diagonal (RCLike.ofReal ∘ hT.eigenvalues)) * UTᴴ := by
          rw [hUT, Matrix.mul_one]
      _ = UT * diagonal (RCLike.ofReal ∘ fun p ↦ hT.eigenvalues p ^ 2) * UTᴴ := by
          rw [diagonal_mul_diagonal]
          congr 2; ext p; simp [diagonal_apply, sq]
  have hT_sqrt : T.traceNorm = RCLike.re (cfc Real.sqrt (T * T)).trace := by
    rw [hT.traceNorm_eq_sum_abs_eigenvalues, hTT_spec,
      trace_cfc_conj_of_conjTranspose_mul_self hUT _ Real.sqrt_zero, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [RCLike.ofReal_re, Real.sqrt_sq_eq_abs]
  have hA : (M * Mᴴ).PosSemidef := posSemidef_self_mul_conjTranspose M
  have hB : (Mᴴ * M).PosSemidef := posSemidef_conjTranspose_mul_self M
  rw [hT_sqrt, partialTransposeRight_pureBipartiteState_mul_self,
    trace_cfc_sqrt_kronecker hA hB,
    trace_cfc_conjTranspose_mul_self_eq M Real.sqrt Real.sqrt_zero]
  have hre : (cfc Real.sqrt (M * Mᴴ)).trace =
      ((RCLike.re (cfc Real.sqrt (M * Mᴴ)).trace : ℝ) : 𝕜) := by
    rw [hA.isHermitian.trace_cfc Real.sqrt, map_sum, RCLike.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.ofReal_re]
  rw [hre, ← RCLike.ofReal_mul]
  simp only [RCLike.ofReal_re, sq]

/-- Exact formula for the entanglement negativity of a pure bipartite state `pureBipartiteState M`.
-/
theorem negativity_pureBipartiteState [DecidableEq m] (M : Matrix m n 𝕜) :
    negativity (pureBipartiteState M) =
      ((RCLike.re (cfc Real.sqrt (M * Mᴴ)).trace) ^ 2 - RCLike.re (M * Mᴴ).trace) / 2 := by
  rw [negativity_def, traceNorm_partialTransposeRight_pureBipartiteState, trace_pureBipartiteState]

/-- The **quantum Rényi entropy** of order `α : ℝ` of a matrix `ρ : Matrix m m 𝕜`:
`S_α(ρ) = (1 - α)⁻¹ * Real.log (RCLike.re (cfc (fun x : ℝ ↦ x ^ α) ρ).trace)` (totalized to `0` at
`α = 1` via `(1 - 1)⁻¹ = 0`). -/
def renyiEntropy [DecidableEq m] (α : ℝ) (ρ : Matrix m m 𝕜) : ℝ :=
  (1 - α)⁻¹ * Real.log (RCLike.re (cfc (fun x : ℝ ↦ x ^ α) ρ).trace)

/-- The **quantum Rényi-1/2 entropy**
`S_{1/2}(ρ) = 2 * Real.log (RCLike.re (cfc Real.sqrt ρ).trace)`. -/
def renyiHalfEntropy [DecidableEq m] (ρ : Matrix m m 𝕜) : ℝ :=
  2 * Real.log (RCLike.re (cfc Real.sqrt ρ).trace)

/-- Definitional expansion of `renyiEntropy`. -/
theorem renyiEntropy_def [DecidableEq m] (α : ℝ) (ρ : Matrix m m 𝕜) :
    renyiEntropy α ρ = (1 - α)⁻¹ * Real.log (RCLike.re (cfc (fun x : ℝ ↦ x ^ α) ρ).trace) := by
  rfl

/-- Definitional expansion of `renyiHalfEntropy`. -/
theorem renyiHalfEntropy_def [DecidableEq m] (ρ : Matrix m m 𝕜) :
    renyiHalfEntropy ρ = 2 * Real.log (RCLike.re (cfc Real.sqrt ρ).trace) := by
  rfl

/-- For any positive semidefinite matrix `ρ`, `renyiEntropy (1 / 2) ρ = renyiHalfEntropy ρ`. -/
theorem renyiEntropy_one_div_two_eq [DecidableEq m]
    {ρ : Matrix m m 𝕜} (hρ : ρ.PosSemidef) :
    renyiEntropy (1 / 2) ρ = renyiHalfEntropy ρ := by
  rw [renyiEntropy_def, renyiHalfEntropy_def]
  have htr : (cfc (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) ρ).trace = (cfc Real.sqrt ρ).trace := by
    rw [hρ.isHermitian.trace_cfc, hρ.isHermitian.trace_cfc]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.sqrt_eq_rpow]
  rw [htr]
  norm_num

/-- If `M ≠ 0`, then `0 < RCLike.re (cfc Real.sqrt (M * Mᴴ)).trace`. -/
theorem re_trace_cfc_sqrt_pos_of_ne_zero [DecidableEq m] {M : Matrix m n 𝕜} (hM : M ≠ 0) :
    0 < RCLike.re (cfc Real.sqrt (M * Mᴴ)).trace := by
  have hA : (M * Mᴴ).PosSemidef := posSemidef_self_mul_conjTranspose M
  have hA_ne : M * Mᴴ ≠ 0 := fun h0 ↦ hM <|
    (trace_mul_conjTranspose_self_eq_zero_iff (A := M)).mp (by simp [h0])
  have htr_pos : 0 < RCLike.re (M * Mᴴ).trace := hA.re_trace_pos_of_ne_zero hA_ne
  rw [hA.isHermitian.trace_eq_sum_eigenvalues, map_sum] at htr_pos
  have hex : ∃ i : m, 0 < hA.1.eigenvalues i := by
    by_contra hle
    push Not at hle
    have hsum0 : ∑ i : m, RCLike.re ((hA.1.eigenvalues i : ℝ) : 𝕜) ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ by simpa only [RCLike.ofReal_re] using hle i
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  rw [hA.isHermitian.trace_cfc Real.sqrt, map_sum]
  refine Finset.sum_pos' (fun i _ ↦ by
    simpa only [RCLike.ofReal_re] using Real.sqrt_nonneg (hA.1.eigenvalues i))
    ⟨i₀, Finset.mem_univ i₀, by simpa only [RCLike.ofReal_re] using Real.sqrt_pos.mpr hi₀⟩

/-- **Pure-state logarithmic negativity equals Rényi-1/2 entropy**: whenever
`0 < RCLike.re (cfc Real.sqrt (M * Mᴴ)).trace`, `logNegativity (pureBipartiteState M)` equals both
`renyiHalfEntropy (M * Mᴴ)` and `renyiEntropy (1 / 2) (M * Mᴴ)`. -/
theorem logNegativity_pureBipartiteState_eq_renyiHalfEntropy [DecidableEq m]
    (M : Matrix m n 𝕜) (hpos : 0 < RCLike.re (cfc Real.sqrt (M * Mᴴ)).trace) :
    logNegativity (pureBipartiteState M) = renyiHalfEntropy (M * Mᴴ) ∧
      logNegativity (pureBipartiteState M) = renyiEntropy (1 / 2) (M * Mᴴ) := by
  have hhalf : logNegativity (pureBipartiteState M) = renyiHalfEntropy (M * Mᴴ) := by
    rw [logNegativity_def, traceNorm_partialTransposeRight_pureBipartiteState, renyiHalfEntropy_def,
      ← Real.rpow_natCast _ 2, Real.log_rpow hpos]
    norm_num
  exact ⟨hhalf,
    hhalf.trans (renyiEntropy_one_div_two_eq (posSemidef_self_mul_conjTranspose M)).symm⟩

/-- For any normalized pure bipartite state (`RCLike.re (M * Mᴴ).trace = 1`),
`logNegativity (pureBipartiteState M)` equals both `renyiHalfEntropy (M * Mᴴ)` and
`renyiEntropy (1 / 2) (M * Mᴴ)`. -/
theorem logNegativity_pureBipartiteState_eq_renyiHalfEntropy_of_re_trace
    [DecidableEq m] {M : Matrix m n 𝕜} (hM : RCLike.re (M * Mᴴ).trace = 1) :
    logNegativity (pureBipartiteState M) = renyiHalfEntropy (M * Mᴴ) ∧
      logNegativity (pureBipartiteState M) = renyiEntropy (1 / 2) (M * Mᴴ) := by
  have hne : M ≠ 0 := fun h0 ↦ by simp [h0] at hM
  exact logNegativity_pureBipartiteState_eq_renyiHalfEntropy M
    (re_trace_cfc_sqrt_pos_of_ne_zero hne)

end PureStatesAndRenyi

/-! ### Section 4: Non-Degenerate `Fin 2 × Fin 2` Bell-State and Product-State Witnesses -/

section Witnesses

private lemma bellCoeff_mul_conjTranspose {𝕜 : Type*} [RCLike 𝕜] :
    let M : Matrix (Fin 2) (Fin 2) 𝕜 :=
      ((1 / Real.sqrt 2 : ℝ) : 𝕜) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)
    M * Mᴴ = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
  intro M
  have hsq : ((1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) : 𝕜) = (2⁻¹ : ℝ) := by
    rw [← RCLike.ofReal_mul, one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  ext i j
  simp only [M, conjTranspose_smul, conjTranspose_one, RCLike.star_def, RCLike.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul,
    RCLike.real_smul_eq_coe_mul]
  rw [← mul_assoc, hsq]

/-- **Maximally entangled two-qubit Bell-state negativity and product-state separation witness**:
on `Fin 2 × Fin 2` over any `RCLike` scalar field `𝕜`:
1. the Bell state `ρ_bell = pureBipartiteState (((1 / √2 : ℝ) : 𝕜) • 1)` is a density matrix with
   maximally mixed marginals `2⁻¹ • 1`, logarithmic negativity `Real.log 2 > 0`, negativity
   `1 / 2 > 0`, and non-positive partial transpose (`¬(partialTransposeRight ρ_bell).PosSemidef`),
   and
2. the bipartite product state `ρ_prod = diagonal ![1, 0] ⊗ₖ (2⁻¹ : ℝ) • 1` is a density matrix
   with positive semidefinite partial transpose, `negativity = 0`, and `logNegativity = 0`. -/
theorem exists_bellState_and_productState_negativity_witnesses (𝕜 : Type*) [RCLike 𝕜] :
    (let M : Matrix (Fin 2) (Fin 2) 𝕜 :=
        ((1 / Real.sqrt 2 : ℝ) : 𝕜) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)
      let ρ_bell : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 := pureBipartiteState M
      ρ_bell.IsDensityMatrix ∧
        partialTraceRight ρ_bell = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) ∧
        partialTraceLeft ρ_bell = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) ∧
        logNegativity ρ_bell = Real.log 2 ∧ 0 < logNegativity ρ_bell ∧
        negativity ρ_bell = 1 / 2 ∧ 0 < negativity ρ_bell ∧
        ¬(partialTransposeRight ρ_bell).PosSemidef) ∧
    (let σ₀ : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![1, 0]
      let σ₁ : Matrix (Fin 2) (Fin 2) 𝕜 := (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)
      let ρ_prod : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 := σ₀ ⊗ₖ σ₁
      ρ_prod.IsDensityMatrix ∧ (partialTransposeRight ρ_prod).PosSemidef ∧
        negativity ρ_prod = 0 ∧ logNegativity ρ_prod = 0) := by
  let M : Matrix (Fin 2) (Fin 2) 𝕜 :=
    ((1 / Real.sqrt 2 : ℝ) : 𝕜) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)
  let ρ_bell : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 := pureBipartiteState M
  have hMM : M * Mᴴ = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) :=
    bellCoeff_mul_conjTranspose
  have hM_tr : (M * Mᴴ).trace = 1 := by
    rw [hMM, trace_smul, trace_one, RCLike.real_smul_eq_coe_mul, Fintype.card_fin,
      ← RCLike.ofReal_natCast, ← RCLike.ofReal_mul]
    norm_num
  have hρ_bell : ρ_bell.IsDensityMatrix := isDensityMatrix_pureBipartiteState hM_tr
  have hmargR : partialTraceRight ρ_bell = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
    rw [partialTraceRight_pureBipartiteState, hMM]
  have hmargL : partialTraceLeft ρ_bell = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
    have hM_herm : Mᴴ = M := by
      simp [M, conjTranspose_smul, conjTranspose_one]
    rw [partialTraceLeft_pureBipartiteState, hM_herm]
    have hMM' : M * M = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
      simpa only [hM_herm] using hMM
    rw [hMM', transpose_smul, transpose_one]
  have hsqrt_tr : RCLike.re (cfc Real.sqrt (M * Mᴴ)).trace = Real.sqrt (2⁻¹ : ℝ) * 2 := by
    rw [hMM, ← Algebra.algebraMap_eq_smul_one, cfc_algebraMap, Algebra.algebraMap_eq_smul_one,
      trace_smul, trace_one, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul,
      RCLike.natCast_re, Fintype.card_fin]
    norm_num
  have htn : (partialTransposeRight ρ_bell).traceNorm = 2 := by
    rw [traceNorm_partialTransposeRight_pureBipartiteState, hsqrt_tr, mul_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hlog : logNegativity ρ_bell = Real.log 2 := by
    rw [logNegativity_def, htn]
  have hneg : negativity ρ_bell = 1 / 2 := by
    rw [negativity_eq_of_isDensityMatrix hρ_bell, htn]
    norm_num
  have hnot_ppt : ¬(partialTransposeRight ρ_bell).PosSemidef := fun hppt ↦ by
    have h0 := negativity_eq_zero_of_posSemidef_partialTransposeRight hppt
    rw [hneg] at h0
    norm_num at h0
  let σ₀ : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![1, 0]
  let σ₁ : Matrix (Fin 2) (Fin 2) 𝕜 := (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)
  have hσ₀ : σ₀.IsDensityMatrix := by
    refine isDensityMatrix_iff.mpr
      ⟨PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    simp [σ₀, trace_diagonal, Fin.sum_univ_two]
  have hσ₁ : σ₁.IsDensityMatrix := by
    simpa [σ₁] using (isDensityMatrix_inv_card_smul_one (𝕜 := 𝕜) (m := Fin 2))
  refine ⟨⟨hρ_bell, hmargR, hmargL, hlog, ?_, hneg, ?_, hnot_ppt⟩,
    ⟨isDensityMatrix_kronecker hσ₀ hσ₁,
      (PaperLib.Matrix.IsPPT.kronecker hσ₀.posSemidef
        hσ₁.posSemidef).posSemidef_partialTransposeRight,
      negativity_kronecker hσ₀.posSemidef hσ₁.posSemidef,
      logNegativity_kronecker hσ₀ hσ₁⟩⟩
  · change 0 < logNegativity ρ_bell
    rw [hlog]
    exact Real.log_pos (by norm_num)
  · change 0 < negativity ρ_bell
    rw [hneg]
    norm_num

end Witnesses

end Papers.arxiv_2204_03601

end

end
