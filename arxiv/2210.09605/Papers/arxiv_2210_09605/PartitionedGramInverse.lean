module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chelsea L. Miller, Peter J. Smith, Pawel A.
   Dmochowski, "Optimal Phase Design for RIS Channel Estimation", arXiv:2210.09605 (v1),
   https://arxiv.org/abs/2210.09605. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2210_09605.TwoStageProtocol

/-!
# Partitioned Stage 1 Gram Matrix and Noise Covariance Block Inversion

This module formalizes the partitioned $2 \times 2$ block decomposition of the Stage 1 LoS
Gram matrix $\hat{\mathbf{V}}^\dagger \hat{\mathbf{V}}$ and its explicit Schur-complement /
Sherman-Morrison inverse $\mathbf{X} = \rho (\hat{\mathbf{V}}^\dagger \hat{\mathbf{V}})^{-1}$
from Chelsea L. Miller, Peter J. Smith, and Pawel A. Dmochowski, *Optimal Phase Design for RIS
Channel Estimation* (`arXiv:2210.09605v1`). All declarations and proofs hold under standard Lean
axioms.

## Main declarations

* `quadFormVec_eq_dotProduct_mulVec`: Hermitian dot-product representation of `quadFormVec`.
* `gramBlockA`, `gramBlockC`, `gramBlockD`, `conjTranspose_mul_estObsMatrix`,
  `gramBlockA_losChannelBR`, and `gramBlockC_losChannelBR`: partitioned $2 \times 2$ blocks of
  $\rho^{-1} \hat{\mathbf{V}}^\dagger \hat{\mathbf{V}}$ and their rank-one LoS factorizations.
* `gramBlockAInv`, `gramBlockA_losChannelBR_mul_inv`, and
  `gramBlockAInv_mul_gramBlockA_losChannelBR`: explicit inverse of the upper-left LoS Gram
  block $\mathbf{A}$.
* `noiseInvX11`, `noiseInvX21`, `noiseInvX22`, `noiseInvMatrix`, `shermanMorrison_omega`,
  `schurComplementA_losChannelBR`, `schurComplementD_losChannelBR`,
  `gramBlocks_mul_noiseInvMatrix`, and `noiseInvMatrix_mul_gramBlocks`: explicit partitioned
  inverse $\mathbf{X}$ and two-sided block inversion theorems.

## Source correspondence

* Section IV-A, Eqs. (16)–(22) (–
  ): `gramBlockA`, `gramBlockC`, `gramBlockD`,
  `conjTranspose_mul_estObsMatrix`, `noiseInvX11`, `noiseInvX21`, `noiseInvX22`, `noiseInvMatrix`,
  `gramBlocks_mul_noiseInvMatrix`, `noiseInvMatrix_mul_gramBlocks`.

## Formalization Notes

None in the sections formalized by this module.
-/

public section

namespace Papers.arxiv_2210_09605

open scoped BigOperators Matrix ComplexConjugate

/-! ### Outer-Product and Quadratic-Form Algebraic Helpers -/

@[simp] private theorem star_ofReal (r : ℝ) : star (r : ℂ) = (r : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal]

/-- Inner-product representation $\mathbf{v}^\dagger \mathbf{P} \mathbf{v} =
\mathbf{v}^* \cdot (\mathbf{P} \mathbf{v})$ of `quadFormVec`. -/
theorem quadFormVec_eq_dotProduct_mulVec {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℂ) :
    quadFormVec P v = star v ⬝ᵥ P.mulVec v := by
  rw [quadFormVec_def]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem conjTranspose_vecMulVec_star {I J : Type*} (u : I → ℂ) (v : J → ℂ) :
    (Matrix.vecMulVec u (star v)).conjTranspose = Matrix.vecMulVec v (star u) := by
  ext j i; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]

private theorem vecMulVec_star_mul_vecMulVec_star {I J K : Type*} [Fintype J]
    (u : I → ℂ) (v w : J → ℂ) (z : K → ℂ) :
    Matrix.vecMulVec u (star v) * Matrix.vecMulVec w (star z) =
      (∑ j : J, star (v j) * w j) • Matrix.vecMulVec u (star z) := by
  ext i k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [Matrix.vecMulVec_apply, Pi.star_apply]; ring

private theorem conjTranspose_vecMulVec_star_mul_self {M N : ℕ} {aB : Fin M → ℂ}
    (haB : IsUnitModulusVec aB) (omega : Fin N → ℂ) :
    (Matrix.vecMulVec aB (star omega)).conjTranspose * Matrix.vecMulVec aB (star omega) =
      (M : ℂ) • Matrix.vecMulVec omega (star omega) := by
  rw [conjTranspose_vecMulVec_star, vecMulVec_star_mul_vecMulVec_star,
    sum_star_mul_self_of_isUnitModulusVec haB]

private theorem vecMulVec_self_mul_vecMulVec_star {M N : ℕ} {aB : Fin M → ℂ}
    (haB : IsUnitModulusVec aB) (omega : Fin N → ℂ) :
    Matrix.vecMulVec aB (star aB) * Matrix.vecMulVec aB (star omega) =
      (M : ℂ) • Matrix.vecMulVec aB (star omega) := by
  rw [vecMulVec_star_mul_vecMulVec_star, sum_star_mul_self_of_isUnitModulusVec haB]

private theorem vecMulVec_self_mul_self {M : ℕ} {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB) :
    Matrix.vecMulVec aB (star aB) * Matrix.vecMulVec aB (star aB) =
      (M : ℂ) • Matrix.vecMulVec aB (star aB) :=
  vecMulVec_self_mul_vecMulVec_star haB aB

private theorem vecMulVec_star_mul_mul_vecMulVec_star {I K : Type*} {N : ℕ}
    (P : Matrix (Fin N) (Fin N) ℂ) (u : I → ℂ) (omega : Fin N → ℂ) (v : K → ℂ) :
    Matrix.vecMulVec u (star omega) * P * Matrix.vecMulVec omega (star v) =
      quadFormVec P omega • Matrix.vecMulVec u (star v) := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    quadFormVec_def, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- When $\mathbf{P}^\dagger = \mathbf{P}$, the quadratic form $\mathbf{v}^\dagger \mathbf{P}
\mathbf{v}$ is self-conjugate. -/
theorem star_quadFormVec_of_conjTranspose_eq {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ}
    (hP : P.conjTranspose = P) (v : Fin N → ℂ) :
    star (quadFormVec P v) = quadFormVec P v := by
  rw [quadFormVec_def, star_sum]
  simp only [star_sum, star_mul', star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hPik : star (P i k) = P k i := by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hP k) i
  rw [hPik]; ring

/-- When $\boldsymbol{\Omega}^{-1}$ is Hermitian, the Schur scalar $\alpha = \tau_1 -
\boldsymbol{\omega}^\dagger \boldsymbol{\Omega}^{-1} \boldsymbol{\omega}$ is self-conjugate. -/
theorem star_schurScalar_of_conjTranspose_eq {N : ℕ} (tau1 : ℕ) (omega : Fin N → ℂ)
    {OmegaInv : Matrix (Fin N) (Fin N) ℂ} (hHerm : OmegaInv.conjTranspose = OmegaInv) :
    star (schurScalar tau1 omega OmegaInv) = schurScalar tau1 omega OmegaInv := by
  rw [schurScalar_def, star_sub, star_natCast, star_quadFormVec_of_conjTranspose_eq hHerm]

private theorem risSteeringDiag_conj_mul {N : ℕ} {aR : Fin N → ℂ}
    (haR : IsUnitModulusVec aR) (X Y : Matrix (Fin N) (Fin N) ℂ) :
    (risSteeringDiag aR * X * (risSteeringDiag aR).conjTranspose) *
      (risSteeringDiag aR * Y * (risSteeringDiag aR).conjTranspose) =
      risSteeringDiag aR * (X * Y) * (risSteeringDiag aR).conjTranspose := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (risSteeringDiag aR).conjTranspose,
    conjTranspose_mul_risSteeringDiag haR, Matrix.one_mul]

private theorem mul_conjTranspose_risSteeringDiag_mul_triple {M N : ℕ} {aR : Fin N → ℂ}
    (haR : IsUnitModulusVec aR) (X : Matrix (Fin M) (Fin N) ℂ) (Y : Matrix (Fin N) (Fin N) ℂ) :
    X * (risSteeringDiag aR).conjTranspose *
      (risSteeringDiag aR * Y * (risSteeringDiag aR).conjTranspose) =
      X * Y * (risSteeringDiag aR).conjTranspose := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (risSteeringDiag aR).conjTranspose,
    conjTranspose_mul_risSteeringDiag haR, Matrix.one_mul]

private theorem slot_gram_apply {M N tau1 : ℕ} (H1 H2 : Matrix (Fin M) (Fin N) ℂ)
    (Phi : Matrix (Fin N) (Fin tau1) ℂ) (t : Fin tau1) (n1 n2 : Fin N) :
    ((trainingPhaseDiag Phi t).conjTranspose * H1.conjTranspose * H2 *
        trainingPhaseDiag Phi t) n1 n2 =
      ∑ m : Fin M,
        star ((H1 * trainingPhaseDiag Phi t) m n1) * (H2 * trainingPhaseDiag Phi t) m n2 := by
  have hassoc :
      (trainingPhaseDiag Phi t).conjTranspose * H1.conjTranspose * H2 * trainingPhaseDiag Phi t =
        (H1 * trainingPhaseDiag Phi t).conjTranspose * (H2 * trainingPhaseDiag Phi t) := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hassoc, Matrix.mul_apply]; rfl

/-! ### Section IV-A: Gram Matrix Blocks and Rank-One LoS Factorizations -/

/-- Upper-left $N \times N$ Gram block $\mathbf{A} = \sum_{t=1}^{\tau_1}
\boldsymbol{\Psi}_t^\dagger \bar{\mathbf{H}}^{\mathrm{BR}\dagger} \bar{\mathbf{H}}^{\mathrm{BR}}
\boldsymbol{\Psi}_t$ of $\rho^{-1} \hat{\mathbf{V}}^\dagger \hat{\mathbf{V}}$. -/
def gramBlockA {M N tau1 : ℕ} (HbarBR : Matrix (Fin M) (Fin N) ℂ)
    (Phi : Matrix (Fin N) (Fin tau1) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ t : Fin tau1,
    (trainingPhaseDiag Phi t).conjTranspose * HbarBR.conjTranspose * HbarBR *
      trainingPhaseDiag Phi t

theorem gramBlockA_def {M N tau1 : ℕ} (HbarBR : Matrix (Fin M) (Fin N) ℂ)
    (Phi : Matrix (Fin N) (Fin tau1) ℂ) :
    gramBlockA HbarBR Phi =
      ∑ t : Fin tau1, (trainingPhaseDiag Phi t).conjTranspose * HbarBR.conjTranspose * HbarBR *
        trainingPhaseDiag Phi t := by rfl
@[simp] theorem gramBlockA_apply {M N tau1 : ℕ} (HbarBR : Matrix (Fin M) (Fin N) ℂ)
    (Phi : Matrix (Fin N) (Fin tau1) ℂ) (i k : Fin N) :
    gramBlockA HbarBR Phi i k =
      ∑ t : Fin tau1, ((trainingPhaseDiag Phi t).conjTranspose * HbarBR.conjTranspose * HbarBR *
        trainingPhaseDiag Phi t) i k := by
  rw [gramBlockA_def, Matrix.sum_apply]

/-- Lower-left $M \times N$ Gram block $\mathbf{C} = \bar{\mathbf{H}}^{\mathrm{BR}}
\sum_{t=1}^{\tau_1} \boldsymbol{\Psi}_t$ of $\rho^{-1} \hat{\mathbf{V}}^\dagger
\hat{\mathbf{V}}$. -/
def gramBlockC {M N tau1 : ℕ} (HbarBR : Matrix (Fin M) (Fin N) ℂ)
    (Phi : Matrix (Fin N) (Fin tau1) ℂ) : Matrix (Fin M) (Fin N) ℂ :=
  HbarBR * (∑ t : Fin tau1, trainingPhaseDiag Phi t)

theorem gramBlockC_def {M N tau1 : ℕ} (HbarBR : Matrix (Fin M) (Fin N) ℂ)
    (Phi : Matrix (Fin N) (Fin tau1) ℂ) :
    gramBlockC HbarBR Phi = HbarBR * (∑ t : Fin tau1, trainingPhaseDiag Phi t) := by rfl
@[simp] theorem gramBlockC_apply {M N tau1 : ℕ} (HbarBR : Matrix (Fin M) (Fin N) ℂ)
    (Phi : Matrix (Fin N) (Fin tau1) ℂ) (m : Fin M) (n : Fin N) :
    gramBlockC HbarBR Phi m n = HbarBR m n * star (phaseSumVec Phi n) := by
  rw [gramBlockC_def, sum_trainingPhaseDiag, Matrix.mul_diagonal]

/-- Lower-right $M \times M$ Gram block $\mathbf{D} = \tau_1 \mathbf{I}_M$ of
$\rho^{-1} \hat{\mathbf{V}}^\dagger \hat{\mathbf{V}}$. -/
def gramBlockD (M tau1 : ℕ) : Matrix (Fin M) (Fin M) ℂ :=
  (tau1 : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)

theorem gramBlockD_def (M tau1 : ℕ) :
    gramBlockD M tau1 = (tau1 : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by rfl
@[simp] theorem gramBlockD_apply (M tau1 : ℕ) (m1 m2 : Fin M) :
    gramBlockD M tau1 m1 m2 = if m1 = m2 then (tau1 : ℂ) else 0 := by
  simp [gramBlockD_def, Matrix.one_apply]

/-- Partitioned $2 \times 2$ block decomposition $\hat{\mathbf{V}}^\dagger \hat{\mathbf{V}} =
\rho \begin{bmatrix} \mathbf{A} & \mathbf{C}^\dagger \\ \mathbf{C} & \mathbf{D} \end{bmatrix}$ for
$\rho \ge 0$. -/
theorem conjTranspose_mul_estObsMatrix {M N tau1 : ℕ} {rho : ℝ} (hrho : 0 ≤ rho)
    (HbarBR : Matrix (Fin M) (Fin N) ℂ) (Phi : Matrix (Fin N) (Fin tau1) ℂ) :
    (estObsMatrix rho HbarBR Phi).conjTranspose * estObsMatrix rho HbarBR Phi =
      (rho : ℂ) • Matrix.fromBlocks (gramBlockA HbarBR Phi) (gramBlockC HbarBR Phi).conjTranspose
        (gramBlockC HbarBR Phi) (gramBlockD M tau1) := by
  have hsqrt : (↑(Real.sqrt rho) : ℂ) * ↑(Real.sqrt rho) = (rho : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hrho
  ext i j
  cases i with
  | inl n1 =>
    cases j with
    | inl n2 =>
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Matrix.conjTranspose_apply, estObsMatrix_apply_inl, Matrix.smul_apply,
        Matrix.fromBlocks_apply₁₁, gramBlockA_apply, smul_eq_mul, Finset.mul_sum,
        star_mul', star_ofReal, slot_gram_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [← hsqrt]; ring
    | inr m2 =>
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Matrix.conjTranspose_apply, estObsMatrix_apply_inl, estObsMatrix_apply_inr,
        Matrix.smul_apply, Matrix.fromBlocks_apply₁₂, gramBlockC_def, Matrix.mul_sum,
        Matrix.sum_apply, smul_eq_mul, star_sum, Finset.mul_sum, star_mul', star_ofReal]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.sum_eq_single m2 (fun _ _ hx ↦ by simp [hx])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp only [Matrix.one_apply_eq, ← hsqrt]; ring
  | inr m1 =>
    cases j with
    | inl n2 =>
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Matrix.conjTranspose_apply, estObsMatrix_apply_inr, estObsMatrix_apply_inl,
        Matrix.smul_apply, Matrix.fromBlocks_apply₂₁, gramBlockC_def, Matrix.mul_sum,
        Matrix.sum_apply, smul_eq_mul, Finset.mul_sum, star_mul', star_ofReal]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.sum_eq_single m1 (fun _ _ hx ↦ by simp [hx])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp only [Matrix.one_apply_eq, star_one, ← hsqrt]; ring
    | inr m2 =>
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Matrix.conjTranspose_apply, estObsMatrix_apply_inr, Matrix.smul_apply,
        Matrix.fromBlocks_apply₂₂, gramBlockD_def, smul_eq_mul, star_mul', star_ofReal]
      have hinner : ∀ t : Fin tau1,
          (∑ x : Fin M, (↑(Real.sqrt rho) * star ((1 : Matrix (Fin M) (Fin M) ℂ) (t, x).2 m1)) *
            (↑(Real.sqrt rho) * (1 : Matrix (Fin M) (Fin M) ℂ) (t, x).2 m2)) =
            (rho : ℂ) * (1 : Matrix (Fin M) (Fin M) ℂ) m1 m2 := fun t ↦ by
        rw [Finset.sum_eq_single m1 (fun _ _ hx ↦ by simp [hx])
          (fun h ↦ (h (Finset.mem_univ _)).elim), Matrix.one_apply_eq, star_one, ← hsqrt]
        ring
      simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem gramBlockA_losChannelBR {M N tau1 : ℕ} {betaBarBR : ℝ} (hbeta : 0 ≤ betaBarBR)
    {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB) (aR : Fin N → ℂ)
    (Phi : Matrix (Fin N) (Fin tau1) ℂ) :
    gramBlockA (losChannelBR betaBarBR aB aR) Phi =
      ((M : ℂ) * ↑betaBarBR) •
        (risSteeringDiag aR * phaseCorrMatrix Phi * (risSteeringDiag aR).conjTranspose) := by
  ext i k
  rw [gramBlockA_apply, Matrix.smul_apply, smul_eq_mul, conjTranspose_risSteeringDiag,
    risSteeringDiag_def, Matrix.mul_diagonal, Matrix.diagonal_mul, phaseCorrMatrix_apply,
    Pi.star_apply, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Matrix.mul_assoc (trainingPhaseDiag Phi t).conjTranspose, conjTranspose_trainingPhaseDiag,
    trainingPhaseDiag_def, Matrix.mul_diagonal, Matrix.diagonal_mul, trainingPhaseCol_apply,
    conjTranspose_mul_losChannelBR hbeta haB aR i k]
  ring

theorem gramBlockC_losChannelBR {M N tau1 : ℕ} (betaBarBR : ℝ)
    (aB : Fin M → ℂ) (aR : Fin N → ℂ) (Phi : Matrix (Fin N) (Fin tau1) ℂ) :
    gramBlockC (losChannelBR betaBarBR aB aR) Phi =
      (↑(Real.sqrt betaBarBR) : ℂ) •
        (Matrix.vecMulVec aB (star (phaseSumVec Phi)) * (risSteeringDiag aR).conjTranspose) := by
  ext m n
  simp only [gramBlockC_apply, conjTranspose_risSteeringDiag, Matrix.smul_apply,
    Matrix.mul_diagonal, losChannelBR_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul]
  ring

/-- Explicit inverse $\mathbf{A}^{-1} = (M \bar{\beta}^{\mathrm{BR}})^{-1}
\mathbf{A}^{\mathrm{R}} \boldsymbol{\Omega}^{-1} \mathbf{A}^{\mathrm{R}\dagger}$ of the upper-left
LoS Gram block $\mathbf{A}$. -/
noncomputable def gramBlockAInv {N : ℕ} (M : ℕ) (betaBarBR : ℝ) (aR : Fin N → ℂ)
    (OmegaInv : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ((M : ℂ) * ↑betaBarBR)⁻¹ • (risSteeringDiag aR * OmegaInv * (risSteeringDiag aR).conjTranspose)

theorem gramBlockAInv_def {N : ℕ} (M : ℕ) (betaBarBR : ℝ) (aR : Fin N → ℂ)
    (OmegaInv : Matrix (Fin N) (Fin N) ℂ) :
    gramBlockAInv M betaBarBR aR OmegaInv =
      ((M : ℂ) * ↑betaBarBR)⁻¹ •
        (risSteeringDiag aR * OmegaInv * (risSteeringDiag aR).conjTranspose) := by rfl

theorem gramBlockA_losChannelBR_mul_inv {M N tau1 : ℕ} (hM : M ≠ 0) {betaBarBR : ℝ}
    (hbeta : 0 < betaBarBR) {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB)
    {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR) (Phi : Matrix (Fin N) (Fin tau1) ℂ)
    (OmegaInv : Matrix (Fin N) (Fin N) ℂ) (hOmega : phaseCorrMatrix Phi * OmegaInv = 1) :
    gramBlockA (losChannelBR betaBarBR aB aR) Phi *
      gramBlockAInv M betaBarBR aR OmegaInv = 1 := by
  have hprod : (M : ℂ) * ↑betaBarBR ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hM) (by exact_mod_cast ne_of_gt hbeta)
  rw [gramBlockA_losChannelBR (le_of_lt hbeta) haB, gramBlockAInv_def, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hprod, one_smul, risSteeringDiag_conj_mul haR,
    hOmega, Matrix.mul_one, risSteeringDiag_mul_conjTranspose haR]

theorem gramBlockAInv_mul_gramBlockA_losChannelBR {M N tau1 : ℕ} (hM : M ≠ 0) {betaBarBR : ℝ}
    (hbeta : 0 < betaBarBR) {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB)
    {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR) (Phi : Matrix (Fin N) (Fin tau1) ℂ)
    (OmegaInv : Matrix (Fin N) (Fin N) ℂ) (hOmega : OmegaInv * phaseCorrMatrix Phi = 1) :
    gramBlockAInv M betaBarBR aR OmegaInv *
      gramBlockA (losChannelBR betaBarBR aB aR) Phi = 1 :=
  mul_eq_one_comm.mp
    (gramBlockA_losChannelBR_mul_inv hM hbeta haB haR Phi OmegaInv (mul_eq_one_comm.mp hOmega))

/-! ### Section IV-A: Partitioned Inverse Blocks and Sherman-Morrison Inversion Theorems -/

/-- Upper-left $N \times N$ block $\mathbf{X}_{11} = (M \bar{\beta}^{\mathrm{BR}})^{-1}
[\mathbf{A}^{\mathrm{R}} \boldsymbol{\Omega}^{-1} \mathbf{A}^{\mathrm{R}\dagger} +
\alpha^{-1} \mathbf{A}^{\mathrm{R}} \boldsymbol{\Omega}^{-1} \boldsymbol{\omega}
\boldsymbol{\omega}^\dagger \boldsymbol{\Omega}^{-1} \mathbf{A}^{\mathrm{R}\dagger}]$ of
$\mathbf{X} = \rho (\hat{\mathbf{V}}^\dagger \hat{\mathbf{V}})^{-1}$. -/
noncomputable def noiseInvX11 {N : ℕ} (M : ℕ) (betaBarBR : ℝ) (aR : Fin N → ℂ)
    (OmegaInv : Matrix (Fin N) (Fin N) ℂ) (omega : Fin N → ℂ) (alpha : ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ((M : ℂ) * ↑betaBarBR)⁻¹ • (risSteeringDiag aR * OmegaInv * (risSteeringDiag aR).conjTranspose +
    alpha⁻¹ • (risSteeringDiag aR * OmegaInv * Matrix.vecMulVec omega (star omega) * OmegaInv *
      (risSteeringDiag aR).conjTranspose))

theorem noiseInvX11_def {N : ℕ} (M : ℕ) (betaBarBR : ℝ) (aR : Fin N → ℂ)
    (OmegaInv : Matrix (Fin N) (Fin N) ℂ) (omega : Fin N → ℂ) (alpha : ℂ) :
    noiseInvX11 M betaBarBR aR OmegaInv omega alpha =
      ((M : ℂ) * ↑betaBarBR)⁻¹ •
        (risSteeringDiag aR * OmegaInv * (risSteeringDiag aR).conjTranspose +
          alpha⁻¹ • (risSteeringDiag aR * OmegaInv * Matrix.vecMulVec omega (star omega) *
            OmegaInv * (risSteeringDiag aR).conjTranspose)) := by rfl

/-- Lower-left $M \times N$ block $\mathbf{X}_{21} =
-(\alpha M \sqrt{\bar{\beta}^{\mathrm{BR}}})^{-1} \mathbf{a}^{\mathrm{B}}
\boldsymbol{\omega}^\dagger \boldsymbol{\Omega}^{-1} \mathbf{A}^{\mathrm{R}\dagger}$ of
$\mathbf{X} = \rho (\hat{\mathbf{V}}^\dagger \hat{\mathbf{V}})^{-1}$. -/
noncomputable def noiseInvX21 {M N : ℕ} (betaBarBR : ℝ) (aB : Fin M → ℂ) (aR : Fin N → ℂ)
    (OmegaInv : Matrix (Fin N) (Fin N) ℂ) (omega : Fin N → ℂ) (alpha : ℂ) :
    Matrix (Fin M) (Fin N) ℂ :=
  -(alpha * (M : ℂ) * ↑(Real.sqrt betaBarBR))⁻¹ •
    (Matrix.vecMulVec aB (star omega) * OmegaInv * (risSteeringDiag aR).conjTranspose)

theorem noiseInvX21_def {M N : ℕ} (betaBarBR : ℝ) (aB : Fin M → ℂ) (aR : Fin N → ℂ)
    (OmegaInv : Matrix (Fin N) (Fin N) ℂ) (omega : Fin N → ℂ) (alpha : ℂ) :
    noiseInvX21 betaBarBR aB aR OmegaInv omega alpha =
      -(alpha * (M : ℂ) * ↑(Real.sqrt betaBarBR))⁻¹ •
        (Matrix.vecMulVec aB (star omega) * OmegaInv *
          (risSteeringDiag aR).conjTranspose) := by rfl

theorem sq_noiseInvX21_denom {betaBarBR : ℝ} (hbeta : 0 ≤ betaBarBR) (alpha : ℂ) (M : ℕ) :
    (alpha * (M : ℂ) * ↑(Real.sqrt betaBarBR)) ^ 2 = alpha ^ 2 * (M : ℂ) ^ 2 * ↑betaBarBR := by
  have hsqrt : (↑(Real.sqrt betaBarBR) : ℂ) ^ 2 = ↑betaBarBR := by
    rw [sq]; exact_mod_cast Real.mul_self_sqrt hbeta
  calc (alpha * (M : ℂ) * ↑(Real.sqrt betaBarBR)) ^ 2
    _ = alpha ^ 2 * (M : ℂ) ^ 2 * (↑(Real.sqrt betaBarBR) : ℂ) ^ 2 := by ring
    _ = alpha ^ 2 * (M : ℂ) ^ 2 * ↑betaBarBR := by rw [hsqrt]

/-- Lower-right $M \times M$ block $\mathbf{X}_{22} = \tau_1^{-1} [\mathbf{I}_M +
(\boldsymbol{\omega}^\dagger \boldsymbol{\Omega}^{-1} \boldsymbol{\omega} / (M \alpha))
\mathbf{a}^{\mathrm{B}} \mathbf{a}^{\mathrm{B}\dagger}]$ of
$\mathbf{X} = \rho (\hat{\mathbf{V}}^\dagger \hat{\mathbf{V}})^{-1}$. -/
noncomputable def noiseInvX22 {M N : ℕ} (tau1 : ℕ) (aB : Fin M → ℂ)
    (OmegaInv : Matrix (Fin N) (Fin N) ℂ) (omega : Fin N → ℂ) (alpha : ℂ) :
    Matrix (Fin M) (Fin M) ℂ :=
  (tau1 : ℂ)⁻¹ • ((1 : Matrix (Fin M) (Fin M) ℂ) +
    (quadFormVec OmegaInv omega / ((M : ℂ) * alpha)) • Matrix.vecMulVec aB (star aB))

theorem noiseInvX22_def {M N : ℕ} (tau1 : ℕ) (aB : Fin M → ℂ)
    (OmegaInv : Matrix (Fin N) (Fin N) ℂ) (omega : Fin N → ℂ) (alpha : ℂ) :
    noiseInvX22 tau1 aB OmegaInv omega alpha =
      (tau1 : ℂ)⁻¹ • ((1 : Matrix (Fin M) (Fin M) ℂ) +
        (quadFormVec OmegaInv omega / ((M : ℂ) * alpha)) •
          Matrix.vecMulVec aB (star aB)) := by rfl

/-- Full $(N + M) \times (N + M)$ partitioned inverse matrix $\mathbf{X} =
\begin{bmatrix} \mathbf{X}_{11} & \mathbf{X}_{21}^\dagger \\ \mathbf{X}_{21} & \mathbf{X}_{22}
\end{bmatrix}$. -/
noncomputable def noiseInvMatrix {M N : ℕ} (tau1 : ℕ) (betaBarBR : ℝ)
    (aB : Fin M → ℂ) (aR : Fin N → ℂ) (OmegaInv : Matrix (Fin N) (Fin N) ℂ)
    (omega : Fin N → ℂ) (alpha : ℂ) : Matrix (Fin N ⊕ Fin M) (Fin N ⊕ Fin M) ℂ :=
  Matrix.fromBlocks (noiseInvX11 M betaBarBR aR OmegaInv omega alpha)
    (noiseInvX21 betaBarBR aB aR OmegaInv omega alpha).conjTranspose
    (noiseInvX21 betaBarBR aB aR OmegaInv omega alpha)
    (noiseInvX22 tau1 aB OmegaInv omega alpha)

theorem noiseInvMatrix_def {M N : ℕ} (tau1 : ℕ) (betaBarBR : ℝ)
    (aB : Fin M → ℂ) (aR : Fin N → ℂ) (OmegaInv : Matrix (Fin N) (Fin N) ℂ)
    (omega : Fin N → ℂ) (alpha : ℂ) :
    noiseInvMatrix tau1 betaBarBR aB aR OmegaInv omega alpha =
      Matrix.fromBlocks (noiseInvX11 M betaBarBR aR OmegaInv omega alpha)
        (noiseInvX21 betaBarBR aB aR OmegaInv omega alpha).conjTranspose
        (noiseInvX21 betaBarBR aB aR OmegaInv omega alpha)
        (noiseInvX22 tau1 aB OmegaInv omega alpha) := by rfl

@[simp] theorem noiseInvX21_zero_omega {M N : ℕ} (betaBarBR : ℝ) (aB : Fin M → ℂ) (aR : Fin N → ℂ)
    (OmegaInv : Matrix (Fin N) (Fin N) ℂ) (alpha : ℂ) :
    noiseInvX21 betaBarBR aB aR OmegaInv 0 alpha = 0 := by
  ext m n; simp [noiseInvX21_def]

/-- Right Sherman-Morrison rank-one inversion identity on `Matrix.vecMulVec`. -/
theorem shermanMorrison_omega {N : ℕ} {tau1 : ℕ} (htau1 : tau1 ≠ 0)
    (Omega OmegaInv : Matrix (Fin N) (Fin N) ℂ) (hOmega : Omega * OmegaInv = 1)
    (omega : Fin N → ℂ) (halpha : schurScalar tau1 omega OmegaInv ≠ 0) :
    (Omega - (tau1 : ℂ)⁻¹ • Matrix.vecMulVec omega (star omega)) *
      (OmegaInv + (schurScalar tau1 omega OmegaInv)⁻¹ •
        (OmegaInv * Matrix.vecMulVec omega (star omega) * OmegaInv)) = 1 := by
  have htau1C : (tau1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr htau1
  have hq : quadFormVec OmegaInv omega = (tau1 : ℂ) - schurScalar tau1 omega OmegaInv := by
    simp [schurScalar_def]
  have h1 : Omega * (OmegaInv * Matrix.vecMulVec omega (star omega) * OmegaInv) =
      Matrix.vecMulVec omega (star omega) * OmegaInv := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hOmega, Matrix.one_mul]
  have h2 : Matrix.vecMulVec omega (star omega) *
      (OmegaInv * Matrix.vecMulVec omega (star omega) * OmegaInv) =
      quadFormVec OmegaInv omega • (Matrix.vecMulVec omega (star omega) * OmegaInv) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, vecMulVec_star_mul_mul_vecMulVec_star,
      Matrix.smul_mul]
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, hOmega, h1, h2,
    smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hq]; field_simp; ring

theorem shermanMorrison_omega_left {N : ℕ} {tau1 : ℕ} (htau1 : tau1 ≠ 0)
    (Omega OmegaInv : Matrix (Fin N) (Fin N) ℂ) (hOmega : OmegaInv * Omega = 1)
    (omega : Fin N → ℂ) (halpha : schurScalar tau1 omega OmegaInv ≠ 0) :
    (OmegaInv + (schurScalar tau1 omega OmegaInv)⁻¹ •
        (OmegaInv * Matrix.vecMulVec omega (star omega) * OmegaInv)) *
      (Omega - (tau1 : ℂ)⁻¹ • Matrix.vecMulVec omega (star omega)) = 1 :=
  mul_eq_one_comm.mp (shermanMorrison_omega htau1 Omega OmegaInv (mul_eq_one_comm.mp hOmega)
    omega halpha)

theorem schurComplementA_losChannelBR {M N tau1 : ℕ} {betaBarBR : ℝ} (hbeta : 0 ≤ betaBarBR)
    {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB) (aR : Fin N → ℂ)
    (Phi : Matrix (Fin N) (Fin tau1) ℂ) :
    gramBlockA (losChannelBR betaBarBR aB aR) Phi -
        (gramBlockC (losChannelBR betaBarBR aB aR) Phi).conjTranspose *
          ((tau1 : ℂ)⁻¹ • (1 : Matrix (Fin M) (Fin M) ℂ)) *
          gramBlockC (losChannelBR betaBarBR aB aR) Phi =
      ((M : ℂ) * ↑betaBarBR) •
        (risSteeringDiag aR *
          (phaseCorrMatrix Phi -
            (tau1 : ℂ)⁻¹ • Matrix.vecMulVec (phaseSumVec Phi) (star (phaseSumVec Phi))) *
          (risSteeringDiag aR).conjTranspose) := by
  have hsqrt : (↑(Real.sqrt betaBarBR) : ℂ) * ↑(Real.sqrt betaBarBR) = ↑betaBarBR := by
    exact_mod_cast Real.mul_self_sqrt hbeta
  set omega := phaseSumVec Phi
  have hC : (gramBlockC (losChannelBR betaBarBR aB aR) Phi).conjTranspose *
      ((tau1 : ℂ)⁻¹ • (1 : Matrix (Fin M) (Fin M) ℂ)) *
      gramBlockC (losChannelBR betaBarBR aB aR) Phi =
      ((M : ℂ) * ↑betaBarBR) • (risSteeringDiag aR *
        ((tau1 : ℂ)⁻¹ • Matrix.vecMulVec omega (star omega)) *
        (risSteeringDiag aR).conjTranspose) := by
    rw [gramBlockC_losChannelBR, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, star_ofReal]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
    rw [Matrix.mul_assoc (risSteeringDiag aR),
      ← Matrix.mul_assoc (Matrix.vecMulVec aB (star omega)).conjTranspose,
      conjTranspose_vecMulVec_star_mul_self haB, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc, smul_smul]
    congr 1; rw [← hsqrt]; ring
  rw [gramBlockA_losChannelBR hbeta haB, hC, ← smul_sub, ← Matrix.sub_mul, ← Matrix.mul_sub]

private theorem noiseInvX11_factor {N : ℕ} (aR : Fin N → ℂ)
    (OmegaInv : Matrix (Fin N) (Fin N) ℂ) (omega : Fin N → ℂ) (alpha : ℂ) :
    risSteeringDiag aR * OmegaInv * (risSteeringDiag aR).conjTranspose +
        alpha⁻¹ • (risSteeringDiag aR * OmegaInv * Matrix.vecMulVec omega (star omega) *
          OmegaInv * (risSteeringDiag aR).conjTranspose) =
      risSteeringDiag aR * (OmegaInv + alpha⁻¹ • (OmegaInv * Matrix.vecMulVec omega (star omega) *
        OmegaInv)) * (risSteeringDiag aR).conjTranspose := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

theorem schurComplement_mul_noiseInvX11 {M N tau1 : ℕ} (hM : M ≠ 0) (htau1 : tau1 ≠ 0)
    {betaBarBR : ℝ} (hbeta : 0 < betaBarBR) {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB)
    {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR) (Phi : Matrix (Fin N) (Fin tau1) ℂ)
    (OmegaInv : Matrix (Fin N) (Fin N) ℂ) (hOmega : phaseCorrMatrix Phi * OmegaInv = 1)
    (halpha : schurScalar tau1 (phaseSumVec Phi) OmegaInv ≠ 0) :
    (gramBlockA (losChannelBR betaBarBR aB aR) Phi -
        (gramBlockC (losChannelBR betaBarBR aB aR) Phi).conjTranspose *
          ((tau1 : ℂ)⁻¹ • (1 : Matrix (Fin M) (Fin M) ℂ)) *
          gramBlockC (losChannelBR betaBarBR aB aR) Phi) *
      noiseInvX11 M betaBarBR aR OmegaInv (phaseSumVec Phi)
        (schurScalar tau1 (phaseSumVec Phi) OmegaInv) = 1 := by
  have hprod : (M : ℂ) * ↑betaBarBR ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hM) (by exact_mod_cast ne_of_gt hbeta)
  rw [schurComplementA_losChannelBR (le_of_lt hbeta) haB, noiseInvX11_def, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hprod, one_smul, noiseInvX11_factor,
    risSteeringDiag_conj_mul haR,
    shermanMorrison_omega htau1 (phaseCorrMatrix Phi) OmegaInv hOmega (phaseSumVec Phi) halpha,
    Matrix.mul_one, risSteeringDiag_mul_conjTranspose haR]

theorem noiseInvX11_mul_schurComplement {M N tau1 : ℕ} (hM : M ≠ 0) (htau1 : tau1 ≠ 0)
    {betaBarBR : ℝ} (hbeta : 0 < betaBarBR) {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB)
    {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR) (Phi : Matrix (Fin N) (Fin tau1) ℂ)
    (OmegaInv : Matrix (Fin N) (Fin N) ℂ) (hOmega : OmegaInv * phaseCorrMatrix Phi = 1)
    (halpha : schurScalar tau1 (phaseSumVec Phi) OmegaInv ≠ 0) :
    noiseInvX11 M betaBarBR aR OmegaInv (phaseSumVec Phi)
        (schurScalar tau1 (phaseSumVec Phi) OmegaInv) *
      (gramBlockA (losChannelBR betaBarBR aB aR) Phi -
        (gramBlockC (losChannelBR betaBarBR aB aR) Phi).conjTranspose *
          ((tau1 : ℂ)⁻¹ • (1 : Matrix (Fin M) (Fin M) ℂ)) *
          gramBlockC (losChannelBR betaBarBR aB aR) Phi) = 1 :=
  mul_eq_one_comm.mp
    (schurComplement_mul_noiseInvX11 hM htau1 hbeta haB haR Phi OmegaInv
      (mul_eq_one_comm.mp hOmega) halpha)

theorem schurComplementD_losChannelBR {M N tau1 : ℕ} {betaBarBR : ℝ} (hbeta : 0 < betaBarBR)
    (aB : Fin M → ℂ) {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR)
    (Phi : Matrix (Fin N) (Fin tau1) ℂ) (OmegaInv : Matrix (Fin N) (Fin N) ℂ) :
    gramBlockD M tau1 - gramBlockC (losChannelBR betaBarBR aB aR) Phi *
        gramBlockAInv M betaBarBR aR OmegaInv *
        (gramBlockC (losChannelBR betaBarBR aB aR) Phi).conjTranspose =
      (tau1 : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) -
        (quadFormVec OmegaInv (phaseSumVec Phi) / (M : ℂ)) • Matrix.vecMulVec aB (star aB) := by
  have hsqrtC : (↑(Real.sqrt betaBarBR) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hbeta)
  have hsqrt : (↑(Real.sqrt betaBarBR) : ℂ) * ↑(Real.sqrt betaBarBR) = ↑betaBarBR := by
    exact_mod_cast Real.mul_self_sqrt (le_of_lt hbeta)
  rw [gramBlockD_def]; congr 1
  rw [gramBlockC_losChannelBR, gramBlockAInv_def, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, star_ofReal]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_conjTranspose_risSteeringDiag_mul_triple haR]
  rw [Matrix.mul_assoc _ (risSteeringDiag aR).conjTranspose,
    ← Matrix.mul_assoc (risSteeringDiag aR).conjTranspose,
    conjTranspose_mul_risSteeringDiag haR, Matrix.one_mul, conjTranspose_vecMulVec_star,
    vecMulVec_star_mul_mul_vecMulVec_star, smul_smul]
  congr 1; rw [← hsqrt]; field_simp

theorem noiseInvX22_mul_schurComplement {M N tau1 : ℕ} (hM : M ≠ 0) (htau1 : tau1 ≠ 0)
    {betaBarBR : ℝ} (hbeta : 0 < betaBarBR) {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB)
    {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR) (Phi : Matrix (Fin N) (Fin tau1) ℂ)
    (OmegaInv : Matrix (Fin N) (Fin N) ℂ)
    (halpha : schurScalar tau1 (phaseSumVec Phi) OmegaInv ≠ 0) :
    noiseInvX22 tau1 aB OmegaInv (phaseSumVec Phi) (schurScalar tau1 (phaseSumVec Phi) OmegaInv) *
      (gramBlockD M tau1 - gramBlockC (losChannelBR betaBarBR aB aR) Phi *
        gramBlockAInv M betaBarBR aR OmegaInv *
        (gramBlockC (losChannelBR betaBarBR aB aR) Phi).conjTranspose) = 1 := by
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have htau1C : (tau1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr htau1
  have hq : quadFormVec OmegaInv (phaseSumVec Phi) =
      (tau1 : ℂ) - schurScalar tau1 (phaseSumVec Phi) OmegaInv := by simp [schurScalar_def]
  rw [schurComplementD_losChannelBR hbeta aB haR Phi OmegaInv, noiseInvX22_def]
  simp only [Matrix.smul_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, vecMulVec_self_mul_self haB, smul_add, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hq]; field_simp; ring

theorem schurComplement_mul_noiseInvX22 {M N tau1 : ℕ} (hM : M ≠ 0) (htau1 : tau1 ≠ 0)
    {betaBarBR : ℝ} (hbeta : 0 < betaBarBR) {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB)
    {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR) (Phi : Matrix (Fin N) (Fin tau1) ℂ)
    (OmegaInv : Matrix (Fin N) (Fin N) ℂ)
    (halpha : schurScalar tau1 (phaseSumVec Phi) OmegaInv ≠ 0) :
    (gramBlockD M tau1 - gramBlockC (losChannelBR betaBarBR aB aR) Phi *
        gramBlockAInv M betaBarBR aR OmegaInv *
        (gramBlockC (losChannelBR betaBarBR aB aR) Phi).conjTranspose) *
      noiseInvX22 tau1 aB OmegaInv (phaseSumVec Phi)
        (schurScalar tau1 (phaseSumVec Phi) OmegaInv) = 1 :=
  mul_eq_one_comm.mp (noiseInvX22_mul_schurComplement hM htau1 hbeta haB haR Phi OmegaInv halpha)

theorem noiseInvX21_eq_neg_invD_mul_C_mul_X11 {M N tau1 : ℕ} (hM : M ≠ 0) (htau1 : tau1 ≠ 0)
    {betaBarBR : ℝ} (hbeta : 0 < betaBarBR) (aB : Fin M → ℂ) {aR : Fin N → ℂ}
    (haR : IsUnitModulusVec aR) (Phi : Matrix (Fin N) (Fin tau1) ℂ)
    (OmegaInv : Matrix (Fin N) (Fin N) ℂ)
    (halpha : schurScalar tau1 (phaseSumVec Phi) OmegaInv ≠ 0) :
    noiseInvX21 betaBarBR aB aR OmegaInv (phaseSumVec Phi)
        (schurScalar tau1 (phaseSumVec Phi) OmegaInv) =
      -((tau1 : ℂ)⁻¹ • (gramBlockC (losChannelBR betaBarBR aB aR) Phi *
        noiseInvX11 M betaBarBR aR OmegaInv (phaseSumVec Phi)
          (schurScalar tau1 (phaseSumVec Phi) OmegaInv))) := by
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have htau1C : (tau1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr htau1
  have hsqrtC : (↑(Real.sqrt betaBarBR) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hbeta)
  have hsqrt : (↑(Real.sqrt betaBarBR) : ℂ) * ↑(Real.sqrt betaBarBR) = ↑betaBarBR := by
    exact_mod_cast Real.mul_self_sqrt (le_of_lt hbeta)
  rw [gramBlockC_losChannelBR, noiseInvX11_def, noiseInvX21_def]
  set omega := phaseSumVec Phi
  have hq : quadFormVec OmegaInv omega = (tau1 : ℂ) - schurScalar tau1 omega OmegaInv := by
    simp [schurScalar_def]
  have hterm2 : Matrix.vecMulVec aB (star omega) * (risSteeringDiag aR).conjTranspose *
      (risSteeringDiag aR * OmegaInv * Matrix.vecMulVec omega (star omega) * OmegaInv *
        (risSteeringDiag aR).conjTranspose) =
      quadFormVec OmegaInv omega •
        (Matrix.vecMulVec aB (star omega) * OmegaInv * (risSteeringDiag aR).conjTranspose) := by
    have hassoc : Matrix.vecMulVec aB (star omega) * (risSteeringDiag aR).conjTranspose *
        (risSteeringDiag aR * OmegaInv * Matrix.vecMulVec omega (star omega) * OmegaInv *
          (risSteeringDiag aR).conjTranspose) =
        (Matrix.vecMulVec aB (star omega) *
          ((risSteeringDiag aR).conjTranspose * risSteeringDiag aR) *
          OmegaInv * Matrix.vecMulVec omega (star omega)) *
          OmegaInv * (risSteeringDiag aR).conjTranspose := by simp only [Matrix.mul_assoc]
    rw [hassoc, conjTranspose_mul_risSteeringDiag haR, Matrix.mul_one,
      vecMulVec_star_mul_mul_vecMulVec_star, Matrix.smul_mul, Matrix.smul_mul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add,
    mul_conjTranspose_risSteeringDiag_mul_triple haR, hterm2, smul_add, smul_smul]
  rw [← add_smul, ← neg_smul]; congr 1; rw [hq, ← hsqrt]; field_simp; ring

theorem noiseInvX21_eq_neg_X22_mul_C_mul_invA {M N tau1 : ℕ} (hM : M ≠ 0) (htau1 : tau1 ≠ 0)
    {betaBarBR : ℝ} (hbeta : 0 < betaBarBR) {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB)
    {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR) (Phi : Matrix (Fin N) (Fin tau1) ℂ)
    (OmegaInv : Matrix (Fin N) (Fin N) ℂ)
    (halpha : schurScalar tau1 (phaseSumVec Phi) OmegaInv ≠ 0) :
    noiseInvX21 betaBarBR aB aR OmegaInv (phaseSumVec Phi)
        (schurScalar tau1 (phaseSumVec Phi) OmegaInv) =
      -(noiseInvX22 tau1 aB OmegaInv (phaseSumVec Phi)
          (schurScalar tau1 (phaseSumVec Phi) OmegaInv) *
        gramBlockC (losChannelBR betaBarBR aB aR) Phi *
        gramBlockAInv M betaBarBR aR OmegaInv) := by
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have htau1C : (tau1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr htau1
  have hsqrtC : (↑(Real.sqrt betaBarBR) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hbeta)
  have hsqrt : (↑(Real.sqrt betaBarBR) : ℂ) * ↑(Real.sqrt betaBarBR) = ↑betaBarBR := by
    exact_mod_cast Real.mul_self_sqrt (le_of_lt hbeta)
  set omega := phaseSumVec Phi
  have hq : quadFormVec OmegaInv omega = (tau1 : ℂ) - schurScalar tau1 omega OmegaInv := by
    simp [schurScalar_def]
  have hCA :
      gramBlockC (losChannelBR betaBarBR aB aR) Phi * gramBlockAInv M betaBarBR aR OmegaInv =
        (↑(Real.sqrt betaBarBR) * ((M : ℂ) * ↑betaBarBR)⁻¹) •
          (Matrix.vecMulVec aB (star omega) * OmegaInv * (risSteeringDiag aR).conjTranspose) := by
    rw [gramBlockC_losChannelBR, gramBlockAInv_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_conjTranspose_risSteeringDiag_mul_triple haR]
  have houter : Matrix.vecMulVec aB (star aB) *
      (Matrix.vecMulVec aB (star omega) * OmegaInv * (risSteeringDiag aR).conjTranspose) =
      (M : ℂ) • (Matrix.vecMulVec aB (star omega) * OmegaInv *
        (risSteeringDiag aR).conjTranspose) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, vecMulVec_self_mul_vecMulVec_star haB,
      Matrix.smul_mul, Matrix.smul_mul]
  rw [Matrix.mul_assoc, hCA, noiseInvX22_def, noiseInvX21_def]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.one_mul, houter,
    smul_add, smul_smul]
  rw [← add_smul, ← neg_smul]; congr 1; rw [hq, ← hsqrt]; field_simp; ring

/-- Hermitian symmetry of `noiseInvX22` when $\boldsymbol{\Omega}^{-1}$ is Hermitian and
$\alpha$ is self-conjugate. -/
theorem conjTranspose_noiseInvX22 {M N : ℕ} (tau1 : ℕ) (aB : Fin M → ℂ)
    {OmegaInv : Matrix (Fin N) (Fin N) ℂ} (hHerm : OmegaInv.conjTranspose = OmegaInv)
    (omega : Fin N → ℂ) {alpha : ℂ} (halpha : star alpha = alpha) :
    (noiseInvX22 tau1 aB OmegaInv omega alpha).conjTranspose =
      noiseInvX22 tau1 aB OmegaInv omega alpha := by
  rw [noiseInvX22_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, conjTranspose_vecMulVec_star]
  have hq := star_quadFormVec_of_conjTranspose_eq hHerm omega
  simp only [star_inv₀, star_div₀, star_mul', star_natCast, hq, halpha]

/-- Conjugate transpose of the off-diagonal inverse block $\mathbf{X}_{21}$. -/
theorem conjTranspose_noiseInvX21 {M N : ℕ} (betaBarBR : ℝ) (aB : Fin M → ℂ)
    (aR : Fin N → ℂ) {OmegaInv : Matrix (Fin N) (Fin N) ℂ}
    (hHerm : OmegaInv.conjTranspose = OmegaInv) (omega : Fin N → ℂ)
    {alpha : ℂ} (halpha : star alpha = alpha) :
    (noiseInvX21 betaBarBR aB aR OmegaInv omega alpha).conjTranspose =
      -(alpha * (M : ℂ) * ↑(Real.sqrt betaBarBR))⁻¹ •
        (risSteeringDiag aR * OmegaInv * Matrix.vecMulVec omega (star aB)) := by
  rw [noiseInvX21_def, Matrix.conjTranspose_smul]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    conjTranspose_vecMulVec_star, hHerm, Matrix.mul_assoc, star_neg, star_inv₀, star_mul',
    star_natCast, star_ofReal, halpha]

/-- Full $2 \times 2$ partitioned right-inverse theorem:
$\begin{bmatrix} \mathbf{A} & \mathbf{C}^\dagger \\ \mathbf{C} & \mathbf{D} \end{bmatrix}
\mathbf{X} = \mathbf{I}_{N+M}$. -/
theorem gramBlocks_mul_noiseInvMatrix {M N tau1 : ℕ} (hM : M ≠ 0) (htau1 : tau1 ≠ 0)
    {betaBarBR : ℝ} (hbeta : 0 < betaBarBR) {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB)
    {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR) (Phi : Matrix (Fin N) (Fin tau1) ℂ)
    {OmegaInv : Matrix (Fin N) (Fin N) ℂ} (hOmegaR : phaseCorrMatrix Phi * OmegaInv = 1)
    (hHerm : OmegaInv.conjTranspose = OmegaInv)
    (halpha : schurScalar tau1 (phaseSumVec Phi) OmegaInv ≠ 0) :
    Matrix.fromBlocks (gramBlockA (losChannelBR betaBarBR aB aR) Phi)
        (gramBlockC (losChannelBR betaBarBR aB aR) Phi).conjTranspose
        (gramBlockC (losChannelBR betaBarBR aB aR) Phi) (gramBlockD M tau1) *
      noiseInvMatrix tau1 betaBarBR aB aR OmegaInv (phaseSumVec Phi)
        (schurScalar tau1 (phaseSumVec Phi) OmegaInv) = 1 := by
  have htau1C : (tau1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr htau1
  set A := gramBlockA (losChannelBR betaBarBR aB aR) Phi
  set C := gramBlockC (losChannelBR betaBarBR aB aR) Phi
  set D := gramBlockD M tau1; set omega := phaseSumVec Phi
  set alpha := schurScalar tau1 omega OmegaInv
  set X11 := noiseInvX11 M betaBarBR aR OmegaInv omega alpha
  set X21 := noiseInvX21 betaBarBR aB aR OmegaInv omega alpha
  set X22 := noiseInvX22 tau1 aB OmegaInv omega alpha
  set AInv := gramBlockAInv M betaBarBR aR OmegaInv
  have hstarAlpha : star alpha = alpha := star_schurScalar_of_conjTranspose_eq tau1 omega hHerm
  have hX21_1 : X21 = -((tau1 : ℂ)⁻¹ • (C * X11)) :=
    noiseInvX21_eq_neg_invD_mul_C_mul_X11 hM htau1 hbeta aB haR Phi OmegaInv halpha
  have hX21_2 : X21 = -(X22 * C * AInv) :=
    noiseInvX21_eq_neg_X22_mul_C_mul_invA hM htau1 hbeta haB haR Phi OmegaInv halpha
  have hAInvHerm : AInv.conjTranspose = AInv := by
    simp only [AInv, gramBlockAInv_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hHerm, Matrix.mul_assoc, star_inv₀, star_mul',
      star_natCast, star_ofReal]
  have hX21Conj : X21.conjTranspose = -(AInv * C.conjTranspose * X22) := by
    rw [hX21_2, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hAInvHerm, conjTranspose_noiseInvX22 tau1 aB hHerm omega hstarAlpha, Matrix.mul_assoc]
  rw [noiseInvMatrix_def, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]; congr 1
  · calc A * X11 + C.conjTranspose * X21
      _ = (A - C.conjTranspose * ((tau1 : ℂ)⁻¹ • (1 : Matrix (Fin M) (Fin M) ℂ)) * C) * X11 := by
          rw [hX21_1, Matrix.mul_neg, Matrix.sub_mul, sub_eq_add_neg]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := schurComplement_mul_noiseInvX11 hM htau1 hbeta haB haR Phi OmegaInv hOmegaR halpha
  · calc A * X21.conjTranspose + C.conjTranspose * X22
      _ = -((A * AInv) * (C.conjTranspose * X22)) + C.conjTranspose * X22 := by
          rw [hX21Conj, Matrix.mul_neg]; simp only [Matrix.mul_assoc]
      _ = 0 := by
          rw [gramBlockA_losChannelBR_mul_inv hM hbeta haB haR Phi OmegaInv hOmegaR,
            Matrix.one_mul, neg_add_cancel]
  · calc C * X11 + D * X21
      _ = C * X11 - ((tau1 : ℂ)⁻¹ * (tau1 : ℂ)) • (C * X11) := by
          rw [hX21_1]
          simp only [D, gramBlockD_def, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, smul_smul, sub_eq_add_neg]
      _ = 0 := by rw [inv_mul_cancel₀ htau1C, one_smul, sub_self]
  · calc C * X21.conjTranspose + D * X22
      _ = (D - C * AInv * C.conjTranspose) * X22 := by
          rw [hX21Conj, Matrix.mul_neg, Matrix.sub_mul, add_comm, sub_eq_add_neg]
          simp only [Matrix.mul_assoc]
      _ = 1 := schurComplement_mul_noiseInvX22 hM htau1 hbeta haB haR Phi OmegaInv halpha

theorem noiseInvMatrix_mul_gramBlocks {M N tau1 : ℕ} (hM : M ≠ 0) (htau1 : tau1 ≠ 0)
    {betaBarBR : ℝ} (hbeta : 0 < betaBarBR) {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB)
    {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR) (Phi : Matrix (Fin N) (Fin tau1) ℂ)
    {OmegaInv : Matrix (Fin N) (Fin N) ℂ} (hOmegaL : OmegaInv * phaseCorrMatrix Phi = 1)
    (hHerm : OmegaInv.conjTranspose = OmegaInv)
    (halpha : schurScalar tau1 (phaseSumVec Phi) OmegaInv ≠ 0) :
    noiseInvMatrix tau1 betaBarBR aB aR OmegaInv (phaseSumVec Phi)
        (schurScalar tau1 (phaseSumVec Phi) OmegaInv) *
      Matrix.fromBlocks (gramBlockA (losChannelBR betaBarBR aB aR) Phi)
        (gramBlockC (losChannelBR betaBarBR aB aR) Phi).conjTranspose
        (gramBlockC (losChannelBR betaBarBR aB aR) Phi) (gramBlockD M tau1) = 1 :=
  mul_eq_one_comm.mp
    (gramBlocks_mul_noiseInvMatrix hM htau1 hbeta haB haR Phi
      (mul_eq_one_comm.mp hOmegaL) hHerm halpha)

end Papers.arxiv_2210_09605
