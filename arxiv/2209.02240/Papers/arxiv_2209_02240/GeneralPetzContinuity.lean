module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Gao, Nengkun Yu, "Sample optimal
   tomography of quantum Markov chains", arXiv:2209.02240, https://arxiv.org/abs/2209.02240,
   DOI: https://doi.org/10.1109/TIT.2025.3584694. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_02240.PetzContinuity

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing

/-!
# Continuity of the General Channel Petz Recovery Map (Theorem 3.10)

Formalizes **Theorem 3.10** (`Petz`, `main.tex` L791–840) of Li Gao and Nengkun Yu, *Sample optimal
tomography of quantum Markov chains* (`arXiv:2209.02240`): trace-distance continuity of the
bipartite Petz recovery map `(Φ̂_ρ ⊗ id_C)((Φ ⊗ id_C)(ρ_{BC}))` for an arbitrary quantum channel
`Φ`, proved unconditionally for all density matrices (including singular reference states and
outputs) via a Kraus-block factorization.
-/

public section

open Matrix Finset Cslib.Quantum
open scoped ComplexOrder ENNReal Kronecker MatrixOrder

namespace Papers.arxiv_2209_02240

/-- Sum distributes over Kronecker product with `1_δ`. -/
private theorem sum_kronecker_one {ι κ γ δ : Type*} [Fintype γ] [DecidableEq δ]
    (M : γ → Matrix ι κ ℂ) :
    (∑ e : γ, M e) ⊗ₖ (1 : Matrix δ δ ℂ) = ∑ e : γ, (M e ⊗ₖ (1 : Matrix δ δ ℂ)) := by
  ext ⟨i, c₁⟩ ⟨j, c₂⟩
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

/-- Subtraction distributes over Kronecker product with `1_δ`. -/
private theorem sub_kronecker_one {ι κ δ : Type*} [DecidableEq δ] (X Y : Matrix ι κ ℂ) :
    (X - Y) ⊗ₖ (1 : Matrix δ δ ℂ) = X ⊗ₖ (1 : Matrix δ δ ℂ) - Y ⊗ₖ (1 : Matrix δ δ ℂ) := by
  ext ⟨i, c₁⟩ ⟨j, c₂⟩
  simp only [kroneckerMap_apply, Matrix.sub_apply, sub_mul]

section GeneralPetzContinuity

variable {A B C α : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype α]
variable [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- Kraus-block factor of `(Φ̂_σ ⊗ id_C)(Y)` for Kraus index `e : α`:
`(σ^{1/2} (Φ.kraus e)ᴴ Φ(σ)^{-1/2} ⊗ I_C) Y^{1/2}`. -/
private noncomputable def generalPetzBlock (Φ : QuantumChannel B A α) (σ : Matrix B B ℂ)
    (Y : Matrix (A × C) (A × C) ℂ) (e : α) : Matrix (B × C) (A × C) ℂ :=
  ((CFC.sqrt σ * (Φ.kraus e)ᴴ * matrixInvSqrt (Φ.apply σ)) ⊗ₖ (1 : Matrix C C ℂ)) * CFC.sqrt Y

/-- Stacked rectangular matrix of all Kraus blocks `generalPetzBlock Φ σ Y e`. -/
private noncomputable def generalPetzFactor (Φ : QuantumChannel B A α) (σ : Matrix B B ℂ)
    (Y : Matrix (A × C) (A × C) ℂ) : Matrix (B × C) (α × (A × C)) ℂ :=
  Matrix.of fun bc eac => generalPetzBlock Φ σ Y eac.1 bc eac.2

/-- Gram factorization: `generalPetzFactor Φ σ Y * (generalPetzFactor Φ σ Y)ᴴ` equals
`generalPetzMapTensorId Φ σ Y` whenever `Y` is positive semidefinite. -/
private theorem generalPetzFactor_mul_conjTranspose (Φ : QuantumChannel B A α)
    (σ : Matrix B B ℂ) {Y : Matrix (A × C) (A × C) ℂ} (hY : Y.PosSemidef) :
    generalPetzFactor Φ σ Y * (generalPetzFactor Φ σ Y)ᴴ =
      generalPetzMapTensorId Φ σ Y := by
  have hYs : (CFC.sqrt Y)ᴴ = CFC.sqrt Y :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)).isHermitian.eq
  have hσs : (CFC.sqrt σ)ᴴ = CFC.sqrt σ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian.eq
  have hinv : (matrixInvSqrt (Φ.apply σ))ᴴ = matrixInvSqrt (Φ.apply σ) :=
    (isHermitian_matrixInvSqrt _).eq
  have hsum : generalPetzFactor Φ σ Y * (generalPetzFactor Φ σ Y)ᴴ =
      ∑ e : α, generalPetzBlock Φ σ Y e * (generalPetzBlock Φ σ Y e)ᴴ := by
    ext bc₁ bc₂
    simp only [Matrix.mul_apply, Matrix.sum_apply, conjTranspose_apply, generalPetzFactor,
      of_apply, Fintype.sum_prod_type]
  rw [hsum, generalPetzMapTensorId_eq, (Φ.tensorId C).adjoint_eq_sum, Matrix.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold generalPetzBlock
  have hL : (CFC.sqrt σ * (Φ.kraus e)ᴴ * matrixInvSqrt (Φ.apply σ)) ⊗ₖ (1 : Matrix C C ℂ) =
      (CFC.sqrt σ ⊗ₖ (1 : Matrix C C ℂ)) * (((Φ.kraus e)ᴴ ⊗ₖ (1 : Matrix C C ℂ)) *
        (matrixInvSqrt (Φ.apply σ) ⊗ₖ (1 : Matrix C C ℂ))) := by
    simp only [← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc]
  have hR : ((CFC.sqrt σ * (Φ.kraus e)ᴴ * matrixInvSqrt (Φ.apply σ)) ⊗ₖ (1 : Matrix C C ℂ))ᴴ =
      (matrixInvSqrt (Φ.apply σ) ⊗ₖ (1 : Matrix C C ℂ)) * ((Φ.kraus e ⊗ₖ (1 : Matrix C C ℂ)) *
        (CFC.sqrt σ ⊗ₖ (1 : Matrix C C ℂ))) := by
    rw [conjTranspose_kronecker, conjTranspose_one, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, hσs, hinv]
    simp only [← mul_kronecker_mul, Matrix.mul_one]
  rw [conjTranspose_mul, hYs, hR, hL]
  have hk : ((Φ.tensorId C).kraus e) = Φ.kraus e ⊗ₖ (1 : Matrix C C ℂ) := rfl
  rw [hk, conjTranspose_kronecker, conjTranspose_one]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (CFC.sqrt Y) (CFC.sqrt Y), CFC.sqrt_mul_sqrt_self Y hY.nonneg]

omit [DecidableEq A] in
/-- Helper: for any `M : Matrix B B ℂ`, `D : Matrix A A ℂ`, `Z : Matrix (A × C) (A × C) ℂ`,
the squared Hilbert–Schmidt norm of the stacked operator
`e ↦ ((M * (Φ.kraus e)ᴴ * D) ⊗ I_C) * Z` equals
`Re Tr_A(Φ(Mᴴ M) * D * Tr_C(Z Zᴴ) * Dᴴ)`. -/
private theorem hilbertSchmidtNorm_sq_stacked_channel (Φ : QuantumChannel B A α)
    (M : Matrix B B ℂ) (D : Matrix A A ℂ) (Z : Matrix (A × C) (A × C) ℂ) :
    hilbertSchmidtNorm (Matrix.of fun (bc : B × C) (eac : α × (A × C)) =>
        (((M * (Φ.kraus eac.1)ᴴ * D) ⊗ₖ (1 : Matrix C C ℂ)) * Z) bc eac.2) ^ 2 =
      ((Φ.apply (Mᴴ * M) * D) * partialTraceRight (Z * Zᴴ) * Dᴴ).trace.re := by
  set G : Matrix (B × C) (α × (A × C)) ℂ :=
    Matrix.of fun bc eac => (((M * (Φ.kraus eac.1)ᴴ * D) ⊗ₖ (1 : Matrix C C ℂ)) * Z) bc eac.2
  rw [hilbertSchmidtNorm_sq]
  have htr : (Gᴴ * G).trace = (G * Gᴴ).trace := trace_mul_comm Gᴴ G
  rw [htr]
  congr 1
  have hGG : G * Gᴴ = ∑ e : α,
      (((M * (Φ.kraus e)ᴴ * D) ⊗ₖ (1 : Matrix C C ℂ)) * (Z * Zᴴ) *
        ((Dᴴ * Φ.kraus e * Mᴴ) ⊗ₖ (1 : Matrix C C ℂ))) := by
    let K : α → Matrix (B × C) (A × C) ℂ := fun e =>
      ((M * (Φ.kraus e)ᴴ * D) ⊗ₖ (1 : Matrix C C ℂ)) * Z
    have h1 : G * Gᴴ = ∑ e : α, K e * (K e)ᴴ := by
      ext bc₁ bc₂
      simp only [Matrix.mul_apply, Matrix.sum_apply, conjTranspose_apply, G, K, of_apply,
        Fintype.sum_prod_type]
    rw [h1]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [K, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
      conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hGG, trace_sum]
  have hterm : ∀ e : α,
      ((((M * (Φ.kraus e)ᴴ * D) ⊗ₖ (1 : Matrix C C ℂ)) * (Z * Zᴴ) *
        ((Dᴴ * Φ.kraus e * Mᴴ) ⊗ₖ (1 : Matrix C C ℂ)))).trace =
      (((Φ.kraus e * (Mᴴ * M) * (Φ.kraus e)ᴴ) ⊗ₖ (1 : Matrix C C ℂ)) *
        ((D ⊗ₖ (1 : Matrix C C ℂ)) * (Z * Zᴴ) * (Dᴴ ⊗ₖ (1 : Matrix C C ℂ)))).trace := by
    intro e
    have hprod : (Dᴴ * Φ.kraus e * Mᴴ) * (M * (Φ.kraus e)ᴴ * D) =
        Dᴴ * ((Φ.kraus e * (Mᴴ * M) * (Φ.kraus e)ᴴ) * D) := by
      simp only [Matrix.mul_assoc]
    calc (((M * (Φ.kraus e)ᴴ * D) ⊗ₖ (1 : Matrix C C ℂ)) * (Z * Zᴴ) *
            ((Dᴴ * Φ.kraus e * Mᴴ) ⊗ₖ (1 : Matrix C C ℂ))).trace
        = (((Dᴴ * Φ.kraus e * Mᴴ) ⊗ₖ (1 : Matrix C C ℂ)) *
            (((M * (Φ.kraus e)ᴴ * D) ⊗ₖ (1 : Matrix C C ℂ)) * (Z * Zᴴ))).trace :=
          trace_mul_comm _ _
      _ = ((((Dᴴ * Φ.kraus e * Mᴴ) * (M * (Φ.kraus e)ᴴ * D)) ⊗ₖ (1 : Matrix C C ℂ)) *
            (Z * Zᴴ)).trace := by
          rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one]
      _ = ((Dᴴ ⊗ₖ (1 : Matrix C C ℂ)) *
            (((Φ.kraus e * (Mᴴ * M) * (Φ.kraus e)ᴴ) ⊗ₖ (1 : Matrix C C ℂ)) *
              ((D ⊗ₖ (1 : Matrix C C ℂ)) * (Z * Zᴴ)))).trace := by
          rw [hprod]
          have hkron : (Dᴴ * ((Φ.kraus e * (Mᴴ * M) * (Φ.kraus e)ᴴ) * D)) ⊗ₖ
              (1 : Matrix C C ℂ) =
              (Dᴴ ⊗ₖ (1 : Matrix C C ℂ)) *
                (((Φ.kraus e * (Mᴴ * M) * (Φ.kraus e)ᴴ) ⊗ₖ (1 : Matrix C C ℂ)) *
                  (D ⊗ₖ (1 : Matrix C C ℂ))) := by
            rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
          rw [hkron, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = ((((Φ.kraus e * (Mᴴ * M) * (Φ.kraus e)ᴴ) ⊗ₖ (1 : Matrix C C ℂ)) *
            ((D ⊗ₖ (1 : Matrix C C ℂ)) * (Z * Zᴴ))) * (Dᴴ ⊗ₖ (1 : Matrix C C ℂ))).trace :=
          trace_mul_comm (Dᴴ ⊗ₖ (1 : Matrix C C ℂ)) _
      _ = _ := by simp only [Matrix.mul_assoc]
  simp_rw [hterm]
  rw [← trace_sum, ← Finset.sum_mul, ← sum_kronecker_one, ← Φ.apply_eq_sum,
    trace_kronecker_one_mul, partialTraceRight_mul_kronecker_one,
    partialTraceRight_kronecker_one_mul]
  simp only [Matrix.mul_assoc]

/-- Helper: for PSD `P` and orthogonal projection `Q` (`Qᴴ = Q, Q² = Q`),
`Re Tr(P * Q) ≤ Re Tr(P)`. -/
private theorem re_trace_mul_proj_le {n : Type*} [Fintype n]
    {P Q : Matrix n n ℂ} (hP : P.PosSemidef) (hQh : Qᴴ = Q) (hQid : Q * Q = Q) :
    (P * Q).trace.re ≤ P.trace.re := by
  classical
  have h1Q : (1 - Q).PosSemidef := by
    have h1Qh : (1 - Q)ᴴ = 1 - Q := by rw [conjTranspose_sub, conjTranspose_one, hQh]
    have h1Q2 : (1 - Q) * (1 - Q) = 1 - Q := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hQid]
      abel
    have hsq : (1 - Q)ᴴ * (1 - Q) = 1 - Q := by rw [h1Qh, h1Q2]
    rw [← hsq]
    exact posSemidef_conjTranspose_mul_self (1 - Q)
  have hnn : 0 ≤ (P * (1 - Q)).trace.re := (Complex.nonneg_iff.mp (hP.trace_mul_nonneg h1Q)).1
  rw [Matrix.mul_sub, Matrix.mul_one, trace_sub, Complex.sub_re] at hnn
  linarith

/-- **Theorem 3.10** (`Petz`, `main.tex` L791–840): Continuity of the general channel Petz recovery
map `(Φ̂_ρ ⊗ id_C)(Φ ⊗ id_C(ρ_{BC}))` in trace distance. For any quantum channel
`Φ : QuantumChannel B A α`, density matrices `ρ_{BC}, ω_{BC}` on `B × C`, and density matrix `σ_B`
on `B`, letting `ρ_B = Tr_C(ρ_{BC})`:
`‖(Φ̂_{ρ_B} ⊗ id_C)((Φ ⊗ id_C)(ρ_{BC})) - (Φ̂_{σ_B} ⊗ id_C)((Φ ⊗ id_C)(ω_{BC}))‖₁ ≤
  2 ‖ρ_B^{1/2} - σ_B^{1/2}‖₂ + 2 ‖Φ(ρ_B)^{1/2} - Φ(σ_B)^{1/2}‖₂ +
  2 ‖((Φ ⊗ id_C)(ρ_{BC}))^{1/2} - ((Φ ⊗ id_C)(ω_{BC}))^{1/2}‖₂`.
Holds unconditionally for all density matrices (including singular `ρ_B, σ_B, Φ(ρ_B), Φ(σ_B)`). -/
theorem theorem_3_10_general_petz_continuity (Φ : QuantumChannel B A α)
    {ρBC ωBC : Matrix (B × C) (B × C) ℂ} {ρB σB : Matrix B B ℂ}
    (hρBC : IsDensityMatrix ρBC) (hωBC : IsDensityMatrix ωBC) (hσB : IsDensityMatrix σB)
    (hρB_eq : ρB = partialTraceRight ρBC) :
    (generalPetzMapTensorId Φ ρB ((Φ.tensorId C).apply ρBC) -
        generalPetzMapTensorId Φ σB ((Φ.tensorId C).apply ωBC)).traceNorm ≤
      2 * hilbertSchmidtNorm (CFC.sqrt ρB - CFC.sqrt σB) +
        2 * hilbertSchmidtNorm (CFC.sqrt (Φ.apply ρB) - CFC.sqrt (Φ.apply σB)) +
        2 * hilbertSchmidtNorm
          (CFC.sqrt ((Φ.tensorId C).apply ρBC) - CFC.sqrt ((Φ.tensorId C).apply ωBC)) := by
  have hρB : IsDensityMatrix ρB := hρB_eq ▸ hρBC.partialTraceRight
  have hΦρBC : IsDensityMatrix ((Φ.tensorId C).apply ρBC) :=
    (Φ.tensorId C).isDensityMatrix_apply hρBC
  have hΦωBC : IsDensityMatrix ((Φ.tensorId C).apply ωBC) :=
    (Φ.tensorId C).isDensityMatrix_apply hωBC
  have hΦρB : IsDensityMatrix (Φ.apply ρB) := Φ.isDensityMatrix_apply hρB
  have hΦσB : IsDensityMatrix (Φ.apply σB) := Φ.isDensityMatrix_apply hσB
  have hpt_ρ : partialTraceRight ((Φ.tensorId C).apply ρBC) = Φ.apply ρB := by
    rw [QuantumChannel.partialTraceRight_tensorId_apply, ← hρB_eq]
  set Y₁ := (Φ.tensorId C).apply ρBC
  set Y₂ := (Φ.tensorId C).apply ωBC
  set G₁ := generalPetzFactor Φ ρB Y₁
  set G₂ := generalPetzFactor Φ σB Y₂
  have hG1_le : hilbertSchmidtNorm G₁ ≤ 1 := by
    have hsq : hilbertSchmidtNorm G₁ ^ 2 ≤ 1 := by
      have h1 := hilbertSchmidtNorm_sq_stacked_channel Φ (CFC.sqrt ρB)
        (matrixInvSqrt (Φ.apply ρB)) (CFC.sqrt Y₁)
      have hρBs : (CFC.sqrt ρB)ᴴ = CFC.sqrt ρB :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρB)).isHermitian.eq
      have hY1s : (CFC.sqrt Y₁)ᴴ = CFC.sqrt Y₁ :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y₁)).isHermitian.eq
      have hinv : (matrixInvSqrt (Φ.apply ρB))ᴴ = matrixInvSqrt (Φ.apply ρB) :=
        (isHermitian_matrixInvSqrt _).eq
      change hilbertSchmidtNorm (Matrix.of fun (bc : B × C) (eac : α × (A × C)) =>
          (((CFC.sqrt ρB * (Φ.kraus eac.1)ᴴ * matrixInvSqrt (Φ.apply ρB)) ⊗ₖ
            (1 : Matrix C C ℂ)) * CFC.sqrt Y₁) bc eac.2) ^ 2 ≤ 1
      rw [h1, hρBs, hY1s, hinv, CFC.sqrt_mul_sqrt_self ρB hρB.posSemidef.nonneg,
        CFC.sqrt_mul_sqrt_self Y₁ hΦρBC.posSemidef.nonneg, hpt_ρ]
      have htr : ((Φ.apply ρB * matrixInvSqrt (Φ.apply ρB)) * Φ.apply ρB *
          matrixInvSqrt (Φ.apply ρB)).trace = (Φ.apply ρB * supportProj (Φ.apply ρB)).trace := by
        rw [Matrix.mul_assoc (Φ.apply ρB), Matrix.mul_assoc (Φ.apply ρB),
          matrixInvSqrt_mul_self_mul_matrixInvSqrt hΦρB.posSemidef]
      rw [htr, self_mul_supportProj_eq hΦρB.posSemidef, hΦρB.trace_eq_one, Complex.one_re]
    nlinarith [hilbertSchmidtNorm_nonneg G₁]
  have hG2_le : hilbertSchmidtNorm G₂ ≤ 1 := by
    have hsq : hilbertSchmidtNorm G₂ ^ 2 ≤ 1 := by
      have h2 := hilbertSchmidtNorm_sq_stacked_channel Φ (CFC.sqrt σB)
        (matrixInvSqrt (Φ.apply σB)) (CFC.sqrt Y₂)
      have hσBs : (CFC.sqrt σB)ᴴ = CFC.sqrt σB :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σB)).isHermitian.eq
      have hY2s : (CFC.sqrt Y₂)ᴴ = CFC.sqrt Y₂ :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y₂)).isHermitian.eq
      have hinv : (matrixInvSqrt (Φ.apply σB))ᴴ = matrixInvSqrt (Φ.apply σB) :=
        (isHermitian_matrixInvSqrt _).eq
      change hilbertSchmidtNorm (Matrix.of fun (bc : B × C) (eac : α × (A × C)) =>
          (((CFC.sqrt σB * (Φ.kraus eac.1)ᴴ * matrixInvSqrt (Φ.apply σB)) ⊗ₖ
            (1 : Matrix C C ℂ)) * CFC.sqrt Y₂) bc eac.2) ^ 2 ≤ 1
      rw [h2, hσBs, hY2s, hinv, CFC.sqrt_mul_sqrt_self σB hσB.posSemidef.nonneg,
        CFC.sqrt_mul_sqrt_self Y₂ hΦωBC.posSemidef.nonneg]
      have htr : ((Φ.apply σB * matrixInvSqrt (Φ.apply σB)) * partialTraceRight Y₂ *
          matrixInvSqrt (Φ.apply σB)).trace =
          (partialTraceRight Y₂ * supportProj (Φ.apply σB)).trace := by
        calc ((Φ.apply σB * matrixInvSqrt (Φ.apply σB)) * partialTraceRight Y₂ *
                matrixInvSqrt (Φ.apply σB)).trace
            = (matrixInvSqrt (Φ.apply σB) * ((Φ.apply σB * matrixInvSqrt (Φ.apply σB)) *
                partialTraceRight Y₂)).trace := trace_mul_comm _ _
          _ = ((matrixInvSqrt (Φ.apply σB) * Φ.apply σB * matrixInvSqrt (Φ.apply σB)) *
                partialTraceRight Y₂).trace := by simp only [Matrix.mul_assoc]
          _ = (supportProj (Φ.apply σB) * partialTraceRight Y₂).trace := by
              rw [matrixInvSqrt_mul_self_mul_matrixInvSqrt hΦσB.posSemidef]
          _ = (partialTraceRight Y₂ * supportProj (Φ.apply σB)).trace := trace_mul_comm _ _
      rw [htr]
      have hY2B : IsDensityMatrix (partialTraceRight Y₂) := hΦωBC.partialTraceRight
      calc (partialTraceRight Y₂ * supportProj (Φ.apply σB)).trace.re
          ≤ (partialTraceRight Y₂).trace.re :=
            re_trace_mul_proj_le hY2B.posSemidef (posSemidef_supportProj _).isHermitian.eq
              (supportProj_mul_supportProj hΦσB.posSemidef.isHermitian)
        _ = 1 := by rw [hY2B.trace_eq_one, Complex.one_re]
    nlinarith [hilbertSchmidtNorm_nonneg G₂]
  set T₁ : Matrix (B × C) (α × (A × C)) ℂ :=
    Matrix.of fun bc eac =>
      ((((CFC.sqrt ρB - CFC.sqrt σB) * (Φ.kraus eac.1)ᴴ * matrixInvSqrt (Φ.apply ρB)) ⊗ₖ
        (1 : Matrix C C ℂ)) * CFC.sqrt Y₁) bc eac.2
  set T₂ : Matrix (B × C) (α × (A × C)) ℂ :=
    Matrix.of fun bc eac =>
      (((CFC.sqrt σB * (Φ.kraus eac.1)ᴴ *
        (matrixInvSqrt (Φ.apply ρB) - matrixInvSqrt (Φ.apply σB))) ⊗ₖ
        (1 : Matrix C C ℂ)) * CFC.sqrt Y₁) bc eac.2
  set T₃ : Matrix (B × C) (α × (A × C)) ℂ :=
    Matrix.of fun bc eac =>
      (((CFC.sqrt σB * (Φ.kraus eac.1)ᴴ * matrixInvSqrt (Φ.apply σB)) ⊗ₖ
        (1 : Matrix C C ℂ)) * (CFC.sqrt Y₁ - CFC.sqrt Y₂)) bc eac.2
  have hsplit : G₁ - G₂ = T₁ + T₂ + T₃ := by
    ext bc ⟨e, ac⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, G₁, G₂, T₁, T₂, T₃, generalPetzFactor,
      generalPetzBlock, of_apply]
    have hM : (((CFC.sqrt ρB * (Φ.kraus e)ᴴ * matrixInvSqrt (Φ.apply ρB)) ⊗ₖ
          (1 : Matrix C C ℂ)) * CFC.sqrt Y₁) -
        (((CFC.sqrt σB * (Φ.kraus e)ᴴ * matrixInvSqrt (Φ.apply σB)) ⊗ₖ
          (1 : Matrix C C ℂ)) * CFC.sqrt Y₂) =
        ((((CFC.sqrt ρB - CFC.sqrt σB) * (Φ.kraus e)ᴴ * matrixInvSqrt (Φ.apply ρB)) ⊗ₖ
          (1 : Matrix C C ℂ)) * CFC.sqrt Y₁) +
        (((CFC.sqrt σB * (Φ.kraus e)ᴴ *
          (matrixInvSqrt (Φ.apply ρB) - matrixInvSqrt (Φ.apply σB))) ⊗ₖ
          (1 : Matrix C C ℂ)) * CFC.sqrt Y₁) +
        (((CFC.sqrt σB * (Φ.kraus e)ᴴ * matrixInvSqrt (Φ.apply σB)) ⊗ₖ
          (1 : Matrix C C ℂ)) * (CFC.sqrt Y₁ - CFC.sqrt Y₂)) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, sub_kronecker_one]
      abel
    exact congrFun (congrFun hM bc) ac
  have hT1 : hilbertSchmidtNorm T₁ ≤ hilbertSchmidtNorm (CFC.sqrt ρB - CFC.sqrt σB) := by
    have hsq : hilbertSchmidtNorm T₁ ^ 2 ≤ hilbertSchmidtNorm (CFC.sqrt ρB - CFC.sqrt σB) ^ 2 := by
      have h1 := hilbertSchmidtNorm_sq_stacked_channel Φ (CFC.sqrt ρB - CFC.sqrt σB)
        (matrixInvSqrt (Φ.apply ρB)) (CFC.sqrt Y₁)
      have hY1s : (CFC.sqrt Y₁)ᴴ = CFC.sqrt Y₁ :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y₁)).isHermitian.eq
      have hinv : (matrixInvSqrt (Φ.apply ρB))ᴴ = matrixInvSqrt (Φ.apply ρB) :=
        (isHermitian_matrixInvSqrt _).eq
      change hilbertSchmidtNorm (Matrix.of fun (bc : B × C) (eac : α × (A × C)) =>
          ((((CFC.sqrt ρB - CFC.sqrt σB) * (Φ.kraus eac.1)ᴴ * matrixInvSqrt (Φ.apply ρB)) ⊗ₖ
            (1 : Matrix C C ℂ)) * CFC.sqrt Y₁) bc eac.2) ^ 2 ≤ _
      rw [h1, hY1s, hinv, CFC.sqrt_mul_sqrt_self Y₁ hΦρBC.posSemidef.nonneg, hpt_ρ]
      set D := CFC.sqrt ρB - CFC.sqrt σB
      have hDD : (Dᴴ * D).PosSemidef := posSemidef_conjTranspose_mul_self D
      have hΦDD : (Φ.apply (Dᴴ * D)).PosSemidef := Φ.posSemidef_apply hDD
      have htr : ((Φ.apply (Dᴴ * D) * matrixInvSqrt (Φ.apply ρB)) * Φ.apply ρB *
          matrixInvSqrt (Φ.apply ρB)).trace =
          (Φ.apply (Dᴴ * D) * supportProj (Φ.apply ρB)).trace := by
        rw [Matrix.mul_assoc (Φ.apply (Dᴴ * D)), Matrix.mul_assoc (Φ.apply (Dᴴ * D)),
          matrixInvSqrt_mul_self_mul_matrixInvSqrt hΦρB.posSemidef]
      rw [htr]
      calc (Φ.apply (Dᴴ * D) * supportProj (Φ.apply ρB)).trace.re
          ≤ (Φ.apply (Dᴴ * D)).trace.re :=
            re_trace_mul_proj_le hΦDD (posSemidef_supportProj _).isHermitian.eq
              (supportProj_mul_supportProj hΦρB.posSemidef.isHermitian)
        _ = (Dᴴ * D).trace.re := by rw [Φ.trace_apply]
        _ = hilbertSchmidtNorm D ^ 2 := (hilbertSchmidtNorm_sq D).symm
    nlinarith [hilbertSchmidtNorm_nonneg T₁, hilbertSchmidtNorm_nonneg (CFC.sqrt ρB - CFC.sqrt σB)]
  have hT2 : hilbertSchmidtNorm T₂ ≤
      hilbertSchmidtNorm (CFC.sqrt (Φ.apply ρB) - CFC.sqrt (Φ.apply σB)) := by
    have hsq : hilbertSchmidtNorm T₂ ^ 2 ≤
        hilbertSchmidtNorm (CFC.sqrt (Φ.apply ρB) - CFC.sqrt (Φ.apply σB)) ^ 2 := by
      have h2 := hilbertSchmidtNorm_sq_stacked_channel Φ (CFC.sqrt σB)
        (matrixInvSqrt (Φ.apply ρB) - matrixInvSqrt (Φ.apply σB)) (CFC.sqrt Y₁)
      have hσBs : (CFC.sqrt σB)ᴴ = CFC.sqrt σB :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σB)).isHermitian.eq
      have hY1s : (CFC.sqrt Y₁)ᴴ = CFC.sqrt Y₁ :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y₁)).isHermitian.eq
      have hKh : (matrixInvSqrt (Φ.apply ρB) - matrixInvSqrt (Φ.apply σB))ᴴ =
          matrixInvSqrt (Φ.apply ρB) - matrixInvSqrt (Φ.apply σB) := by
        rw [conjTranspose_sub, (isHermitian_matrixInvSqrt _).eq, (isHermitian_matrixInvSqrt _).eq]
      change hilbertSchmidtNorm (Matrix.of fun (bc : B × C) (eac : α × (A × C)) =>
          (((CFC.sqrt σB * (Φ.kraus eac.1)ᴴ *
            (matrixInvSqrt (Φ.apply ρB) - matrixInvSqrt (Φ.apply σB))) ⊗ₖ
            (1 : Matrix C C ℂ)) * CFC.sqrt Y₁) bc eac.2) ^ 2 ≤ _
      rw [h2, hσBs, hY1s, hKh, CFC.sqrt_mul_sqrt_self σB hσB.posSemidef.nonneg,
        CFC.sqrt_mul_sqrt_self Y₁ hΦρBC.posSemidef.nonneg, hpt_ρ]
      set R := Φ.apply ρB
      set S := Φ.apply σB
      set K := matrixInvSqrt R - matrixInvSqrt S
      have hexp : (S * K * R * K).trace =
          (S * supportProj R).trace + (supportProj S * R).trace -
            (CFC.sqrt S * CFC.sqrt R).trace - (CFC.sqrt R * CFC.sqrt S).trace := by
        have ha : (S * matrixInvSqrt R * R * matrixInvSqrt R).trace =
            (S * supportProj R).trace := by
          rw [Matrix.mul_assoc S (matrixInvSqrt R) R, Matrix.mul_assoc S,
            matrixInvSqrt_mul_self_mul_matrixInvSqrt hΦρB.posSemidef]
        have hb : (S * matrixInvSqrt S * R * matrixInvSqrt S).trace =
            (supportProj S * R).trace := by
          calc (S * matrixInvSqrt S * R * matrixInvSqrt S).trace
              = (matrixInvSqrt S * (S * matrixInvSqrt S * R)).trace := trace_mul_comm _ _
            _ = ((matrixInvSqrt S * S * matrixInvSqrt S) * R).trace := by
                simp only [Matrix.mul_assoc]
            _ = (supportProj S * R).trace := by
                rw [matrixInvSqrt_mul_self_mul_matrixInvSqrt hΦσB.posSemidef]
        have hc : (S * matrixInvSqrt R * R * matrixInvSqrt S).trace =
            (CFC.sqrt S * CFC.sqrt R).trace := by
          calc (S * matrixInvSqrt R * R * matrixInvSqrt S).trace
              = (matrixInvSqrt S * (S * (matrixInvSqrt R * R))).trace := by
                rw [trace_mul_comm _ (matrixInvSqrt S)]; simp only [Matrix.mul_assoc]
            _ = ((matrixInvSqrt S * S) * (matrixInvSqrt R * R)).trace := by
                simp only [Matrix.mul_assoc]
            _ = (CFC.sqrt S * CFC.sqrt R).trace := by
                rw [matrixInvSqrt_mul_self hΦσB.posSemidef, matrixInvSqrt_mul_self hΦρB.posSemidef]
        have hd : (S * matrixInvSqrt S * R * matrixInvSqrt R).trace =
            (CFC.sqrt S * CFC.sqrt R).trace := by
          rw [self_mul_matrixInvSqrt hΦσB.posSemidef, Matrix.mul_assoc (CFC.sqrt S) R,
            self_mul_matrixInvSqrt hΦρB.posSemidef]
        have hcomm : (CFC.sqrt S * CFC.sqrt R).trace = (CFC.sqrt R * CFC.sqrt S).trace :=
          trace_mul_comm _ _
        simp only [K, Matrix.mul_sub, Matrix.sub_mul, trace_sub]
        rw [ha, hb, hc, hd]
        conv_rhs => rw [← hcomm]
        ring
      have hsqRS : hilbertSchmidtNorm (CFC.sqrt R - CFC.sqrt S) ^ 2 =
          2 - 2 * (CFC.sqrt R * CFC.sqrt S).trace.re := by
        have hRs : (CFC.sqrt R)ᴴ = CFC.sqrt R :=
          (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).isHermitian.eq
        have hSs : (CFC.sqrt S)ᴴ = CFC.sqrt S :=
          (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
        rw [hilbertSchmidtNorm_sub_sq, hilbertSchmidtNorm_sq, hilbertSchmidtNorm_sq, hRs, hSs,
          CFC.sqrt_mul_sqrt_self R hΦρB.posSemidef.nonneg,
          CFC.sqrt_mul_sqrt_self S hΦσB.posSemidef.nonneg,
          hΦρB.trace_eq_one, hΦσB.trace_eq_one, Complex.one_re]
        ring
      rw [hexp, hsqRS]
      have hle1 : (S * supportProj R).trace.re ≤ 1 := by
        calc (S * supportProj R).trace.re
            ≤ S.trace.re := re_trace_mul_proj_le hΦσB.posSemidef
              (posSemidef_supportProj _).isHermitian.eq
              (supportProj_mul_supportProj hΦρB.posSemidef.isHermitian)
          _ = 1 := by rw [hΦσB.trace_eq_one, Complex.one_re]
      have hle2 : (supportProj S * R).trace.re ≤ 1 := by
        rw [trace_mul_comm]
        calc (R * supportProj S).trace.re
            ≤ R.trace.re := re_trace_mul_proj_le hΦρB.posSemidef
              (posSemidef_supportProj _).isHermitian.eq
              (supportProj_mul_supportProj hΦσB.posSemidef.isHermitian)
          _ = 1 := by rw [hΦρB.trace_eq_one, Complex.one_re]
      have hcomm : (CFC.sqrt S * CFC.sqrt R).trace.re = (CFC.sqrt R * CFC.sqrt S).trace.re := by
        rw [trace_mul_comm]
      simp only [Complex.sub_re, Complex.add_re, hcomm]
      linarith
    nlinarith [hilbertSchmidtNorm_nonneg T₂,
      hilbertSchmidtNorm_nonneg (CFC.sqrt (Φ.apply ρB) - CFC.sqrt (Φ.apply σB))]
  have hT3 : hilbertSchmidtNorm T₃ ≤ hilbertSchmidtNorm (CFC.sqrt Y₁ - CFC.sqrt Y₂) := by
    have hsq : hilbertSchmidtNorm T₃ ^ 2 ≤ hilbertSchmidtNorm (CFC.sqrt Y₁ - CFC.sqrt Y₂) ^ 2 := by
      have h3 := hilbertSchmidtNorm_sq_stacked_channel Φ (CFC.sqrt σB)
        (matrixInvSqrt (Φ.apply σB)) (CFC.sqrt Y₁ - CFC.sqrt Y₂)
      have hσBs : (CFC.sqrt σB)ᴴ = CFC.sqrt σB :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σB)).isHermitian.eq
      have hinv : (matrixInvSqrt (Φ.apply σB))ᴴ = matrixInvSqrt (Φ.apply σB) :=
        (isHermitian_matrixInvSqrt _).eq
      change hilbertSchmidtNorm (Matrix.of fun (bc : B × C) (eac : α × (A × C)) =>
          (((CFC.sqrt σB * (Φ.kraus eac.1)ᴴ * matrixInvSqrt (Φ.apply σB)) ⊗ₖ
            (1 : Matrix C C ℂ)) * (CFC.sqrt Y₁ - CFC.sqrt Y₂)) bc eac.2) ^ 2 ≤ _
      rw [h3, hσBs, hinv, CFC.sqrt_mul_sqrt_self σB hσB.posSemidef.nonneg]
      set D := CFC.sqrt Y₁ - CFC.sqrt Y₂
      have hDD : (D * Dᴴ).PosSemidef := by
        simpa only [conjTranspose_conjTranspose] using posSemidef_conjTranspose_mul_self Dᴴ
      have hptDD : (partialTraceRight (D * Dᴴ)).PosSemidef := posSemidef_partialTraceRight hDD
      have htr : ((Φ.apply σB * matrixInvSqrt (Φ.apply σB)) * partialTraceRight (D * Dᴴ) *
          matrixInvSqrt (Φ.apply σB)).trace =
          (partialTraceRight (D * Dᴴ) * supportProj (Φ.apply σB)).trace := by
        calc ((Φ.apply σB * matrixInvSqrt (Φ.apply σB)) * partialTraceRight (D * Dᴴ) *
                matrixInvSqrt (Φ.apply σB)).trace
            = (matrixInvSqrt (Φ.apply σB) * ((Φ.apply σB * matrixInvSqrt (Φ.apply σB)) *
                partialTraceRight (D * Dᴴ))).trace := trace_mul_comm _ _
          _ = ((matrixInvSqrt (Φ.apply σB) * Φ.apply σB * matrixInvSqrt (Φ.apply σB)) *
                partialTraceRight (D * Dᴴ)).trace := by simp only [Matrix.mul_assoc]
          _ = (supportProj (Φ.apply σB) * partialTraceRight (D * Dᴴ)).trace := by
              rw [matrixInvSqrt_mul_self_mul_matrixInvSqrt hΦσB.posSemidef]
          _ = (partialTraceRight (D * Dᴴ) * supportProj (Φ.apply σB)).trace := trace_mul_comm _ _
      rw [htr]
      calc (partialTraceRight (D * Dᴴ) * supportProj (Φ.apply σB)).trace.re
          ≤ (partialTraceRight (D * Dᴴ)).trace.re :=
            re_trace_mul_proj_le hptDD (posSemidef_supportProj _).isHermitian.eq
              (supportProj_mul_supportProj hΦσB.posSemidef.isHermitian)
        _ = (D * Dᴴ).trace.re := by rw [trace_partialTraceRight]
        _ = (Dᴴ * D).trace.re := by rw [trace_mul_comm]
        _ = hilbertSchmidtNorm D ^ 2 := (hilbertSchmidtNorm_sq D).symm
    nlinarith [hilbertSchmidtNorm_nonneg T₃, hilbertSchmidtNorm_nonneg (CFC.sqrt Y₁ - CFC.sqrt Y₂)]
  have hGdiff : hilbertSchmidtNorm (G₁ - G₂) ≤
      hilbertSchmidtNorm (CFC.sqrt ρB - CFC.sqrt σB) +
        hilbertSchmidtNorm (CFC.sqrt (Φ.apply ρB) - CFC.sqrt (Φ.apply σB)) +
        hilbertSchmidtNorm (CFC.sqrt Y₁ - CFC.sqrt Y₂) := by
    rw [hsplit]
    linarith [hilbertSchmidtNorm_add_le (T₁ + T₂) T₃, hilbertSchmidtNorm_add_le T₁ T₂]
  have hbd := traceNorm_mul_conjTranspose_sub_le G₁ G₂
  rw [generalPetzFactor_mul_conjTranspose Φ ρB hΦρBC.posSemidef,
    generalPetzFactor_mul_conjTranspose Φ σB hΦωBC.posSemidef] at hbd
  calc (generalPetzMapTensorId Φ ρB Y₁ - generalPetzMapTensorId Φ σB Y₂).traceNorm
      ≤ (hilbertSchmidtNorm G₁ + hilbertSchmidtNorm G₂) * hilbertSchmidtNorm (G₁ - G₂) := hbd
    _ ≤ 2 * hilbertSchmidtNorm (G₁ - G₂) := by
        nlinarith [hilbertSchmidtNorm_nonneg (G₁ - G₂)]
    _ ≤ 2 * hilbertSchmidtNorm (CFC.sqrt ρB - CFC.sqrt σB) +
        2 * hilbertSchmidtNorm (CFC.sqrt (Φ.apply ρB) - CFC.sqrt (Φ.apply σB)) +
        2 * hilbertSchmidtNorm (CFC.sqrt Y₁ - CFC.sqrt Y₂) := by linarith

end GeneralPetzContinuity

end Papers.arxiv_2209_02240
