module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Talkington, Daniel Turizo, Santiago
   Grijalva, Jorge Fernandez, Daniel K. Molzahn, "Conditions for Estimation of Sensitivities of
   Voltage Magnitudes to Complex Power Injections", arXiv:2212.01471 (v2),
   https://arxiv.org/abs/2212.01471, DOI: https://doi.org/10.1109/TPWRS.2023.3237505. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2212_01471.PowerFlow

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Inverse Jacobian Sensitivity Submatrices, Underdetermined Nullspace, and Encoding Operators

Inverse power flow Jacobian sensitivity blocks, the wide `n × 2n` voltage-magnitude sensitivity
operator `S̃ = [S^v_p  S^v_q]`, rank-nullity and infinite-fiber properties of the underdetermined
phaseless system, quadratic positive definiteness on general real matrices, and bus power-factor
encoding matrices.

## Main declarations

- `sensThetaP`, `sensThetaQ`, `sensVP`, `sensVQ`, `wideSensitivity`: inverse Jacobian sensitivity
  blocks and wide `n × 2n` voltage-magnitude sensitivity operator, together with
  `powerFlowJacobian_mulVec_iff_inv`.
- `rank_wideSensitivity_le`, `rank_add_nullity_wideSensitivity`, `nullity_wideSensitivity_pos`,
  `infinite_solutions_wideSensitivity`: rank bound `rank(S̃) ≤ n`, rank-nullity identity
  `rank(S̃) + nullity(S̃) = 2n`, positive nullspace dimension, and infinite solution fiber.
- `IsQuadPosDef`, `isQuadPosDef_of_posDef`, `isQuadPosDef_iff_symmPart_posDef`,
  `IsQuadPosDef.isUnit`: quadratic positive definiteness `0 < x ⬝ᵥ A *ᵥ x` (`x ≠ 0`) for general
  (not necessarily symmetric) real square matrices.
- `powerFactorRatio`, `posPowerFactorRatio`, `powerFactorMatrix`, `posPowerFactorMatrix`,
  `encodedSensitivityP`, `encodedSensitivityQ`: bus power-factor ratios, diagonal encoding matrices
  `K(α)`, and projected `n × n` sensitivity matrices `S_†` and `S_‡`.

## Source correspondence

Corresponds to `main_final.tex` (`arXiv:2212.01471v2`), Sections
II.B–II.C, III.C, IV.A, and IV.C:
- `\label{nr_powerflow}`,
  `\label{eq:underdetermined_nr_inv_system}`: `sensThetaP`, `sensThetaQ`, `sensVP`, `sensVQ`,
  `wideSensitivity`, `powerFlowJacobian_mulVec_iff_inv`, `rank_wideSensitivity_le`,
  `rank_add_nullity_wideSensitivity`, `nullity_wideSensitivity_pos`,
  `infinite_solutions_wideSensitivity`.
- `\label{eq:implicit_representation_def}`, `\label{eq:encoded-matrices}`: `powerFactorRatio`,
  `posPowerFactorRatio`, `powerFactorMatrix`, `posPowerFactorMatrix`, `encodedSensitivityP`,
  `encodedSensitivityQ`.

## Formalization Notes

None in this module (in Section II.C line 272 prose, the rank-nullity sum for `S̃ ∈ ℝ^{n × 2n}` is
written as `n` rather than `2n`, while the stated consequence `dim(null(S̃)) > 0` for `n ≥ 1` holds
via `rank(S̃) + dim(null(S̃)) = 2n` and `rank(S̃) ≤ n`, proved in
`rank_add_nullity_wideSensitivity` and `nullity_wideSensitivity_pos`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_01471

open scoped Matrix

/-! ### 1. Wide Sensitivity Matrix and Rank-Nullity -/

section WideBasic

variable {N : Type*}

/-- Wide `n × 2n` voltage-magnitude sensitivity matrix `S̃ = [S^v_p  S^v_q]`. -/
def wideSensitivity (S_vp S_vq : Matrix N N ℝ) : Matrix N (N ⊕ N) ℝ :=
  Matrix.fromCols S_vp S_vq

theorem wideSensitivity_def (S_vp S_vq : Matrix N N ℝ) :
    wideSensitivity S_vp S_vq = Matrix.fromCols S_vp S_vq := rfl

@[simp]
theorem wideSensitivity_apply_inl (S_vp S_vq : Matrix N N ℝ) (i j : N) :
    wideSensitivity S_vp S_vq i (Sum.inl j) = S_vp i j := rfl

@[simp]
theorem wideSensitivity_apply_inr (S_vp S_vq : Matrix N N ℝ) (i j : N) :
    wideSensitivity S_vp S_vq i (Sum.inr j) = S_vq i j := rfl

end WideBasic

section WideFintype

variable {N : Type*} [Fintype N]

/-- Action of `wideSensitivity S_vp S_vq` on stacked perturbations `Sum.elim Δp Δq` equals
`S_vp *ᵥ Δp + S_vq *ᵥ Δq`. -/
@[simp]
theorem wideSensitivity_mulVec_sumElim (S_vp S_vq : Matrix N N ℝ) (Δp Δq : N → ℝ) :
    wideSensitivity S_vp S_vq *ᵥ Sum.elim Δp Δq = S_vp *ᵥ Δp + S_vq *ᵥ Δq := by
  ext i
  simp [wideSensitivity, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Action of `wideSensitivity S_vp S_vq` on an arbitrary stacked vector `Δx : N ⊕ N → ℝ`. -/
theorem wideSensitivity_mulVec (S_vp S_vq : Matrix N N ℝ) (Δx : N ⊕ N → ℝ) :
    wideSensitivity S_vp S_vq *ᵥ Δx = S_vp *ᵥ (Δx ∘ Sum.inl) + S_vq *ᵥ (Δx ∘ Sum.inr) := by
  have hx : Δx = Sum.elim (Δx ∘ Sum.inl) (Δx ∘ Sum.inr) := by ext (i | i) <;> rfl
  conv_lhs => rw [hx]
  exact wideSensitivity_mulVec_sumElim S_vp S_vq _ _

/-- Row-dimension bound `rank([S^v_p  S^v_q]) ≤ |N|`. -/
theorem rank_wideSensitivity_le (S_vp S_vq : Matrix N N ℝ) :
    (wideSensitivity S_vp S_vq).rank ≤ Fintype.card N :=
  Matrix.rank_le_card_height (wideSensitivity S_vp S_vq)

/-- Exact rank-nullity identity `rank(S̃) + finrank(ker(S̃)) = 2 |N|` for `S̃ ∈ ℝ^{n × 2n}`. -/
theorem rank_add_nullity_wideSensitivity (S_vp S_vq : Matrix N N ℝ) :
    (wideSensitivity S_vp S_vq).rank +
        Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (wideSensitivity S_vp S_vq))) =
      2 * Fintype.card N := by
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (Matrix.mulVecLin (wideSensitivity S_vp S_vq))
  rw [Matrix.rank, hrn, Module.finrank_pi, Fintype.card_sum, two_mul]

/-- For a nonempty PQ bus set (`|N| ≥ 1`), the wide sensitivity matrix `S̃ ∈ ℝ^{n × 2n}` has
strictly positive nullity `dim(ker(S̃)) ≥ |N| > 0`. -/
theorem nullity_wideSensitivity_pos [Nonempty N] (S_vp S_vq : Matrix N N ℝ) :
    0 < Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (wideSensitivity S_vp S_vq))) := by
  have hcard : 0 < Fintype.card N := Fintype.card_pos
  have hle := rank_wideSensitivity_le S_vp S_vq
  have hrn := rank_add_nullity_wideSensitivity S_vp S_vq
  omega

/-- Whenever `Δv = S̃ Δx₀` is solvable on a nonempty PQ bus set, the affine solution set
`{Δx ∈ ℝ^{2n} | S̃ Δx = Δv}` is infinite. -/
theorem infinite_solutions_wideSensitivity [Nonempty N] (S_vp S_vq : Matrix N N ℝ)
    {Δv : N → ℝ} (hsol : ∃ Δx : N ⊕ N → ℝ, wideSensitivity S_vp S_vq *ᵥ Δx = Δv) :
    {Δx : N ⊕ N → ℝ | wideSensitivity S_vp S_vq *ᵥ Δx = Δv}.Infinite := by
  obtain ⟨Δx₀, hΔx₀⟩ := hsol
  have hpos := nullity_wideSensitivity_pos S_vp S_vq
  have hne_bot : LinearMap.ker (Matrix.mulVecLin (wideSensitivity S_vp S_vq)) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hw0 : wideSensitivity S_vp S_vq *ᵥ w = 0 := hw_ker
  refine Set.infinite_of_injective_forall_mem (f := fun c : ℝ ↦ Δx₀ + c • w) ?_ ?_
  · intro c₁ c₂ hc
    have hsub : (c₁ - c₂) • w = 0 := by
      calc
        (c₁ - c₂) • w = (Δx₀ + c₁ • w) - (Δx₀ + c₂ • w) := by rw [sub_smul]; abel
        _ = 0 := sub_eq_zero.mpr hc
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hw_ne)
  · intro c
    simp [Matrix.mulVec_add, Matrix.mulVec_smul, hΔx₀, hw0]

end WideFintype

/-! ### 2. Inverse Power Flow Jacobian Sensitivity Submatrices -/

section InverseBlocks

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Upper-left inverse Jacobian block `S^θ_p = (J⁻¹)_{11}` (phase-to-active sensitivity). -/
def sensThetaP (J : Matrix (N ⊕ N) (N ⊕ N) ℝ) : Matrix N N ℝ :=
  J⁻¹.toBlocks₁₁

/-- Upper-right inverse Jacobian block `S^θ_q = (J⁻¹)_{12}` (phase-to-reactive sensitivity). -/
def sensThetaQ (J : Matrix (N ⊕ N) (N ⊕ N) ℝ) : Matrix N N ℝ :=
  J⁻¹.toBlocks₁₂

/-- Lower-left inverse Jacobian block `S^v_p = (J⁻¹)_{21}` (voltage-magnitude-to-active
sensitivity). -/
def sensVP (J : Matrix (N ⊕ N) (N ⊕ N) ℝ) : Matrix N N ℝ :=
  J⁻¹.toBlocks₂₁

/-- Lower-right inverse Jacobian block `S^v_q = (J⁻¹)_{22}` (voltage-magnitude-to-reactive
sensitivity). -/
def sensVQ (J : Matrix (N ⊕ N) (N ⊕ N) ℝ) : Matrix N N ℝ :=
  J⁻¹.toBlocks₂₂

theorem sensThetaP_def (J : Matrix (N ⊕ N) (N ⊕ N) ℝ) : sensThetaP J = J⁻¹.toBlocks₁₁ := rfl
theorem sensThetaQ_def (J : Matrix (N ⊕ N) (N ⊕ N) ℝ) : sensThetaQ J = J⁻¹.toBlocks₁₂ := rfl
theorem sensVP_def (J : Matrix (N ⊕ N) (N ⊕ N) ℝ) : sensVP J = J⁻¹.toBlocks₂₁ := rfl
theorem sensVQ_def (J : Matrix (N ⊕ N) (N ⊕ N) ℝ) : sensVQ J = J⁻¹.toBlocks₂₂ := rfl

theorem inv_eq_fromBlocks_sens (J : Matrix (N ⊕ N) (N ⊕ N) ℝ) :
    J⁻¹ = Matrix.fromBlocks (sensThetaP J) (sensThetaQ J) (sensVP J) (sensVQ J) :=
  (Matrix.fromBlocks_toBlocks J⁻¹).symm

/-- Equivalence between the forward Newton-Raphson linearization `[Δp; Δq] = J [Δθ; Δv]` and the
inverse sensitivity relation `[Δθ; Δv] = J⁻¹ [Δp; Δq]` when `J` is nonsingular, together with
extraction of the phaseless voltage-magnitude equation `Δv = S̃ [Δp; Δq]`. -/
theorem powerFlowJacobian_mulVec_iff_inv {J : Matrix (N ⊕ N) (N ⊕ N) ℝ} (hJ : IsUnit J)
    (Δθ Δv Δp Δq : N → ℝ) :
    (J *ᵥ Sum.elim Δθ Δv = Sum.elim Δp Δq ↔
        Sum.elim Δθ Δv =
          Matrix.fromBlocks (sensThetaP J) (sensThetaQ J) (sensVP J) (sensVQ J) *ᵥ
            Sum.elim Δp Δq) ∧
      (J *ᵥ Sum.elim Δθ Δv = Sum.elim Δp Δq →
        Δv = wideSensitivity (sensVP J) (sensVQ J) *ᵥ Sum.elim Δp Δq) := by
  have hdet : IsUnit J.det := J.isUnit_iff_isUnit_det.mp hJ
  rw [← inv_eq_fromBlocks_sens J]
  have hiff : J *ᵥ Sum.elim Δθ Δv = Sum.elim Δp Δq ↔ Sum.elim Δθ Δv = J⁻¹ *ᵥ Sum.elim Δp Δq := by
    constructor
    · intro h
      calc
        Sum.elim Δθ Δv = (J⁻¹ * J) *ᵥ Sum.elim Δθ Δv := by
          rw [Matrix.nonsing_inv_mul J hdet, Matrix.one_mulVec]
        _ = J⁻¹ *ᵥ Sum.elim Δp Δq := by rw [← Matrix.mulVec_mulVec, h]
    · intro h
      rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J hdet, Matrix.one_mulVec]
  refine ⟨hiff, fun h ↦ ?_⟩
  have hinv := hiff.mp h
  rw [inv_eq_fromBlocks_sens J, Matrix.fromBlocks_mulVec] at hinv
  have h2 : Δv = sensVP J *ᵥ Δp + sensVQ J *ᵥ Δq := by
    ext i
    simpa using congr_fun hinv (Sum.inr i)
  rw [h2, wideSensitivity_mulVec_sumElim]

end InverseBlocks

/-! ### 3. Quadratic Positive Definiteness and Power-Factor Encoding Operators -/

section QuadPosDef

variable {N : Type*} [Fintype N]

/-- Quadratic positive definiteness `∀ x ≠ 0, 0 < x ⬝ᵥ A *ᵥ x` for a general (not necessarily
symmetric) real square matrix `A : Matrix N N ℝ`. -/
def IsQuadPosDef (A : Matrix N N ℝ) : Prop :=
  ∀ x : N → ℝ, x ≠ 0 → 0 < dotProduct x (A *ᵥ x)

theorem isQuadPosDef_def (A : Matrix N N ℝ) :
    IsQuadPosDef A = ∀ x : N → ℝ, x ≠ 0 → 0 < dotProduct x (A *ᵥ x) := rfl

@[simp]
theorem isQuadPosDef_iff (A : Matrix N N ℝ) :
    IsQuadPosDef A ↔ ∀ x : N → ℝ, x ≠ 0 → 0 < dotProduct x (A *ᵥ x) := Iff.rfl

/-- Every symmetric `Matrix.PosDef` real matrix satisfies `IsQuadPosDef`. -/
theorem isQuadPosDef_of_posDef {A : Matrix N N ℝ} (hA : A.PosDef) : IsQuadPosDef A := by
  intro x hx
  simpa using hA.dotProduct_mulVec_pos hx

/-- `IsQuadPosDef A` holds if and only if the symmetric part `(1/2) • (A + Aᵀ)` is symmetric
positive definite (`Matrix.PosDef`). -/
theorem isQuadPosDef_iff_symmPart_posDef (A : Matrix N N ℝ) :
    IsQuadPosDef A ↔ ((2⁻¹ : ℝ) • (A + Aᵀ)).PosDef := by
  have hsymm : ((2⁻¹ : ℝ) • (A + Aᵀ)).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply, Matrix.add_apply,
      Matrix.transpose_apply, smul_eq_mul]
    ring
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  simp only [hsymm, true_and]
  have hquad (x : N → ℝ) :
      dotProduct x (((2⁻¹ : ℝ) • (A + Aᵀ)) *ᵥ x) = dotProduct x (A *ᵥ x) := by
    have htr : dotProduct x (Aᵀ *ᵥ x) = dotProduct x (A *ᵥ x) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, htr, smul_eq_mul]
    ring
  constructor
  · intro h x hx
    rw [star_trivial, hquad]
    exact h x hx
  · intro h x hx
    have hpos := h hx
    rwa [star_trivial, hquad] at hpos

/-- Every real matrix with strictly positive quadratic form (`IsQuadPosDef`) is nonsingular. -/
theorem IsQuadPosDef.isUnit [DecidableEq N] {A : Matrix N N ℝ} (hA : IsQuadPosDef A) :
    IsUnit A := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  by_contra hne
  have h0 : A *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  have hpos := hA (x - y) (sub_ne_zero.mpr hne)
  rw [h0, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

end QuadPosDef

/-- Signed reactive-to-active power-factor ratio `k(σ, α) = σ √(1 - α²) / α` (`σ ∈ {-1, 1}`). -/
def powerFactorRatio (σ α : ℝ) : ℝ :=
  σ * √(1 - α ^ 2) / α

theorem powerFactorRatio_def (σ α : ℝ) : powerFactorRatio σ α = σ * √(1 - α ^ 2) / α := rfl

/-- Nonnegative (inductive/lagging) power-factor ratio `k(α) = √(1 - α²) / α`. -/
def posPowerFactorRatio (α : ℝ) : ℝ :=
  powerFactorRatio 1 α

theorem posPowerFactorRatio_def (α : ℝ) : posPowerFactorRatio α = √(1 - α ^ 2) / α := by
  simp [posPowerFactorRatio, powerFactorRatio]

@[simp]
theorem powerFactorRatio_one_right (σ : ℝ) : powerFactorRatio σ 1 = 0 := by
  simp [powerFactorRatio]

@[simp]
theorem posPowerFactorRatio_one : posPowerFactorRatio 1 = 0 := by
  simp [posPowerFactorRatio]

section PowerFactorDiag

variable {N : Type*} [DecidableEq N]

/-- Diagonal bus power-factor encoding matrix `K(σ, α) = diag(σ_i √(1 - α_i²) / α_i)`. -/
def powerFactorMatrix (σ α : N → ℝ) : Matrix N N ℝ :=
  Matrix.diagonal fun i ↦ powerFactorRatio (σ i) (α i)

theorem powerFactorMatrix_def (σ α : N → ℝ) :
    powerFactorMatrix σ α = Matrix.diagonal fun i ↦ powerFactorRatio (σ i) (α i) := rfl

@[simp]
theorem powerFactorMatrix_apply_same (σ α : N → ℝ) (i : N) :
    powerFactorMatrix σ α i i = powerFactorRatio (σ i) (α i) := by
  simp [powerFactorMatrix]

theorem powerFactorMatrix_apply_ne (σ α : N → ℝ) {i j : N} (hij : i ≠ j) :
    powerFactorMatrix σ α i j = 0 := by
  simp [powerFactorMatrix, hij]

/-- Nonnegative diagonal bus power-factor encoding matrix `K(α) = diag(√(1 - α_i²) / α_i)`. -/
def posPowerFactorMatrix (α : N → ℝ) : Matrix N N ℝ :=
  powerFactorMatrix (fun _ ↦ 1) α

theorem posPowerFactorMatrix_def (α : N → ℝ) :
    posPowerFactorMatrix α = Matrix.diagonal fun i ↦ posPowerFactorRatio (α i) := rfl

end PowerFactorDiag

section EncodedSens

variable {N : Type*} [Fintype N]

/-- Active-power-projected `n × n` voltage sensitivity matrix `S_†(K) = S^v_p + S^v_q K`. -/
def encodedSensitivityP (S_vp S_vq K : Matrix N N ℝ) : Matrix N N ℝ :=
  S_vp + S_vq * K

theorem encodedSensitivityP_def (S_vp S_vq K : Matrix N N ℝ) :
    encodedSensitivityP S_vp S_vq K = S_vp + S_vq * K := rfl

/-- Reactive-power-projected `n × n` voltage sensitivity matrix `S_‡(K) = S^v_p K⁻¹ + S^v_q`. -/
def encodedSensitivityQ [DecidableEq N] (S_vp S_vq K : Matrix N N ℝ) : Matrix N N ℝ :=
  S_vp * K⁻¹ + S_vq

theorem encodedSensitivityQ_def [DecidableEq N] (S_vp S_vq K : Matrix N N ℝ) :
    encodedSensitivityQ S_vp S_vq K = S_vp * K⁻¹ + S_vq := rfl

end EncodedSens

end Papers.arxiv_2212_01471
