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

public import PaperLib.Analysis.Matrix.OperatorNormFrobenius
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2212_01471.SensitivityModel

/-!
# Power-Factor Encoding, Neumann-Series Invertibility Conditions, and Feasibility Bounds

Nodal power-factor perturbation encoding, Schur complement formulas for voltage-magnitude
sensitivity blocks, the Neumann-series invertibility hierarchy for `S̃_†`, and inverse power-factor
feasibility bounds.

## Main declarations

- `reactive_eq_powerFactorRatio_mul_iff`, `sub_eq_powerFactorMatrix_mulVec_sub`,
  `powerFactorMatrix_isUnit_iff_mem_Ioo`, `powerFactorMatrix_inv_eq_diagonal`,
  `powerFactorMatrix_mul_inv_and_mulVec_iff`, `wideSensitivity_eq_encodedSensitivityP_mulVec`,
  `isUnit_encodedSensitivityP_iff_existsUnique`.
- `isUnit_schur_jacobian_of_isUnit`, `isUnit_schur_jacobian`, `sensVQ_eq_schur_inv`,
  `sensVP_eq_neg_sensVQ_mul`, `encodedSensitivityP_eq_sensVQ_mul`,
  `sensVQ_inv_mul_encodedSensitivityP_mul`.
- `diagMax`, `diagMin`, `diagSpread`, `diagSpreadMatrix`, `neumannRefMatrix`,
  `l2_opNorm_diagSpreadMatrix`, `diagSpread_posPowerFactorRatio`.
- `thm1_neumann_opNorm`, `thm1_neumann_norm_mul`, `thm1_neumann_spread`,
  `isQuadPosDef_neumannRefMatrix_of_nonpos`, `isQuadPosDef_neumannRefMatrix_of_neg_quadPosDef`,
  `thm1_singular_M_ac_counterexample`.
- `powerFactorRatioInv`, `powerFactorRatioInv_comp_powerFactorRatio`,
  `posPowerFactorRatio_comp_powerFactorRatioInv`, `strictAntiOn_posPowerFactorRatio`,
  `strictAntiOn_powerFactorRatioInv`, `alpha_min_gt_threshold_iff_spread_lt`,
  `alpha_min_gt_threshold_iff_of_alpha_max_eq_one`, `thm1_neumann_alpha_min_bound`.

## Source correspondence

Corresponds to `main_final.tex` (`arXiv:2212.01471v2`), Sections
III.C, IV.A, IV.B, and Appendix A.3:
- `\label{lemma:K_matrix}`,
  `\label{eq:introducing_stilde_dagger}`: `reactive_eq_powerFactorRatio_mul_iff`,
  `powerFactorMatrix_isUnit_iff_mem_Ioo`, `powerFactorMatrix_inv_eq_diagonal`,
  `powerFactorMatrix_mul_inv_and_mulVec_iff`, `wideSensitivity_eq_encodedSensitivityP_mulVec`.
- `\label{assum:nonsingular_jacobian}`, `\label{eq:inv_condition_2}`:
  `sensVQ_eq_schur_inv`, `sensVP_eq_neg_sensVQ_mul`, `encodedSensitivityP_eq_sensVQ_mul`,
  `sensVQ_inv_mul_encodedSensitivityP_eq_neumann_mul`, `thm1_neumann_opNorm`,
  `thm1_neumann_norm_mul`, `thm1_neumann_spread`.
- `\label{lemma:k_inverse_func}`,
  `\label{apdx:proof_of_k_inv}`: `powerFactorRatioInv`,
  `powerFactorRatioInv_comp_powerFactorRatio`, `posPowerFactorRatio_comp_powerFactorRatioInv`,
  `alpha_min_gt_threshold_iff_spread_lt`, `thm1_neumann_alpha_min_bound`.

## Formalization Notes

In `arXiv:2212.01471v2`, Section IV.A, proof of Theorem 1 (`\label{thm1:suff_cond}`, lines
739–740), factoring `(S^v_q)⁻¹ S̃_† (∂p/∂θ) = M - ΔK (∂p/∂θ)` into
`M (I - M⁻¹ ΔK ∂p/∂θ)` annotates `M = k_max (∂p/∂θ) - ∂q/∂θ` with `M ≻ 0` and applies `M⁻¹`, while
Assumption 1 assumes nonsingularity of `J` and positive
definiteness of `∂p/∂θ` without constraining `∂q/∂θ`. On a passive resistive-inductive radial AC
network satisfying Assumption 1 with strictly positive injections, `α_1 ∈ (0, 1)`, and zero spread
`Δk = 0`, `M` and `S̃_†` can vanish simultaneously (`thm1_singular_M_ac_counterexample`). Making
`IsUnit M` explicit (and stating uniqueness on the power-factor-consistent subspace `Δq = K Δp` of
Lemma 4) yields `thm1_neumann_opNorm`, `thm1_neumann_norm_mul`, and `thm1_neumann_spread`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_01471

open Complex (I)
open scoped Matrix

/-! ### 1. Power-Factor Perturbation Encoding and Invertibility -/

/-- For `α ∈ (0, 1]` and `0 ≤ p`, `p = α √(p² + q²)` holds iff `q = ± (√(1 - α²) / α) p`. -/
theorem reactive_eq_powerFactorRatio_mul_iff {α p : ℝ} (hα : α ∈ Set.Ioc 0 1) (hp : 0 ≤ p)
    (q : ℝ) : p = α * apparentPower p q ↔ ∃ σ : ℝ, |σ| = 1 ∧ q = powerFactorRatio σ α * p := by
  have hα_ne : α ≠ 0 := hα.1.ne'
  have h1α : 0 ≤ 1 - α ^ 2 := by nlinarith [hα.1, hα.2]
  constructor
  · intro hp_eq
    have hsq : p ^ 2 = α ^ 2 * (p ^ 2 + q ^ 2) := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ p ^ 2 + q ^ 2), ← apparentPower_def, ← mul_pow,
        ← hp_eq]
    have hq_sq : (α * q) ^ 2 = (√(1 - α ^ 2) * p) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt h1α]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hq_sq with hpos | hneg
    · exact ⟨1, by norm_num, by
        rw [powerFactorRatio_def, one_mul, div_mul_eq_mul_div, eq_div_iff hα_ne, mul_comm, hpos]⟩
    · exact ⟨-1, by norm_num, by
        rw [powerFactorRatio_def, neg_one_mul, div_mul_eq_mul_div, eq_div_iff hα_ne]; linarith⟩
  · rintro ⟨σ, hσ, hq⟩
    have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
    have hαq : α * q = σ * √(1 - α ^ 2) * p := by rw [hq, powerFactorRatio_def]; field_simp
    refine (sq_eq_sq₀ hp (mul_nonneg hα.1.le (apparentPower_nonneg p q))).mp ?_
    rw [apparentPower_def, mul_pow, Real.sq_sqrt (by positivity)]
    calc
      p ^ 2 = α ^ 2 * p ^ 2 + (σ * √(1 - α ^ 2) * p) ^ 2 := by
          rw [mul_pow, mul_pow, hσ2, one_mul, Real.sq_sqrt h1α]; ring
      _ = α ^ 2 * (p ^ 2 + q ^ 2) := by rw [← hαq]; ring

/-- Coupling `Δq = K *ᵥ Δp` projects `wideSensitivity` onto `encodedSensitivityP S_vp S_vq K`. -/
theorem wideSensitivity_mulVec_eq_encodedSensitivityP_mulVec {N : Type*} [Fintype N]
    (S_vp S_vq K : Matrix N N ℝ) {Δp Δq : N → ℝ} (hΔq : Δq = K *ᵥ Δp) :
    wideSensitivity S_vp S_vq *ᵥ Sum.elim Δp Δq = encodedSensitivityP S_vp S_vq K *ᵥ Δp := by
  rw [wideSensitivity_mulVec_sumElim, hΔq, Matrix.mulVec_mulVec, ← Matrix.add_mulVec,
    ← encodedSensitivityP_def]

section EncodingLemmas

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Under constant nodal power factors (`q = K p` and `q₀ = K p₀`), `q - q₀ = K (p - p₀)`. -/
theorem sub_eq_powerFactorMatrix_mulVec_sub {σ α p p₀ q q₀ : N → ℝ}
    (hq : q = powerFactorMatrix σ α *ᵥ p) (hq₀ : q₀ = powerFactorMatrix σ α *ᵥ p₀) :
    q - q₀ = powerFactorMatrix σ α *ᵥ (p - p₀) := by rw [hq, hq₀, ← Matrix.mulVec_sub]

/-- For `α_i ∈ [0, 1]` and `|σ_i| = 1`, `∀ i, α_i ∈ (0, 1)` iff `∀ i, α_i ≠ 0` and
`powerFactorMatrix σ α` is nonsingular. -/
theorem powerFactorMatrix_isUnit_iff_mem_Ioo {σ α : N → ℝ} (hσ : ∀ i, |σ i| = 1)
    (hα : ∀ i, α i ∈ Set.Icc 0 1) :
    (∀ i, α i ∈ Set.Ioo 0 1) ↔ (∀ i, α i ≠ 0) ∧ IsUnit (powerFactorMatrix σ α) := by
  rw [powerFactorMatrix_def, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  refine ⟨fun h ↦ ⟨fun i ↦ (h i).1.ne', fun i ↦ isUnit_iff_ne_zero.mpr ?_⟩,
    fun ⟨hne, hunit⟩ i ↦ ?_⟩
  · have hσ_ne : σ i ≠ 0 := fun h0 ↦ by simpa [h0] using hσ i
    rw [powerFactorRatio_def]
    exact div_ne_zero
      (mul_ne_zero hσ_ne (Real.sqrt_pos.mpr (by nlinarith [(h i).1, (h i).2])).ne') (h i).1.ne'
  · have hk_ne : powerFactorRatio (σ i) (α i) ≠ 0 := isUnit_iff_ne_zero.mp (hunit i)
    exact ⟨lt_of_le_of_ne (hα i).1 (hne i).symm,
      lt_of_le_of_ne (hα i).2 fun h1 ↦ hk_ne (by rw [h1, powerFactorRatio_one_right])⟩

/-- Explicit diagonal inverse of `powerFactorMatrix σ α` when `α_i ∈ (0, 1)` and `|σ_i| = 1`. -/
theorem powerFactorMatrix_inv_eq_diagonal {σ α : N → ℝ} (hσ : ∀ i, |σ i| = 1)
    (hα : ∀ i, α i ∈ Set.Ioo 0 1) :
    (powerFactorMatrix σ α)⁻¹ = Matrix.diagonal (fun i ↦ σ i * α i / √(1 - α i ^ 2)) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [powerFactorMatrix_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := N) (α := ℝ) using 2; ext i
  have hσ2 : σ i ^ 2 = 1 := by rw [← sq_abs, hσ i, one_pow]
  have hα_ne : α i ≠ 0 := (hα i).1.ne'
  have hsqrt_ne : √(1 - α i ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith [(hα i).1, (hα i).2])).ne'
  rw [powerFactorRatio_def]; field_simp; exact hσ2

/-- Mutual inverse identities `K K⁻¹ = K⁻¹ K = I` and `Δq = K Δp ↔ Δp = K⁻¹ Δq` on `(0, 1)`. -/
theorem powerFactorMatrix_mul_inv_and_mulVec_iff {σ α : N → ℝ} (hσ : ∀ i, |σ i| = 1)
    (hα : ∀ i, α i ∈ Set.Ioo 0 1) :
    powerFactorMatrix σ α * (powerFactorMatrix σ α)⁻¹ = 1 ∧
      (powerFactorMatrix σ α)⁻¹ * powerFactorMatrix σ α = 1 ∧
      ∀ Δp Δq : N → ℝ,
        Δq = powerFactorMatrix σ α *ᵥ Δp ↔ Δp = (powerFactorMatrix σ α)⁻¹ *ᵥ Δq := by
  have hdet := (powerFactorMatrix σ α).isUnit_iff_isUnit_det.mp
    ((powerFactorMatrix_isUnit_iff_mem_Ioo hσ (fun i ↦ Set.Ioo_subset_Icc_self (hα i))).mp hα).2
  have hmul := Matrix.mul_nonsing_inv _ hdet
  have hinv_mul := Matrix.nonsing_inv_mul _ hdet
  refine ⟨hmul, hinv_mul, fun Δp Δq ↦ ⟨fun hq ↦ ?_, fun hp ↦ ?_⟩⟩
  · rw [hq, Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec]
  · rw [hp, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]

/-- Under constant-power-factor coupling `Δq = powerFactorMatrix σ α *ᵥ Δp`, the voltage deviation
`wideSensitivity S_vp S_vq *ᵥ [Δp; Δq]` equals `encodedSensitivityP` applied to `Δp`. -/
theorem wideSensitivity_eq_encodedSensitivityP_mulVec (S_vp S_vq : Matrix N N ℝ) (σ α : N → ℝ)
    {Δp Δq : N → ℝ} (hΔq : Δq = powerFactorMatrix σ α *ᵥ Δp) :
    wideSensitivity S_vp S_vq *ᵥ Sum.elim Δp Δq =
      encodedSensitivityP S_vp S_vq (powerFactorMatrix σ α) *ᵥ Δp :=
  wideSensitivity_mulVec_eq_encodedSensitivityP_mulVec S_vp S_vq (powerFactorMatrix σ α) hΔq

/-- `encodedSensitivityP S_vp S_vq K` is nonsingular iff every `Δv` admits a unique `K`-coupled
perturbation `Δx = [Δp; Δq]` satisfying `Δq = K Δp` and `S̃ Δx = Δv`. -/
theorem isUnit_encodedSensitivityP_iff_existsUnique (S_vp S_vq K : Matrix N N ℝ) :
    IsUnit (encodedSensitivityP S_vp S_vq K) ↔ ∀ Δv : N → ℝ, ∃! Δx : N ⊕ N → ℝ,
      Δx ∘ Sum.inr = K *ᵥ (Δx ∘ Sum.inl) ∧ wideSensitivity S_vp S_vq *ᵥ Δx = Δv := by
  let S_dag := encodedSensitivityP S_vp S_vq K
  constructor
  · intro hS Δv
    have hdet : IsUnit S_dag.det := S_dag.isUnit_iff_isUnit_det.mp hS
    refine ⟨Sum.elim (S_dag⁻¹ *ᵥ Δv) (K *ᵥ (S_dag⁻¹ *ᵥ Δv)), ⟨rfl, ?_⟩, ?_⟩
    · rw [wideSensitivity_mulVec_eq_encodedSensitivityP_mulVec S_vp S_vq K rfl]
      change S_dag *ᵥ (S_dag⁻¹ *ᵥ Δv) = Δv
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S_dag hdet, Matrix.one_mulVec]
    · rintro Δx ⟨hq, hv⟩
      have hx : Δx = Sum.elim (Δx ∘ Sum.inl) (Δx ∘ Sum.inr) := by ext (i | i) <;> rfl
      have hv' : S_dag *ᵥ (Δx ∘ Sum.inl) = Δv := by
        rw [← wideSensitivity_mulVec_eq_encodedSensitivityP_mulVec S_vp S_vq K hq, ← hx, hv]
      have hp : Δx ∘ Sum.inl = S_dag⁻¹ *ᵥ Δv := by
        rw [← hv', Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul S_dag hdet, Matrix.one_mulVec]
      rw [hx, hq, hp]
  · intro hex
    rw [← Matrix.mulVec_injective_iff_isUnit]; intro p₁ p₂ hp
    obtain ⟨_, _, huniq⟩ := hex (S_dag *ᵥ p₁)
    have h1 := huniq (Sum.elim p₁ (K *ᵥ p₁))
      ⟨rfl, wideSensitivity_mulVec_eq_encodedSensitivityP_mulVec S_vp S_vq K rfl⟩
    have h2 := huniq (Sum.elim p₂ (K *ᵥ p₂))
      ⟨rfl, (wideSensitivity_mulVec_eq_encodedSensitivityP_mulVec S_vp S_vq K rfl).trans hp.symm⟩
    ext i; exact congr_fun (h1.trans h2.symm) (Sum.inl i)

/-! ### 2. Schur Complement Identities and Neumann-Series Sufficient Conditions -/

private lemma isUnit_inv_of_isUnit {A : Matrix N N ℝ} (hA : IsUnit A) : IsUnit A⁻¹ :=
  let hdet := A.isUnit_iff_isUnit_det.mp hA
  ⟨⟨A⁻¹, A, Matrix.nonsing_inv_mul A hdet, Matrix.mul_nonsing_inv A hdet⟩, rfl⟩

/-- Nonsingularity of `J_qv - J_qθ J_pθ⁻¹ J_pv` when `J` and `J_pθ` are nonsingular. -/
theorem isUnit_schur_jacobian_of_isUnit {J_pθ J_pv J_qθ J_qv : Matrix N N ℝ}
    (hJ : IsUnit (powerFlowJacobian J_pθ J_pv J_qθ J_qv)) (hPθ : IsUnit J_pθ) :
    IsUnit (J_qv - J_qθ * J_pθ⁻¹ * J_pv) := by
  obtain ⟨_⟩ := hPθ.nonempty_invertible
  rwa [powerFlowJacobian_def, Matrix.isUnit_fromBlocks_iff_of_invertible₁₁,
    Matrix.invOf_eq_nonsing_inv] at hJ

/-- Nonsingularity of `J_qv - J_qθ J_pθ⁻¹ J_pv` under `IsUnit J` and `IsQuadPosDef J_pθ`. -/
theorem isUnit_schur_jacobian {J_pθ J_pv J_qθ J_qv : Matrix N N ℝ}
    (hJ : IsUnit (powerFlowJacobian J_pθ J_pv J_qθ J_qv)) (hPθ : IsQuadPosDef J_pθ) :
    IsUnit (J_qv - J_qθ * J_pθ⁻¹ * J_pv) :=
  isUnit_schur_jacobian_of_isUnit hJ hPθ.isUnit

private lemma inv_powerFlowJacobian_eq {J_pθ J_pv J_qθ J_qv : Matrix N N ℝ}
    (hJ : IsUnit (powerFlowJacobian J_pθ J_pv J_qθ J_qv)) (hPθ : IsUnit J_pθ) :
    let S := (J_qv - J_qθ * J_pθ⁻¹ * J_pv)⁻¹
    (powerFlowJacobian J_pθ J_pv J_qθ J_qv)⁻¹ = Matrix.fromBlocks
      (J_pθ⁻¹ + J_pθ⁻¹ * J_pv * S * J_qθ * J_pθ⁻¹) (-(J_pθ⁻¹ * J_pv * S))
      (-(S * J_qθ * J_pθ⁻¹)) S := by
  intro S
  have hS := isUnit_schur_jacobian_of_isUnit hJ hPθ
  obtain ⟨_⟩ := hPθ.nonempty_invertible
  have hS' : IsUnit (J_qv - J_qθ * ⅟J_pθ * J_pv) := by rwa [Matrix.invOf_eq_nonsing_inv]
  obtain ⟨_⟩ := hS'.nonempty_invertible
  rw [powerFlowJacobian_def] at hJ ⊢
  obtain ⟨_⟩ := hJ.nonempty_invertible
  rw [← Matrix.invOf_eq_nonsing_inv, Matrix.invOf_fromBlocks₁₁_eq]
  simp only [Matrix.invOf_eq_nonsing_inv, S]

/-- Schur complement formula `S^v_q = (J_qv - J_qθ J_pθ⁻¹ J_pv)⁻¹` and nonsingularity of `S^v_q`. -/
theorem sensVQ_eq_schur_inv {J_pθ J_pv J_qθ J_qv : Matrix N N ℝ}
    (hJ : IsUnit (powerFlowJacobian J_pθ J_pv J_qθ J_qv)) (hPθ : IsUnit J_pθ) :
    sensVQ (powerFlowJacobian J_pθ J_pv J_qθ J_qv) = (J_qv - J_qθ * J_pθ⁻¹ * J_pv)⁻¹ ∧
      IsUnit (sensVQ (powerFlowJacobian J_pθ J_pv J_qθ J_qv)) := by
  have heq : sensVQ (powerFlowJacobian J_pθ J_pv J_qθ J_qv) = (J_qv - J_qθ * J_pθ⁻¹ * J_pv)⁻¹ := by
    rw [sensVQ_def, inv_powerFlowJacobian_eq hJ hPθ, Matrix.toBlocks_fromBlocks₂₂]
  exact ⟨heq, heq ▸ isUnit_inv_of_isUnit (isUnit_schur_jacobian_of_isUnit hJ hPθ)⟩

/-- Schur complement identity `S^v_p = -S^v_q J_qθ J_pθ⁻¹`. -/
theorem sensVP_eq_neg_sensVQ_mul {J_pθ J_pv J_qθ J_qv : Matrix N N ℝ}
    (hJ : IsUnit (powerFlowJacobian J_pθ J_pv J_qθ J_qv)) (hPθ : IsUnit J_pθ) :
    sensVP (powerFlowJacobian J_pθ J_pv J_qθ J_qv) =
      -(sensVQ (powerFlowJacobian J_pθ J_pv J_qθ J_qv) * J_qθ * J_pθ⁻¹) := by
  rw [sensVP_def, (sensVQ_eq_schur_inv hJ hPθ).1, inv_powerFlowJacobian_eq hJ hPθ,
    Matrix.toBlocks_fromBlocks₂₁]

/-- Factored representation `S̃_† = S^v_q (K - J_qθ J_pθ⁻¹)`. -/
theorem encodedSensitivityP_eq_sensVQ_mul {J_pθ J_pv J_qθ J_qv : Matrix N N ℝ}
    (hJ : IsUnit (powerFlowJacobian J_pθ J_pv J_qθ J_qv)) (hPθ : IsUnit J_pθ) (K : Matrix N N ℝ) :
    let J := powerFlowJacobian J_pθ J_pv J_qθ J_qv
    encodedSensitivityP (sensVP J) (sensVQ J) K = sensVQ J * (K - J_qθ * J_pθ⁻¹) := by
  intro J
  rw [encodedSensitivityP_def, sensVP_eq_neg_sensVQ_mul hJ hPθ, mul_sub, Matrix.mul_assoc,
    sub_eq_neg_add]

/-- Two-sided cleared Schur identity `(S^v_q)⁻¹ S̃_† J_pθ = K J_pθ - J_qθ`. -/
theorem sensVQ_inv_mul_encodedSensitivityP_mul {J_pθ J_pv J_qθ J_qv : Matrix N N ℝ}
    (hJ : IsUnit (powerFlowJacobian J_pθ J_pv J_qθ J_qv)) (hPθ : IsUnit J_pθ) (K : Matrix N N ℝ) :
    let J := powerFlowJacobian J_pθ J_pv J_qθ J_qv
    (sensVQ J)⁻¹ * encodedSensitivityP (sensVP J) (sensVQ J) K * J_pθ = K * J_pθ - J_qθ := by
  intro J
  have hdetSVQ := (sensVQ J).isUnit_iff_isUnit_det.mp (sensVQ_eq_schur_inv hJ hPθ).2
  have hdetPθ := J_pθ.isUnit_iff_isUnit_det.mp hPθ
  rw [encodedSensitivityP_eq_sensVQ_mul hJ hPθ K, ← Matrix.mul_assoc (sensVQ J)⁻¹,
    Matrix.nonsing_inv_mul _ hdetSVQ, Matrix.one_mul, sub_mul, Matrix.mul_assoc J_qθ,
    Matrix.nonsing_inv_mul _ hdetPθ, Matrix.mul_one]

end EncodingLemmas

/-- Maximum entry `k_max = max_i k_i` of a nonempty finite diagonal vector `k : N → ℝ`. -/
def diagMax {N : Type*} [Fintype N] [Nonempty N] (k : N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty k

/-- Minimum entry `k_min = min_i k_i` of a nonempty finite diagonal vector `k : N → ℝ`. -/
def diagMin {N : Type*} [Fintype N] [Nonempty N] (k : N → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty k

/-- Spread `Δk = k_max - k_min` between the maximum and minimum entries of `k : N → ℝ`. -/
def diagSpread {N : Type*} [Fintype N] [Nonempty N] (k : N → ℝ) : ℝ := diagMax k - diagMin k

/-- Nonnegative diagonal spread matrix `ΔK = k_max I - diag(k)`. -/
def diagSpreadMatrix {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N] (k : N → ℝ) :
    Matrix N N ℝ := diagMax k • 1 - Matrix.diagonal k

/-- Neumann reference matrix `M = k_max J_pθ - J_qθ` used in the series factorization of `S̃_†`. -/
def neumannRefMatrix {N : Type*} (J_pθ J_qθ : Matrix N N ℝ) (k_max : ℝ) : Matrix N N ℝ :=
  k_max • J_pθ - J_qθ

theorem diagMax_def {N : Type*} [Fintype N] [Nonempty N] (k : N → ℝ) :
    diagMax k = Finset.univ.sup' Finset.univ_nonempty k := rfl
theorem diagMin_def {N : Type*} [Fintype N] [Nonempty N] (k : N → ℝ) :
    diagMin k = Finset.univ.inf' Finset.univ_nonempty k := rfl
theorem diagSpread_def {N : Type*} [Fintype N] [Nonempty N] (k : N → ℝ) :
    diagSpread k = diagMax k - diagMin k := rfl
theorem diagSpreadMatrix_def {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N] (k : N → ℝ) :
    diagSpreadMatrix k = diagMax k • 1 - Matrix.diagonal k := rfl
theorem neumannRefMatrix_def {N : Type*} (J_pθ J_qθ : Matrix N N ℝ) (k_max : ℝ) :
    neumannRefMatrix J_pθ J_qθ k_max = k_max • J_pθ - J_qθ := rfl

/-- If `IsQuadPosDef J_pθ`, `0 < k_max`, and `J_qθ` has nonpositive quadratic form, then
`neumannRefMatrix J_pθ J_qθ k_max` is quadratically positive definite and nonsingular. -/
theorem isQuadPosDef_neumannRefMatrix_of_nonpos {N : Type*} [Fintype N] [DecidableEq N]
    {J_pθ J_qθ : Matrix N N ℝ} {k_max : ℝ} (hPθ : IsQuadPosDef J_pθ) (hk : 0 < k_max)
    (hQθ : ∀ x : N → ℝ, dotProduct x (J_qθ *ᵥ x) ≤ 0) :
    IsQuadPosDef (neumannRefMatrix J_pθ J_qθ k_max) ∧
      IsUnit (neumannRefMatrix J_pθ J_qθ k_max) := by
  have hpos : IsQuadPosDef (neumannRefMatrix J_pθ J_qθ k_max) := by
    rw [isQuadPosDef_iff]; intro x hx
    rw [neumannRefMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    linarith [mul_pos hk (isQuadPosDef_iff _ |>.mp hPθ x hx), hQθ x]
  exact ⟨hpos, hpos.isUnit⟩

/-- If `IsQuadPosDef J_pθ`, `0 ≤ k_max`, and `IsQuadPosDef (-J_qθ)`, then
`neumannRefMatrix J_pθ J_qθ k_max` is quadratically positive definite and nonsingular. -/
theorem isQuadPosDef_neumannRefMatrix_of_neg_quadPosDef {N : Type*} [Fintype N] [DecidableEq N]
    {J_pθ J_qθ : Matrix N N ℝ} {k_max : ℝ} (hPθ : IsQuadPosDef J_pθ) (hk : 0 ≤ k_max)
    (hQθ : IsQuadPosDef (-J_qθ)) :
    IsQuadPosDef (neumannRefMatrix J_pθ J_qθ k_max) ∧
      IsUnit (neumannRefMatrix J_pθ J_qθ k_max) := by
  have hpos : IsQuadPosDef (neumannRefMatrix J_pθ J_qθ k_max) := by
    rw [isQuadPosDef_iff]; intro x hx
    have hq := (isQuadPosDef_iff _).mp hQθ x hx
    rw [Matrix.neg_mulVec, dotProduct_neg] at hq
    rw [neumannRefMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    nlinarith [(isQuadPosDef_iff _).mp hPθ x hx]
  exact ⟨hpos, hpos.isUnit⟩

/-- `posPowerFactorRatio` is nonnegative on `(0, 1]`. -/
theorem posPowerFactorRatio_nonneg {α : ℝ} (hα : α ∈ Set.Ioc 0 1) : 0 ≤ posPowerFactorRatio α := by
  rw [posPowerFactorRatio_def]; exact div_nonneg (Real.sqrt_nonneg _) hα.1.le

/-- `posPowerFactorRatio` is strictly decreasing on `(0, 1]`. -/
theorem strictAntiOn_posPowerFactorRatio : StrictAntiOn posPowerFactorRatio (Set.Ioc 0 1) := by
  intro a ha b hb hab
  simp only [posPowerFactorRatio_def, div_eq_mul_inv]
  have hsqrt := Real.sqrt_lt_sqrt (by nlinarith [hb.1, hb.2]) (by nlinarith [ha.1, hab] :
    1 - b ^ 2 < 1 - a ^ 2)
  exact (mul_le_mul_of_nonneg_left ((inv_lt_inv₀ hb.1 ha.1).mpr hab).le (Real.sqrt_nonneg _))
    |>.trans_lt (mul_lt_mul_of_pos_right hsqrt (inv_pos.mpr ha.1))

section SpreadProperties

variable {N : Type*} [Fintype N] [Nonempty N]

theorem diagMin_le_apply (k : N → ℝ) (i : N) : diagMin k ≤ k i :=
  Finset.inf'_le k (Finset.mem_univ i)
theorem apply_le_diagMax (k : N → ℝ) (i : N) : k i ≤ diagMax k :=
  Finset.le_sup' k (Finset.mem_univ i)
theorem diagMin_le_diagMax (k : N → ℝ) : diagMin k ≤ diagMax k :=
  let ⟨i₀⟩ := ‹Nonempty N›; (diagMin_le_apply k i₀).trans (apply_le_diagMax k i₀)

@[simp]
theorem diagSpread_nonneg (k : N → ℝ) : 0 ≤ diagSpread k := sub_nonneg.mpr (diagMin_le_diagMax k)

theorem diagSpreadMatrix_eq_diagonal [DecidableEq N] (k : N → ℝ) :
    diagSpreadMatrix k = Matrix.diagonal (fun i ↦ diagMax k - k i) := by
  ext i j; by_cases hij : i = j <;> simp [diagSpreadMatrix_def, hij]

/-- On bus power factors `α_i ∈ (0, 1]`, `diagMax (k ∘ α) = k(diagMin α)`. -/
theorem diagMax_posPowerFactorRatio {α : N → ℝ} (hα : ∀ i, α i ∈ Set.Ioc 0 1) :
    diagMax (fun i ↦ posPowerFactorRatio (α i)) = posPowerFactorRatio (diagMin α) := by
  obtain ⟨i_min, _, hi_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty α
  have hmin_mem : diagMin α ∈ Set.Ioc 0 1 := by rw [diagMin_def, hi_min]; exact hα i_min
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
      strictAntiOn_posPowerFactorRatio.antitoneOn hmin_mem (hα i) (diagMin_le_apply α i)) ?_
  rw [diagMin_def, hi_min]; exact apply_le_diagMax (fun i ↦ posPowerFactorRatio (α i)) i_min

/-- On bus power factors `α_i ∈ (0, 1]`, `diagMin (k ∘ α) = k(diagMax α)`. -/
theorem diagMin_posPowerFactorRatio {α : N → ℝ} (hα : ∀ i, α i ∈ Set.Ioc 0 1) :
    diagMin (fun i ↦ posPowerFactorRatio (α i)) = posPowerFactorRatio (diagMax α) := by
  obtain ⟨i_max, _, hi_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty α
  have hmax_mem : diagMax α ∈ Set.Ioc 0 1 := by rw [diagMax_def, hi_max]; exact hα i_max
  refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦
      strictAntiOn_posPowerFactorRatio.antitoneOn (hα i) hmax_mem (apply_le_diagMax α i))
  rw [diagMax_def, hi_max]; exact diagMin_le_apply (fun i ↦ posPowerFactorRatio (α i)) i_max

/-- On bus power factors `α_i ∈ (0, 1]`, `diagSpread (k ∘ α) = k(diagMin α) - k(diagMax α)`. -/
theorem diagSpread_posPowerFactorRatio {α : N → ℝ} (hα : ∀ i, α i ∈ Set.Ioc 0 1) :
    diagSpread (fun i ↦ posPowerFactorRatio (α i)) =
      posPowerFactorRatio (diagMin α) - posPowerFactorRatio (diagMax α) := by
  rw [diagSpread_def, diagMax_posPowerFactorRatio hα, diagMin_posPowerFactorRatio hα]

end SpreadProperties

section NeumannTheorem

variable {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]

open scoped Matrix.Norms.L2Operator

/-- The Euclidean operator norm of `diagSpreadMatrix k` equals `diagSpread k`. -/
@[simp]
theorem l2_opNorm_diagSpreadMatrix (k : N → ℝ) : ‖diagSpreadMatrix k‖ = diagSpread k := by
  rw [diagSpreadMatrix_eq_diagonal, Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (diagSpread_nonneg k)).mpr fun i ↦ ?_) ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (apply_le_diagMax k i)), diagSpread_def]
    exact sub_le_sub_left (diagMin_le_apply k i) (diagMax k)
  · obtain ⟨i_min, _, hi_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty k
    rw [diagSpread_def, diagMin_def, hi_min]
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸
      norm_le_pi_norm (fun i ↦ diagMax k - k i) i_min)

private lemma l2_opNorm_pos_of_isUnit {A : Matrix N N ℝ} (hA : IsUnit A) : 0 < ‖A‖ := by
  rw [norm_pos_iff]; intro h0
  have hdet := (0 : Matrix N N ℝ).isUnit_iff_isUnit_det.mp (h0 ▸ hA)
  rw [Matrix.det_zero] at hdet; exact not_isUnit_zero hdet

/-- Additive splitting `(S^v_q)⁻¹ S̃_† J_pθ = M - ΔK J_pθ`. -/
theorem sensVQ_inv_mul_encodedSensitivityP_eq_neumann_sub {J_pθ J_pv J_qθ J_qv : Matrix N N ℝ}
    (hJ : IsUnit (powerFlowJacobian J_pθ J_pv J_qθ J_qv)) (hPθ : IsUnit J_pθ) (k : N → ℝ) :
    let J := powerFlowJacobian J_pθ J_pv J_qθ J_qv
    (sensVQ J)⁻¹ * encodedSensitivityP (sensVP J) (sensVQ J) (Matrix.diagonal k) * J_pθ =
      neumannRefMatrix J_pθ J_qθ (diagMax k) - diagSpreadMatrix k * J_pθ := by
  intro J
  rw [sensVQ_inv_mul_encodedSensitivityP_mul hJ hPθ (Matrix.diagonal k), neumannRefMatrix_def,
    diagSpreadMatrix_def, sub_mul, smul_mul_assoc, Matrix.one_mul]; abel

/-- Factored Neumann identity `(S^v_q)⁻¹ S̃_† J_pθ = M (I - M⁻¹ ΔK J_pθ)` when `IsUnit M`. -/
theorem sensVQ_inv_mul_encodedSensitivityP_eq_neumann_mul {J_pθ J_pv J_qθ J_qv : Matrix N N ℝ}
    (hJ : IsUnit (powerFlowJacobian J_pθ J_pv J_qθ J_qv)) (hPθ : IsUnit J_pθ) {k : N → ℝ}
    (hM : IsUnit (neumannRefMatrix J_pθ J_qθ (diagMax k))) :
    let J := powerFlowJacobian J_pθ J_pv J_qθ J_qv
    let M := neumannRefMatrix J_pθ J_qθ (diagMax k)
    (sensVQ J)⁻¹ * encodedSensitivityP (sensVP J) (sensVQ J) (Matrix.diagonal k) * J_pθ =
      M * (1 - M⁻¹ * diagSpreadMatrix k * J_pθ) := by
  intro J M
  rw [sensVQ_inv_mul_encodedSensitivityP_eq_neumann_sub hJ hPθ k, mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc M, ← Matrix.mul_assoc M,
    Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM), Matrix.one_mul]

/-- Neumann-series sufficient condition (`‖M⁻¹ ΔK J_pθ‖₂ < 1`) for nonsingularity of `S̃_†` and
unique `diag(k)`-coupled perturbation recovery. -/
theorem thm1_neumann_opNorm {J_pθ J_pv J_qθ J_qv : Matrix N N ℝ} {k : N → ℝ}
    (hJ : IsUnit (powerFlowJacobian J_pθ J_pv J_qθ J_qv)) (hPθ : IsQuadPosDef J_pθ)
    (hM : IsUnit (neumannRefMatrix J_pθ J_qθ (diagMax k)))
    (hop : ‖(neumannRefMatrix J_pθ J_qθ (diagMax k))⁻¹ * diagSpreadMatrix k * J_pθ‖ < 1) :
    let J := powerFlowJacobian J_pθ J_pv J_qθ J_qv
    IsUnit (encodedSensitivityP (sensVP J) (sensVQ J) (Matrix.diagonal k)) ∧
      ∀ Δv : N → ℝ, ∃! Δx : N ⊕ N → ℝ,
        Δx ∘ Sum.inr = Matrix.diagonal k *ᵥ (Δx ∘ Sum.inl) ∧
          wideSensitivity (sensVP J) (sensVQ J) *ᵥ Δx = Δv := by
  intro J
  have hN : IsUnit (1 - (neumannRefMatrix J_pθ J_qθ (diagMax k))⁻¹ * diagSpreadMatrix k * J_pθ) :=
    Matrix.isUnit_of_l2_opNorm_sub_one_lt_one
      (by simpa only [sub_sub_cancel_left, norm_neg] using hop)
  have hprod : IsUnit ((sensVQ J)⁻¹ *
      encodedSensitivityP (sensVP J) (sensVQ J) (Matrix.diagonal k) * J_pθ) := by
    rw [sensVQ_inv_mul_encodedSensitivityP_eq_neumann_mul hJ hPθ.isUnit hM]; exact hM.mul hN
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_mul, isUnit_iff_ne_zero] at hprod
  have hS : IsUnit (encodedSensitivityP (sensVP J) (sensVQ J) (Matrix.diagonal k)) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hprod).1).2
  exact ⟨hS, (isUnit_encodedSensitivityP_iff_existsUnique _ _ _).mp hS⟩

/-- Submultiplicative Neumann-series sufficient condition (`‖M⁻¹‖₂ ‖ΔK‖₂ ‖J_pθ‖₂ < 1`). -/
theorem thm1_neumann_norm_mul {J_pθ J_pv J_qθ J_qv : Matrix N N ℝ} {k : N → ℝ}
    (hJ : IsUnit (powerFlowJacobian J_pθ J_pv J_qθ J_qv)) (hPθ : IsQuadPosDef J_pθ)
    (hM : IsUnit (neumannRefMatrix J_pθ J_qθ (diagMax k)))
    (hmul : ‖(neumannRefMatrix J_pθ J_qθ (diagMax k))⁻¹‖ * ‖diagSpreadMatrix k‖ * ‖J_pθ‖ < 1) :
    let J := powerFlowJacobian J_pθ J_pv J_qθ J_qv
    IsUnit (encodedSensitivityP (sensVP J) (sensVQ J) (Matrix.diagonal k)) ∧
      ∀ Δv : N → ℝ, ∃! Δx : N ⊕ N → ℝ,
        Δx ∘ Sum.inr = Matrix.diagonal k *ᵥ (Δx ∘ Sum.inl) ∧
          wideSensitivity (sensVP J) (sensVQ J) *ᵥ Δx = Δv :=
  thm1_neumann_opNorm hJ hPθ hM ((Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)) |>.trans_lt hmul)

/-- Spread-bound Neumann-series sufficient condition (`Δk < ‖M⁻¹‖₂⁻¹ ‖J_pθ‖₂⁻¹`). -/
theorem thm1_neumann_spread {J_pθ J_pv J_qθ J_qv : Matrix N N ℝ} {k : N → ℝ}
    (hJ : IsUnit (powerFlowJacobian J_pθ J_pv J_qθ J_qv)) (hPθ : IsQuadPosDef J_pθ)
    (hM : IsUnit (neumannRefMatrix J_pθ J_qθ (diagMax k)))
    (hspread : diagSpread k < ‖(neumannRefMatrix J_pθ J_qθ (diagMax k))⁻¹‖⁻¹ * ‖J_pθ‖⁻¹) :
    let J := powerFlowJacobian J_pθ J_pv J_qθ J_qv
    IsUnit (encodedSensitivityP (sensVP J) (sensVQ J) (Matrix.diagonal k)) ∧
      ∀ Δv : N → ℝ, ∃! Δx : N ⊕ N → ℝ,
        Δx ∘ Sum.inr = Matrix.diagonal k *ᵥ (Δx ∘ Sum.inl) ∧
          wideSensitivity (sensVP J) (sensVQ J) *ᵥ Δx = Δv := by
  refine thm1_neumann_norm_mul hJ hPθ hM ?_
  have hMinv := l2_opNorm_pos_of_isUnit (isUnit_inv_of_isUnit hM)
  have hPθ_pos := l2_opNorm_pos_of_isUnit hPθ.isUnit
  rw [l2_opNorm_diagSpreadMatrix]
  have hlt := mul_lt_mul_of_pos_right hspread (mul_pos hMinv hPθ_pos)
  have h1 : (‖(neumannRefMatrix J_pθ J_qθ (diagMax k))⁻¹‖⁻¹ * ‖J_pθ‖⁻¹) *
      (‖(neumannRefMatrix J_pθ J_qθ (diagMax k))⁻¹‖ * ‖J_pθ‖) = 1 := by
    field_simp [hMinv.ne', hPθ_pos.ne']
  linarith

end NeumannTheorem

/-- Explicit 1-PQ-bus passive RL radial AC network with nonsingular Jacobian `IsUnit J`,
quadratically positive-definite `∂p/∂θ`, strictly positive injections, `α_1 = 2 / √5 ∈ (0, 1)`, and
`Δk = 0`, yet `M = 0` and `S̃_† = 0` so no power-factor-consistent `Δx` solves `S̃ Δx = 1`. -/
theorem thm1_singular_M_ac_counterexample :
    let Y : Matrix Unit (Unit ⊕ Unit) ℂ :=
      Matrix.of fun _ m ↦ Sum.elim (fun _ ↦ (1 : ℂ) - 2 * I) (fun _ ↦ (-1 : ℂ) + 2 * I) m
    let vSlack : Unit → ℂ := fun _ ↦ (9 / 25 : ℂ) - (12 / 25 : ℂ) * I
    let θ : Unit → ℝ := fun _ ↦ 0; let v : Unit → ℝ := fun _ ↦ 1
    let p := pqActivePower Y vSlack θ v; let q := pqReactivePower Y vSlack θ v
    let α : Unit → ℝ := fun i ↦ powerFactor (p i) (q i)
    let k : Unit → ℝ := fun i ↦ posPowerFactorRatio (α i)
    let J := acPowerFlowJacobian Y vSlack θ v
    let J_pθ := jacobianPTheta Y vSlack θ v; let J_qθ := jacobianQTheta Y vSlack θ v
    let M := neumannRefMatrix J_pθ J_qθ (diagMax k)
    let S_dag := encodedSensitivityP (sensVP J) (sensVQ J) (posPowerFactorMatrix α)
    p () = 8 / 5 ∧ q () = 4 / 5 ∧ α () ∈ Set.Ioo 0 1 ∧ k () = 1 / 2 ∧
      q = posPowerFactorMatrix α *ᵥ p ∧ diagSpread k = 0 ∧
      IsUnit J ∧ IsQuadPosDef J_pθ ∧ M = 0 ∧ ¬ IsUnit M ∧ S_dag = 0 ∧ ¬ IsUnit S_dag ∧
      ¬ ∃ Δx : Unit ⊕ Unit → ℝ,
          Δx ∘ Sum.inr = posPowerFactorMatrix α *ᵥ (Δx ∘ Sum.inl) ∧
            wideSensitivity (sensVP J) (sensVQ J) *ᵥ Δx = fun _ ↦ 1 := by
  intro Y vSlack θ v p q α k J J_pθ J_qθ M S_dag
  have hS : busComplexPower Y (fun j ↦ polarPhasor (v j) (θ j)) vSlack () =
      (8 / 5 : ℂ) + (4 / 5 : ℂ) * I := by
    rw [busComplexPower_def, busCurrent_def, Fintype.sum_sum_type]
    simp only [Finset.univ_unique, Finset.sum_singleton, θ, v, polarPhasor_zero_angle,
      Complex.ofReal_one, one_mul, Y, vSlack, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    apply Complex.ext <;> simp <;> norm_num
  have hp : p () = 8 / 5 := by simp [p, pqActivePower_def, hS]
  have hq : q () = 4 / 5 := by simp [q, pqReactivePower_def, hS]
  have h5 : (√5 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hα_val : α () = 2 / √5 := by
    rw [show α () = powerFactor (p ()) (q ()) from rfl, hp, hq, powerFactor_def,
      show (8 / 5 : ℝ) ^ 2 + (4 / 5 : ℝ) ^ 2 = (4 : ℝ) ^ 2 / 5 by norm_num,
      Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]; field_simp; norm_num
  have hα_mem : α () ∈ Set.Ioo 0 1 := by
    rw [hα_val]
    have hgt : (2 : ℝ) < √5 :=
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact ⟨by positivity, (div_lt_one (by positivity)).mpr hgt⟩
  have hk_val : k () = 1 / 2 := by
    change posPowerFactorRatio (α ()) = 1 / 2
    rw [hα_val, posPowerFactorRatio_def, div_pow, Real.sq_sqrt (by norm_num),
      show (1 : ℝ) - 2 ^ 2 / 5 = 1 / 5 by norm_num, Real.sqrt_div (by norm_num), Real.sqrt_one]
    field_simp
  have hq_mat : q = posPowerFactorMatrix α *ᵥ p := by
    ext ⟨⟩; simp [posPowerFactorMatrix_def, Matrix.mulVec_diagonal,
      show posPowerFactorRatio (α ()) = k () from rfl, hk_val, hp, hq]; norm_num
  have hk_max : diagMax k = 1 / 2 := by simp [diagMax_def, hk_val]
  have hk_spread : diagSpread k = 0 := by simp [diagSpread_def, diagMax_def, diagMin_def, hk_val]
  have hJpθ_entry : jacobianPTheta Y vSlack θ v () () = 6 / 5 := by
    rw [jacobianPTheta_apply_diag, show pqReactivePower Y vSlack θ v () = q () from rfl, hq]
    simp [v, Y]; norm_num
  have hJqθ_entry : jacobianQTheta Y vSlack θ v () () = 3 / 5 := by
    rw [jacobianQTheta_apply_diag, show pqActivePower Y vSlack θ v () = p () from rfl, hp]
    simp [v, Y]; norm_num
  have hJpv_entry : jacobianPV Y vSlack θ v () () = 13 / 5 := by
    rw [jacobianPV_apply_diag Y vSlack θ v (by simp [v]),
      show pqActivePower Y vSlack θ v () = p () from rfl, hp]; simp [v, Y]; norm_num
  have hJqv_entry : jacobianQV Y vSlack θ v () () = 14 / 5 := by
    rw [jacobianQV_apply_diag Y vSlack θ v (by simp [v]),
      show pqReactivePower Y vSlack θ v () = q () from rfl, hq]; simp [v, Y]; norm_num
  have hJpθ_pos : IsQuadPosDef J_pθ := by
    rw [isQuadPosDef_iff]; intro x hx
    have hsq : 0 < x () * x () := mul_self_pos.mpr fun h0 ↦ hx (by ext ⟨⟩; exact h0)
    simp only [J_pθ, dotProduct, Matrix.mulVec, Finset.univ_unique, Finset.sum_singleton,
      hJpθ_entry]; nlinarith
  have hJ_unit : IsUnit J := by
    obtain ⟨_⟩ := hJpθ_pos.isUnit.nonempty_invertible
    have hJpθ_inv : (jacobianPTheta Y vSlack θ v)⁻¹ () () = 5 / 6 := by
      have h11 := congr_fun (congr_fun
        (Matrix.mul_nonsing_inv J_pθ (J_pθ.isUnit_iff_isUnit_det.mp hJpθ_pos.isUnit)) ()) ()
      simp only [J_pθ, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, hJpθ_entry,
        Matrix.one_apply_eq] at h11; linarith
    rw [show J = acPowerFlowJacobian Y vSlack θ v from rfl, acPowerFlowJacobian_def,
      powerFlowJacobian_def, Matrix.isUnit_fromBlocks_iff_of_invertible₁₁,
      Matrix.invOf_eq_nonsing_inv, Matrix.isUnit_iff_isUnit_det, Matrix.det_unique,
      isUnit_iff_ne_zero]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton,
      hJqv_entry, hJqθ_entry, hJpθ_inv, hJpv_entry]; norm_num
  have hM_zero : M = 0 := by
    ext ⟨⟩ ⟨⟩
    simp only [M, J_pθ, J_qθ, neumannRefMatrix_def, hk_max, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, hJpθ_entry, hJqθ_entry, Matrix.zero_apply]; norm_num
  have hM_not_unit : ¬ IsUnit M := by
    rw [hM_zero, Matrix.isUnit_iff_isUnit_det, Matrix.det_zero]; exact not_isUnit_zero
  have hSdag_zero : S_dag = 0 := by
    have hJ_eq : J = powerFlowJacobian J_pθ (jacobianPV Y vSlack θ v) J_qθ
        (jacobianQV Y vSlack θ v) := rfl
    have hΔK : diagSpreadMatrix k = 0 := by
      rw [diagSpreadMatrix_eq_diagonal]; ext ⟨⟩ ⟨⟩; simp [hk_max, hk_val]
    have hprod0 : (sensVQ J)⁻¹ * S_dag * J_pθ = 0 := by
      change (sensVQ J)⁻¹ * encodedSensitivityP (sensVP J) (sensVQ J) (Matrix.diagonal k) * J_pθ = 0
      rw [hJ_eq, sensVQ_inv_mul_encodedSensitivityP_eq_neumann_sub (hJ_eq ▸ hJ_unit)
        hJpθ_pos.isUnit k, show neumannRefMatrix J_pθ J_qθ (diagMax k) = M from rfl, hM_zero, hΔK,
        Matrix.zero_mul, sub_self]
    have hdetSVQ := (sensVQ J).isUnit_iff_isUnit_det.mp
      (sensVQ_eq_schur_inv (hJ_eq ▸ hJ_unit) hJpθ_pos.isUnit).2
    have hdetPθ := J_pθ.isUnit_iff_isUnit_det.mp hJpθ_pos.isUnit
    calc
      S_dag = sensVQ J * ((sensVQ J)⁻¹ * S_dag * J_pθ) * J_pθ⁻¹ := by
          rw [← Matrix.mul_assoc (sensVQ J), ← Matrix.mul_assoc (sensVQ J),
            Matrix.mul_nonsing_inv _ hdetSVQ, Matrix.one_mul, Matrix.mul_assoc,
            Matrix.mul_nonsing_inv _ hdetPθ, Matrix.mul_one]
      _ = 0 := by rw [hprod0, Matrix.mul_zero, Matrix.zero_mul]
  have hSdag_not_unit : ¬ IsUnit S_dag := by
    rw [hSdag_zero, Matrix.isUnit_iff_isUnit_det, Matrix.det_zero]; exact not_isUnit_zero
  refine ⟨hp, hq, hα_mem, hk_val, hq_mat, hk_spread, hJ_unit, hJpθ_pos, hM_zero, hM_not_unit,
    hSdag_zero, hSdag_not_unit, fun ⟨Δx, hqx, hvx⟩ ↦ ?_⟩
  have hx : Δx = Sum.elim (Δx ∘ Sum.inl) (Δx ∘ Sum.inr) := by ext (i | i) <;> rfl
  have hv0 : wideSensitivity (sensVP J) (sensVQ J) *ᵥ Δx = 0 := by
    rw [hx, wideSensitivity_mulVec_eq_encodedSensitivityP_mulVec _ _ _ hqx]
    change S_dag *ᵥ (Δx ∘ Sum.inl) = 0; rw [hSdag_zero, Matrix.zero_mulVec]
  exact one_ne_zero (congr_fun (hvx.symm.trans hv0) ())

/-! ### 3. Inverse Power-Factor Ratio Function and Feasibility Bounds -/

/-- Inverse power-factor ratio `k⁻¹(y) = √(1 / (y² + 1))`. -/
def powerFactorRatioInv (y : ℝ) : ℝ := √(1 / (y ^ 2 + 1))

theorem powerFactorRatioInv_def (y : ℝ) : powerFactorRatioInv y = √(1 / (y ^ 2 + 1)) := rfl

@[simp]
theorem powerFactorRatioInv_zero : powerFactorRatioInv 0 = 1 := by simp [powerFactorRatioInv_def]

/-- For every real `y`, `powerFactorRatioInv y` lies in `(0, 1]`. -/
theorem powerFactorRatioInv_mem_Ioc (y : ℝ) : powerFactorRatioInv y ∈ Set.Ioc 0 1 := by
  rw [powerFactorRatioInv_def]
  exact ⟨Real.sqrt_pos.mpr (by positivity),
    Real.sqrt_le_one.mpr (div_le_one_of_le₀ (by linarith [sq_nonneg y]) (by positivity))⟩

/-- Left-inverse identity `k⁻¹(k(σ, α)) = α` for `α ∈ (0, 1]` and unit sign `|σ| = 1`. -/
theorem powerFactorRatioInv_comp_powerFactorRatio {σ α : ℝ} (hσ : |σ| = 1)
    (hα : α ∈ Set.Ioc 0 1) : powerFactorRatioInv (powerFactorRatio σ α) = α := by
  have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  have hα_ne : α ≠ 0 := hα.1.ne'
  have h1α : 0 ≤ 1 - α ^ 2 := by nlinarith [hα.1, hα.2]
  have hsq : powerFactorRatio σ α ^ 2 + 1 = 1 / α ^ 2 := by
    rw [powerFactorRatio_def, div_pow, mul_pow, hσ2, one_mul, Real.sq_sqrt h1α]; field_simp; ring
  rw [powerFactorRatioInv_def, hsq, one_div_one_div, Real.sqrt_sq hα.1.le]

/-- Left-inverse identity `k⁻¹(k(α)) = α` for `posPowerFactorRatio` on `(0, 1]`. -/
@[simp]
theorem powerFactorRatioInv_comp_posPowerFactorRatio {α : ℝ} (hα : α ∈ Set.Ioc 0 1) :
    powerFactorRatioInv (posPowerFactorRatio α) = α :=
  powerFactorRatioInv_comp_powerFactorRatio (by norm_num) hα

/-- Right-inverse identity `k(k⁻¹(y)) = y` for `0 ≤ y`, together with `k⁻¹(y) ∈ (0, 1]`. -/
theorem posPowerFactorRatio_comp_powerFactorRatioInv {y : ℝ} (hy : 0 ≤ y) :
    posPowerFactorRatio (powerFactorRatioInv y) = y ∧ powerFactorRatioInv y ∈ Set.Ioc 0 1 := by
  refine ⟨?_, powerFactorRatioInv_mem_Ioc y⟩
  have hsqrt_ne : √(y ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsub : 1 - powerFactorRatioInv y ^ 2 = y ^ 2 / (y ^ 2 + 1) := by
    rw [powerFactorRatioInv_def, Real.sq_sqrt (by positivity)]; field_simp; ring
  rw [posPowerFactorRatio_def, hsub, powerFactorRatioInv_def, Real.sqrt_div (sq_nonneg y),
    Real.sqrt_sq hy, Real.sqrt_div zero_le_one, Real.sqrt_one]; field_simp

/-- `powerFactorRatioInv` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_powerFactorRatioInv : StrictAntiOn powerFactorRatioInv (Set.Ici 0) := by
  intro x hx y _ hxy
  rw [Set.mem_Ici] at hx
  rw [powerFactorRatioInv_def, powerFactorRatioInv_def]
  have hsq : x ^ 2 < y ^ 2 := pow_lt_pow_left₀ hxy hx (by decide)
  exact Real.sqrt_lt_sqrt (by positivity) (one_div_lt_one_div_of_lt (by positivity) (by linarith))

/-- Equivalence between `k(α_min) - k(α_max) < Δk_max` and `k⁻¹(k(α_max) + Δk_max) < α_min` on
`(0, 1]` for `0 ≤ Δk_max`. -/
theorem alpha_min_gt_threshold_iff_spread_lt {α_min α_max Δk_max : ℝ}
    (hα_min : α_min ∈ Set.Ioc 0 1) (hα_max : α_max ∈ Set.Ioc 0 1) (hΔk : 0 ≤ Δk_max) :
    posPowerFactorRatio α_min - posPowerFactorRatio α_max < Δk_max ↔
      powerFactorRatioInv (posPowerFactorRatio α_max + Δk_max) < α_min := by
  have hx : posPowerFactorRatio α_min ∈ Set.Ici 0 := posPowerFactorRatio_nonneg hα_min
  have hy : posPowerFactorRatio α_max + Δk_max ∈ Set.Ici 0 :=
    add_nonneg (posPowerFactorRatio_nonneg hα_max) hΔk
  rw [sub_lt_iff_lt_add', ← strictAntiOn_powerFactorRatioInv.lt_iff_gt hy hx,
    powerFactorRatioInv_comp_posPowerFactorRatio hα_min]

/-- Unity-maximum-power-factor specialization (`α_max = 1`) of
`alpha_min_gt_threshold_iff_spread_lt`. -/
theorem alpha_min_gt_threshold_iff_of_alpha_max_eq_one {α_min Δk_max : ℝ}
    (hα_min : α_min ∈ Set.Ioc 0 1) (hΔk : 0 ≤ Δk_max) :
    posPowerFactorRatio α_min < Δk_max ↔ powerFactorRatioInv Δk_max < α_min := by
  simpa only [posPowerFactorRatio_one, sub_zero, zero_add] using
    alpha_min_gt_threshold_iff_spread_lt hα_min ⟨zero_lt_one, le_rfl⟩ hΔk

section FeasibilityCorollary

variable {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]

open scoped Matrix.Norms.L2Operator

/-- If `k⁻¹(k(diagMax α) + ‖M⁻¹‖₂⁻¹ ‖J_pθ‖₂⁻¹) < diagMin α` under nonsingular `J` and `M` and
quadratically positive-definite `J_pθ`, then `S̃_†` is nonsingular and every `Δv` admits a unique
`posPowerFactorMatrix α`-coupled solution `Δx`. -/
theorem thm1_neumann_alpha_min_bound {J_pθ J_pv J_qθ J_qv : Matrix N N ℝ} {α : N → ℝ}
    (hα : ∀ i, α i ∈ Set.Ioc 0 1)
    (hJ : IsUnit (powerFlowJacobian J_pθ J_pv J_qθ J_qv)) (hPθ : IsQuadPosDef J_pθ)
    (hM : IsUnit (neumannRefMatrix J_pθ J_qθ (posPowerFactorRatio (diagMin α))))
    (hbound : powerFactorRatioInv (posPowerFactorRatio (diagMax α) +
        ‖(neumannRefMatrix J_pθ J_qθ (posPowerFactorRatio (diagMin α)))⁻¹‖⁻¹ * ‖J_pθ‖⁻¹) <
      diagMin α) :
    let J := powerFlowJacobian J_pθ J_pv J_qθ J_qv
    IsUnit (encodedSensitivityP (sensVP J) (sensVQ J) (posPowerFactorMatrix α)) ∧
      ∀ Δv : N → ℝ, ∃! Δx : N ⊕ N → ℝ,
        Δx ∘ Sum.inr = posPowerFactorMatrix α *ᵥ (Δx ∘ Sum.inl) ∧
          wideSensitivity (sensVP J) (sensVQ J) *ᵥ Δx = Δv := by
  obtain ⟨i_min, _, hi_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty α
  obtain ⟨i_max, _, hi_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty α
  have hmin_mem : diagMin α ∈ Set.Ioc 0 1 := by rw [diagMin_def, hi_min]; exact hα i_min
  have hmax_mem : diagMax α ∈ Set.Ioc 0 1 := by rw [diagMax_def, hi_max]; exact hα i_max
  let k : N → ℝ := fun i ↦ posPowerFactorRatio (α i)
  have hk_max : diagMax k = posPowerFactorRatio (diagMin α) := diagMax_posPowerFactorRatio hα
  have hM' : IsUnit (neumannRefMatrix J_pθ J_qθ (diagMax k)) := hk_max.symm ▸ hM
  have hspread : diagSpread k < ‖(neumannRefMatrix J_pθ J_qθ (diagMax k))⁻¹‖⁻¹ * ‖J_pθ‖⁻¹ := by
    rw [diagSpread_posPowerFactorRatio hα, hk_max]
    exact (alpha_min_gt_threshold_iff_spread_lt hmin_mem hmax_mem (by positivity)).mpr hbound
  simpa only [posPowerFactorMatrix_def] using thm1_neumann_spread hJ hPθ hM' hspread

end FeasibilityCorollary

end Papers.arxiv_2212_01471
