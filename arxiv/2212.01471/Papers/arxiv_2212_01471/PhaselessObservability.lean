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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2212_01471.PhasorSensitivity
public import Papers.arxiv_2212_01471.PowerFactorCondition
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Tactic.TFAE

/-!
# Phaseless Observability, Projected Sensitivity Recovery, and Multi-Bus AC Network Witnesses

Projected active/reactive voltage-magnitude sensitivity identities, sufficiency of quadratic
positive definiteness for unique power-factor-coupled perturbation recovery with closed-form inverse
formulas, the sharp nonsingularity equivalence, a passive radial AC network counterexample to the
necessity of quadratic positive definiteness, and a non-symmetric two-PQ-bus cascade AC network
witness inhabiting all standing and sufficient hypotheses simultaneously.

## Main declarations

- `encodedSensitivityQ_mul_eq_encodedSensitivityP`,
  `encodedSensitivityP_mul_inv_eq_encodedSensitivityQ`,
  `encodedSensitivityP_mulVec_eq_encodedSensitivityQ_mulVec`,
  `wideSensitivity_mulVec_eq_encodedSensitivityQ_mulVec`.
- `thm2_quadPosDef_encodedSensitivityP`, `thm2_quadPosDef_encodedSensitivityQ`: sufficiency of
  `IsQuadPosDef` on `S̃_†` or `S̃_‡` for nonsingularity, trivial kernels, unique `K`-coupled
  recovery, and closed-form estimator `(S̃_†⁻¹ Δv, K S̃_†⁻¹ Δv)` with `K S̃_†⁻¹ Δv = S̃_‡⁻¹ Δv`.
- `thm2_phaseless_observability_tfae`, `thm2_posPowerFactor_observability_tfae`: five-way
  `List.TFAE` equivalence characterizing unique `K`-coupled recovery via nonsingularity and trivial
  kernel of `S̃_†` and `S̃_‡`, plus specialization to `posPowerFactorMatrix α`.
- `thm2_only_if_ac_counterexample`: passive 1-PQ-bus radial AC network satisfying `α_1 ∈ (0, 1)`,
  `IsUnit J`, `IsQuadPosDef J_pθ`, the strict Neumann spread bound, and unique coupled recovery,
  while neither `S̃_†` nor `S̃_‡` is `IsQuadPosDef`.
- `cascadeY`, `cascadeSlack`, `cascadeV`, `cascadeTheta`, `cascadeAlpha`,
  `twoBus_cascade_joint_witness`: passive 3-bus (`N = Fin 2`, `S = Unit`) radial cascade AC network
  with `Δk > 0` jointly inhabiting non-symmetric `IsQuadPosDef J_pθ`, `IsUnit J`, `IsQuadPosDef M`,
  the strict Neumann spread bound, non-symmetric `IsQuadPosDef S̃_†`, distinct sensitivities, and
  linearly independent single-bus sensitivity columns.
- `remark2_collinear_cols_ac_counterexample`: passive 2-PQ-bus (`N = Fin 2`, `S = Unit`) radial AC
  network satisfying Assumption 1, `α_i ∈ (0, 1)`, Eqs. (15)–(16), and `∂v_i/∂q_0 ≠ ∂v_i/∂p_0` at
  every bus `i`, yet having collinear columns at bus `0` (`¬ IsUnit (S_⊥ᵀ S_⊥)`).

## Source correspondence

Corresponds to `main_final.tex` (`arXiv:2212.01471v2`), Sections
III.B, IV.C, and VI.C.2.

## Formalization Notes

1. In `arXiv:2212.01471v2`, Section IV.C, Theorem 2 (`\label{thm:eigenvalue_checks}`, lines
   912–952, Eq. (43) `\label{eq:thm2_nonsing_condition}`) states that for `α ∈ (0, 1)^n`, unique
   rectangular power perturbations `Δx = [Δp; Δq]` solving `Δv = S̃ Δx` under `Δq = K(α) Δp` exist
   if and only if `S̃_†(α) ≻ 0`. While `IsQuadPosDef` on `S̃_†(α)` or `S̃_‡(α)` is sufficient, the
   "only if" direction does not hold in general: `thm2_only_if_ac_counterexample` exhibits a passive
   resistive-inductive radial AC network satisfying `α_1 ∈ (0, 1)`, `IsUnit J`,
   `IsQuadPosDef (∂p/∂θ)`, and the Neumann spread condition with `S̃_†(α) = -5 / 21 < 0` and
   `S̃_‡(α) = -5 / 7 < 0`, yielding unique recovery while neither `S̃_†(α)` nor `S̃_‡(α)` is
   `IsQuadPosDef`. Replacing `S̃_†(α) ≻ 0` by nonsingularity (or trivial kernel) of `S̃_†(α)` or
   `S̃_‡(α)` yields `thm2_phaseless_observability_tfae` and
   `thm2_posPowerFactor_observability_tfae`.
2. In Section III.B, Remark 2 (`main_final.tex`, lines 493–508, Eqs. (17)–(18) `\label{eq:lsq}`),
   entrywise distinctness `∂v_i/∂q_l ≠ ∂v_i/∂p_l` across buses `i` does not ensure linear
   independence of the two columns of `S_⊥ = [S^v_p(:, l)  S^v_q(:, l)]` on radial networks with
   `n ≥ 2`: `remark2_collinear_cols_ac_counterexample` exhibits a 2-PQ-bus passive RL radial series
   feeder satisfying Assumption 1, `α_i ∈ (0, 1)`, Eqs. (15)–(16), and `∂v_i/∂q_0 ≠ ∂v_i/∂p_0` for
   all `i`, where `S^v_p(:, 0) = -(1/3) S^v_q(:, 0)` so `S_⊥ᵀ S_⊥` is singular.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2212_01471

open Complex (I)
open scoped Matrix

/-! ### 1. Projected Sensitivity Identities, Sufficiency, and Repaired Equivalence -/

section ProjectedObservability
variable {N : Type*} [Fintype N] [DecidableEq N]

private lemma isUnit_inv_of_isUnit_mat {A : Matrix N N ℝ} (hA : IsUnit A) : IsUnit A⁻¹ :=
  let hdet := A.isUnit_iff_isUnit_det.mp hA
  ⟨⟨A⁻¹, A, Matrix.nonsing_inv_mul A hdet, Matrix.mul_nonsing_inv A hdet⟩, rfl⟩
private lemma isUnit_iff_ker_mulVecLin_eq_bot (A : Matrix N N ℝ) :
    IsUnit A ↔ LinearMap.ker (Matrix.mulVecLin A) = ⊥ := by
  rw [← Matrix.mulVec_injective_iff_isUnit, LinearMap.ker_eq_bot, Matrix.coe_mulVecLin]
private lemma mulVec_eq_zero_iff_of_isUnit {A : Matrix N N ℝ} (hA : IsUnit A) (x : N → ℝ) :
    A *ᵥ x = 0 ↔ x = 0 :=
  ⟨fun hx ↦ (Matrix.mulVec_injective_iff_isUnit.mpr hA) (by simpa using hx),
    fun hx ↦ by rw [hx, Matrix.mulVec_zero]⟩

/-- Right-multiplying `encodedSensitivityQ S_vp S_vq K` by `K` yields `encodedSensitivityP`. -/
theorem encodedSensitivityQ_mul_eq_encodedSensitivityP (S_vp S_vq : Matrix N N ℝ)
    {K : Matrix N N ℝ} (hK : IsUnit K) :
    encodedSensitivityQ S_vp S_vq K * K = encodedSensitivityP S_vp S_vq K := by
  rw [encodedSensitivityQ_def, encodedSensitivityP_def, add_mul, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul K (K.isUnit_iff_isUnit_det.mp hK), Matrix.mul_one]

/-- Right-multiplying `encodedSensitivityP S_vp S_vq K` by `K⁻¹` yields `encodedSensitivityQ`. -/
theorem encodedSensitivityP_mul_inv_eq_encodedSensitivityQ (S_vp S_vq : Matrix N N ℝ)
    {K : Matrix N N ℝ} (hK : IsUnit K) :
    encodedSensitivityP S_vp S_vq K * K⁻¹ = encodedSensitivityQ S_vp S_vq K := by
  rw [encodedSensitivityP_def, encodedSensitivityQ_def, add_mul, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv K (K.isUnit_iff_isUnit_det.mp hK), Matrix.mul_one]

/-- Under `Δq = K *ᵥ Δp` with nonsingular `K`, `S_†(K) Δp = S_‡(K) Δq`. -/
theorem encodedSensitivityP_mulVec_eq_encodedSensitivityQ_mulVec (S_vp S_vq : Matrix N N ℝ)
    {K : Matrix N N ℝ} (hK : IsUnit K) {Δp Δq : N → ℝ} (hΔq : Δq = K *ᵥ Δp) :
    encodedSensitivityP S_vp S_vq K *ᵥ Δp = encodedSensitivityQ S_vp S_vq K *ᵥ Δq := by
  rw [hΔq, Matrix.mulVec_mulVec, encodedSensitivityQ_mul_eq_encodedSensitivityP S_vp S_vq hK]

/-- Under `Δq = K *ᵥ Δp` with nonsingular `K`, `S̃ [Δp; Δq] = S_‡(K) Δq`. -/
theorem wideSensitivity_mulVec_eq_encodedSensitivityQ_mulVec (S_vp S_vq : Matrix N N ℝ)
    {K : Matrix N N ℝ} (hK : IsUnit K) {Δp Δq : N → ℝ} (hΔq : Δq = K *ᵥ Δp) :
    wideSensitivity S_vp S_vq *ᵥ Sum.elim Δp Δq = encodedSensitivityQ S_vp S_vq K *ᵥ Δq :=
  (wideSensitivity_mulVec_eq_encodedSensitivityP_mulVec S_vp S_vq K hΔq).trans
    (encodedSensitivityP_mulVec_eq_encodedSensitivityQ_mulVec S_vp S_vq hK hΔq)

private lemma observability_of_isUnit_encodedSensitivityP {S_vp S_vq K : Matrix N N ℝ}
    (hK : IsUnit K) (hSP : IsUnit (encodedSensitivityP S_vp S_vq K)) :
    (IsUnit (encodedSensitivityP S_vp S_vq K) ∧ IsUnit (encodedSensitivityQ S_vp S_vq K)) ∧
      ((∀ x : N → ℝ, encodedSensitivityP S_vp S_vq K *ᵥ x = 0 ↔ x = 0) ∧
        (∀ x' : N → ℝ, encodedSensitivityQ S_vp S_vq K *ᵥ x' = 0 ↔ x' = 0)) ∧
      (∀ Δv : N → ℝ, ∃! Δx : N ⊕ N → ℝ,
        Δx ∘ Sum.inr = K *ᵥ (Δx ∘ Sum.inl) ∧ wideSensitivity S_vp S_vq *ᵥ Δx = Δv) ∧
      (∀ Δv : N → ℝ, (∀ Δx : N ⊕ N → ℝ,
          (Δx ∘ Sum.inr = K *ᵥ (Δx ∘ Sum.inl) ∧ wideSensitivity S_vp S_vq *ᵥ Δx = Δv) ↔
            Δx = Sum.elim ((encodedSensitivityP S_vp S_vq K)⁻¹ *ᵥ Δv)
              (K *ᵥ ((encodedSensitivityP S_vp S_vq K)⁻¹ *ᵥ Δv))) ∧
        K *ᵥ ((encodedSensitivityP S_vp S_vq K)⁻¹ *ᵥ Δv) =
          (encodedSensitivityQ S_vp S_vq K)⁻¹ *ᵥ Δv) := by
  let S_dag := encodedSensitivityP S_vp S_vq K; let S_ddag := encodedSensitivityQ S_vp S_vq K
  have hSQ : IsUnit (encodedSensitivityQ S_vp S_vq K) :=
    encodedSensitivityP_mul_inv_eq_encodedSensitivityQ S_vp S_vq hK ▸
      hSP.mul (isUnit_inv_of_isUnit_mat hK)
  have hdetP := S_dag.isUnit_iff_isUnit_det.mp hSP
  have hinv_eq : K * S_dag⁻¹ = S_ddag⁻¹ := (Matrix.inv_eq_right_inv <| by
    rw [← Matrix.mul_assoc, encodedSensitivityQ_mul_eq_encodedSensitivityP S_vp S_vq hK]
    exact Matrix.mul_nonsing_inv S_dag hdetP).symm
  have hex := (isUnit_encodedSensitivityP_iff_existsUnique S_vp S_vq K).mp hSP
  refine ⟨⟨hSP, hSQ⟩, ⟨mulVec_eq_zero_iff_of_isUnit hSP, mulVec_eq_zero_iff_of_isUnit hSQ⟩, hex,
    fun Δv ↦ ⟨fun Δx ↦ ?_, by rw [Matrix.mulVec_mulVec, hinv_eq]⟩⟩
  have hsol : (Sum.elim (S_dag⁻¹ *ᵥ Δv) (K *ᵥ (S_dag⁻¹ *ᵥ Δv)) ∘ Sum.inr =
      K *ᵥ (Sum.elim (S_dag⁻¹ *ᵥ Δv) (K *ᵥ (S_dag⁻¹ *ᵥ Δv)) ∘ Sum.inl)) ∧
      wideSensitivity S_vp S_vq *ᵥ Sum.elim (S_dag⁻¹ *ᵥ Δv) (K *ᵥ (S_dag⁻¹ *ᵥ Δv)) = Δv :=
    ⟨rfl, (wideSensitivity_mulVec_eq_encodedSensitivityP_mulVec S_vp S_vq K rfl).trans <| by
      change S_dag *ᵥ (S_dag⁻¹ *ᵥ Δv) = Δv
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S_dag hdetP, Matrix.one_mulVec]⟩
  exact ⟨fun hΔx ↦ (hex Δv).unique hΔx hsol, fun h ↦ h ▸ hsol⟩

/-- Sufficiency of `IsQuadPosDef (encodedSensitivityP S_vp S_vq K)` under `IsUnit K` for
nonsingularity, trivial kernels, and unique closed-form `K`-coupled perturbation recovery. -/
theorem thm2_quadPosDef_encodedSensitivityP {S_vp S_vq K : Matrix N N ℝ}
    (hK : IsUnit K) (hS : IsQuadPosDef (encodedSensitivityP S_vp S_vq K)) :
    let S_dag := encodedSensitivityP S_vp S_vq K; let S_ddag := encodedSensitivityQ S_vp S_vq K
    (IsUnit S_dag ∧ IsUnit S_ddag) ∧
      ((∀ x : N → ℝ, S_dag *ᵥ x = 0 ↔ x = 0) ∧ (∀ x' : N → ℝ, S_ddag *ᵥ x' = 0 ↔ x' = 0)) ∧
      (∀ Δv : N → ℝ, ∃! Δx : N ⊕ N → ℝ,
        Δx ∘ Sum.inr = K *ᵥ (Δx ∘ Sum.inl) ∧ wideSensitivity S_vp S_vq *ᵥ Δx = Δv) ∧
      (∀ Δv : N → ℝ, (∀ Δx : N ⊕ N → ℝ,
          (Δx ∘ Sum.inr = K *ᵥ (Δx ∘ Sum.inl) ∧ wideSensitivity S_vp S_vq *ᵥ Δx = Δv) ↔
            Δx = Sum.elim (S_dag⁻¹ *ᵥ Δv) (K *ᵥ (S_dag⁻¹ *ᵥ Δv))) ∧
        K *ᵥ (S_dag⁻¹ *ᵥ Δv) = S_ddag⁻¹ *ᵥ Δv) :=
  observability_of_isUnit_encodedSensitivityP hK hS.isUnit

/-- Sufficiency of `IsQuadPosDef (encodedSensitivityQ S_vp S_vq K)` under `IsUnit K` for
nonsingularity, trivial kernels, and unique closed-form `K`-coupled perturbation recovery. -/
theorem thm2_quadPosDef_encodedSensitivityQ {S_vp S_vq K : Matrix N N ℝ}
    (hK : IsUnit K) (hS : IsQuadPosDef (encodedSensitivityQ S_vp S_vq K)) :
    let S_dag := encodedSensitivityP S_vp S_vq K; let S_ddag := encodedSensitivityQ S_vp S_vq K
    (IsUnit S_dag ∧ IsUnit S_ddag) ∧
      ((∀ x : N → ℝ, S_dag *ᵥ x = 0 ↔ x = 0) ∧ (∀ x' : N → ℝ, S_ddag *ᵥ x' = 0 ↔ x' = 0)) ∧
      (∀ Δv : N → ℝ, ∃! Δx : N ⊕ N → ℝ,
        Δx ∘ Sum.inr = K *ᵥ (Δx ∘ Sum.inl) ∧ wideSensitivity S_vp S_vq *ᵥ Δx = Δv) ∧
      (∀ Δv : N → ℝ, (∀ Δx : N ⊕ N → ℝ,
          (Δx ∘ Sum.inr = K *ᵥ (Δx ∘ Sum.inl) ∧ wideSensitivity S_vp S_vq *ᵥ Δx = Δv) ↔
            Δx = Sum.elim (S_dag⁻¹ *ᵥ Δv) (K *ᵥ (S_dag⁻¹ *ᵥ Δv))) ∧
        K *ᵥ (S_dag⁻¹ *ᵥ Δv) = S_ddag⁻¹ *ᵥ Δv) :=
  observability_of_isUnit_encodedSensitivityP hK
    (encodedSensitivityQ_mul_eq_encodedSensitivityP S_vp S_vq hK ▸ hS.isUnit.mul hK)

/-- Five-way equivalence (`List.TFAE`) for unique `K`-coupled perturbation recovery when `IsUnit K`,
via nonsingularity and trivial kernel of `encodedSensitivityP` and `encodedSensitivityQ`. -/
theorem thm2_phaseless_observability_tfae (S_vp S_vq : Matrix N N ℝ) {K : Matrix N N ℝ}
    (hK : IsUnit K) : List.TFAE [
      ∀ Δv : N → ℝ, ∃! Δx : N ⊕ N → ℝ,
        Δx ∘ Sum.inr = K *ᵥ (Δx ∘ Sum.inl) ∧ wideSensitivity S_vp S_vq *ᵥ Δx = Δv,
      IsUnit (encodedSensitivityP S_vp S_vq K), IsUnit (encodedSensitivityQ S_vp S_vq K),
      LinearMap.ker (Matrix.mulVecLin (encodedSensitivityP S_vp S_vq K)) = ⊥,
      LinearMap.ker (Matrix.mulVecLin (encodedSensitivityQ S_vp S_vq K)) = ⊥] := by
  tfae_have 1 ↔ 2 := (isUnit_encodedSensitivityP_iff_existsUnique S_vp S_vq K).symm
  tfae_have 2 → 3 := fun hP ↦ encodedSensitivityP_mul_inv_eq_encodedSensitivityQ S_vp S_vq hK ▸
    hP.mul (isUnit_inv_of_isUnit_mat hK)
  tfae_have 3 → 2 := fun hQ ↦
    encodedSensitivityQ_mul_eq_encodedSensitivityP S_vp S_vq hK ▸ hQ.mul hK
  tfae_have 2 ↔ 4 := isUnit_iff_ker_mulVecLin_eq_bot (encodedSensitivityP S_vp S_vq K)
  tfae_have 3 ↔ 5 := isUnit_iff_ker_mulVecLin_eq_bot (encodedSensitivityQ S_vp S_vq K)
  tfae_finish

/-- Five-way phaseless observability equivalence specialized to `posPowerFactorMatrix α` for bus
power factors `α_i ∈ (0, 1)`. -/
theorem thm2_posPowerFactor_observability_tfae (S_vp S_vq : Matrix N N ℝ) {α : N → ℝ}
    (hα : ∀ i : N, α i ∈ Set.Ioo 0 1) :
    let K := posPowerFactorMatrix α; List.TFAE [
      ∀ Δv : N → ℝ, ∃! Δx : N ⊕ N → ℝ,
        Δx ∘ Sum.inr = K *ᵥ (Δx ∘ Sum.inl) ∧ wideSensitivity S_vp S_vq *ᵥ Δx = Δv,
      IsUnit (encodedSensitivityP S_vp S_vq K), IsUnit (encodedSensitivityQ S_vp S_vq K),
      LinearMap.ker (Matrix.mulVecLin (encodedSensitivityP S_vp S_vq K)) = ⊥,
      LinearMap.ker (Matrix.mulVecLin (encodedSensitivityQ S_vp S_vq K)) = ⊥] :=
  thm2_phaseless_observability_tfae S_vp S_vq
    (((powerFactorMatrix_isUnit_iff_mem_Ioo (fun _ ↦ by norm_num)
      (fun i ↦ Set.Ioo_subset_Icc_self (hα i))).mp hα).2)

end ProjectedObservability

/-! ### 2. Passive AC Network Counterexample to Necessity of Quadratic Positive Definiteness -/

section OnlyIfCounterexample

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_pos_of_isUnit_mat {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    {A : Matrix N N ℝ} (hA : IsUnit A) : 0 < ‖A‖ := by
  rw [norm_pos_iff]; intro h0
  have hdet := (0 : Matrix N N ℝ).isUnit_iff_isUnit_det.mp (h0 ▸ hA)
  rw [Matrix.det_zero] at hdet; exact not_isUnit_zero hdet

/-- Explicit 1-PQ-bus passive resistive-inductive radial AC network (`N = Unit`, `S = Unit`) with
`p = 9 / 5`, `q = 3 / 5`, `α_1 ∈ (0, 1)`, `IsUnit J`, `IsQuadPosDef J_pθ`, `IsUnit M`, strict
Neumann spread bound, and unique coupled recovery (`S_† = -5 / 21`), while neither `S_†` nor `S_‡`
is `IsQuadPosDef`. -/
theorem thm2_only_if_ac_counterexample :
    let Y : Matrix Unit (Unit ⊕ Unit) ℂ :=
      Matrix.of fun _ m ↦ Sum.elim (fun _ ↦ (1 : ℂ) - 2 * I) (fun _ ↦ (-1 : ℂ) + 2 * I) m
    let vSlack : Unit → ℂ := fun _ ↦ (2 / 5 : ℂ) - (3 / 5 : ℂ) * I
    let θ : Unit → ℝ := fun _ ↦ 0; let v : Unit → ℝ := fun _ ↦ 1
    let p := pqActivePower Y vSlack θ v; let q := pqReactivePower Y vSlack θ v
    let α : Unit → ℝ := fun i ↦ powerFactor (p i) (q i); let k := fun i ↦ posPowerFactorRatio (α i)
    let J := acPowerFlowJacobian Y vSlack θ v
    let J_pθ := jacobianPTheta Y vSlack θ v; let J_qθ := jacobianQTheta Y vSlack θ v
    let M := neumannRefMatrix J_pθ J_qθ (diagMax k)
    let S_dag := encodedSensitivityP (sensVP J) (sensVQ J) (posPowerFactorMatrix α)
    let S_ddag := encodedSensitivityQ (sensVP J) (sensVQ J) (posPowerFactorMatrix α)
    (p () = 9 / 5 ∧ q () = 3 / 5 ∧ α () ∈ Set.Ioo 0 1 ∧ k () = 1 / 3) ∧
      (IsUnit J ∧ IsQuadPosDef J_pθ) ∧ (IsUnit M ∧ diagSpread k < ‖M⁻¹‖⁻¹ * ‖J_pθ‖⁻¹) ∧
      (S_dag () () = -5 / 21 ∧ IsUnit S_dag ∧ IsUnit S_ddag ∧
        ∀ Δv : Unit → ℝ, ∃! Δx : Unit ⊕ Unit → ℝ,
          Δx ∘ Sum.inr = posPowerFactorMatrix α *ᵥ (Δx ∘ Sum.inl) ∧
            wideSensitivity (sensVP J) (sensVQ J) *ᵥ Δx = Δv) ∧
      (¬ IsQuadPosDef S_dag ∧ ¬ IsQuadPosDef S_ddag) := by
  intro Y vSlack θ v p q α k J J_pθ J_qθ M S_dag S_ddag
  have hS : busComplexPower Y (fun j ↦ polarPhasor (v j) (θ j)) vSlack () =
      (9 / 5 : ℂ) + (3 / 5 : ℂ) * I := by
    rw [busComplexPower_def, busCurrent_def, Fintype.sum_sum_type]
    simp only [Finset.univ_unique, Finset.sum_singleton, θ, v, polarPhasor_zero_angle,
      Complex.ofReal_one, one_mul, Y, vSlack, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    apply Complex.ext <;> simp <;> norm_num
  have hp : pqActivePower Y vSlack θ v () = 9 / 5 := by simp [pqActivePower_def, hS]
  have hq : pqReactivePower Y vSlack θ v () = 3 / 5 := by simp [pqReactivePower_def, hS]
  have h10 : (√10 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hα_val : α () = 3 / √10 := by
    rw [show α () = powerFactor (pqActivePower Y vSlack θ v ())
        (pqReactivePower Y vSlack θ v ()) from rfl, hp, hq, powerFactor_def,
      show (9 / 5 : ℝ) ^ 2 + (3 / 5 : ℝ) ^ 2 = (3 / 5 : ℝ) ^ 2 * 10 by norm_num,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; field_simp; norm_num
  have hα_mem : α () ∈ Set.Ioo 0 1 := hα_val ▸ ⟨by positivity, (div_lt_one (by positivity)).mpr
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num))⟩
  have hk_val : k () = 1 / 3 := by
    change posPowerFactorRatio (α ()) = 1 / 3
    rw [hα_val, posPowerFactorRatio_def, div_pow, Real.sq_sqrt (by norm_num),
      show (1 : ℝ) - 3 ^ 2 / 10 = 1 / 10 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_one]; field_simp
  have hJpθ : jacobianPTheta Y vSlack θ v () () = 7 / 5 := by
    rw [jacobianPTheta_apply_diag, hq]; simp [v, Y]; norm_num
  have hJqθ : jacobianQTheta Y vSlack θ v () () = 4 / 5 := by
    rw [jacobianQTheta_apply_diag, hp]; simp [v, Y]; norm_num
  have hJpv : jacobianPV Y vSlack θ v () () = 14 / 5 := by
    rw [jacobianPV_apply_diag Y vSlack θ v (by simp [v]), hp]; simp [v, Y]; norm_num
  have hJqv : jacobianQV Y vSlack θ v () () = 13 / 5 := by
    rw [jacobianQV_apply_diag Y vSlack θ v (by simp [v]), hq]; simp [v, Y]; norm_num
  have hJpθ_pos : IsQuadPosDef (jacobianPTheta Y vSlack θ v) := by
    rw [isQuadPosDef_iff]; intro x hx
    simp only [dotProduct, Matrix.mulVec, Finset.univ_unique, Finset.sum_singleton, hJpθ]
    nlinarith [mul_self_pos.mpr fun h0 : x () = 0 ↦ hx (by ext ⟨⟩; exact h0)]
  have hJpθ_inv : (jacobianPTheta Y vSlack θ v)⁻¹ () () = 5 / 7 := by
    have h11 := congr_fun (congr_fun (Matrix.mul_nonsing_inv _
      ((jacobianPTheta Y vSlack θ v).isUnit_iff_isUnit_det.mp hJpθ_pos.isUnit)) ()) ()
    simp only [Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, hJpθ,
      Matrix.one_apply_eq] at h11; linarith
  have hschur_eq : jacobianQV Y vSlack θ v - jacobianQTheta Y vSlack θ v *
      (jacobianPTheta Y vSlack θ v)⁻¹ * jacobianPV Y vSlack θ v = 1 := by
    ext ⟨⟩ ⟨⟩; simp only [Matrix.sub_apply, Matrix.mul_apply, Finset.univ_unique,
      Finset.sum_singleton, hJqv, hJqθ, hJpθ_inv, hJpv, Matrix.one_apply_eq]; norm_num
  have hJ_pf : IsUnit (powerFlowJacobian (jacobianPTheta Y vSlack θ v) (jacobianPV Y vSlack θ v)
      (jacobianQTheta Y vSlack θ v) (jacobianQV Y vSlack θ v)) := by
    obtain ⟨_⟩ := hJpθ_pos.isUnit.nonempty_invertible
    rw [powerFlowJacobian_def, Matrix.isUnit_fromBlocks_iff_of_invertible₁₁,
      Matrix.invOf_eq_nonsing_inv, hschur_eq]; exact isUnit_one
  have hM_unit : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique, isUnit_iff_ne_zero]; dsimp only [M]
    simp only [neumannRefMatrix_def, diagMax_def, Finset.univ_unique, Finset.sup'_singleton, hk_val,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, J_pθ, J_qθ, hJpθ, hJqθ]; norm_num
  have hspread_lt : diagSpread k < ‖M⁻¹‖⁻¹ * ‖J_pθ‖⁻¹ :=
    (by simp [diagSpread_def, diagMax_def, diagMin_def, hk_val] : diagSpread k = 0) ▸ mul_pos
      (inv_pos.mpr (l2_opNorm_pos_of_isUnit_mat (isUnit_inv_of_isUnit_mat hM_unit)))
      (inv_pos.mpr (l2_opNorm_pos_of_isUnit_mat hJpθ_pos.isUnit))
  have hK00 : posPowerFactorMatrix α () () = 1 / 3 := by
    rw [posPowerFactorMatrix_def, Matrix.diagonal_apply_eq]; exact hk_val
  have hSdag_entry : S_dag () () = -5 / 21 := by
    dsimp only [S_dag, J]; rw [acPowerFlowJacobian_def,
      encodedSensitivityP_eq_sensVQ_mul hJ_pf hJpθ_pos.isUnit,
      (sensVQ_eq_schur_inv hJ_pf hJpθ_pos.isUnit).1, hschur_eq, inv_one, Matrix.one_mul]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, hK00,
      hJqθ, hJpθ_inv]; norm_num
  have hK_unit : IsUnit (posPowerFactorMatrix α) :=
    ((powerFactorMatrix_isUnit_iff_mem_Ioo (fun _ ↦ by norm_num)
      (fun ⟨⟩ ↦ Set.Ioo_subset_Icc_self hα_mem)).mp (fun ⟨⟩ ↦ hα_mem)).2
  have hSdag_unit : IsUnit S_dag := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique, hSdag_entry, isUnit_iff_ne_zero]; norm_num
  have hSddag_unit : IsUnit S_ddag := by
    dsimp only [S_ddag]
    exact encodedSensitivityP_mul_inv_eq_encodedSensitivityQ (sensVP J) (sensVQ J) hK_unit ▸
      hSdag_unit.mul (isUnit_inv_of_isUnit_mat hK_unit)
  have hSddag_entry : S_ddag () () = -5 / 7 := by
    have hmul := congr_fun (congr_fun
      (encodedSensitivityQ_mul_eq_encodedSensitivityP (sensVP J) (sensVQ J) hK_unit) ()) ()
    simp only [Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton] at hmul
    change S_ddag () () * posPowerFactorMatrix α () () = S_dag () () at hmul
    rw [hK00] at hmul; linarith [hSdag_entry]
  have hnot_qpd {A : Matrix Unit Unit ℝ} (hneg : A () () < 0) : ¬ IsQuadPosDef A := fun h ↦ by
    have h1 := (isQuadPosDef_iff A).mp h (fun _ ↦ 1) (fun h0 ↦ one_ne_zero (congr_fun h0 ()))
    simp only [dotProduct, Matrix.mulVec, Finset.univ_unique, Finset.sum_singleton, mul_one,
      one_mul] at h1; linarith
  exact ⟨⟨hp, hq, hα_mem, hk_val⟩, ⟨by dsimp only [J]; rwa [acPowerFlowJacobian_def], hJpθ_pos⟩,
    ⟨hM_unit, hspread_lt⟩, ⟨hSdag_entry, hSdag_unit, hSddag_unit,
      (isUnit_encodedSensitivityP_iff_existsUnique _ _ _).mp hSdag_unit⟩,
    ⟨hnot_qpd (by linarith [hSdag_entry]), hnot_qpd (by linarith [hSddag_entry])⟩⟩

end OnlyIfCounterexample

/-! ### 3. Non-Degenerate Two-Bus Cascade AC Network Joint Witness -/

/-- Passive RL 3-bus radial cascade admittance matrix (`0 — 1 — 2`, `Fin 2 ⊕ Unit`). -/
def cascadeY : Matrix (Fin 2) (Fin 2 ⊕ Unit) ℂ :=
  Matrix.of fun i m ↦ if i = 0 then
    Sum.elim (fun j ↦ if j = 0 then (9 : ℂ) - 12 * I else (-3 : ℂ) + 4 * I)
      (fun _ ↦ (-6 : ℂ) + 8 * I) m
  else Sum.elim (fun j ↦ if j = 0 then (-3 : ℂ) + 4 * I else (3 : ℂ) - 4 * I) (fun _ ↦ 0) m

/-- Slack-bus complex voltage phasor `(72 / 125) - (54 / 125) j` for the 3-bus cascade network. -/
def cascadeSlack : Unit → ℂ := fun _ ↦ (72 / 125 : ℂ) - (54 / 125 : ℂ) * I
/-- Polar voltage-magnitude profile `![1, 17 / 10]` across the two PQ buses of the cascade. -/
def cascadeV : Fin 2 → ℝ := ![1, 17 / 10]
/-- Polar phase-angle profile `![0, arcsin (36 / 85)]` across the two PQ buses of the cascade. -/
def cascadeTheta : Fin 2 → ℝ := ![0, Real.arcsin (36 / 85)]
/-- Nodal power-factor vector `α_i = powerFactor(p_i, q_i)` at the cascade operating point. -/
def cascadeAlpha : Fin 2 → ℝ := fun i ↦
  powerFactor (pqActivePower cascadeY cascadeSlack cascadeTheta cascadeV i)
    (pqReactivePower cascadeY cascadeSlack cascadeTheta cascadeV i)

theorem cascadeY_def : cascadeY = Matrix.of fun i m ↦ if i = 0 then
    Sum.elim (fun j ↦ if j = 0 then (9 : ℂ) - 12 * I else (-3 : ℂ) + 4 * I)
      (fun _ ↦ (-6 : ℂ) + 8 * I) m
  else Sum.elim (fun j ↦ if j = 0 then (-3 : ℂ) + 4 * I else (3 : ℂ) - 4 * I) (fun _ ↦ 0) m := rfl

@[simp] theorem cascadeSlack_apply (s : Unit) :
    cascadeSlack s = (72 / 125 : ℂ) - (54 / 125 : ℂ) * I := rfl
@[simp] theorem cascadeV_zero : cascadeV 0 = 1 := rfl
@[simp] theorem cascadeV_one : cascadeV 1 = 17 / 10 := rfl
@[simp] theorem cascadeTheta_zero : cascadeTheta 0 = 0 := rfl
@[simp] theorem cascadeTheta_one : cascadeTheta 1 = Real.arcsin (36 / 85) := rfl
@[simp] theorem cascadeAlpha_apply (i : Fin 2) : cascadeAlpha i =
    powerFactor (pqActivePower cascadeY cascadeSlack cascadeTheta cascadeV i)
      (pqReactivePower cascadeY cascadeSlack cascadeTheta cascadeV i) := rfl

section TwoBusCascadeWitness
open scoped Matrix.Norms.L2Operator

private lemma forall_fin_two {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i :=
  fun i ↦ by fin_cases i <;> assumption

private def mat2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)
@[simp] private lemma mat2_00 (a b c d : ℝ) : mat2 a b c d 0 0 = a := rfl
@[simp] private lemma mat2_01 (a b c d : ℝ) : mat2 a b c d 0 1 = b := rfl
@[simp] private lemma mat2_10 (a b c d : ℝ) : mat2 a b c d 1 0 = c := rfl
@[simp] private lemma mat2_11 (a b c d : ℝ) : mat2 a b c d 1 1 = d := rfl

private lemma mat2_ext {A : Matrix (Fin 2) (Fin 2) ℝ} {a b c d : ℝ}
    (h00 : A 0 0 = a) (h01 : A 0 1 = b) (h10 : A 1 0 = c) (h11 : A 1 1 = d) : A = mat2 a b c d := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption
private lemma mat2_eq_one {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : A 0 0 = 1) (h01 : A 0 1 = 0) (h10 : A 1 0 = 0) (h11 : A 1 1 = 1) : A = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> first | exact h00 | exact h01 | exact h10 | exact h11
private lemma mat2_not_isSymm {a b c d : ℝ} (hbc : b ≠ c) : ¬ (mat2 a b c d).IsSymm := fun hs ↦
  hbc (by simpa [Matrix.transpose_apply] using (congr_fun (congr_fun hs 0) 1).symm)

private lemma isQuadPosDef_fin_two {A : Matrix (Fin 2) (Fin 2) ℝ} (h00 : 0 < A 0 0)
    (hdisc : 0 < 4 * A 0 0 * A 1 1 - (A 0 1 + A 1 0) ^ 2) : IsQuadPosDef A := by
  rw [isQuadPosDef_iff]; intro x hx
  have hquad : dotProduct x (A *ᵥ x) =
      A 0 0 * x 0 ^ 2 + (A 0 1 + A 1 0) * x 0 * x 1 + A 1 1 * x 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  rw [hquad]; by_cases hx1 : x 1 = 0
  · rw [hx1]; nlinarith [sq_pos_of_ne_zero fun hx0 : x 0 = 0 ↦
      hx (by ext i; fin_cases i <;> assumption)]
  · have hid : 4 * A 0 0 * (A 0 0 * x 0 ^ 2 + (A 0 1 + A 1 0) * x 0 * x 1 + A 1 1 * x 1 ^ 2) =
        (2 * A 0 0 * x 0 + (A 0 1 + A 1 0) * x 1) ^ 2 +
          (4 * A 0 0 * A 1 1 - (A 0 1 + A 1 0) ^ 2) * x 1 ^ 2 := by ring
    nlinarith [add_pos_of_nonneg_of_pos (sq_nonneg (2 * A 0 0 * x 0 + (A 0 1 + A 1 0) * x 1))
      (mul_pos hdisc (sq_pos_of_ne_zero hx1))]

private lemma l2_opNorm_sq_fin_two_le (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖A‖ ^ 2 ≤ (A 0 0) ^ 2 + (A 0 1) ^ 2 + (A 1 0) ^ 2 + (A 1 1) ^ 2 := by
  let s : ℝ := (A 0 0) ^ 2 + (A 0 1) ^ 2 + (A 1 0) ^ 2 + (A 1 1) ^ 2
  have hs : 0 ≤ s := by positivity
  refine (pow_le_pow_left₀ (norm_nonneg A) ?_ 2).trans_eq (Real.sq_sqrt hs)
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) A).opNorm_le_bound (Real.sqrt_nonneg _)
    fun x ↦ (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt hs, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
    Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (A 0 0 * x.ofLp 1 - A 0 1 * x.ofLp 0),
    sq_nonneg (A 1 0 * x.ofLp 1 - A 1 1 * x.ofLp 0)]

private lemma cascade_polarPhasors :
    polarPhasor (cascadeV 0) (cascadeTheta 0) = 1 ∧
      polarPhasor (cascadeV 1) (cascadeTheta 1) = (77 / 50 : ℂ) + (18 / 25 : ℂ) * I := by
  refine ⟨by simp, ?_⟩
  have hsin : Real.sin (Real.arcsin (36 / 85)) = 36 / 85 :=
    Real.sin_arcsin (by norm_num) (by norm_num)
  have hcos : Real.cos (Real.arcsin (36 / 85)) = 77 / 85 := by
    rw [Real.cos_arcsin, show (1 : ℝ) - (36 / 85) ^ 2 = (77 / 85) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  apply Complex.ext <;> [rw [polarPhasor_re, cascadeV_one, cascadeTheta_one, hcos];
    rw [polarPhasor_im, cascadeV_one, cascadeTheta_one, hsin]] <;> simp <;> norm_num

private lemma cascade_powers_and_alpha :
    let p := pqActivePower cascadeY cascadeSlack cascadeTheta cascadeV
    let q := pqReactivePower cascadeY cascadeSlack cascadeTheta cascadeV
    let k : Fin 2 → ℝ := fun i ↦ posPowerFactorRatio (cascadeAlpha i)
    p 0 = 3 / 2 ∧ p 1 = 693 / 100 ∧ q 0 = 4 / 5 ∧ q 1 = 81 / 25 ∧
      (∀ i : Fin 2, cascadeAlpha i ∈ Set.Ioo 0 1) ∧ cascadeAlpha 0 ≠ cascadeAlpha 1 ∧
      k 0 = 8 / 15 ∧ k 1 = 36 / 77 ∧ diagMax k = 8 / 15 ∧ diagMin k = 36 / 77 ∧
      diagSpread k = 76 / 1155 := by
  intro p q k; obtain ⟨hv0, hv1⟩ := cascade_polarPhasors
  have hS0 : busComplexPower cascadeY (fun j ↦ polarPhasor (cascadeV j) (cascadeTheta j))
      cascadeSlack 0 = (3 / 2 : ℂ) + (4 / 5 : ℂ) * I := by
    rw [busComplexPower_def, busCurrent_def, Fintype.sum_sum_type, Fin.sum_univ_two]
    simp only [Finset.univ_unique, Finset.sum_singleton, hv0, hv1, cascadeY_def, cascadeSlack_apply,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, ↓reduceIte]
    apply Complex.ext <;> simp <;> norm_num
  have hS1 : busComplexPower cascadeY (fun j ↦ polarPhasor (cascadeV j) (cascadeTheta j))
      cascadeSlack 1 = (693 / 100 : ℂ) + (81 / 25 : ℂ) * I := by
    rw [busComplexPower_def, busCurrent_def, Fintype.sum_sum_type, Fin.sum_univ_two]
    simp only [Finset.univ_unique, Finset.sum_singleton, hv0, hv1, cascadeY_def, cascadeSlack_apply,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, one_ne_zero, ↓reduceIte]
    apply Complex.ext <;> simp <;> norm_num
  have hp0 : p 0 = 3 / 2 := by simp [p, pqActivePower_def, hS0]
  have hq0 : q 0 = 4 / 5 := by simp [q, pqReactivePower_def, hS0]
  have hp1 : p 1 = 693 / 100 := by simp [p, pqActivePower_def, hS1]
  have hq1 : q 1 = 81 / 25 := by simp [q, pqReactivePower_def, hS1]
  dsimp only [p, q] at hp0 hq0 hp1 hq1
  have hα0 : cascadeAlpha 0 = 15 / 17 := by
    rw [cascadeAlpha_apply, hp0, hq0, powerFactor_def,
      show (3 / 2 : ℝ) ^ 2 + (4 / 5 : ℝ) ^ 2 = (17 / 10 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  have hα1 : cascadeAlpha 1 = 77 / 85 := by
    rw [cascadeAlpha_apply, hp1, hq1, powerFactor_def,
      show (693 / 100 : ℝ) ^ 2 + (81 / 25 : ℝ) ^ 2 = (153 / 20 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  have hk0 : k 0 = 8 / 15 := by
    dsimp only [k]; rw [hα0, posPowerFactorRatio_def,
      show (1 : ℝ) - (15 / 17) ^ 2 = (8 / 17) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hk1 : k 1 = 36 / 77 := by
    dsimp only [k]; rw [hα1, posPowerFactorRatio_def,
      show (1 : ℝ) - (77 / 85) ^ 2 = (36 / 85) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hkmax : diagMax k = 8 / 15 := le_antisymm
    (Finset.sup'_le Finset.univ_nonempty k fun i _ ↦
      forall_fin_two (P := fun j ↦ k j ≤ 8 / 15) (by rw [hk0]) (by rw [hk1]; norm_num) i)
    (hk0 ▸ apply_le_diagMax k 0)
  have hkmin : diagMin k = 36 / 77 := le_antisymm (hk1 ▸ diagMin_le_apply k 1)
    (Finset.le_inf' Finset.univ_nonempty k fun i _ ↦
      forall_fin_two (P := fun j ↦ 36 / 77 ≤ k j) (by rw [hk0]; norm_num) (by rw [hk1]) i)
  exact ⟨hp0, hp1, hq0, hq1,
    forall_fin_two (by rw [hα0]; constructor <;> norm_num) (by rw [hα1]; constructor <;> norm_num),
    by rw [hα0, hα1]; norm_num, hk0, hk1, hkmax, hkmin,
    by rw [diagSpread_def, hkmax, hkmin]; norm_num⟩

private lemma cascade_jacobian_blocks :
    jacobianPTheta cascadeY cascadeSlack cascadeTheta cascadeV =
        mat2 (56 / 5) (-4) (-208 / 25) (208 / 25) ∧
      jacobianQTheta cascadeY cascadeSlack cascadeTheta cascadeV =
        mat2 (-15 / 2) (15 / 2) (87 / 50) (-87 / 50) ∧
      jacobianPV cascadeY cascadeSlack cascadeTheta cascadeV =
        mat2 (21 / 2) (-75 / 17) (-87 / 50) (156 / 17) ∧
      jacobianQV cascadeY cascadeSlack cascadeTheta cascadeV =
        mat2 (64 / 5) (-40 / 17) (-208 / 25) (148 / 17) := by
  obtain ⟨hv0, hv1⟩ := cascade_polarPhasors
  obtain ⟨hp0, hp1, hq0, hq1, _⟩ := cascade_powers_and_alpha
  have hv0_ne : cascadeV 0 ≠ 0 := by simp
  have hv1_ne : cascadeV 1 ≠ 0 := by simp
  have hoff01 : polarPhasor (cascadeV 0) (cascadeTheta 0) *
      star (cascadeY 0 (Sum.inl 1) * polarPhasor (cascadeV 1) (cascadeTheta 1)) =
      (-15 / 2 : ℂ) - 4 * I := by
    rw [hv0, hv1, cascadeY_def]; apply Complex.ext <;> simp <;> norm_num
  have hoff10 : polarPhasor (cascadeV 1) (cascadeTheta 1) *
      star (cascadeY 1 (Sum.inl 0) * polarPhasor (cascadeV 0) (cascadeTheta 0)) =
      (-87 / 50 : ℂ) - (208 / 25 : ℂ) * I := by
    rw [hv0, hv1, cascadeY_def]; apply Complex.ext <;> simp <;> norm_num
  have hY00 : cascadeY 0 (Sum.inl 0) = (9 : ℂ) - 12 * I := rfl
  have hY11 : cascadeY 1 (Sum.inl 1) = (3 : ℂ) - 4 * I := rfl
  refine ⟨mat2_ext ?_ ?_ ?_ ?_, mat2_ext ?_ ?_ ?_ ?_, mat2_ext ?_ ?_ ?_ ?_, mat2_ext ?_ ?_ ?_ ?_⟩
  · rw [jacobianPTheta_apply_diag, hq0, hY00, cascadeV_zero]; simp; norm_num
  · rw [jacobianPTheta_apply_offDiag _ _ _ _ (by decide), hoff01]; simp
  · rw [jacobianPTheta_apply_offDiag _ _ _ _ (by decide), hoff10]; simp; norm_num
  · rw [jacobianPTheta_apply_diag, hq1, hY11, cascadeV_one]; simp; norm_num
  · rw [jacobianQTheta_apply_diag, hp0, hY00, cascadeV_zero]; simp; norm_num
  · rw [jacobianQTheta_apply_offDiag _ _ _ _ (by decide), hoff01]; simp; norm_num
  · rw [jacobianQTheta_apply_offDiag _ _ _ _ (by decide), hoff10]; simp; norm_num
  · rw [jacobianQTheta_apply_diag, hp1, hY11, cascadeV_one]; simp; norm_num
  · rw [jacobianPV_apply_diag _ _ _ _ hv0_ne, hp0, hY00, cascadeV_zero]; simp; norm_num
  · rw [jacobianPV_apply_offDiag _ _ _ _ (by decide) hv1_ne, hoff01, cascadeV_one]; simp; norm_num
  · rw [jacobianPV_apply_offDiag _ _ _ _ (by decide) hv0_ne, hoff10, cascadeV_zero]; simp
  · rw [jacobianPV_apply_diag _ _ _ _ hv1_ne, hp1, hY11, cascadeV_one]; simp; norm_num
  · rw [jacobianQV_apply_diag _ _ _ _ hv0_ne, hq0, hY00, cascadeV_zero]; simp; norm_num
  · rw [jacobianQV_apply_offDiag _ _ _ _ (by decide) hv1_ne, hoff01, cascadeV_one]; simp; norm_num
  · rw [jacobianQV_apply_offDiag _ _ _ _ (by decide) hv0_ne, hoff10, cascadeV_zero]; simp; norm_num
  · rw [jacobianQV_apply_diag _ _ _ _ hv1_ne, hq1, hY11, cascadeV_one]; simp; norm_num

/-- Joint multi-bus (`N = Fin 2`, `S = Unit`) passive radial cascade AC network witness proving
simultaneous inhabitation of: (1) distinct bus power factors `α_0 ≠ α_1` in `(0, 1)` with
`Δk = 76 / 1155 > 0`, (2) non-symmetric `IsQuadPosDef J_pθ` and `IsUnit J`, (3) `IsQuadPosDef M`
and `0 < Δk < ‖M⁻¹‖⁻¹ * ‖J_pθ‖⁻¹`, (4) non-symmetric `IsQuadPosDef S_†` with unique coupled
recovery, and (5) `S^v_q 1 1 ≠ S^v_p 1 1` and linearly independent columns at bus `1`. -/
theorem twoBus_cascade_joint_witness :
    let p := pqActivePower cascadeY cascadeSlack cascadeTheta cascadeV
    let q := pqReactivePower cascadeY cascadeSlack cascadeTheta cascadeV
    let k : Fin 2 → ℝ := fun i ↦ posPowerFactorRatio (cascadeAlpha i)
    let J := acPowerFlowJacobian cascadeY cascadeSlack cascadeTheta cascadeV
    let J_pθ := jacobianPTheta cascadeY cascadeSlack cascadeTheta cascadeV
    let J_qθ := jacobianQTheta cascadeY cascadeSlack cascadeTheta cascadeV
    let M := neumannRefMatrix J_pθ J_qθ (diagMax k); let S_vp := sensVP J; let S_vq := sensVQ J
    let S_dag := encodedSensitivityP S_vp S_vq (posPowerFactorMatrix cascadeAlpha)
    (p 0 = 3 / 2 ∧ p 1 = 693 / 100 ∧ q 0 = 4 / 5 ∧ q 1 = 81 / 25 ∧
      (∀ i : Fin 2, cascadeAlpha i ∈ Set.Ioo 0 1) ∧ cascadeAlpha 0 ≠ cascadeAlpha 1 ∧
      diagMax k = 8 / 15 ∧ diagMin k = 36 / 77 ∧ diagSpread k = 76 / 1155 ∧ 0 < diagSpread k) ∧
    (¬ J_pθ.IsSymm ∧ IsQuadPosDef J_pθ ∧ IsUnit J) ∧
    (IsQuadPosDef M ∧ IsUnit M ∧ diagSpread k < ‖M⁻¹‖⁻¹ * ‖J_pθ‖⁻¹) ∧
    (¬ S_dag.IsSymm ∧ IsQuadPosDef S_dag ∧ ∀ Δv : Fin 2 → ℝ, ∃! Δx : Fin 2 ⊕ Fin 2 → ℝ,
      Δx ∘ Sum.inr = posPowerFactorMatrix cascadeAlpha *ᵥ (Δx ∘ Sum.inl) ∧
        wideSensitivity S_vp S_vq *ᵥ Δx = Δv) ∧
    (S_vq 1 1 ≠ S_vp 1 1 ∧
      LinearIndependent ℝ ![fun i : Fin 2 ↦ S_vp i 1, fun i : Fin 2 ↦ S_vq i 1]) := by
  intro p q k J J_pθ J_qθ M S_vp S_vq S_dag
  obtain ⟨hp0, hp1, hq0, hq1, hα_mem, hα_ne, hk0, hk1, hkmax, hkmin, hspread⟩ :=
    cascade_powers_and_alpha
  obtain ⟨hJpθ_eq, hJqθ_eq, hJpv_eq, hJqv_eq⟩ := cascade_jacobian_blocks
  let J_pv := jacobianPV cascadeY cascadeSlack cascadeTheta cascadeV
  let J_qv := jacobianQV cascadeY cascadeSlack cascadeTheta cascadeV
  have hJ_def : J = powerFlowJacobian J_pθ J_pv J_qθ J_qv := acPowerFlowJacobian_def _ _ _ _
  have hJpθ_qpd : IsQuadPosDef J_pθ := by
    dsimp only [J_pθ]; rw [hJpθ_eq]; refine isQuadPosDef_fin_two ?_ ?_ <;> simp; norm_num
  have hJpθ_inv : J_pθ⁻¹ = mat2 (5 / 36) (125 / 1872) (5 / 36) (175 / 936) := by
    dsimp only [J_pθ]; rw [hJpθ_eq]; refine Matrix.inv_eq_right_inv (mat2_eq_one ?_ ?_ ?_ ?_) <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  let schur := mat2 (59773 / 4160) (-85 / 8) (-7225 / 832) (85 / 8)
  have hschur_eq : J_qv - J_qθ * J_pθ⁻¹ * J_pv = schur := by
    dsimp only [J_qv, J_qθ, J_pv]; rw [hJqv_eq, hJqθ_eq, hJpθ_inv, hJpv_eq]
    refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  let invSchur := mat2 (130 / 739) (130 / 739) (425 / 2956) (59773 / 251260)
  have hschur_mul : schur * invSchur = 1 := by
    refine mat2_eq_one ?_ ?_ ?_ ?_ <;>
      simp [schur, invSchur, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hJ_pf : IsUnit (powerFlowJacobian J_pθ J_pv J_qθ J_qv) := by
    obtain ⟨_⟩ := hJpθ_qpd.isUnit.nonempty_invertible
    rw [powerFlowJacobian_def, Matrix.isUnit_fromBlocks_iff_of_invertible₁₁,
      Matrix.invOf_eq_nonsing_inv, hschur_eq, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0; have hdet := congrArg Matrix.det hschur_mul
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at hdet; exact zero_ne_one hdet
  have hM_eq : M = mat2 (2021 / 150) (-289 / 30) (-4633 / 750) (4633 / 750) := by
    dsimp only [M, J_pθ, J_qθ]; rw [neumannRefMatrix_def, hkmax, hJpθ_eq, hJqθ_eq]
    refine mat2_ext ?_ ?_ ?_ ?_ <;> simp <;> norm_num
  have hM_qpd : IsQuadPosDef M := by
    rw [hM_eq]; refine isQuadPosDef_fin_two ?_ ?_ <;> simp; norm_num
  have hM_inv : M⁻¹ = mat2 (25 / 96) (180625 / 444768) (25 / 96) (252625 / 444768) := by
    rw [hM_eq]; refine Matrix.inv_eq_right_inv (mat2_eq_one ?_ ?_ ?_ ?_) <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hspread_lt : diagSpread k < ‖M⁻¹‖⁻¹ * ‖J_pθ‖⁻¹ := by
    have hMinv_pos := l2_opNorm_pos_of_isUnit_mat (isUnit_inv_of_isUnit_mat hM_qpd.isUnit)
    have hJpθ_pos := l2_opNorm_pos_of_isUnit_mat hJpθ_qpd.isUnit
    have hMinv_sq := (l2_opNorm_sq_fin_two_le M⁻¹).trans_eq
      (show _ = (25 / 96 : ℝ) ^ 2 + (180625 / 444768) ^ 2 + (25 / 96) ^ 2 + (252625 / 444768) ^ 2
        by rw [hM_inv]; rfl)
    have hJpθ_sq := (l2_opNorm_sq_fin_two_le J_pθ).trans_eq
      (show _ = (56 / 5 : ℝ) ^ 2 + (-4) ^ 2 + (-208 / 25) ^ 2 + (208 / 25) ^ 2
        by dsimp only [J_pθ]; rw [hJpθ_eq]; rfl)
    have hprod_sq : (‖M⁻¹‖ * ‖J_pθ‖ * diagSpread k) ^ 2 < 1 := by
      rw [show diagSpread k = 76 / 1155 from hspread, mul_pow, mul_pow]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul hMinv_sq hJpθ_sq (sq_nonneg _) (by positivity))
        (by positivity)).trans_lt (by norm_num)
    have h1 : (‖M⁻¹‖ * ‖J_pθ‖ * diagSpread k) * (‖M⁻¹‖⁻¹ * ‖J_pθ‖⁻¹) = diagSpread k := by
      field_simp [hMinv_pos.ne', hJpθ_pos.ne']
    nlinarith [mul_nonneg (mul_nonneg hMinv_pos.le hJpθ_pos.le) (diagSpread_nonneg k),
      mul_pos (inv_pos.mpr hMinv_pos) (inv_pos.mpr hJpθ_pos)]
  have hSvq_pf : sensVQ (powerFlowJacobian J_pθ J_pv J_qθ J_qv) = invSchur :=
    (sensVQ_eq_schur_inv hJ_pf hJpθ_qpd.isUnit).1.trans
      (hschur_eq ▸ Matrix.inv_eq_right_inv hschur_mul)
  have hSvq_eq : S_vq = invSchur := by dsimp only [S_vq]; rwa [hJ_def]
  have hSvp_eq : S_vp = mat2 0 (-90 / 739) 0 (-5016 / 62815) := by
    dsimp only [S_vp]; rw [hJ_def, sensVP_eq_neg_sensVQ_mul hJ_pf hJpθ_qpd.isUnit, hSvq_pf,
      show J_qθ = _ from hJqθ_eq, hJpθ_inv]
    refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [invSchur, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hK_eq : posPowerFactorMatrix cascadeAlpha = mat2 (8 / 15) 0 0 (36 / 77) :=
    posPowerFactorMatrix_def cascadeAlpha ▸ mat2_ext
      (by simp only [Matrix.diagonal_apply_eq]; exact hk0) (by simp) (by simp)
      (by simp only [Matrix.diagonal_apply_eq]; exact hk1)
  have hSdag_eq : S_dag = mat2 (208 / 2217) (-2250 / 56903) (170 / 2217) (255 / 8129) := by
    dsimp only [S_dag]; rw [encodedSensitivityP_def, hSvp_eq, hSvq_eq, hK_eq]
    refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [invSchur, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hSdag_qpd : IsQuadPosDef S_dag := by
    rw [hSdag_eq]; refine isQuadPosDef_fin_two ?_ ?_ <;> simp; norm_num
  have hK_unit : IsUnit (posPowerFactorMatrix cascadeAlpha) :=
    ((powerFactorMatrix_isUnit_iff_mem_Ioo (fun _ ↦ by norm_num)
      (fun i ↦ Set.Ioo_subset_Icc_self (hα_mem i))).mp hα_mem).2
  have hcol_li : LinearIndependent ℝ ![fun i : Fin 2 ↦ S_vp i 1, fun i : Fin 2 ↦ S_vq i 1] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hg0 := congr_fun hg 0; have hg1 := congr_fun hg 1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hSvp_eq, hSvq_eq, invSchur, mat2_01,
      mat2_11] at hg0 hg1
    exact forall_fin_two (by linarith) (by linarith)
  refine ⟨⟨hp0, hp1, hq0, hq1, hα_mem, hα_ne, hkmax, hkmin, hspread, by rw [hspread]; norm_num⟩,
    ⟨by dsimp only [J_pθ]; exact hJpθ_eq ▸ mat2_not_isSymm (by norm_num), hJpθ_qpd, hJ_def ▸ hJ_pf⟩,
    ⟨hM_qpd, hM_qpd.isUnit, hspread_lt⟩, ⟨hSdag_eq ▸ mat2_not_isSymm (by norm_num), hSdag_qpd,
      (thm2_quadPosDef_encodedSensitivityP hK_unit hSdag_qpd).2.2.1⟩,
    ⟨by rw [hSvq_eq, hSvp_eq]; simp [invSchur]; norm_num, hcol_li⟩⟩

/-- Passive 2-PQ-bus (`N = Fin 2`, `S = Unit`) radial series RL AC network counterexample to the
unconditional full-rank claim of Remark 2 (`main_final.tex`, lines 493–508, Eqs. (17)–(18)):
Assumption 1, `p_i > 0`, `q_i > 0`, `α_i ∈ (0, 1)`, Eqs. (11a)–(11b), Eqs. (15)–(16), and entrywise
distinctness `S^v_q i 0 ≠ S^v_p i 0` hold at every PQ bus `i`, yet
`S^v_p(:, 0) = -(1/3) S^v_q(:, 0)` so `busSensitivityCols S_vp S_vq 0` has nontrivial kernel and
singular Gram matrix `S_⊥ᵀ S_⊥`. -/
theorem remark2_collinear_cols_ac_counterexample :
    let Y : Matrix (Fin 2) (Fin 2 ⊕ Unit) ℂ := Matrix.of fun i m ↦ if i = 0 then
      Sum.elim (fun j ↦ if j = 0 then (3 : ℂ) - 6 * I else (-1 : ℂ) + 2 * I)
        (fun _ ↦ (-2 : ℂ) + 4 * I) m
      else Sum.elim (fun j ↦ if j = 0 then (-1 : ℂ) + 2 * I else (1 : ℂ) - 2 * I) (fun _ ↦ 0) m
    let vSlack : Unit → ℂ := fun _ ↦ (1 / 2 : ℂ) - (1 / 2 : ℂ) * I
    let θ : Fin 2 → ℝ := ![0, 0]
    let v : Fin 2 → ℝ := ![1, 6 / 5]
    let vBar : Fin 2 → ℂ := fun i ↦ polarPhasor (v i) (θ i)
    let p := pqActivePower Y vSlack θ v; let q := pqReactivePower Y vSlack θ v
    let α : Fin 2 → ℝ := fun i ↦ powerFactor (p i) (q i)
    let J := acPowerFlowJacobian Y vSlack θ v
    let S_vp := sensVP J; let S_vq := sensVQ J
    let wp : Fin 2 → ℂ :=
      ![(-7 / 68 : ℂ) + (171 / 340 : ℂ) * I, (-3 / 34 : ℂ) + (513 / 850 : ℂ) * I]
    let wq : Fin 2 → ℂ :=
      ![(21 / 68 : ℂ) - (173 / 340 : ℂ) * I, (9 / 34 : ℂ) - (519 / 850 : ℂ) * I]
    (p 0 = 14 / 5 ∧ p 1 = 6 / 25 ∧ q 0 = 3 / 5 ∧ q 1 = 12 / 25 ∧
      ∀ i : Fin 2, α i ∈ Set.Ioo 0 1) ∧
    (IsQuadPosDef (jacobianPTheta Y vSlack θ v) ∧ IsUnit J) ∧
    ((∀ i : Fin 2, (if i = 0 then (1 : ℂ) else 0) = phasorSensRhs Y vBar vSlack wp i) ∧
      (∀ i : Fin 2, (if i = 0 then (-I : ℂ) else 0) = phasorSensRhs Y vBar vSlack wq i) ∧
      ∀ i : Fin 2, (vBar i).re * (wq i).re + (vBar i).im * (wq i).im ≠ 0 ∧
        (vBar i).re * (wp i).re + (vBar i).im * (wp i).im ≠ 0 ∧
        S_vq i 0 ≠ 0 ∧ S_vp i 0 ≠ 0 ∧ S_vq i 0 ≠ S_vp i 0) ∧
    ((∃ Δx : Fin 2 → ℝ, Δx ≠ 0 ∧ busSensitivityCols S_vp S_vq 0 *ᵥ Δx = 0) ∧
      ¬ LinearIndependent ℝ ![fun i : Fin 2 ↦ S_vp i 0, fun i : Fin 2 ↦ S_vq i 0] ∧
      ¬ IsUnit ((busSensitivityCols S_vp S_vq 0)ᵀ * busSensitivityCols S_vp S_vq 0)) := by
  intro Y vSlack θ v vBar p q α J S_vp S_vq wp wq
  have hvBar0 : vBar 0 = 1 := by simp [vBar, θ, v]
  have hvBar1 : vBar 1 = (6 / 5 : ℂ) := by simp [vBar, θ, v]
  have hcur0 : busCurrent Y vBar vSlack 0 = (14 / 5 : ℂ) - (3 / 5 : ℂ) * I := by
    rw [busCurrent_def, Fintype.sum_sum_type, Fin.sum_univ_two]
    simp only [Finset.univ_unique, Finset.sum_singleton, hvBar0, hvBar1, Y, vSlack,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, ↓reduceIte]
    apply Complex.ext <;> simp <;> norm_num
  have hcur1 : busCurrent Y vBar vSlack 1 = (1 / 5 : ℂ) - (2 / 5 : ℂ) * I := by
    rw [busCurrent_def, Fintype.sum_sum_type, Fin.sum_univ_two]
    simp only [Finset.univ_unique, Finset.sum_singleton, hvBar0, hvBar1, Y, vSlack,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, one_ne_zero, ↓reduceIte]
    apply Complex.ext <;> simp <;> norm_num
  have hp0 : p 0 = 14 / 5 := by
    change (vBar 0 * star (busCurrent Y vBar vSlack 0)).re = 14 / 5; rw [hvBar0, hcur0]; simp
  have hq0 : q 0 = 3 / 5 := by
    change (vBar 0 * star (busCurrent Y vBar vSlack 0)).im = 3 / 5; rw [hvBar0, hcur0]; simp
  have hp1 : p 1 = 6 / 25 := by
    change (vBar 1 * star (busCurrent Y vBar vSlack 1)).re = 6 / 25
    rw [hvBar1, hcur1]; simp; norm_num
  have hq1 : q 1 = 12 / 25 := by
    change (vBar 1 * star (busCurrent Y vBar vSlack 1)).im = 12 / 25
    rw [hvBar1, hcur1]; simp; norm_num
  dsimp only [p, q] at hp0 hq0 hp1 hq1
  have hpf_ioo {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : powerFactor a b ∈ Set.Ioo 0 1 := by
    have hden : 0 < √(a ^ 2 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
    exact ⟨div_pos ha hden, (div_lt_one hden).mpr ((Real.sqrt_sq ha.le).symm.trans_lt
      (Real.sqrt_lt_sqrt (sq_nonneg a) (by nlinarith [sq_pos_of_pos hb])))⟩
  have hα_mem : ∀ i : Fin 2, α i ∈ Set.Ioo 0 1 := forall_fin_two
    (by dsimp only [α, p, q]; rw [hp0, hq0]; exact hpf_ioo (by norm_num) (by norm_num))
    (by dsimp only [α, p, q]; rw [hp1, hq1]; exact hpf_ioo (by norm_num) (by norm_num))
  have hoff01 : polarPhasor (v 0) (θ 0) * star (Y 0 (Sum.inl 1) * polarPhasor (v 1) (θ 1)) =
      (-6 / 5 : ℂ) - (12 / 5 : ℂ) * I := by
    change vBar 0 * star (Y 0 (Sum.inl 1) * vBar 1) = _; rw [hvBar0, hvBar1]
    apply Complex.ext <;> simp [Y] <;> norm_num
  have hoff10 : polarPhasor (v 1) (θ 1) * star (Y 1 (Sum.inl 0) * polarPhasor (v 0) (θ 0)) =
      (-6 / 5 : ℂ) - (12 / 5 : ℂ) * I := by
    change vBar 1 * star (Y 1 (Sum.inl 0) * vBar 0) = _; rw [hvBar0, hvBar1]
    apply Complex.ext <;> simp [Y] <;> norm_num
  have hv0_ne : v 0 ≠ 0 := by simp [v]
  have hv1_ne : v 1 ≠ 0 := by simp [v]
  have hJpθ : jacobianPTheta Y vSlack θ v = mat2 (27 / 5) (-12 / 5) (-12 / 5) (12 / 5) := by
    refine mat2_ext ?_ ?_ ?_ ?_
    · rw [jacobianPTheta_apply_diag, hq0]; simp [v, Y]; norm_num
    · rw [jacobianPTheta_apply_offDiag _ _ _ _ (by decide), hoff01]; simp; norm_num
    · rw [jacobianPTheta_apply_offDiag _ _ _ _ (by decide), hoff10]; simp; norm_num
    · rw [jacobianPTheta_apply_diag, hq1]; simp [v, Y]; norm_num
  have hJqθ : jacobianQTheta Y vSlack θ v = mat2 (-1 / 5) (6 / 5) (6 / 5) (-6 / 5) := by
    refine mat2_ext ?_ ?_ ?_ ?_
    · rw [jacobianQTheta_apply_diag, hp0]; simp [v, Y]; norm_num
    · rw [jacobianQTheta_apply_offDiag _ _ _ _ (by decide), hoff01]; simp; norm_num
    · rw [jacobianQTheta_apply_offDiag _ _ _ _ (by decide), hoff10]; simp; norm_num
    · rw [jacobianQTheta_apply_diag, hp1]; simp [v, Y]; norm_num
  have hJpv : jacobianPV Y vSlack θ v = mat2 (29 / 5) (-1) (-6 / 5) (7 / 5) := by
    refine mat2_ext ?_ ?_ ?_ ?_
    · rw [jacobianPV_apply_diag _ _ _ _ hv0_ne, hp0]; simp [v, Y]; norm_num
    · rw [jacobianPV_apply_offDiag _ _ _ _ (by decide) hv1_ne, hoff01]; simp [v]; norm_num
    · rw [jacobianPV_apply_offDiag _ _ _ _ (by decide) hv0_ne, hoff10]; simp [v]
    · rw [jacobianPV_apply_diag _ _ _ _ hv1_ne, hp1]; simp [v, Y]; norm_num
  have hJqv : jacobianQV Y vSlack θ v = mat2 (33 / 5) (-2) (-12 / 5) (14 / 5) := by
    refine mat2_ext ?_ ?_ ?_ ?_
    · rw [jacobianQV_apply_diag _ _ _ _ hv0_ne, hq0]; simp [v, Y]; norm_num
    · rw [jacobianQV_apply_offDiag _ _ _ _ (by decide) hv1_ne, hoff01]; simp [v]; norm_num
    · rw [jacobianQV_apply_offDiag _ _ _ _ (by decide) hv0_ne, hoff10]; simp [v]; norm_num
    · rw [jacobianQV_apply_diag _ _ _ _ hv1_ne, hq1]; simp [v, Y]; norm_num
  have hJpθ_qpd : IsQuadPosDef (jacobianPTheta Y vSlack θ v) := by
    rw [hJpθ]; refine isQuadPosDef_fin_two ?_ ?_ <;> simp; norm_num
  have hJpθ_inv : (jacobianPTheta Y vSlack θ v)⁻¹ = mat2 (1 / 3) (1 / 3) (1 / 3) (3 / 4) := by
    rw [hJpθ]; refine Matrix.inv_eq_right_inv (mat2_eq_one ?_ ?_ ?_ ?_) <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  let schur := mat2 (17 / 3) (-17 / 6) (-3) (7 / 2)
  have hschur_eq : jacobianQV Y vSlack θ v - jacobianQTheta Y vSlack θ v *
      (jacobianPTheta Y vSlack θ v)⁻¹ * jacobianPV Y vSlack θ v = schur := by
    rw [hJqv, hJqθ, hJpθ_inv, hJpv]
    refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  let invSchur := mat2 (21 / 68) (1 / 4) (9 / 34) (1 / 2)
  have hschur_mul : schur * invSchur = 1 := by
    refine mat2_eq_one ?_ ?_ ?_ ?_ <;>
      simp [schur, invSchur, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hJ_pf : IsUnit (powerFlowJacobian (jacobianPTheta Y vSlack θ v) (jacobianPV Y vSlack θ v)
      (jacobianQTheta Y vSlack θ v) (jacobianQV Y vSlack θ v)) := by
    obtain ⟨_⟩ := hJpθ_qpd.isUnit.nonempty_invertible
    rw [powerFlowJacobian_def, Matrix.isUnit_fromBlocks_iff_of_invertible₁₁,
      Matrix.invOf_eq_nonsing_inv, hschur_eq, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0; have hdet := congrArg Matrix.det hschur_mul
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at hdet; exact zero_ne_one hdet
  have hSvq_eq : S_vq = invSchur := by
    dsimp only [S_vq, J]; rw [acPowerFlowJacobian_def]
    exact (sensVQ_eq_schur_inv hJ_pf hJpθ_qpd.isUnit).1.trans
      (hschur_eq ▸ Matrix.inv_eq_right_inv hschur_mul)
  have hSvp_eq : S_vp = mat2 (-7 / 68) (-9 / 68) (-3 / 34) (1 / 34) := by
    dsimp only [S_vp, J]
    rw [acPowerFlowJacobian_def, sensVP_eq_neg_sensVQ_mul hJ_pf hJpθ_qpd.isUnit,
      (sensVQ_eq_schur_inv hJ_pf hJpθ_qpd.isUnit).1.trans
        (hschur_eq ▸ Matrix.inv_eq_right_inv hschur_mul), hJqθ, hJpθ_inv]
    refine mat2_ext ?_ ?_ ?_ ?_ <;>
      simp [invSchur, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hwp_rhs : ∀ i : Fin 2, (if i = 0 then (1 : ℂ) else 0) = phasorSensRhs Y vBar vSlack wp i :=
    forall_fin_two
      (by rw [phasorSensRhs_def, Fin.sum_univ_two, hcur0, hvBar0]; apply Complex.ext <;>
        simp [wp, Y] <;> norm_num)
      (by rw [phasorSensRhs_def, Fin.sum_univ_two, hcur1, hvBar1]; apply Complex.ext <;>
        simp [wp, Y] <;> norm_num)
  have hwq_rhs : ∀ i : Fin 2, (if i = 0 then (-I : ℂ) else 0) = phasorSensRhs Y vBar vSlack wq i :=
    forall_fin_two
      (by rw [phasorSensRhs_def, Fin.sum_univ_two, hcur0, hvBar0]; apply Complex.ext <;>
        simp [wq, Y] <;> norm_num)
      (by rw [phasorSensRhs_def, Fin.sum_univ_two, hcur1, hvBar1]; apply Complex.ext <;>
        simp [wq, Y] <;> norm_num)
  have hker_vec : busSensitivityCols S_vp S_vq 0 *ᵥ ![3, 1] = 0 := by
    ext i; fin_cases i <;>
      simp [busSensitivityCols_mulVec, hSvp_eq, hSvq_eq, invSchur] <;> norm_num
  have hvec_ne : (![3, 1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by have := congr_fun h0 0; norm_num at this
  have hnot_li : ¬ LinearIndependent ℝ ![fun i : Fin 2 ↦ S_vp i 0, fun i : Fin 2 ↦ S_vq i 0] := by
    rw [← ker_busSensitivityCols_eq_zero_iff_linearIndependent]
    exact fun hall ↦ hvec_ne ((hall ![3, 1]).mp hker_vec)
  exact ⟨⟨hp0, hp1, hq0, hq1, hα_mem⟩, ⟨hJpθ_qpd, by dsimp only [J]; rwa [acPowerFlowJacobian_def]⟩,
    ⟨hwp_rhs, hwq_rhs, forall_fin_two
      (by simp [hvBar0, wq, wp, hSvq_eq, hSvp_eq, invSchur]; norm_num)
      (by simp [hvBar1, wq, wp, hSvq_eq, hSvp_eq, invSchur]; norm_num)⟩,
    ⟨⟨![3, 1], hvec_ne, hker_vec⟩, hnot_li, fun hu ↦ hvec_ne
      ((Matrix.mulVec_injective_iff_isUnit.mpr hu)
        (by rw [← Matrix.mulVec_mulVec, hker_vec, Matrix.mulVec_zero, Matrix.mulVec_zero]))⟩⟩

end TwoBusCascadeWitness
end Papers.arxiv_2212_01471
