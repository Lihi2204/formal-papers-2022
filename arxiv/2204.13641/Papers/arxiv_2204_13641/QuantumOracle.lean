module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Manzano, Daniele Musso, Álvaro
   Leitao, "Real Quantum Amplitude Estimation", arXiv:2204.13641,
   https://arxiv.org/abs/2204.13641. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shifted Quantum Oracles, Grover Amplification, and Shifted-State Circuits

This module formalizes the quantum Hilbert-space model from Section 2 (`sec:algorithm`, equations
`eq:shi_def` and `groove`) and the shifted-state circuit construction from Appendix B (`sec:shift`)
of Manzano–Musso–Leitao, *Real Quantum Amplitude Estimation* (`arXiv:2204.13641`).

## Main definitions

* `Papers.arxiv_2204_13641.stateReflection`: reflection `R_{|v⟩} = I - 2 |v⟩⟨v|` about the
  orthogonal complement of a unit vector `v` in a complex inner product space.
* `Papers.arxiv_2204_13641.groverOp`: the Grover operator
  `G = -A R_{|0⟩} A† R_{|φ⟩}` (eq. `groove`).
* `Papers.arxiv_2204_13641.ShiftedOracle`: a one-parameter family of unitary oracles `A_b` on a
  complex inner product space satisfying `A_b |0⟩ = (a + b)|φ⟩ + c_b|φ⊥⟩` for every valid shift
  `|a + b| ≤ 1` (eq. `eq:shi_def`).
* `Papers.arxiv_2204_13641.qubitShiftedOracle`: concrete non-degenerate `ShiftedOracle` on the
  single-qubit space `EuclideanSpace ℂ (Fin 2)` for any `a ∈ [-1, 1]`.
* `Papers.arxiv_2204_13641.shiftedStateCircuit`: the Appendix B (`sec:shift`) circuit
  `(H ⊗ I) (c̄ ⊗ R_y(θ)) (c ⊗ G) (H ⊗ I)` on `EuclideanSpace ℂ (Bool × ι)`.

## Main results

* `Papers.arxiv_2204_13641.groverOp_iterate_apply`: applying `G^k` to
  `sin θ |φ⟩ + cos θ |φ⊥⟩` produces `sin ((2k + 1) θ) |φ⟩ + cos ((2k + 1) θ) |φ⊥⟩`.
* `Papers.arxiv_2204_13641.ShiftedOracle.measureProb_grover_iterate`: for a `ShiftedOracle` on
  `EuclideanSpace ℂ ι` targeting basis state `|idx⟩`, measuring `G^k A_b |0⟩` returns `idx` with
  probability `sin²((2k + 1) arcsin(a + b))`.
* `Papers.arxiv_2204_13641.shiftedStateCircuit_apply_false_zero` and
  `Papers.arxiv_2204_13641.shiftedStateCircuit_apply_true_zero`: exact amplitudes
  `(a + cos θ) / 2` and `(-a + cos θ) / 2` produced by the Appendix B construction
  (`main.tex:1233`).
-/

public section

namespace Papers.arxiv_2204_13641

open Real
open scoped InnerProductSpace

/-! ### Reflections and Grover Amplitude Amplification (Section 2) -/

section Grover

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The quantum reflection operator `R_{|v⟩} = I - 2 |v⟩⟨v|` about the orthogonal complement of
the span of `v`, defined via Mathlib's `Submodule.reflection` (`main.tex:342-343`). -/
noncomputable def stateReflection (v : H) : H ≃ₗᵢ[ℂ] H :=
  Submodule.reflection (ℂ ∙ v)ᗮ

/-- Formula `R_{|v⟩}(x) = x - 2 ⟨v, x⟩ v` for a unit vector `v`. -/
theorem stateReflection_apply_of_norm_eq_one {v : H} (hv : ‖v‖ = 1) (x : H) :
    stateReflection v x = x - (2 * ⟪v, x⟫_ℂ) • v := by
  rw [stateReflection, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply, hv, RCLike.ofReal_one, one_pow, div_one,
    neg_sub, two_smul, ← add_smul, ← two_mul]

/-- The Grover operator `G = -A R_{|0⟩} A† R_{|φ⟩}` (`main.tex:337`, eq. `groove`). -/
noncomputable def groverOp (A : H ≃ₗᵢ[ℂ] H) (zeroState φ : H) : H ≃ₗᵢ[ℂ] H :=
  ((stateReflection φ).trans
    (A.symm.trans ((stateReflection zeroState).trans A))).trans (LinearIsometryEquiv.neg ℂ)

/-- Evaluation formula for `groverOp`:
`G x = -(A (R_{|0⟩} (A† (R_{|φ⟩} x))))`. -/
theorem groverOp_apply (A : H ≃ₗᵢ[ℂ] H) (zeroState φ x : H) :
    groverOp A zeroState φ x =
      -(A (stateReflection zeroState (A.symm (stateReflection φ x)))) := by
  rfl

/-- Geometric form of `groverOp`: `-A R_{|0⟩} A† R_{|φ⟩}` equals reflection across `ℂ ∙ (A |0⟩)`
composed with `R_{|φ⟩}`. -/
theorem groverOp_eq_reflection_comp (A : H ≃ₗᵢ[ℂ] H) (zeroState φ : H) (x : H) :
    groverOp A zeroState φ x =
      Submodule.reflection (ℂ ∙ A zeroState) (stateReflection φ x) := by
  rw [groverOp_apply, stateReflection, Submodule.reflection_orthogonal_apply, map_neg, neg_neg,
    Submodule.reflection_singleton_apply, Submodule.reflection_singleton_apply]
  have hinner : ⟪zeroState, A.symm (stateReflection φ x)⟫_ℂ =
      ⟪A zeroState, stateReflection φ x⟫_ℂ := by
    calc
      ⟪zeroState, A.symm (stateReflection φ x)⟫_ℂ
          = ⟪A zeroState, A (A.symm (stateReflection φ x))⟫_ℂ := (A.inner_map_map _ _).symm
      _ = ⟪A zeroState, stateReflection φ x⟫_ℂ := by rw [A.apply_symm_apply]
  rw [hinner, A.norm_map, map_sub, map_nsmul, map_smul, A.apply_symm_apply]

/-- Action of `groverOp` on a vector `sin α |φ⟩ + cos α |φ⊥⟩` in the invariant plane
`span{|φ⟩, |φ⊥⟩}`, rotating the angle by `+2θ`. -/
theorem groverOp_apply_angle (A : H ≃ₗᵢ[ℂ] H) (zeroState φ φPerp : H)
    (hφ : ‖φ‖ = 1) (hPerp : ‖φPerp‖ = 1) (horth : ⟪φ, φPerp⟫_ℂ = 0)
    (θ α : ℝ)
    (hψ : A zeroState = (sin θ : ℂ) • φ + (cos θ : ℂ) • φPerp) :
    groverOp A zeroState φ ((sin α : ℂ) • φ + (cos α : ℂ) • φPerp) =
      (sin (α + 2 * θ) : ℂ) • φ + (cos (α + 2 * θ) : ℂ) • φPerp := by
  have horth' : ⟪φPerp, φ⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
  have hφ_in : ⟪φ, φ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hφ]; norm_num
  have hPerp_in : ⟪φPerp, φPerp⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hPerp]; norm_num
  have hψ_norm : ‖A zeroState‖ = 1 := by
    have hsq : ‖(sin θ : ℂ) • φ + (cos θ : ℂ) • φPerp‖ ^ 2 = 1 := by
      rw [← Complex.ofReal_inj]
      have h1 : ⟪(sin θ : ℂ) • φ + (cos θ : ℂ) • φPerp,
          (sin θ : ℂ) • φ + (cos θ : ℂ) • φPerp⟫_ℂ =
          (‖(sin θ : ℂ) • φ + (cos θ : ℂ) • φPerp‖ ^ 2 : ℝ) := by
        simp [Complex.ofReal_pow]
      rw [← h1]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, horth, horth', hφ_in, hPerp_in, mul_zero, mul_one, add_zero, zero_add]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
        ← sq, ← sq, sin_sq_add_cos_sq, Complex.ofReal_one]
    rw [hψ]
    nlinarith [norm_nonneg ((sin θ : ℂ) • φ + (cos θ : ℂ) • φPerp)]
  have hRφ : stateReflection φ ((sin α : ℂ) • φ + (cos α : ℂ) • φPerp) =
      (-(sin α : ℂ)) • φ + (cos α : ℂ) • φPerp := by
    rw [stateReflection_apply_of_norm_eq_one hφ]
    have hin : ⟪φ, (sin α : ℂ) • φ + (cos α : ℂ) • φPerp⟫_ℂ = (sin α : ℂ) := by
      simp [inner_add_right, inner_smul_right, hφ, horth]
    rw [hin, sub_eq_add_neg, ← neg_smul]
    calc
      (sin α : ℂ) • φ + (cos α : ℂ) • φPerp + (-(2 * (sin α : ℂ))) • φ
          = ((sin α : ℂ) + -(2 * (sin α : ℂ))) • φ + (cos α : ℂ) • φPerp := by
            rw [add_smul]; abel
      _ = (-(sin α : ℂ)) • φ + (cos α : ℂ) • φPerp := by
            congr 2; ring
  rw [groverOp_eq_reflection_comp, hRφ, Submodule.reflection_singleton_apply, hψ_norm,
    RCLike.ofReal_one, one_pow, div_one]
  have hin2 : ⟪A zeroState, (-(sin α : ℂ)) • φ + (cos α : ℂ) • φPerp⟫_ℂ =
      (cos (θ + α) : ℂ) := by
    rw [hψ]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, horth, horth', hφ_in, hPerp_in, mul_zero, mul_one, add_zero, zero_add]
    rw [cos_add]
    push_cast
    ring
  rw [hin2, hψ, two_smul, ← add_smul, ← two_mul, smul_add, smul_smul, smul_smul, sub_eq_add_neg]
  have hsin_id :
      2 * (cos (θ + α) : ℂ) * (sin θ : ℂ) + (sin α : ℂ) = (sin (α + 2 * θ) : ℂ) := by
    have hr : 2 * cos (θ + α) * sin θ + sin α = sin (α + 2 * θ) := by
      have h1 : sin (α + 2 * θ) = sin (θ + α) * cos θ + cos (θ + α) * sin θ := by
        rw [show α + 2 * θ = (θ + α) + θ by ring, sin_add]
      have h2 := sin_sub (θ + α) θ
      rw [add_sub_cancel_left] at h2
      linarith
    exact_mod_cast hr
  have hcos_id :
      2 * (cos (θ + α) : ℂ) * (cos θ : ℂ) - (cos α : ℂ) = (cos (α + 2 * θ) : ℂ) := by
    have hr : 2 * cos (θ + α) * cos θ - cos α = cos (α + 2 * θ) := by
      have h1 : cos (α + 2 * θ) = cos (θ + α) * cos θ - sin (θ + α) * sin θ := by
        rw [show α + 2 * θ = (θ + α) + θ by ring, cos_add]
      have h2 := cos_sub (θ + α) θ
      rw [add_sub_cancel_left] at h2
      linarith
    exact_mod_cast hr
  calc
    (2 * (cos (θ + α) : ℂ) * (sin θ : ℂ)) • φ +
        (2 * (cos (θ + α) : ℂ) * (cos θ : ℂ)) • φPerp +
        -((-(sin α : ℂ)) • φ + (cos α : ℂ) • φPerp)
        = (2 * (cos (θ + α) : ℂ) * (sin θ : ℂ) + (sin α : ℂ)) • φ +
            (2 * (cos (θ + α) : ℂ) * (cos θ : ℂ) - (cos α : ℂ)) • φPerp := by
          rw [neg_add, ← neg_smul, neg_neg, ← neg_smul, add_smul, sub_eq_add_neg, add_smul]
          abel
    _ = (sin (α + 2 * θ) : ℂ) • φ + (cos (α + 2 * θ) : ℂ) • φPerp := by
          rw [hsin_id, hcos_id]

/-- **Grover amplitude amplification (`main.tex:349-351`)**: applying `G^k` to
`A |0⟩ = sin θ |φ⟩ + cos θ |φ⊥⟩` yields
`sin ((2k + 1) θ) |φ⟩ + cos ((2k + 1) θ) |φ⊥⟩`. -/
theorem groverOp_iterate_apply (A : H ≃ₗᵢ[ℂ] H) (zeroState φ φPerp : H)
    (hφ : ‖φ‖ = 1) (hPerp : ‖φPerp‖ = 1) (horth : ⟪φ, φPerp⟫_ℂ = 0)
    (θ : ℝ) (hψ : A zeroState = (sin θ : ℂ) • φ + (cos θ : ℂ) • φPerp) (k : ℕ) :
    (groverOp A zeroState φ)^[k] (A zeroState) =
      (sin ((2 * k + 1 : ℝ) * θ) : ℂ) • φ + (cos ((2 * k + 1 : ℝ) * θ) : ℂ) • φPerp := by
  induction k with
  | zero =>
    simp [hψ]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih,
      groverOp_apply_angle A zeroState φ φPerp hφ hPerp horth θ ((2 * k + 1 : ℝ) * θ) hψ]
    have hangle : (2 * (k : ℝ) + 1) * θ + 2 * θ = (2 * ((k + 1 : ℕ) : ℝ) + 1) * θ := by
      push_cast; ring
    rw [hangle]

/-- The inner product `⟨φ, G^k A |0⟩⟩` equals `sin ((2k + 1) θ)`. -/
theorem inner_groverOp_iterate (A : H ≃ₗᵢ[ℂ] H) (zeroState φ φPerp : H)
    (hφ : ‖φ‖ = 1) (hPerp : ‖φPerp‖ = 1) (horth : ⟪φ, φPerp⟫_ℂ = 0)
    (θ : ℝ) (hψ : A zeroState = (sin θ : ℂ) • φ + (cos θ : ℂ) • φPerp) (k : ℕ) :
    ⟪φ, (groverOp A zeroState φ)^[k] (A zeroState)⟫_ℂ = (sin ((2 * k + 1 : ℝ) * θ) : ℂ) := by
  rw [groverOp_iterate_apply A zeroState φ φPerp hφ hPerp horth θ hψ k]
  simp [inner_add_right, inner_smul_right, hφ, horth]

/-- The Born-rule squared amplitude `‖⟨φ, G^k A |0⟩⟩‖²` equals `sin²((2k + 1) θ)`. -/
theorem norm_sq_inner_groverOp_iterate (A : H ≃ₗᵢ[ℂ] H) (zeroState φ φPerp : H)
    (hφ : ‖φ‖ = 1) (hPerp : ‖φPerp‖ = 1) (horth : ⟪φ, φPerp⟫_ℂ = 0)
    (θ : ℝ) (hψ : A zeroState = (sin θ : ℂ) • φ + (cos θ : ℂ) • φPerp) (k : ℕ) :
    ‖⟪φ, (groverOp A zeroState φ)^[k] (A zeroState)⟫_ℂ‖ ^ 2 =
      sin ((2 * k + 1 : ℝ) * θ) ^ 2 := by
  rw [inner_groverOp_iterate A zeroState φ φPerp hφ hPerp horth θ hψ k,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

end Grover

/-- **One-parameter family of shifted quantum oracles (`main.tex:178-182`, eq. `eq:shi_def`)**:
a family of unitary operators `oracle b` on a complex Hilbert space `H` with unit reference state
`zeroState` (`|0⟩`) and target direction `target` (`|φ⟩`) such that for every valid shift `b` with
`|a + b| ≤ 1`,
`oracle b |0⟩ = (a + b) |φ⟩ + √(1 - (a + b)²) |φ⊥_b⟩`
for a unit state `φPerp b` orthogonal to `target`. -/
structure ShiftedOracle (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (a : ℝ) where
  /-- Initial reference state `|0⟩`. -/
  zeroState : H
  /-- Target state direction `|φ⟩`. -/
  target : H
  /-- `|0⟩` has unit norm. -/
  norm_zeroState : ‖zeroState‖ = 1
  /-- `|φ⟩` has unit norm. -/
  norm_target : ‖target‖ = 1
  /-- Unitary oracle `A_b` for each shift `b : ℝ`. -/
  oracle : ℝ → H ≃ₗᵢ[ℂ] H
  /-- Orthogonal complement direction `|φ⊥_b⟩` for each shift `b : ℝ`. -/
  targetPerp : ℝ → H
  /-- `|φ⊥_b⟩` has unit norm whenever `|a + b| ≤ 1`. -/
  norm_targetPerp : ∀ b : ℝ, |a + b| ≤ 1 → ‖targetPerp b‖ = 1
  /-- `|φ⟩` and `|φ⊥_b⟩` are orthogonal whenever `|a + b| ≤ 1`. -/
  inner_target_targetPerp : ∀ b : ℝ, |a + b| ≤ 1 → ⟪target, targetPerp b⟫_ℂ = 0
  /-- Action of `A_b` on `|0⟩` for valid shifts `|a + b| ≤ 1` (`eq:shi_def`). -/
  oracle_zeroState : ∀ b : ℝ, |a + b| ≤ 1 →
    oracle b zeroState =
      ((a + b : ℝ) : ℂ) • target + (Real.sqrt (1 - (a + b) ^ 2) : ℂ) • targetPerp b

namespace ShiftedOracle

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {a : ℝ} (O : ShiftedOracle H a)

/-- Angle representation `A_b |0⟩ = sin(θ_{a+b}) |φ⟩ + cos(θ_{a+b}) |φ⊥_b⟩` (`main.tex:210`). -/
theorem oracle_zeroState_angle {b : ℝ} (hb : |a + b| ≤ 1) :
    O.oracle b O.zeroState =
      (sin (arcsin (a + b)) : ℂ) • O.target + (cos (arcsin (a + b)) : ℂ) • O.targetPerp b := by
  have hle : -1 ≤ a + b ∧ a + b ≤ 1 := abs_le.mp hb
  rw [O.oracle_zeroState b hb, sin_arcsin hle.1 hle.2, cos_arcsin]

/-- The Grover-amplified state `G_b^k A_b |0⟩` for shift `b` and `k` Grover iterations. -/
noncomputable def amplifiedState (b : ℝ) (k : ℕ) : H :=
  (groverOp (O.oracle b) O.zeroState O.target)^[k] (O.oracle b O.zeroState)

/-- The amplified state always has unit norm, for any shift `b` and exponent `k`. -/
theorem norm_amplifiedState (b : ℝ) (k : ℕ) : ‖O.amplifiedState b k‖ = 1 := by
  unfold amplifiedState
  induction k with
  | zero =>
    simp [O.norm_zeroState]
  | succ k ih =>
    rw [Function.iterate_succ_apply', LinearIsometryEquiv.norm_map, ih]

/-- Born-rule probability `‖⟨φ, G_b^k A_b |0⟩⟩‖²` of measuring `|φ⟩` after `k` Grover steps. -/
noncomputable def successProb (b : ℝ) (k : ℕ) : ℝ :=
  ‖⟪O.target, O.amplifiedState b k⟫_ℂ‖ ^ 2

/-- `successProb` always lies in `[0, 1]` by Cauchy–Schwarz. -/
theorem successProb_mem_Icc (b : ℝ) (k : ℕ) : O.successProb b k ∈ Set.Icc (0 : ℝ) 1 := by
  unfold successProb
  refine ⟨sq_nonneg _, ?_⟩
  have hcs := norm_inner_le_norm (𝕜 := ℂ) O.target (O.amplifiedState b k)
  rw [O.norm_target, O.norm_amplifiedState, mul_one] at hcs
  have hnn : 0 ≤ ‖⟪O.target, O.amplifiedState b k⟫_ℂ‖ := norm_nonneg _
  nlinarith

/-- For any valid shift `|a + b| ≤ 1`, the Grover-amplified Born probability equals
`sin²((2k + 1) arcsin(a + b))` (`main.tex:361`). -/
theorem successProb_eq {b : ℝ} (hb : |a + b| ≤ 1) (k : ℕ) :
    O.successProb b k = sin ((2 * k + 1 : ℝ) * arcsin (a + b)) ^ 2 := by
  exact norm_sq_inner_groverOp_iterate (O.oracle b) O.zeroState O.target (O.targetPerp b)
    O.norm_target (O.norm_targetPerp b hb) (O.inner_target_targetPerp b hb)
    (arcsin (a + b)) (O.oracle_zeroState_angle hb) k

/-- Unamplified (`k = 0`) Born probability equals `(a + b)²` whenever `|a + b| ≤ 1`. -/
theorem successProb_zero_eq {b : ℝ} (hb : |a + b| ≤ 1) :
    O.successProb b 0 = (a + b) ^ 2 := by
  rw [O.successProb_eq hb 0]
  have hle := abs_le.mp hb
  simp [sin_arcsin hle.1 hle.2]

end ShiftedOracle

/-! ### Bridge to `Cslib.Quantum.measureProb` and Concrete Single-Qubit Oracle -/

section ConcreteOracle

open Cslib.Quantum

/-- When the Hilbert space is `EuclideanSpace ℂ ι` and the target is a computational basis state
`ket idx`, `ShiftedOracle.successProb` coincides with `Cslib.Quantum.measureProb` of `{idx}`. -/
theorem ShiftedOracle.measureProb_amplifiedState_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ℝ} (O : ShiftedOracle (EuclideanSpace ℂ ι) a) (idx : ι)
    (htarget : O.target = ket idx) (b : ℝ) (k : ℕ) :
    measureProb (O.amplifiedState b k) {idx} = O.successProb b k := by
  simp only [measureProb, Finset.sum_singleton, ShiftedOracle.successProb, htarget]
  have hin : ⟪ket idx, O.amplifiedState b k⟫_ℂ = (O.amplifiedState b k).ofLp idx := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, ket_apply]
  rw [hin]

/-- Exact computational-basis measurement probability `sin²((2k + 1) arcsin(a + b))` for a
`ShiftedOracle` on `EuclideanSpace ℂ ι` targeting `ket idx`. -/
theorem ShiftedOracle.measureProb_grover_iterate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ℝ} (O : ShiftedOracle (EuclideanSpace ℂ ι) a) (idx : ι)
    (htarget : O.target = ket idx) {b : ℝ} (hb : |a + b| ≤ 1) (k : ℕ) :
    measureProb (O.amplifiedState b k) {idx} = sin ((2 * k + 1 : ℝ) * arcsin (a + b)) ^ 2 := by
  rw [O.measureProb_amplifiedState_eq idx htarget b k, O.successProb_eq hb k]

/-- A 2×2 real rotation matrix on `Fin 2` mapping `|0⟩` to `sin θ |0⟩ + cos θ |1⟩` and
`|1⟩` to `cos θ |0⟩ - sin θ |1⟩`, packaged as a unitary matrix. -/
noncomputable def planeRotationMatrix (θ : ℝ) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.of fun i j =>
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => (sin θ : ℂ)
      | ⟨0, _⟩, ⟨1, _⟩ => (cos θ : ℂ)
      | ⟨1, _⟩, ⟨0, _⟩ => (cos θ : ℂ)
      | ⟨1, _⟩, ⟨1, _⟩ => -(sin θ : ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.star_apply, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
        Complex.star_def, Complex.conj_ofReal, map_neg, Fin.isValue, ↓reduceIte,
        zero_ne_one, one_ne_zero]
    · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
        ← sq, ← sq, sin_sq_add_cos_sq, Complex.ofReal_one]
    · ring
    · ring
    · rw [neg_mul_neg, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
        ← sq, ← sq, cos_sq_add_sin_sq, Complex.ofReal_one]⟩

/-- Concrete non-degenerate `ShiftedOracle` on the single-qubit Hilbert space
`EuclideanSpace ℂ (Fin 2)` with `|0⟩ = ket 0`, `|φ⟩ = ket 0`, and `|φ⊥⟩ = ket 1`. -/
noncomputable def qubitShiftedOracle (a : ℝ) :
    ShiftedOracle (EuclideanSpace ℂ (Fin 2)) a where
  zeroState := ket (0 : Fin 2)
  target := ket (0 : Fin 2)
  norm_zeroState := norm_ket (0 : Fin 2)
  norm_target := norm_ket (0 : Fin 2)
  oracle := fun b =>
    unitaryEquiv (planeRotationMatrix (arcsin (a + b)))
  targetPerp := fun _ => ket (1 : Fin 2)
  norm_targetPerp := fun _ _ => norm_ket (1 : Fin 2)
  inner_target_targetPerp := fun _ _ => by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, ket_apply]
  oracle_zeroState := fun b hb => by
    have hle := abs_le.mp hb
    ext i
    fin_cases i
    · simp [unitaryEquiv_apply, Matrix.mulVec, dotProduct,
        planeRotationMatrix, ket_apply, sin_arcsin hle.1 hle.2]
    · simp [unitaryEquiv_apply, Matrix.mulVec, dotProduct,
        planeRotationMatrix, ket_apply, cos_arcsin]

/-- The target state of `qubitShiftedOracle a` is `ket 0`. -/
@[simp]
theorem qubitShiftedOracle_target (a : ℝ) : (qubitShiftedOracle a).target = ket (0 : Fin 2) := by
  rfl

end ConcreteOracle

/-! ### Appendix B: Constructing the Shifted States (`sec:shift`, `main.tex:1205-1235`) -/

section ShiftedStateCircuit

open Cslib.Quantum

/-- The 2×2 real `y`-rotation matrix `[[cos θ, -sin θ], [sin θ, cos θ]]` (`main.tex:1229`). -/
noncomputable def ryMatrix (θ : ℝ) : Matrix.unitaryGroup Bool ℂ :=
  ⟨Matrix.of fun y x =>
      match y, x with
      | false, false => (cos θ : ℂ)
      | false, true => -(sin θ : ℂ)
      | true, false => (sin θ : ℂ)
      | true, true => (cos θ : ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_bool]
    cases y <;> cases x <;>
      simp only [Matrix.star_apply, Matrix.of_apply, Complex.star_def, Complex.conj_ofReal,
        map_neg, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
    · have h : (sin θ : ℂ) * (sin θ : ℂ) + (cos θ : ℂ) * (cos θ : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
          ← sq, ← sq, sin_sq_add_cos_sq, Complex.ofReal_one]
      linear_combination h
    · ring
    · ring
    · have h : (cos θ : ℂ) * (cos θ : ℂ) + (sin θ : ℂ) * (sin θ : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
          ← sq, ← sq, cos_sq_add_sin_sq, Complex.ofReal_one]
      linear_combination h⟩

/-- Unitary `H ⊗ I` acting on `EuclideanSpace ℂ (Bool × ι)` via `Cslib.Quantum.Gate.hadamardMatrix`.
-/
noncomputable def auxHadamard {ι : Type*} [Fintype ι] [DecidableEq ι] :
    EuclideanSpace ℂ (Bool × ι) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × ι) :=
  unitaryEquiv
    ⟨Matrix.kronecker Gate.hadamardMatrix (1 : Matrix ι ι ℂ),
      Matrix.kronecker_mem_unitary Gate.hadamardMatrix_mem_unitaryGroup (one_mem _)⟩

/-- Unitary `c ⊗ G` applying `G` on the main register when the auxiliary qubit is `|1⟩` (`true`),
and the identity when the auxiliary qubit is `|0⟩` (`false`) (`main.tex:1225`). -/
noncomputable def ctrlUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix.unitaryGroup ι ℂ) :
    EuclideanSpace ℂ (Bool × ι) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × ι) :=
  unitaryEquiv
    ⟨Matrix.of fun y x =>
        if y.1 = x.1 then
          if x.1 then (G : Matrix ι ι ℂ) y.2 x.2
          else if y.2 = x.2 then 1 else 0
        else 0, by
      rw [Matrix.mem_unitaryGroup_iff]
      have hG : (G : Matrix ι ι ℂ) * star (G : Matrix ι ι ℂ) = 1 :=
        Matrix.mem_unitaryGroup_iff.mp G.2
      ext y x
      rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
      simp only [Matrix.star_apply, Matrix.of_apply, Prod.ext_iff]
      rw [Fintype.sum_bool]
      rcases y with ⟨yb, yi⟩
      rcases x with ⟨xb, xi⟩
      cases yb <;> cases xb
      · simp only [↓reduceIte, true_and]
        simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add]
        simp only [apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero]
        by_cases h : yi = xi <;> simp [h]
      · simp
      · simp
      · simp only [↓reduceIte, Bool.false_eq_true, true_and]
        have hEntry := congrFun (congrFun hG yi) xi
        rw [Matrix.mul_apply, Matrix.one_apply] at hEntry
        simpa [Matrix.star_apply] using hEntry⟩

/-- Unitary `c̄ ⊗ U` applying `U` on the main register when the auxiliary qubit is `|0⟩` (`false`),
and the identity when the auxiliary qubit is `|1⟩` (`true`) (`main.tex:1229`). -/
noncomputable def antiCtrlUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) :
    EuclideanSpace ℂ (Bool × ι) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × ι) :=
  unitaryEquiv
    ⟨Matrix.of fun y x =>
        if y.1 = x.1 then
          if !x.1 then (U : Matrix ι ι ℂ) y.2 x.2
          else if y.2 = x.2 then 1 else 0
        else 0, by
      rw [Matrix.mem_unitaryGroup_iff]
      let uMat : Matrix ι ι ℂ := U
      have hU : uMat * star uMat = 1 :=
        Matrix.mem_unitaryGroup_iff.mp U.2
      ext y x
      rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
      simp only [Matrix.star_apply, Matrix.of_apply, Prod.ext_iff]
      rw [Fintype.sum_bool]
      rcases y with ⟨yb, yi⟩
      rcases x with ⟨xb, xi⟩
      cases yb <;> cases xb
      · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, zero_mul,
          Finset.sum_const_zero, zero_add, true_and]
        have hEntry := congrFun (congrFun hU yi) xi
        rw [Matrix.mul_apply, Matrix.one_apply] at hEntry
        simpa [Matrix.star_apply, uMat] using hEntry
      · simp
      · simp
      · simp only [Bool.not_true, Bool.true_eq_false, ↓reduceIte, zero_mul,
          Finset.sum_const_zero, add_zero, true_and]
        simp only [apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero]
        by_cases h : yi = xi <;> simp [h]⟩

/-- The Appendix B shifted-state circuit
`A_θ = (H ⊗ I) ∘ (c̄ ⊗ R) ∘ (c ⊗ G) ∘ (H ⊗ I)` on `EuclideanSpace ℂ (Bool × ι)`
(`main.tex:1216-1234`). Here `G` is the target oracle on `ι` and `R` is the shift unitary
(e.g. `ryMatrix θ` on a single-qubit main register, or `R_y(θ) ⊗ I` on a multi-qubit register)
satisfying `⟨z₀| R |z₀⟩ = cos θ`. -/
noncomputable def shiftedStateCircuit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G R : Matrix.unitaryGroup ι ℂ) :
    EuclideanSpace ℂ (Bool × ι) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × ι) :=
  ((auxHadamard.trans (ctrlUnitary G)).trans (antiCtrlUnitary R)).trans auxHadamard

/-- Coordinate action of `auxHadamard = H ⊗ I` on any state `ψ`. -/
private theorem auxHadamard_apply_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ (Bool × ι)) (b : Bool) (j : ι) :
    (auxHadamard ψ).ofLp (b, j) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (ψ.ofLp (false, j) + (if b then -1 else 1) * ψ.ofLp (true, j)) := by
  simp only [auxHadamard, unitaryEquiv_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Fintype.sum_bool]
  change (∑ x : ι, (Gate.hadamardMatrix b true * (1 : Matrix ι ι ℂ) j x) * ψ.ofLp (true, x)) +
      (∑ x : ι, (Gate.hadamardMatrix b false * (1 : Matrix ι ι ℂ) j x) * ψ.ofLp (false, x)) = _
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Gate.hadamardMatrix]
  cases b <;> simp <;> ring

/-- Step 1 of Appendix B (`main.tex:1221`):
`(H ⊗ I) |0, z₀⟩ = (1/√2)(|0, z₀⟩ + |1, z₀⟩)`. -/
theorem auxHadamard_ket_false {ι : Type*} [Fintype ι] [DecidableEq ι] (z₀ : ι) :
    auxHadamard (ket (false, z₀)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (false, z₀) + ket (true, z₀)) := by
  ext ⟨b, j⟩
  rw [auxHadamard_apply_coord]
  cases b <;> by_cases hj : j = z₀ <;> simp [ket_apply, hj]

/-- Exact coordinate formula for the Appendix B shifted-state circuit applied to `|0, z₀⟩`:
on `(false, j)` it yields `(G_{j,z₀} + R_{j,z₀}) / 2`, and on `(true, j)` it yields
`(R_{j,z₀} - G_{j,z₀}) / 2` (`main.tex:1233`). -/
theorem shiftedStateCircuit_ket_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G R : Matrix.unitaryGroup ι ℂ) (z₀ : ι) (b : Bool) (j : ι) :
    (shiftedStateCircuit G R (ket (false, z₀))).ofLp (b, j) =
      if b then ((R : Matrix ι ι ℂ) j z₀ - (G : Matrix ι ι ℂ) j z₀) / 2
      else ((G : Matrix ι ι ℂ) j z₀ + (R : Matrix ι ι ℂ) j z₀) / 2 := by
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hstep1 : auxHadamard (ket (false, z₀)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (false, z₀) + ket (true, z₀)) :=
    auxHadamard_ket_false z₀
  have hstep2 (p : Bool × ι) :
      (ctrlUnitary G (auxHadamard (ket (false, z₀)))).ofLp p =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          if p.1 then (G : Matrix ι ι ℂ) p.2 z₀ else if p.2 = z₀ then 1 else 0 := by
    rw [hstep1, map_smul, map_add]
    rcases p with ⟨pb, pj⟩
    simp only [ctrlUnitary, unitaryEquiv_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fintype.sum_bool, Matrix.of_apply, ket_apply, WithLp.ofLp_smul, WithLp.ofLp_add,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul, Prod.mk.injEq]
    cases pb
    · simp
    · simp
  have hstep3 (p : Bool × ι) :
      (antiCtrlUnitary R (ctrlUnitary G (auxHadamard (ket (false, z₀))))).ofLp p =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          if p.1 then (G : Matrix ι ι ℂ) p.2 z₀ else (R : Matrix ι ι ℂ) p.2 z₀ := by
    rcases p with ⟨pb, pj⟩
    simp only [antiCtrlUnitary, unitaryEquiv_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fintype.sum_bool, Matrix.of_apply, hstep2]
    cases pb
    · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, zero_mul,
        Finset.sum_const_zero, zero_add, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ]
      ring
    · simp
  change (auxHadamard (antiCtrlUnitary R (ctrlUnitary G (auxHadamard (ket (false, z₀)))))).ofLp
      (b, j) = _
  rw [auxHadamard_apply_coord, hstep3 (false, j), hstep3 (true, j)]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    calc
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (R : Matrix ι ι ℂ) j z₀ +
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (G : Matrix ι ι ℂ) j z₀)
          = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              ((G : Matrix ι ι ℂ) j z₀ + (R : Matrix ι ι ℂ) j z₀) := by ring
      _ = ((G : Matrix ι ι ℂ) j z₀ + (R : Matrix ι ι ℂ) j z₀) / 2 := by rw [h2]; ring
  · simp only [↓reduceIte]
    calc
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (R : Matrix ι ι ℂ) j z₀ +
          -1 * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (G : Matrix ι ι ℂ) j z₀))
          = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              ((R : Matrix ι ι ℂ) j z₀ - (G : Matrix ι ι ℂ) j z₀) := by ring
      _ = ((R : Matrix ι ι ℂ) j z₀ - (G : Matrix ι ι ℂ) j z₀) / 2 := by rw [h2]; ring

/-- **Appendix B (`main.tex:1216,1233`) shifted-sum amplitude**: when `G |z₀⟩` has amplitude `a` on
`|z₀⟩` and `R |z₀⟩` has amplitude `cos θ` on `|z₀⟩`, the circuit `shiftedStateCircuit G R` prepares
amplitude `(a + cos θ) / 2` on `|0, z₀⟩`. -/
theorem shiftedStateCircuit_apply_false_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G R : Matrix.unitaryGroup ι ℂ) (z₀ : ι) (a θ : ℝ)
    (hG : (G : Matrix ι ι ℂ) z₀ z₀ = (a : ℂ))
    (hR : (R : Matrix ι ι ℂ) z₀ z₀ = (cos θ : ℂ)) :
    (shiftedStateCircuit G R (ket (false, z₀))).ofLp (false, z₀) =
      (((a + cos θ) / 2 : ℝ) : ℂ) := by
  rw [shiftedStateCircuit_ket_apply, hG, hR]
  simp only [Bool.false_eq_true, ↓reduceIte]
  push_cast
  rfl

/-- **Appendix B (`main.tex:1233`) shifted-difference amplitude**: under the same hypotheses,
`shiftedStateCircuit G R` simultaneously prepares amplitude `(-a + cos θ) / 2` on `|1, z₀⟩`. -/
theorem shiftedStateCircuit_apply_true_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G R : Matrix.unitaryGroup ι ℂ) (z₀ : ι) (a θ : ℝ)
    (hG : (G : Matrix ι ι ℂ) z₀ z₀ = (a : ℂ))
    (hR : (R : Matrix ι ι ℂ) z₀ z₀ = (cos θ : ℂ)) :
    (shiftedStateCircuit G R (ket (false, z₀))).ofLp (true, z₀) =
      (((-a + cos θ) / 2 : ℝ) : ℂ) := by
  rw [shiftedStateCircuit_ket_apply, hG, hR]
  simp only [↓reduceIte]
  push_cast
  ring

/-- Instantiating Appendix B on a single-qubit main register with `R = ryMatrix θ` gives
`measureProb` `((a + cos θ) / 2)²` on `|0, 0⟩` and `((-a + cos θ) / 2)²` on `|1, 0⟩`. -/
theorem shiftedStateCircuit_ry_measureProb (G : Matrix.unitaryGroup Bool ℂ) (a θ : ℝ)
    (hG : (G : Matrix Bool Bool ℂ) false false = (a : ℂ)) :
    measureProb (shiftedStateCircuit G (ryMatrix θ) (ket (false, false))) {(false, false)} =
        ((a + cos θ) / 2) ^ 2 ∧
      measureProb (shiftedStateCircuit G (ryMatrix θ) (ket (false, false))) {(true, false)} =
        ((-a + cos θ) / 2) ^ 2 := by
  have hR : (ryMatrix θ : Matrix Bool Bool ℂ) false false = (cos θ : ℂ) := rfl
  constructor
  · simp only [measureProb, Finset.sum_singleton,
      shiftedStateCircuit_apply_false_zero G (ryMatrix θ) false a θ hG hR,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · simp only [measureProb, Finset.sum_singleton,
      shiftedStateCircuit_apply_true_zero G (ryMatrix θ) false a θ hG hR,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]

end ShiftedStateCircuit

end Papers.arxiv_2204_13641
