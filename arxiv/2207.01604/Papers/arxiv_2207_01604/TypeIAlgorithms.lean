module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyong-Hao Chen, "Lower bounds for adiabatic
   quantum algorithms by quantum speed limits", arXiv:2207.01604,
   https://arxiv.org/abs/2207.01604, DOI: https://doi.org/10.1103/physrevresearch.5.033175.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Balanced
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2207_01604.QuantumSpeedLimit

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Type-I Projector Hamiltonians, Adiabatic Deutsch-Jozsa, and Adiabatic Bernstein-Vazirani

This file formalizes the Type-I orthogonal-projection final Hamiltonians and their keystone
algorithm applications from Jyong-Hao Chen, *Lower bounds for adiabatic quantum algorithms by
quantum speed limits* (`arXiv:2207.01604`):

- Coordinate evaluation helper `ofLp_sum` and uniform superposition initial state `|+⟩^{⊗ n}`
  (`eq: initial state with uniform superposition`).
- Type-I projector Hamiltonian `H₁ = I - Π` (`Final Hamiltonian of Type I`).
- Adiabatic Deutsch-Jozsa algorithm (`main.tex:388-499`):
  - Counterexample to the literal unnormalized formula (`1 / √N`) in
    `eq: final state adiabatic DJ Das` (`main.tex:394-399`) for balanced Boolean functions.
  - Sharp repaired Das et al. (2002) state (`1 / √(N - 1)`), proving
    `eq: C function DJ Das asymptotic` and `1 / δV_n = Θ(√N)`.
  - Wei–Ying (2006) symmetric state (`eq: final state adiabatic DJ WY`), proving
    `eq: C function DJ WY asymptotic` (`|⟨Φ₁ | Φ₀⟩|² = 1 / 2`) and `1 / δV_n = 2 = Θ(1)`.
- Adiabatic Bernstein-Vazirani algorithm (Supplemental Material Section S3, `main.tex:1028-1126`),
  proving `eq: first moment BV` (`⟨Φ₀ | H₁ | Φ₀⟩ = 1 / 2`) and `1 / δV_n = 2 = Θ(1)`.
-/

public section

namespace Papers.arxiv_2207_01604

open scoped InnerProductSpace
open Cslib.Quantum Cslib.BitString Filter Asymptotics Finset

/-- Canonical `n`-qubit Hilbert space `ℂ^{2^n}` indexed by `n`-bit strings. -/
abbrev QubitSpace (n : ℕ) := EuclideanSpace ℂ (Fin n → Bool)

/-- Coordinate evaluation of a finite sum in `EuclideanSpace ℂ ι`. -/
theorem ofLp_sum {ι α : Type*} (s : Finset α) (f : α → EuclideanSpace ℂ ι) (z : ι) :
    (∑ x ∈ s, f x).ofLp z = ∑ x ∈ s, (f x).ofLp z := by
  simp [Finset.sum_apply]

section TypeIGeneral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Type-I final Hamiltonian `H₁ = I - P` associated with an orthogonal projection `P`
(`Final Hamiltonian of Type I`, `main.tex:376-379`). -/
noncomputable def typeIHamiltonian (P : E →L[ℂ] E) : E →L[ℂ] E :=
  1 - P

/-- Characterization of `typeIHamiltonian P`. -/
theorem typeIHamiltonian_eq (P : E →L[ℂ] E) : typeIHamiltonian P = 1 - P := by
  rfl

/-- Rank-one operator `|φ⟩⟨φ|` on a complex inner product space. -/
noncomputable def rankOneProjector (φ : E) : E →L[ℂ] E :=
  InnerProductSpace.rankOne ℂ φ φ

/-- Action of `rankOneProjector φ` on a vector `ψ`: `|φ⟩⟨φ| ψ = ⟨φ, ψ⟩ • φ`. -/
theorem rankOneProjector_apply (φ ψ : E) :
    rankOneProjector φ ψ = ⟪φ, ψ⟫_ℂ • φ :=
  InnerProductSpace.rankOne_apply φ φ ψ

/-- `rankOneProjector φ` is self-adjoint for every vector `φ`. -/
theorem isSelfAdjoint_rankOneProjector [CompleteSpace E] (φ : E) :
    IsSelfAdjoint (rankOneProjector φ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [rankOneProjector_apply, rankOneProjector_apply, inner_smul_left, inner_smul_right,
    inner_conj_symm]
  ring

/-- For a unit vector `φ`, `rankOneProjector φ` is idempotent (`(|φ⟩⟨φ|)² = |φ⟩⟨φ|`). -/
theorem rankOneProjector_mul_self {φ : E} (hφ : ‖φ‖ = 1) :
    rankOneProjector φ * rankOneProjector φ = rankOneProjector φ :=
  InnerProductSpace.isIdempotentElem_rankOne_self hφ

/-- If `P` is self-adjoint, then `typeIHamiltonian P = I - P` is self-adjoint. -/
theorem isSelfAdjoint_typeIHamiltonian [CompleteSpace E] {P : E →L[ℂ] E} (hP : IsSelfAdjoint P) :
    IsSelfAdjoint (typeIHamiltonian P) := by
  unfold typeIHamiltonian
  have h1 : IsSelfAdjoint (1 : E →L[ℂ] E) := by simp [IsSelfAdjoint]
  exact h1.sub hP

/-- If `P` is idempotent (`P * P = P`), then `typeIHamiltonian P = I - P` is idempotent. -/
theorem typeIHamiltonian_mul_self {P : E →L[ℂ] E} (hP : P * P = P) :
    typeIHamiltonian P * typeIHamiltonian P = typeIHamiltonian P := by
  unfold typeIHamiltonian
  calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
    _ = 1 - P - P + P := by rw [hP]
    _ = 1 - P := by abel

/-- Any Type-I Hamiltonian from an idempotent projection satisfies the moments condition. -/
theorem typeIHamiltonian_satisfiesMomentsCondition {P : E →L[ℂ] E} (hP : P * P = P) (ψ₀ : E) :
    SatisfiesMomentsCondition (typeIHamiltonian P) ψ₀ :=
  satisfiesMomentsCondition_of_isIdempotent (typeIHamiltonian_mul_self hP) ψ₀

/-- Expectation value of `I - |φ⟩⟨φ|` on a unit state `ψ₀` equals `1 - |⟨φ, ψ₀⟩|²`. -/
theorem expectVal_typeIHamiltonian_rankOne {φ ψ₀ : E} (hψ₀ : ‖ψ₀‖ = 1) :
    expectVal (typeIHamiltonian (rankOneProjector φ)) ψ₀ = 1 - fidelity φ ψ₀ := by
  rw [expectVal_eq_re_inner, fidelity_eq_norm_sq, typeIHamiltonian_eq]
  simp only [sub_apply, one_apply_eq_self, rankOneProjector_apply,
    inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ₀, RCLike.ofReal_one,
    one_pow, Complex.sub_re, Complex.one_re]
  have h2 : (⟪φ, ψ₀⟫_ℂ * ⟪ψ₀, φ⟫_ℂ).re = ‖⟪φ, ψ₀⟫_ℂ‖ ^ 2 := by
    have hconj : ⟪ψ₀, φ⟫_ℂ = starRingEnd ℂ ⟪φ, ψ₀⟫_ℂ := by rw [inner_conj_symm]
    rw [hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [h2]

/-- Quantum uncertainty of `I - |φ⟩⟨φ|` on a unit state `ψ₀` equals
`√(|⟨φ, ψ₀⟩|² (1 - |⟨φ, ψ₀⟩|²))`. -/
theorem quantumUncertainty_typeIHamiltonian_rankOne {φ ψ₀ : E}
    (hφ : ‖φ‖ = 1) (hψ₀ : ‖ψ₀‖ = 1) :
    quantumUncertainty (typeIHamiltonian (rankOneProjector φ)) ψ₀ =
      Real.sqrt (fidelity φ ψ₀ * (1 - fidelity φ ψ₀)) := by
  have hmom := typeIHamiltonian_satisfiesMomentsCondition (rankOneProjector_mul_self hφ) ψ₀
  rw [quantumUncertainty_of_momentsCondition hmom, expectVal_typeIHamiltonian_rankOne hψ₀]
  congr 1
  ring

end TypeIGeneral

section UniformSuperposition

/-- Uniform superposition state `|+⟩^{⊗ n} = 2^{-n/2} ∑_{z ∈ {0,1}^n} |z⟩`
(`eq: initial state with uniform superposition`, `main.tex:352-356`). -/
noncomputable def uniformSuperposition (n : ℕ) : QubitSpace n :=
  ((Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ : ℂ) • ∑ z : Fin n → Bool, ket z

/-- Coordinate value of `uniformSuperposition n` at every computational basis string `z`. -/
theorem uniformSuperposition_ofLp (n : ℕ) (z : Fin n → Bool) :
    (uniformSuperposition n).ofLp z = ((Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ : ℂ) := by
  unfold uniformSuperposition
  rw [PiLp.smul_apply, ofLp_sum]
  simp only [ket_apply, smul_eq_mul, sum_ite_eq, mem_univ, ↓reduceIte, mul_one]

/-- The uniform superposition state `|+⟩^{⊗ n}` is a unit vector. -/
theorem norm_uniformSuperposition (n : ℕ) : ‖uniformSuperposition n‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have h2pos : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
  have hsum : ∑ z : Fin n → Bool, ‖(uniformSuperposition n).ofLp z‖ ^ 2 = 1 := by
    simp only [uniformSuperposition_ofLp, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt h2pos.le, sum_const,
      card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ h2pos.ne'
  rw [hsum, Real.sqrt_one]

/-- Single-qubit `|+⟩ = (|0⟩ + |1⟩) / √2` state (`main.tex:360`). -/
noncomputable def plusState : EuclideanSpace ℂ Bool :=
  ((Real.sqrt 2)⁻¹ : ℂ) • (ket false + ket true)

/-- Single-qubit `|-⟩ = (|0⟩ - |1⟩) / √2` state (`main.tex:360`). -/
noncomputable def minusState : EuclideanSpace ℂ Bool :=
  ((Real.sqrt 2)⁻¹ : ℂ) • (ket false - ket true)

/-- Coordinate value of `plusState`. -/
theorem plusState_ofLp (b : Bool) : plusState.ofLp b = ((Real.sqrt 2)⁻¹ : ℂ) := by
  cases b <;> simp [plusState, ket_apply]

/-- Coordinate value of `minusState`. -/
theorem minusState_ofLp (b : Bool) :
    minusState.ofLp b = (signVal b : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) := by
  cases b <;> simp [minusState, ket_apply, signVal_false, signVal_true]

/-- `|+⟩` has unit norm. -/
theorem norm_plusState : ‖plusState‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fintype.sum_bool, plusState_ofLp, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- `|-⟩` has unit norm. -/
theorem norm_minusState : ‖minusState‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fintype.sum_bool, minusState_ofLp, signVal_false, signVal_true, norm_mul,
    norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  norm_num

/-- `|+⟩` and `|-⟩` are orthogonal. -/
theorem inner_plusState_minusState : ⟪plusState, minusState⟫_ℂ = 0 := by
  simp only [PiLp.inner_apply, Fintype.sum_bool, plusState_ofLp, minusState_ofLp,
    signVal_false, signVal_true, Complex.ofReal_one, Complex.ofReal_neg, RCLike.inner_apply]
  ring

/-- Basis change identity `|b⟩ = (1 / √2) (|+⟩ + (-1)^b |-⟩)` (`main.tex:1112-1119`). -/
theorem ket_bool_eq_plus_minus (b : Bool) :
    ket b = ((Real.sqrt 2)⁻¹ : ℂ) • (plusState + (signVal b : ℂ) • minusState) := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    norm_cast
    exact Real.mul_self_sqrt (by norm_num)
  have hinv : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, hsq]
  ext c
  rw [ket_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.smul_apply, plusState_ofLp, minusState_ofLp]
  cases b <;> cases c <;>
    simp only [signVal_false, signVal_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      smul_eq_mul, Complex.ofReal_one, Complex.ofReal_neg]
  · calc (1 : ℂ) = (2 : ℂ)⁻¹ * 2 := by norm_num
      _ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * 2 := by rw [hinv]
      _ = _ := by ring
  · ring
  · ring
  · calc (1 : ℂ) = (2 : ℂ)⁻¹ * 2 := by norm_num
      _ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * 2 := by rw [hinv]
      _ = _ := by ring

/-- Overlap `|⟨+ | b⟩|² = 1 / 2` for every computational basis bit `b ∈ {0, 1}`
(`main.tex:1100-1107`). -/
theorem fidelity_plusState_ket (b : Bool) : fidelity plusState (ket b) = 1 / 2 := by
  rw [fidelity_eq_norm_sq]
  have hinner : ⟪plusState, ket b⟫_ℂ = ((Real.sqrt 2)⁻¹ : ℂ) := by
    cases b <;>
      simp [PiLp.inner_apply, plusState_ofLp, ket_apply, RCLike.inner_apply]
  rw [hinner, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

end UniformSuperposition

section AdiabaticDeutschJozsa

/-- Deutsch-Jozsa balance parameter `μ_f = 2^{-n} |∑_{z ∈ {0,1}^n} (-1)^{f(z)}|`
(`main.tex:401-407`). -/
noncomputable def djBalanceParam {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  ((2 ^ n : ℕ) : ℝ)⁻¹ * |∑ z : Fin n → Bool, signVal (f z)|

/-- For any constant Boolean function `f`, `μ_f = 1` (`main.tex:412`). -/
theorem djBalanceParam_const {n : ℕ} (c : Bool) :
    djBalanceParam (fun _ : Fin n → Bool => c) = 1 := by
  unfold djBalanceParam
  have hpos : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, abs_mul, abs_signVal, mul_one, abs_of_pos hpos]
  exact inv_mul_cancel₀ hpos.ne'

/-- For any balanced Boolean function `f`, `μ_f = 0` (`main.tex:412`). -/
theorem djBalanceParam_balanced {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : IsBalanced f) :
    djBalanceParam f = 0 := by
  unfold djBalanceParam
  rw [hf.sum_signVal_eq_zero, abs_zero, mul_zero]

/-- Literal unnormalized final state printed in `eq: final state adiabatic DJ Das`
(`main.tex:394-399`), using denominator `√N` instead of `√(N - 1)`. -/
noncomputable def dasRawFinalState {n : ℕ} (f : (Fin n → Bool) → Bool) : QubitSpace n :=
  ((djBalanceParam f : ℝ) : ℂ) • ket (fun _ : Fin n => false) +
    (((1 - djBalanceParam f) / Real.sqrt ((2 ^ n : ℕ) : ℝ) : ℝ) : ℂ) •
      ∑ z ∈ univ.erase (fun _ : Fin n => false), ket z

/-- Coordinate values of `dasRawFinalState f` for balanced `f`. -/
private lemma dasRawFinalState_ofLp_balanced {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsBalanced f) (z : Fin n → Bool) :
    (dasRawFinalState f).ofLp z =
      if z = (fun _ : Fin n => false) then 0 else ((Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ : ℂ) := by
  unfold dasRawFinalState
  rw [djBalanceParam_balanced hf, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, ofLp_sum]
  simp only [Complex.ofReal_zero, sub_zero, one_div, ket_apply, smul_eq_mul,
    sum_ite_eq, mem_erase, mem_univ, and_true]
  by_cases h : z = (fun _ : Fin n => false)
  · simp [h]
  · simp [h]

/-- Case-1 discrepancy witness (norm): for any balanced `f`, the literal state in
`eq: final state adiabatic DJ Das` (`main.tex:394-399`) has squared norm `1 - 2^{-n} ≠ 1`, so it
is not a unit vector. -/
theorem dasRawFinalState_norm_sq_balanced {n : ℕ}
    {f : (Fin n → Bool) → Bool} (hf : IsBalanced f) :
    ‖dasRawFinalState f‖ ^ 2 = 1 - ((2 ^ n : ℕ) : ℝ)⁻¹ ∧ ‖dasRawFinalState f‖ ^ 2 ≠ 1 := by
  have h2pos : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
  have hcard : #(univ.erase (fun _ : Fin n => false)) = 2 ^ n - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  have hsq : ‖dasRawFinalState f‖ ^ 2 = 1 - ((2 ^ n : ℕ) : ℝ)⁻¹ := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : ∑ z : Fin n → Bool, ‖(dasRawFinalState f).ofLp z‖ ^ 2 =
        ∑ _z ∈ univ.erase (fun _ : Fin n => false), ((2 ^ n : ℕ) : ℝ)⁻¹ := by
      rw [← sum_subset (erase_subset _ _)]
      · refine sum_congr rfl fun z hz => ?_
        have hne : z ≠ (fun _ : Fin n => false) := (mem_erase.mp hz).1
        rw [dasRawFinalState_ofLp_balanced hf z]
        simp only [hne, ↓reduceIte, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt h2pos.le]
      · intro z _ hz
        have heq : z = (fun _ : Fin n => false) := by
          by_contra hne
          exact hz (mem_erase.mpr ⟨hne, mem_univ z⟩)
        rw [dasRawFinalState_ofLp_balanced hf z]
        simp [heq]
    rw [h1, sum_const, hcard, nsmul_eq_mul]
    have hge1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [Nat.cast_sub hge1, Nat.cast_one]
    field_simp [h2pos.ne']
  refine ⟨hsq, ?_⟩
  rw [hsq]
  have hinv_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ)⁻¹ := inv_pos.mpr h2pos
  linarith

/-- Helper: `2 ≤ 2 ^ n` as a real inequality for `1 ≤ n`. -/
private lemma two_le_two_pow_real {n : ℕ} (hn : 1 ≤ n) : (2 : ℝ) ≤ (2 ^ n : ℕ) := by
  have h : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  exact_mod_cast h

/-- Case-1 discrepancy witness (overlap): for any `n ≥ 1` and balanced `f`, the literal state in
`eq: final state adiabatic DJ Das` (`main.tex:394-399`) gives overlap `(1 - 2^{-n})² ≠ 1 - 2^{-n}`,
contradicting `eq: C function DJ Das asymptotic` (`main.tex:431-445`). -/
theorem dasRawFinalState_overlap_sq_balanced {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → Bool) → Bool} (hf : IsBalanced f) :
    fidelity (dasRawFinalState f) (uniformSuperposition n) = (1 - ((2 ^ n : ℕ) : ℝ)⁻¹) ^ 2 ∧
      fidelity (dasRawFinalState f) (uniformSuperposition n) ≠ 1 - ((2 ^ n : ℕ) : ℝ)⁻¹ := by
  have h2pos : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
  have h2ge2 : (2 : ℝ) ≤ (2 ^ n : ℕ) := two_le_two_pow_real hn
  have hcard : #(univ.erase (fun _ : Fin n => false)) = 2 ^ n - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  have hinner : ⟪dasRawFinalState f, uniformSuperposition n⟫_ℂ =
      ((1 - ((2 ^ n : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [PiLp.inner_apply]
    have h1 : ∑ z : Fin n → Bool,
          ⟪(dasRawFinalState f).ofLp z, (uniformSuperposition n).ofLp z⟫_ℂ =
        ∑ _z ∈ univ.erase (fun _ : Fin n => false), ((((2 ^ n : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [← sum_subset (erase_subset _ _)]
      · refine sum_congr rfl fun z hz => ?_
        have hne : z ≠ (fun _ : Fin n => false) := (mem_erase.mp hz).1
        rw [dasRawFinalState_ofLp_balanced hf z]
        simp only [hne, ↓reduceIte, uniformSuperposition_ofLp, RCLike.inner_apply,
          map_inv₀, Complex.conj_ofReal]
        norm_cast
        rw [← mul_inv, Real.mul_self_sqrt h2pos.le]
      · intro z _ hz
        have heq : z = (fun _ : Fin n => false) := by
          by_contra hne
          exact hz (mem_erase.mpr ⟨hne, mem_univ z⟩)
        rw [dasRawFinalState_ofLp_balanced hf z]
        simp [heq]
    rw [h1, sum_const, hcard, nsmul_eq_mul]
    have hge1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    norm_cast
    rw [Nat.cast_sub hge1, Nat.cast_one]
    field_simp [h2pos.ne']
  have hfid : fidelity (dasRawFinalState f) (uniformSuperposition n) =
      (1 - ((2 ^ n : ℕ) : ℝ)⁻¹) ^ 2 := by
    rw [fidelity_eq_norm_sq, hinner, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine ⟨hfid, ?_⟩
  rw [hfid]
  have hinv_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ)⁻¹ := inv_pos.mpr h2pos
  have hinv_lt1 : ((2 ^ n : ℕ) : ℝ)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    exact Or.inr (by linarith)
  nlinarith

/-- Concrete `n = 1` counterexample for `eq: final state adiabatic DJ Das` (`main.tex:394-399`)
using the balanced coordinate projection `f(z) = z 0`. -/
theorem das_raw_state_counterexample :
    ∃ (f : (Fin 1 → Bool) → Bool), IsBalanced f ∧
      ‖dasRawFinalState f‖ ^ 2 ≠ 1 ∧
      fidelity (dasRawFinalState f) (uniformSuperposition 1) ≠ 1 - ((2 ^ 1 : ℕ) : ℝ)⁻¹ := by
  let f : (Fin 1 → Bool) → Bool := fun z => z 0
  have hf : IsBalanced f := by
    rw [isBalanced_iff]
    decide
  exact ⟨f, hf, (dasRawFinalState_norm_sq_balanced hf).2,
    (dasRawFinalState_overlap_sq_balanced le_rfl hf).2⟩

/-- Repaired normalized final state of Das et al. (2002) (`eq: final state adiabatic DJ Das`
with normalization `1 / √(N - 1)` matching `eq: C function DJ Das asymptotic`,
`main.tex:394-445`). -/
noncomputable def dasFinalState {n : ℕ} (f : (Fin n → Bool) → Bool) : QubitSpace n :=
  ((djBalanceParam f : ℝ) : ℂ) • ket (fun _ : Fin n => false) +
    (((1 - djBalanceParam f) / Real.sqrt (((2 ^ n : ℕ) : ℝ) - 1) : ℝ) : ℂ) •
      ∑ z ∈ univ.erase (fun _ : Fin n => false), ket z

/-- Coordinate values of `dasFinalState f`. -/
private lemma dasFinalState_ofLp {n : ℕ} (f : (Fin n → Bool) → Bool) (z : Fin n → Bool) :
    (dasFinalState f).ofLp z =
      if z = (fun _ : Fin n => false) then ((djBalanceParam f : ℝ) : ℂ)
      else (((1 - djBalanceParam f) / Real.sqrt (((2 ^ n : ℕ) : ℝ) - 1) : ℝ) : ℂ) := by
  unfold dasFinalState
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, ofLp_sum]
  simp only [ket_apply, smul_eq_mul, sum_ite_eq, mem_erase, mem_univ, and_true]
  by_cases h : z = (fun _ : Fin n => false)
  · simp [h]
  · simp [h]

/-- The repaired Das et al. final state is a unit vector for every constant or balanced Boolean
function with `n ≥ 1`. -/
theorem norm_dasFinalState {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → Bool) → Bool}
    (hf : (∃ c, f = fun _ => c) ∨ IsBalanced f) :
    ‖dasFinalState f‖ = 1 := by
  have h2ge2 : (2 : ℝ) ≤ (2 ^ n : ℕ) := two_le_two_pow_real hn
  have hsub_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) - 1 := by linarith
  have hcard : #(univ.erase (fun _ : Fin n => false)) = 2 ^ n - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  have hμ : djBalanceParam f = 1 ∨ djBalanceParam f = 0 := by
    rcases hf with ⟨c, rfl⟩ | hbal
    · exact Or.inl (djBalanceParam_const c)
    · exact Or.inr (djBalanceParam_balanced hbal)
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ z : Fin n → Bool, ‖(dasFinalState f).ofLp z‖ ^ 2 = 1 := by
    rw [← add_sum_erase _ _ (mem_univ (fun _ : Fin n => false))]
    have h0 : ‖(dasFinalState f).ofLp (fun _ : Fin n => false)‖ ^ 2 = (djBalanceParam f) ^ 2 := by
      rw [dasFinalState_ofLp]
      simp [Complex.norm_real, Real.norm_eq_abs]
    have hrest : ∑ z ∈ univ.erase (fun _ : Fin n => false), ‖(dasFinalState f).ofLp z‖ ^ 2 =
        (1 - djBalanceParam f) ^ 2 := by
      have hterm : ∀ z ∈ univ.erase (fun _ : Fin n => false),
          ‖(dasFinalState f).ofLp z‖ ^ 2 =
            (1 - djBalanceParam f) ^ 2 / (((2 ^ n : ℕ) : ℝ) - 1) := by
        intro z hz
        have hne : z ≠ (fun _ : Fin n => false) := (mem_erase.mp hz).1
        rw [dasFinalState_ofLp]
        simp only [hne, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
          Real.sq_sqrt hsub_pos.le]
      rw [sum_congr rfl hterm, sum_const, hcard, nsmul_eq_mul]
      have hge1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [Nat.cast_sub hge1, Nat.cast_one]
      field_simp [hsub_pos.ne']
    rw [h0, hrest]
    rcases hμ with h | h <;> rw [h] <;> norm_num
  rw [hsum, Real.sqrt_one]

/-- Exact overlap formula `eq: C function DJ Das asymptotic` (`main.tex:431-445`):
`|⟨Φ₁ | Φ₀⟩|² = (1 / N) (μ_f + (1 - μ_f) √(N - 1))²`. -/
theorem das_overlap_sq {n : ℕ} (hn : 1 ≤ n) (f : (Fin n → Bool) → Bool) :
    fidelity (dasFinalState f) (uniformSuperposition n) =
      ((2 ^ n : ℕ) : ℝ)⁻¹ *
        (djBalanceParam f +
          (1 - djBalanceParam f) * Real.sqrt (((2 ^ n : ℕ) : ℝ) - 1)) ^ 2 := by
  have h2pos : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
  have h2ge2 : (2 : ℝ) ≤ (2 ^ n : ℕ) := two_le_two_pow_real hn
  have hsub_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) - 1 := by linarith
  have hcard : #(univ.erase (fun _ : Fin n => false)) = 2 ^ n - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  have hinner : ⟪dasFinalState f, uniformSuperposition n⟫_ℂ =
      (((Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ *
        (djBalanceParam f +
          (1 - djBalanceParam f) * Real.sqrt (((2 ^ n : ℕ) : ℝ) - 1)) : ℝ) : ℂ) := by
    rw [PiLp.inner_apply, ← add_sum_erase _ _ (mem_univ (fun _ : Fin n => false))]
    have h0 : ⟪(dasFinalState f).ofLp (fun _ : Fin n => false),
        (uniformSuperposition n).ofLp (fun _ : Fin n => false)⟫_ℂ =
        (((Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ * djBalanceParam f : ℝ) : ℂ) := by
      rw [dasFinalState_ofLp]
      simp only [↓reduceIte, uniformSuperposition_ofLp, RCLike.inner_apply, Complex.conj_ofReal]
      norm_cast
    have hrest : ∑ z ∈ univ.erase (fun _ : Fin n => false),
          ⟪(dasFinalState f).ofLp z, (uniformSuperposition n).ofLp z⟫_ℂ =
        (((Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ *
          ((1 - djBalanceParam f) * Real.sqrt (((2 ^ n : ℕ) : ℝ) - 1)) : ℝ) : ℂ) := by
      have hterm : ∀ z ∈ univ.erase (fun _ : Fin n => false),
          ⟪(dasFinalState f).ofLp z, (uniformSuperposition n).ofLp z⟫_ℂ =
            (((Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ *
              ((1 - djBalanceParam f) / Real.sqrt (((2 ^ n : ℕ) : ℝ) - 1)) : ℝ) : ℂ) := by
        intro z hz
        have hne : z ≠ (fun _ : Fin n => false) := (mem_erase.mp hz).1
        rw [dasFinalState_ofLp]
        simp only [hne, ↓reduceIte, uniformSuperposition_ofLp, RCLike.inner_apply,
          Complex.conj_ofReal]
        norm_cast
      rw [sum_congr rfl hterm, sum_const, hcard, nsmul_eq_mul]
      have hge1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      norm_cast
      rw [Nat.cast_sub hge1, Nat.cast_one]
      have hsq : Real.sqrt (((2 ^ n : ℕ) : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hsub_pos).ne'
      have hmul : (((2 ^ n : ℕ) : ℝ) - 1) / Real.sqrt (((2 ^ n : ℕ) : ℝ) - 1) =
          Real.sqrt (((2 ^ n : ℕ) : ℝ) - 1) := by
        rw [div_eq_iff hsq, Real.mul_self_sqrt hsub_pos.le]
      calc (((2 ^ n : ℕ) : ℝ) - 1) * ((Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ *
            ((1 - djBalanceParam f) / Real.sqrt (((2 ^ n : ℕ) : ℝ) - 1)))
          = (Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ * ((1 - djBalanceParam f) *
              ((((2 ^ n : ℕ) : ℝ) - 1) / Real.sqrt (((2 ^ n : ℕ) : ℝ) - 1))) := by ring
        _ = _ := by rw [hmul]
    rw [h0, hrest]
    push_cast
    ring
  rw [fidelity_eq_norm_sq, hinner, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
    Real.sq_sqrt h2pos.le]

/-- For constant `f`, `|⟨Φ₁ | Φ₀⟩|² = 1 / N` (`main.tex:445`). -/
theorem das_overlap_sq_const {n : ℕ} (hn : 1 ≤ n) (c : Bool) :
    fidelity (dasFinalState (fun _ : Fin n → Bool => c)) (uniformSuperposition n) =
      ((2 ^ n : ℕ) : ℝ)⁻¹ := by
  rw [das_overlap_sq hn, djBalanceParam_const]
  ring

/-- For balanced `f`, `|⟨Φ₁ | Φ₀⟩|² = 1 - 1 / N` (`main.tex:445`). -/
theorem das_overlap_sq_balanced {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → Bool) → Bool}
    (hf : IsBalanced f) :
    fidelity (dasFinalState f) (uniformSuperposition n) = 1 - ((2 ^ n : ℕ) : ℝ)⁻¹ := by
  have h2pos : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
  have hsub_nonneg : (0 : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) - 1 := by
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    linarith [show (1 : ℝ) ≤ (2 ^ n : ℕ) by exact_mod_cast this]
  rw [das_overlap_sq hn, djBalanceParam_balanced hf, sub_zero, zero_add, one_mul,
    Real.sq_sqrt hsub_nonneg]
  field_simp [h2pos.ne']

/-- Quantum uncertainty of the Das et al. Deutsch-Jozsa final Hamiltonian equals `√(N - 1) / N`
for every constant or balanced Boolean function (`main.tex:446-450`). -/
theorem das_quantumUncertainty {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → Bool) → Bool}
    (hf : (∃ c, f = fun _ => c) ∨ IsBalanced f) :
    quantumUncertainty (typeIHamiltonian (rankOneProjector (dasFinalState f)))
        (uniformSuperposition n) =
      Real.sqrt (((2 ^ n : ℕ) : ℝ) - 1) / ((2 ^ n : ℕ) : ℝ) := by
  have h2pos : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
  have hsub_nonneg : (0 : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) - 1 := by
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    linarith [show (1 : ℝ) ≤ (2 ^ n : ℕ) by exact_mod_cast this]
  rw [quantumUncertainty_typeIHamiltonian_rankOne (norm_dasFinalState hn hf)
    (norm_uniformSuperposition n)]
  have hprod : fidelity (dasFinalState f) (uniformSuperposition n) *
      (1 - fidelity (dasFinalState f) (uniformSuperposition n)) =
      (((2 ^ n : ℕ) : ℝ) - 1) / ((2 ^ n : ℕ) : ℝ) ^ 2 := by
    rcases hf with ⟨c, rfl⟩ | hbal
    · rw [das_overlap_sq_const hn c]; field_simp [h2pos.ne']
    · rw [das_overlap_sq_balanced hn hbal]; field_simp [h2pos.ne']; ring
  rw [hprod, Real.sqrt_div hsub_nonneg, Real.sqrt_sq h2pos.le]

/-- Non-asymptotic `Θ(√N)` bounds for Das et al. adiabatic Deutsch-Jozsa (`main.tex:446-450`). -/
theorem das_inv_quantumUncertainty_bounds {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → Bool) → Bool}
    (hf : (∃ c, f = fun _ => c) ∨ IsBalanced f) :
    Real.sqrt ((2 ^ n : ℕ) : ℝ) ≤
        (quantumUncertainty (typeIHamiltonian (rankOneProjector (dasFinalState f)))
          (uniformSuperposition n))⁻¹ ∧
      (quantumUncertainty (typeIHamiltonian (rankOneProjector (dasFinalState f)))
          (uniformSuperposition n))⁻¹ ≤
        Real.sqrt 2 * Real.sqrt ((2 ^ n : ℕ) : ℝ) := by
  have h2ge2 : (2 : ℝ) ≤ (2 ^ n : ℕ) := two_le_two_pow_real hn
  have h2pos : (0 : ℝ) < (2 ^ n : ℕ) := by linarith
  have hsub_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) - 1 := by linarith
  rw [das_quantumUncertainty hn hf, inv_div]
  constructor
  · rw [le_div_iff₀ (Real.sqrt_pos.mpr hsub_pos)]
    calc Real.sqrt ((2 ^ n : ℕ) : ℝ) * Real.sqrt (((2 ^ n : ℕ) : ℝ) - 1)
        ≤ Real.sqrt ((2 ^ n : ℕ) : ℝ) * Real.sqrt ((2 ^ n : ℕ) : ℝ) := by
          gcongr; linarith
      _ = ((2 ^ n : ℕ) : ℝ) := Real.mul_self_sqrt h2pos.le
  · rw [div_le_iff₀ (Real.sqrt_pos.mpr hsub_pos)]
    have hhalf : ((2 ^ n : ℕ) : ℝ) / 2 ≤ ((2 ^ n : ℕ) : ℝ) - 1 := by linarith
    calc ((2 ^ n : ℕ) : ℝ)
        = Real.sqrt ((2 ^ n : ℕ) : ℝ) * Real.sqrt ((2 ^ n : ℕ) : ℝ) :=
          (Real.mul_self_sqrt h2pos.le).symm
      _ = Real.sqrt ((2 ^ n : ℕ) : ℝ) * Real.sqrt (2 * (((2 ^ n : ℕ) : ℝ) / 2)) := by
          ring_nf
      _ = Real.sqrt 2 * Real.sqrt ((2 ^ n : ℕ) : ℝ) *
            Real.sqrt (((2 ^ n : ℕ) : ℝ) / 2) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring
      _ ≤ Real.sqrt 2 * Real.sqrt ((2 ^ n : ℕ) : ℝ) *
            Real.sqrt (((2 ^ n : ℕ) : ℝ) - 1) := by
          gcongr

/-- Asymptotic scaling `1 / δV_n = Θ(√(2^n))` for any family of constant or balanced Deutsch-Jozsa
instances in the Das et al. algorithm (`main.tex:448`). -/
theorem das_inv_quantumUncertainty_isTheta
    (f : ∀ n, (Fin n → Bool) → Bool)
    (hf : ∀ n, 1 ≤ n → (∃ c, f n = fun _ => c) ∨ IsBalanced (f n)) :
    (fun n => (quantumUncertainty (typeIHamiltonian (rankOneProjector (dasFinalState (f n))))
        (uniformSuperposition n))⁻¹) =Θ[atTop]
      (fun n => Real.sqrt ((2 ^ n : ℕ) : ℝ)) := by
  refine ⟨?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨Real.sqrt 2, eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
    have hb := das_inv_quantumUncertainty_bounds hn (hf n hn)
    have hsq_pos : 0 < Real.sqrt ((2 ^ n : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_trans hsq_pos.le hb.1),
      abs_of_nonneg hsq_pos.le]
    exact hb.2
  · rw [Asymptotics.isBigO_iff]
    refine ⟨1, eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
    have hb := das_inv_quantumUncertainty_bounds hn (hf n hn)
    have hsq_pos : 0 < Real.sqrt ((2 ^ n : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_trans hsq_pos.le hb.1),
      abs_of_nonneg hsq_pos.le, one_mul]
    exact hb.1

/-- Predicate picking out even computational basis indices `|2i⟩` under `equivFin`. -/
def isEvenBasisIndex {n : ℕ} (z : Fin n → Bool) : Prop :=
  (equivFin n z : ℕ) % 2 = 0

instance {n : ℕ} : DecidablePred (isEvenBasisIndex (n := n)) :=
  fun z => inferInstanceAs (Decidable ((equivFin n z : ℕ) % 2 = 0))

/-- For `n ≥ 1`, exactly `2^(n - 1)` computational basis strings have even index `|2i⟩`. -/
private lemma card_evenBasisIndex {n : ℕ} (hn : 1 ≤ n) :
    #{z : Fin n → Bool | isEvenBasisIndex z} = 2 ^ (n - 1) := by
  have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, Nat.pow_succ, mul_comm]
  rw [← card_range (2 ^ (n - 1))]
  refine Finset.card_bij (fun z _ => (equivFin n z : ℕ) / 2) ?_ ?_ ?_
  · intro z hz
    rw [mem_range]
    have hlt : (equivFin n z : ℕ) < 2 * 2 ^ (n - 1) := by
      rw [← h2]; exact (equivFin n z).isLt
    omega
  · intro z₁ hz₁ z₂ hz₂ hdiv
    have h1 : (equivFin n z₁ : ℕ) % 2 = 0 := (mem_filter.mp hz₁).2
    have h2' : (equivFin n z₂ : ℕ) % 2 = 0 := (mem_filter.mp hz₂).2
    have hval : (equivFin n z₁ : ℕ) = (equivFin n z₂ : ℕ) := by omega
    exact (equivFin n).injective (Fin.ext hval)
  · intro i hi
    rw [mem_range] at hi
    have hlt : 2 * i < 2 ^ n := by rw [h2]; omega
    let j : Fin (2 ^ n) := ⟨2 * i, hlt⟩
    refine ⟨(equivFin n).symm j, ?_, ?_⟩
    · rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      simp only [isEvenBasisIndex, Equiv.apply_symm_apply, j]
      omega
    · simp only [Equiv.apply_symm_apply, j]
      omega

/-- For `n ≥ 1`, exactly `2^(n - 1)` computational basis strings have odd index `|2i + 1⟩`. -/
private lemma card_oddBasisIndex {n : ℕ} (hn : 1 ≤ n) :
    #{z : Fin n → Bool | ¬ isEvenBasisIndex z} = 2 ^ (n - 1) := by
  have htot : #{z : Fin n → Bool | isEvenBasisIndex z} +
      #{z : Fin n → Bool | ¬ isEvenBasisIndex z} = #(univ : Finset (Fin n → Bool)) := by
    have h := sum_filter_add_sum_filter_not (univ : Finset (Fin n → Bool)) isEvenBasisIndex
      (fun _ => (1 : ℕ))
    simpa using h
  rw [card_evenBasisIndex hn, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    at htot
  have h2 : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, Nat.pow_succ, mul_two]
  omega

/-- Symmetric Wei–Ying (2006) Deutsch-Jozsa final state
(`eq: final state adiabatic DJ WY`, `main.tex:463-471`):
`|\Phi_1⟩ = (μ_f / √(N/2)) ∑ |2i⟩ + ((1 - μ_f) / √(N/2)) ∑ |2i + 1⟩`. -/
noncomputable def weiYingFinalState {n : ℕ} (f : (Fin n → Bool) → Bool) : QubitSpace n :=
  (((djBalanceParam f) / Real.sqrt (((2 ^ n : ℕ) : ℝ) / 2) : ℝ) : ℂ) •
      ∑ z ∈ univ.filter isEvenBasisIndex, ket z +
    (((1 - djBalanceParam f) / Real.sqrt (((2 ^ n : ℕ) : ℝ) / 2) : ℝ) : ℂ) •
      ∑ z ∈ univ.filter (fun z => ¬ isEvenBasisIndex z), ket z

/-- Coordinate values of `weiYingFinalState f`. -/
private lemma weiYingFinalState_ofLp {n : ℕ} (f : (Fin n → Bool) → Bool) (z : Fin n → Bool) :
    (weiYingFinalState f).ofLp z =
      if isEvenBasisIndex z then
        (((djBalanceParam f) / Real.sqrt (((2 ^ n : ℕ) : ℝ) / 2) : ℝ) : ℂ)
      else
        (((1 - djBalanceParam f) / Real.sqrt (((2 ^ n : ℕ) : ℝ) / 2) : ℝ) : ℂ) := by
  unfold weiYingFinalState
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, ofLp_sum, ofLp_sum]
  simp only [ket_apply, smul_eq_mul, sum_ite_eq, mem_filter, mem_univ, true_and]
  by_cases h : isEvenBasisIndex z
  · simp [h]
  · simp [h]

/-- The Wei–Ying final state is a unit vector for every constant or balanced Boolean function
with `n ≥ 1`. -/
theorem norm_weiYingFinalState {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → Bool) → Bool}
    (hf : (∃ c, f = fun _ => c) ∨ IsBalanced f) :
    ‖weiYingFinalState f‖ = 1 := by
  have h2 : ((2 ^ (n - 1) : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) / 2 := by
    have hnat : 2 * 2 ^ (n - 1) = 2 ^ n := by
      conv_rhs => rw [← Nat.sub_add_cancel hn, Nat.pow_succ, mul_comm]
    have hcast : (2 : ℝ) * ((2 ^ (n - 1) : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hhalf_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) / 2 := by positivity
  have hμ : djBalanceParam f = 1 ∨ djBalanceParam f = 0 := by
    rcases hf with ⟨c, rfl⟩ | hbal
    · exact Or.inl (djBalanceParam_const c)
    · exact Or.inr (djBalanceParam_balanced hbal)
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ z : Fin n → Bool, ‖(weiYingFinalState f).ofLp z‖ ^ 2 = 1 := by
    rw [← sum_filter_add_sum_filter_not univ isEvenBasisIndex]
    have heven : ∑ z ∈ univ.filter isEvenBasisIndex, ‖(weiYingFinalState f).ofLp z‖ ^ 2 =
        (djBalanceParam f) ^ 2 := by
      have hterm : ∀ z ∈ univ.filter isEvenBasisIndex,
          ‖(weiYingFinalState f).ofLp z‖ ^ 2 =
            (djBalanceParam f) ^ 2 / (((2 ^ n : ℕ) : ℝ) / 2) := by
        intro z hz
        have hze : isEvenBasisIndex z := (mem_filter.mp hz).2
        rw [weiYingFinalState_ofLp]
        simp only [hze, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
          Real.sq_sqrt hhalf_pos.le]
      rw [sum_congr rfl hterm, sum_const, card_evenBasisIndex hn, nsmul_eq_mul, h2]
      field_simp [hhalf_pos.ne']
    have hodd : ∑ z ∈ univ.filter (fun z => ¬ isEvenBasisIndex z),
          ‖(weiYingFinalState f).ofLp z‖ ^ 2 = (1 - djBalanceParam f) ^ 2 := by
      have hterm : ∀ z ∈ univ.filter (fun z => ¬ isEvenBasisIndex z),
          ‖(weiYingFinalState f).ofLp z‖ ^ 2 =
            (1 - djBalanceParam f) ^ 2 / (((2 ^ n : ℕ) : ℝ) / 2) := by
        intro z hz
        have hzo : ¬ isEvenBasisIndex z := (mem_filter.mp hz).2
        rw [weiYingFinalState_ofLp]
        simp only [hzo, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
          Real.sq_sqrt hhalf_pos.le]
      rw [sum_congr rfl hterm, sum_const, card_oddBasisIndex hn, nsmul_eq_mul, h2]
      field_simp [hhalf_pos.ne']
    rw [heven, hodd]
    rcases hμ with h | h <;> rw [h] <;> norm_num
  rw [hsum, Real.sqrt_one]

/-- Exact overlap formula `eq: C function DJ WY asymptotic` (`main.tex:475-490`):
`|⟨Φ₁ | Φ₀⟩|² = 1 / 2`, independent of `n` and `f`. -/
theorem weiYing_overlap_sq {n : ℕ} (hn : 1 ≤ n) (f : (Fin n → Bool) → Bool) :
    fidelity (weiYingFinalState f) (uniformSuperposition n) = 1 / 2 := by
  have h2 : ((2 ^ (n - 1) : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) / 2 := by
    have hnat : 2 * 2 ^ (n - 1) = 2 ^ n := by
      conv_rhs => rw [← Nat.sub_add_cancel hn, Nat.pow_succ, mul_comm]
    have hcast : (2 : ℝ) * ((2 ^ (n - 1) : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have h2pos : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
  have hinner : ⟪weiYingFinalState f, uniformSuperposition n⟫_ℂ =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    rw [PiLp.inner_apply, ← sum_filter_add_sum_filter_not univ isEvenBasisIndex]
    have heven : ∑ z ∈ univ.filter isEvenBasisIndex,
          ⟪(weiYingFinalState f).ofLp z, (uniformSuperposition n).ofLp z⟫_ℂ =
        ((((2 ^ n : ℕ) : ℝ) / 2 *
          ((Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ *
            (djBalanceParam f / Real.sqrt (((2 ^ n : ℕ) : ℝ) / 2))) : ℝ) : ℂ) := by
      have hterm : ∀ z ∈ univ.filter isEvenBasisIndex,
          ⟪(weiYingFinalState f).ofLp z, (uniformSuperposition n).ofLp z⟫_ℂ =
            (((Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ *
              (djBalanceParam f / Real.sqrt (((2 ^ n : ℕ) : ℝ) / 2)) : ℝ) : ℂ) := by
        intro z hz
        have hze : isEvenBasisIndex z := (mem_filter.mp hz).2
        rw [weiYingFinalState_ofLp]
        simp only [hze, ↓reduceIte, uniformSuperposition_ofLp, RCLike.inner_apply,
          Complex.conj_ofReal]
        norm_cast
      rw [sum_congr rfl hterm, sum_const, card_evenBasisIndex hn, nsmul_eq_mul]
      norm_cast
      rw [h2]
    have hodd : ∑ z ∈ univ.filter (fun z => ¬ isEvenBasisIndex z),
          ⟪(weiYingFinalState f).ofLp z, (uniformSuperposition n).ofLp z⟫_ℂ =
        ((((2 ^ n : ℕ) : ℝ) / 2 *
          ((Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ *
            ((1 - djBalanceParam f) / Real.sqrt (((2 ^ n : ℕ) : ℝ) / 2))) : ℝ) : ℂ) := by
      have hterm : ∀ z ∈ univ.filter (fun z => ¬ isEvenBasisIndex z),
          ⟪(weiYingFinalState f).ofLp z, (uniformSuperposition n).ofLp z⟫_ℂ =
            (((Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ *
              ((1 - djBalanceParam f) / Real.sqrt (((2 ^ n : ℕ) : ℝ) / 2)) : ℝ) : ℂ) := by
        intro z hz
        have hzo : ¬ isEvenBasisIndex z := (mem_filter.mp hz).2
        rw [weiYingFinalState_ofLp]
        simp only [hzo, ↓reduceIte, uniformSuperposition_ofLp, RCLike.inner_apply,
          Complex.conj_ofReal]
        norm_cast
      rw [sum_congr rfl hterm, sum_const, card_oddBasisIndex hn, nsmul_eq_mul]
      norm_cast
      rw [h2]
    rw [heven, hodd]
    norm_cast
    have hsq_half : Real.sqrt (((2 ^ n : ℕ) : ℝ) / 2) =
        Real.sqrt ((2 ^ n : ℕ) : ℝ) / Real.sqrt 2 := Real.sqrt_div h2pos.le 2
    rw [hsq_half]
    have hsqN : Real.sqrt ((2 ^ n : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr h2pos).ne'
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hsqN, hsq2]
    rw [Real.sq_sqrt h2pos.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [fidelity_eq_norm_sq, hinner, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

/-- Quantum uncertainty of the Wei–Ying adiabatic Deutsch-Jozsa final Hamiltonian equals `1 / 2`,
giving constant runtime lower bound `1 / δV_n = 2 = Θ(1)` (`main.tex:492-496`). -/
theorem weiYing_quantumUncertainty {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → Bool) → Bool}
    (hf : (∃ c, f = fun _ => c) ∨ IsBalanced f) :
    quantumUncertainty (typeIHamiltonian (rankOneProjector (weiYingFinalState f)))
        (uniformSuperposition n) = 1 / 2 := by
  rw [quantumUncertainty_typeIHamiltonian_rankOne (norm_weiYingFinalState hn hf)
    (norm_uniformSuperposition n), weiYing_overlap_sq hn f]
  have h4 : Real.sqrt (1 / 2 * (1 - 1 / 2)) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact h4

/-- Inverse quantum uncertainty `1 / δV_n = 2` for the Wei–Ying adiabatic Deutsch-Jozsa algorithm
(`main.tex:494`). -/
theorem weiYing_inv_quantumUncertainty {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → Bool) → Bool}
    (hf : (∃ c, f = fun _ => c) ∨ IsBalanced f) :
    (quantumUncertainty (typeIHamiltonian (rankOneProjector (weiYingFinalState f)))
        (uniformSuperposition n))⁻¹ = 2 := by
  rw [weiYing_quantumUncertainty hn hf]
  norm_num

end AdiabaticDeutschJozsa

section AdiabaticBernsteinVazirani

/-- Composite `(n + 1)`-qubit Hilbert space `A ⊗ B` for the adiabatic Bernstein-Vazirani algorithm
(Supplemental Material Section S3, `main.tex:1045`). -/
abbrev BVSpace (n : ℕ) := EuclideanSpace ℂ ((Fin n → Bool) × Bool)

/-- Bernstein-Vazirani linear oracle `f_s(z) = (∑_{i=0}^{n-1} z_i s_i) mod 2`
(`main.tex:1032-1040`). -/
def bvOracle {n : ℕ} (s z : Fin n → Bool) : Bool :=
  (∑ i : Fin n, (z i).toNat * (s i).toNat) % 2 == 1

/-- Orthogonal projection `Π_{Φ₁} = ∑_{z ∈ {0,1}^n} |z⟩_A⟨z| ⊗ |f(z)⟩_B⟨f(z)|`
(`eq: final Hamiltonian adiabatic BV`, `main.tex:1051-1055`). -/
noncomputable def bvProj {n : ℕ} (f : (Fin n → Bool) → Bool) : BVSpace n →L[ℂ] BVSpace n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun p : (Fin n → Bool) × Bool =>
        if p.2 = f p.1 then v.ofLp p else 0)
      map_add' := fun x y => by ext p; simp only [PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun c x => by
        ext p; simp only [PiLp.smul_apply, smul_eq_mul]; split_ifs <;> simp }

/-- Coordinate action of `bvProj f`. -/
theorem bvProj_ofLp {n : ℕ} (f : (Fin n → Bool) → Bool) (v : BVSpace n)
    (p : (Fin n → Bool) × Bool) :
    (bvProj f v).ofLp p = if p.2 = f p.1 then v.ofLp p else 0 := by
  rfl

/-- `bvProj f` is self-adjoint. -/
theorem isSelfAdjoint_bvProj {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsSelfAdjoint (bvProj f) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  simp only [PiLp.inner_apply, bvProj_ofLp]
  refine sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

/-- `bvProj f` is idempotent. -/
theorem bvProj_mul_self {n : ℕ} (f : (Fin n → Bool) → Bool) :
    bvProj f * bvProj f = bvProj f := by
  ext v p
  change (bvProj f (bvProj f v)).ofLp p = (bvProj f v).ofLp p
  simp only [bvProj_ofLp]
  split_ifs <;> simp

/-- Final Hamiltonian `H₁ = I_A ⊗ I_B - Π_{Φ₁}` of the adiabatic Bernstein-Vazirani algorithm
(`eq: final Hamiltonian adiabatic BV`, `main.tex:1047-1056`). -/
noncomputable def bvFinalHamiltonian {n : ℕ} (f : (Fin n → Bool) → Bool) :
    BVSpace n →L[ℂ] BVSpace n :=
  typeIHamiltonian (bvProj f)

/-- `bvFinalHamiltonian f` is a self-adjoint projector (`H₁² = H₁`, `main.tex:1084`). -/
theorem bvFinalHamiltonian_isSelfAdjoint {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsSelfAdjoint (bvFinalHamiltonian f) :=
  isSelfAdjoint_typeIHamiltonian (isSelfAdjoint_bvProj f)

/-- `bvFinalHamiltonian f` is idempotent (`H₁² = H₁`, `main.tex:1084`). -/
theorem bvFinalHamiltonian_mul_self {n : ℕ} (f : (Fin n → Bool) → Bool) :
    bvFinalHamiltonian f * bvFinalHamiltonian f = bvFinalHamiltonian f :=
  typeIHamiltonian_mul_self (bvProj_mul_self f)

/-- Ground state `|Φ₁⟩ = 2^{-n/2} ∑_{z ∈ {0,1}^n} |z⟩_A ⊗ |f(z)⟩_B` (`main.tex:1057-1065`). -/
noncomputable def bvGroundState {n : ℕ} (f : (Fin n → Bool) → Bool) : BVSpace n :=
  ((Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ : ℂ) • ∑ z : Fin n → Bool, ket (z, f z)

/-- Coordinate value of `bvGroundState f`. -/
private lemma bvGroundState_ofLp {n : ℕ} (f : (Fin n → Bool) → Bool)
    (p : (Fin n → Bool) × Bool) :
    (bvGroundState f).ofLp p =
      if p.2 = f p.1 then ((Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ : ℂ) else 0 := by
  rcases p with ⟨z, b⟩
  unfold bvGroundState
  rw [PiLp.smul_apply, ofLp_sum]
  simp only [ket_apply, Prod.mk.injEq, smul_eq_mul]
  have hsum : ∑ x : Fin n → Bool, (if z = x ∧ b = f x then (1 : ℂ) else 0) =
      if b = f z then 1 else 0 := by
    have : ∀ x : Fin n → Bool, (if z = x ∧ b = f x then (1 : ℂ) else 0) =
        if x = z then (if b = f z then 1 else 0) else 0 := by
      intro x
      by_cases hxz : x = z
      · subst hxz; simp
      · simp [Ne.symm hxz, hxz]
    simp_rw [this]
    simp only [sum_ite_eq', mem_univ, ↓reduceIte]
  rw [hsum]
  split_ifs <;> simp

/-- `bvGroundState f` has unit norm. -/
theorem norm_bvGroundState {n : ℕ} (f : (Fin n → Bool) → Bool) : ‖bvGroundState f‖ = 1 := by
  have h2pos : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ p : (Fin n → Bool) × Bool, ‖(bvGroundState f).ofLp p‖ ^ 2 = 1 := by
    rw [Fintype.sum_prod_type]
    have hinner_sum : ∀ z : Fin n → Bool,
        ∑ b : Bool, ‖(bvGroundState f).ofLp (z, b)‖ ^ 2 = ((2 ^ n : ℕ) : ℝ)⁻¹ := by
      intro z
      simp only [Fintype.sum_bool, bvGroundState_ofLp]
      cases f z <;>
        simp [norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), inv_pow]
    simp_rw [hinner_sum]
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_inv_cancel₀ h2pos.ne'
  rw [hsum, Real.sqrt_one]

/-- `bvGroundState f` is a zero-energy eigenstate (ground state) of `bvFinalHamiltonian f`
(`main.tex:1057-1065`). -/
theorem bvFinalHamiltonian_groundState {n : ℕ} (f : (Fin n → Bool) → Bool) :
    bvFinalHamiltonian f (bvGroundState f) = 0 := by
  ext ⟨z, b⟩
  unfold bvFinalHamiltonian typeIHamiltonian
  simp only [sub_apply, one_apply_eq_self, PiLp.sub_apply,
    bvProj_ofLp, bvGroundState_ofLp, PiLp.zero_apply]
  split_ifs <;> simp

/-- Initial state `|Φ₀⟩ = |+⟩_A^{⊗ n} ⊗ |+⟩_B` of the adiabatic Bernstein-Vazirani algorithm
(`main.tex:1068-1074`). -/
noncomputable def bvInitialState (n : ℕ) : BVSpace n :=
  WithLp.toLp 2 (fun p : (Fin n → Bool) × Bool =>
    (uniformSuperposition n).ofLp p.1 * plusState.ofLp p.2)

/-- Coordinate value of `bvInitialState n`. -/
theorem bvInitialState_ofLp (n : ℕ) (p : (Fin n → Bool) × Bool) :
    (bvInitialState n).ofLp p =
      ((Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) := by
  unfold bvInitialState
  change (uniformSuperposition n).ofLp p.1 * plusState.ofLp p.2 = _
  rw [uniformSuperposition_ofLp, plusState_ofLp]

/-- `bvInitialState n` has unit norm. -/
theorem norm_bvInitialState (n : ℕ) : ‖bvInitialState n‖ = 1 := by
  have h2pos : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
  rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
  have hsum : ∑ z : Fin n → Bool, ∑ b : Bool, ‖(bvInitialState n).ofLp (z, b)‖ ^ 2 = 1 := by
    simp only [bvInitialState_ofLp, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt h2pos.le,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sum_const, card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    field_simp [h2pos.ne']
    ring
  rw [hsum, Real.sqrt_one]

/-- Initial Hamiltonian `H₀ = I_A ⊗ |-⟩_B⟨-|` of the adiabatic Bernstein-Vazirani algorithm
(`main.tex:1076-1080`). -/
noncomputable def bvInitialHamiltonian (n : ℕ) : BVSpace n →L[ℂ] BVSpace n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun p : (Fin n → Bool) × Bool =>
        (v.ofLp (p.1, false) - v.ofLp (p.1, true)) * (if p.2 then (-1 / 2 : ℂ) else (1 / 2 : ℂ)))
      map_add' := fun x y => by ext ⟨z, b⟩; simp only [PiLp.add_apply]; cases b <;> ring
      map_smul' := fun c x => by
        ext ⟨z, b⟩
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        cases b <;> ring }

/-- `bvInitialState n` is a zero-energy ground state of `bvInitialHamiltonian n`. -/
theorem bvInitialHamiltonian_groundState (n : ℕ) :
    bvInitialHamiltonian n (bvInitialState n) = 0 := by
  ext ⟨z, b⟩
  change ((bvInitialState n).ofLp (z, false) - (bvInitialState n).ofLp (z, true)) *
    (if b then (-1 / 2 : ℂ) else (1 / 2 : ℂ)) = 0
  rw [bvInitialState_ofLp, bvInitialState_ofLp, sub_self, zero_mul]

/-- Exact first moment `⟨Φ₀ | H₁ | Φ₀⟩ = 1 / 2` for adiabatic Bernstein-Vazirani
(`eq: first moment BV`, `main.tex:1088-1110`), valid for every Boolean oracle `f` and in
particular `bvOracle s`. -/
theorem bv_expectVal {n : ℕ} (f : (Fin n → Bool) → Bool) :
    expectVal (bvFinalHamiltonian f) (bvInitialState n) = 1 / 2 := by
  have h2pos : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
  have hproj : expectVal (bvProj f) (bvInitialState n) = 1 / 2 := by
    rw [expectVal_eq_re_inner, PiLp.inner_apply, Fintype.sum_prod_type]
    have hsum : ∑ z : Fin n → Bool, ∑ b : Bool,
          ⟪(bvInitialState n).ofLp (z, b), (bvProj f (bvInitialState n)).ofLp (z, b)⟫_ℂ =
        ((1 / 2 : ℝ) : ℂ) := by
      have hterm : ∀ z : Fin n → Bool,
          ∑ b : Bool,
            ⟪(bvInitialState n).ofLp (z, b), (bvProj f (bvInitialState n)).ofLp (z, b)⟫_ℂ =
          ((((2 ^ n : ℕ) : ℝ)⁻¹ * (1 / 2 : ℝ) : ℝ) : ℂ) := by
        intro z
        simp only [Fintype.sum_bool, bvProj_ofLp, bvInitialState_ofLp, RCLike.inner_apply]
        cases f z <;>
          · simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, zero_mul, add_zero,
              zero_add, map_mul, map_inv₀, Complex.conj_ofReal]
            norm_cast
            have h1 : (Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ * (Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ =
                ((2 ^ n : ℕ) : ℝ)⁻¹ := by
              rw [← mul_inv, Real.mul_self_sqrt h2pos.le]
            have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
              rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
            calc (Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ * (Real.sqrt 2)⁻¹ *
                  ((Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ * (Real.sqrt 2)⁻¹)
                = ((Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ * (Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹) *
                    ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) := by ring
              _ = ((2 ^ n : ℕ) : ℝ)⁻¹ * (1 / 2 : ℝ) := by rw [h1, h2]
      simp_rw [hterm]
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul]
      norm_cast
      field_simp [h2pos.ne']
    rw [hsum, Complex.ofReal_re]
  rw [expectVal_eq_re_inner, bvFinalHamiltonian, typeIHamiltonian_eq]
  rw [expectVal_eq_re_inner] at hproj
  simp only [sub_apply, one_apply_eq_self, inner_sub_right,
    inner_self_eq_norm_sq_to_K, norm_bvInitialState, RCLike.ofReal_one, one_pow, Complex.sub_re,
    Complex.one_re]
  rw [hproj]
  norm_num

/-- Quantum uncertainty `δV_n = 1 / 2` for the adiabatic Bernstein-Vazirani algorithm
(`main.tex:1121-1125`). -/
theorem bv_quantumUncertainty {n : ℕ} (s : Fin n → Bool) :
    quantumUncertainty (bvFinalHamiltonian (bvOracle s)) (bvInitialState n) = 1 / 2 := by
  have hmom := satisfiesMomentsCondition_of_isIdempotent
    (bvFinalHamiltonian_mul_self (bvOracle s)) (bvInitialState n)
  rw [quantumUncertainty_of_momentsCondition hmom, bv_expectVal]
  rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Inverse quantum uncertainty `1 / δV_n = 2` (constant `Θ(1)`) for adiabatic
Bernstein-Vazirani (`main.tex:1121-1125`). -/
theorem bv_inv_quantumUncertainty {n : ℕ} (s : Fin n → Bool) :
    (quantumUncertainty (bvFinalHamiltonian (bvOracle s)) (bvInitialState n))⁻¹ = 2 := by
  rw [bv_quantumUncertainty s]
  norm_num

end AdiabaticBernsteinVazirani

end Papers.arxiv_2207_01604
