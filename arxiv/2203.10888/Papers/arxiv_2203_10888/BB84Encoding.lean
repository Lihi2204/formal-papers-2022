module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asmita Samanta, Arpita Maitra, Shion
   Samadder Chaudhury, "Proposal for Quantum Ciphertext-Policy Attribute-Based Encryption",
   arXiv:2203.10888, https://arxiv.org/abs/2203.10888. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Foundations.Quantum.NoCloning
public import CslibFrontier.Foundations.Quantum.POVM
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# BB84 Qubit Encoding, Measurement, Breidbart-Basis Leakage, and Masked Repair

This module formalizes the BB84 qubit encoding and measurement layer used in both the
Semi-Quantum and Fully Quantum QCP-ABE schemes of Samanta, Maitra, and Samadder Chaudhury,
*"Proposal for Quantum Ciphertext-Policy Attribute-Based Encryption"* (`arXiv:2203.10888`,
`main.tex:294, 354-361, 380-382, 400-407, 431-433, 444-447`).

In addition to exact same-basis decryption, opposite-basis uniformity, multi-qubit ciphertext
decryption, and no-cloning of the BB84 states (via `Cslib.Quantum.inner_eq_zero_or_eq_of_clone`),
this module formally analyzes the message-indistinguishability properties of the literal basis-only
encoding (`M_i = 0 ↦ {|0⟩, |+⟩}`, `M_i = 1 ↦ {|1⟩, |-⟩}`):

* **Exact trace distance and Breidbart-basis attack**: even when the basis bit `B'_i` is uniformly
  random and completely unknown (`ε = 0`), the average ciphertext states `ρ₀ = ½(|0⟩⟨0| + |+⟩⟨+|)`
  and `ρ₁ = ½(|1⟩⟨1| + |-⟩⟨-|)` satisfy `ρ₀ - ρ₁ = (1 / √2) H`, have exact trace distance
  `traceDistance ρ₀ ρ₁ = 1 / √2`, and are distinguished by the projective Breidbart-basis POVM
  `POVM.ofObservable hadamardMatrix` with probability `(2 + √2) / 4 > 4 / 5`. Conversely,
  Helstrom's bound ensures no POVM recovers `M_i` with probability `1` without knowing `B'_i`.
* **Sharp masked repair**: XOR-masking `M_i` with a uniform classical pad bit `K_i` prior to basis
  encoding yields `ρ₀ = ρ₁ = ½ I` and exact trace distance `0`.

## Main definitions

* `Papers.arxiv_2203_10888.hadamardMatrix`: single-qubit Hadamard matrix on `Bool`.
* `Papers.arxiv_2203_10888.ket0`, `ket1`, `ketPlus`, `ketMinus`: BB84 basis states.
* `Papers.arxiv_2203_10888.bb84EncodeBit`, `bb84BasisPOVM`: single-qubit BB84 encoding and
  basis measurement POVM (`Z` for `false`, `X` for `true`).
* `Papers.arxiv_2203_10888.bb84Encrypt`, `bb84DecryptPMF`: multi-qubit encryption and product
  measurement distribution.
* `Papers.arxiv_2203_10888.bb84AvgCiphertext`, `breidbartPOVM`: basis-averaged ciphertext states
  and optimal Breidbart-basis distinguishing POVM.
* `Papers.arxiv_2203_10888.maskedBB84EncodeBit`, `maskedBB84AvgCiphertext`: sharp masked repair.

## Main results

* `Papers.arxiv_2203_10888.bb84BasisPOVM_measure_same`: same-basis measurement recovers `m` with
  probability `1`.
* `Papers.arxiv_2203_10888.bb84DecryptPMF_encrypt_eq_pure`: exact multi-qubit decryption when
  `B'₁ = B'₂`.
* `Papers.arxiv_2203_10888.bb84_not_clonable`: no linear isometry clones both `|0⟩` and `|+⟩`.
* `Papers.arxiv_2203_10888.traceDistance_bb84AvgCiphertext`: exact trace distance `1 / √2`.
* `Papers.arxiv_2203_10888.breidbartPOVM_success_eq` and
  `Papers.arxiv_2203_10888.no_exact_singleBit_recovery_without_basis`: exact Helstrom bounds.
* `Papers.arxiv_2203_10888.traceDistance_maskedBB84AvgCiphertext`: zero trace distance under
  the masked repair.
-/

public section

namespace Papers.arxiv_2203_10888

open Cslib.Quantum Matrix
open scoped ComplexOrder

/-- The single-qubit Hadamard matrix `H = (1 / √2) [[1, 1], [1, -1]]` on `Bool`. -/
noncomputable def hadamardMatrix : Matrix Bool Bool ℂ :=
  Matrix.of fun i j ↦ ((Real.sqrt 2 : ℂ)⁻¹) * (if i && j then (-1 : ℂ) else 1)

/-- Entrywise evaluation of `hadamardMatrix`. -/
@[simp]
theorem hadamardMatrix_apply (i j : Bool) :
    hadamardMatrix i j = ((Real.sqrt 2 : ℂ)⁻¹) * (if i && j then (-1 : ℂ) else 1) := by
  simp [hadamardMatrix]

private theorem c_sqrt2_sq : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem inv_sqrt2_mul_inv_sqrt2 :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← sq, c_sqrt2_sq]

private theorem inv_sqrt2_cube :
    ((Real.sqrt 2 : ℂ)⁻¹) ^ 3 = (2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹) := by
  calc ((Real.sqrt 2 : ℂ)⁻¹) ^ 3
      = (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) * ((Real.sqrt 2 : ℂ)⁻¹) := by ring
    _ = (2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹) := by rw [inv_sqrt2_mul_inv_sqrt2]

/-- `hadamardMatrix` is Hermitian (`Hᴴ = H`). -/
theorem hadamardMatrix_isHermitian : hadamardMatrix.IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, hadamardMatrix_apply, Bool.and_comm, star_mul']
  have hreal : star ((Real.sqrt 2 : ℂ)⁻¹) = ((Real.sqrt 2 : ℂ)⁻¹) := by
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
  cases i <;> cases j <;> simp [hreal]

/-- `hadamardMatrix` is involutory (`H * H = 1`). -/
theorem hadamardMatrix_mul_self : hadamardMatrix * hadamardMatrix = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_bool, hadamardMatrix_apply, Matrix.one_apply]
  cases i <;> cases j <;>
    simp only [Bool.and_false, Bool.and_true, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false] <;>
    ring_nf <;>
    simp [c_sqrt2_sq]

/-- `hadamardMatrix` is unitary (`H ∈ unitaryGroup Bool ℂ`). -/
theorem hadamardMatrix_mem_unitaryGroup : hadamardMatrix ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change hadamardMatrix * hadamardMatrixᴴ = 1
  rw [hadamardMatrix_isHermitian.eq, hadamardMatrix_mul_self]

/-- Computational basis state `|0⟩`. -/
noncomputable def ket0 : EuclideanSpace ℂ Bool := ket false

/-- Computational basis state `|1⟩`. -/
noncomputable def ket1 : EuclideanSpace ℂ Bool := ket true

/-- Hadamard basis state `|+⟩ = (|0⟩ + |1⟩) / √2`. -/
noncomputable def ketPlus : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 (hadamardMatrix *ᵥ (ket false).ofLp)

/-- Hadamard basis state `|-⟩ = (|0⟩ - |1⟩) / √2`. -/
noncomputable def ketMinus : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 (hadamardMatrix *ᵥ (ket true).ofLp)

/-- Coordinates of `ketPlus`. -/
@[simp]
theorem ketPlus_apply (y : Bool) : ketPlus.ofLp y = ((Real.sqrt 2 : ℂ)⁻¹) := by
  cases y <;>
    simp [ketPlus, Matrix.mulVec, dotProduct, ket_apply, hadamardMatrix_apply]

/-- Coordinates of `ketMinus`. -/
@[simp]
theorem ketMinus_apply (y : Bool) :
    ketMinus.ofLp y = if y then -((Real.sqrt 2 : ℂ)⁻¹) else ((Real.sqrt 2 : ℂ)⁻¹) := by
  cases y <;>
    simp [ketMinus, Matrix.mulVec, dotProduct, ket_apply, hadamardMatrix_apply]

/-- Single-qubit BB84 encoding from `main.tex:355-360` and `401-406`:
`b = false` uses the `Z` basis `{|0⟩, |1⟩}`, and `b = true` uses the `X` basis `{|+⟩, |-⟩}`. -/
noncomputable def bb84EncodeBit (m b : Bool) : EuclideanSpace ℂ Bool :=
  match m, b with
  | false, false => ket0
  | true, false => ket1
  | false, true => ketPlus
  | true, true => ketMinus

/-- `bb84EncodeBit m b` equals `H^b |m⟩`. -/
theorem bb84EncodeBit_eq_hadamard (m b : Bool) :
    bb84EncodeBit m b = if b then WithLp.toLp 2 (hadamardMatrix *ᵥ (ket m).ofLp) else ket m := by
  cases m <;> cases b <;> rfl

/-- Every BB84 encoded qubit has unit norm. -/
theorem norm_bb84EncodeBit (m b : Bool) : ‖bb84EncodeBit m b‖ = 1 := by
  have hnorm_sq : ‖bb84EncodeBit m b‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    cases m <;> cases b
    · simp [bb84EncodeBit, ket0, ket_apply]
    · simp [bb84EncodeBit, ketPlus_apply, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
      ring_nf
    · simp [bb84EncodeBit, ket1, ket_apply]
    · simp [bb84EncodeBit, ketMinus_apply, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
      ring_nf
  nlinarith [norm_nonneg (bb84EncodeBit m b)]

/-- Projective measurement POVM in the `Z` basis (`b = false`) or `X` basis (`b = true`). -/
noncomputable def bb84BasisPOVM (b : Bool) : POVM Bool Bool :=
  if b then POVM.basis.comap hadamardMatrix hadamardMatrix_mem_unitaryGroup else POVM.basis

/-- Same-basis measurement recovers the encoded bit deterministically (`main.tex:446`). -/
theorem bb84BasisPOVM_prob_same (m b y : Bool) :
    (bb84BasisPOVM b).prob (bb84EncodeBit m b) y = if y = m then 1 else 0 := by
  cases b with
  | false =>
      simp only [bb84BasisPOVM, Bool.false_eq_true, ↓reduceIte, POVM.prob_basis,
        bb84EncodeBit_eq_hadamard, ket_apply]
      split_ifs <;> simp
  | true =>
      simp only [bb84BasisPOVM, ↓reduceIte, POVM.prob_comap, POVM.prob_basis,
        bb84EncodeBit_eq_hadamard]
      have hvec :
          hadamardMatrix *ᵥ (WithLp.toLp 2 (hadamardMatrix *ᵥ (ket m).ofLp)).ofLp =
            (ket m).ofLp := by
        change hadamardMatrix *ᵥ (hadamardMatrix *ᵥ (ket m).ofLp) = (ket m).ofLp
        rw [Matrix.mulVec_mulVec, hadamardMatrix_mul_self, Matrix.one_mulVec]
      rw [hvec, ket_apply]
      split_ifs <;> simp

/-- Same-basis measurement produces `PMF.pure m` (`main.tex:446`). -/
theorem bb84BasisPOVM_measure_same (m b : Bool) :
    (bb84BasisPOVM b).measure (bb84EncodeBit m b) (norm_bb84EncodeBit m b) = PMF.pure m := by
  ext y
  rw [POVM.measure_apply, bb84BasisPOVM_prob_same, PMF.pure_apply]
  split_ifs <;> simp

/-- Opposite-basis measurement produces a uniformly random outcome (`1/2` each). -/
theorem bb84BasisPOVM_prob_diff (m b b' y : Bool) (h : b ≠ b') :
    (bb84BasisPOVM b').prob (bb84EncodeBit m b) y = 1 / 2 := by
  have hsq : ‖((Real.sqrt 2 : ℂ)⁻¹)‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  cases b <;> cases b'
  · exact absurd rfl h
  · simp only [bb84BasisPOVM, ↓reduceIte, POVM.prob_comap, POVM.prob_basis,
      bb84EncodeBit_eq_hadamard, Bool.false_eq_true]
    cases m
    · change ‖ketPlus.ofLp y‖ ^ 2 = 1 / 2
      rw [ketPlus_apply, hsq]
    · change ‖ketMinus.ofLp y‖ ^ 2 = 1 / 2
      rw [ketMinus_apply]
      cases y <;> simp
  · simp only [bb84BasisPOVM, Bool.false_eq_true, ↓reduceIte, POVM.prob_basis]
    cases m
    · change ‖ketPlus.ofLp y‖ ^ 2 = 1 / 2
      rw [ketPlus_apply, hsq]
    · change ‖ketMinus.ofLp y‖ ^ 2 = 1 / 2
      rw [ketMinus_apply]
      cases y <;> simp
  · exact absurd rfl h

/-- Multi-qubit BB84 ciphertext encryption of `M` under basis string `B'` (`main.tex:354-361`). -/
noncomputable def bb84Encrypt {L : ℕ} (M B' : Fin L → Bool) : Fin L → EuclideanSpace ℂ Bool :=
  fun i ↦ bb84EncodeBit (M i) (B' i)

/-- Every qubit in a BB84 ciphertext has unit norm. -/
theorem norm_bb84Encrypt {L : ℕ} (M B' : Fin L → Bool) (i : Fin L) :
    ‖bb84Encrypt M B' i‖ = 1 :=
  norm_bb84EncodeBit (M i) (B' i)

/-- Outcome probability of measuring a product qubit string `C` in bases `B'` and obtaining
`M_out`. -/
noncomputable def bb84DecryptProb {L : ℕ} (C : Fin L → EuclideanSpace ℂ Bool)
    (B' M_out : Fin L → Bool) : ℝ :=
  ∏ i : Fin L, (bb84BasisPOVM (B' i)).prob (C i) (M_out i)

/-- Product measurement probability distribution of decrypting qubit string `C` in bases `B'`. -/
noncomputable def bb84DecryptPMF {L : ℕ} (C : Fin L → EuclideanSpace ℂ Bool)
    (hC : ∀ i, ‖C i‖ = 1) (B' : Fin L → Bool) : PMF (Fin L → Bool) :=
  PMF.ofFintype
    (fun M_out ↦ ENNReal.ofReal (bb84DecryptProb C B' M_out))
    (by
      have hprod : ∀ M_out : Fin L → Bool,
          ENNReal.ofReal (bb84DecryptProb C B' M_out) =
            ∏ i : Fin L, ENNReal.ofReal ((bb84BasisPOVM (B' i)).prob (C i) (M_out i)) := by
        intro M_out
        simp only [bb84DecryptProb]
        exact ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ POVM.prob_nonneg _ _ _)
      simp_rw [hprod]
      have hps := Fintype.prod_sum
        (fun (i : Fin L) (y : Bool) ↦ ENNReal.ofReal ((bb84BasisPOVM (B' i)).prob (C i) y))
      rw [← hps]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ POVM.prob_nonneg _ _ _),
        POVM.sum_prob, hC i]
      norm_num)

/-- Applying `bb84DecryptPMF` evaluates to `ENNReal.ofReal (bb84DecryptProb C B' M_out)`. -/
@[simp]
theorem bb84DecryptPMF_apply {L : ℕ} (C : Fin L → EuclideanSpace ℂ Bool)
    (hC : ∀ i, ‖C i‖ = 1) (B' M_out : Fin L → Bool) :
    bb84DecryptPMF C hC B' M_out = ENNReal.ofReal (bb84DecryptProb C B' M_out) := by
  simp [bb84DecryptPMF]

/-- **Exact multi-qubit BB84 decryption** (`main.tex:444-448`): if the decryption basis string `B'₂`
equals the encryption basis string `B'₁`, measuring the ciphertext yields `PMF.pure M`. -/
theorem bb84DecryptPMF_encrypt_eq_pure {L : ℕ} (M B'₁ B'₂ : Fin L → Bool) (hB : B'₁ = B'₂) :
    bb84DecryptPMF (bb84Encrypt M B'₁) (norm_bb84Encrypt M B'₁) B'₂ = PMF.pure M := by
  subst hB
  ext M_out
  rw [bb84DecryptPMF_apply, PMF.pure_apply]
  by_cases hM : M_out = M
  · subst hM
    simp only [bb84DecryptProb, bb84Encrypt, bb84BasisPOVM_prob_same, ↓reduceIte,
      Finset.prod_const_one, ENNReal.ofReal_one]
  · have hex : ∃ i : Fin L, M_out i ≠ M i := by
      by_contra hall
      push Not at hall
      exact hM (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hzero : bb84DecryptProb (bb84Encrypt M B'₁) B'₁ M_out = 0 := by
      simp only [bb84DecryptProb, bb84Encrypt]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [bb84BasisPOVM_prob_same]; simp [hi₀])
    rw [hzero, ENNReal.ofReal_zero]
    simp [hM]

/-! ### Non-cloning of BB84 states -/

/-- The inner product `⟨0 | +⟩ = 1 / √2` is nonzero. -/
theorem inner_ket0_ketPlus : inner ℂ ket0 ketPlus = ((Real.sqrt 2 : ℂ)⁻¹) := by
  rw [PiLp.inner_apply, Fintype.sum_bool]
  simp [ket0, ket_apply, ketPlus_apply]

/-- No linear isometry can clone both `|0⟩` and `|+⟩` (`main.tex:294`, invoking
`Cslib.Quantum.inner_eq_zero_or_eq_of_clone`). -/
theorem bb84_not_clonable (e : EuclideanSpace ℂ Bool) (he : ‖e‖ = 1) :
    ¬ ∃ U : TensorProduct ℂ (EuclideanSpace ℂ Bool) (EuclideanSpace ℂ Bool) →ₗᵢ[ℂ]
        TensorProduct ℂ (EuclideanSpace ℂ Bool) (EuclideanSpace ℂ Bool),
      U (TensorProduct.tmul ℂ ket0 e) = TensorProduct.tmul ℂ ket0 ket0 ∧
      U (TensorProduct.tmul ℂ ketPlus e) = TensorProduct.tmul ℂ ketPlus ketPlus := by
  rintro ⟨U, h0, hp⟩
  have hnorm0 : ‖ket0‖ = 1 := norm_bb84EncodeBit false false
  have hnormp : ‖ketPlus‖ = 1 := norm_bb84EncodeBit false true
  rcases Cslib.Quantum.inner_eq_zero_or_eq_of_clone U hnorm0 hnormp he h0 hp with horth | heq
  · rw [inner_ket0_ketPlus] at horth
    have hne : ((Real.sqrt 2 : ℂ)⁻¹) ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
    exact hne horth
  · have hcoord := congrArg (fun v : EuclideanSpace ℂ Bool ↦ v.ofLp true) heq
    simp only [ket0, ket_apply, Bool.true_eq_false, ↓reduceIte, ketPlus_apply] at hcoord
    have hne : ((Real.sqrt 2 : ℂ)⁻¹) ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
    exact hne hcoord.symm

/-! ### Exact basis-averaged ciphertext analysis, Breidbart attack, and masked repair -/

/-- Basis-averaged single-qubit ciphertext density matrix for message bit `m` under a uniformly
random basis choice `B'_i ∈ {Z, X}` (`main.tex:355-360, 401-406`). -/
noncomputable def bb84AvgCiphertext (m : Bool) : Matrix Bool Bool ℂ :=
  (2⁻¹ : ℂ) • pureState (bb84EncodeBit m false) + (2⁻¹ : ℂ) • pureState (bb84EncodeBit m true)

/-- `bb84AvgCiphertext m` is a valid density matrix. -/
theorem isDensityMatrix_bb84AvgCiphertext (m : Bool) :
    IsDensityMatrix (bb84AvgCiphertext m) := by
  have h0 := isDensityMatrix_pureState (norm_bb84EncodeBit m false)
  have h1 := isDensityMatrix_pureState (norm_bb84EncodeBit m true)
  refine ⟨?_, ?_⟩
  · have hhalf : (0 : ℂ) ≤ (2⁻¹ : ℂ) := by
      rw [Complex.le_def]
      norm_num
    exact (h0.posSemidef.smul hhalf).add (h1.posSemidef.smul hhalf)
  · simp only [bb84AvgCiphertext, Matrix.trace_add, Matrix.trace_smul, h0.trace_eq_one,
      h1.trace_eq_one, smul_eq_mul, mul_one]
    norm_num

/-- Explicit matrix difference: `ρ₀ - ρ₁ = (1 / √2) • H`. -/
theorem bb84AvgCiphertext_sub_eq :
    bb84AvgCiphertext false - bb84AvgCiphertext true =
      ((Real.sqrt 2 : ℂ)⁻¹) • hadamardMatrix := by
  ext i j
  have hstar : star ((Real.sqrt 2 : ℂ)⁻¹) = ((Real.sqrt 2 : ℂ)⁻¹) := by
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
  simp only [Matrix.sub_apply, bb84AvgCiphertext, Matrix.add_apply, Matrix.smul_apply,
    pureState_apply, bb84EncodeBit, ket0, ket1, ket_apply, ketPlus_apply, ketMinus_apply,
    hadamardMatrix_apply, smul_eq_mul, hstar]
  cases i <;> cases j <;>
    simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      mul_neg, neg_mul, neg_neg, star_neg, star_zero, star_one, hstar]
  · ring_nf; simp [c_sqrt2_sq]
  · ring_nf
  · ring_nf
  · ring_nf; simp [c_sqrt2_sq]; ring

/-- Optimal projective **Breidbart-basis POVM** induced by the Hermitian involution
`hadamardMatrix`, distinguishing `bb84AvgCiphertext false` from `bb84AvgCiphertext true`. -/
noncomputable def breidbartPOVM : POVM Bool Bool :=
  POVM.ofObservable hadamardMatrix hadamardMatrix_isHermitian hadamardMatrix_mul_self

private theorem trace_hadamard_mul_bb84AvgCiphertext (m : Bool) :
    (hadamardMatrix * bb84AvgCiphertext m).trace =
      if m then -((Real.sqrt 2 : ℂ)⁻¹) else ((Real.sqrt 2 : ℂ)⁻¹) := by
  have hstar : star ((Real.sqrt 2 : ℂ)⁻¹) = ((Real.sqrt 2 : ℂ)⁻¹) := by
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
  cases m
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_bool,
      hadamardMatrix_apply, bb84AvgCiphertext, Matrix.add_apply, Matrix.smul_apply,
      pureState_apply, bb84EncodeBit, ket0, ket_apply, ketPlus_apply, smul_eq_mul,
      Bool.and_false, Bool.and_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      star_zero, star_one, hstar]
    ring_nf
    rw [inv_sqrt2_cube]
    ring
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_bool,
      hadamardMatrix_apply, bb84AvgCiphertext, Matrix.add_apply, Matrix.smul_apply,
      pureState_apply, bb84EncodeBit, ket1, ket_apply, ketMinus_apply, smul_eq_mul,
      Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
      star_zero, star_one, star_neg, hstar]
    ring_nf
    rw [inv_sqrt2_cube]
    ring

/-- The Breidbart-basis POVM outputs `false` on `bb84AvgCiphertext false` with probability
`(2 + √2) / 4 = 1 / 2 + 1 / (2 √2)`. -/
theorem breidbartPOVM_densityProb_false :
    breidbartPOVM.densityProb (bb84AvgCiphertext false) false = (2 + Real.sqrt 2) / 4 := by
  have htr : (bb84AvgCiphertext false).trace = 1 :=
    (isDensityMatrix_bb84AvgCiphertext false).trace_eq_one
  have hH := trace_hadamard_mul_bb84AvgCiphertext false
  simp only [breidbartPOVM, POVM.densityProb, POVM.ofObservable_effect, Bool.cond_false,
    Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_add,
    htr, hH, Bool.false_eq_true, ↓reduceIte, smul_eq_mul]
  have hre : ((2⁻¹ : ℂ) * (1 + (Real.sqrt 2 : ℂ)⁻¹)).re = (2⁻¹ : ℝ) * (1 + (Real.sqrt 2)⁻¹) := by
    have : (2⁻¹ : ℂ) * (1 + (Real.sqrt 2 : ℂ)⁻¹) =
        (((2⁻¹ : ℝ) * (1 + (Real.sqrt 2)⁻¹) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [this, Complex.ofReal_re]
  rw [hre]
  have hsq : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hsq]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- The Breidbart-basis POVM outputs `true` on `bb84AvgCiphertext true` with probability
`(2 + √2) / 4 = 1 / 2 + 1 / (2 √2)`. -/
theorem breidbartPOVM_densityProb_true :
    breidbartPOVM.densityProb (bb84AvgCiphertext true) true = (2 + Real.sqrt 2) / 4 := by
  have htr : (bb84AvgCiphertext true).trace = 1 :=
    (isDensityMatrix_bb84AvgCiphertext true).trace_eq_one
  have hH := trace_hadamard_mul_bb84AvgCiphertext true
  simp only [breidbartPOVM, POVM.densityProb, POVM.ofObservable_effect, Bool.cond_true,
    Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_sub,
    htr, hH, ↓reduceIte, sub_neg_eq_add, smul_eq_mul]
  have hre : ((2⁻¹ : ℂ) * (1 + (Real.sqrt 2 : ℂ)⁻¹)).re = (2⁻¹ : ℝ) * (1 + (Real.sqrt 2)⁻¹) := by
    have : (2⁻¹ : ℂ) * (1 + (Real.sqrt 2 : ℂ)⁻¹) =
        (((2⁻¹ : ℝ) * (1 + (Real.sqrt 2)⁻¹) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [this, Complex.ofReal_re]
  rw [hre]
  have hsq : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hsq]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- Exact trace distance between the basis-averaged BB84 ciphertexts for `0` and `1`:
`D(ρ₀, ρ₁) = 1 / √2`. -/
theorem traceDistance_bb84AvgCiphertext :
    traceDistance (bb84AvgCiphertext false) (bb84AvgCiphertext true) = (Real.sqrt 2)⁻¹ := by
  have hU := hadamardMatrix_mem_unitaryGroup
  have hH1 : hadamardMatrix.traceNorm = 2 := by
    have hmul : hadamardMatrixᴴ * hadamardMatrix = 1 := by
      rw [hadamardMatrix_isHermitian.eq, hadamardMatrix_mul_self]
    have h1 : (1 : Matrix Bool Bool ℂ).traceNorm = 2 := by
      have h1h : (1 : Matrix Bool Bool ℂ).IsHermitian := Matrix.isHermitian_one
      have htr : ((1 : Matrix Bool Bool ℂ)ᴴ * (1 : Matrix Bool Bool ℂ)).trace =
          ((1 : Matrix Bool Bool ℂ).traceNorm : ℂ) := by
        apply Matrix.trace_conjTranspose_mul_eq_traceNorm_of_polar (1 : Matrix Bool Bool ℂ) 1
          (one_mem _)
        simp
      have htr_re := congrArg Complex.re htr
      simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace_one, Fintype.card_bool,
        Complex.ofReal_re] at htr_re
      simpa using htr_re.symm
    have htn := Matrix.traceNorm_isometry_mul (V := hadamardMatrix) hmul (1 : Matrix Bool Bool ℂ)
    rw [Matrix.mul_one] at htn
    rw [htn, h1]
  rw [traceDistance, bb84AvgCiphertext_sub_eq, Matrix.traceNorm_smul, hH1]
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  ring

/-- The Breidbart-basis POVM distinguishes `M_i = 0` from `M_i = 1` with exact success probability
`(2 + √2) / 4`, strictly exceeding `4 / 5`, even when the basis bit `B'_i` is perfectly uniform and
unknown (`ε = 0`). -/
theorem breidbartPOVM_success_gt :
    (4 / 5 : ℝ) <
      (1 / 2 : ℝ) *
        (breidbartPOVM.densityProb (bb84AvgCiphertext false) false +
          breidbartPOVM.densityProb (bb84AvgCiphertext true) true) := by
  rw [breidbartPOVM_densityProb_false, breidbartPOVM_densityProb_true]
  have hsq : (6 / 5 : ℝ) < Real.sqrt 2 := by
    have h1 : ((6 / 5 : ℝ)) ^ 2 < 2 := by norm_num
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  linarith

/-- Conversely, by Helstrom's bound, no POVM on a single ciphertext qubit with unknown uniform
basis bit `B'_i` can recover `M_i` with probability `1` (the maximum average recovery probability
is `1 / 2 + 1 / (2 √2) < 1`). -/
theorem no_exact_singleBit_recovery_without_basis (M : POVM Bool Bool) :
    (1 / 2 : ℝ) *
      (M.densityProb (bb84AvgCiphertext false) false +
        M.densityProb (bb84AvgCiphertext true) true) < 1 := by
  have hhel := Cslib.Quantum.helstrom_success_le M
    (isDensityMatrix_bb84AvgCiphertext false) (isDensityMatrix_bb84AvgCiphertext true)
  rw [traceDistance_bb84AvgCiphertext] at hhel
  have hsq : (1 : ℝ) < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hinv : (Real.sqrt 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsq
  linarith

/-- Sharp repair: mask message bit `m` with a classical pad bit `k` before BB84 basis encoding. -/
noncomputable def maskedBB84EncodeBit (m k b : Bool) : EuclideanSpace ℂ Bool :=
  bb84EncodeBit (xor m k) b

/-- Every masked BB84 qubit has unit norm. -/
theorem norm_maskedBB84EncodeBit (m k b : Bool) : ‖maskedBB84EncodeBit m k b‖ = 1 :=
  norm_bb84EncodeBit (xor m k) b

/-- Same-basis decryption of a masked BB84 qubit recovers `m` deterministically given `(k, b)`. -/
theorem maskedBB84_recover (m k b : Bool) :
    ((bb84BasisPOVM b).measure (maskedBB84EncodeBit m k b) (norm_maskedBB84EncodeBit m k b)).map
      (fun y ↦ xor y k) = PMF.pure m := by
  have hmeas :
      (bb84BasisPOVM b).measure (maskedBB84EncodeBit m k b) (norm_maskedBB84EncodeBit m k b) =
        PMF.pure (xor m k) := by
    simpa [maskedBB84EncodeBit] using bb84BasisPOVM_measure_same (xor m k) b
  rw [hmeas, PMF.pure_map]
  cases m <;> cases k <;> rfl

/-- Average density matrix of a masked BB84 ciphertext qubit over uniform `(k, b) ∈ Bool × Bool`. -/
noncomputable def maskedBB84AvgCiphertext (m : Bool) : Matrix Bool Bool ℂ :=
  (4⁻¹ : ℂ) • ∑ kb : Bool × Bool, pureState (maskedBB84EncodeBit m kb.1 kb.2)

/-- Under uniform `(k, b)`, the masked BB84 ciphertext is the maximally mixed state `½ I` for every
plaintext bit `m`. -/
theorem maskedBB84AvgCiphertext_eq (m : Bool) :
    maskedBB84AvgCiphertext m = (2⁻¹ : ℂ) • (1 : Matrix Bool Bool ℂ) := by
  ext i j
  have hstar : star ((Real.sqrt 2 : ℂ)⁻¹) = ((Real.sqrt 2 : ℂ)⁻¹) := by
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
  simp only [maskedBB84AvgCiphertext, Matrix.smul_apply, Fintype.sum_prod_type,
    Fintype.sum_bool, maskedBB84EncodeBit, Matrix.one_apply, smul_eq_mul]
  cases m <;> cases i <;> cases j <;>
    simp [bb84EncodeBit, ket0, ket1, ket_apply, ketPlus_apply, ketMinus_apply, hstar] <;>
    ring_nf <;>
    simp [c_sqrt2_sq] <;>
    norm_num

/-- **Perfect secrecy of the masked repair**: the trace distance between the `m = 0` and `m = 1`
masked BB84 ciphertext states is identically `0`. -/
theorem traceDistance_maskedBB84AvgCiphertext :
    traceDistance (maskedBB84AvgCiphertext false) (maskedBB84AvgCiphertext true) = 0 := by
  rw [maskedBB84AvgCiphertext_eq false, maskedBB84AvgCiphertext_eq true, traceDistance, sub_self,
    Matrix.traceNorm_zero, zero_div]

end Papers.arxiv_2203_10888
