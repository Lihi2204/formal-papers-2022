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

public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
public import CslibFrontier.Computability.QueryComplexity.Quantum.Search
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import CslibFrontier.Foundations.Quantum.POVM
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2203_10888.BB84Encoding

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Security Analysis: ε-Security and Grover m-Bit Security

This module formalizes Section 5.2 (Security — Theorems 3 and 4) of Samanta, Maitra, and Samadder
Chaudhury, *"Proposal for Quantum Ciphertext-Policy Attribute-Based Encryption"*
(`arXiv:2203.10888`, `main.tex:472-501`).

We build directly on `CslibFrontier`'s quantum trace distance and Kraus data-processing inequality
(`Cslib.Quantum.traceDistance`, `Cslib.Quantum.traceDistance_kraus_le`), Grover's search algorithm
(`Cslib.Quantum.grover`, `Cslib.Quantum.grover_success`), and the BBBV quantum query lower bound
(`Cslib.Quantum.card_sub_two_le`).

## Main results

* **Theorem 3 (Seed & basis-stream `ε`-security, `main.tex:488-495`)**:
  * `Papers.arxiv_2203_10888.theorem_3_guess_prob_preserved`: if BB84 yields a shared seed `B`
    with adversary guess probability `Pr(B = B_adv) ≤ ε` (`main.tex:492`), then for any injective
    stream cipher `prg`, `Pr(prg B = prg B_adv) ≤ ε`.
  * `Papers.arxiv_2203_10888.theorem_3_composable_qkd_prg_security`: composable quantum-classical
    trace-distance security — applying any deterministic stream cipher `prg : Seed → Stream` via a
    quantum-classical Kraus channel contracts trace distance (`≤ ε`) from the BB84 seed-adversary
    state `ρ_{BE}` to the basis-stream state `ρ_{B'E}`.
  * `Papers.arxiv_2203_10888.theorem_3_hybrid_distinguishing_bound`: triangle-inequality hybrid
    combining `ε_qkd`-secure QKD with an `ε_prg`-secure stream cipher.
  * `Papers.arxiv_2203_10888.theorem_3_ciphertext_ind_counterexample` and
    `Papers.arxiv_2203_10888.theorem_3_masked_ciphertext_eps_secure`: formalization-note
    counterexample (proving that literal basis-only BB84 ciphertext encoding leaks each message bit
    with Breidbart success probability `(2 + √2) / 4 > 4 / 5` and trace distance `1 / √2` even at
    `ε = 0`) together with the sharp 1-bit masked repair achieving `0` ideal trace distance and
    `≤ ε` distinguishing advantage under an `ε`-close stream.
* **Theorem 4 (`m`-bit security against Grover key search on `AES_{2m}`, `main.tex:496-501`)**:
  * `Papers.arxiv_2203_10888.theorem_4_grover_upper_bound`: Grover search over the `2 ^ (2 * m)`
    key space recovers `msk` with probability `≥ 1 - (2 ^ (2 * m))⁻¹` in at most
    `(π / 4) * 2 ^ m` queries.
  * `Papers.arxiv_2203_10888.theorem_4_grover_lower_bound`: any quantum query algorithm
    recovering every key `msk : Fin (2 ^ (2 * m))` with probability `≥ 2 / 3` requires at least
    `2 ^ m / (12 * √2)` queries (`Ω(2 ^ m)` optimality).
  * `Papers.arxiv_2203_10888.theorem_4_m_bit_security`: combined upper and lower `Θ(2 ^ m)`
    bounds for `m ≥ 1`.
-/

public section

namespace Papers.arxiv_2203_10888

open Cslib.Quantum Matrix
open scoped ComplexOrder

/-! ### Theorem 3: ε-Security of the Shared Seed and Basis Stream (`main.tex:488-495`) -/

/-- Classical key-guessing probability `Pr(B = B_adv)` under a joint distribution of `(B, B_adv)`
(`main.tex:492`). -/
noncomputable def guessProb {α : Type*} [Fintype α] (joint : PMF (α × α)) : ℝ :=
  ∑ x : α, (joint (x, x)).toReal

/-- **Theorem 3 (Classical Guess-Probability Preservation, `main.tex:492-494`)**:
if the BB84 seed `B` satisfies `Pr(B = B_adv) ≤ ε` and the stream cipher `prg : Seed → Stream`
is injective, then the derived basis streams satisfy `Pr(prg B = prg B_adv) ≤ ε`. -/
theorem theorem_3_guess_prob_preserved {Seed Stream : Type*}
    [Fintype Seed] [Fintype Stream]
    (joint : PMF (Seed × Seed)) (prg : Seed → Stream) (hprg : Function.Injective prg)
    {ε : ℝ} (hbb84 : guessProb joint ≤ ε) :
    guessProb (joint.map fun p ↦ (prg p.1, prg p.2)) ≤ ε := by
  classical
  have heq : guessProb (joint.map fun p ↦ (prg p.1, prg p.2)) = guessProb joint := by
    simp only [guessProb]
    have hdiag : ∀ y : Stream,
        (joint.map fun p ↦ (prg p.1, prg p.2)) (y, y) =
          ∑ x : Seed, if prg x = y then joint (x, x) else 0 := by
      intro y
      rw [PMF.map_apply, tsum_fintype]
      trans (∑ p : Seed × Seed, if p.1 = p.2 ∧ prg p.1 = y then joint p else 0)
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hiff : (y, y) = (prg p.1, prg p.2) ↔ p.1 = p.2 ∧ prg p.1 = y := by
          constructor
          · intro h
            have h1 : y = prg p.1 := congrArg Prod.fst h
            have h2 : y = prg p.2 := congrArg Prod.snd h
            exact ⟨hprg (h1.symm.trans h2), h1.symm⟩
          · rintro ⟨h12, h1⟩
            rw [← h12, h1]
        by_cases hc : (y, y) = (prg p.1, prg p.2)
        · have hc' := hiff.mp hc
          rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc')]
        · have hc' : ¬ (p.1 = p.2 ∧ prg p.1 = y) := fun h ↦ hc (hiff.mpr h)
          rw [ite_eq_right_of_eq_false _ _ (eq_false hc),
            ite_eq_right_of_eq_false _ _ (eq_false hc')]
      · calc
          ∑ p : Seed × Seed, (if p.1 = p.2 ∧ prg p.1 = y then joint p else 0)
              = ∑ x : Seed, ∑ z : Seed, if x = z ∧ prg x = y then joint (x, z) else 0 := by
                  rw [Fintype.sum_prod_type]
          _ = ∑ x : Seed, if prg x = y then joint (x, x) else 0 := by
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                rw [Finset.sum_eq_single x]
                · simp
                · intro z _ hzx
                  have hne : x ≠ z := Ne.symm hzx
                  simp [hne]
                · intro hx
                  exact absurd (Finset.mem_univ x) hx
    have htoReal : ∀ y : Stream,
        ((joint.map fun p ↦ (prg p.1, prg p.2)) (y, y)).toReal =
          ∑ x : Seed, if prg x = y then (joint (x, x)).toReal else 0 := by
      intro y
      rw [hdiag y, ENNReal.toReal_sum]
      · refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases h : prg x = y <;> simp [h]
      · intro x _
        by_cases h : prg x = y
        · simp [h, PMF.apply_ne_top]
        · simp [h]
    simp_rw [htoReal]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single (prg x)]
    · simp
    · intro y _ hy
      have hne : prg x ≠ y := Ne.symm hy
      simp [hne]
    · intro hx
      exact absurd (Finset.mem_univ (prg x)) hx
  rw [heq]
  exact hbb84

/-- Kraus operator mapping a classical-quantum state on `E × Seed` to `E × Stream` by applying
deterministic post-processing `f : Seed → Stream` to the classical register while acting as the
identity on the quantum eavesdropper register `E`. -/
def classicalPostprocessKraus {ι Seed Stream : Type*}
    [DecidableEq ι] [DecidableEq Seed] [DecidableEq Stream]
    (f : Seed → Stream) (x : Seed) : Matrix (ι × Stream) (ι × Seed) ℂ :=
  Matrix.of fun ⟨e', y⟩ ⟨e, x'⟩ ↦ if e' = e ∧ y = f x ∧ x' = x then 1 else 0

/-- The classical post-processing Kraus family is trace-preserving (`∑ x, K_xᴴ * K_x = 1`). -/
theorem sum_classicalPostprocessKraus_conjTranspose_mul {ι Seed Stream : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype Seed] [DecidableEq Seed]
    [Fintype Stream] [DecidableEq Stream]
    (f : Seed → Stream) :
    ∑ x : Seed, (classicalPostprocessKraus (ι := ι) f x)ᴴ *
      classicalPostprocessKraus (ι := ι) f x = 1 := by
  ext ⟨e₁, x₁⟩ ⟨e₂, x₂⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    classicalPostprocessKraus, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
  have hinner : ∀ x : Seed,
      (∑ e' : ι, ∑ y : Stream,
        star (if e' = e₁ ∧ y = f x ∧ x₁ = x then (1 : ℂ) else 0) *
          (if e' = e₂ ∧ y = f x ∧ x₂ = x then (1 : ℂ) else 0)) =
      if e₁ = e₂ ∧ x₁ = x ∧ x₂ = x then 1 else 0 := by
    intro x
    rw [Finset.sum_eq_single e₁]
    · rw [Finset.sum_eq_single (f x)]
      · by_cases h1 : x₁ = x <;> by_cases h2 : x₂ = x <;> by_cases he : e₁ = e₂ <;>
          simp [h1, h2, he]
      · intro y _ hy
        simp [hy]
      · intro h; exact absurd (Finset.mem_univ (f x)) h
    · intro e' _ he'
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      simp [he']
    · intro h; exact absurd (Finset.mem_univ e₁) h
  simp_rw [hinner]
  rw [Finset.sum_eq_single x₁]
  · by_cases h12 : (e₁, x₁) = (e₂, x₂)
    · rcases Prod.mk.inj h12 with ⟨rfl, rfl⟩
      simp
    · have hne : ¬ (e₁ = e₂ ∧ x₂ = x₁) := fun ⟨he, hx⟩ ↦ h12 (Prod.ext he hx.symm)
      simp [h12, hne]
  · intro x _ hx
    have hne : x₁ ≠ x := Ne.symm hx
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ x₁) h

/-- Applying the classical post-processing Kraus channel to a classical-quantum state
on `ι × Seed` maps the classical register through `f`. -/
noncomputable def postprocessCQ {ι Seed Stream : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype Seed] [DecidableEq Seed] [DecidableEq Stream]
    (f : Seed → Stream) (ρ : Matrix (ι × Seed) (ι × Seed) ℂ) :
    Matrix (ι × Stream) (ι × Stream) ℂ :=
  ∑ x : Seed,
    classicalPostprocessKraus (ι := ι) f x * ρ * (classicalPostprocessKraus (ι := ι) f x)ᴴ

/-- Classical post-processing preserves density matrices (`IsDensityMatrix`). -/
theorem isDensityMatrix_postprocessCQ {ι Seed Stream : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype Seed] [DecidableEq Seed]
    [Fintype Stream] [DecidableEq Stream]
    (f : Seed → Stream) {ρ : Matrix (ι × Seed) (ι × Seed) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (postprocessCQ f ρ) := by
  refine ⟨?_, ?_⟩
  · refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb ↦ ha.add hb)
      Matrix.PosSemidef.zero fun x _ ↦ ?_
    exact hρ.posSemidef.mul_mul_conjTranspose_same (classicalPostprocessKraus (ι := ι) f x)
  · simp only [postprocessCQ, Matrix.trace_sum]
    have hcyc : ∀ x : Seed,
        Matrix.trace (classicalPostprocessKraus (ι := ι) f x * ρ *
          (classicalPostprocessKraus (ι := ι) f x)ᴴ) =
        Matrix.trace ((classicalPostprocessKraus (ι := ι) f x)ᴴ *
          classicalPostprocessKraus (ι := ι) f x * ρ) := fun x ↦
      Matrix.trace_mul_cycle (classicalPostprocessKraus (ι := ι) f x) ρ
        (classicalPostprocessKraus (ι := ι) f x)ᴴ
    simp_rw [hcyc]
    rw [← Matrix.trace_sum, ← Finset.sum_mul,
      sum_classicalPostprocessKraus_conjTranspose_mul f, one_mul, hρ.trace_eq_one]

/-- **Theorem 3 (Composable Quantum-Classical `ε`-Security, `main.tex:488-495`)**:
if the BB84 seed-eavesdropper state `ρ_real` is `ε`-close in trace distance to the ideal decoupled
key state `ρ_ideal`, then expanding the classical key register through any deterministic stream
cipher `prg : Seed → Stream` produces a basis-stream state `postprocessCQ prg ρ_real` that remains
`ε`-close to `postprocessCQ prg ρ_ideal`. -/
theorem theorem_3_composable_qkd_prg_security {ι Seed Stream : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype Seed] [DecidableEq Seed]
    [Fintype Stream] [DecidableEq Stream]
    (prg : Seed → Stream)
    (ρ_real ρ_ideal : Matrix (ι × Seed) (ι × Seed) ℂ)
    {ε : ℝ} (hqkd : traceDistance ρ_real ρ_ideal ≤ ε) :
    traceDistance (postprocessCQ prg ρ_real) (postprocessCQ prg ρ_ideal) ≤ ε := by
  have hdp := Cslib.Quantum.traceDistance_kraus_le Finset.univ
    (classicalPostprocessKraus (ι := ι) prg)
    (sum_classicalPostprocessKraus_conjTranspose_mul prg) ρ_real ρ_ideal
  exact le_trans hdp hqkd

/-- **Theorem 3 (QKD + PRG Hybrid Bound, `main.tex:492-494`)**:
if `ρ_real` is `ε_qkd`-close in trace distance to `ρ_ideal` and the expanded ideal basis-stream
state `postprocessCQ prg ρ_ideal` is `ε_prg`-indistinguishable from the uniform basis-stream state
`ρ_unif` with respect to a quantum distinguisher `D : POVM Bool (ι × Stream)`, then `D`'s
distinguishing advantage between `postprocessCQ prg ρ_real` and `ρ_unif` is at most
`ε_qkd + ε_prg`. -/
theorem theorem_3_hybrid_distinguishing_bound {ι Seed Stream : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype Seed] [DecidableEq Seed]
    [Fintype Stream] [DecidableEq Stream]
    (prg : Seed → Stream)
    {ρ_real ρ_ideal : Matrix (ι × Seed) (ι × Seed) ℂ}
    {ρ_unif : Matrix (ι × Stream) (ι × Stream) ℂ}
    (hreal : IsDensityMatrix ρ_real)
    (hideal : IsDensityMatrix ρ_ideal)
    (D : POVM Bool (ι × Stream))
    {ε_qkd ε_prg : ℝ}
    (hqkd : traceDistance ρ_real ρ_ideal ≤ ε_qkd)
    (hprg : |D.densityProb (postprocessCQ prg ρ_ideal) true - D.densityProb ρ_unif true| ≤ ε_prg) :
    |D.densityProb (postprocessCQ prg ρ_real) true - D.densityProb ρ_unif true| ≤
      ε_qkd + ε_prg := by
  have hstep1 :
      |D.densityProb (postprocessCQ prg ρ_real) true -
        D.densityProb (postprocessCQ prg ρ_ideal) true| ≤ ε_qkd := by
    have hpovm := POVM.abs_sum_densityProb_sub_le_traceDistance D {true}
      (isDensityMatrix_postprocessCQ prg hreal) (isDensityMatrix_postprocessCQ prg hideal)
    simp only [Finset.sum_singleton] at hpovm
    exact le_trans hpovm (theorem_3_composable_qkd_prg_security prg ρ_real ρ_ideal hqkd)
  have htri :
      |D.densityProb (postprocessCQ prg ρ_real) true - D.densityProb ρ_unif true| ≤
        |D.densityProb (postprocessCQ prg ρ_real) true -
          D.densityProb (postprocessCQ prg ρ_ideal) true| +
        |D.densityProb (postprocessCQ prg ρ_ideal) true - D.densityProb ρ_unif true| := by
    simpa [sub_add_sub_cancel] using abs_add_le
      (D.densityProb (postprocessCQ prg ρ_real) true -
        D.densityProb (postprocessCQ prg ρ_ideal) true)
      (D.densityProb (postprocessCQ prg ρ_ideal) true - D.densityProb ρ_unif true)
  linarith

/-- **Formalization Note Counterexample (Ciphertext Indistinguishability of Literal BB84 Encoding,
`main.tex:355-360, 401-406, 488-495`)**:
for the paper's literal basis-only ciphertext encoding (`0 ↦ {|0⟩, |+⟩}`, `1 ↦ {|1⟩, |-⟩}`), even
when the basis choice `B'_i` is perfectly uniform and completely independent of the adversary
(`ε_qkd = 0`), the ciphertext trace distance between `M_i = 0` and `M_i = 1` is `1 / √2`, and the
explicit projective Breidbart-basis measurement `breidbartPOVM` distinguishes `M_i = 0` from
`M_i = 1` with success probability `(2 + √2) / 4 > 4 / 5`. Hence ciphertext indistinguishability
fails for every `ε < 1 / √2`. -/
theorem theorem_3_ciphertext_ind_counterexample {ε : ℝ} (hε : ε < (Real.sqrt 2)⁻¹) :
    ¬ (traceDistance (bb84AvgCiphertext false) (bb84AvgCiphertext true) ≤ ε) ∧
    (4 / 5 : ℝ) <
      (1 / 2 : ℝ) *
        (breidbartPOVM.densityProb (bb84AvgCiphertext false) false +
          breidbartPOVM.densityProb (bb84AvgCiphertext true) true) := by
  refine ⟨?_, breidbartPOVM_success_gt⟩
  rw [traceDistance_bb84AvgCiphertext]
  linarith

/-- **Formalization Note Sharp Repair (Masked BB84 Ciphertext `ε`-Security)**:
when each message bit `M_i` is XOR-masked with a stream bit `K_i` before BB84 basis encoding
(`maskedBB84EncodeBit`), the ideal average ciphertexts for `M_i = 0` and `M_i = 1` coincide
(`traceDistance = 0`). Consequently, if the real ciphertext states `ρ_real 0, ρ_real 1` are each
`(ε / 2)`-close in trace distance to the ideal masked state `maskedBB84AvgCiphertext m`, then
`traceDistance (ρ_real false) (ρ_real true) ≤ ε`. -/
theorem theorem_3_masked_ciphertext_eps_secure
    {ρ_real : Bool → Matrix Bool Bool ℂ} {ε : ℝ}
    (h0 : traceDistance (ρ_real false) (maskedBB84AvgCiphertext false) ≤ ε / 2)
    (h1 : traceDistance (ρ_real true) (maskedBB84AvgCiphertext true) ≤ ε / 2) :
    traceDistance (ρ_real false) (ρ_real true) ≤ ε := by
  have heq : maskedBB84AvgCiphertext false = maskedBB84AvgCiphertext true := by
    rw [maskedBB84AvgCiphertext_eq false, maskedBB84AvgCiphertext_eq true]
  have hsub :
      ρ_real false - ρ_real true =
        (ρ_real false - maskedBB84AvgCiphertext false) +
          (-(ρ_real true - maskedBB84AvgCiphertext true)) := by
    rw [heq]; abel
  have hnorm :
      (ρ_real false - ρ_real true).traceNorm ≤
        (ρ_real false - maskedBB84AvgCiphertext false).traceNorm +
          (ρ_real true - maskedBB84AvgCiphertext true).traceNorm := by
    rw [hsub]
    calc
      ((ρ_real false - maskedBB84AvgCiphertext false) +
          -(ρ_real true - maskedBB84AvgCiphertext true)).traceNorm
          ≤ (ρ_real false - maskedBB84AvgCiphertext false).traceNorm +
              (-(ρ_real true - maskedBB84AvgCiphertext true)).traceNorm :=
            Matrix.traceNorm_add_le _ _
      _ = (ρ_real false - maskedBB84AvgCiphertext false).traceNorm +
            (ρ_real true - maskedBB84AvgCiphertext true).traceNorm := by
            rw [Matrix.traceNorm_neg]
  simp only [traceDistance] at h0 h1 ⊢
  linarith

/-! ### Theorem 4: m-Bit Security Against Grover Key Search on `AES_{2m}` (`main.tex:496-501`) -/

private lemma sqrt_two_pow_two_mul (m : ℕ) :
    Real.sqrt ((2 ^ (2 * m) : ℕ) : ℝ) = (2 : ℝ) ^ m := by
  have hcast : ((2 ^ (2 * m) : ℕ) : ℝ) = ((2 : ℝ) ^ m) ^ 2 := by
    push_cast
    rw [← pow_mul, mul_comm]
  rw [hcast, Real.sqrt_sq (by positivity)]

private lemma two_le_two_pow_two_mul {m : ℕ} (hm : 1 ≤ m) : 2 ≤ 2 ^ (2 * m) := by
  have h4 : 4 ≤ 2 ^ (2 * m) := by
    calc 4 = 2 ^ (2 * 1) := by norm_num
      _ ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- **Theorem 4 (Grover Upper Bound on `AES_{2m}`, `main.tex:496-501`)**:
for any `m ≥ 1` and any master secret key `msk : Fin (2 ^ (2 * m))`, Grover's quantum search
algorithm (`Cslib.Quantum.grover`) recovers `msk` with probability at least `1 - (2 ^ (2 * m))⁻¹`
using `T = ⌊π / (4 * groverAngle (2 ^ (2 * m)))⌋₊` oracle queries, where
`T ≤ (π / 4) * 2 ^ m` (`O(√(2^{2m})) = O(2^m)`). -/
theorem theorem_4_grover_upper_bound {m : ℕ} (hm : 1 ≤ m) (msk : Fin (2 ^ (2 * m))) :
    let N := 2 ^ (2 * m)
    let T := ⌊Real.pi / (4 * groverAngle N)⌋₊
    1 - (N : ℝ)⁻¹ ≤ regProb (run (grover N) (uniform N) (marked msk) T) msk ∧
    (T : ℝ) ≤ (Real.pi / 4) * (2 : ℝ) ^ m := by
  intro N T
  obtain ⟨hprob, hT⟩ := Cslib.Quantum.grover_success (two_le_two_pow_two_mul hm) msk
  refine ⟨hprob, ?_⟩
  have hsq := sqrt_two_pow_two_mul m
  have hT' : (T : ℝ) ≤ Real.pi * ((2 : ℝ) ^ m) / 4 := by
    rw [← hsq]
    exact hT
  linarith

/-- **Theorem 4 (BBBV Quantum Query Lower Bound on `AES_{2m}`, `main.tex:496-501`)**:
for any `m ≥ 1`, any quantum query algorithm `(U, ψ₀)` with unit initial state `‖ψ₀‖ = 1` that
recovers every master secret key `msk : Fin (2 ^ (2 * m))` with probability at least `2 / 3` in
`T` queries must satisfy `(2 : ℝ) ^ m / (12 * Real.sqrt 2) ≤ T` (`Ω(2 ^ m)` optimality). -/
theorem theorem_4_grover_lower_bound {W : Type*} [Fintype W] {m : ℕ} (hm : 1 ≤ m)
    (U : ℕ → State (2 ^ (2 * m)) W →ₗᵢ[ℂ] State (2 ^ (2 * m)) W)
    {ψ₀ : State (2 ^ (2 * m)) W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (hsucc : ∀ msk : Fin (2 ^ (2 * m)),
      2 / 3 ≤ regProb (run U ψ₀ (marked msk) T) msk) :
    ((2 : ℝ) ^ m) / (12 * Real.sqrt 2) ≤ (T : ℝ) := by
  have hbbbv := Cslib.Quantum.card_sub_two_le U hψ₀ T hsucc
  have h4 : (4 : ℝ) ≤ ((2 ^ (2 * m) : ℕ) : ℝ) := by
    have hnat : 4 ≤ 2 ^ (2 * m) := by
      calc 4 = 2 ^ (2 * 1) := by norm_num
        _ ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast hnat
  have hhalf : ((2 ^ (2 * m) : ℕ) : ℝ) / 2 ≤ ((2 ^ (2 * m) : ℕ) : ℝ) - 2 := by linarith
  have hpow : ((2 ^ (2 * m) : ℕ) : ℝ) = ((2 : ℝ) ^ m) ^ 2 := by
    push_cast
    rw [← pow_mul, mul_comm]
  have hsq_le : (((2 : ℝ) ^ m) / (12 * Real.sqrt 2)) ^ 2 ≤ (T : ℝ) ^ 2 := by
    have hpos2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have h1 : (((2 : ℝ) ^ m) / (12 * Real.sqrt 2)) ^ 2 = ((2 : ℝ) ^ m) ^ 2 / 288 := by
      rw [div_pow, mul_pow, hpos2]
      norm_num
    rw [h1]
    have hle : ((2 : ℝ) ^ m) ^ 2 / 2 ≤ 144 * (T : ℝ) ^ 2 := by
      rw [← hpow]
      exact le_trans hhalf hbbbv
    linarith
  have hnonneg_lhs : 0 ≤ ((2 : ℝ) ^ m) / (12 * Real.sqrt 2) := by positivity
  have hnonneg_rhs : 0 ≤ (T : ℝ) := Nat.cast_nonneg T
  nlinarith

/-- **Theorem 4 (Combined `m`-Bit Quantum Security of `AES_{2m}` Key Storage,
`main.tex:496-501`)**:
Grover's algorithm achieves `O(2 ^ m)` key-extraction queries with success probability
`≥ 1 - 2 ^ (-2m)`, and every quantum query algorithm succeeding with probability `≥ 2 / 3` on all
keys requires `Ω(2 ^ m)` queries. -/
theorem theorem_4_m_bit_security.{u} {m : ℕ} (hm : 1 ≤ m) :
    (∀ msk : Fin (2 ^ (2 * m)),
      1 - ((2 ^ (2 * m) : ℕ) : ℝ)⁻¹ ≤
        regProb (run (grover (2 ^ (2 * m))) (uniform (2 ^ (2 * m))) (marked msk)
          ⌊Real.pi / (4 * groverAngle (2 ^ (2 * m)))⌋₊) msk ∧
      (⌊Real.pi / (4 * groverAngle (2 ^ (2 * m)))⌋₊ : ℝ) ≤ (Real.pi / 4) * (2 : ℝ) ^ m) ∧
    (∀ (W : Type u) [Fintype W] (U : ℕ → State (2 ^ (2 * m)) W →ₗᵢ[ℂ] State (2 ^ (2 * m)) W)
      (ψ₀ : State (2 ^ (2 * m)) W), ‖ψ₀‖ = 1 → ∀ T : ℕ,
      (∀ msk : Fin (2 ^ (2 * m)), 2 / 3 ≤ regProb (run U ψ₀ (marked msk) T) msk) →
      ((2 : ℝ) ^ m) / (12 * Real.sqrt 2) ≤ (T : ℝ)) :=
  ⟨fun msk ↦ theorem_4_grover_upper_bound hm msk,
   fun _ _ U _ hψ₀ T hsucc ↦ theorem_4_grover_lower_bound hm U hψ₀ T hsucc⟩

end Papers.arxiv_2203_10888
