module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Laplante, Loris Perez, Sylvie
   Tissot, Lou Vettier, "QuBOBS, interactive objects and a visual representation to explain
   quantum computing", arXiv:2211.16324, https://arxiv.org/abs/2211.16324. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Circuit.Quantum.Teleportation
public import Papers.arxiv_2211_16324.Entanglement
public import Papers.arxiv_2211_16324.Gates

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Applications: BB84 Key Exchange and Classical / Quantum Teleportation

Formalizes Section 3 (`main.tex:1049-1188`) of `arXiv:2211.16324`:

## Main definitions

* `Papers.arxiv_2211_16324.bb84State`, `bb84PostState`, `bb84OutcomeDist`,
  `bb84InterceptResendDist`: Alice's BB84 states, Bob's basis measurement, and intercept-resend
  eavesdropping (Section 3.1, `main.tex:1050-1081`).
* `Papers.arxiv_2211_16324.bernoulliPMF`, `biasedCoinSetup`, `biasedCoinAfterCNOT`: the
  classical biased-coin teleportation protocol using one shared correlated unbiased bit and
  CNOT (Section 3.2.1, `main.tex:1095-1145`).
* `Papers.arxiv_2211_16324.qubobTeleportResidual`, `qubobTeleportCorrect`: Bob's residual
  QuBOBS disk and Pauli correction after Alice's Hadamard and measurement in the 8-slice
  QuBOBS teleportation protocol (Section 3.2.2, `main.tex:1147-1187`).

## Main results

* `bb84_same_basis`, `bb84_diff_basis`, `bb84_qubob_exact`,
  `bb84_interceptResend_wrongBasis`, `bb84_interceptResend_randomBasis_discrepancy`:
  BB84 correctness on matching bases, uniform randomness on mismatched bases, exact QuBOBS
  agreement, and eavesdropper discrepancy probabilities (`main.tex:1077-1080`).
* `biasedCoin_message_uniform`, `biasedCoin_step3a_measure_zero`,
  `biasedCoin_step3b_measure_one`, `biasedCoin_teleportation_correct`: complete proof of
  classical biased-coin teleportation (`main.tex:1106-1145`).
* `quantum_teleportation`: 1:1 recall of `Cslib.Quantum.teleportation` (`main.tex:1147-1187`).
* `qubobTeleportResidual_eq_encode_condState`, `qubobTeleportResidual_totalArea`,
  `normalizeQubob_teleportResidual_eq_postMeasure`, `qubobTeleport_recovery`: exact
  interference-free correspondence between the 8-slice QuBOBS teleportation diagram and
  `Cslib.Quantum.teleportState` / `postMeasure` for every real unit qubit (`main.tex:1149-1187`).
* `joint_nonvacuity_witness`: unconditional non-degenerate joint-hypothesis witness.
-/

public section

namespace Papers.arxiv_2211_16324

open Cslib.Quantum Cslib.Quantum.Gate
open scoped ENNReal

/-! ### Section 3.1: BB84 Quantum Key Exchange (`main.tex:1050-1081`) -/

/-- Alice's BB84 qubit state `H^{basis} |bit⟩`: standard basis (`false`) gives `|0⟩, |1⟩`;
diagonal/Hadamard basis (`true`) gives `H|0⟩, H|1⟩` (Section 3.1, `main.tex:1056-1057`). -/
noncomputable def bb84State (bit basis : Bool) : EuclideanSpace ℂ Bool :=
  if basis then unitaryEquiv hadamardU (ket bit) else ket bit

/-- Every BB84 state has unit norm. -/
theorem norm_bb84State (bit basis : Bool) : ‖bb84State bit basis‖ = 1 := by
  unfold bb84State
  split_ifs
  · rw [LinearIsometryEquiv.norm_map, norm_ket]
  · exact norm_ket bit

/-- Every BB84 state has purely real amplitudes. -/
theorem isRealState_bb84State (bit basis : Bool) : IsRealState (bb84State bit basis) := by
  rw [isRealState_iff]
  intro b
  cases bit <;> cases basis <;> cases b <;>
    simp [bb84State, hadamardU_apply_ofLp, ket_apply]

/-- State on Bob's side immediately before standard-basis measurement after applying his
chosen measurement basis `H^{bobBasis}` (Section 3.1, `main.tex:1073-1076`). -/
noncomputable def bb84PostState (aliceBit aliceBasis bobBasis : Bool) : EuclideanSpace ℂ Bool :=
  if bobBasis then unitaryEquiv hadamardU (bb84State aliceBit aliceBasis)
  else bb84State aliceBit aliceBasis

/-- `bb84PostState` has unit norm. -/
theorem norm_bb84PostState (aliceBit aliceBasis bobBasis : Bool) :
    ‖bb84PostState aliceBit aliceBasis bobBasis‖ = 1 := by
  unfold bb84PostState
  split_ifs
  · rw [LinearIsometryEquiv.norm_map, norm_bb84State]
  · exact norm_bb84State aliceBit aliceBasis

/-- Measurement outcome distribution obtained by Bob in BB84. -/
noncomputable def bb84OutcomeDist (aliceBit aliceBasis bobBasis : Bool) : PMF Bool :=
  measure (bb84PostState aliceBit aliceBasis bobBasis)
    (norm_bb84PostState aliceBit aliceBasis bobBasis)

/-- Section 3.1 (`main.tex:1077-1078`): whenever Alice's preparation basis and Bob's
measurement basis coincide, Bob obtains Alice's bit with probability `1`. -/
theorem bb84_same_basis (aliceBit basis : Bool) :
    bb84OutcomeDist aliceBit basis basis = PMF.pure aliceBit := by
  ext y
  rw [bb84OutcomeDist, measure_apply, PMF.pure_apply]
  have hpost : bb84PostState aliceBit basis basis = ket aliceBit := by
    cases basis
    · rfl
    · simp only [bb84PostState, bb84State, ↓reduceIte, ← unitaryEquiv_mul, hadamardU_mul_self,
        unitaryEquiv_one]
  rw [hpost, ket_apply]
  split_ifs <;> simp

/-- Section 3.1: whenever Alice's and Bob's bases differ, Bob's outcome is uniformly random
over `{false, true}`. -/
theorem bb84_diff_basis (aliceBit aliceBasis bobBasis : Bool) (hdiff : aliceBasis ≠ bobBasis) :
    bb84OutcomeDist aliceBit aliceBasis bobBasis = Cslib.Probability.PMF.uniformOfFintype Bool := by
  ext y
  rw [bb84OutcomeDist, measure_apply, Cslib.Probability.PMF.uniformOfFintype_apply,
    Fintype.card_bool, Nat.cast_ofNat]
  have hpost : bb84PostState aliceBit aliceBasis bobBasis =
    unitaryEquiv hadamardU (ket aliceBit) := by
    cases aliceBasis <;> cases bobBasis
    · exact (hdiff rfl).elim
    · rfl
    · rfl
    · exact (hdiff rfl).elim
  rw [hpost, hadamardU_apply_ofLp]
  have hnorm_sq : ‖((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      ((ket aliceBit).ofLp false + (if y then -1 else 1) * (ket aliceBit).ofLp true))‖ ^ 2 =
      1 / 2 := by
    cases aliceBit <;> cases y <;>
      simp [ket_apply, Complex.norm_real, Real.norm_eq_abs, inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hnorm_sq, one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
    ENNReal.ofReal_ofNat]

/-- Exact QuBOBS fidelity for BB84 (Section 2.4 & Section 3.1, `main.tex:956-957, 1056-1078`):
applying the QuBOBS Hadamard rule (when `bobBasis = true`) reproduces `encodeQubob` of Bob's
post-basis state identically on all 8 combinations of `(aliceBit, aliceBasis, bobBasis)`. -/
theorem bb84_qubob_exact (aliceBit aliceBasis bobBasis : Bool) :
    (if bobBasis then
      normalizeQubob (combineSlices (applyGateQubob hadamardReal
        (encodeQubob (bb84State aliceBit aliceBasis))))
    else encodeQubob (bb84State aliceBit aliceBasis)) =
      encodeQubob (bb84PostState aliceBit aliceBasis bobBasis) := by
  cases bobBasis
  · rfl
  · simp only [↓reduceIte, bb84PostState]
    have hreal := isRealState_bb84State aliceBit aliceBasis
    have hnorm := norm_bb84State aliceBit aliceBasis
    rw [← realQubit_of_isRealState hreal]
    have hsq : ((bb84State aliceBit aliceBasis).ofLp false).re ^ 2 +
        ((bb84State aliceBit aliceBasis).ofLp true).re ^ 2 = 1 := by
      have h := hreal.norm_sq_eq_sum
      rw [hnorm, one_pow, Fintype.sum_bool] at h
      linarith
    rw [normalizeQubob_hadamard_eq_iff hsq]
    cases aliceBit <;> cases aliceBasis
    · right; left; simp [bb84State, ket_apply]
    · right; right
      simp [bb84State, hadamardU_apply_ofLp, ket_apply]
    · left; simp [bb84State, ket_apply]
    · right; right
      simp [bb84State, hadamardU_apply_ofLp, ket_apply]

/-- Bob's outcome distribution in BB84 when an eavesdropper Eve performs an intercept-resend
attack in basis `eveBasis` (Section 3.1, `main.tex:1079-1080`). -/
noncomputable def bb84InterceptResendDist (aliceBit aliceBasis eveBasis bobBasis : Bool) :
    PMF Bool :=
  (bb84OutcomeDist aliceBit aliceBasis eveBasis).bind fun eveBit ↦
    bb84OutcomeDist eveBit eveBasis bobBasis

/-- Section 3.1 (`main.tex:1079-1080`): when Alice and Bob share the same basis but Eve
intercepts in the opposite basis, Bob's outcome is uniformly random (giving a `1/2`
discrepancy probability). -/
theorem bb84_interceptResend_wrongBasis (aliceBit basis eveBasis : Bool) (hdiff : basis ≠
    eveBasis) :
    bb84InterceptResendDist aliceBit basis eveBasis basis =
      Cslib.Probability.PMF.uniformOfFintype Bool := by
  ext y
  simp only [bb84InterceptResendDist, PMF.bind_apply, bb84_diff_basis aliceBit basis eveBasis hdiff,
    bb84_diff_basis _ eveBasis basis hdiff.symm, Cslib.Probability.PMF.uniformOfFintype_apply,
    Fintype.card_bool, Nat.cast_ofNat, tsum_fintype, Fintype.sum_bool]
  rw [← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- Averaging over a uniformly random eavesdropper basis `eveBasis`, an intercept-resend
attack causes a discrepancy `!aliceBit` on matching Alice/Bob bases with probability `1/4`. -/
theorem bb84_interceptResend_randomBasis_discrepancy (aliceBit basis : Bool) :
    ((Cslib.Probability.PMF.uniformOfFintype Bool).bind fun eveBasis ↦
        bb84InterceptResendDist aliceBit basis eveBasis basis) (!aliceBit) = (4 : ℝ≥0∞)⁻¹ := by
  simp only [PMF.bind_apply, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool,
    Nat.cast_ofNat, tsum_fintype, Fintype.sum_bool]
  have hsame : bb84InterceptResendDist aliceBit basis basis basis (!aliceBit) = 0 := by
    simp [bb84InterceptResendDist, bb84_same_basis]
  have hne : bb84InterceptResendDist aliceBit basis (!basis) basis (!aliceBit) = (2 : ℝ≥0∞)⁻¹ := by
    rw [bb84_interceptResend_wrongBasis aliceBit basis (!basis) (by cases basis <;> decide)]
    simp [Cslib.Probability.PMF.uniformOfFintype_apply]
  cases basis
  · simp only [Bool.not_false] at hne
    rw [hsame, hne, mul_zero, add_zero]
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  · simp only [Bool.not_true] at hne
    rw [hsame, hne, mul_zero, zero_add]
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num

/-! ### Section 3.2.1: Classical Teleportation of a Biased Coin (`main.tex:1095-1145`) -/

/-- A biased coin PMF on `Bool` returning `false` (blue/0) with probability `p` and `true`
(orange/1) with probability `1 - p`. -/
noncomputable def bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  ⟨fun b ↦ if b then ENNReal.ofReal (1 - p) else ENNReal.ofReal p, by
    have hsum : (∑ b : Bool, if b then ENNReal.ofReal (1 - p) else ENNReal.ofReal p) = 1 := by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add (by linarith) hp0]
      norm_num
    rw [← hsum]
    exact hasSum_fintype _⟩

/-- Value of `bernoulliPMF p` at `false` (`0`) is `ENNReal.ofReal p`. -/
@[simp]
theorem bernoulliPMF_false (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliPMF p hp0 hp1 false = ENNReal.ofReal p := by rfl

/-- Value of `bernoulliPMF p` at `true` (`1`) is `ENNReal.ofReal (1 - p)`. -/
@[simp]
theorem bernoulliPMF_true (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliPMF p hp0 hp1 true = ENNReal.ofReal (1 - p) := by rfl

/-- Step 1 (Setup) of classical biased-coin teleportation (Section 3.2.1, `main.tex:1097-1104`):
`((aliceOuter, aliceInner), bob)` where `(aliceOuter, bob)` is a shared maximally correlated
unbiased coin `(e, e)` and `aliceInner` is an independent biased coin with distribution
`bernoulliPMF p`. -/
noncomputable def biasedCoinSetup (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF ((Bool × Bool) × Bool) :=
  (Cslib.Probability.PMF.uniformOfFintype Bool).bind fun e ↦
    (bernoulliPMF p hp0 hp1).map fun c ↦ ((e, c), e)

/-- Step 2 (CNOT) of classical biased-coin teleportation (Section 3.2.1, `main.tex:1106-1107`):
Alice applies CNOT with her inner coin as control and her outer coin as target. -/
noncomputable def biasedCoinAfterCNOT (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF ((Bool × Bool) × Bool) :=
  (biasedCoinSetup p hp0 hp1).map fun x ↦ ((x.1.1 ^^ x.1.2, x.1.2), x.2)

private theorem biasedCoinAfterCNOT_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (m c b : Bool) :
    biasedCoinAfterCNOT p hp0 hp1 ((m, c), b) =
      if m = (b ^^ c) then (2 : ℝ≥0∞)⁻¹ * bernoulliPMF p hp0 hp1 c else 0 := by
  simp only [biasedCoinAfterCNOT, biasedCoinSetup, PMF.map_apply, PMF.bind_apply,
    Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
    tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool]
  cases m <;> cases c <;> cases b <;> simp

private theorem biasedCoin_msg_bob_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m b : Bool) :
    ((biasedCoinAfterCNOT p hp0 hp1).map fun x ↦ (x.1.1, x.2)) (m, b) =
      (2 : ℝ≥0∞)⁻¹ * bernoulliPMF p hp0 hp1 (m ^^ b) := by
  simp only [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool,
    biasedCoinAfterCNOT_apply]
  cases m <;> cases b <;> simp

/-- Section 3.2.1 (`main.tex:1145`): Alice's measurement outcome on her outer bit is a
uniformly random unbiased coin flip, independent of the coin bias `p`. -/
theorem biasedCoin_message_uniform (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (biasedCoinAfterCNOT p hp0 hp1).map (fun x ↦ x.1.1) =
      Cslib.Probability.PMF.uniformOfFintype Bool := by
  ext m
  have hcomp : ((biasedCoinAfterCNOT p hp0 hp1).map fun x ↦ x.1.1) m =
      ∑ b : Bool, ((biasedCoinAfterCNOT p hp0 hp1).map fun x ↦ (x.1.1, x.2)) (m, b) := by
    have hmap : (biasedCoinAfterCNOT p hp0 hp1).map (fun x ↦ x.1.1) =
        ((biasedCoinAfterCNOT p hp0 hp1).map fun x ↦ (x.1.1, x.2)).map Prod.fst := by
      rw [PMF.map_comp]
      rfl
    rw [hmap, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    simp
  rw [hcomp, Fintype.sum_bool, biasedCoin_msg_bob_apply, biasedCoin_msg_bob_apply,
    Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ← mul_add]
  have hsum : bernoulliPMF p hp0 hp1 (m ^^ true) + bernoulliPMF p hp0 hp1 (m ^^ false) = 1 := by
    cases m
    · simp only [Bool.false_xor, bernoulliPMF_true, bernoulliPMF_false]
      rw [← ENNReal.ofReal_add (by linarith) hp0]
      norm_num
    · simp only [Bool.true_xor, Bool.not_true, Bool.not_false, bernoulliPMF_false,
        bernoulliPMF_true]
      rw [← ENNReal.ofReal_add hp0 (by linarith)]
      norm_num
  rw [hsum, mul_one]

/-- Section 3.2.1, Step 3a (`main.tex:1111, 1142`): conditioned on Alice measuring `0` (`false`),
Bob's coin already has the exact bias `bernoulliPMF p`. -/
theorem biasedCoin_step3a_measure_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    ((biasedCoinAfterCNOT p hp0 hp1).map fun x ↦ (x.1.1, x.2)) (false, b) /
      ((biasedCoinAfterCNOT p hp0 hp1).map fun x ↦ x.1.1) false =
      bernoulliPMF p hp0 hp1 b := by
  rw [biasedCoin_msg_bob_apply, biasedCoin_message_uniform,
    Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
    Bool.false_xor, div_eq_mul_inv, mul_comm (2⁻¹ : ℝ≥0∞), mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]

/-- Section 3.2.1, Step 3b (`main.tex:1112-1113, 1143`): conditioned on Alice measuring `1`
(`true`), flipping Bob's coin recovers the exact bias `bernoulliPMF p`. -/
theorem biasedCoin_step3b_measure_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    ((biasedCoinAfterCNOT p hp0 hp1).map fun x ↦ (x.1.1, !x.2)) (true, b) /
      ((biasedCoinAfterCNOT p hp0 hp1).map fun x ↦ x.1.1) true =
      bernoulliPMF p hp0 hp1 b := by
  have hflip : ((biasedCoinAfterCNOT p hp0 hp1).map fun x ↦ (x.1.1, !x.2)) (true, b) =
      ((biasedCoinAfterCNOT p hp0 hp1).map fun x ↦ (x.1.1, x.2)) (true, !b) := by
    have hcomp : (biasedCoinAfterCNOT p hp0 hp1).map (fun x ↦ (x.1.1, !x.2)) =
        ((biasedCoinAfterCNOT p hp0 hp1).map fun x ↦ (x.1.1, x.2)).map
          (fun y : Bool × Bool ↦ (y.1, !y.2)) := by
      rw [PMF.map_comp]
      rfl
    rw [hcomp, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool,
      Fintype.sum_bool, Fintype.sum_bool]
    cases b <;> simp
  rw [hflip, biasedCoin_msg_bob_apply, biasedCoin_message_uniform,
    Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
    Bool.true_xor, Bool.not_not, div_eq_mul_inv, mul_comm (2⁻¹ : ℝ≥0∞), mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]

/-- End-to-end correctness of classical biased-coin teleportation (Section 3.2.1,
`main.tex:1144-1145`): after Bob flips his bit iff Alice sends `1`, Bob's output has the exact
distribution `bernoulliPMF p` and is independent of Alice's transmitted uniform bit. -/
theorem biasedCoin_teleportation_correct (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((biasedCoinAfterCNOT p hp0 hp1).map fun x ↦ (x.1.1, x.1.1 ^^ x.2)) =
      (Cslib.Probability.PMF.uniformOfFintype Bool).bind fun m ↦
        (bernoulliPMF p hp0 hp1).map fun b ↦ (m, b) := by
  ext ⟨m, b⟩
  have hcomp : (biasedCoinAfterCNOT p hp0 hp1).map (fun x ↦ (x.1.1, x.1.1 ^^ x.2)) =
      ((biasedCoinAfterCNOT p hp0 hp1).map fun x ↦ (x.1.1, x.2)).map
        (fun y : Bool × Bool ↦ (y.1, y.1 ^^ y.2)) := by
    rw [PMF.map_comp]
    rfl
  rw [hcomp, PMF.map_apply, PMF.bind_apply, tsum_fintype, tsum_fintype, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, biasedCoin_msg_bob_apply]
  simp only [PMF.map_apply, tsum_fintype, Fintype.sum_bool,
    Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
  cases m <;> cases b <;> simp

/-! ### Section 3.2.2: Full Quantum Teleportation & QuBOBS 8-Slice Correspondence -/

/-- Full quantum teleportation theorem (Section 3.2.2, `main.tex:1147-1187`): recalled 1:1
from `Cslib.Quantum.teleportation` (`CslibFrontier.Computability.Circuit.Quantum.Teleportation`)
for every unit-norm complex single-qubit state `ψ`. -/
theorem quantum_teleportation (ψ : EuclideanSpace ℂ Bool) (hψ : ‖ψ‖ = 1) :
    (measure (teleportState ψ) ((norm_teleportState ψ).trans hψ)).map Prod.fst =
        Cslib.Probability.PMF.uniformOfFintype (Bool × Bool) ∧
      ∀ a b : Bool,
        unitaryEquiv (teleportCorrection a b) (postMeasure (a, b) (teleportState ψ)) = ψ :=
  Cslib.Quantum.teleportation ψ hψ

/-- Bob's unnormalized residual QuBOBS disk after Step 3' (Hadamard on Alice's inner qubit) and
Alice's measurement outcome `(mOuter, mInner)` (Section 3.2.2, Figures 12–13,
`main.tex:1149-1186`). -/
noncomputable def qubobTeleportResidual (q : Qubob) (mOuter mInner : Bool) : Qubob :=
  match mOuter, mInner with
  | false, false => ⟨q.blue / 4, q.orange / 4⟩
  | false, true => ⟨q.blue / 4, -(q.orange / 4)⟩
  | true, false => ⟨q.orange / 4, q.blue / 4⟩
  | true, true => ⟨-(q.orange / 4), q.blue / 4⟩

/-- Bob's Pauli correction on a QuBOBS disk for Alice's measurement outcome `(mOuter, mInner)`:
flip colors (`X`) if `mOuter = true`, then flip the sign of orange (`Z`) if `mInner = true`
(Section 3.2.2, `main.tex:1184-1186`). -/
def qubobTeleportCorrect (mOuter mInner : Bool) (q : Qubob) : Qubob :=
  let q1 : Qubob := if mOuter then ⟨q.orange, q.blue⟩ else q
  if mInner then ⟨q1.blue, -q1.orange⟩ else q1

/-- Outcome `00` residual disk (Figure 13, `main.tex:1168-1169`). -/
@[simp] theorem qubobTeleportResidual_false_false (q : Qubob) :
    qubobTeleportResidual q false false = ⟨q.blue / 4, q.orange / 4⟩ := by rfl

/-- Outcome `01` residual disk (Figure 13, `main.tex:1170-1171`). -/
@[simp] theorem qubobTeleportResidual_false_true (q : Qubob) :
    qubobTeleportResidual q false true = ⟨q.blue / 4, -(q.orange / 4)⟩ := by rfl

/-- Outcome `10` residual disk (Figure 13, `main.tex:1173-1174`). -/
@[simp] theorem qubobTeleportResidual_true_false (q : Qubob) :
    qubobTeleportResidual q true false = ⟨q.orange / 4, q.blue / 4⟩ := by rfl

/-- Outcome `11` residual disk (Figure 13, `main.tex:1175-1176`). -/
@[simp] theorem qubobTeleportResidual_true_true (q : Qubob) :
    qubobTeleportResidual q true true = ⟨-(q.orange / 4), q.blue / 4⟩ := by rfl

/-- Outcome `00` correction is the identity (`main.tex:1184-1186`). -/
@[simp] theorem qubobTeleportCorrect_false_false (q : Qubob) :
    qubobTeleportCorrect false false q = q := by rfl

/-- Outcome `01` correction flips the sign of orange (`Z`, `main.tex:1184-1186`). -/
@[simp] theorem qubobTeleportCorrect_false_true (q : Qubob) :
    qubobTeleportCorrect false true q = ⟨q.blue, -q.orange⟩ := by rfl

/-- Outcome `10` correction swaps blue and orange (`X`, `main.tex:1184-1186`). -/
@[simp] theorem qubobTeleportCorrect_true_false (q : Qubob) :
    qubobTeleportCorrect true false q = ⟨q.orange, q.blue⟩ := by rfl

/-- Outcome `11` correction swaps blue and orange and flips the sign of orange (`Z ∘ X`,
`main.tex:1184-1186`). -/
@[simp] theorem qubobTeleportCorrect_true_true (q : Qubob) :
    qubobTeleportCorrect true true q = ⟨q.orange, -q.blue⟩ := by rfl

/-- Interference-free 8-slice QuBOBS correspondence (Section 3.2.2, `main.tex:1149-1187`):
for every real single-qubit state `ψ` and every Alice measurement outcome `(mOuter, mInner)`,
Bob's unnormalized QuBOBS residual disk equals `encodeQubob` of the exact unnormalized quantum
conditional state `Cslib.Quantum.condState (mInner, mOuter) (teleportState ψ)`. -/
theorem qubobTeleportResidual_eq_encode_condState {ψ : EuclideanSpace ℂ Bool}
    (hψ : IsRealState ψ) (mOuter mInner : Bool) :
    qubobTeleportResidual (encodeQubob ψ) mOuter mInner =
      encodeQubob (condState (mInner, mOuter) (teleportState ψ)) := by
  have hre : ∀ (a b c : Bool),
      ((condState (a, b) (teleportState ψ)).ofLp c).re =
        (1 / 2 : ℝ) * ((if a && (b ^^ c) then -1 else 1) * (ψ.ofLp (b ^^ c)).re) := by
    intro a b c
    rw [condState_apply, teleportState_apply, ← hψ.coe_re (b ^^ c)]
    cases a <;> cases b <;> cases c <;> simp
  have hsq_half : ∀ r : ℝ, signedSq ((1 / 2 : ℝ) * r) = signedSq r / 4 := by
    intro r
    rw [signedSq_mul, signedSq_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    ring
  cases mOuter <;> cases mInner <;>
    ext <;>
    simp only [qubobTeleportResidual, encodeQubob_blue, encodeQubob_orange, hre, Bool.false_bne,
      Bool.true_bne, Bool.and_false, Bool.and_true, Bool.not_false, Bool.not_true, ↓reduceIte,
      Bool.false_eq_true, one_mul, neg_one_mul, mul_neg, signedSq_neg, hsq_half]

/-- Uniform slice area in QuBOBS teleportation: for every normalized QuBOBS disk `q` and every
measurement outcome `(mOuter, mInner)`, Bob's unnormalized residual disk has total area `1/4`
(matching the uniform `1/4` probability of each outcome). -/
theorem qubobTeleportResidual_totalArea {q : Qubob} (hq : q.IsNormalized)
    (mOuter mInner : Bool) :
    (qubobTeleportResidual q mOuter mInner).totalArea = 1 / 4 := by
  have hnorm : |q.blue| + |q.orange| = 1 := by
    rw [← Qubob.totalArea_eq, ← Qubob.isNormalized_iff]
    exact hq
  cases mOuter <;> cases mInner <;>
    simp only [qubobTeleportResidual, Qubob.totalArea_mk, abs_neg, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)] <;>
    linarith

/-- Renormalized residual QuBOBS correspondence (Section 3.2.2, `main.tex:1166-1187`):
renormalizing Bob's residual QuBOBS disk reproduces `encodeQubob` of the exact post-measurement
quantum state `Cslib.Quantum.postMeasure (mInner, mOuter) (teleportState ψ)`. -/
theorem normalizeQubob_teleportResidual_eq_postMeasure {ψ : EuclideanSpace ℂ Bool}
    (hψ : IsRealState ψ) (hnorm : ‖ψ‖ = 1) (mOuter mInner : Bool) :
    normalizeQubob (qubobTeleportResidual (encodeQubob ψ) mOuter mInner) =
      encodeQubob (postMeasure (mInner, mOuter) (teleportState ψ)) := by
  have htot := qubobTeleportResidual_totalArea (isNormalized_encodeQubob hψ hnorm) mOuter mInner
  have hres := qubobTeleportResidual_eq_encode_condState hψ mOuter mInner
  have hnc : ‖condState (mInner, mOuter) (teleportState ψ)‖ = 1 / 2 := by
    rw [norm_condState_teleportState, hnorm]
  have hre : ∀ b : Bool,
      ((((1 / 2 : ℝ)⁻¹ : ℝ) : ℂ) * (condState (mInner, mOuter) (teleportState ψ)).ofLp b).re =
        2 * ((condState (mInner, mOuter) (teleportState ψ)).ofLp b).re := by
    intro b
    have hinv : ((1 / 2 : ℝ)⁻¹ : ℝ) = 2 := by norm_num
    rw [hinv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ext
  · rw [normalizeQubob_blue, htot, hres, encodeQubob_blue, encodeQubob_blue, postMeasure_def, hnc]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hre, signedSq_mul,
      signedSq_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  · rw [normalizeQubob_orange, htot, hres, encodeQubob_orange, encodeQubob_orange,
      postMeasure_def, hnc]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hre, signedSq_mul,
      signedSq_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ring

/-- End-to-end QuBOBS teleportation recovery (Section 3.2.2, `main.tex:1182-1187`): for every
normalized QuBOBS disk `q` and all four measurement outcomes `(mOuter, mInner)`, renormalizing
Bob's residual disk and applying Bob's Pauli correction recovers `q` identically. -/
theorem qubobTeleport_recovery {q : Qubob} (hq : q.IsNormalized) (mOuter mInner : Bool) :
    qubobTeleportCorrect mOuter mInner
      (normalizeQubob (qubobTeleportResidual q mOuter mInner)) = q := by
  have htot := qubobTeleportResidual_totalArea hq mOuter mInner
  cases mOuter <;> cases mInner <;>
    · ext
      · simp only [qubobTeleportCorrect, ↓reduceIte, Bool.false_eq_true, normalizeQubob_blue,
          normalizeQubob_orange, htot]
        simp [qubobTeleportResidual]
      · simp only [qubobTeleportCorrect, ↓reduceIte, Bool.false_eq_true, normalizeQubob_blue,
          normalizeQubob_orange, htot]
        simp [qubobTeleportResidual]

/-- Figures 12–13 (`fig:H`, `fig:M`, `main.tex:1153-1180`) concrete witness for `(72/100, 28/100)`:
all four measurement outcomes recover `(72/100, 28/100)` after renormalization and correction. -/
theorem fig_teleportation_example (mOuter mInner : Bool) :
    let q : Qubob := ⟨72 / 100, 28 / 100⟩
    qubobTeleportCorrect mOuter mInner
      (normalizeQubob (qubobTeleportResidual q mOuter mInner)) = q :=
  qubobTeleport_recovery (by rw [Qubob.isNormalized_iff, Qubob.totalArea_mk]; norm_num)
    mOuter mInner

/-! ### Non-degenerate joint-hypothesis non-vacuity witness -/

/-- Unconditional non-degenerate joint-hypothesis witness showing that all main definitions
and hypotheses (`IsRealState`, unit norm, `Qubob.IsNormalized`, Fréchet–Hoeffding angle
bounds, and nonvanishing `condState`) are jointly inhabited on concrete non-basis,
negative-phase, and entangled states. -/
theorem joint_nonvacuity_witness :
    let ψ₁ := realQubit (3 / 5) (-(4 / 5))
    let ψ₂ := realTwoQubit (1 / 2) (1 / 2) (-(1 / 2)) (1 / 2)
    IsRealState ψ₁ ∧
      ‖ψ₁‖ = 1 ∧
      (encodeQubob ψ₁).IsNormalized ∧
      encodeQubob ψ₁ = ⟨9 / 25, -(16 / 25)⟩ ∧
      IsRealState ψ₂ ∧
      ‖ψ₂‖ = 1 ∧
      condState false ψ₂ ≠ 0 ∧
      condState true ψ₂ ≠ 0 := by
  intro ψ₁ ψ₂
  refine ⟨isRealState_realQubit _ _, ?_, ?_, ?_, isRealState_realTwoQubit _ _ _ _, ?_, ?_, ?_⟩
  · rw [norm_realQubit_eq_one_iff]; norm_num
  · apply isNormalized_encodeQubob (isRealState_realQubit _ _)
    rw [norm_realQubit_eq_one_iff]; norm_num
  · rw [encodeQubob_realQubit]
    have h1 : signedSq (3 / 5 : ℝ) = 9 / 25 := by
      rw [signedSq_of_nonneg (by norm_num)]; norm_num
    have h2 : signedSq (-(4 / 5 : ℝ)) = -(16 / 25) := by
      rw [signedSq_of_nonpos (by norm_num)]; norm_num
    rw [h1, h2]
  · rw [norm_realTwoQubit_eq_one_iff]; norm_num
  · intro heq
    have h := congrArg (fun v ↦ v.ofLp false) heq
    simp [condState_apply, ψ₂] at h
  · intro heq
    have h := congrArg (fun v ↦ v.ofLp false) heq
    simp [condState_apply, ψ₂] at h

end Papers.arxiv_2211_16324
