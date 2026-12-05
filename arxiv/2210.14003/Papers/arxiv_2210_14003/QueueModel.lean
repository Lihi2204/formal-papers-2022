module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan-Xia Chang, Quan-Lin Li, Qing Wang,
   Xing-Shuo Song, "Dynamic Practical Byzantine Fault Tolerance and Its Blockchain System: A
   Large-Scale Markov Modeling", arXiv:2210.14003 (v1), https://arxiv.org/abs/2210.14003.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14003.VotingProcess
public import Papers.arxiv_2210_14003.Errata
public import PaperLib.Probability.Queueing.QuasiBirthDeath
public import PaperLib.Probability.Queueing.QbdRateMatrix
public import PaperLib.Probability.MarkovChain.PositiveRecurrence

import PaperLib.LinearAlgebra.Matrix.MMatrixInverse
import TauCeti.Probability.Kernel.Invariance

/-!
# Blockchain Transaction-Pool Queue: QBD Generator, Phase Drift, and Necessity of Stability

Formalizes the transaction-pool queueing model in Section 5 of Chang, Li, Wang, and Song
(`arXiv:2210.14003v1`) under standard Lean axioms: `QueueParams` and `coupledQueueParams`; the
flat generator `queueFlatGen` (Fig. 6) and block-tridiagonal QBD generator `queueQBD` (Eq. (15))
identified via `queueStateEquiv`; the cyclic phase generator `queuePhaseGen` with uniform
stationary vector `queuePhaseStatVec` and Neuts mean-drift equivalence `queueMeanDrift_lt_iff`;
the uniformized Markov kernel `queueKernel`, its irreducibility and balance equivalence
`invariant_queueKernel_iff_balance`, cut-balance flow conservation
`queue_flow_conservation_of_invariant`, and Theorem 2 necessity
`isSubcriticalQueue_of_isPositiveRecurrent`.
-/

public section

namespace Papers.arxiv_2210_14003

open Filter Finset Matrix MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal

section QueueParameters

/-- Parameters of the blockchain transaction-pool queue: arrival rate `lam`, block-pegging
service rate `r1`, orphan-rollback rate `r2`, and block capacity `b`. -/
@[ext] structure QueueParams where
  /-- Transaction arrival rate `λ > 0`. -/
  lam : ℝ
  /-- Block-pegging service rate `r₁ > 0`. -/
  r1 : ℝ
  /-- Orphan-rollback arrival rate `r₂ > 0`. -/
  r2 : ℝ
  /-- Maximum number of transactions per block `b ≥ 1`. -/
  b : ℕ

/-- Positivity and capacity validity conditions on `QueueParams`. -/
@[expose] def IsValidQueueParams (qp : QueueParams) : Prop :=
  0 < qp.lam ∧ 0 < qp.r1 ∧ 0 < qp.r2 ∧ 1 ≤ qp.b
/-- Definitional characterization of `IsValidQueueParams`. -/
theorem isValidQueueParams_def (qp : QueueParams) :
    IsValidQueueParams qp ↔ 0 < qp.lam ∧ 0 < qp.r1 ∧ 0 < qp.r2 ∧ 1 ≤ qp.b := Iff.rfl

/-- Subcriticality (negative drift) condition `λ + r₂ b < r₁ b` for the blockchain queue. -/
@[expose] def IsSubcriticalQueue (qp : QueueParams) : Prop :=
  qp.lam + qp.r2 * (qp.b : ℝ) < qp.r1 * (qp.b : ℝ)
/-- Definitional characterization of `IsSubcriticalQueue`. -/
theorem isSubcriticalQueue_def (qp : QueueParams) :
    IsSubcriticalQueue qp ↔ qp.lam + qp.r2 * (qp.b : ℝ) < qp.r1 * (qp.b : ℝ) := Iff.rfl

/-- Queue parameters coupled to a valid dynamic PBFT voting process. -/
@[expose] noncomputable def coupledQueueParams {vp : VotingParams} (hvp : IsValidVotingParams vp)
    (lam : ℝ) (b : ℕ) : QueueParams :=
  ⟨lam, blockPegRate hvp, orphanRollbackRate hvp, b⟩
/-- Definitional equation for `coupledQueueParams`. -/
theorem coupledQueueParams_def {vp : VotingParams} (hvp : IsValidVotingParams vp)
    (lam : ℝ) (b : ℕ) :
    coupledQueueParams hvp lam b = ⟨lam, blockPegRate hvp, orphanRollbackRate hvp, b⟩ := rfl
/-- A coupled queue parameter tuple is valid whenever `0 < lam` and `1 ≤ b`. -/
theorem isValidQueueParams_coupled {vp : VotingParams} (hvp : IsValidVotingParams vp)
    {lam : ℝ} (hlam : 0 < lam) {b : ℕ} (hb : 1 ≤ b) :
    IsValidQueueParams (coupledQueueParams hvp lam b) :=
  ⟨hlam, blockPegRate_pos hvp, orphanRollbackRate_pos hvp, hb⟩

/-- Canonical concrete queue parameters witnessing non-vacuity and subcriticality. -/
@[expose] noncomputable def defaultQueueParams : QueueParams := ⟨1, 2, 1 / 2, 2⟩
/-- `defaultQueueParams` satisfies `IsValidQueueParams`. -/
theorem isValidQueueParams_default : IsValidQueueParams defaultQueueParams := by
  simp only [IsValidQueueParams, defaultQueueParams]; norm_num
/-- `defaultQueueParams` satisfies `IsSubcriticalQueue`. -/
theorem isSubcriticalQueue_default : IsSubcriticalQueue defaultQueueParams := by
  simp only [IsSubcriticalQueue, defaultQueueParams]; norm_num

/-- Strict positivity `0 < qp.b` from `IsValidQueueParams qp`. -/
theorem queueParams_b_pos {qp : QueueParams} (hqp : IsValidQueueParams qp) : 0 < qp.b :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one hqp.2.2.2
/-- Nonemptiness of the phase space `Fin qp.b` for valid queue parameters. -/
theorem nonempty_fin_queueB {qp : QueueParams} (hqp : IsValidQueueParams qp) :
    Nonempty (Fin qp.b) := ⟨⟨0, queueParams_b_pos hqp⟩⟩

end QueueParameters

section FlatAndBlockQBD

/-- Flat continuous-time generator `T` on `ℕ` for the blockchain transaction-pool queue. -/
def queueFlatGen (qp : QueueParams) (i j : ℕ) : ℝ :=
  (if i = j then (if i < qp.b then -(qp.lam + qp.r2) else -(qp.lam + qp.r2 + qp.r1)) else 0) +
    (if j = i + 1 then qp.lam else 0) + (if j = i + qp.b then qp.r2 else 0) +
    (if qp.b ≤ i ∧ j + qp.b = i then qp.r1 else 0)
/-- Entrywise evaluation of `queueFlatGen`. -/
@[simp] theorem queueFlatGen_apply (qp : QueueParams) (i j : ℕ) :
    queueFlatGen qp i j =
      (if i = j then (if i < qp.b then -(qp.lam + qp.r2) else -(qp.lam + qp.r2 + qp.r1)) else 0) +
        (if j = i + 1 then qp.lam else 0) + (if j = i + qp.b then qp.r2 else 0) +
        (if qp.b ≤ i ∧ j + qp.b = i then qp.r1 else 0) := by rfl

/-- Boundary diagonal block `B₁⁽⁰⁾` of the queue QBD generator. -/
def queueB10 (qp : QueueParams) : Matrix (Fin qp.b) (Fin qp.b) ℝ := queueIdleDiag qp.b qp.lam qp.r2
/-- Entrywise evaluation of `queueB10`. -/
@[simp] theorem queueB10_apply (qp : QueueParams) (a c : Fin qp.b) :
    queueB10 qp a c =
      if a = c then -(qp.lam + qp.r2) else if c.val = a.val + 1 then qp.lam else 0 := by
  exact queueIdleDiag_apply qp.b qp.lam qp.r2 a c

/-- Upward transition block `A₀` of the queue QBD generator. -/
def queueA0 (qp : QueueParams) : Matrix (Fin qp.b) (Fin qp.b) ℝ :=
  fun a c ↦ (if a = c then qp.r2 else 0) + (if a.val + 1 = qp.b ∧ c.val = 0 then qp.lam else 0)
/-- Entrywise evaluation of `queueA0`. -/
@[simp] theorem queueA0_apply (qp : QueueParams) (a c : Fin qp.b) :
    queueA0 qp a c =
      (if a = c then qp.r2 else 0) + (if a.val + 1 = qp.b ∧ c.val = 0 then qp.lam else 0) := by rfl

/-- Intra-level diagonal block `A₁` of the queue QBD generator. -/
def queueA1 (qp : QueueParams) : Matrix (Fin qp.b) (Fin qp.b) ℝ :=
  fun a c ↦
    if a = c then -(qp.lam + qp.r2 + qp.r1) else if c.val = a.val + 1 then qp.lam else 0
/-- Entrywise evaluation of `queueA1`. -/
@[simp] theorem queueA1_apply (qp : QueueParams) (a c : Fin qp.b) :
    queueA1 qp a c =
      if a = c then -(qp.lam + qp.r2 + qp.r1) else if c.val = a.val + 1 then qp.lam else 0 := by
  rfl

/-- Downward transition block `A₂` of the queue QBD generator. -/
def queueA2 (qp : QueueParams) : Matrix (Fin qp.b) (Fin qp.b) ℝ := queueServiceDown qp.b qp.r1
/-- Entrywise evaluation of `queueA2`. -/
@[simp] theorem queueA2_apply (qp : QueueParams) (a c : Fin qp.b) :
    queueA2 qp a c = if a = c then qp.r1 else 0 := by exact queueServiceDown_apply qp.b qp.r1 a c

/-- Homogeneous block-tridiagonal QBD generator on `ℕ × Fin qp.b`. -/
def queueQBD (qp : QueueParams) : (ℕ × Fin qp.b) → (ℕ × Fin qp.b) → ℝ :=
  ProbabilityTheory.qbdGen (queueB10 qp) (queueA0 qp) (queueA1 qp) (queueA2 qp)
/-- Definitional unfolding of `queueQBD`. -/
theorem queueQBD_def (qp : QueueParams) :
    queueQBD qp = ProbabilityTheory.qbdGen (queueB10 qp) (queueA0 qp) (queueA1 qp) (queueA2 qp)
      := by
  rfl

/-- Euclidean division equivalence `ℕ × Fin b ≃ ℕ` sending `(n, a)` to `n * b + a.val`. -/
def queueStateEquiv {b : ℕ} (hb : 0 < b) : (ℕ × Fin b) ≃ ℕ where
  toFun x := x.1 * b + x.2.val
  invFun n := (n / b, ⟨n % b, Nat.mod_lt n hb⟩)
  left_inv := fun ⟨n, ⟨a, ha⟩⟩ ↦ by
    ext
    · change (n * b + a) / b = n; rw [mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt ha, add_zero]
    · change (n * b + a) % b = a; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
  right_inv n := by change (n / b) * b + n % b = n; rw [mul_comm, Nat.div_add_mod]
/-- Forward evaluation of `queueStateEquiv`. -/
@[simp] theorem queueStateEquiv_apply {b : ℕ} (hb : 0 < b) (x : ℕ × Fin b) :
    queueStateEquiv hb x = x.1 * b + x.2.val := by rfl
/-- Inverse evaluation of `queueStateEquiv`. -/
@[simp] theorem queueStateEquiv_symm_apply {b : ℕ} (hb : 0 < b) (n : ℕ) :
    (queueStateEquiv hb).symm n = (n / b, ⟨n % b, Nat.mod_lt n hb⟩) := by rfl

/-- Exact identification of `queueQBD` with `queueFlatGen` under `queueStateEquiv`. -/
theorem queueQBD_eq_queueFlatGen {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (x y : ℕ × Fin qp.b) :
    queueQBD qp x y =
      queueFlatGen qp (queueStateEquiv (queueParams_b_pos hqp) x)
        (queueStateEquiv (queueParams_b_pos hqp) y) := by
  have hb : 0 < qp.b := queueParams_b_pos hqp
  let e := queueStateEquiv hb; rcases x with ⟨n, a⟩; rcases y with ⟨m, c⟩
  have h_eq : ∀ (p q : ℕ) (u v : Fin qp.b),
      p * qp.b + u.val = q * qp.b + v.val ↔ p = q ∧ u = v := fun p q u v ↦ by
    simpa [e, Prod.mk.injEq] using e.injective.eq_iff (a := (p, u)) (b := (q, v))
  have h_lt : n * qp.b + a.val < qp.b ↔ n = 0 :=
    ⟨fun h ↦ by_contra fun hn ↦ by
      have := Nat.mul_le_mul_right qp.b (Nat.pos_of_ne_zero hn); omega,
      fun hn ↦ by subst hn; simp⟩
  have h_add_b : m * qp.b + c.val = n * qp.b + a.val + qp.b ↔ m = n + 1 ∧ a = c := by
    rw [show n * qp.b + a.val + qp.b = (n + 1) * qp.b + a.val by ring, h_eq, eq_comm (a := c)]
  have h_sub_b : (qp.b ≤ n * qp.b + a.val ∧ m * qp.b + c.val + qp.b = n * qp.b + a.val) ↔
      n = m + 1 ∧ a = c := by
    rw [show m * qp.b + c.val + qp.b = (m + 1) * qp.b + c.val by ring, h_eq]
    exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ ↦
      ⟨by have := Nat.mul_le_mul_right qp.b (show 1 ≤ n by omega); omega, h1.symm, h2.symm⟩⟩
  have h_succ : m * qp.b + c.val = n * qp.b + a.val + 1 ↔
      (m = n ∧ c.val = a.val + 1) ∨ (m = n + 1 ∧ a.val + 1 = qp.b ∧ c.val = 0) := by
    by_cases ha1 : a.val + 1 < qp.b
    · rw [show n * qp.b + a.val + 1 = n * qp.b + (⟨a.val + 1, ha1⟩ : Fin qp.b).val by simp; ring,
        h_eq m n c ⟨a.val + 1, ha1⟩, Fin.ext_iff]
      exact ⟨Or.inl, fun h ↦ h.elim id fun h' ↦ by omega⟩
    · rw [show n * qp.b + a.val + 1 = (n + 1) * qp.b + (⟨0, hb⟩ : Fin qp.b).val by
        simp; nlinarith [show a.val + 1 = qp.b by omega], h_eq m (n + 1) c ⟨0, hb⟩, Fin.ext_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1, by omega, h2⟩,
        fun h ↦ h.elim (fun ⟨_, h2⟩ ↦ by omega) fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
  rw [queueQBD_def, ProbabilityTheory.qbdGen_def]
  simp only [queueStateEquiv_apply, queueFlatGen_apply, h_eq, h_lt, h_add_b, h_sub_b, h_succ]
  rcases eq_or_ne n m with rfl | hnm
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp only [and_self, ↓reduceIte, queueB10_apply, true_and, show (0 : ℕ) ≠ 1 by omega,
        false_and, or_false]
      by_cases hac : a = c
      · subst hac; simp
      · simp [hac]
    · simp only [hn0, and_self, ↓reduceIte, queueA1_apply, true_and, show n ≠ n + 1 by omega,
        false_and, or_false]
      by_cases hac : a = c
      · subst hac; simp
      · simp [hac]
  · rcases eq_or_ne m (n + 1) with rfl | hup
    · simp only [↓reduceIte, queueA0_apply, hnm, show ¬ (n = 0 ∧ n + 1 = 0) by omega,
        show n + 1 ≠ n by omega, show n ≠ n + 1 + 1 by omega, false_and, true_and, false_or]; ring
    · rcases eq_or_ne n (m + 1) with rfl | hdn
      · simp only [↓reduceIte, queueA2_apply, hnm, hup, show ¬ (m + 1 = 0 ∧ m = 0) by omega,
          show m ≠ m + 1 by omega, false_and, true_and, false_or]; ring
      · simp only [↓reduceIte, hnm, hup, hdn, show ¬ (n = 0 ∧ m = 0) by omega,
          show m ≠ n by omega, false_and, or_self, add_zero]

end FlatAndBlockQBD

section BlockAndPhaseGenerator

/-- `queueB10 qp` is a Metzler matrix for valid queue parameters. -/
theorem queueB10_isMetzler {qp : QueueParams} (hqp : IsValidQueueParams qp) :
    (queueB10 qp).IsMetzler := fun a c hac ↦ by
  simp only [queueB10_apply, hac, ↓reduceIte]; split_ifs <;> linarith [hqp.1]
/-- `queueA1 qp` is a Metzler matrix for valid queue parameters. -/
theorem queueA1_isMetzler {qp : QueueParams} (hqp : IsValidQueueParams qp) :
    (queueA1 qp).IsMetzler := fun a c hac ↦ by
  simp only [queueA1_apply, hac, ↓reduceIte]; split_ifs <;> linarith [hqp.1]
/-- Every entry of `queueA0 qp` is nonnegative for valid queue parameters. -/
theorem queueA0_nonneg {qp : QueueParams} (hqp : IsValidQueueParams qp) (a c : Fin qp.b) :
    0 ≤ queueA0 qp a c := by
  simp only [queueA0_apply]
  exact add_nonneg (by split_ifs <;> linarith [hqp.2.2.1]) (by split_ifs <;> linarith [hqp.1])
/-- Every entry of `queueA2 qp` is nonnegative for valid queue parameters. -/
theorem queueA2_nonneg {qp : QueueParams} (hqp : IsValidQueueParams qp) (a c : Fin qp.b) :
    0 ≤ queueA2 qp a c := by simp only [queueA2_apply]; split_ifs <;> linarith [hqp.2.1]

/-- Cyclic phase generator `A = A₂ + A₁ + A₀` of the queue QBD process. -/
def queuePhaseGen (qp : QueueParams) : Matrix (Fin qp.b) (Fin qp.b) ℝ :=
  queueA2 qp + queueA1 qp + queueA0 qp
/-- Definitional unfolding of `queuePhaseGen`. -/
theorem queuePhaseGen_def (qp : QueueParams) :
    queuePhaseGen qp = queueA2 qp + queueA1 qp + queueA0 qp := by rfl
/-- Commutative sum identity `A₀ + A₁ + A₂ = queuePhaseGen qp`. -/
theorem queuePhaseGen_eq_add_comm (qp : QueueParams) :
    queueA0 qp + queueA1 qp + queueA2 qp = queuePhaseGen qp := by rw [queuePhaseGen_def]; abel

private lemma queueA2_add_A1_eq_B10 (qp : QueueParams) : queueA2 qp + queueA1 qp = queueB10 qp := by
  ext a c; simp only [Matrix.add_apply, queueA2_apply, queueA1_apply, queueB10_apply]
  split_ifs <;> ring

private def cyclicNext {b : ℕ} (hb : 0 < b) (a : Fin b) : Fin b :=
  ⟨(a.val + 1) % b, Nat.mod_lt _ hb⟩

private lemma cyclicNext_bijective {b : ℕ} (hb : 0 < b) : Function.Bijective (cyclicNext hb) := by
  refine Finite.injective_iff_bijective.mp fun a₁ a₂ h ↦ ?_
  have hval : (a₁.val + 1) % b = (a₂.val + 1) % b := congrArg Fin.val h
  by_cases h1 : a₁.val + 1 < b <;> by_cases h2 : a₂.val + 1 < b
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; exact Fin.ext (by omega)
  · rw [Nat.mod_eq_of_lt h1, show a₂.val + 1 = b by omega, Nat.mod_self] at hval; omega
  · rw [show a₁.val + 1 = b by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at hval; omega
  · exact Fin.ext (by omega)

private lemma queuePhaseGen_apply_cyclic {qp : QueueParams} (hb : 0 < qp.b) (a c : Fin qp.b) :
    queuePhaseGen qp a c =
      (if c = a then -qp.lam else 0) + (if c = cyclicNext hb a then qp.lam else 0) := by
  rw [queuePhaseGen_def, queueA2_add_A1_eq_B10]
  simp only [Matrix.add_apply, queueB10_apply, queueA0_apply]
  have ha_lt := a.isLt; have hc_lt := c.isLt
  have hnext : c = cyclicNext hb a ↔
      (a.val + 1 < qp.b ∧ c.val = a.val + 1) ∨ (a.val + 1 = qp.b ∧ c.val = 0) := by
    rw [Fin.ext_iff]; simp only [cyclicNext]
    by_cases ha : a.val + 1 < qp.b
    · rw [Nat.mod_eq_of_lt ha]; omega
    · rw [show a.val + 1 = qp.b by omega, Nat.mod_self]; omega
  simp only [hnext, eq_comm (a := c) (b := a)]
  by_cases hac : a = c
  · subst hac; simp only [↓reduceIte, show ¬ (a.val + 1 < qp.b ∧ a.val = a.val + 1) by omega,
      false_or]; split_ifs <;> ring
  · simp only [hac, ↓reduceIte, zero_add]
    by_cases h1 : c.val = a.val + 1
    · simp only [h1, show a.val + 1 < qp.b by omega,
        show ¬ (a.val + 1 = qp.b ∧ a.val + 1 = 0) by omega, and_self, true_or, ↓reduceIte, add_zero]
    · simp only [h1, and_false, false_or, ↓reduceIte, zero_add]

/-- Boundary row-sum conservativity `(B₁⁽⁰⁾ + A₀) 1 = 0`. -/
theorem queueB10_add_A0_mulVec_one (qp : QueueParams) :
    (queueB10 qp + queueA0 qp) *ᵥ (1 : Fin qp.b → ℝ) = 0 := by
  rw [← queueA2_add_A1_eq_B10, ← queuePhaseGen_def]; ext a
  have hb : 0 < qp.b := Nat.pos_of_ne_zero fun h ↦ Fin.elim0 (h ▸ a)
  simp only [mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply,
    queuePhaseGen_apply_cyclic hb]
  rw [Finset.sum_add_distrib]; simp

/-- Interior row-sum conservativity `(A₀ + A₁ + A₂) 1 = 0`. -/
theorem queuePhaseGen_mulVec_one (qp : QueueParams) :
    (queueA0 qp + queueA1 qp + queueA2 qp) *ᵥ (1 : Fin qp.b → ℝ) = 0 := by
  rw [queuePhaseGen_eq_add_comm, queuePhaseGen_def, queueA2_add_A1_eq_B10]
  exact queueB10_add_A0_mulVec_one qp

/-- Uniform stationary probability vector `φ_i = 1 / b` of `queuePhaseGen`. -/
noncomputable def queuePhaseStatVec (qp : QueueParams) : Fin qp.b → ℝ := fun _ ↦ 1 / (qp.b : ℝ)
/-- Entrywise evaluation of `queuePhaseStatVec`. -/
@[simp] theorem queuePhaseStatVec_apply (qp : QueueParams) (a : Fin qp.b) :
    queuePhaseStatVec qp a = 1 / (qp.b : ℝ) := by rfl

/-- `queuePhaseGen qp` is a conservative Markov generator for valid queue parameters. -/
theorem isMarkovGenerator_queuePhaseGen {qp : QueueParams} (hqp : IsValidQueueParams qp) :
    (queuePhaseGen qp).IsMarkovGenerator := by
  have hb : 0 < qp.b := queueParams_b_pos hqp
  refine ⟨fun a c hac ↦ ?_, fun a ↦ ?_⟩
  · rw [queuePhaseGen_apply_cyclic hb]
    simp only [Ne.symm hac, ↓reduceIte, zero_add]; split_ifs <;> linarith [hqp.1]
  · have h := congrFun (queuePhaseGen_mulVec_one qp) a
    rw [queuePhaseGen_eq_add_comm] at h; simpa [mulVec, dotProduct] using h

/-- `queuePhaseGen qp` is block-irreducible for every valid `qp` (both `b = 1` and `b ≥ 2`). -/
theorem isBlockIrreducible_queuePhaseGen {qp : QueueParams} (hqp : IsValidQueueParams qp) :
    (queuePhaseGen qp).IsBlockIrreducible := by
  have hb : 0 < qp.b := queueParams_b_pos hqp
  have _ : Nonempty (Fin qp.b) := nonempty_fin_queueB hqp
  rw [← Matrix.isBlockIrreducible_neg_iff]
  have hZ : (-queuePhaseGen qp).IsZMatrix := Matrix.isZMatrix_iff.mpr fun a c hac ↦ by
    simp only [Matrix.neg_apply, neg_nonpos]
    exact (isMarkovGenerator_queuePhaseGen hqp).offDiag hac
  rw [hZ.isBlockIrreducible_iff_forall_reflTransGen_neg]; intro a c
  by_cases hb1 : qp.b = 1
  · have hac : a = c := Fin.ext (by omega); subst hac; exact Relation.ReflTransGen.refl
  · have hstep : ∀ x : Fin qp.b,
        x ≠ cyclicNext hb x ∧ 0 < (- -queuePhaseGen qp) x (cyclicNext hb x) := fun x ↦ by
      have hne : x ≠ cyclicNext hb x := fun h ↦ by
        have hv : x.val = (x.val + 1) % qp.b := congrArg Fin.val h
        by_cases hx : x.val + 1 < qp.b
        · rw [Nat.mod_eq_of_lt hx] at hv; omega
        · rw [show x.val + 1 = qp.b by omega, Nat.mod_self] at hv; omega
      exact ⟨hne, by rw [neg_neg, queuePhaseGen_apply_cyclic hb]; simp [hne.symm, hqp.1]⟩
    have hiter : ∀ k : ℕ, ∀ x : Fin qp.b,
        Relation.ReflTransGen (fun u v : Fin qp.b ↦ u ≠ v ∧ 0 < (- -queuePhaseGen qp) u v)
          x ((cyclicNext hb)^[k] x) ∧ ((cyclicNext hb)^[k] x).val = (x.val + k) % qp.b :=
        fun k ↦ by
      induction k with
      | zero => intro x; exact ⟨Relation.ReflTransGen.refl, by simp [Nat.mod_eq_of_lt x.isLt]⟩
      | succ k ih =>
        intro x; rw [Function.iterate_succ_apply']
        exact ⟨Relation.ReflTransGen.tail (ih x).1 (hstep _),
          by simp [cyclicNext, (ih x).2, add_assoc]⟩
    let d : ℕ := (c.val + qp.b - a.val) % qp.b
    have hreach : (cyclicNext hb)^[d] a = c := by
      ext; rw [(hiter d a).2]
      have hd := Nat.ModEq.add_left a.val (Nat.mod_modEq (c.val + qp.b - a.val) qp.b)
      rw [show a.val + (c.val + qp.b - a.val) = c.val + qp.b by omega, Nat.ModEq] at hd
      rw [hd, Nat.add_mod_right, Nat.mod_eq_of_lt c.isLt]
    rw [← hreach]; exact (hiter d a).1

/-- Strict positivity of every entry of `queuePhaseStatVec`. -/
theorem queuePhaseStatVec_pos {qp : QueueParams} (hqp : IsValidQueueParams qp) (a : Fin qp.b) :
    0 < queuePhaseStatVec qp a := by
  simp only [queuePhaseStatVec_apply, one_div, inv_pos, Nat.cast_pos]; exact queueParams_b_pos hqp
/-- Normalization `∑ a, queuePhaseStatVec qp a = 1`. -/
theorem sum_queuePhaseStatVec {qp : QueueParams} (hqp : IsValidQueueParams qp) :
    ∑ a : Fin qp.b, queuePhaseStatVec qp a = 1 := by
  simp [queuePhaseStatVec_apply, Nat.cast_ne_zero.mpr (queueParams_b_pos hqp).ne']
/-- Stationarity `φ ᵥ* (A₀ + A₁ + A₂) = 0` of the uniform vector `queuePhaseStatVec`. -/
theorem queuePhaseStatVec_vecMul_eq_zero {qp : QueueParams} (hqp : IsValidQueueParams qp) :
    queuePhaseStatVec qp ᵥ* (queueA0 qp + queueA1 qp + queueA2 qp) = 0 := by
  have hb : 0 < qp.b := queueParams_b_pos hqp; rw [queuePhaseGen_eq_add_comm]; ext c
  simp only [vecMul, dotProduct, queuePhaseStatVec_apply, queuePhaseGen_apply_cyclic hb,
    Pi.zero_apply, mul_add]
  rw [Finset.sum_add_distrib]; obtain ⟨a₀, ha₀⟩ := (cyclicNext_bijective hb).2 c
  simp_rw [show ∀ a : Fin qp.b, (c = cyclicNext hb a) ↔ a = a₀ by
    intro a; rw [← ha₀, eq_comm]; exact (cyclicNext_bijective hb).1.eq_iff]; simp

/-- Mean upward drift `(φ ᵥ* A₀) ⬝ᵥ 1 = (λ + r₂ b) / b`. -/
theorem queuePhaseStatVec_mul_A0_dot_one {qp : QueueParams} (hqp : IsValidQueueParams qp) :
    (queuePhaseStatVec qp ᵥ* queueA0 qp) ⬝ᵥ (1 : Fin qp.b → ℝ) =
      (qp.lam + qp.r2 * (qp.b : ℝ)) / (qp.b : ℝ) := by
  have hb : 0 < qp.b := queueParams_b_pos hqp
  have hb_ne : (qp.b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  simp only [vecMul, dotProduct, Pi.one_apply, mul_one, queuePhaseStatVec_apply, queueA0_apply,
    mul_add]
  simp_rw [Finset.sum_add_distrib]
  have h1 : (∑ c : Fin qp.b, ∑ a : Fin qp.b, (1 / (qp.b : ℝ)) * if a = c then qp.r2 else 0) =
      qp.r2 := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hb_ne]
  have h2 : (∑ c : Fin qp.b, ∑ a : Fin qp.b,
      (1 / (qp.b : ℝ)) * if a.val + 1 = qp.b ∧ c.val = 0 then qp.lam else 0) =
      qp.lam / (qp.b : ℝ) := by
    let aMax : Fin qp.b := ⟨qp.b - 1, by omega⟩; let c0 : Fin qp.b := ⟨0, hb⟩
    simp_rw [show ∀ (c a : Fin qp.b), (a.val + 1 = qp.b ∧ c.val = 0) ↔ a = aMax ∧ c = c0 by
      intro c a; simp only [Fin.ext_iff, aMax, c0]; omega]
    simp only [ite_and, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  rw [h1, h2]; field_simp [hb_ne]; ring

/-- Mean downward drift `(φ ᵥ* A₂) ⬝ᵥ 1 = r₁`. -/
theorem queuePhaseStatVec_mul_A2_dot_one {qp : QueueParams} (hqp : IsValidQueueParams qp) :
    (queuePhaseStatVec qp ᵥ* queueA2 qp) ⬝ᵥ (1 : Fin qp.b → ℝ) = qp.r1 := by
  have hb_ne : (qp.b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (queueParams_b_pos hqp).ne'
  simp only [vecMul, dotProduct, Pi.one_apply, mul_one, queuePhaseStatVec_apply, queueA2_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hb_ne]

/-- Equivalence between Neuts' mean-drift condition and `IsSubcriticalQueue qp`. -/
theorem queueMeanDrift_lt_iff {qp : QueueParams} (hqp : IsValidQueueParams qp) :
    (queuePhaseStatVec qp ᵥ* queueA0 qp) ⬝ᵥ (1 : Fin qp.b → ℝ) <
      (queuePhaseStatVec qp ᵥ* queueA2 qp) ⬝ᵥ (1 : Fin qp.b → ℝ) ↔ IsSubcriticalQueue qp := by
  rw [queuePhaseStatVec_mul_A0_dot_one hqp, queuePhaseStatVec_mul_A2_dot_one hqp,
    IsSubcriticalQueue]
  exact div_lt_iff₀ (Nat.cast_pos.mpr (queueParams_b_pos hqp))

end BlockAndPhaseGenerator

section UniformizedKernelAndNecessity

/-- Uniformization rate `Λ = λ + r₂ + r₁ + 1` strictly dominating all exit rates of `queueQBD`. -/
def queueUnifRate (qp : QueueParams) : ℝ := qp.lam + qp.r2 + qp.r1 + 1
/-- Definitional unfolding of `queueUnifRate`. -/
theorem queueUnifRate_def (qp : QueueParams) :
    queueUnifRate qp = qp.lam + qp.r2 + qp.r1 + 1 := by rfl
/-- Strict positivity of `queueUnifRate qp` for valid queue parameters. -/
theorem queueUnifRate_pos {qp : QueueParams} (hqp : IsValidQueueParams qp) :
    0 < queueUnifRate qp := by rw [queueUnifRate_def]; linarith [hqp.1, hqp.2.1, hqp.2.2.1]

/-- One-step transition probability `P(x, y) = δ_{x, y} + Q(x, y) / Λ`. -/
noncomputable def queueStepProb (qp : QueueParams) (x y : ℕ × Fin qp.b) : ℝ :=
  (if x = y then 1 else 0) + queueQBD qp x y / queueUnifRate qp
/-- Definitional unfolding of `queueStepProb`. -/
theorem queueStepProb_def (qp : QueueParams) (x y : ℕ × Fin qp.b) :
    queueStepProb qp x y = (if x = y then 1 else 0) + queueQBD qp x y / queueUnifRate qp := by rfl

private def queueStepNbhd (qp : QueueParams) (x : ℕ × Fin qp.b) : Finset (ℕ × Fin qp.b) :=
  ({x.1, x.1 + 1, x.1 - 1} : Finset ℕ) ×ˢ (Finset.univ : Finset (Fin qp.b))

private lemma self_mem_queueStepNbhd (qp : QueueParams) (x : ℕ × Fin qp.b) :
    x ∈ queueStepNbhd qp x := by simp [queueStepNbhd]

private lemma queueQBD_eq_zero_of_not_mem_nbhd (qp : QueueParams) {x y : ℕ × Fin qp.b}
    (h : y ∉ queueStepNbhd qp x ∨ x ∉ queueStepNbhd qp y) : queueQBD qp x y = 0 := by
  rw [queueQBD_def]; refine ProbabilityTheory.qbdGen_zero_of_abs_gt_one _ _ _ _ ?_ x.2 y.2
  rcases h with h | h <;> simp only [queueStepNbhd, Finset.mem_product, Finset.mem_univ, and_true,
    Finset.mem_insert, Finset.mem_singleton, not_or] at h <;> exact lt_abs.mpr (by omega)

private lemma queueStepProb_eq_zero_of_not_mem_nbhd (qp : QueueParams) {x y : ℕ × Fin qp.b}
    (h : y ∉ queueStepNbhd qp x ∨ x ∉ queueStepNbhd qp y) : queueStepProb qp x y = 0 := by
  have hne : x ≠ y := fun hxy ↦
    h.elim (fun hy ↦ hy (hxy ▸ self_mem_queueStepNbhd qp x))
      (fun hx ↦ hx (hxy.symm ▸ self_mem_queueStepNbhd qp y))
  simp only [queueStepProb_def, hne, ↓reduceIte, queueQBD_eq_zero_of_not_mem_nbhd qp h,
    zero_div, add_zero]

/-- Nonnegativity of `queueStepProb qp x y` for valid queue parameters. -/
theorem queueStepProb_nonneg {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (x y : ℕ × Fin qp.b) : 0 ≤ queueStepProb qp x y := by
  have hrate : 0 < queueUnifRate qp := queueUnifRate_pos hqp
  rw [queueStepProb_def]
  by_cases hxy : x = y
  · subst hxy; simp only [↓reduceIte]
    have hdiag : -(qp.lam + qp.r2 + qp.r1) ≤ queueQBD qp x x := by
      rcases x with ⟨_ | n, a⟩
      · rw [queueQBD_def, ProbabilityTheory.qbdGen_zero_zero, queueB10_apply]
        simp only [↓reduceIte]; linarith [hqp.2.1]
      · rw [queueQBD_def, ProbabilityTheory.qbdGen_succ_succ, queueA1_apply]
        simp only [↓reduceIte]; exact le_rfl
    rw [show 1 + queueQBD qp x x / queueUnifRate qp =
        (queueUnifRate qp + queueQBD qp x x) / queueUnifRate qp by field_simp [hrate.ne']]
    exact div_nonneg (by rw [queueUnifRate_def]; linarith) hrate.le
  · simp only [hxy, ↓reduceIte, zero_add]; refine div_nonneg ?_ hrate.le; rw [queueQBD_def]
    exact ProbabilityTheory.qbdGen_nonneg_of_ne (fun a c ↦ queueB10_isMetzler hqp a c)
      (queueA0_nonneg hqp) (fun a c ↦ queueA1_isMetzler hqp a c) (queueA2_nonneg hqp) hxy

/-- For every state `x`, `queueStepProb qp x` has finite support. -/
theorem queueStepProb_finite_support (qp : QueueParams) (x : ℕ × Fin qp.b) :
    (Function.support (queueStepProb qp x)).Finite :=
  (queueStepNbhd qp x).finite_toSet.subset fun _ hy ↦
    by_contra fun hnot ↦ hy (queueStepProb_eq_zero_of_not_mem_nbhd qp (Or.inl hnot))

/-- The transition probabilities from every state `x` sum to `1`. -/
theorem hasSum_queueStepProb_eq_one {qp : QueueParams} (_hqp : IsValidQueueParams qp)
    (x : ℕ × Fin qp.b) : HasSum (queueStepProb qp x) 1 := by
  have hQ : HasSum (queueQBD qp x) 0 := by
    rw [queueQBD_def]
    exact ProbabilityTheory.hasSum_qbdGen_right_of_conservative
      (queueB10_add_A0_mulVec_one qp) (queuePhaseGen_mulVec_one qp) x
  have hsum := (show HasSum (fun y : ℕ × Fin qp.b ↦ if x = y then (1 : ℝ) else 0) 1 by
    simpa only [eq_comm] using hasSum_ite_eq x (1 : ℝ)).add
    (by simpa only [zero_div] using hQ.div_const (queueUnifRate qp))
  rw [add_zero] at hsum; exact hsum.congr_fun fun y ↦ (queueStepProb_def qp x y).symm

/-- Uniformized discrete-time Markov kernel `queueKernel qp` on `ℕ × Fin qp.b`. -/
noncomputable def queueKernel (qp : QueueParams) :
    ProbabilityTheory.Kernel (ℕ × Fin qp.b) (ℕ × Fin qp.b) :=
  ProbabilityTheory.Kernel.ofFunOfCountable fun x ↦
    Measure.sum fun y ↦ ENNReal.ofReal (queueStepProb qp x y) • Measure.dirac y

/-- Singleton evaluation of `queueKernel qp`. -/
theorem queueKernel_apply_singleton {qp : QueueParams} (_hqp : IsValidQueueParams qp)
    (x y : ℕ × Fin qp.b) :
    queueKernel qp x {y} = ENNReal.ofReal (queueStepProb qp x y) := by
  change (Measure.sum fun z ↦ ENNReal.ofReal (queueStepProb qp x z) • Measure.dirac z) {y} = _
  rw [Measure.sum_apply _ (measurableSet_singleton y)]
  simp_rw [show ∀ z : ℕ × Fin qp.b,
      (ENNReal.ofReal (queueStepProb qp x z) • Measure.dirac z) {y} =
        if z = y then ENNReal.ofReal (queueStepProb qp x z) else 0 by
    intro z; rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton y)]
    by_cases hzy : z = y
    · subst hzy; simp
    · simp [hzy]]
  exact tsum_ite_eq y (fun z ↦ ENNReal.ofReal (queueStepProb qp x z))

/-- `queueKernel qp` is a Markov kernel for valid queue parameters. -/
theorem isMarkovKernel_queueKernel {qp : QueueParams} (hqp : IsValidQueueParams qp) :
    ProbabilityTheory.IsMarkovKernel (queueKernel qp) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  change (Measure.sum fun z ↦ ENNReal.ofReal (queueStepProb qp x z) • Measure.dirac z) Set.univ = 1
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [tsum_eq_sum (s := queueStepNbhd qp x) fun z hz ↦ by
    rw [queueStepProb_eq_zero_of_not_mem_nbhd qp (Or.inl hz), ENNReal.ofReal_zero],
    ← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ queueStepProb_nonneg hqp x z]
  have hfin : HasSum (queueStepProb qp x) (∑ z ∈ queueStepNbhd qp x, queueStepProb qp x z) :=
    hasSum_sum_of_ne_finset_zero (L := .unconditional _) fun z hz ↦
      queueStepProb_eq_zero_of_not_mem_nbhd qp (Or.inl hz)
  rw [hfin.unique (hasSum_queueStepProb_eq_one hqp x), ENNReal.ofReal_one]

/-- `queueKernel qp` is irreducible with respect to counting measure for valid queue parameters. -/
theorem isIrreducible_queueKernel {qp : QueueParams} (hqp : IsValidQueueParams qp) :
    ProbabilityTheory.Kernel.IsIrreducible Measure.count (queueKernel qp) := by
  have hb : 0 < qp.b := queueParams_b_pos hqp
  let e := queueStateEquiv hb
  rw [ProbabilityTheory.Kernel.isIrreducible_count_iff_forall_reaches]
  have hstep : ∀ i j : ℕ, i ≠ j → 0 < queueFlatGen qp i j →
      (queueKernel qp).Reaches (e.symm i) (e.symm j) := fun i j hij hpos ↦ by
    apply ProbabilityTheory.Kernel.reaches_of_pos
    rw [queueKernel_apply_singleton hqp]; refine ENNReal.ofReal_pos.mpr ?_
    have hne : e.symm i ≠ e.symm j := fun h ↦ hij (e.symm.injective h)
    simp only [queueStepProb_def, hne, ↓reduceIte, zero_add, queueQBD_eq_queueFlatGen hqp,
      e, Equiv.apply_symm_apply]; exact div_pos hpos (queueUnifRate_pos hqp)
  have hup : ∀ k n : ℕ, (queueKernel qp).Reaches (e.symm n) (e.symm (n + k)) := fun k ↦ by
    induction k with
    | zero => intro n; exact ProbabilityTheory.Kernel.Reaches.refl _
    | succ k ih =>
      intro n
      have h1 : 0 < queueFlatGen qp (n + k) (n + k + 1) := by
        simp only [queueFlatGen_apply]; split_ifs <;> first | omega | linarith [hqp.1, hqp.2.2.1]
      have h := (ih n).trans (hstep _ _ (by omega) h1); rwa [add_assoc] at h
  have hdn : ∀ k n : ℕ, (queueKernel qp).Reaches (e.symm (n + k * qp.b)) (e.symm n) := fun k ↦ by
    induction k with
    | zero => intro n; simp only [zero_mul, add_zero]; exact ProbabilityTheory.Kernel.Reaches.refl _
    | succ k ih =>
      intro n; rw [show n + (k + 1) * qp.b = (n + k * qp.b) + qp.b by ring]
      have h1 : 0 < queueFlatGen qp (n + k * qp.b + qp.b) (n + k * qp.b) := by
        simp only [queueFlatGen_apply, and_true]; split_ifs <;> first | omega | linarith [hqp.2.1]
      exact (hstep _ _ (by omega) h1).trans (ih n)
  intro x y; rw [← e.symm_apply_apply x, ← e.symm_apply_apply y]
  have hle : e x ≤ e y + e x * qp.b := by have := Nat.mul_le_mul_left (e x) hqp.2.2.2; omega
  have h1 := hup (e y + e x * qp.b - e x) (e x)
  rw [Nat.add_sub_cancel' hle] at h1; exact h1.trans (hdn (e x) (e y))

/-- A probability measure `π` on `ℕ × Fin qp.b` is invariant for `queueKernel qp` iff
it satisfies global balance `∑_x π({x}) Q(x, y) = 0` at every state `y`. -/
theorem invariant_queueKernel_iff_balance {qp : QueueParams} (hqp : IsValidQueueParams qp)
    (π : Measure (ℕ × Fin qp.b)) [IsProbabilityMeasure π] :
    (queueKernel qp).Invariant π ↔
      ∀ y : ℕ × Fin qp.b, HasSum (fun x : ℕ × Fin qp.b ↦ (π {x}).toReal * queueQBD qp x y) 0 := by
  have hrate : 0 < queueUnifRate qp := queueUnifRate_pos hqp
  rw [ProbabilityTheory.Kernel.invariant_iff_singleton]; refine forall_congr' fun y ↦ ?_
  rw [tsum_eq_sum (s := queueStepNbhd qp y) fun x hx ↦ by
    rw [queueKernel_apply_singleton hqp, queueStepProb_eq_zero_of_not_mem_nbhd qp (Or.inr hx),
      ENNReal.ofReal_zero, mul_zero]]
  have hnn : ∀ x ∈ queueStepNbhd qp y, 0 ≤ (π {x}).toReal * queueStepProb qp x y := fun x _ ↦
    mul_nonneg ENNReal.toReal_nonneg (queueStepProb_nonneg hqp x y)
  have hfin_lhs : ∑ x ∈ queueStepNbhd qp y, π {x} * queueKernel qp x {y} =
      ENNReal.ofReal (∑ x ∈ queueStepNbhd qp y, (π {x}).toReal * queueStepProb qp x y) := by
    rw [ENNReal.ofReal_sum_of_nonneg hnn]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [queueKernel_apply_singleton hqp, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (measure_ne_top π {x})]
  rw [hfin_lhs, ← ENNReal.ofReal_toReal (measure_ne_top π {y}),
    ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg hnn) ENNReal.toReal_nonneg]
  have hexpand : ∑ x ∈ queueStepNbhd qp y, (π {x}).toReal * queueStepProb qp x y =
      (π {y}).toReal +
        (∑ x ∈ queueStepNbhd qp y, (π {x}).toReal * queueQBD qp x y) / queueUnifRate qp := by
    simp_rw [queueStepProb_def, mul_add, ← mul_div_assoc]
    rw [Finset.sum_add_distrib, ← Finset.sum_div]; congr 1; simp [self_mem_queueStepNbhd]
  have hfin : HasSum (fun x : ℕ × Fin qp.b ↦ (π {x}).toReal * queueQBD qp x y)
      (∑ x ∈ queueStepNbhd qp y, (π {x}).toReal * queueQBD qp x y) :=
    hasSum_sum_of_ne_finset_zero (L := .unconditional _) fun x hx ↦ by
      rw [queueQBD_eq_zero_of_not_mem_nbhd qp (Or.inr hx), mul_zero]
  rw [hexpand, show HasSum (fun x : ℕ × Fin qp.b ↦ (π {x}).toReal * queueQBD qp x y) 0 ↔
      ∑ x ∈ queueStepNbhd qp y, (π {x}).toReal * queueQBD qp x y = 0 from
    ⟨fun h ↦ hfin.unique h, fun h ↦ h ▸ hfin⟩]
  exact ⟨fun h ↦ (div_eq_zero_iff.mp (by linarith)).resolve_right hrate.ne',
    fun h ↦ by rw [h, zero_div, add_zero]⟩

private lemma sum_cut_telescopes (S : ℕ → ℝ) (hS0 : S 0 = 0) (b M : ℕ) :
    ∑ n ∈ Finset.range (M + b), (S (n + 1) - S (n + 1 - b)) =
      ∑ j ∈ Finset.range b, S (M + 1 + j) ∧
    ∑ n ∈ Finset.range (M + b), (S (n + 1 + b) - S (max (n + 1) b)) =
      (∑ j ∈ Finset.range b, S (M + b + 1 + j)) - (b : ℝ) * S b := by
  have hshift : ∀ k : ℕ, ∑ j ∈ Finset.range b, S (k + 1 + j) - ∑ j ∈ Finset.range b, S (k + j) =
      S (k + b) - S k := fun k ↦ by
    have h1 := Finset.sum_range_succ (fun j ↦ S (k + j)) b
    have h2 := Finset.sum_range_succ' (fun j ↦ S (k + j)) b
    rw [Finset.sum_congr rfl fun j _ ↦ show S (k + (j + 1)) = S (k + 1 + j) by congr 1; omega,
      add_zero] at h2; linarith
  induction M with
  | zero =>
    simp only [zero_add]
    refine ⟨Finset.sum_congr rfl fun n hn ↦ ?_, ?_⟩
    · have : n < b := Finset.mem_range.mp hn
      rw [show n + 1 - b = 0 by omega, hS0, sub_zero, show n + 1 = 1 + n by omega]
    · rw [Finset.sum_congr rfl fun n hn ↦ by
        have : n < b := Finset.mem_range.mp hn
        rw [max_eq_right (by omega), show n + 1 + b = b + 1 + n by omega],
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  | succ M ih =>
    rw [show M + 1 + b = (M + b) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih.1, ih.2, show M + b + 1 - b = M + 1 by omega, max_eq_left (show b ≤ M + b + 1 by omega)]
    have h1 := hshift (M + 1); have h2 := hshift (M + b + 1)
    have h3 : ∑ j ∈ Finset.range b, S (M + 1 + b + 1 + j) =
        ∑ j ∈ Finset.range b, S (M + b + 1 + 1 + j) :=
      Finset.sum_congr rfl fun j _ ↦ by congr 1; omega
    exact ⟨by rw [show M + b + 1 = M + 1 + b by omega]; linarith, by linarith⟩

private lemma tendsto_sum_range_shift {S : ℕ → ℝ} (hS : Tendsto S atTop (𝓝 1)) (c b : ℕ) :
    Tendsto (fun M : ℕ ↦ ∑ j ∈ Finset.range b, S (M + c + j)) atTop (𝓝 (b : ℝ)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    simp_rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    exact ih.add ((hS.comp (tendsto_add_atTop_nat (c + b))).congr fun M ↦ by
      simp only [Function.comp_apply]; congr 1; omega)

private lemma flat_balance_eq {qp : QueueParams} (w : ℕ → ℝ) (m : ℕ)
    (hbal : HasSum (fun i : ℕ ↦ w i * queueFlatGen qp i m) 0) :
    (qp.lam * w m - if 1 ≤ m then qp.lam * w (m - 1) else 0) +
      (qp.r2 * w m - if qp.b ≤ m then qp.r2 * w (m - qp.b) else 0) =
      qp.r1 * w (m + qp.b) - if qp.b ≤ m then qp.r1 * w m else 0 := by
  have hfin : HasSum (fun i : ℕ ↦ w i * queueFlatGen qp i m)
      (∑ i ∈ Finset.range (m + qp.b + 1), w i * queueFlatGen qp i m) :=
    hasSum_sum_of_ne_finset_zero (L := .unconditional _) fun i hi ↦ by
      have : m + qp.b + 1 ≤ i := by rw [Finset.mem_range] at hi; omega
      simp only [queueFlatGen_apply]; split_ifs <;> first | omega | simp
  have hsum0 : ∑ i ∈ Finset.range (m + qp.b + 1), w i * queueFlatGen qp i m = 0 := hfin.unique hbal
  simp_rw [queueFlatGen_apply, mul_add] at hsum0
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum0
  have hadd : ∀ (d : ℕ) (c : ℝ),
      ∑ i ∈ Finset.range (m + qp.b + 1), w i * (if m = i + d then c else 0) =
        if d ≤ m then c * w (m - d) else 0 := fun d c ↦ by
    by_cases hmd : d ≤ m
    · simp_rw [show ∀ i : ℕ, w i * (if m = i + d then c else 0) =
          if i = m - d then w i * c else 0 by
        intro i; by_cases h : i = m - d
        · subst h; simp only [↓reduceIte]; rw [ite_eq_left_iff.mpr fun h' ↦ (h' (by omega)).elim]
        · simp [h, show m ≠ i + d by omega]]
      simp [Finset.sum_ite_eq', hmd, show m - d < m + qp.b + 1 by omega, mul_comm]
    · simp [hmd, show ∀ i : ℕ, m ≠ i + d by intro i; omega]
  have hs1 : ∑ i ∈ Finset.range (m + qp.b + 1), w i * (if i = m then
      (if i < qp.b then -(qp.lam + qp.r2) else -(qp.lam + qp.r2 + qp.r1)) else 0) =
      w m * (if m < qp.b then -(qp.lam + qp.r2) else -(qp.lam + qp.r2 + qp.r1)) := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_range,
      show m < m + qp.b + 1 by omega, ↓reduceIte]
  have hs4 : ∑ i ∈ Finset.range (m + qp.b + 1),
      w i * (if qp.b ≤ i ∧ m + qp.b = i then qp.r1 else 0) = qp.r1 * w (m + qp.b) := by
    simp_rw [show ∀ i : ℕ, w i * (if qp.b ≤ i ∧ m + qp.b = i then qp.r1 else 0) =
        if i = m + qp.b then w i * qp.r1 else 0 by
      intro i; by_cases h : i = m + qp.b
      · subst h; simp
      · simp [h, show ¬ (qp.b ≤ i ∧ m + qp.b = i) by omega]]
    simp [Finset.sum_ite_eq', show m + qp.b < m + qp.b + 1 by omega, mul_comm]
  rw [hs1, hadd 1 qp.lam, hadd qp.b qp.r2, hs4] at hsum0
  by_cases hmb : qp.b ≤ m
  · simp only [hmb, show ¬ m < qp.b by omega, ↓reduceIte] at hsum0 ⊢; linarith
  · simp only [hmb, show m < qp.b by omega, ↓reduceIte] at hsum0 ⊢; linarith

private lemma cut_balance_of_flat {qp : QueueParams} (hb : 1 ≤ qp.b) (w : ℕ → ℝ)
    (hbal : ∀ m : ℕ, (qp.lam * w m - if 1 ≤ m then qp.lam * w (m - 1) else 0) +
      (qp.r2 * w m - if qp.b ≤ m then qp.r2 * w (m - qp.b) else 0) =
      qp.r1 * w (m + qp.b) - if qp.b ≤ m then qp.r1 * w m else 0) (n : ℕ) :
    let S : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.range k, w i
    qp.lam * w n + qp.r2 * (S (n + 1) - S (n + 1 - qp.b)) =
      qp.r1 * (S (n + 1 + qp.b) - S (max (n + 1) qp.b)) := by
  intro S
  have ht : ∀ k : ℕ,
      ∑ m ∈ Finset.range (k + 1), (qp.lam * w m - if 1 ≤ m then qp.lam * w (m - 1) else 0) =
        qp.lam * w k ∧
      ∑ m ∈ Finset.range (k + 1), (if qp.b ≤ m then qp.r2 * w (m - qp.b) else 0) =
        qp.r2 * S (k + 1 - qp.b) ∧
      ∑ m ∈ Finset.range (k + 1), (if qp.b ≤ m then qp.r1 * w m else 0) =
        qp.r1 * (S (max (k + 1) qp.b) - S qp.b) := fun k ↦ by
    induction k with
    | zero => simp [show ¬ qp.b ≤ 0 by omega, show 0 + 1 - qp.b = 0 by omega, max_eq_right hb, S]
    | succ k ih =>
      refine ⟨by rw [Finset.sum_range_succ, ih.1]; simp, ?_, ?_⟩
      · rw [Finset.sum_range_succ, ih.2.1]; by_cases hkb : qp.b ≤ k + 1
        · simp only [hkb, ↓reduceIte, show k + 1 + 1 - qp.b = (k + 1 - qp.b) + 1 by omega,
            S, Finset.sum_range_succ, mul_add]
        · simp [hkb, show k + 1 - qp.b = 0 by omega, show k + 1 + 1 - qp.b = 0 by omega, S]
      · rw [Finset.sum_range_succ, ih.2.2]; by_cases hkb : qp.b ≤ k + 1
        · simp only [hkb, ↓reduceIte, max_eq_left hkb, max_eq_left (show qp.b ≤ k + 1 + 1 by omega),
            S, Finset.sum_range_succ]; ring
        · simp [hkb, max_eq_right (show k + 1 ≤ qp.b by omega),
            max_eq_right (show k + 1 + 1 ≤ qp.b by omega)]
  have hshift : ∑ m ∈ Finset.range (n + 1), w (m + qp.b) = S (n + 1 + qp.b) - S qp.b := by
    have hsplit := Finset.sum_range_add w qp.b (n + 1)
    rw [show qp.b + (n + 1) = n + 1 + qp.b by omega,
      show ∑ m ∈ Finset.range (n + 1), w (qp.b + m) = ∑ m ∈ Finset.range (n + 1), w (m + qp.b) from
        Finset.sum_congr rfl fun m _ ↦ by rw [add_comm]] at hsplit; simp only [S]; linarith
  have hsum := Finset.sum_congr (s₁ := Finset.range (n + 1)) rfl fun m _ ↦ hbal m
  rw [Finset.sum_add_distrib, (ht n).1, Finset.sum_sub_distrib, ← Finset.mul_sum, (ht n).2.1,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hshift, (ht n).2.2] at hsum
  simp only [S] at hsum ⊢; linarith

/-- Exact cut-balance flow conservation for any invariant probability measure of `queueKernel qp`:
`λ + r₂ b = r₁ b (1 - ∑_{j : Fin b} π({(0, j)}))`. -/
theorem queue_flow_conservation_of_invariant {qp : QueueParams} (hqp : IsValidQueueParams qp)
    {π : Measure (ℕ × Fin qp.b)} [IsProbabilityMeasure π] (hinv : (queueKernel qp).Invariant π) :
    qp.lam + qp.r2 * (qp.b : ℝ) =
      qp.r1 * (qp.b : ℝ) * (1 - ∑ j : Fin qp.b, (π {(0, j)}).toReal) := by
  have hb : 0 < qp.b := queueParams_b_pos hqp
  let e := queueStateEquiv hb; let w : ℕ → ℝ := fun n ↦ (π {e.symm n}).toReal
  let S : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.range k, w i
  have hS : Tendsto S atTop (𝓝 1) := by
    have he : ∑' n : ℕ, π {e.symm n} = 1 := (e.symm.tsum_eq fun x ↦ π {x}).trans (by
      rw [← measure_iUnion (fun x y h ↦ Set.disjoint_singleton.mpr h)
        (fun x ↦ measurableSet_singleton x), Set.iUnion_of_singleton, measure_univ])
    have hs : Summable w := ENNReal.summable_toReal (by rw [he]; exact ENNReal.one_ne_top)
    have ht : ∑' n : ℕ, w n = 1 := by
      rw [← ENNReal.tsum_toReal_eq (fun n ↦ measure_ne_top π _), he, ENNReal.toReal_one]
    exact (ht ▸ hs.hasSum).tendsto_sum_nat
  have hbal : ∀ m : ℕ, (qp.lam * w m - if 1 ≤ m then qp.lam * w (m - 1) else 0) +
      (qp.r2 * w m - if qp.b ≤ m then qp.r2 * w (m - qp.b) else 0) =
      qp.r1 * w (m + qp.b) - if qp.b ≤ m then qp.r1 * w m else 0 := fun m ↦
    flat_balance_eq w m (((e.symm.hasSum_iff
      (f := fun x ↦ (π {x}).toReal * queueQBD qp x (e.symm m))).mpr
      ((invariant_queueKernel_iff_balance hqp π).mp hinv (e.symm m))).congr_fun fun i ↦ by
        simp only [Function.comp_apply, w, queueQBD_eq_queueFlatGen hqp, e, Equiv.apply_symm_apply])
  have hM : ∀ M : ℕ, qp.lam * S (M + qp.b) + qp.r2 * (∑ j ∈ Finset.range qp.b, S (M + 1 + j)) =
      qp.r1 * ((∑ j ∈ Finset.range qp.b, S (M + qp.b + 1 + j)) - (qp.b : ℝ) * S qp.b) := fun M ↦ by
    have hsum := Finset.sum_congr (s₁ := Finset.range (M + qp.b)) rfl
      fun n _ ↦ cut_balance_of_flat hqp.2.2.2 w hbal n
    have htel := sum_cut_telescopes S (by simp [S]) qp.b M
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      htel.1, htel.2] at hsum; exact hsum
  have hLHS : Tendsto
      (fun M : ℕ ↦ qp.lam * S (M + qp.b) + qp.r2 * (∑ j ∈ Finset.range qp.b, S (M + 1 + j)))
      atTop (𝓝 (qp.lam + qp.r2 * (qp.b : ℝ))) := by
    have h1 : Tendsto (fun M : ℕ ↦ qp.lam * S (M + qp.b)) atTop (𝓝 (qp.lam * 1)) :=
      (hS.comp (tendsto_add_atTop_nat qp.b)).const_mul qp.lam
    simpa only [mul_one] using h1.add ((tendsto_sum_range_shift hS 1 qp.b).const_mul qp.r2)
  have hRHS : Tendsto
      (fun M : ℕ ↦ qp.lam * S (M + qp.b) + qp.r2 * (∑ j ∈ Finset.range qp.b, S (M + 1 + j)))
      atTop (𝓝 (qp.r1 * (qp.b : ℝ) * (1 - S qp.b))) := by
    have h1 : Tendsto (fun M : ℕ ↦ ∑ j ∈ Finset.range qp.b, S (M + qp.b + 1 + j))
        atTop (𝓝 (qp.b : ℝ)) := (tendsto_sum_range_shift hS (qp.b + 1) qp.b).congr fun M ↦
      Finset.sum_congr rfl fun j _ ↦ by rw [← add_assoc M qp.b 1]
    have h2 := ((h1.sub tendsto_const_nhds).const_mul qp.r1).congr fun M ↦ (hM M).symm
    rwa [show qp.r1 * ((qp.b : ℝ) - (qp.b : ℝ) * S qp.b) =
      qp.r1 * (qp.b : ℝ) * (1 - S qp.b) by ring] at h2
  have hSb : S qp.b = ∑ j : Fin qp.b, (π {(0, j)}).toReal := by
    simp only [S, ← Fin.sum_univ_eq_sum_range w qp.b]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [w, e, queueStateEquiv_symm_apply, Nat.div_eq_of_lt j.isLt, Nat.mod_eq_of_lt j.isLt]
  rw [← hSb]; exact tendsto_nhds_unique hLHS hRHS

/-- Necessity direction of Theorem 2: if the uniformized queue Markov chain has a positive
recurrent state, then `IsSubcriticalQueue qp` (`λ + r₂ b < r₁ b`) holds. -/
theorem isSubcriticalQueue_of_isPositiveRecurrent {qp : QueueParams}
    (hqp : IsValidQueueParams qp) {x : ℕ × Fin qp.b}
    (hpr : @ProbabilityTheory.Kernel.IsPositiveRecurrent _ _ (queueKernel qp)
      (isMarkovKernel_queueKernel hqp) x) :
    IsSubcriticalQueue qp := by
  have _ := isMarkovKernel_queueKernel hqp; have _ := isIrreducible_queueKernel hqp
  let π := (queueKernel qp).excursionProbMeasure x
  have _ : IsProbabilityMeasure π := hpr.isProbabilityMeasure_excursionProbMeasure
  have hinv : (queueKernel qp).Invariant π := hpr.invariant_excursionProbMeasure
  let j0 : Fin qp.b := ⟨0, queueParams_b_pos hqp⟩
  have hsum_pos : 0 < ∑ j : Fin qp.b, (π {(0, j)}).toReal :=
    lt_of_lt_of_le (ENNReal.toReal_pos
      (hinv.apply_singleton_pos_of_isIrreducible (0, j0)).ne' (measure_ne_top π _))
      (Finset.single_le_sum (f := fun j : Fin qp.b ↦ (π {(0, j)}).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ j0))
  have hr1b : 0 < qp.r1 * (qp.b : ℝ) := mul_pos hqp.2.1 (Nat.cast_pos.mpr (queueParams_b_pos hqp))
  rw [IsSubcriticalQueue, queue_flow_conservation_of_invariant hqp hinv]; nlinarith

end UniformizedKernelAndNecessity

end Papers.arxiv_2210_14003
