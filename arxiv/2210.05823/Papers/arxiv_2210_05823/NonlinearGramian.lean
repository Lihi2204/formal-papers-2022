module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Raymond Cheng and Christopher Felder,
"On Interpolation by Functions in \ell_A^p", arXiv:2210.05823 (v1),
https://arxiv.org/abs/2210.05823. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Papers.arxiv_2210_05823.Boundedness

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Finite Matrix Analysis, Extremal Pairs, and Nonlinear Gramian Equations in $\ell^p_A$

Section 5B (`\label{matrix-analysis}`, lines 845--982: `\eqref{ducksauce}`, repaired Lemma 5.2,
Theorem 5.3, Corollary 5.4, and Remark 5.5) of Raymond Cheng and Christopher Felder, *On
Interpolation by Functions in $\ell_A^p$* (`arXiv:2210.05823v1`), formalized under standard Lean
axioms. Lemma 5.2 counterexamples, Theorem 5.6, and Proposition 5.7 live in `TruncationNorms.lean`.

## Main declarations

* `LpAnalytic.finPsiOp`, `LpAnalytic.finPsiTranspose`, `LpAnalytic.finPairing`,
  `LpAnalytic.finSignedPow`: finite `\eqref{ducksauce}` operator, transpose, pairing, and signed
  power (all inside `Papers.arxiv_2210_05823`).
* `LpAnalytic.exists_extremalPair_finPsiOp`: repaired Lemma 5.2.
* `LpAnalytic.finPsiOp_div_opNorm_eq_dualSignedPow`,
  `LpAnalytic.finPsiTranspose_div_opNorm_eq_finSignedPow`: Theorem 5.3.
* `LpAnalytic.nonlinearGramianA`, `LpAnalytic.nonlinearGramianB`,
  `LpAnalytic.nonlinearGramianA_eq_self`, `LpAnalytic.nonlinearGramianB_eq_self`: Corollary 5.4.
* `LpAnalytic.finPsiAdjoint`, `LpAnalytic.nonlinearGramianA_two_eq_gramian`: Remark 5.5 ($p = 2$).

## Source correspondence

* `Cheng_Felder_Interpolation.tex`, Section 5B (`\eqref{ducksauce}`,
  Theorem 5.3, Corollary 5.4, Remark 5.5, lines 847--982).

## Formalization Notes

* **Lemma 5.2 (`\label{previouslemma}`, `arXiv:2210.05823v1`, lines 857--865)**: Printed Lemma
  5.2 writes $\tilde{b} \in \ell^q_A$ and $\|\Psi^T \tilde{b}\|_q = \|\Psi\|$, whereas pairing
  requires $\tilde{b} \in \ell^p_A$ and $\|\Psi^T \tilde{b}\|_p = \|\Psi\|$
  (`TruncationNorms.lean`).
-/

public section

namespace Papers.arxiv_2210_05823

open Complex Filter Metric Set
open scoped ComplexConjugate ENNReal NNReal Real Topology

namespace LpAnalytic

/-! ### Finite Normalized-Kernel Matrix $\Psi$ (`\eqref{ducksauce}`), $\Psi^T$, and Pairing -/

section FiniteMatrixAndPairing

private lemma weight_pos_of_mem {q : ℝ} (hq : 0 < q) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    0 < (1 - ‖w‖ ^ q) ^ (1 / q) :=
  Real.rpow_pos_of_pos (sub_pos.mpr (Real.rpow_lt_one (norm_nonneg w)
    (mem_ball_zero_iff.mp hw) hq)) _

private lemma norm_normalizedEvalKernel (q : ℝ) [Fact (1 ≤ q)] {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖((1 - ‖w‖ ^ q) ^ (1 / q) : ℝ) • evalKernel q w hw‖ = 1 := by
  have hpos := weight_pos_of_mem (zero_lt_one.trans_le (Fact.out : 1 ≤ q)) hw
  rw [norm_smul, Real.norm_of_nonneg hpos.le, norm_evalKernel q w hw, mul_one_div_cancel hpos.ne']

private lemma piLp_norm_eq_sum {r : ℝ} (hr : 0 < r) {n : ℕ}
    (a : PiLp (ENNReal.ofReal r) (fun _ : Fin (n + 1) ↦ ℂ)) :
    ‖a‖ = (∑ k : Fin (n + 1), ‖a k‖ ^ r) ^ (1 / r) := by
  have ht : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr.le
  have h := PiLp.norm_eq_sum (ht.symm ▸ hr) a; rwa [ht] at h

private lemma piLp_norm_rpow_eq_sum {r : ℝ} (hr : 0 < r) {n : ℕ}
    (a : PiLp (ENNReal.ofReal r) (fun _ : Fin (n + 1) ↦ ℂ)) :
    ‖a‖ ^ r = ∑ k : Fin (n + 1), ‖a k‖ ^ r := by
  rw [piLp_norm_eq_sum hr a, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦
    Real.rpow_nonneg (norm_nonneg _) r), one_div_mul_cancel hr.ne', Real.rpow_one]

private lemma piLp_single_norm {r : ℝ} (hr : 0 < r) {n : ℕ}
    (k₀ : Fin (n + 1)) (c : ℂ) :
    ‖(WithLp.equiv (ENNReal.ofReal r) (Fin (n + 1) → ℂ)).symm
      (fun k : Fin (n + 1) ↦ if k = k₀ then c else 0)‖ = ‖c‖ := by
  rw [piLp_norm_eq_sum hr, Finset.sum_eq_single k₀]
  · simp [one_div, Real.rpow_rpow_inv (norm_nonneg c) hr.ne']
  · intro k _ hne; simp [hne, Real.zero_rpow hr.ne']
  · intro hk; exact absurd (Finset.mem_univ k₀) hk

private lemma coeff_finset_sum {p : ℝ} {ι : Type*} (s : Finset ι) (F : ι → LpAnalytic p)
    (j : ℕ) : (∑ i ∈ s, F i).coeff j = ∑ i ∈ s, (F i).coeff j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih => rw [Finset.sum_insert his, coeff_add, ih, Finset.sum_insert his]

/-- Finite normalized-kernel synthesis operator $\Psi : \ell^q(\{0, \dots, n\}) \to \ell^q_A$
(`\eqref{ducksauce}`), mapping $a \mapsto \sum_{k=0}^n a_k (1 - |z_k|^q)^{1/q} \Lambda_{z_k}$. -/
noncomputable def finPsiOp (q : ℝ) [Fact (1 ≤ q)] (n : ℕ) (z : ℕ → ℂ)
    (hz : ∀ k ≤ n, z k ∈ ball (0 : ℂ) 1) :
    PiLp (ENNReal.ofReal q) (fun _ : Fin (n + 1) ↦ ℂ) →L[ℂ] LpAnalytic q :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ ∑ k : Fin (n + 1), a k •
        (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) •
          evalKernel q (z k) (hz k (Nat.lt_succ_iff.mp k.isLt)))
      map_add' := fun a b ↦ (Finset.sum_congr rfl fun k _ ↦ by
        change (a k + b k) • _ = _; rw [add_smul]).trans Finset.sum_add_distrib
      map_smul' := fun c a ↦ by
        rw [RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by change (c * a k) • _ = _; rw [smul_smul] }
    ((n : ℝ) + 1) fun a ↦ (norm_sum_le Finset.univ _).trans <| by
      calc ∑ k : Fin (n + 1), ‖a k • (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) •
              evalKernel q (z k) (hz k (Nat.lt_succ_iff.mp k.isLt)))‖
          = ∑ k : Fin (n + 1), ‖a k‖ := Finset.sum_congr rfl fun k _ ↦ by
              rw [norm_smul, norm_normalizedEvalKernel q _, mul_one]
        _ ≤ ∑ _k : Fin (n + 1), ‖a‖ := Finset.sum_le_sum fun k _ ↦ PiLp.norm_apply_le a k
        _ = ((n : ℝ) + 1) * ‖a‖ := by simp [Nat.cast_add]

theorem finPsiOp_def (q : ℝ) [Fact (1 ≤ q)] (n : ℕ) (z : ℕ → ℂ)
    (hz : ∀ k ≤ n, z k ∈ ball (0 : ℂ) 1)
    (a : PiLp (ENNReal.ofReal q) (fun _ : Fin (n + 1) ↦ ℂ)) :
    finPsiOp q n z hz a = ∑ k : Fin (n + 1), a k • (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) •
      evalKernel q (z k) (hz k (Nat.lt_succ_iff.mp k.isLt))) := by rfl

@[simp] theorem finPsiOp_apply (q : ℝ) [Fact (1 ≤ q)] (n : ℕ) (z : ℕ → ℂ)
    (hz : ∀ k ≤ n, z k ∈ ball (0 : ℂ) 1)
    (a : PiLp (ENNReal.ofReal q) (fun _ : Fin (n + 1) ↦ ℂ)) :
    finPsiOp q n z hz a = ∑ k : Fin (n + 1), a k • (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) •
      evalKernel q (z k) (hz k (Nat.lt_succ_iff.mp k.isLt))) := by rfl

theorem finPsiOp_coeff (q : ℝ) [Fact (1 ≤ q)] (n : ℕ) (z : ℕ → ℂ)
    (hz : ∀ k ≤ n, z k ∈ ball (0 : ℂ) 1)
    (a : PiLp (ENNReal.ofReal q) (fun _ : Fin (n + 1) ↦ ℂ)) (j : ℕ) :
    (finPsiOp q n z hz a).coeff j = ∑ k : Fin (n + 1),
      a k * (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ) * (z k) ^ j := by
  rw [finPsiOp_def, coeff_finset_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change (a k • ((((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ) •
    evalKernel q (z k) (hz k (Nat.lt_succ_iff.mp k.isLt)))).coeff j = _
  rw [coeff_smul, coeff_smul, evalKernel_coeff]; ring

/-- Finite transpose operator $\Psi^T : \ell^p_A \to \ell^p(\{0, \dots, n\})$ sending
$b \mapsto (k \mapsto (1 - |z_k|^q)^{1/q} b(z_k))$. -/
noncomputable def finPsiTranspose (p q : ℝ) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (_hpq : p.HolderConjugate q) (n : ℕ) (z : ℕ → ℂ)
    (hz : ∀ k ≤ n, z k ∈ ball (0 : ℂ) 1) :
    LpAnalytic p →L[ℂ] PiLp (ENNReal.ofReal p) (fun _ : Fin (n + 1) ↦ ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun b ↦ (WithLp.equiv (ENNReal.ofReal p) (Fin (n + 1) → ℂ)).symm
        fun k ↦ (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ) * b (z k)
      map_add' := fun b₁ b₂ ↦ by ext k; simp [add_apply, mul_add]
      map_smul' := fun c b ↦ by ext k; simp [smul_apply]; ring }
    ((n : ℝ) + 1) fun b ↦ by
      have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
      have hcoord (k : Fin (n + 1)) :
          ‖(((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ) * b (z k)‖ ≤ ‖b‖ := by
        let col := ((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) •
          evalKernel q (z k) (hz k (Nat.lt_succ_iff.mp k.isLt))
        have hcol : pairing b col = (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ) * b (z k) := by
          change pairing b ((((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ) • evalKernel q (z k) _) = _
          rw [pairing_smul_right, pairing_evalKernel]
        rw [← hcol]
        exact (norm_pairing_le _hpq b col).trans (by rw [norm_normalizedEvalKernel q _, mul_one])
      rw [piLp_norm_eq_sum hp0]
      calc (∑ k : Fin (n + 1), ‖(((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ) * b (z k)‖ ^ p) ^ (1 / p)
          ≤ (∑ _k : Fin (n + 1), ‖b‖ ^ p) ^ (1 / p) := by gcongr with k _; exact hcoord k
        _ = ((n : ℝ) + 1) ^ (1 / p) * ‖b‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
              Nat.cast_one, Real.mul_rpow (by positivity) (Real.rpow_nonneg (norm_nonneg b) p),
              ← Real.rpow_mul (norm_nonneg b), mul_one_div_cancel hp0.ne', Real.rpow_one]
        _ ≤ ((n : ℝ) + 1) * ‖b‖ := by
            gcongr; exact Real.rpow_le_self_of_one_le (by linarith) ((div_le_one hp0).mpr Fact.out)

theorem finPsiTranspose_def (p q : ℝ) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) (n : ℕ) (z : ℕ → ℂ) (hz : ∀ k ≤ n, z k ∈ ball (0 : ℂ) 1)
    (b : LpAnalytic p) : finPsiTranspose p q hpq n z hz b =
      (WithLp.equiv (ENNReal.ofReal p) (Fin (n + 1) → ℂ)).symm
        fun k ↦ (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ) * b (z k) := by rfl

@[simp] theorem finPsiTranspose_apply (p q : ℝ) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) (n : ℕ) (z : ℕ → ℂ) (hz : ∀ k ≤ n, z k ∈ ball (0 : ℂ) 1)
    (b : LpAnalytic p) (k : Fin (n + 1)) :
    finPsiTranspose p q hpq n z hz b k =
      (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ) * b (z k) := by rfl

/-- Finite bilinear pairing $\langle a, c \rangle = \sum_{k=0}^n a_k c_k$ on `PiLp`. -/
def finPairing {r s : ℝ} {n : ℕ} (a : PiLp (ENNReal.ofReal r) (fun _ : Fin (n + 1) ↦ ℂ))
    (c : PiLp (ENNReal.ofReal s) (fun _ : Fin (n + 1) ↦ ℂ)) : ℂ := ∑ k : Fin (n + 1), a k * c k

theorem finPairing_def {r s : ℝ} {n : ℕ} (a : PiLp (ENNReal.ofReal r) (fun _ : Fin (n + 1) ↦ ℂ))
    (c : PiLp (ENNReal.ofReal s) (fun _ : Fin (n + 1) ↦ ℂ)) :
    finPairing a c = ∑ k : Fin (n + 1), a k * c k := by rfl

theorem finPairing_comm {r s : ℝ} {n : ℕ} (a : PiLp (ENNReal.ofReal r) (fun _ : Fin (n + 1) ↦ ℂ))
    (c : PiLp (ENNReal.ofReal s) (fun _ : Fin (n + 1) ↦ ℂ)) :
    finPairing a c = finPairing c a := Finset.sum_congr rfl fun k _ ↦ mul_comm (a k) (c k)

@[simp] theorem finPairing_zero_left {r s : ℝ} {n : ℕ}
    (c : PiLp (ENNReal.ofReal s) (fun _ : Fin (n + 1) ↦ ℂ)) :
    finPairing (0 : PiLp (ENNReal.ofReal r) (fun _ : Fin (n + 1) ↦ ℂ)) c = 0 := by simp [finPairing]

@[simp] theorem finPairing_zero_right {r s : ℝ} {n : ℕ}
    (a : PiLp (ENNReal.ofReal r) (fun _ : Fin (n + 1) ↦ ℂ)) :
    finPairing a (0 : PiLp (ENNReal.ofReal s) (fun _ : Fin (n + 1) ↦ ℂ)) = 0 := by simp [finPairing]

theorem finPairing_smul_left {r s : ℝ} {n : ℕ} (α : ℂ)
    (a : PiLp (ENNReal.ofReal r) (fun _ : Fin (n + 1) ↦ ℂ))
    (c : PiLp (ENNReal.ofReal s) (fun _ : Fin (n + 1) ↦ ℂ)) :
    finPairing (α • a) c = α * finPairing a c := by
  simp only [finPairing, PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

theorem finPairing_smul_right {r s : ℝ} {n : ℕ} (α : ℂ)
    (a : PiLp (ENNReal.ofReal r) (fun _ : Fin (n + 1) ↦ ℂ))
    (c : PiLp (ENNReal.ofReal s) (fun _ : Fin (n + 1) ↦ ℂ)) :
    finPairing a (α • c) = α * finPairing a c := by
  rw [finPairing_comm, finPairing_smul_left, finPairing_comm]

/-- Finite Hölder inequality $|\langle a, c \rangle| \le \|a\|_p \|c\|_q$ on `PiLp`. -/
theorem norm_finPairing_le {r s : ℝ}
    (hrs : r.HolderConjugate s) {n : ℕ}
    (a : PiLp (ENNReal.ofReal r) (fun _ : Fin (n + 1) ↦ ℂ))
    (c : PiLp (ENNReal.ofReal s) (fun _ : Fin (n + 1) ↦ ℂ)) :
    ‖finPairing a c‖ ≤ ‖a‖ * ‖c‖ := by
  rw [finPairing_def]
  calc ‖∑ k : Fin (n + 1), a k * c k‖ ≤ ∑ k : Fin (n + 1), ‖a k‖ * ‖c k‖ := by
        simpa only [norm_mul] using norm_sum_le Finset.univ fun k ↦ a k * c k
    _ ≤ (∑ k : Fin (n + 1), ‖a k‖ ^ r) ^ (1 / r) *
          (∑ k : Fin (n + 1), ‖c k‖ ^ s) ^ (1 / s) :=
        Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hrs
          (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _)
    _ = ‖a‖ * ‖c‖ := by rw [piLp_norm_eq_sum hrs.pos, piLp_norm_eq_sum hrs.symm.pos]

/-- Finite transpose duality identity $\langle \Psi^T b, a \rangle = \langle b, \Psi a \rangle$. -/
theorem finPairing_finPsiTranspose_eq_pairing_finPsiOp {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {n : ℕ} {z : ℕ → ℂ} (hz : ∀ k ≤ n, z k ∈ ball (0 : ℂ) 1)
    (b : LpAnalytic p) (a : PiLp (ENNReal.ofReal q) (fun _ : Fin (n + 1) ↦ ℂ)) :
    finPairing (finPsiTranspose p q hpq n z hz b) a = pairing b (finPsiOp q n z hz a) := by
  have hsum : ∀ s : Finset (Fin (n + 1)),
      pairing b (∑ k ∈ s, a k • (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) •
        evalKernel q (z k) (hz k (Nat.lt_succ_iff.mp k.isLt)))) =
        ∑ k ∈ s, (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ) * b (z k) * a k := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hks ih =>
      rw [Finset.sum_insert hks, pairing_add_right hpq]
      change pairing b (a k • ((((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ) •
        evalKernel q (z k) (hz k (Nat.lt_succ_iff.mp k.isLt)))) + _ = _
      rw [pairing_smul_right, pairing_smul_right, pairing_evalKernel, ih, Finset.sum_insert hks]
      ring
  rw [finPsiOp_def, hsum Finset.univ, finPairing_def]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Upper bound $\|\Psi\| \le (n + 1)^{1 / p}$ (`Cheng_Felder_Interpolation.tex`, lines
868--872). -/
theorem norm_finPsiOp_le {p q : ℝ} [Fact (1 ≤ q)] (hpq : p.HolderConjugate q)
    (n : ℕ) (z : ℕ → ℂ) (hz : ∀ k ≤ n, z k ∈ ball (0 : ℂ) 1) :
    ‖finPsiOp q n z hz‖ ≤ ((n : ℝ) + 1) ^ (1 / p) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a ↦ ?_
  rw [finPsiOp_def]
  calc ‖∑ k : Fin (n + 1), a k • (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) •
          evalKernel q (z k) (hz k (Nat.lt_succ_iff.mp k.isLt)))‖
      ≤ ∑ k : Fin (n + 1), (1 : ℝ) * ‖a k‖ := (norm_sum_le Finset.univ _).trans <|
          Finset.sum_le_sum fun k _ ↦ by
            rw [norm_smul, norm_normalizedEvalKernel q _, one_mul, mul_one]
    _ ≤ (∑ _k : Fin (n + 1), (1 : ℝ) ^ p) ^ (1 / p) *
          (∑ k : Fin (n + 1), ‖a k‖ ^ q) ^ (1 / q) :=
        Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
          (fun _ _ ↦ zero_le_one) (fun _ _ ↦ norm_nonneg _)
    _ = ((n : ℝ) + 1) ^ (1 / p) * ‖a‖ := by
        simp [Real.one_rpow, Nat.cast_add, piLp_norm_eq_sum hpq.symm.pos]

/-- Lower bound $1 \le \|\Psi\|$ by testing on the $0$-th standard basis vector. -/
theorem one_le_norm_finPsiOp (q : ℝ) [Fact (1 ≤ q)] (n : ℕ) (z : ℕ → ℂ)
    (hz : ∀ k ≤ n, z k ∈ ball (0 : ℂ) 1) : 1 ≤ ‖finPsiOp q n z hz‖ := by
  let e₀ : PiLp (ENNReal.ofReal q) (fun _ : Fin (n + 1) ↦ ℂ) :=
    (WithLp.equiv (ENNReal.ofReal q) (Fin (n + 1) → ℂ)).symm fun k ↦ if k = 0 then 1 else 0
  have he₀ : ‖e₀‖ = 1 := by
    simpa [e₀] using piLp_single_norm (zero_lt_one.trans_le Fact.out) (0 : Fin (n + 1)) 1
  have hval : ‖finPsiOp q n z hz e₀‖ = 1 := by
    rw [finPsiOp_def, Finset.sum_eq_single (0 : Fin (n + 1))]
    · rw [show e₀ 0 = 1 from rfl, one_smul, norm_normalizedEvalKernel q _]
    · intro k _ hk
      change (if k = 0 then (1 : ℂ) else 0) • _ = 0
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, zero_smul]
    · intro hk; exact absurd (Finset.mem_univ (0 : Fin (n + 1))) hk
  have hle := (finPsiOp q n z hz).le_opNorm e₀; rwa [he₀, mul_one, hval] at hle

theorem norm_finPsiOp_pos (q : ℝ) [Fact (1 ≤ q)] (n : ℕ) (z : ℕ → ℂ)
    (hz : ∀ k ≤ n, z k ∈ ball (0 : ℂ) 1) : 0 < ‖finPsiOp q n z hz‖ :=
  zero_lt_one.trans_le (one_le_norm_finPsiOp q n z hz)

/-- Coordinatewise signed conjugate power on finite `PiLp`. -/
noncomputable def finSignedPow {r s : ℝ} {n : ℕ} (_hrs : r.HolderConjugate s)
    (a : PiLp (ENNReal.ofReal r) (fun _ : Fin (n + 1) ↦ ℂ)) :
    PiLp (ENNReal.ofReal s) (fun _ : Fin (n + 1) ↦ ℂ) :=
  (WithLp.equiv (ENNReal.ofReal s) (Fin (n + 1) → ℂ)).symm fun k ↦ signedPow (a k) (r - 1)

theorem finSignedPow_def {r s : ℝ} {n : ℕ} (hrs : r.HolderConjugate s)
    (a : PiLp (ENNReal.ofReal r) (fun _ : Fin (n + 1) ↦ ℂ)) :
    finSignedPow hrs a = (WithLp.equiv (ENNReal.ofReal s) (Fin (n + 1) → ℂ)).symm
      fun k ↦ signedPow (a k) (r - 1) := by rfl

@[simp] theorem finSignedPow_apply {r s : ℝ} {n : ℕ} (hrs : r.HolderConjugate s)
    (a : PiLp (ENNReal.ofReal r) (fun _ : Fin (n + 1) ↦ ℂ)) (k : Fin (n + 1)) :
    finSignedPow hrs a k = signedPow (a k) (r - 1) := by rfl

@[simp] theorem finSignedPow_zero {r s : ℝ} {n : ℕ} (hrs : r.HolderConjugate s) :
    finSignedPow hrs (0 : PiLp (ENNReal.ofReal r) (fun _ : Fin (n + 1) ↦ ℂ)) = 0 := by ext k; simp

theorem finSignedPow_smul {r s : ℝ} {n : ℕ}
    (hrs : r.HolderConjugate s) (c : ℂ)
    (a : PiLp (ENNReal.ofReal r) (fun _ : Fin (n + 1) ↦ ℂ)) :
    finSignedPow hrs (c • a) = signedPow c (r - 1) • finSignedPow hrs a := by
  ext k; simp [signedPow_mul (sub_pos.mpr hrs.lt)]

@[simp] theorem norm_finSignedPow {r s : ℝ} {n : ℕ}
    (hrs : r.HolderConjugate s) (a : PiLp (ENNReal.ofReal r) (fun _ : Fin (n + 1) ↦ ℂ)) :
    ‖finSignedPow hrs a‖ = ‖a‖ ^ (r - 1) := by
  have ha0 : 0 ≤ ‖a‖ := by
    rw [piLp_norm_eq_sum hrs.pos]
    exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
  have hfa0 : 0 ≤ ‖finSignedPow hrs a‖ := by
    rw [piLp_norm_eq_sum hrs.symm.pos]
    exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
  rw [← Real.rpow_left_inj hfa0 (Real.rpow_nonneg ha0 _) hrs.symm.ne_zero,
    piLp_norm_rpow_eq_sum hrs.symm.pos, ← Real.rpow_mul ha0, hrs.sub_one_mul_conj,
    piLp_norm_rpow_eq_sum hrs.pos]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [finSignedPow_apply, norm_signedPow (sub_pos.mpr hrs.lt),
    ← Real.rpow_mul (norm_nonneg _), hrs.sub_one_mul_conj]

theorem finPairing_self_finSignedPow {r s : ℝ} {n : ℕ}
    (hrs : r.HolderConjugate s) (a : PiLp (ENNReal.ofReal r) (fun _ : Fin (n + 1) ↦ ℂ)) :
    finPairing a (finSignedPow hrs a) = ((‖a‖ ^ r : ℝ) : ℂ) := by
  rw [finPairing_def, piLp_norm_rpow_eq_sum hrs.pos, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [finSignedPow_apply, mul_signedPow_self (sub_pos.mpr hrs.lt), sub_add_cancel]

theorem finPairing_finSignedPow_self {r s : ℝ} {n : ℕ}
    (hrs : r.HolderConjugate s) (a : PiLp (ENNReal.ofReal r) (fun _ : Fin (n + 1) ↦ ℂ)) :
    finPairing (finSignedPow hrs a) a = ((‖a‖ ^ r : ℝ) : ℂ) := by
  rw [finPairing_comm, finPairing_self_finSignedPow]

@[simp] theorem finSignedPow_finSignedPow {r s : ℝ} {n : ℕ} (hrs : r.HolderConjugate s)
    (a : PiLp (ENNReal.ofReal r) (fun _ : Fin (n + 1) ↦ ℂ)) :
    finSignedPow hrs.symm (finSignedPow hrs a) = a := by ext k; simp [signedPow_signedPow hrs]

private lemma piLp_toSeq_memLp {r : ℝ} (hr : 0 < r) {n : ℕ}
    (a : PiLp (ENNReal.ofReal r) (fun _ : Fin (n + 1) ↦ ℂ)) :
    ∃ x : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal r),
      (∀ k : Fin (n + 1), x k.1 = a k) ∧ (∀ k : ℕ, n + 1 ≤ k → x k = 0) ∧ ‖x‖ = ‖a‖ := by
  let f : ℕ → ℂ := fun k ↦ if hk : k < n + 1 then a ⟨k, hk⟩ else 0
  have hfk (k : ℕ) (hk : n + 1 ≤ k) : f k = 0 :=
    dite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_lt.mpr hk)
  have hfk_fin (k : Fin (n + 1)) : f k.1 = a k := by
    dsimp [f]; rw [ite_eq_left_iff.mpr fun h ↦ absurd k.isLt h]
  have hf_mem : Memℓp f (ENNReal.ofReal r) := by
    rw [memℓp_gen_iff (by rw [ENNReal.toReal_ofReal hr.le]; exact hr), ENNReal.toReal_ofReal hr.le]
    exact summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk ↦ by
      rw [hfk k (Nat.not_lt.mp (Finset.mem_range.not.mp hk)), norm_zero, Real.zero_rpow hr.ne']
  let x : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal r) := ⟨f, hf_mem⟩
  refine ⟨x, hfk_fin, hfk, ?_⟩
  have hht : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr.le
  have ha0 : 0 ≤ ‖a‖ := by
    rw [piLp_norm_eq_sum hr]
    exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
  have hx0 : 0 ≤ ‖x‖ := by
    rw [lp.norm_eq_tsum_rpow (hht.symm ▸ hr) x]
    exact Real.rpow_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
  rw [← Real.rpow_left_inj hx0 ha0 hr.ne', piLp_norm_rpow_eq_sum hr a]
  have hxt := lp.norm_rpow_eq_tsum (hht.symm ▸ hr) x
  rw [hht] at hxt; rw [hxt, tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦ by
    change ‖f k‖ ^ r = 0
    rw [hfk k (Nat.not_lt.mp (Finset.mem_range.not.mp hk)), norm_zero, Real.zero_rpow hr.ne'],
    ← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ‖x k‖ ^ r) (n + 1)]
  exact Finset.sum_congr rfl fun k _ ↦ by change ‖f k.1‖ ^ r = _; rw [hfk_fin k]

/-- Uniqueness of norming functionals on finite `PiLp` ($1 < r < \infty$). -/
theorem eq_finSignedPow_of_norm_eq_one_of_finPairing_eq_one {r s : ℝ} {n : ℕ}
    [Fact (1 ≤ r)] (hrs : r.HolderConjugate s)
    {a : PiLp (ENNReal.ofReal r) (fun _ : Fin (n + 1) ↦ ℂ)} (ha : ‖a‖ = 1)
    {c : PiLp (ENNReal.ofReal s) (fun _ : Fin (n + 1) ↦ ℂ)} (hc_norm : ‖c‖ ≤ 1)
    (hc_pair : finPairing a c = 1) : c = finSignedPow hrs a := by
  obtain ⟨x, hxk, hx0, hxn⟩ := piLp_toSeq_memLp hrs.pos a
  obtain ⟨y, hyk, _, hyn⟩ := piLp_toSeq_memLp hrs.symm.pos c
  have hx_ne : x ≠ 0 := fun h0 ↦ by have := hxn; simp [h0, ha] at this
  have hxy_pair : (∑' k : ℕ, x k * y k) = (‖x‖ : ℂ) := by
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦ by
      rw [hx0 k (Nat.not_lt.mp (Finset.mem_range.not.mp hk)), zero_mul],
      ← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ x k * y k) (n + 1), hxn, ha, Complex.ofReal_one,
      ← hc_pair, finPairing_def]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hxk k, hyk k]
  ext k
  have hk := eq_of_norm_le_one_of_tsum_mul_eq_norm hrs hx_ne (hyn.trans_le hc_norm) hxy_pair k.1
  rw [hyk k, hxk k, hxn, ha] at hk; simpa using hk

theorem norm_finPsiTranspose_apply_le {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {n : ℕ} {z : ℕ → ℂ} (hz : ∀ k ≤ n, z k ∈ ball (0 : ℂ) 1)
    (b : LpAnalytic p) : ‖finPsiTranspose p q hpq n z hz b‖ ≤ ‖finPsiOp q n z hz‖ * ‖b‖ := by
  let v := finPsiTranspose p q hpq n z hz b
  rcases eq_or_ne v 0 with hv0 | hv_ne; · change ‖v‖ ≤ _; rw [hv0, norm_zero]; positivity
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let u : PiLp (ENNReal.ofReal q) (fun _ : Fin (n + 1) ↦ ℂ) :=
    (((‖v‖ ^ (p - 1))⁻¹ : ℝ) : ℂ) • finSignedPow hpq v
  have hu_norm : ‖u‖ = 1 := by
    change ‖(((‖v‖ ^ (p - 1))⁻¹ : ℝ) : ℂ) • finSignedPow hpq v‖ = 1
    rw [norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hv_pos.le _)),
      norm_finSignedPow, inv_mul_cancel₀ (Real.rpow_pos_of_pos hv_pos _).ne']
  have hpair : finPairing v u = (‖v‖ : ℂ) := by
    change finPairing v ((((‖v‖ ^ (p - 1))⁻¹ : ℝ) : ℂ) • finSignedPow hpq v) = (‖v‖ : ℂ)
    rw [finPairing_smul_right, finPairing_self_finSignedPow, ← Complex.ofReal_mul,
      ← Real.rpow_neg_one (‖v‖ ^ (p - 1)), ← Real.rpow_mul hv_pos.le, ← Real.rpow_add hv_pos]
    congr 1; rw [show (p - 1) * -1 + p = 1 by ring, Real.rpow_one]
  calc ‖v‖ = ‖(‖v‖ : ℂ)‖ := (Complex.norm_of_nonneg hv_pos.le).symm
    _ = ‖pairing b (finPsiOp q n z hz u)‖ := by
        rw [← hpair, finPairing_finPsiTranspose_eq_pairing_finPsiOp]
    _ ≤ ‖b‖ * (‖finPsiOp q n z hz‖ * ‖u‖) := (norm_pairing_le hpq b _).trans
        (mul_le_mul_of_nonneg_left ((finPsiOp q n z hz).le_opNorm u) (norm_nonneg b))
    _ = ‖finPsiOp q n z hz‖ * ‖b‖ := by rw [hu_norm, mul_one, mul_comm]

theorem norm_finPsiTranspose_eq_norm_finPsiOp {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) (n : ℕ) (z : ℕ → ℂ) (hz : ∀ k ≤ n, z k ∈ ball (0 : ℂ) 1) :
    ‖finPsiTranspose p q hpq n z hz‖ = ‖finPsiOp q n z hz‖ := by
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (norm_finPsiTranspose_apply_le hpq hz))
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun a ↦ ?_)
  let y := finPsiOp q n z hz a
  rcases eq_or_ne y 0 with hy0 | hy_ne; · change ‖y‖ ≤ _; rw [hy0, norm_zero]; positivity
  let b : LpAnalytic p := normingDual hpq.symm y
  have hb_norm : ‖b‖ = 1 := norm_normingDual hpq.symm hy_ne
  have hpair : pairing b y = (‖y‖ : ℂ) := by
    rw [pairing_comm]; exact pairing_self_normingDual hpq.symm y
  calc ‖y‖ = ‖(‖y‖ : ℂ)‖ := (Complex.norm_of_nonneg (norm_nonneg y)).symm
    _ = ‖finPairing (finPsiTranspose p q hpq n z hz b) a‖ := by
        rw [← hpair, finPairing_finPsiTranspose_eq_pairing_finPsiOp]
    _ ≤ (‖finPsiTranspose p q hpq n z hz‖ * ‖b‖) * ‖a‖ :=
        (norm_finPairing_le hpq _ a).trans (mul_le_mul_of_nonneg_right
          ((finPsiTranspose p q hpq n z hz).le_opNorm b) (norm_nonneg a))
    _ = ‖finPsiTranspose p q hpq n z hz‖ * ‖a‖ := by rw [hb_norm, mul_one]

end FiniteMatrixAndPairing

/-! ### Repaired Lemma 5.2 and Theorem 5.3 -/

section Lemma52AndTheorem53

/-- **Repaired Lemma 5.2** of `Cheng_Felder_Interpolation.tex`:
for Hölder conjugate $1 < p, q < \infty$ and points $z_0, \dots, z_n \in B(0, 1)$, there exist unit
vectors $\tilde{a} \in \ell^q(\{0, \dots, n\})$ and $\tilde{b} \in \ell^p_A$ such that
$\|\Psi \tilde{a}\|_q = \|\Psi\|$, $\|\Psi^T \tilde{b}\|_p = \|\Psi\|$, and
$\langle \tilde{b}, \Psi \tilde{a} \rangle = \|\Psi\|$. -/
theorem exists_extremalPair_finPsiOp {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) (n : ℕ) (z : ℕ → ℂ) (hz : ∀ k ≤ n, z k ∈ ball (0 : ℂ) 1) :
    ∃ (aTilde : PiLp (ENNReal.ofReal q) (fun _ : Fin (n + 1) ↦ ℂ)) (bTilde : LpAnalytic p),
      ‖aTilde‖ = 1 ∧ ‖bTilde‖ = 1 ∧
        ‖finPsiOp q n z hz aTilde‖ = ‖finPsiOp q n z hz‖ ∧
        ‖finPsiTranspose p q hpq n z hz bTilde‖ = ‖finPsiOp q n z hz‖ ∧
        pairing bTilde (finPsiOp q n z hz aTilde) = (‖finPsiOp q n z hz‖ : ℂ) := by
  let E := PiLp (ENNReal.ofReal q) (fun _ : Fin (n + 1) ↦ ℂ)
  let equiv := PiLp.continuousLinearEquiv (ENNReal.ofReal q) ℂ (fun _ : Fin (n + 1) ↦ ℂ)
  have _ : FiniteDimensional ℂ E := equiv.symm.toLinearEquiv.finiteDimensional
  have _ : ProperSpace E := FiniteDimensional.proper ℂ E
  let e₀ : E := (WithLp.equiv (ENNReal.ofReal q) (Fin (n + 1) → ℂ)).symm
    fun k ↦ if k = 0 then 1 else 0
  have he₀ : e₀ ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm]
    simpa [e₀] using piLp_single_norm hpq.symm.pos (0 : Fin (n + 1)) 1
  obtain ⟨aTilde, haTilde_mem, haTilde_max⟩ :=
    (isCompact_sphere (0 : E) 1).exists_isMaxOn ⟨e₀, he₀⟩
      (finPsiOp q n z hz).continuous.norm.continuousOn
  have haTilde : ‖aTilde‖ = 1 := mem_sphere_zero_iff_norm.mp haTilde_mem
  have haTilde_norm : ‖finPsiOp q n z hz aTilde‖ = ‖finPsiOp q n z hz‖ := by
    refine le_antisymm (by simpa [haTilde] using (finPsiOp q n z hz).le_opNorm aTilde)
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun a ↦ ?_)
    rcases eq_or_ne a 0 with rfl | ha_ne; · simp
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
    have hle := isMaxOn_iff.mp haTilde_max (((‖a‖⁻¹ : ℝ) : ℂ) • a) <| by
      rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr ha_pos.le),
        inv_mul_cancel₀ ha_pos.ne']
    rw [map_smul, norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr ha_pos.le),
      inv_mul_le_iff₀ ha_pos] at hle
    simpa [mul_comm] using hle
  have hpsi_ne : finPsiOp q n z hz aTilde ≠ 0 := fun h0 ↦ by
    have hpos := norm_finPsiOp_pos q n z hz; rw [← haTilde_norm, h0, norm_zero] at hpos
    exact lt_irrefl 0 hpos
  let bTilde : LpAnalytic p := normingDual hpq.symm (finPsiOp q n z hz aTilde)
  have hbTilde : ‖bTilde‖ = 1 := norm_normingDual hpq.symm hpsi_ne
  have hpair : pairing bTilde (finPsiOp q n z hz aTilde) = (‖finPsiOp q n z hz‖ : ℂ) := by
    dsimp [bTilde]; rw [pairing_comm, pairing_self_normingDual, haTilde_norm]
  have htrans_norm : ‖finPsiTranspose p q hpq n z hz bTilde‖ = ‖finPsiOp q n z hz‖ := by
    refine le_antisymm (by simpa [hbTilde] using norm_finPsiTranspose_apply_le hpq hz bTilde) ?_
    calc ‖finPsiOp q n z hz‖ = ‖(‖finPsiOp q n z hz‖ : ℂ)‖ :=
            (Complex.norm_of_nonneg (norm_nonneg _)).symm
      _ = ‖finPairing (finPsiTranspose p q hpq n z hz bTilde) aTilde‖ := by
            rw [finPairing_finPsiTranspose_eq_pairing_finPsiOp, hpair]
      _ ≤ ‖finPsiTranspose p q hpq n z hz bTilde‖ * ‖aTilde‖ := norm_finPairing_le hpq _ aTilde
      _ = ‖finPsiTranspose p q hpq n z hz bTilde‖ := by rw [haTilde, mul_one]
  exact ⟨aTilde, bTilde, haTilde, hbTilde, haTilde_norm, htrans_norm, hpair⟩

/-- **Theorem 5.3 (first identity)** of `Cheng_Felder_Interpolation.tex` (lines 919--955):
for any extremal unit pair $(\tilde{a}, \tilde{b}) \in \ell^q(\{0, \dots, n\}) \times \ell^p_A$
satisfying $\langle \tilde{b}, \Psi \tilde{a} \rangle = \|\Psi\|$, we have
$\Psi \tilde{a} / \|\Psi\| = \tilde{b}^{\langle p - 1 \rangle}$. -/
theorem finPsiOp_div_opNorm_eq_dualSignedPow {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {n : ℕ} {z : ℕ → ℂ} (hz : ∀ k ≤ n, z k ∈ ball (0 : ℂ) 1)
    {aTilde : PiLp (ENNReal.ofReal q) (fun _ : Fin (n + 1) ↦ ℂ)} {bTilde : LpAnalytic p}
    (ha : ‖aTilde‖ = 1) (hb : ‖bTilde‖ = 1)
    (hpair : pairing bTilde (finPsiOp q n z hz aTilde) = (‖finPsiOp q n z hz‖ : ℂ)) :
    (((‖finPsiOp q n z hz‖⁻¹ : ℝ) : ℂ) • finPsiOp q n z hz aTilde) =
      bTilde.dualSignedPow hpq := by
  have hpsi_pos : 0 < ‖finPsiOp q n z hz‖ := norm_finPsiOp_pos q n z hz
  have hb_ne : bTilde ≠ 0 := fun h0 ↦ by simp [h0] at hb
  have hnorm_le : ‖((‖finPsiOp q n z hz‖⁻¹ : ℝ) : ℂ) • finPsiOp q n z hz aTilde‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hpsi_pos.le)]
    have hle := (finPsiOp q n z hz).le_opNorm aTilde; rw [ha, mul_one] at hle
    exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpsi_pos.le)).trans_eq
      (inv_mul_cancel₀ hpsi_pos.ne')
  have hpair1 : pairing bTilde (((‖finPsiOp q n z hz‖⁻¹ : ℝ) : ℂ) • finPsiOp q n z hz aTilde) =
      (‖bTilde‖ : ℂ) := by
    rw [pairing_smul_right, hpair, ← Complex.ofReal_mul, inv_mul_cancel₀ hpsi_pos.ne', hb,
      Complex.ofReal_one]
  have heq := eq_normingDual_of_norm_le_one_of_pairing_eq_norm hpq hb_ne hnorm_le hpair1
  rwa [normingDual_def, hb, Real.one_rpow, inv_one, one_smul] at heq

/-- **Theorem 5.3 (second identity)** of `Cheng_Felder_Interpolation.tex` (lines 919--955):
under the same hypotheses, $\Psi^T \tilde{b} / \|\Psi\| = \tilde{a}^{\langle q - 1 \rangle}$. -/
theorem finPsiTranspose_div_opNorm_eq_finSignedPow {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {n : ℕ} {z : ℕ → ℂ} (hz : ∀ k ≤ n, z k ∈ ball (0 : ℂ) 1)
    {aTilde : PiLp (ENNReal.ofReal q) (fun _ : Fin (n + 1) ↦ ℂ)} {bTilde : LpAnalytic p}
    (ha : ‖aTilde‖ = 1) (hb : ‖bTilde‖ = 1)
    (hpair : pairing bTilde (finPsiOp q n z hz aTilde) = (‖finPsiOp q n z hz‖ : ℂ)) :
    (((‖finPsiOp q n z hz‖⁻¹ : ℝ) : ℂ) • finPsiTranspose p q hpq n z hz bTilde) =
      finSignedPow hpq.symm aTilde := by
  have hpsi_pos : 0 < ‖finPsiOp q n z hz‖ := norm_finPsiOp_pos q n z hz
  have hnorm_le : ‖((‖finPsiOp q n z hz‖⁻¹ : ℝ) : ℂ) •
      finPsiTranspose p q hpq n z hz bTilde‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hpsi_pos.le)]
    have hle := norm_finPsiTranspose_apply_le hpq hz bTilde; rw [hb, mul_one] at hle
    exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpsi_pos.le)).trans_eq
      (inv_mul_cancel₀ hpsi_pos.ne')
  have hpair1 : finPairing aTilde (((‖finPsiOp q n z hz‖⁻¹ : ℝ) : ℂ) •
      finPsiTranspose p q hpq n z hz bTilde) = 1 := by
    rw [finPairing_smul_right, finPairing_comm, finPairing_finPsiTranspose_eq_pairing_finPsiOp,
      hpair, ← Complex.ofReal_mul, inv_mul_cancel₀ hpsi_pos.ne', Complex.ofReal_one]
  exact eq_finSignedPow_of_norm_eq_one_of_finPairing_eq_one hpq.symm ha hnorm_le hpair1

end Lemma52AndTheorem53

/-! ### Corollary 5.4 and Remark 5.5 ($p = 2$ Gramian) -/

section Corollary54AndRemark55

/-- Nonlinear Gramian-type operator
$x \mapsto \|\Psi\|^{-p} [\Psi^T (\Psi x)^{\langle q - 1 \rangle}]^{\langle p - 1 \rangle}$ on
$\ell^q(\{0, \dots, n\})$ (`\eqref{fixpta}`). -/
noncomputable def nonlinearGramianA (p q : ℝ) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) (n : ℕ) (z : ℕ → ℂ)
    (hz : ∀ k ≤ n, z k ∈ ball (0 : ℂ) 1)
    (x : PiLp (ENNReal.ofReal q) (fun _ : Fin (n + 1) ↦ ℂ)) :
    PiLp (ENNReal.ofReal q) (fun _ : Fin (n + 1) ↦ ℂ) :=
  (((‖finPsiOp q n z hz‖ ^ p)⁻¹ : ℝ) : ℂ) •
    finSignedPow hpq
      (finPsiTranspose p q hpq n z hz ((finPsiOp q n z hz x).dualSignedPow hpq.symm))

theorem nonlinearGramianA_def (p q : ℝ) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) (n : ℕ) (z : ℕ → ℂ)
    (hz : ∀ k ≤ n, z k ∈ ball (0 : ℂ) 1)
    (x : PiLp (ENNReal.ofReal q) (fun _ : Fin (n + 1) ↦ ℂ)) :
    nonlinearGramianA p q hpq n z hz x =
      (((‖finPsiOp q n z hz‖ ^ p)⁻¹ : ℝ) : ℂ) •
        finSignedPow hpq
          (finPsiTranspose p q hpq n z hz
            ((finPsiOp q n z hz x).dualSignedPow hpq.symm)) := by rfl

/-- Dual nonlinear operator
$y \mapsto \|\Psi\|^{-q} [\Psi (\Psi^T y)^{\langle p - 1 \rangle}]^{\langle q - 1 \rangle}$ on
$\ell^p_A$ (`\eqref{fixptb}`). -/
noncomputable def nonlinearGramianB (p q : ℝ) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) (n : ℕ) (z : ℕ → ℂ)
    (hz : ∀ k ≤ n, z k ∈ ball (0 : ℂ) 1) (y : LpAnalytic p) : LpAnalytic p :=
  (((‖finPsiOp q n z hz‖ ^ q)⁻¹ : ℝ) : ℂ) •
    (finPsiOp q n z hz (finSignedPow hpq (finPsiTranspose p q hpq n z hz y))).dualSignedPow hpq.symm

theorem nonlinearGramianB_def (p q : ℝ) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) (n : ℕ) (z : ℕ → ℂ)
    (hz : ∀ k ≤ n, z k ∈ ball (0 : ℂ) 1) (y : LpAnalytic p) :
    nonlinearGramianB p q hpq n z hz y =
      (((‖finPsiOp q n z hz‖ ^ q)⁻¹ : ℝ) : ℂ) •
        (finPsiOp q n z hz (finSignedPow hpq (finPsiTranspose p q hpq n z hz y))).dualSignedPow
          hpq.symm := by rfl

private lemma finPsiOp_eq_opNorm_smul_dualSignedPow {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {n : ℕ} {z : ℕ → ℂ} (hz : ∀ k ≤ n, z k ∈ ball (0 : ℂ) 1)
    {aTilde : PiLp (ENNReal.ofReal q) (fun _ : Fin (n + 1) ↦ ℂ)} {bTilde : LpAnalytic p}
    (ha : ‖aTilde‖ = 1) (hb : ‖bTilde‖ = 1)
    (hpair : pairing bTilde (finPsiOp q n z hz aTilde) = (‖finPsiOp q n z hz‖ : ℂ)) :
    finPsiOp q n z hz aTilde = ((‖finPsiOp q n z hz‖ : ℂ)) • bTilde.dualSignedPow hpq := by
  have hs := congrArg ((‖finPsiOp q n z hz‖ : ℂ) • ·)
    (finPsiOp_div_opNorm_eq_dualSignedPow hpq hz ha hb hpair)
  rwa [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_finPsiOp_pos q n z hz).ne',
    Complex.ofReal_one, one_smul] at hs

private lemma finPsiTranspose_eq_opNorm_smul_finSignedPow {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {n : ℕ} {z : ℕ → ℂ} (hz : ∀ k ≤ n, z k ∈ ball (0 : ℂ) 1)
    {aTilde : PiLp (ENNReal.ofReal q) (fun _ : Fin (n + 1) ↦ ℂ)} {bTilde : LpAnalytic p}
    (ha : ‖aTilde‖ = 1) (hb : ‖bTilde‖ = 1)
    (hpair : pairing bTilde (finPsiOp q n z hz aTilde) = (‖finPsiOp q n z hz‖ : ℂ)) :
    finPsiTranspose p q hpq n z hz bTilde =
      ((‖finPsiOp q n z hz‖ : ℂ)) • finSignedPow hpq.symm aTilde := by
  have hs := congrArg ((‖finPsiOp q n z hz‖ : ℂ) • ·)
    (finPsiTranspose_div_opNorm_eq_finSignedPow hpq hz ha hb hpair)
  rwa [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_finPsiOp_pos q n z hz).ne',
    Complex.ofReal_one, one_smul] at hs

/-- **Corollary 5.4 (`\eqref{fixpta}`)** of `Cheng_Felder_Interpolation.tex` (line 967):
every extremal unit vector $\tilde{a}$ satisfies `nonlinearGramianA p q hpq n z hz aTilde = aTilde`.
-/
theorem nonlinearGramianA_eq_self {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {n : ℕ} {z : ℕ → ℂ} (hz : ∀ k ≤ n, z k ∈ ball (0 : ℂ) 1)
    {aTilde : PiLp (ENNReal.ofReal q) (fun _ : Fin (n + 1) ↦ ℂ)} {bTilde : LpAnalytic p}
    (ha : ‖aTilde‖ = 1) (hb : ‖bTilde‖ = 1)
    (hpair : pairing bTilde (finPsiOp q n z hz aTilde) = (‖finPsiOp q n z hz‖ : ℂ)) :
    nonlinearGramianA p q hpq n z hz aTilde = aTilde := by
  have hpsi_pos : 0 < ‖finPsiOp q n z hz‖ := norm_finPsiOp_pos q n z hz
  have hpsi_a := finPsiOp_eq_opNorm_smul_dualSignedPow hpq hz ha hb hpair
  have htrans_b := finPsiTranspose_eq_opNorm_smul_finSignedPow hpq hz ha hb hpair
  rw [nonlinearGramianA_def, hpsi_a, dualSignedPow_smul, dualSignedPow_dualSignedPow,
    signedPow_ofReal_nonneg hpsi_pos.le (sub_pos.mpr hpq.symm.lt), map_smul, htrans_b, smul_smul,
    ← Complex.ofReal_mul, ← Real.rpow_add_one hpsi_pos.ne', sub_add_cancel, finSignedPow_smul,
    finSignedPow_finSignedPow,
    signedPow_ofReal_nonneg (Real.rpow_nonneg hpsi_pos.le q) (sub_pos.mpr hpq.lt),
    ← Real.rpow_mul hpsi_pos.le, show q * (p - 1) = p by linear_combination hpq.sub_one_mul_conj,
    smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (Real.rpow_pos_of_pos hpsi_pos p).ne',
    Complex.ofReal_one, one_smul]

/-- **Corollary 5.4 (`\eqref{fixptb}`)** of `Cheng_Felder_Interpolation.tex` (line 968):
every extremal unit vector $\tilde{b}$ satisfies `nonlinearGramianB p q hpq n z hz bTilde = bTilde`.
-/
theorem nonlinearGramianB_eq_self {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {n : ℕ} {z : ℕ → ℂ} (hz : ∀ k ≤ n, z k ∈ ball (0 : ℂ) 1)
    {aTilde : PiLp (ENNReal.ofReal q) (fun _ : Fin (n + 1) ↦ ℂ)} {bTilde : LpAnalytic p}
    (ha : ‖aTilde‖ = 1) (hb : ‖bTilde‖ = 1)
    (hpair : pairing bTilde (finPsiOp q n z hz aTilde) = (‖finPsiOp q n z hz‖ : ℂ)) :
    nonlinearGramianB p q hpq n z hz bTilde = bTilde := by
  have hpsi_pos : 0 < ‖finPsiOp q n z hz‖ := norm_finPsiOp_pos q n z hz
  have htrans_b := finPsiTranspose_eq_opNorm_smul_finSignedPow hpq hz ha hb hpair
  have hpsi_a := finPsiOp_eq_opNorm_smul_dualSignedPow hpq hz ha hb hpair
  rw [nonlinearGramianB_def, htrans_b, finSignedPow_smul, finSignedPow_finSignedPow,
    signedPow_ofReal_nonneg hpsi_pos.le (sub_pos.mpr hpq.lt), map_smul, hpsi_a, smul_smul,
    ← Complex.ofReal_mul, ← Real.rpow_add_one hpsi_pos.ne', sub_add_cancel,
    dualSignedPow_smul, dualSignedPow_dualSignedPow,
    signedPow_ofReal_nonneg (Real.rpow_nonneg hpsi_pos.le p) (sub_pos.mpr hpq.symm.lt),
    ← Real.rpow_mul hpsi_pos.le,
    show p * (q - 1) = q by linear_combination hpq.symm.sub_one_mul_conj,
    smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (Real.rpow_pos_of_pos hpsi_pos q).ne',
    Complex.ofReal_one, one_smul]

private lemma finPsiAdjoint_eq_finSignedPow (n : ℕ) (z : ℕ → ℂ)
    (hz : ∀ k ≤ n, z k ∈ ball (0 : ℂ) 1) (f : LpAnalytic 2) :
    (WithLp.equiv (ENNReal.ofReal 2) (Fin (n + 1) → ℂ)).symm
        (fun k ↦ (((1 - ‖z k‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) : ℝ) : ℂ) *
          ∑' j : ℕ, starRingEnd ℂ (z k) ^ j * f.coeff j) =
      finSignedPow Real.HolderConjugate.two_two
        (finPsiTranspose 2 2 Real.HolderConjugate.two_two n z hz
          (f.dualSignedPow Real.HolderConjugate.two_two)) := by
  ext k
  change (((1 - ‖z k‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) : ℝ) : ℂ) *
      ∑' j : ℕ, starRingEnd ℂ (z k) ^ j * f.coeff j =
    signedPow ((((1 - ‖z k‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) : ℝ) : ℂ) *
      (f.dualSignedPow Real.HolderConjugate.two_two) (z k)) (2 - 1)
  rw [show (2 : ℝ) - 1 = 1 by ring, signedPow_one_right, map_mul, conj_ofReal,
    ← (f.dualSignedPow Real.HolderConjugate.two_two).tsum_coeff_mul_pow
      (hz k (Nat.lt_succ_iff.mp k.isLt)), Complex.conj_tsum]
  congr 1; refine tsum_congr fun j ↦ ?_
  rw [map_mul, dualSignedPow_coeff, show (2 : ℝ) - 1 = 1 by ring, signedPow_one_right,
    starRingEnd_self_apply, map_pow, mul_comm]

/-- Hilbert-space adjoint $\Psi^* : \ell^2_A \to \ell^2(\{0, \dots, n\})$ of $\Psi$ at $p = q = 2$,
sending $f \mapsto \big(k \mapsto \sum_{j=0}^\infty \overline{[\Psi]_{j,k}} f_j\big)$. -/
noncomputable def finPsiAdjoint (n : ℕ) (z : ℕ → ℂ) (hz : ∀ k ≤ n, z k ∈ ball (0 : ℂ) 1) :
    LpAnalytic 2 →L[ℂ] PiLp (ENNReal.ofReal 2) (fun _ : Fin (n + 1) ↦ ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (WithLp.equiv (ENNReal.ofReal 2) (Fin (n + 1) → ℂ)).symm
        fun k ↦ (((1 - ‖z k‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) : ℝ) : ℂ) *
          ∑' j : ℕ, starRingEnd ℂ (z k) ^ j * f.coeff j
      map_add' := fun f g ↦ by
        ext k
        have hsum (u : LpAnalytic 2) : Summable (fun j : ℕ ↦ starRingEnd ℂ (z k) ^ j * u.coeff j) :=
          (u.hasSum_coeff_mul_pow (by simpa using hz k (Nat.lt_succ_iff.mp k.isLt))).summable.congr
            fun _ ↦ mul_comm _ _
        change (((1 - ‖z k‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) : ℝ) : ℂ) *
            ∑' j : ℕ, starRingEnd ℂ (z k) ^ j * (f + g).coeff j = _
        simp_rw [coeff_add, mul_add]; rw [(hsum f).tsum_add (hsum g), mul_add]; rfl
      map_smul' := fun c f ↦ by
        ext k; rw [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
        change (((1 - ‖z k‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) : ℝ) : ℂ) *
            ∑' j : ℕ, starRingEnd ℂ (z k) ^ j * (c • f).coeff j =
          c * ((((1 - ‖z k‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) : ℝ) : ℂ) *
            ∑' j : ℕ, starRingEnd ℂ (z k) ^ j * f.coeff j)
        simp_rw [coeff_smul, mul_left_comm (starRingEnd ℂ (z k) ^ _), tsum_mul_left]; ring }
    (((n : ℝ) + 1) ^ (1 / (2 : ℝ))) fun f ↦ by
      change ‖(WithLp.equiv (ENNReal.ofReal 2) (Fin (n + 1) → ℂ)).symm _‖ ≤ _
      rw [finPsiAdjoint_eq_finSignedPow n z hz f, norm_finSignedPow,
        show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one]
      calc ‖finPsiTranspose 2 2 Real.HolderConjugate.two_two n z hz
              (f.dualSignedPow Real.HolderConjugate.two_two)‖
          ≤ ‖finPsiOp 2 n z hz‖ * ‖f.dualSignedPow Real.HolderConjugate.two_two‖ :=
            norm_finPsiTranspose_apply_le Real.HolderConjugate.two_two hz _
        _ ≤ ((n : ℝ) + 1) ^ (1 / (2 : ℝ)) * ‖f‖ := by
            rw [norm_dualSignedPow, show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one]
            exact mul_le_mul_of_nonneg_right (norm_finPsiOp_le Real.HolderConjugate.two_two n z hz)
              (norm_nonneg f)

theorem finPsiAdjoint_apply (n : ℕ) (z : ℕ → ℂ) (hz : ∀ k ≤ n, z k ∈ ball (0 : ℂ) 1)
    (f : LpAnalytic 2) (k : Fin (n + 1)) : finPsiAdjoint n z hz f k =
      (((1 - ‖z k‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) : ℝ) : ℂ) *
        ∑' j : ℕ, starRingEnd ℂ (z k) ^ j * f.coeff j := by rfl

/-- Hilbert-space adjointness $\langle y, \Psi^* f \rangle_{\ell^2} =
\langle \Psi y, f \rangle_{\ell^2_A}$. -/
theorem finPsiAdjoint_spec (n : ℕ) (z : ℕ → ℂ) (hz : ∀ k ≤ n, z k ∈ ball (0 : ℂ) 1)
    (y : PiLp (ENNReal.ofReal 2) (fun _ : Fin (n + 1) ↦ ℂ)) (f : LpAnalytic 2) :
    ∑ k : Fin (n + 1), starRingEnd ℂ (y k) * finPsiAdjoint n z hz f k =
      ∑' j : ℕ, starRingEnd ℂ ((finPsiOp 2 n z hz y).coeff j) * f.coeff j := by
  let g := f.dualSignedPow Real.HolderConjugate.two_two
  have hg_coeff (j : ℕ) : g.coeff j = starRingEnd ℂ (f.coeff j) := by
    dsimp [g]; rw [dualSignedPow_coeff, show (2 : ℝ) - 1 = 1 by ring, signedPow_one_right]
  have hLHS : ∑ k : Fin (n + 1), starRingEnd ℂ (y k) * finPsiAdjoint n z hz f k =
      starRingEnd ℂ (finPairing (finPsiTranspose 2 2 Real.HolderConjugate.two_two n z hz g) y) := by
    rw [finPairing_def, map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hadj : finPsiAdjoint n z hz f k =
        starRingEnd ℂ (finPsiTranspose 2 2 Real.HolderConjugate.two_two n z hz g k) := by
      change (WithLp.equiv (ENNReal.ofReal 2) (Fin (n + 1) → ℂ)).symm _ k = _
      rw [finPsiAdjoint_eq_finSignedPow n z hz f, finSignedPow_apply,
        show (2 : ℝ) - 1 = 1 by ring, signedPow_one_right]
    rw [hadj, map_mul, mul_comm]
  rw [hLHS, finPairing_finPsiTranspose_eq_pairing_finPsiOp, pairing_def, Complex.conj_tsum]
  refine tsum_congr fun j ↦ ?_; rw [map_mul, hg_coeff, starRingEnd_self_apply, mul_comm]

/-- **Remark 5.5** of `Cheng_Felder_Interpolation.tex` (lines 972--982): when $p = q = 2$, the
nonlinear operator `nonlinearGramianA` reduces to the normalized Gramian map
$x \mapsto \|\Psi\|^{-2} \Psi^* (\Psi x)$. -/
theorem nonlinearGramianA_two_eq_gramian (n : ℕ) (z : ℕ → ℂ) (hz : ∀ k ≤ n, z k ∈ ball (0 : ℂ) 1)
    (x : PiLp (ENNReal.ofReal 2) (fun _ : Fin (n + 1) ↦ ℂ)) :
    nonlinearGramianA 2 2 Real.HolderConjugate.two_two n z hz x =
      (((‖finPsiOp 2 n z hz‖ ^ (2 : ℝ))⁻¹ : ℝ) : ℂ) •
        finPsiAdjoint n z hz (finPsiOp 2 n z hz x) := by
  rw [nonlinearGramianA_def]
  change _ = (((‖finPsiOp 2 n z hz‖ ^ (2 : ℝ))⁻¹ : ℝ) : ℂ) •
    (WithLp.equiv (ENNReal.ofReal 2) (Fin (n + 1) → ℂ)).symm _
  rw [finPsiAdjoint_eq_finSignedPow n z hz (finPsiOp 2 n z hz x)]

/-- Explicit entrywise Gramian matrix formula for $\Psi^* (\Psi x)$. -/
theorem finPsiAdjoint_finPsiOp_apply (n : ℕ) (z : ℕ → ℂ) (hz : ∀ k ≤ n, z k ∈ ball (0 : ℂ) 1)
    (x : PiLp (ENNReal.ofReal 2) (fun _ : Fin (n + 1) ↦ ℂ)) (k : Fin (n + 1)) :
    finPsiAdjoint n z hz (finPsiOp 2 n z hz x) k = ∑ m : Fin (n + 1),
      ((((1 - ‖z k‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) : ℝ) : ℂ) *
        (((1 - ‖z m‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) : ℝ) : ℂ) *
        (1 - starRingEnd ℂ (z k) * z m)⁻¹) * x m := by
  have hmz (m : Fin (n + 1)) : ‖starRingEnd ℂ (z k) * z m‖ < 1 := by
    rw [norm_mul, norm_conj]
    calc ‖z k‖ * ‖z m‖ ≤ ‖z k‖ * 1 := mul_le_mul_of_nonneg_left
          (mem_ball_zero_iff.mp (hz m (Nat.lt_succ_iff.mp m.isLt))).le (norm_nonneg _)
      _ < 1 := by linarith [mem_ball_zero_iff.mp (hz k (Nat.lt_succ_iff.mp k.isLt))]
  rw [finPsiAdjoint_apply]
  have hsum_j : (∑' j : ℕ, starRingEnd ℂ (z k) ^ j * (finPsiOp 2 n z hz x).coeff j) =
      ∑ m : Fin (n + 1), x m * (((1 - ‖z m‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) : ℝ) : ℂ) *
        ∑' j : ℕ, (starRingEnd ℂ (z k) * z m) ^ j := by
    simp_rw [finPsiOp_coeff, Finset.mul_sum]
    rw [Summable.tsum_finsetSum fun m _ ↦ ((summable_geometric_of_norm_lt_one (hmz m)).mul_left
      (x m * (((1 - ‖z m‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) : ℝ) : ℂ))).congr fun j ↦ by
      rw [mul_pow]; ring]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← tsum_mul_left]; exact tsum_congr fun j ↦ by rw [mul_pow]; ring
  rw [hsum_j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [tsum_geometric_of_norm_lt_one (hmz m)]; ring

end Corollary54AndRemark55

end LpAnalytic

end Papers.arxiv_2210_05823

end
