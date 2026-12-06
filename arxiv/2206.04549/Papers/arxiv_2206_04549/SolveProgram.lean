module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, Ashwin Sah, Mehtaab Sawhney,
   "Spencer's theorem in nearly input-sparsity time", arXiv:2206.04549 (v1),
   https://arxiv.org/abs/2206.04549. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_04549.WidthReduction

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Multiplicative Weights Update Solver and Binary Search (`prop:solve-program`)

This module formalizes Proposition 2.4 (`prop:solve-program`) of `arXiv:2206.04549v1` under
standard Lean axioms: given a matrix $A \in \mathbb{R}^{m \times n}$ with $m \le n^2$,
$\|A\|_{1 \to \infty} \le 1$, column sparsity $\le k$, scale parameter $C$ with
$0 < C \le \sqrt{\log n}/3$, and test vector $\|v\|_2 \le 2\sqrt{n}$, `solveProgram` combines
binary search over $\Lambda \in [0, 2\sqrt{n}]$, multiplicative weights updates backed by
`boostedRegularizedSolveScaled` at inverse-scale parameter $S = \max(1, \lceil C^{-1} \rceil)$,
and radial feasibility rescaling by $1 - (3(\log n)^2)^{-1}$ to output $z \in \Gamma_{A, C}$
within additive objective error $\sqrt{n}/(\log n)^2$ with probability at least $99/100$.

1. **MWU feasibility loop (`mwuStepsScaled`, `mwuEtaScaled`, `mwuBoostTrialsScaled`,
   `mwuLoop`)**: runs $\tilde{O}_C(1)$ steps of the width-bounded MWU framework with oracle
   success probability amplification and potential tracking.
2. **Binary search optimization (`bsSteps`, `solveProgram`)**: bisects $\Lambda \in [0, 2\sqrt{n}]$
   to $\sqrt{n}/(\log n)^4$ precision and rescales by $1 - \alpha$ where
   $\alpha = (3 (\log n)^2)^{-1}$ (improving `main.tex:470`'s $1 - (\log n)^{-3}$ rescaling,
   which fails for small $C$ and even at $C = 1, m = 1, n = 100$ as recorded in `Errata.lean`),
   achieving uniform $10^{19} (kn + n^2) (\lfloor \log_2(n+2)\rfloor + 2)^{27}$ operations for
   $1 \le C$ and $\tilde{O}_C(kn + n^2)$ operations for every $0 < C \le \sqrt{\log n}/3$.
3. **Runtime, probabilistic guarantee, and non-vacuity (`solveProgram_maxOps_le`,
   `solveProgram_maxOps_le_of_one_le`, `solveProgram_prob_spec`, `solveProgram_spec`,
   `solveProgram_nonvacuity_witness`)**: $\tilde{O}_C(kn + n^2)$ worst-case operation budget,
   $99/100$ success guarantee, and concrete joint-satisfiability witness.

## Main declarations

- `Papers.arxiv_2206_04549.mwuSteps`, `Papers.arxiv_2206_04549.mwuEta`,
  `Papers.arxiv_2206_04549.mwuBoostTrials`, `Papers.arxiv_2206_04549.bsSteps`,
  `Papers.arxiv_2206_04549.mwuLoop`, `Papers.arxiv_2206_04549.solveProgram`.
- `Papers.arxiv_2206_04549.solveProgram_maxOps_le`,
  `Papers.arxiv_2206_04549.solveProgram_maxOps_le_of_one_le`,
  `Papers.arxiv_2206_04549.solveProgram_prob_spec`,
  `Papers.arxiv_2206_04549.solveProgram_spec`,
  `Papers.arxiv_2206_04549.solveProgram_nonvacuity_witness`.

## Source correspondence

`arXiv:2206.04549v1` (`main.tex`): Proposition 2.4
(`prop:solve-program`, lines 271--282 and lines 464--478).
-/

public section

open Real Set
open scoped NNReal ENNReal

namespace Papers.arxiv_2206_04549

/-! ### Section 1: Elementary Analytic and Counting Helpers -/

section SolveProgramHelpers

private lemma dotProd_smul_right {n : ℕ} (u : Fin n → ℝ) (c : ℝ) (x : Fin n → ℝ) :
    dotProd u (c • x) = c * dotProd u x := by
  simp only [dotProd_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma four_lt_log_of_hundred_le {n : ℕ} (hn : 100 ≤ n) : (4 : ℝ) < Real.log (n : ℝ) := by
  have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he4 : Real.exp 4 < (100 : ℝ) := by
    calc Real.exp 4 = Real.exp ((4 : ℕ) * 1) := by norm_num
      _ = (Real.exp 1) ^ 4 := by rw [Real.exp_nat_mul]
      _ < 3 ^ 4 := by gcongr
      _ = 81 := by norm_num
      _ < 100 := by norm_num
  exact (Real.lt_log_iff_exp_lt (by positivity : (0 : ℝ) < n)).mpr
    (he4.trans_le (by exact_mod_cast hn))

private lemma exp_le_one_add_add_sq_of_abs_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have h := Real.exp_le_one_add_add_sq_div_of_le (abs_le.mp hx).2 (by norm_num) (by norm_num)
  have hrew : x ^ 2 / (2 * (1 - 1 / 2 / 3)) = (3 / 5 : ℝ) * x ^ 2 := by ring
  nlinarith [sq_nonneg x]

private lemma log_two_lt_one : Real.log (2 : ℝ) < 1 :=
  (Real.log_lt_iff_lt_exp zero_lt_two).mpr (by linarith [Real.exp_one_gt_d9])

private lemma log_two_gt_nine_sixteenths : (9 / 16 : ℝ) < Real.log (2 : ℝ) := by
  have hexp : Real.exp (9 / 16 : ℝ) < 2 := by
    have he16 : (Real.exp 1) ^ 9 < (2 : ℝ) ^ 16 := by
      have h1 : (Real.exp 1) < (2.7183 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
      calc (Real.exp 1) ^ 9 < (2.7183 : ℝ) ^ 9 := by gcongr
        _ < (2 : ℝ) ^ 16 := by norm_num
    have hpow16 : (Real.exp (9 / 16 : ℝ)) ^ 16 < (2 : ℝ) ^ 16 := by
      rw [← Real.exp_nat_mul, show ((16 : ℕ) : ℝ) * (9 / 16 : ℝ) = (9 : ℕ) * 1 by norm_num,
        Real.exp_nat_mul]
      exact he16
    by_contra! hle
    exact not_lt_of_ge (pow_le_pow_left₀ zero_le_two hle 16) hpow16
  exact (Real.lt_log_iff_exp_lt zero_lt_two).mpr hexp

private lemma nat_log2_mono {a b : ℕ} (hab : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · exact (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le ha).trans hab)

private lemma log_nat_le_log2_add_one {k : ℕ} (hk : 1 ≤ k) :
    Real.log (k : ℝ) ≤ (Nat.log2 k : ℝ) + 1 := by
  have hlt : (k : ℝ) < (2 : ℝ) ^ (Nat.log2 k + 1) := by exact_mod_cast Nat.lt_log2_self (n := k)
  have hlog : Real.log (k : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log2 k + 1)) :=
    Real.log_le_log (Nat.cast_pos.mpr hk) hlt.le
  rw [Real.log_pow] at hlog
  push_cast at hlog
  exact hlog.trans (by simpa using mul_le_mul_of_nonneg_left log_two_lt_one.le (by positivity))

private lemma log2_log2_le {n : ℕ} (hn : 1 ≤ n) : Nat.log2 (Nat.log2 n + 2) ≤ Nat.log2 (n + 2) :=
  nat_log2_mono (Nat.add_le_add_right
    ((Nat.lt_pow_self (by norm_num : 1 < 2)).le.trans (Nat.log2_self_le (by omega : n ≠ 0))) 2)

private lemma log_two_mul_add_one_le {m n : ℕ} (hm : m ≤ n ^ 2) :
    Real.log (2 * (m : ℝ) + 1) ≤ 2 * ((Nat.log2 n + 2 : ℕ) : ℝ) := by
  have hsq : (2 * (m : ℝ) + 1) ≤ (2 : ℝ) ^ (2 * Nat.log2 n + 4) := by
    have hnat : 2 * m + 1 ≤ 2 ^ (2 * Nat.log2 n + 4) := by
      have hp := Nat.pow_lt_pow_left (Nat.lt_log2_self (n := n)) (by norm_num : 2 ≠ 0)
      have heq : 4 * (2 ^ (Nat.log2 n + 1)) ^ 2 = 2 ^ (2 * Nat.log2 n + 4) := by
        rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; ring_nf
      nlinarith
    exact_mod_cast hnat
  have hlog := Real.log_le_log (by positivity) hsq
  rw [Real.log_pow] at hlog
  have hlt := mul_le_mul_of_nonneg_left log_two_lt_one.le
    (by positivity : (0 : ℝ) ≤ (2 * Nat.log2 n + 4 : ℕ))
  push_cast at hlog hlt ⊢; linarith

private lemma dotProd_box_le {n : ℕ} {v y : Fin n → ℝ}
    (hv : vecL2Norm v ≤ 2 * √(n : ℝ)) (hy : ∀ j, |y j| ≤ 1) : |dotProd v y| ≤ 2 * (n : ℝ) := by
  have hy2 : vecL2Norm y ≤ √(n : ℝ) :=
    (vecL2Norm_le_sqrt_mul_vecLinfNorm y).trans
      (mul_le_of_le_one_right (Real.sqrt_nonneg _) ((vecLinfNorm_le_iff y zero_le_one).mpr hy))
  exact (abs_dotProd_le_vecL2Norm v y).trans
    ((mul_le_mul hv hy2 (vecL2Norm_nonneg y) (by positivity)).trans_eq
      (by rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]))

private lemma spencerThreshold_le_polylog {m n : ℕ} (hm : m ≤ n ^ 2) (hn : 100 ≤ n)
    {C : ℝ} (hC0 : 0 ≤ C) (hC_hi : C ≤ √(Real.log (n : ℝ)) / 3) :
    Discrepancy.spencerThreshold m n C ≤ (√(2 : ℝ) / 3) * √(n : ℝ) * Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith [four_lt_log_of_hundred_le hn]
  have hm_le : (m : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hm
  have hdiv : (m : ℝ) / (n : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by
    have : (m : ℝ) / (n : ℝ) ≤ (n : ℝ) := (div_le_iff₀ hn_pos).mpr (by nlinarith)
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
    nlinarith
  have hlog_m : Real.log ((m : ℝ) / (n : ℝ) + 2) ≤ 2 * Real.log (n : ℝ) :=
    (Real.log_le_log (by positivity) hdiv).trans_eq (by rw [Real.log_pow]; ring)
  have hcmn : Discrepancy.spencerThreshold m n C ≤ C * √(2 * (n : ℝ) * Real.log (n : ℝ)) := by
    rw [Discrepancy.spencerThreshold_apply]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith)) hC0
  have h1 : Discrepancy.spencerThreshold m n C ≤
      (√(Real.log (n : ℝ)) / 3) * (√(2 : ℝ) * √(n : ℝ) * √(Real.log (n : ℝ))) :=
    (hcmn.trans_eq (by simp [Real.sqrt_mul, mul_assoc])).trans
      (mul_le_mul_of_nonneg_right hC_hi (by positivity))
  exact h1.trans_eq (by
    rw [show (√(Real.log (n : ℝ)) / 3) * (√(2 : ℝ) * √(n : ℝ) * √(Real.log (n : ℝ))) =
      (√(2 : ℝ) / 3) * √(n : ℝ) * (√(Real.log (n : ℝ)) * √(Real.log (n : ℝ))) by ring,
      Real.mul_self_sqrt hlog_pos.le])

private lemma pure_prob_eq_one_of {α : Type*} (x : α) (P : α → Prop) (hx : P x) :
    (RandAlg.pure x).prob P = 1 := by
  rw [RandAlg.prob_def, RandAlg.pure_dist, PMF.toOuterMeasure_pure_apply]; simp [hx]

private lemma opsPad_le {m n : ℕ} (hm : m ≤ n ^ 2) (hn : 1 ≤ n) (k p : ℕ) :
    8 * (k * n + m + n + 1) ≤ 32 * (k * n + n ^ 2) * (Nat.log2 (n + 2) + 2) ^ p :=
  (by nlinarith : 8 * (k * n + m + n + 1) ≤ 32 * (k * n + n ^ 2)).trans
    (Nat.le_mul_of_pos_right _ (Nat.one_le_pow p _ (by omega)))

private lemma sub_mul_div_eq {a b c d : ℝ} (hd : d ≠ 0) : (a - b * c) / d = a / d - b * c / d := by
  field_simp [hd]

private lemma sub_mul_div_cancel_eq {a b c : ℝ} (hb : b ≠ 0) : (a - b * c) / b = a / b - c := by
  field_simp [hb]

end SolveProgramHelpers

/-! ### Section 2: MWU Loop and Binary Search Solver (`prop:solve-program`) -/

section SolveProgram

/-- Scaled number of MWU rounds
$T_{\mathrm{MWU}}(S) = 51200 \max(1, S)^4 (\lfloor \log_2 n \rfloor + 2)^{15}$. -/
def mwuStepsScaled (S n : ℕ) : ℕ := 51200 * (max 1 S) ^ 4 * (Nat.log2 n + 2) ^ 15

/-- Number of MWU rounds $T_{\mathrm{MWU}} = 51200 (\lfloor \log_2 n \rfloor + 2)^{15}$. -/
def mwuSteps (n : ℕ) : ℕ := mwuStepsScaled 1 n

/-- Scaled MWU step size
$\eta_{\mathrm{MWU}}(S) = (3200 \max(1, S)^3 \sqrt{n}(\lfloor \log_2 n \rfloor + 2)^{11})^{-1}$. -/
noncomputable def mwuEtaScaled (S n : ℕ) : ℝ :=
  1 / (3200 * (max 1 S : ℝ) ^ 3 * √(n : ℝ) * ((Nat.log2 n + 2 : ℕ) : ℝ) ^ 11)

/-- MWU step size $\eta_{\mathrm{MWU}} = (3200\sqrt{n}(\lfloor \log_2 n \rfloor + 2)^{11})^{-1}$.
-/
noncomputable def mwuEta (n : ℕ) : ℝ := mwuEtaScaled 1 n

/-- Scaled extra `optimizePenaltyScaled` trials: $R(S) = \lfloor \log_2 \max(1, S) \rfloor +
3 \lfloor \log_2(\lfloor \log_2 n \rfloor + 2) \rfloor + 7$. -/
def mwuBoostTrialsScaled (S n : ℕ) : ℕ :=
  Nat.log2 (max 1 S) + 3 * Nat.log2 (Nat.log2 n + 2) + 7

/-- Extra `optimizePenalty` trials per oracle call. -/
def mwuBoostTrials (n : ℕ) : ℕ := mwuBoostTrialsScaled 1 n

/-- Binary search iterations $B = 4 \lfloor \log_2(\lfloor \log_2 n \rfloor + 2) \rfloor + 5$. -/
def bsSteps (n : ℕ) : ℕ := 4 * Nat.log2 (Nat.log2 n + 2) + 5

private structure MwuState (m n : ℕ) where
  w0 : ℝ
  wPos : Fin m → ℝ
  wNeg : Fin m → ℝ
  sumX : Fin n → ℝ

private def mwuInit (m n : ℕ) : MwuState m n := ⟨1, fun _ ↦ 1, fun _ ↦ 1, 0⟩

private noncomputable def mwuLoopAuxScaled (S : ℕ) {m n : ℕ} (hn : 100 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (C : ℝ) (v : Fin n → ℝ) (k : ℕ) (Λ : ℝ) (T_total : ℕ) :
    ℕ → MwuState m n → RandAlg (Option (Fin n → ℝ))
  | 0, s => RandAlg.pure (some ((1 / (T_total : ℝ)) • s.sumX))
  | r + 1, s =>
    let W := s.w0 + ∑ i : Fin m, s.wPos i + ∑ i : Fin m, s.wNeg i
    let alg := boostedRegularizedSolveScaled S hn A C (s.w0 / W)
      (fun i ↦ s.wPos i / W) (fun i ↦ s.wNeg i / W) v k (mwuBoostTrialsScaled S n) Λ
    alg.bind fun o ↦ match o with
      | none => RandAlg.pure none
      | some x =>
        let η := mwuEtaScaled S n; let thresh := Discrepancy.spencerThreshold m n C
        let s' : MwuState m n :=
          { w0 := s.w0 * Real.exp (η * (Λ - dotProd v x / √(n : ℝ)))
            wPos := fun i ↦ s.wPos i * Real.exp (η * (matVec A x i - thresh))
            wNeg := fun i ↦ s.wNeg i * Real.exp (η * (-matVec A x i - thresh))
            sumX := s.sumX + x }
        (mwuLoopAuxScaled S hn A C v k Λ T_total r s').map id (8 * (k * n + m + n + 1))

private noncomputable def mwuLoopScaled (S : ℕ) {m n : ℕ} (hn : 100 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (C : ℝ) (v : Fin n → ℝ) (k : ℕ) (Λ : ℝ) :
    RandAlg (Option (Fin n → ℝ)) :=
  (mwuLoopAuxScaled S hn A C v k Λ (mwuStepsScaled S n) (mwuStepsScaled S n)
    (mwuInit m n)).map id (4 * (k * n + m + n + 1))

/-- Multiplicative weights update feasibility test for
$\sup_{x \in \Gamma_{A,C}} \langle v, x \rangle \ge \Lambda \sqrt{n}$. -/
noncomputable def mwuLoop {m n : ℕ} (hn : 100 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (C : ℝ) (v : Fin n → ℝ) (k : ℕ) (Λ : ℝ) : RandAlg (Option (Fin n → ℝ)) :=
  mwuLoopScaled (max 1 (Nat.ceil C⁻¹)) hn A C v k Λ

private structure BSState (n : ℕ) where
  lo : ℝ
  hi : ℝ
  xLo : Fin n → ℝ

private noncomputable def binarySearchLoopScaled (S : ℕ) {m n : ℕ} (hn : 100 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (C : ℝ) (v : Fin n → ℝ) (k : ℕ) :
    ℕ → BSState n → RandAlg (BSState n)
  | 0, st => RandAlg.pure st
  | b + 1, st =>
    let mid := (st.lo + st.hi) / 2
    (mwuLoopScaled S hn A C v k mid).bind fun o ↦
      binarySearchLoopScaled S hn A C v k b (match o with
        | some x => ⟨mid, st.hi, x⟩ | none => ⟨st.lo, mid, st.xLo⟩)

private noncomputable def solveProgramScaled (S : ℕ) {m n : ℕ} (hn : 100 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (C : ℝ) (v : Fin n → ℝ) (k : ℕ) : RandAlg (Fin n → ℝ) :=
  let α : ℝ := 1 / (3 * (Real.log (n : ℝ)) ^ 2)
  (binarySearchLoopScaled S hn A C v k (bsSteps n) ⟨0, 2 * √(n : ℝ), 0⟩).map
    (fun st ↦ (1 - α) • st.xLo) n

/-- **Algorithm for Proposition 2.4 (`prop:solve-program`)**: approximates
$\sup_{y \in \Gamma_{A, C}} \langle v, y \rangle / \sqrt{n}$ via binary search over MWU
feasibility checks backed by `boostedRegularizedSolveScaled` at inverse-scale parameter
$S = \max(1, \lceil C^{-1} \rceil)$, and rescales the final iterate by
$1 - (3 (\log n)^2)^{-1}$. -/
noncomputable def solveProgram {m n : ℕ} (hn : 100 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (C : ℝ) (v : Fin n → ℝ) (k : ℕ) : RandAlg (Fin n → ℝ) :=
  solveProgramScaled (max 1 (Nat.ceil C⁻¹)) hn A C v k

private noncomputable def mwuWidthScaled (S n : ℕ) : ℝ :=
  20 * (max 1 S : ℝ) * √(n : ℝ) * (Real.log (n : ℝ)) ^ 4

private def MwuWitnessScaled (S : ℕ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (C : ℝ)
    (v : Fin n → ℝ) (Λ : ℝ) (x : Fin n → ℝ) : Prop :=
  (∀ j : Fin n, |x j| ≤ 1) ∧
    (∀ i : Fin m, |matVec A x i| ≤
      Discrepancy.spencerThreshold m n C + √(n : ℝ) / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 3)) ∧
    Λ - √(n : ℝ) / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 3) ≤ dotProd v x / √(n : ℝ)

private def ValidMwuStateScaled (S : ℕ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (C : ℝ)
    (v : Fin n → ℝ) (Λ : ℝ) (t : ℕ) (s : MwuState m n) : Prop :=
  (∀ j : Fin n, |s.sumX j| ≤ (t : ℝ)) ∧
    s.w0 = Real.exp (mwuEtaScaled S n * ((t : ℝ) * Λ - dotProd v s.sumX / √(n : ℝ))) ∧
    (∀ i : Fin m, s.wPos i = Real.exp (mwuEtaScaled S n *
      (matVec A s.sumX i - (t : ℝ) * Discrepancy.spencerThreshold m n C))) ∧
    (∀ i : Fin m, s.wNeg i = Real.exp (mwuEtaScaled S n *
      (-matVec A s.sumX i - (t : ℝ) * Discrepancy.spencerThreshold m n C))) ∧
    s.w0 + ∑ i : Fin m, s.wPos i + ∑ i : Fin m, s.wNeg i ≤ (2 * (m : ℝ) + 1) * Real.exp
      ((t : ℝ) * (mwuEtaScaled S n *
          ((3 / 4 : ℝ) * √(n : ℝ) / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 3)) +
        (mwuEtaScaled S n) ^ 2 * (mwuWidthScaled S n) ^ 2))

private lemma validMwuStateScaled_init (S : ℕ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (C : ℝ) (v : Fin n → ℝ) (Λ : ℝ) : ValidMwuStateScaled S A C v Λ 0 (mwuInit m n) := by
  refine ⟨fun _ ↦ by simp [mwuInit], by simp [mwuInit], fun _ ↦ by simp [mwuInit],
    fun _ ↦ by simp [mwuInit], ?_⟩
  simp [mwuInit, two_mul]; linarith

private lemma mwu_eta_bounds_scaled (S : ℕ) {m n : ℕ} (hm : m ≤ n ^ 2) (hn : 100 ≤ n) :
    0 < mwuEtaScaled S n ∧ mwuEtaScaled S n * mwuWidthScaled S n ≤ 1 / 2 ∧
      mwuEtaScaled S n * (mwuWidthScaled S n) ^ 2 ≤
        (1 / 8 : ℝ) * √(n : ℝ) / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 3) ∧
      Real.log (2 * (m : ℝ) + 1) / (mwuEtaScaled S n * (mwuStepsScaled S n : ℝ)) ≤
        (1 / 8 : ℝ) * √(n : ℝ) / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 3) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlog := four_lt_log_of_hundred_le hn
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hS1 : (1 : ℝ) ≤ (max 1 S : ℝ) := by exact_mod_cast le_max_left 1 S
  have hS_pos : (0 : ℝ) < (max 1 S : ℝ) := by positivity
  let L : ℝ := ((Nat.log2 n + 2 : ℕ) : ℝ)
  have hL2 : 2 ≤ L := by dsimp [L]; exact_mod_cast (show 2 ≤ Nat.log2 n + 2 by omega)
  have hlog_L : Real.log (n : ℝ) ≤ L := by
    have := log_nat_le_log2_add_one (show 1 ≤ n by omega); dsimp [L]; push_cast; linarith
  have hη_pos : 0 < mwuEtaScaled S n := by rw [mwuEtaScaled]; positivity
  have hdiv : √(n : ℝ) / (8 * (max 1 S : ℝ) * L ^ 3) ≤
      (1 / 8 : ℝ) * √(n : ℝ) / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 3) := by
    rw [show (1 / 8 : ℝ) * √(n : ℝ) / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 3) =
      √(n : ℝ) / (8 * (max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 3) by ring]
    exact div_le_div_of_nonneg_left hsq_pos.le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_pos.le hlog_L 3) (by positivity))
  refine ⟨hη_pos, ?_, ?_, ?_⟩
  · have hw : mwuWidthScaled S n ≤ 20 * (max 1 S : ℝ) * √(n : ℝ) * L ^ 4 := by
      rw [mwuWidthScaled]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_pos.le hlog_L 4) (by positivity)
    have hmul := (mul_le_mul_of_nonneg_left hw hη_pos.le).trans_eq
      (by rw [mwuEtaScaled]; dsimp [L]; push_cast
          field_simp [hS_pos.ne', hsq_pos.ne']; ring :
        mwuEtaScaled S n * (20 * (max 1 S : ℝ) * √(n : ℝ) * L ^ 4) =
          1 / (160 * (max 1 S : ℝ) ^ 2 * L ^ 7))
    have hS2 : (1 : ℝ) ≤ (max 1 S : ℝ) ^ 2 := one_le_pow₀ hS1
    have hL7 : (128 : ℝ) ≤ L ^ 7 := by
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL2 7]
    exact hmul.trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith))
  · have hwsq : (mwuWidthScaled S n) ^ 2 ≤ 400 * (max 1 S : ℝ) ^ 2 * (n : ℝ) * L ^ 8 := by
      rw [mwuWidthScaled, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hn_pos.le, ← pow_mul]
      exact (by ring_nf : 20 ^ 2 * (max 1 S : ℝ) ^ 2 * (n : ℝ) * (Real.log (n : ℝ)) ^ 8 =
        400 * (max 1 S : ℝ) ^ 2 * (n : ℝ) * (Real.log (n : ℝ)) ^ 8).le.trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_pos.le hlog_L 8) (by positivity))
    exact ((mul_le_mul_of_nonneg_left hwsq hη_pos.le).trans_eq
      (by rw [mwuEtaScaled]; dsimp [L]; push_cast; field_simp [hS_pos.ne', hsq_pos.ne']
          rw [Real.sq_sqrt hn_pos.le]; ring)).trans hdiv
  · have hT_eq : mwuEtaScaled S n * (mwuStepsScaled S n : ℝ) =
        16 * (max 1 S : ℝ) * L ^ 4 / √(n : ℝ) := by
      rw [mwuEtaScaled, mwuStepsScaled]; dsimp [L]; push_cast
      field_simp [hS_pos.ne', hsq_pos.ne']; ring
    rw [hT_eq]
    exact ((div_le_div_of_nonneg_right (log_two_mul_add_one_le hm) (by positivity)).trans_eq
      (by field_simp [hS_pos.ne', hsq_pos.ne']; ring)).trans hdiv

private lemma mwu_lin_avg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v x : Fin n → ℝ)
    {Λ thresh slack W w0 : ℝ} {wPos wNeg : Fin m → ℝ} (hW_pos : 0 < W)
    (hlin : linDualObj A (w0 / W) (fun i ↦ wPos i / W) (fun i ↦ wNeg i / W) v x ≤
      -(w0 / W) * Λ + thresh * (∑ i, wPos i / W + ∑ i, wNeg i / W) + slack) :
    w0 * (Λ - dotProd v x / √(n : ℝ)) + ∑ i : Fin m, wPos i * (matVec A x i - thresh) +
        ∑ i : Fin m, wNeg i * (-matVec A x i - thresh) ≤ W * slack := by
  have hmul := mul_le_mul_of_nonneg_left hlin hW_pos.le
  rw [linDualObj_apply, dotProd_apply (fun i ↦ wPos i / W),
    dotProd_apply (fun i ↦ wNeg i / W)] at hmul
  have hcancel : ∀ f : Fin m → ℝ,
      W * ∑ i : Fin m, (f i / W) * matVec A x i = ∑ i : Fin m, f i * matVec A x i := fun f ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      change W * (f i / W * matVec A x i) = f i * matVec A x i
      field_simp [hW_pos.ne']
  have hlhs : W * (-(w0 / W) * dotProd v x / √(n : ℝ) +
        ∑ i, (wPos i / W) * matVec A x i - ∑ i, (wNeg i / W) * matVec A x i) =
      -w0 * dotProd v x / √(n : ℝ) + ∑ i, wPos i * matVec A x i - ∑ i, wNeg i * matVec A x i := by
    rw [mul_sub, mul_add, hcancel wPos, hcancel wNeg,
      show W * (-(w0 / W) * dotProd v x / √(n : ℝ)) = -w0 * dotProd v x / √(n : ℝ) by
        field_simp [hW_pos.ne']]
  have hrhs : W * (-(w0 / W) * Λ + thresh * (∑ i, wPos i / W + ∑ i, wNeg i / W) + slack) =
      -w0 * Λ + thresh * (∑ i, wPos i + ∑ i, wNeg i) + W * slack := by
    rw [mul_add, mul_add, ← Finset.sum_div, ← Finset.sum_div, ← add_div,
      mul_left_comm W thresh, mul_div_cancel₀ _ hW_pos.ne',
      ← mul_assoc W (-(w0 / W)) Λ, mul_neg, mul_div_cancel₀ _ hW_pos.ne', neg_mul]
  have hsum : w0 * (Λ - dotProd v x / √(n : ℝ)) + ∑ i : Fin m, wPos i * (matVec A x i - thresh) +
        ∑ i : Fin m, wNeg i * (-matVec A x i - thresh) =
      (-w0 * dotProd v x / √(n : ℝ) + ∑ i, wPos i * matVec A x i - ∑ i, wNeg i * matVec A x i) -
        (-w0 * Λ + thresh * (∑ i, wPos i + ∑ i, wNeg i)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [show ∑ i, wNeg i * -matVec A x i = -∑ i, wNeg i * matVec A x i by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
  rw [hlhs, hrhs] at hmul; linarith

private lemma mwu_pot_step {ι : Type*} [Fintype ι] (w d : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {η M : ℝ} (hη : 0 ≤ η) (hM : ∀ i, |d i| ≤ M) (hηM : η * M ≤ 1 / 2) :
    ∑ i : ι, w i * Real.exp (η * d i) ≤
      (1 + η ^ 2 * M ^ 2) * ∑ i : ι, w i + η * ∑ i : ι, w i * d i := by
  have ht : ∀ i, w i * Real.exp (η * d i) ≤ (1 + η ^ 2 * M ^ 2) * w i + η * (w i * d i) :=
    fun i ↦ by
      have hm : |η * d i| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_nonneg hη]; exact (mul_le_mul_of_nonneg_left (hM i) hη).trans hηM
      have hsq : (η * d i) ^ 2 ≤ η ^ 2 * M ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left
          ((sq_abs (d i)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hM i) 2)) (sq_nonneg _)
      have hle : Real.exp (η * d i) ≤ 1 + η ^ 2 * M ^ 2 + η * d i :=
        (exp_le_one_add_add_sq_of_abs_le_half hm).trans (by linarith)
      exact (mul_le_mul_of_nonneg_left hle (hw i)).trans_eq (by ring)
  exact (Finset.sum_le_sum fun i _ ↦ ht i).trans_eq
    (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum])

private lemma mwu_step_valid_scaled (S : ℕ) {m n : ℕ} (hm : m ≤ n ^ 2) (hn : 100 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) {C : ℝ} (hC0 : 0 ≤ C) (hC_hi : C ≤ √(Real.log (n : ℝ)) / 3)
    {v : Fin n → ℝ} (hv : vecL2Norm v ≤ 2 * √(n : ℝ))
    {Λ : ℝ} (hΛ : Λ ∈ Set.Icc (0 : ℝ) (2 * √(n : ℝ)))
    {t : ℕ} {s : MwuState m n} (hs : ValidMwuStateScaled S A C v Λ t s)
    {x : Fin n → ℝ} (hx_box : ∀ j : Fin n, |x j| ≤ 1)
    (hx_width : vecLinfNorm (matVec A x) ≤
      10 * (max 1 S : ℝ) * √(n : ℝ) * (Real.log (n : ℝ)) ^ 4)
    (hx_lin : let W := s.w0 + ∑ i : Fin m, s.wPos i + ∑ i : Fin m, s.wNeg i
      linDualObj A (s.w0 / W) (fun i ↦ s.wPos i / W) (fun i ↦ s.wNeg i / W) v x ≤
        oracleThreshScaled S m n C (s.w0 / W) (fun i ↦ s.wPos i / W) (fun i ↦ s.wNeg i / W) Λ) :
    let η := mwuEtaScaled S n; let thresh := Discrepancy.spencerThreshold m n C
    ValidMwuStateScaled S A C v Λ (t + 1)
      { w0 := s.w0 * Real.exp (η * (Λ - dotProd v x / √(n : ℝ)))
        wPos := fun i ↦ s.wPos i * Real.exp (η * (matVec A x i - thresh))
        wNeg := fun i ↦ s.wNeg i * Real.exp (η * (-matVec A x i - thresh))
        sumX := s.sumX + x } := by
  have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hlog := four_lt_log_of_hundred_le hn
  have hS1 : (1 : ℝ) ≤ (max 1 S : ℝ) := by exact_mod_cast le_max_left 1 S
  have hS_pos : (0 : ℝ) < (max 1 S : ℝ) := by positivity
  rcases mwu_eta_bounds_scaled S hm hn with ⟨hη_pos, hηW, _, _⟩
  rcases hs with ⟨hsumX, hw0, hwPos, hwNeg, hW_ub⟩
  let W := s.w0 + ∑ i : Fin m, s.wPos i + ∑ i : Fin m, s.wNeg i
  have hw0_pos : 0 < s.w0 := by rw [hw0]; exact Real.exp_pos _
  have hwP_pos : ∀ i, 0 < s.wPos i := fun i ↦ by rw [hwPos i]; exact Real.exp_pos _
  have hwN_pos : ∀ i, 0 < s.wNeg i := fun i ↦ by rw [hwNeg i]; exact Real.exp_pos _
  have hW_pos : 0 < W := by
    have h1 : 0 ≤ ∑ i, s.wPos i := Finset.sum_nonneg fun i _ ↦ (hwP_pos i).le
    have h2 : 0 ≤ ∑ i, s.wNeg i := Finset.sum_nonneg fun i _ ↦ (hwN_pos i).le
    dsimp [W]; linarith
  have hdot_add : dotProd v (s.sumX + x) = dotProd v s.sumX + dotProd v x := by
    simp only [dotProd_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  refine ⟨fun j ↦ ?_, ?_, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Nat.cast_add, Nat.cast_one]
    exact (abs_add_le _ _).trans (add_le_add (hsumX j) (hx_box j))
  · dsimp only; rw [hw0, ← Real.exp_add]; congr 1; rw [hdot_add]; push_cast; ring
  · dsimp only; rw [hwPos i, ← Real.exp_add, matVec_add, Pi.add_apply]; congr 1; push_cast; ring
  · dsimp only; rw [hwNeg i, ← Real.exp_add, matVec_add, Pi.add_apply]; congr 1; push_cast; ring
  · dsimp only
    have hcmn_le :
        Discrepancy.spencerThreshold m n C ≤
          10 * (max 1 S : ℝ) * √(n : ℝ) * (Real.log (n : ℝ)) ^ 4 := by
      have hsq2 : √(2 : ℝ) < 3 / 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have h1 : (√(2 : ℝ) / 3) * √(n : ℝ) * Real.log (n : ℝ) ≤
          (1 / 2 : ℝ) * √(n : ℝ) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hsq_pos.le)
          (by linarith)
      have hlog_pow : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 4 :=
        le_self_pow₀ (by linarith) (by norm_num)
      have h10 : (1 / 2 : ℝ) * √(n : ℝ) * Real.log (n : ℝ) ≤
          10 * √(n : ℝ) * (Real.log (n : ℝ)) ^ 4 := by nlinarith [hsq_pos.le]
      have hS_mul : 10 * √(n : ℝ) * (Real.log (n : ℝ)) ^ 4 ≤
          10 * (max 1 S : ℝ) * √(n : ℝ) * (Real.log (n : ℝ)) ^ 4 := by
        have hnn : 0 ≤ 10 * √(n : ℝ) * (Real.log (n : ℝ)) ^ 4 := by positivity
        nlinarith
      exact ((spencerThreshold_le_polylog hm hn hC0 hC_hi).trans (h1.trans h10)).trans hS_mul
    have h0_w : |Λ - dotProd v x / √(n : ℝ)| ≤ mwuWidthScaled S n := by
      have hdiv : |dotProd v x / √(n : ℝ)| ≤ 2 * √(n : ℝ) := by
        rw [abs_div, abs_of_pos hsq_pos, div_le_iff₀ hsq_pos]
        exact (dotProd_box_le hv hx_box).trans_eq
          (by rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)])
      have h4 : |Λ - dotProd v x / √(n : ℝ)| ≤ 4 * √(n : ℝ) :=
        (abs_sub _ _).trans (by rw [abs_of_nonneg hΛ.1]; linarith [hΛ.2])
      have hlog2 : (16 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
      have hlog4 : (16 : ℝ) ≤ (Real.log (n : ℝ)) ^ 4 := by nlinarith
      have hbase : 4 * √(n : ℝ) ≤ 20 * √(n : ℝ) * (Real.log (n : ℝ)) ^ 4 := by nlinarith
      have hS_mul : 20 * √(n : ℝ) * (Real.log (n : ℝ)) ^ 4 ≤ mwuWidthScaled S n := by
        rw [mwuWidthScaled]; have hnn : 0 ≤ 20 * √(n : ℝ) * (Real.log (n : ℝ)) ^ 4 := by positivity
        nlinarith
      exact h4.trans (hbase.trans hS_mul)
    have hpos_w : ∀ i : Fin m,
        |matVec A x i - Discrepancy.spencerThreshold m n C| ≤ mwuWidthScaled S n :=
      fun i ↦ (abs_sub _ _).trans (by
        rw [abs_of_nonneg (Discrepancy.spencerThreshold_nonneg m n hC0), mwuWidthScaled]
        linarith [abs_apply_le_vecLinfNorm (matVec A x) i])
    have hneg_w : ∀ i : Fin m,
        |-matVec A x i - Discrepancy.spencerThreshold m n C| ≤ mwuWidthScaled S n :=
      fun i ↦ (abs_sub _ _).trans (by
        rw [abs_neg, abs_of_nonneg (Discrepancy.spencerThreshold_nonneg m n hC0), mwuWidthScaled]
        linarith [abs_apply_le_vecLinfNorm (matVec A x) i])
    have h0 : s.w0 * Real.exp (mwuEtaScaled S n * (Λ - dotProd v x / √(n : ℝ))) ≤
        (1 + (mwuEtaScaled S n) ^ 2 * (mwuWidthScaled S n) ^ 2) * s.w0 +
          mwuEtaScaled S n * (s.w0 * (Λ - dotProd v x / √(n : ℝ))) := by
      have hm0 : |mwuEtaScaled S n * (Λ - dotProd v x / √(n : ℝ))| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos hη_pos]
        exact (mul_le_mul_of_nonneg_left h0_w hη_pos.le).trans hηW
      have hsq : (mwuEtaScaled S n * (Λ - dotProd v x / √(n : ℝ))) ^ 2 ≤
          (mwuEtaScaled S n) ^ 2 * (mwuWidthScaled S n) ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left
          ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h0_w 2)) (sq_nonneg _)
      have he0 : Real.exp (mwuEtaScaled S n * (Λ - dotProd v x / √(n : ℝ))) ≤
          1 + (mwuEtaScaled S n) ^ 2 * (mwuWidthScaled S n) ^ 2 +
            mwuEtaScaled S n * (Λ - dotProd v x / √(n : ℝ)) :=
        (exp_le_one_add_add_sq_of_abs_le_half hm0).trans (by linarith)
      exact (mul_le_mul_of_nonneg_left he0 hw0_pos.le).trans_eq (by ring)
    have hP := mwu_pot_step s.wPos (fun i ↦ matVec A x i - Discrepancy.spencerThreshold m n C)
      (fun i ↦ (hwP_pos i).le) hη_pos.le hpos_w hηW
    have hN := mwu_pot_step s.wNeg (fun i ↦ -matVec A x i - Discrepancy.spencerThreshold m n C)
      (fun i ↦ (hwN_pos i).le) hη_pos.le hneg_w hηW
    have hx_lin' : linDualObj A (s.w0 / W) (fun i ↦ s.wPos i / W)
          (fun i ↦ s.wNeg i / W) v x ≤
        -(s.w0 / W) * Λ + Discrepancy.spencerThreshold m n C *
          (∑ i, s.wPos i / W + ∑ i, s.wNeg i / W) +
          (3 / 4 : ℝ) * √(n : ℝ) / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 3) := by
      simpa only [W, oracleThreshScaled_def] using hx_lin
    have havg := mwu_lin_avg A v x hW_pos hx_lin'
    have hexp1 := Real.add_one_le_exp
      (mwuEtaScaled S n * ((3 / 4 : ℝ) * √(n : ℝ) / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 3)) +
        (mwuEtaScaled S n) ^ 2 * (mwuWidthScaled S n) ^ 2)
    have hsum_step : s.w0 * Real.exp (mwuEtaScaled S n * (Λ - dotProd v x / √(n : ℝ))) +
          ∑ i : Fin m, s.wPos i *
            Real.exp (mwuEtaScaled S n * (matVec A x i - Discrepancy.spencerThreshold m n C)) +
          ∑ i : Fin m, s.wNeg i *
            Real.exp (mwuEtaScaled S n * (-matVec A x i - Discrepancy.spencerThreshold m n C)) ≤
        W * Real.exp (mwuEtaScaled S n *
            ((3 / 4 : ℝ) * √(n : ℝ) / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 3)) +
          (mwuEtaScaled S n) ^ 2 * (mwuWidthScaled S n) ^ 2) := by
      have hsum_add := add_le_add (add_le_add h0 hP) hN
      have havg_mul := mul_le_mul_of_nonneg_left havg hη_pos.le
      have h2 : (1 + (mwuEtaScaled S n) ^ 2 * (mwuWidthScaled S n) ^ 2) * W +
            mwuEtaScaled S n *
              (W * ((3 / 4 : ℝ) * √(n : ℝ) / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 3))) =
          W * (mwuEtaScaled S n *
              ((3 / 4 : ℝ) * √(n : ℝ) / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 3)) +
            (mwuEtaScaled S n) ^ 2 * (mwuWidthScaled S n) ^ 2 + 1) := by ring
      have h3 := mul_le_mul_of_nonneg_left hexp1 hW_pos.le
      dsimp only [W] at havg_mul h2 h3 ⊢; linarith
    exact (hsum_step.trans (mul_le_mul_of_nonneg_right hW_ub (Real.exp_pos _).le)).trans_eq
      (by rw [mul_assoc, ← Real.exp_add]; push_cast; ring_nf)

private lemma mwu_witness_of_valid_scaled (S : ℕ) {m n : ℕ} (hm : m ≤ n ^ 2) (hn : 100 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (C : ℝ) (v : Fin n → ℝ) (Λ : ℝ)
    {s : MwuState m n} (hs : ValidMwuStateScaled S A C v Λ (mwuStepsScaled S n) s) :
    MwuWitnessScaled S A C v Λ ((1 / (mwuStepsScaled S n : ℝ)) • s.sumX) := by
  have hT_pos : (0 : ℝ) < (mwuStepsScaled S n : ℝ) := by rw [mwuStepsScaled]; positivity
  have hS_pos : (0 : ℝ) < (max 1 S : ℝ) := by positivity
  rcases mwu_eta_bounds_scaled S hm hn with ⟨hη_pos, _, hηW2, hlog_m⟩
  rcases hs with ⟨hsumX, hw0, hwPos, hwNeg, hW_ub⟩
  let errTot : ℝ := (3 / 4 : ℝ) * √(n : ℝ) / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 3) +
    mwuEtaScaled S n * (mwuWidthScaled S n) ^ 2
  have hexp_all : ∀ val : ℝ, Real.exp (mwuEtaScaled S n * val) ≤
      (2 * (m : ℝ) + 1) * Real.exp ((mwuStepsScaled S n : ℝ) * (mwuEtaScaled S n * errTot)) →
      val / (mwuStepsScaled S n : ℝ) ≤ √(n : ℝ) / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 3) :=
    fun val hle ↦ by
      have hlog := Real.log_le_log (Real.exp_pos _) hle
      rw [Real.log_exp, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog
      have hdiv := div_le_div_of_nonneg_right hlog (mul_pos hη_pos hT_pos).le
      have hlhs : mwuEtaScaled S n * val / (mwuEtaScaled S n * (mwuStepsScaled S n : ℝ)) =
          val / (mwuStepsScaled S n : ℝ) := mul_div_mul_left _ _ hη_pos.ne'
      have hrhs : (Real.log (2 * (m : ℝ) + 1) +
            (mwuStepsScaled S n : ℝ) * (mwuEtaScaled S n * errTot)) /
            (mwuEtaScaled S n * (mwuStepsScaled S n : ℝ)) =
          Real.log (2 * (m : ℝ) + 1) / (mwuEtaScaled S n * (mwuStepsScaled S n : ℝ)) + errTot := by
        field_simp [hη_pos.ne', hT_pos.ne']
      have hsum_err : (1 / 8 : ℝ) * √(n : ℝ) / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 3) +
          ((3 / 4 : ℝ) * √(n : ℝ) / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 3) +
            (1 / 8 : ℝ) * √(n : ℝ) / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 3)) =
          √(n : ℝ) / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 3) := by ring
      rw [hlhs, hrhs] at hdiv; dsimp only [errTot] at hdiv; linarith
  have hwP_pos : ∀ i, 0 < s.wPos i := fun i ↦ by rw [hwPos i]; exact Real.exp_pos _
  have hwN_pos : ∀ i, 0 < s.wNeg i := fun i ↦ by rw [hwNeg i]; exact Real.exp_pos _
  have hW_rew : (mwuStepsScaled S n : ℝ) * (mwuEtaScaled S n *
      ((3 / 4 : ℝ) * √(n : ℝ) / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 3)) +
      (mwuEtaScaled S n) ^ 2 * (mwuWidthScaled S n) ^ 2) =
      (mwuStepsScaled S n : ℝ) * (mwuEtaScaled S n * errTot) := by dsimp only [errTot]; ring
  rw [hW_rew] at hW_ub
  refine ⟨fun j ↦ ?_, fun i ↦ ?_, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (one_div_pos.mpr hT_pos), one_div,
      inv_mul_le_iff₀ hT_pos, mul_one]; exact hsumX j
  · have hP_le : s.wPos i ≤ s.w0 + ∑ j : Fin m, s.wPos j + ∑ j : Fin m, s.wNeg j := by
      have h1 : 0 ≤ s.w0 := by rw [hw0]; exact (Real.exp_pos _).le
      have h2 : 0 ≤ ∑ j, s.wNeg j := Finset.sum_nonneg fun j _ ↦ (hwN_pos j).le
      linarith [Finset.single_le_sum (fun j _ ↦ (hwP_pos j).le) (Finset.mem_univ i)]
    have hN_le : s.wNeg i ≤ s.w0 + ∑ j : Fin m, s.wPos j + ∑ j : Fin m, s.wNeg j := by
      have h1 : 0 ≤ s.w0 := by rw [hw0]; exact (Real.exp_pos _).le
      have h2 : 0 ≤ ∑ j, s.wPos j := Finset.sum_nonneg fun j _ ↦ (hwP_pos j).le
      linarith [Finset.single_le_sum (fun j _ ↦ (hwN_pos j).le) (Finset.mem_univ i)]
    have hup := hexp_all _ (hwPos i ▸ hP_le.trans hW_ub)
    have hdn := hexp_all _ (hwNeg i ▸ hN_le.trans hW_ub)
    have hmv_smul : matVec A ((1 / (mwuStepsScaled S n : ℝ)) • s.sumX) i =
        matVec A s.sumX i / (mwuStepsScaled S n : ℝ) := by
      rw [matVec_smul, Pi.smul_apply, smul_eq_mul, one_div, mul_comm, ← div_eq_mul_inv]
    rw [hmv_smul, abs_le]; rw [sub_mul_div_cancel_eq hT_pos.ne'] at hup hdn; rw [neg_div] at hdn
    constructor <;> linarith
  · have h0_le : s.w0 ≤ s.w0 + ∑ j : Fin m, s.wPos j + ∑ j : Fin m, s.wNeg j := by
      have h1 : 0 ≤ ∑ j, s.wPos j := Finset.sum_nonneg fun j _ ↦ (hwP_pos j).le
      have h2 : 0 ≤ ∑ j, s.wNeg j := Finset.sum_nonneg fun j _ ↦ (hwN_pos j).le
      linarith
    have hup := hexp_all _ (hw0 ▸ h0_le.trans hW_ub)
    have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hdot_smul : dotProd v ((1 / (mwuStepsScaled S n : ℝ)) • s.sumX) =
        dotProd v s.sumX / (mwuStepsScaled S n : ℝ) := by
      rw [dotProd_smul_right, one_div, mul_comm, ← div_eq_mul_inv]
    have hrew : ((mwuStepsScaled S n : ℝ) * Λ - dotProd v s.sumX / √(n : ℝ)) /
          (mwuStepsScaled S n : ℝ) =
        Λ - dotProd v ((1 / (mwuStepsScaled S n : ℝ)) • s.sumX) / √(n : ℝ) := by
      rw [hdot_smul]; field_simp [hT_pos.ne', hsq_pos.ne']
    rw [hrew] at hup; linarith

private lemma mwuLoopAuxScaled_prob_spec (S : ℕ) {m n : ℕ} (hm : m ≤ n ^ 2) (hn : 100 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : maxEntryNorm A ≤ 1)
    {C : ℝ} (hC0 : 0 ≤ C) (hC_hi : C ≤ √(Real.log (n : ℝ)) / 3)
    {v : Fin n → ℝ} (hv : vecL2Norm v ≤ 2 * √(n : ℝ)) (k : ℕ)
    {Λ : ℝ} (hΛ : Λ ∈ Set.Icc (0 : ℝ) (2 * √(n : ℝ))) :
    ∀ (r t : ℕ) (s : MwuState m n),
      t + r = mwuStepsScaled S n → ValidMwuStateScaled S A C v Λ t s →
      1 - (r : ℝ) * (1 / (n : ℝ)) ^ (mwuBoostTrialsScaled S n + 1) ≤
        (mwuLoopAuxScaled S hn A C v k Λ (mwuStepsScaled S n) r s).prob fun o ↦
          (∀ x, o = some x → MwuWitnessScaled S A C v Λ x) ∧
            (o = none → lpMax A C v < Λ * √(n : ℝ))
  | 0, t, s, htr, hs => by
    have ht : t = mwuStepsScaled S n := by omega
    subst ht; rw [mwuLoopAuxScaled, Nat.cast_zero, zero_mul, sub_zero]
    exact (pure_prob_eq_one_of _ _ ⟨fun _ hx ↦ (Option.some.inj hx) ▸
      mwu_witness_of_valid_scaled S hm hn A C v Λ hs, fun h ↦ by simp at h⟩).symm.le
  | r + 1, t, s, htr, hs => by
    rw [mwuLoopAuxScaled]; let W := s.w0 + ∑ i : Fin m, s.wPos i + ∑ i : Fin m, s.wNeg i
    have hw0_pos : 0 < s.w0 := by rw [hs.2.1]; exact Real.exp_pos _
    have hwP_pos : ∀ i, 0 < s.wPos i := fun i ↦ by rw [hs.2.2.1 i]; exact Real.exp_pos _
    have hwN_pos : ∀ i, 0 < s.wNeg i := fun i ↦ by rw [hs.2.2.2.1 i]; exact Real.exp_pos _
    have hW_pos : 0 < W := by
      have h1 : 0 ≤ ∑ i, s.wPos i := Finset.sum_nonneg fun i _ ↦ (hwP_pos i).le
      have h2 : 0 ≤ ∑ i, s.wNeg i := Finset.sum_nonneg fun i _ ↦ (hwN_pos i).le
      dsimp [W]; linarith
    have hρsum : s.w0 / W + ∑ i, s.wPos i / W + ∑ i, s.wNeg i / W = 1 := by
      rw [← Finset.sum_div, ← Finset.sum_div, ← add_div, ← add_div]; exact div_self hW_pos.ne'
    have horac := boostedRegularizedSolveScaled_prob_spec S hm hn A hA hC0 hC_hi
      (div_nonneg hw0_pos.le hW_pos.le) (fun i ↦ div_nonneg (hwP_pos i).le hW_pos.le)
      (fun i ↦ div_nonneg (hwN_pos i).le hW_pos.le) hρsum hv k (mwuBoostTrialsScaled S n) hΛ
    let p_orac : ℝ := (1 / (n : ℝ)) ^ (mwuBoostTrialsScaled S n + 1)
    have hbind := RandAlg.prob_bind_ge_one_sub
      (boostedRegularizedSolveScaled S hn A C (s.w0 / W) (fun i ↦ s.wPos i / W)
        (fun i ↦ s.wNeg i / W) v k (mwuBoostTrialsScaled S n) Λ)
      (fun o ↦ match o with
        | none => RandAlg.pure none
        | some x =>
          let η := mwuEtaScaled S n; let thresh := Discrepancy.spencerThreshold m n C
          let s' : MwuState m n :=
            { w0 := s.w0 * Real.exp (η * (Λ - dotProd v x / √(n : ℝ)))
              wPos := fun i ↦ s.wPos i * Real.exp (η * (matVec A x i - thresh))
              wNeg := fun i ↦ s.wNeg i * Real.exp (η * (-matVec A x i - thresh))
              sumX := s.sumX + x }
          (mwuLoopAuxScaled S hn A C v k Λ (mwuStepsScaled S n) r s').map id
            (8 * (k * n + m + n + 1)))
      (fun o ↦ (∀ y, o = some y → (∀ j, |y j| ≤ 1) ∧
          vecLinfNorm (matVec A y) ≤ 10 * (max 1 S : ℝ) * √(n : ℝ) * (Real.log (n : ℝ)) ^ 4 ∧
          linDualObj A (s.w0 / W) (fun i ↦ s.wPos i / W) (fun i ↦ s.wNeg i / W) v y ≤
            oracleThreshScaled S m n C (s.w0 / W) (fun i ↦ s.wPos i / W)
              (fun i ↦ s.wNeg i / W) Λ) ∧
        (o = none → lpMax A C v < Λ * √(n : ℝ)))
      (fun o ↦ (∀ x, o = some x → MwuWitnessScaled S A C v Λ x) ∧
        (o = none → lpMax A C v < Λ * √(n : ℝ)))
      (ε₁ := p_orac) (ε₂ := (r : ℝ) * p_orac) (by positivity) (by positivity) horac ?_
    · refine le_trans (le_of_eq ?_) hbind; dsimp [p_orac]; push_cast; ring
    · intro o ho
      rcases o with _ | x
      · exact (sub_le_self _ (by positivity)).trans_eq
          (pure_prob_eq_one_of (none : Option (Fin n → ℝ))
            _ ⟨fun _ h ↦ by simp at h, fun _ ↦ ho.2 rfl⟩).symm
      · rw [RandAlg.prob_map]; obtain ⟨hx_box, hx_width, hx_lin⟩ := ho.1 x rfl
        exact mwuLoopAuxScaled_prob_spec S hm hn A hA hC0 hC_hi hv k hΛ r (t + 1) _ (by omega)
          (mwu_step_valid_scaled S hm hn A hC0 hC_hi hv hΛ hs hx_box hx_width hx_lin)

private lemma mwu_boost_union_le_scaled (S : ℕ) {n : ℕ} (hn : 100 ≤ n) :
    100 * (bsSteps n * mwuStepsScaled S n) ≤ n ^ (mwuBoostTrialsScaled S n + 1) := by
  let S₁ : ℕ := max 1 S; let K_S : ℕ := Nat.log2 S₁
  let L : ℕ := Nat.log2 n + 2; let K : ℕ := Nat.log2 L
  have hK_le : K ≤ L :=
    ((Nat.lt_pow_self (by norm_num : 1 < 2)).trans_le (Nat.log2_self_le (by omega))).le
  have hbs_le : bsSteps n ≤ 8 * L := by change 4 * K + 5 ≤ 8 * L; omega
  have hmwu_le : 100 * bsSteps n * mwuStepsScaled S n ≤ 2 ^ (16 * K + 4 * K_S + 46) := by
    have h1 : 100 * bsSteps n * mwuStepsScaled S n ≤ (40960000 * L ^ 16) * S₁ ^ 4 := by
      rw [show mwuStepsScaled S n = 51200 * S₁ ^ 4 * L ^ 15 from rfl]
      calc 100 * bsSteps n * (51200 * S₁ ^ 4 * L ^ 15)
          ≤ 100 * (8 * L) * (51200 * S₁ ^ 4 * L ^ 15) := by gcongr
        _ = (40960000 * L ^ 16) * S₁ ^ 4 := by ring
    have h4 : (2 ^ 26 * (2 ^ (K + 1)) ^ 16) * (2 ^ (K_S + 1)) ^ 4 =
        2 ^ (16 * K + 4 * K_S + 46) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; ring_nf
    exact (h1.trans (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num : 40960000 ≤ 2 ^ 26)
      (Nat.pow_le_pow_left (Nat.lt_log2_self (n := L)).le 16))
      (Nat.pow_le_pow_left (Nat.lt_log2_self (n := S₁)).le 4))).trans_eq h4
  have hpow_ge : 2 ^ (16 * K + 4 * K_S + 46) ≤ n ^ (mwuBoostTrialsScaled S n + 1) := by
    have h2 : 2 ^ (18 * K + 6 * K_S + 48) = (2 ^ 6) ^ (mwuBoostTrialsScaled S n + 1) := by
      rw [mwuBoostTrialsScaled, ← pow_mul]; congr 1; dsimp [K_S, S₁, K, L]; ring
    exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans
      (h2.trans_le (Nat.pow_le_pow_left (by omega : 2 ^ 6 ≤ n) _))
  calc 100 * (bsSteps n * mwuStepsScaled S n) = 100 * bsSteps n * mwuStepsScaled S n := by ring
    _ ≤ 2 ^ (16 * K + 4 * K_S + 46) := hmwu_le
    _ ≤ n ^ (mwuBoostTrialsScaled S n + 1) := hpow_ge

private lemma binarySearch_gap_le {n : ℕ} (hn : 100 ≤ n) :
    2 * √(n : ℝ) / (2 : ℝ) ^ (bsSteps n) ≤ √(n : ℝ) / (Real.log (n : ℝ)) ^ 4 := by
  have hsq_nn : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith [four_lt_log_of_hundred_le hn]
  have hlog_le : Real.log (n : ℝ) ≤ ((Nat.log2 n + 2 : ℕ) : ℝ) := by
    have := log_nat_le_log2_add_one (show 1 ≤ n by omega); push_cast; linarith
  have hL_pow : ((Nat.log2 n + 2 : ℕ) : ℝ) < (2 : ℝ) ^ (Nat.log2 (Nat.log2 n + 2) + 1) := by
    exact_mod_cast Nat.lt_log2_self
  have hpow_le : 2 * (Real.log (n : ℝ)) ^ 4 ≤ (2 : ℝ) ^ (bsSteps n) :=
    calc 2 * (Real.log (n : ℝ)) ^ 4 ≤ 2 * ((Nat.log2 n + 2 : ℕ) : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_pos.le hlog_le 4) zero_le_two
      _ ≤ 2 * ((2 : ℝ) ^ (Nat.log2 (Nat.log2 n + 2) + 1)) ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hL_pow.le 4) zero_le_two
      _ = (2 : ℝ) ^ (bsSteps n) := by rw [← pow_mul, ← pow_succ', bsSteps]; congr 1; ring
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

private lemma binarySearchLoopScaled_prob_spec (S : ℕ) {m n : ℕ} (hm : m ≤ n ^ 2) (hn : 100 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : maxEntryNorm A ≤ 1)
    {C : ℝ} (hC0 : 0 ≤ C) (hC_hi : C ≤ √(Real.log (n : ℝ)) / 3)
    {v : Fin n → ℝ} (hv : vecL2Norm v ≤ 2 * √(n : ℝ)) (k : ℕ) :
    ∀ (b : ℕ) (st : BSState n),
      0 ≤ st.lo → st.lo ≤ st.hi → st.hi ≤ 2 * √(n : ℝ) →
      MwuWitnessScaled S A C v st.lo st.xLo → lpMax A C v / √(n : ℝ) ≤ st.hi →
      1 - (b : ℝ) * ((mwuStepsScaled S n : ℝ) * (1 / (n : ℝ)) ^ (mwuBoostTrialsScaled S n + 1)) ≤
        (binarySearchLoopScaled S hn A C v k b st).prob fun stFin ↦
          stFin.lo ≤ stFin.hi ∧ stFin.hi ≤ 2 * √(n : ℝ) ∧
            stFin.hi - stFin.lo = (st.hi - st.lo) / (2 : ℝ) ^ b ∧
            MwuWitnessScaled S A C v stFin.lo stFin.xLo ∧ lpMax A C v / √(n : ℝ) ≤ stFin.hi
  | 0, st, _, hlo_hi, hhi_ub, hwit, hlp_ub => by
    rw [binarySearchLoopScaled, Nat.cast_zero, zero_mul, sub_zero]
    exact (pure_prob_eq_one_of st _ ⟨hlo_hi, hhi_ub, by simp, hwit, hlp_ub⟩).symm.le
  | b + 1, st, hlo0, hlo_hi, hhi_ub, hwit, hlp_ub => by
    rw [binarySearchLoopScaled]; let mid : ℝ := (st.lo + st.hi) / 2
    have hmid_mem : mid ∈ Set.Icc (0 : ℝ) (2 * √(n : ℝ)) :=
      ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    have hmwu : 1 - (mwuStepsScaled S n : ℝ) *
          (1 / (n : ℝ)) ^ (mwuBoostTrialsScaled S n + 1) ≤
        (mwuLoopScaled S hn A C v k mid).prob fun o ↦
          (∀ x, o = some x → MwuWitnessScaled S A C v mid x) ∧
          (o = none → lpMax A C v < mid * √(n : ℝ)) := by
      rw [mwuLoopScaled, RandAlg.prob_map]
      exact mwuLoopAuxScaled_prob_spec S hm hn A hA hC0 hC_hi hv k hmid_mem
        (mwuStepsScaled S n) 0 (mwuInit m n) (zero_add _) (validMwuStateScaled_init S A C v mid)
    let p_mwu : ℝ := (mwuStepsScaled S n : ℝ) * (1 / (n : ℝ)) ^ (mwuBoostTrialsScaled S n + 1)
    have hbind := RandAlg.prob_bind_ge_one_sub (mwuLoopScaled S hn A C v k mid)
      (fun o ↦ binarySearchLoopScaled S hn A C v k b (match o with
        | some x => ⟨mid, st.hi, x⟩ | none => ⟨st.lo, mid, st.xLo⟩))
      (fun o ↦ (∀ x, o = some x → MwuWitnessScaled S A C v mid x) ∧
        (o = none → lpMax A C v < mid * √(n : ℝ)))
      (fun stFin ↦ stFin.lo ≤ stFin.hi ∧ stFin.hi ≤ 2 * √(n : ℝ) ∧
        stFin.hi - stFin.lo = (st.hi - st.lo) / (2 : ℝ) ^ (b + 1) ∧
        MwuWitnessScaled S A C v stFin.lo stFin.xLo ∧ lpMax A C v / √(n : ℝ) ≤ stFin.hi)
      (ε₁ := p_mwu) (ε₂ := (b : ℝ) * p_mwu) (by positivity) (by positivity) hmwu ?_
    · refine le_trans (le_of_eq ?_) hbind; dsimp [p_mwu]; push_cast; ring
    · intro o ho; have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      cases o with
      | none =>
        have hlp_mid : lpMax A C v / √(n : ℝ) ≤ mid := (div_le_iff₀ hsq_pos).mpr (ho.2 rfl).le
        exact (binarySearchLoopScaled_prob_spec S hm hn A hA hC0 hC_hi hv k b
          ⟨st.lo, mid, st.xLo⟩ hlo0 (by dsimp [mid]; linarith) (by dsimp [mid]; linarith)
          hwit hlp_mid).trans
          (RandAlg.prob_mono _ fun stFin ⟨h1, h2, h3, h4, h5⟩ ↦
            ⟨h1, h2, by rw [h3]; dsimp [mid]; rw [pow_succ]; ring, h4, h5⟩)
      | some x =>
        exact (binarySearchLoopScaled_prob_spec S hm hn A hA hC0 hC_hi hv k b
          ⟨mid, st.hi, x⟩ hmid_mem.1 (by dsimp [mid]; linarith) hhi_ub
          (ho.1 x rfl) hlp_ub).trans
          (RandAlg.prob_mono _ fun stFin ⟨h1, h2, h3, h4, h5⟩ ↦
            ⟨h1, h2, by rw [h3]; dsimp [mid]; rw [pow_succ]; ring, h4, h5⟩)

private lemma mwuLoopScaled_maxOps_le (S : ℕ) {m n : ℕ} (hm : m ≤ n ^ 2) (hn : 100 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (C : ℝ) (v : Fin n → ℝ)
    {k : ℕ} (hk : ∀ j : Fin n, colNnz A j ≤ k) (Λ : ℝ) :
    (mwuLoopScaled S hn A C v k Λ).maxOps ≤
      (max 1 S) ^ 7 * 10 ^ 18 * (k * n + n ^ 2) * (Nat.log2 (n + 2) + 2) ^ 26 := by
  let S₁ : ℕ := max 1 S; have hS₁ : 1 ≤ S₁ := le_max_left 1 S
  let H : ℕ := Nat.log2 (n + 2) + 2; have hH1 : 1 ≤ H := by dsimp [H]; omega
  let C_step : ℕ :=
    (mwuBoostTrialsScaled S n + 1) * (S₁ ^ 2 * 4 * 10 ^ 12 * (k * n + n ^ 2) * H ^ 10)
  have hstep : ∀ r s, (mwuLoopAuxScaled S hn A C v k Λ (mwuStepsScaled S n) r s).maxOps ≤
      r * C_step := by
    intro r; induction r with
    | zero => intro s; simp [mwuLoopAuxScaled]
    | succ r ih =>
      intro s; rw [mwuLoopAuxScaled]
      let W := s.w0 + ∑ i : Fin m, s.wPos i + ∑ i : Fin m, s.wNeg i
      refine (RandAlg.bind_maxOps_le _ _ (8 * (k * n + m + n + 1) + r * C_step) fun o _ ↦
        ?_).trans ?_
      · cases o with
        | none => simp
        | some x =>
          rw [RandAlg.map_maxOps]; exact (add_le_add (ih _) le_rfl).trans_eq (add_comm _ _)
      · have horac := boostedRegularizedSolveScaled_maxOps_le S hm hn A C (s.w0 / W)
          (fun i ↦ s.wPos i / W) (fun i ↦ s.wNeg i / W) v hk (mwuBoostTrialsScaled S n) Λ
        have hupd : 8 * (k * n + m + n + 1) ≤
            (mwuBoostTrialsScaled S n + 1) * (S₁ ^ 2 * 10 ^ 12 * (k * n + n ^ 2) * H ^ 10) :=
          ((opsPad_le hm (by omega : 1 ≤ n) k 10).trans (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_right _ (by
              have hS2 : 1 ≤ S₁ ^ 2 := Nat.one_le_pow 2 S₁ hS₁
              calc 32 ≤ 1 * 10 ^ 12 := by norm_num
                _ ≤ S₁ ^ 2 * 10 ^ 12 := Nat.mul_le_mul_right _ hS2)))).trans
            (Nat.le_mul_of_pos_left _ (by omega))
        have h1 : (boostedRegularizedSolveScaled S hn A C (s.w0 / W) (fun i ↦ s.wPos i / W)
              (fun i ↦ s.wNeg i / W) v k (mwuBoostTrialsScaled S n) Λ).maxOps +
              8 * (k * n + m + n + 1) ≤ C_step :=
          (add_le_add horac hupd).trans_eq (by dsimp [C_step, S₁]; ring)
        calc (boostedRegularizedSolveScaled S hn A C (s.w0 / W) (fun i ↦ s.wPos i / W)
                (fun i ↦ s.wNeg i / W) v k (mwuBoostTrialsScaled S n) Λ).maxOps +
              (8 * (k * n + m + n + 1) + r * C_step)
            = ((boostedRegularizedSolveScaled S hn A C (s.w0 / W) (fun i ↦ s.wPos i / W)
                  (fun i ↦ s.wNeg i / W) v k (mwuBoostTrialsScaled S n) Λ).maxOps +
                8 * (k * n + m + n + 1)) + r * C_step := by ac_rfl
          _ ≤ C_step + r * C_step := add_le_add h1 le_rfl
          _ = (r + 1) * C_step := by ring
  have hK_le := log2_log2_le (show 1 ≤ n by omega)
  have hH8 : 8 ≤ H := by
    have hlog6 : 6 ≤ Nat.log2 n := (Nat.le_log2 (by omega)).mpr (by omega)
    have hlogm := nat_log2_mono (show n ≤ n + 2 by omega)
    dsimp [H]; omega
  have hR : mwuBoostTrialsScaled S n + 1 ≤ 4 * S₁ * H := by
    rw [mwuBoostTrialsScaled]
    change Nat.log2 S₁ + 3 * Nat.log2 (Nat.log2 n + 2) + 7 + 1 ≤ 4 * S₁ * H
    rcases (show S₁ = 1 ∨ 2 ≤ S₁ by omega) with hS_eq | hS2
    · have hlog1 : Nat.log2 1 = 0 := by decide
      rw [hS_eq, hlog1]; dsimp [H] at hK_le hH8 ⊢; omega
    · have hKS_lt : Nat.log2 S₁ < S₁ :=
        (Nat.lt_pow_self (by norm_num : 1 < 2)).trans_le (Nat.log2_self_le (by omega))
      have hKS_le : Nat.log2 S₁ ≤ S₁ * H := hKS_lt.le.trans (Nat.le_mul_of_pos_right S₁ hH1)
      have h3K : 3 * Nat.log2 (Nat.log2 n + 2) + 8 ≤ 4 * H := by dsimp [H] at hK_le hH8 ⊢; omega
      have h4H : 4 * H ≤ 2 * S₁ * H := by
        calc 4 * H = 2 * 2 * H := by ring
          _ ≤ 2 * S₁ * H := Nat.mul_le_mul_right H (Nat.mul_le_mul_left 2 hS2)
      nlinarith
  have hT : mwuStepsScaled S n ≤ 51200 * S₁ ^ 4 * H ^ 15 := by
    rw [mwuStepsScaled]
    have hpow := Nat.pow_le_pow_left
      (show Nat.log2 n + 2 ≤ H from Nat.add_le_add_right (nat_log2_mono (by omega)) 2) 15
    exact Nat.mul_le_mul_left _ hpow
  have hC_step : C_step ≤ S₁ ^ 3 * 16 * 10 ^ 12 * (k * n + n ^ 2) * H ^ 11 := by
    dsimp [C_step]
    exact (Nat.mul_le_mul_right _ hR).trans_eq (by ring)
  have hbig : (mwuLoopAuxScaled S hn A C v k Λ (mwuStepsScaled S n)
      (mwuStepsScaled S n) (mwuInit m n)).maxOps ≤
      S₁ ^ 7 * 819200 * 10 ^ 12 * (k * n + n ^ 2) * H ^ 26 :=
    (hstep (mwuStepsScaled S n) (mwuInit m n)).trans
      ((Nat.mul_le_mul hT hC_step).trans_eq (by ring))
  have hS7 : 1 ≤ S₁ ^ 7 := Nat.one_le_pow 7 S₁ hS₁
  have hinit : 4 * (k * n + m + n + 1) ≤ S₁ ^ 7 * 16 * (k * n + n ^ 2) * H ^ 26 := by
    have h0 : 4 * (k * n + m + n + 1) ≤ 16 * (k * n + n ^ 2) := by nlinarith
    have h1 : 16 * (k * n + n ^ 2) ≤ S₁ ^ 7 * 16 * (k * n + n ^ 2) :=
      (Nat.le_mul_of_pos_left _ hS7).trans_eq (mul_assoc _ _ _).symm
    exact (h0.trans h1).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow 26 H hH1))
  have hsum : S₁ ^ 7 * 819200 * 10 ^ 12 * (k * n + n ^ 2) * H ^ 26 +
      S₁ ^ 7 * 16 * (k * n + n ^ 2) * H ^ 26 =
      S₁ ^ 7 * (819200 * 10 ^ 12 + 16) * (k * n + n ^ 2) * H ^ 26 := by ring
  rw [mwuLoopScaled, RandAlg.map_maxOps]
  exact ((add_le_add hbig hinit).trans_eq hsum).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (by norm_num : 819200 * 10 ^ 12 + 16 ≤ 10 ^ 18))))

private theorem solveProgramScaled_maxOps_le (S : ℕ) {m n : ℕ} (hm : m ≤ n ^ 2) (hn : 100 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (C : ℝ) (v : Fin n → ℝ)
    {k : ℕ} (hk : ∀ j : Fin n, colNnz A j ≤ k) :
    (solveProgramScaled S hn A C v k).maxOps ≤
      (max 1 S) ^ 7 * 10 ^ 19 * (k * n + n ^ 2) * (Nat.log2 (n + 2) + 2) ^ 27 := by
  let S₁ : ℕ := max 1 S; have hS₁ : 1 ≤ S₁ := le_max_left 1 S
  let H : ℕ := Nat.log2 (n + 2) + 2; have hH1 : 1 ≤ H := by dsimp [H]; omega
  let M_mwu : ℕ := S₁ ^ 7 * 10 ^ 18 * (k * n + n ^ 2) * H ^ 26
  have hbs_ops : ∀ (b : ℕ) (st : BSState n),
      (binarySearchLoopScaled S hn A C v k b st).maxOps ≤ b * M_mwu := by
    intro b; induction b with
    | zero => intro st; simp [binarySearchLoopScaled]
    | succ b ih =>
      intro st; rw [binarySearchLoopScaled]
      refine (RandAlg.bind_maxOps_le _ _ (b * M_mwu) fun _ _ ↦ ih _).trans ?_
      exact (add_le_add (mwuLoopScaled_maxOps_le S hm hn A C v hk _) le_rfl).trans_eq (by ring)
  have hK_le := log2_log2_le (show 1 ≤ n by omega)
  have hB : bsSteps n ≤ 4 * H := by rw [bsSteps]; dsimp [H]; omega
  have hS7 : 1 ≤ S₁ ^ 7 := Nat.one_le_pow 7 S₁ hS₁
  have hn_le : n ≤ S₁ ^ 7 * (k * n + n ^ 2) * H ^ 27 := by
    have h0 : n ≤ k * n + n ^ 2 := by nlinarith
    have h1 : k * n + n ^ 2 ≤ S₁ ^ 7 * (k * n + n ^ 2) := Nat.le_mul_of_pos_left _ hS7
    exact (h0.trans h1).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow 27 H hH1))
  have hbs_main : (binarySearchLoopScaled S hn A C v k (bsSteps n) ⟨0, 2 * √(n : ℝ), 0⟩).maxOps ≤
      S₁ ^ 7 * (4 * 10 ^ 18) * (k * n + n ^ 2) * H ^ 27 :=
    (hbs_ops (bsSteps n) ⟨0, 2 * √(n : ℝ), 0⟩).trans
      ((Nat.mul_le_mul_right _ hB).trans_eq (by dsimp [M_mwu]; ring))
  have hsum : S₁ ^ 7 * (4 * 10 ^ 18) * (k * n + n ^ 2) * H ^ 27 +
      S₁ ^ 7 * (k * n + n ^ 2) * H ^ 27 =
      S₁ ^ 7 * (4 * 10 ^ 18 + 1) * (k * n + n ^ 2) * H ^ 27 := by ring
  rw [solveProgramScaled, RandAlg.map_maxOps]
  exact ((add_le_add hbs_main hn_le).trans_eq hsum).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (by norm_num : 4 * 10 ^ 18 + 1 ≤ 10 ^ 19))))

/-- Worst-case operation count of `solveProgram` (**Proposition 2.4, `prop:solve-program`**):
for $m \le n^2$ and $n \ge 100$, `maxOps` is $\tilde{O}_C(kn + n^2)$. -/
theorem solveProgram_maxOps_le {m n : ℕ} (hm : m ≤ n ^ 2) (hn : 100 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (C : ℝ) (v : Fin n → ℝ)
    {k : ℕ} (hk : ∀ j : Fin n, colNnz A j ≤ k) :
    (solveProgram hn A C v k).maxOps ≤
      (max 1 (Nat.ceil C⁻¹)) ^ 7 * 10 ^ 19 * (k * n + n ^ 2) * (Nat.log2 (n + 2) + 2) ^ 27 := by
  have h := solveProgramScaled_maxOps_le (max 1 (Nat.ceil C⁻¹)) hm hn A C v hk
  rwa [max_eq_right (le_max_left 1 _)] at h

/-- Uniform worst-case operation count of `solveProgram` when $1 \le C$. -/
theorem solveProgram_maxOps_le_of_one_le {m n : ℕ} (hm : m ≤ n ^ 2) (hn : 100 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) {C : ℝ} (hC : 1 ≤ C) (v : Fin n → ℝ)
    {k : ℕ} (hk : ∀ j : Fin n, colNnz A j ≤ k) :
    (solveProgram hn A C v k).maxOps ≤
      10 ^ 19 * (k * n + n ^ 2) * (Nat.log2 (n + 2) + 2) ^ 27 := by
  have hceil : Nat.ceil C⁻¹ ≤ 1 :=
    Nat.ceil_le.mpr (by rw [Nat.cast_one]; exact inv_le_one_of_one_le₀ hC)
  have hmax : max 1 (Nat.ceil C⁻¹) = 1 := max_eq_left hceil
  have h := solveProgram_maxOps_le hm hn A C v hk
  rwa [hmax, one_pow, one_mul] at h

/-- **Proposition 2.4 (`prop:solve-program`)**: For $0 < C \le \sqrt{\log n}/3$, $n \ge 100$,
$m \le n^2$, $\|A\|_{1 \to \infty} \le 1$, and $\|v\|_2 \le 2\sqrt{n}$, `solveProgram` outputs
$z \in \Gamma_{A,C}$ satisfying $\langle v, z \rangle / \sqrt{n} \ge \mathrm{lpMax}\,A\,C\,v /
\sqrt{n} - \sqrt{n}/(\log n)^2$ with probability at least $99/100$. -/
theorem solveProgram_prob_spec {m n : ℕ} (hm : m ≤ n ^ 2) (hn : 100 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : maxEntryNorm A ≤ 1)
    {C : ℝ} (hC0 : 0 < C) (hC2 : C ≤ √(Real.log (n : ℝ)) / 3)
    {v : Fin n → ℝ} (hv : vecL2Norm v ≤ 2 * √(n : ℝ)) (k : ℕ) :
    (99 / 100 : ℝ) ≤ (solveProgram hn A C v k).prob fun z ↦
      z ∈ Discrepancy.spencerBody A C ∧
        lpMax A C v / √(n : ℝ) - √(n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ dotProd v z / √(n : ℝ) := by
  let S : ℕ := max 1 (Nat.ceil C⁻¹)
  have hS_pos : (0 : ℝ) < (S : ℝ) := by dsimp [S]; positivity
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast le_max_left 1 (Nat.ceil C⁻¹)
  have hS_max : max (1 : ℝ) (S : ℝ) = (S : ℝ) := max_eq_right hS1
  have hinvS_le_C : 1 / (S : ℝ) ≤ C := by
    have hceil : C⁻¹ ≤ (S : ℝ) := (Nat.le_ceil C⁻¹).trans (by exact_mod_cast le_max_right 1 _)
    rw [one_div, inv_le_comm₀ hS_pos hC0]; exact hceil
  have hlog := four_lt_log_of_hundred_le hn
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  let α : ℝ := 1 / (3 * (Real.log (n : ℝ)) ^ 2)
  have hα_pos : 0 < α := by positivity
  have hα_lt1 : α < 1 := by
    dsimp [α]; rw [div_lt_one (by positivity)]; nlinarith [sq_nonneg (Real.log (n : ℝ))]
  have hwit0 : MwuWitnessScaled S A C v 0 (0 : Fin n → ℝ) := by
    refine ⟨fun _ ↦ by simp, fun i ↦ ?_, ?_⟩
    · rw [matVec_zero_vec, Pi.zero_apply, abs_zero]
      exact add_nonneg (Discrepancy.spencerThreshold_nonneg m n hC0.le) (by positivity)
    · simp only [dotProd_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_div,
        zero_sub]; exact neg_nonpos.mpr (by positivity)
  have hbs := binarySearchLoopScaled_prob_spec S hm hn A hA hC0.le hC2 hv k (bsSteps n)
    ⟨0, 2 * √(n : ℝ), 0⟩ le_rfl (by positivity) le_rfl hwit0
    (lpMax_div_sqrt_le_two_sqrt A hC0.le hv)
  have hunion : (bsSteps n : ℝ) * ((mwuStepsScaled S n : ℝ) *
      (1 / (n : ℝ)) ^ (mwuBoostTrialsScaled S n + 1)) ≤ 1 / 100 := by
    have hnat : (100 : ℝ) * ((bsSteps n : ℝ) * (mwuStepsScaled S n : ℝ)) ≤
        (n : ℝ) ^ (mwuBoostTrialsScaled S n + 1) := by
      exact_mod_cast mwu_boost_union_le_scaled S hn
    have hn_pow_pos : (0 : ℝ) < (n : ℝ) ^ (mwuBoostTrialsScaled S n + 1) := by positivity
    rw [← mul_assoc, one_div, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ hn_pow_pos (by norm_num)]
    linarith
  change (99 / 100 : ℝ) ≤ (solveProgramScaled S hn A C v k).prob _
  rw [solveProgramScaled, RandAlg.prob_map]
  refine (by linarith : (99 / 100 : ℝ) ≤ _).trans
    (hbs.trans (RandAlg.prob_mono _ fun st ⟨hlo_hi, hhi_ub, hgap, hwit, hlp⟩ ↦ ?_))
  rcases hwit with ⟨hx_box, hx_mat, hx_dot⟩
  rw [hS_max] at hx_mat hx_dot
  have hgap_le : st.hi - st.lo ≤ √(n : ℝ) / (Real.log (n : ℝ)) ^ 4 := by
    rw [hgap, sub_zero]; exact binarySearch_gap_le hn
  refine ⟨?_, ?_⟩
  · rw [Discrepancy.mem_spencerBody_iff]; refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by linarith)]
      exact (mul_le_mul (by linarith) (hx_box j) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    · have hmv : ∑ j : Fin n, A i j * ((1 - α) • st.xLo) j = (1 - α) * matVec A st.xLo i := by
        rw [← matVec_apply, matVec_smul, Pi.smul_apply, smul_eq_mul]
      rw [hmv, abs_mul, abs_of_nonneg (by linarith)]
      have hlog_rad : (9 / 16 : ℝ) < Real.log ((m : ℝ) / (n : ℝ) + 2) :=
        log_two_gt_nine_sixteenths.trans_le (Real.log_le_log zero_lt_two
          (by linarith [show (0 : ℝ) ≤ (m : ℝ) / (n : ℝ) by positivity]))
      have hsq_rad : (3 / 4 : ℝ) < √(Real.log ((m : ℝ) / (n : ℝ) + 2)) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
      have hcmn_lb : (3 / 4 : ℝ) * √(n : ℝ) / (S : ℝ) ≤ Discrepancy.spencerThreshold m n C := by
        rw [Discrepancy.spencerThreshold_apply, Real.sqrt_mul (by positivity)]
        have h1 : (3 / 4 : ℝ) * √(n : ℝ) ≤
            √(n : ℝ) * √(Real.log ((m : ℝ) / (n : ℝ) + 2)) := by nlinarith
        have h2 : (3 / 4 : ℝ) * √(n : ℝ) / (S : ℝ) ≤
            (1 / (S : ℝ)) * (√(n : ℝ) * √(Real.log ((m : ℝ) / (n : ℝ) + 2))) := by
          rw [one_div, mul_comm (S : ℝ)⁻¹, ← div_eq_mul_inv]
          exact div_le_div_of_nonneg_right h1 hS_pos.le
        exact h2.trans (mul_le_mul_of_nonneg_right hinvS_le_C (by positivity))
      have h2 : √(n : ℝ) / ((S : ℝ) * (Real.log (n : ℝ)) ^ 3) ≤
          α * ((3 / 4 : ℝ) * √(n : ℝ) / (S : ℝ)) := by
        dsimp [α]
        rw [show (1 / (3 * (Real.log (n : ℝ)) ^ 2)) * ((3 / 4 : ℝ) * √(n : ℝ) / (S : ℝ)) =
            √(n : ℝ) / (4 * (S : ℝ) * (Real.log (n : ℝ)) ^ 2) by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hpow3 : 4 * (S : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (S : ℝ) * (Real.log (n : ℝ)) ^ 3 := by
          nlinarith [mul_nonneg hS_pos.le (sq_nonneg (Real.log (n : ℝ)))]
        exact (mul_le_mul_of_nonneg_left hpow3 hsq_pos.le).trans_eq (by ring)
      have hα_cmn : √(n : ℝ) / ((S : ℝ) * (Real.log (n : ℝ)) ^ 3) ≤
          α * Discrepancy.spencerThreshold m n C :=
        h2.trans (mul_le_mul_of_nonneg_left hcmn_lb hα_pos.le)
      have h1m : (1 - α) * (√(n : ℝ) / ((S : ℝ) * (Real.log (n : ℝ)) ^ 3)) ≤
          √(n : ℝ) / ((S : ℝ) * (Real.log (n : ℝ)) ^ 3) :=
        mul_le_of_le_one_left (by positivity) (by linarith)
      have hmul := (mul_le_mul_of_nonneg_left (hx_mat i) (show 0 ≤ 1 - α by linarith)).trans_eq
        (by ring : (1 - α) * (Discrepancy.spencerThreshold m n C +
            √(n : ℝ) / ((S : ℝ) * (Real.log (n : ℝ)) ^ 3)) =
          Discrepancy.spencerThreshold m n C +
            (1 - α) * (√(n : ℝ) / ((S : ℝ) * (Real.log (n : ℝ)) ^ 3)) -
            α * Discrepancy.spencerThreshold m n C)
      linarith
  · have hdot_smul : dotProd v ((1 - α) • st.xLo) / √(n : ℝ) =
        (1 - α) * (dotProd v st.xLo / √(n : ℝ)) := by rw [dotProd_smul_right]; ring
    have h1 := mul_le_mul_of_nonneg_left hx_dot (show 0 ≤ 1 - α by linarith)
    rw [show (1 - α) * (st.lo - √(n : ℝ) / ((S : ℝ) * (Real.log (n : ℝ)) ^ 3)) =
        st.lo - α * st.lo - (1 - α) * (√(n : ℝ) / ((S : ℝ) * (Real.log (n : ℝ)) ^ 3)) by ring]
      at h1
    have hα_lo : α * st.lo ≤ (2 / 3 : ℝ) * √(n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
      dsimp [α]
      exact (mul_le_mul_of_nonneg_left (hlo_hi.trans hhi_ub) (by positivity)).trans_eq (by ring)
    have hlog2 : (16 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
    have h4_le : √(n : ℝ) / (Real.log (n : ℝ)) ^ 4 ≤
        (1 / 16 : ℝ) * √(n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
      rw [show (1 / 16 : ℝ) * √(n : ℝ) / (Real.log (n : ℝ)) ^ 2 =
          √(n : ℝ) / (16 * (Real.log (n : ℝ)) ^ 2) by ring]
      exact div_le_div_of_nonneg_left hsq_pos.le (by positivity) (by nlinarith)
    have hS3_le : √(n : ℝ) / ((S : ℝ) * (Real.log (n : ℝ)) ^ 3) ≤
        √(n : ℝ) / (Real.log (n : ℝ)) ^ 3 :=
      div_le_div_of_nonneg_left hsq_pos.le (by positivity)
        (le_mul_of_one_le_left (by positivity) hS1)
    have h3_le : √(n : ℝ) / (Real.log (n : ℝ)) ^ 3 ≤
        (1 / 4 : ℝ) * √(n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
      rw [show (1 / 4 : ℝ) * √(n : ℝ) / (Real.log (n : ℝ)) ^ 2 =
          √(n : ℝ) / (4 * (Real.log (n : ℝ)) ^ 2) by ring]
      exact div_le_div_of_nonneg_left hsq_pos.le (by positivity) (by nlinarith)
    have h1m_le : (1 - α) * (√(n : ℝ) / ((S : ℝ) * (Real.log (n : ℝ)) ^ 3)) ≤
        √(n : ℝ) / ((S : ℝ) * (Real.log (n : ℝ)) ^ 3) :=
      mul_le_of_le_one_left (by positivity) (by linarith)
    have hsum_coeff : (2 / 3 : ℝ) * √(n : ℝ) / (Real.log (n : ℝ)) ^ 2 +
        (1 / 16 : ℝ) * √(n : ℝ) / (Real.log (n : ℝ)) ^ 2 +
        (1 / 4 : ℝ) * √(n : ℝ) / (Real.log (n : ℝ)) ^ 2 =
        (47 / 48 : ℝ) * (√(n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by ring
    have h47 : (47 / 48 : ℝ) * (√(n : ℝ) / (Real.log (n : ℝ)) ^ 2) ≤
        √(n : ℝ) / (Real.log (n : ℝ)) ^ 2 := mul_le_of_le_one_left (by positivity) (by norm_num)
    rw [hdot_smul]; linarith

/-- Combined worst-case operation count and high-probability guarantee for `solveProgram`
(**Proposition 2.4, `prop:solve-program`**): for any $C > 0$, there exists $K_{\mathrm{solve}}(C)
> 0$ such that for all $n \ge 100$ with $C \le \sqrt{\log n}/3$, $m \le n^2$,
$\|A\|_{1 \to \infty} \le 1$, column sparsity $\le k$, and $\|v\|_2 \le 2\sqrt{n}$, `solveProgram`
runs in $\le K_{\mathrm{solve}}(C)(kn + n^2)(\lfloor \log_2(n+2)\rfloor + 2)^{27}$ operations and
succeeds with probability at least $99/100$. -/
theorem solveProgram_spec {C : ℝ} (hC0 : 0 < C) :
    ∃ K_solve : ℕ, 0 < K_solve ∧
      ∀ {m n : ℕ}, m ≤ n ^ 2 → ∀ (hn : 100 ≤ n)
        {A : Matrix (Fin m) (Fin n) ℝ}, maxEntryNorm A ≤ 1 →
        ∀ {k : ℕ}, (∀ j : Fin n, colNnz A j ≤ k) →
        C ≤ √(Real.log (n : ℝ)) / 3 →
        ∀ {v : Fin n → ℝ}, vecL2Norm v ≤ 2 * √(n : ℝ) →
        (solveProgram hn A C v k).maxOps ≤
            K_solve * (k * n + n ^ 2) * (Nat.log2 (n + 2) + 2) ^ 27 ∧
          (99 / 100 : ℝ) ≤
            (solveProgram hn A C v k).prob fun z ↦
              z ∈ Discrepancy.spencerBody A C ∧
                lpMax A C v / √(n : ℝ) - √(n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤
                  dotProd v z / √(n : ℝ) := by
  refine ⟨(max 1 (Nat.ceil C⁻¹)) ^ 7 * 10 ^ 19,
    Nat.mul_pos (Nat.pow_pos (le_max_left 1 _)) (by norm_num),
    fun {m n} hm hn {A} hA {k} hk hC2 {v} hv ↦
      ⟨solveProgram_maxOps_le hm hn _ C _ hk, solveProgram_prob_spec hm hn hA hC0 hC2 hv _⟩⟩

end SolveProgram

/-! ### Section 3: Non-Vacuity Witness -/

section NonVacuity

/-- Concrete non-vacuity witness establishing joint satisfiability of all hypotheses of
`solveProgram_spec` for $n = 10000$, $m = 10000$, $C = 1$, $k = 1$, $A = I_{10000}$, and
$v = \mathbf{1}$. -/
theorem solveProgram_nonvacuity_witness :
    let n : ℕ := 10000; let m : ℕ := 10000; let C : ℝ := 1
    let A : Matrix (Fin m) (Fin n) ℝ := 1; let v : Fin n → ℝ := fun _ ↦ 1; let k : ℕ := 1
    m ≤ n ^ 2 ∧ 100 ≤ n ∧ maxEntryNorm A ≤ 1 ∧ (∀ j : Fin n, colNnz A j ≤ k) ∧
      0 < C ∧ C ≤ √(Real.log (n : ℝ)) / 3 ∧ vecL2Norm v ≤ 2 * √(n : ℝ) := by
  intro n m C A v k
  have hexp9 : Real.exp 9 < (n : ℝ) := by
    calc Real.exp 9 = (Real.exp 1) ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
      _ < (2.7182818286 : ℝ) ^ 9 :=
          pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos _).le (by norm_num)
      _ < 10000 := by norm_num
  have hlog9 : (9 : ℝ) ≤ Real.log (n : ℝ) :=
    ((Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < n)).mpr hexp9).le
  have hsq9 : (3 : ℝ) ≤ √(Real.log (n : ℝ)) :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
  have hC2 : C ≤ √(Real.log (n : ℝ)) / 3 := (le_div_iff₀ (by norm_num)).mpr (by linarith)
  have hA : maxEntryNorm A ≤ 1 := (maxEntryNorm_le_iff A zero_le_one).mpr fun i j ↦ by
    dsimp [A]; rw [Matrix.one_apply]; split_ifs <;> norm_num
  have hk : ∀ j : Fin n, colNnz A j ≤ k := fun j ↦ by
    rw [colNnz_apply]
    refine (Finset.card_le_card fun i hi ↦ ?_).trans_eq (Finset.card_singleton j)
    rw [Finset.mem_filter] at hi; rw [Finset.mem_singleton]
    by_contra hne; exact hi.2 (by dsimp [A]; rw [Matrix.one_apply_ne hne])
  have hv : vecL2Norm v ≤ 2 * √(n : ℝ) := by
    have hsq : vecL2Norm v = √(n : ℝ) := by rw [vecL2Norm_apply, vecL2NormSq_apply]; simp [v, n]
    rw [hsq]; linarith [Real.sqrt_nonneg (n : ℝ)]
  exact ⟨by norm_num [m, n], by norm_num [n], hA, hk, zero_lt_one, hC2, hv⟩

end NonVacuity

attribute [nolint defsWithUnderscore] mwuStepsScaled mwuSteps mwuEtaScaled mwuEta
attribute [nolint defsWithUnderscore] mwuBoostTrialsScaled mwuBoostTrials mwuLoop bsSteps
attribute [nolint defsWithUnderscore] solveProgram

end Papers.arxiv_2206_04549
