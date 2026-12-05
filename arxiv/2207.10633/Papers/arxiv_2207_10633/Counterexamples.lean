module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Higuchi, Mohamed Sabri, Etsuo
   Segawa, "Toward fixed point and pulsation quantum search on graphs driven by quantum walks
   with in- and out-flows: a trial to the complete graph", arXiv:2207.10633 (v1),
   https://arxiv.org/abs/2207.10633. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2207_10633.Pulsation
public import Mathlib.Algebra.Ring.Parity

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Order.Filter.Tendsto
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Counterexamples for Statement and Display Discrepancies

Formalizes genuine-carrier witnesses for the statement and display discrepancies in
Higuchi–Sabri–Segawa (`arXiv:2207.10633v1`), accompanying the repaired results proved across
`Reduction.lean`, `KatoPerturbation.lean`, `SpectralRoots.lean`, `Pulsation.lean`, and
`MainResults.lean`:

1. **Finding-weight summation index (`main01.tex:151`, $A_0$ vs. $A$)**:
   Summing the unnormalized finding weight over $A_0 = \{a \in A : t(a), o(a) \neq u_*\}$
   (`unnormProbA0`) instead of all internal darts $A$ makes the numerator at the marked vertex
   identically zero (`unnormProbA0_marked_eq_zero`), while along the infinite dyadic family
   $N = 2^{k+2}$ the total weight $\sum_{v \in V(K_N)} \tilde{\nu}_t^{(A_0)}(v)$ is strictly
   positive at every step $t \ge 1$ (`unnormProbA0_pos_denom_and_zero_limit`), so the normalized
   ratio is well-defined without division-by-zero totalization yet equals $0$ for all $t \ge 1$
   and converges to $0 \neq 1/2$.
2. **Missing normalization denominator (`main01.tex:259, 381`)**:
   At `N = 4, t = 1`, `findingProb 4 uStar 1 uStar = 1 / 4 ≠ 3 / 4 = alphaVec 4 1 0 ^ 2`;
   similarly `(alphaInf N 0)^2 = N - 1 ≠ 1 / 2` and `(eps N * alphaInf N 0)^2 = 2 - 2 / N ≠ 1 / 2`
   for all `2 ≤ N` (`norm_denominator_discrepancies`).
3. **Odd-step parity oscillation near $t \sim \pi\sqrt{N/2}$ (`main01.tex:197, 200`)**:
   At $N = 10$ and odd step $t = 7$ (nearest integer to $\pi\sqrt{10/2} \approx 7.0248$), exact
   evaluation gives $\nu_7(u_*) < 1/2$ (`findingProb_ten_seven_lt_half`).
4. **Step 2 displayed matrices, eigenvectors, and traces (`main01.tex:267,303,326,327,332,339`)**:
   `TMat 0 2 2 = 1 ≠ 2`, `printedPMinusOne` is not idempotent, `tr(TTildeOneC * POnePlus) = i`
   (`step2_displayed_discrepancies`), and `step2_reduction_discrepancies` witnesses the sign flip
   `-TTildeOneC`, `printedTTildeTwoC` (`P_1 T^(1) P_1` leading term), and `2 • POnePlus ≠ P_1`.
5. **Step 3 and Step 4 Theorem 1 & 3 displays (`main01.tex:349,359,371,376,379,439,453,456`)**:
   `step3_4_displayed_discrepancies` and `step4_thm3_displayed_discrepancies` witness
   `-P_1 + P_{1,+} + P_{1,-} = 0 ≠ T(0)`, the sign reversal of `Re((1 - λ_{1,+}(ε))⁻¹)`, the
   purely imaginary Step 4 Theorem 1 vector, and `printedStep4AlphaVec` / `:439` / `:456`.

## Main declarations

- `Papers.arxiv_2207_10633.unnormProbA0_marked_eq_zero`, `sum_unnormProbA0_eq`,
  `abcSeq_pow_two_odd_num`, `unnormProbA0_pos_denom_and_zero_limit`: $A_0$ vs. $A$ witnesses.
- `Papers.arxiv_2207_10633.norm_denominator_discrepancies`: missing `‖α_t‖^2` witnesses.
- `Papers.arxiv_2207_10633.findingProb_ten_seven_lt_half`: $\nu_7(u_*) < 1/2$ on $K_{10}$.
- `Papers.arxiv_2207_10633.printedPMinusOne`, `step2_displayed_discrepancies`,
  `printedTTildeTwoC`, `step2_reduction_discrepancies`: Step 2 matrix/eigenvector witnesses.
- `Papers.arxiv_2207_10633.step3_4_displayed_discrepancies`,
  `Papers.arxiv_2207_10633.printedStep4AlphaVec`,
  `Papers.arxiv_2207_10633.step4_thm3_displayed_discrepancies`: Step 3–4 witnesses.

## Source correspondence

- `main01.tex:151` vs. `main01.tex:166-169`, `main01.tex:259`: `unnormProbA0_*`.
- `main01.tex:259, 381`: `norm_denominator_discrepancies`.
- `main01.tex:197-200`: `findingProb_ten_seven_lt_half`.
- `main01.tex:267,303,326,327,332,334,339`: `step2_displayed_discrepancies`,
  `step2_reduction_discrepancies`.
- `main01.tex:349,359-360,371,376-379,439,453,456`: `step3_4_displayed_discrepancies`,
  `step4_thm3_displayed_discrepancies`.
-/

namespace Papers.arxiv_2207_10633

public section

open scoped Matrix

@[elab_as_elim]
private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) :
    P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-! ### 1. Summation Over $A_0$ Versus $A$ in the Unnormalized Finding Weight -/

/-- At the marked vertex `uStar`, the restricted sum `unnormProbA0 N uStar t uStar` over internal
darts avoiding `uStar` at both endpoints vanishes identically for all `N` and `t`. -/
theorem unnormProbA0_marked_eq_zero (N : ℕ) (uStar : Fin N) (t : ℕ) :
    unnormProbA0 N uStar t uStar = 0 := by
  rw [unnormProbA0_def]
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  rw [Finset.mem_filter, mem_internalIncomingFinset] at ha
  exact absurd ha.1.2 ha.2.2

private lemma card_internal_filter_snd_eq {N : ℕ} (uStar : Fin N) :
    ((internalDartsFinset N).filter (fun a ↦ a.snd.1 = uStar)).card = N - 1 := by
  have heq : (internalDartsFinset N).filter (fun a ↦ a.snd.1 = uStar) =
      internalIncomingFinset N uStar := by
    ext a
    rw [Finset.mem_filter, mem_internalDartsFinset, mem_internalIncomingFinset]
  rw [heq, card_internalIncomingFinset]

private lemma card_internal_filter_fst_eq {N : ℕ} (uStar : Fin N) :
    ((internalDartsFinset N).filter (fun a ↦ a.fst.1 = uStar)).card = N - 1 := by
  have heq : (internalDartsFinset N).filter (fun a ↦ a.fst.1 = uStar) =
      (internalIncomingFinset N uStar).map
        ⟨SimpleGraph.Dart.symm, fun _ _ h ↦ SimpleGraph.Dart.symm_involutive.injective h⟩ := by
    ext a
    simp only [Finset.mem_filter, mem_internalDartsFinset, Finset.mem_map]
    constructor
    · rintro ⟨ha, hfst⟩
      rw [isInternalDart_iff] at ha
      refine ⟨a.symm, ?_, SimpleGraph.Dart.symm_symm a⟩
      rw [mem_internalIncomingFinset, isInternalDart_iff]
      exact ⟨⟨ha.2, ha.1⟩, hfst⟩
    · rintro ⟨b, hb, rfl⟩
      rw [mem_internalIncomingFinset, isInternalDart_iff] at hb
      rw [isInternalDart_iff]
      exact ⟨⟨hb.1.2, hb.1.1⟩, hb.2⟩
  rw [heq, Finset.card_map, card_internalIncomingFinset]

private lemma card_internal_filter_neither_eq {N : ℕ} (hN : 2 ≤ N) (uStar : Fin N) :
    ((internalDartsFinset N).filter (fun a ↦ a.fst.1 ≠ uStar ∧ a.snd.1 ≠ uStar)).card =
      (N - 1) * (N - 2) := by
  have h1 := Finset.card_filter_add_card_filter_not (s := internalDartsFinset N)
    (fun a : (hedgehogGraph N).Dart ↦ a.snd.1 = uStar)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := (internalDartsFinset N).filter (fun a ↦ ¬a.snd.1 = uStar))
    (fun a : (hedgehogGraph N).Dart ↦ a.fst.1 = uStar)
  have hf1 : ((internalDartsFinset N).filter (fun a ↦ ¬a.snd.1 = uStar)).filter
      (fun a ↦ a.fst.1 = uStar) =
      (internalDartsFinset N).filter (fun a ↦ a.fst.1 = uStar) := by
    ext a
    simp only [Finset.mem_filter, mem_internalDartsFinset]
    refine ⟨fun ⟨⟨ha, _⟩, hfst⟩ ↦ ⟨ha, hfst⟩, fun ⟨ha, hfst⟩ ↦ ⟨⟨ha, fun hsnd ↦ ?_⟩, hfst⟩⟩
    rw [isInternalDart_iff] at ha
    exact a.fst_ne_snd (Prod.ext (hfst.trans hsnd.symm) (ha.1.trans ha.2.symm))
  have hf2 : ((internalDartsFinset N).filter (fun a ↦ ¬a.snd.1 = uStar)).filter
      (fun a ↦ ¬a.fst.1 = uStar) =
      (internalDartsFinset N).filter (fun a ↦ a.fst.1 ≠ uStar ∧ a.snd.1 ≠ uStar) := by
    ext a
    simp only [Finset.mem_filter]
    tauto
  rw [hf1, hf2, card_internal_filter_fst_eq] at h2
  rw [card_internal_filter_snd_eq, card_internalDartsFinset] at h1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hmul : (m + 2) * (m + 2 - 1) =
      (m + 2 - 1) * (m + 2 - 2) + (m + 2 - 1) + (m + 2 - 1) := by
    have hs1 : m + 2 - 1 = m + 1 := by omega
    have hs2 : m + 2 - 2 = m := by omega
    rw [hs1, hs2]
    ring
  omega

/-- For `2 ≤ N`, summing `unnormProbA0 N uStar t v` over all vertices `v : Fin N` yields
`(N - 1) * (N - 2) * (abcSeq N t 2) ^ 2`. -/
theorem sum_unnormProbA0_eq {N : ℕ} (hN : 2 ≤ N) (uStar : Fin N) (t : ℕ) :
    (∑ v : Fin N, unnormProbA0 N uStar t v) =
      ((N : ℝ) - 1) * ((N : ℝ) - 2) * (abcSeq N t 2) ^ 2 := by
  simp_rw [unnormProbA0_def]
  rw [← Finset.sum_biUnion]
  · have hbi : Finset.univ.biUnion
        (fun v : Fin N ↦ (internalIncomingFinset N v).filter
          (fun a ↦ a.fst.1 ≠ uStar ∧ a.snd.1 ≠ uStar)) =
        (internalDartsFinset N).filter (fun a ↦ a.fst.1 ≠ uStar ∧ a.snd.1 ≠ uStar) := by
      ext a
      simp [Finset.mem_biUnion, mem_internalIncomingFinset, mem_internalDartsFinset]
    rw [hbi]
    have hterm : ∀ a ∈ (internalDartsFinset N).filter
        (fun a ↦ a.fst.1 ≠ uStar ∧ a.snd.1 ≠ uStar),
        ‖walkState N uStar t a‖ ^ 2 = (abcSeq N t 2) ^ 2 := by
      intro a ha
      rw [Finset.mem_filter, mem_internalDartsFinset] at ha
      rw [walkState_internal hN uStar t ha.1]
      simp only [ha.2.2, ha.2.1, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      card_internal_filter_neither_eq hN uStar, Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub hN, Nat.cast_one, Nat.cast_ofNat]
  · intro u _ v _ huv
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [Finset.mem_filter, mem_internalIncomingFinset] at ha hb
    exact huv (ha.1.2.symm.trans hb.1.2)

/-- For every `k : ℕ` and every time step `1 ≤ t`, the reduced amplitudes of
`abcSeq (2 ^ (k + 2)) t` have odd integer numerators over `((2 : ℝ) ^ (k + 1)) ^ t`. -/
theorem abcSeq_pow_two_odd_num (k : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    ∃ A B C : ℤ, Odd A ∧ Odd B ∧ Odd C ∧
      abcSeq (2 ^ (k + 2)) t 0 = (A : ℝ) / ((2 : ℝ) ^ (k + 1)) ^ t ∧
      abcSeq (2 ^ (k + 2)) t 1 = (B : ℝ) / ((2 : ℝ) ^ (k + 1)) ^ t ∧
      abcSeq (2 ^ (k + 2)) t 2 = (C : ℝ) / ((2 : ℝ) ^ (k + 1)) ^ t := by
  set mr : ℝ := (2 : ℝ) ^ (k + 1)
  have hmr_pos : 0 < mr := by positivity
  have hmr_ne : mr ≠ 0 := hmr_pos.ne'
  have hN_cast : ((2 ^ (k + 2) : ℕ) : ℝ) = 2 * mr := by
    dsimp [mr]
    push_cast
    ring
  induction t, ht using Nat.le_induction with
  | base =>
    refine ⟨1, -1, 1, ⟨0, by ring⟩, ⟨-1, by ring⟩, ⟨0, by ring⟩, ?_, ?_, ?_⟩
    · rw [abcSeq_succ, abcSeq_zero, abcStep_zero, Pi.zero_apply, Pi.zero_apply, hN_cast]
      push_cast
      field_simp
      ring
    · rw [abcSeq_succ, abcSeq_zero, abcStep_one, Pi.zero_apply, hN_cast]
      push_cast
      field_simp
      ring
    · rw [abcSeq_succ, abcSeq_zero, abcStep_two, Pi.zero_apply, Pi.zero_apply, hN_cast]
      push_cast
      field_simp
      ring
  | succ t ht ih =>
    obtain ⟨A, B, C, ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, h0, h1, h2⟩ := ih
    set q : ℤ := 2 ^ k
    set m : ℤ := 2 ^ (k + 1)
    have hm_eq : m = 2 * q := by dsimp [m, q]; ring
    have hm_cast : (m : ℝ) = mr := by dsimp [m, mr]; push_cast; rfl
    set r : ℤ := q * m ^ (t - 1)
    have hmt : m ^ t = 2 * r := by
      dsimp [r]
      conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ', hm_eq]
      ring
    refine ⟨(1 - m) * B + (2 * m - 2) * C + m ^ t,
      (1 - m) * A - m ^ t,
      B + (m - 2) * C + m ^ t,
      ⟨b - 2 * q * b - q + 4 * q * c + 2 * q - 2 * c - 1 + r, by
        rw [hmt, hm_eq, hb, hc]; ring⟩,
      ⟨a - 2 * q * a - q - r, by rw [hmt, hm_eq, ha]; ring⟩,
      ⟨b + 2 * q * c + q - 2 * c - 1 + r, by rw [hmt, hm_eq, hb, hc]; ring⟩,
      ?_, ?_, ?_⟩
    · rw [abcSeq_succ, abcStep_zero, h1, h2, hN_cast]
      push_cast
      rw [hm_cast]
      field_simp
      ring
    · rw [abcSeq_succ, abcStep_one, h0, hN_cast]
      push_cast
      rw [hm_cast]
      field_simp
      ring
    · rw [abcSeq_succ, abcStep_two, h1, h2, hN_cast]
      push_cast
      rw [hm_cast]
      field_simp
      ring

/-- Along the infinite family `N = 2 ^ (k + 2)` (`N ≥ 4`), the total restricted weight
`∑ v, unnormProbA0 (2 ^ (k + 2)) uStar t v` is strictly positive for every `1 ≤ t`, while the
normalized ratio at `uStar` is identically `0` and converges to `0` as `t → ∞`. -/
theorem unnormProbA0_pos_denom_and_zero_limit (k : ℕ) (uStar : Fin (2 ^ (k + 2))) :
    (∀ t : ℕ, 1 ≤ t → 0 < ∑ v : Fin (2 ^ (k + 2)), unnormProbA0 (2 ^ (k + 2)) uStar t v) ∧
    (∀ t : ℕ, 1 ≤ t →
      unnormProbA0 (2 ^ (k + 2)) uStar t uStar /
        (∑ v : Fin (2 ^ (k + 2)), unnormProbA0 (2 ^ (k + 2)) uStar t v) = 0) ∧
    Filter.Tendsto
      (fun t : ℕ ↦ unnormProbA0 (2 ^ (k + 2)) uStar t uStar /
        (∑ v : Fin (2 ^ (k + 2)), unnormProbA0 (2 ^ (k + 2)) uStar t v))
      Filter.atTop (nhds 0) := by
  refine ⟨fun t ht ↦ ?_, fun t _ ↦ ?_, ?_⟩
  · have hN4 : 4 ≤ 2 ^ (k + 2) := by
      have hk : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      have heq : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
      omega
    have hN4_real : (4 : ℝ) ≤ ((2 ^ (k + 2) : ℕ) : ℝ) := by exact_mod_cast hN4
    rw [sum_unnormProbA0_eq (by omega) uStar t]
    obtain ⟨_, _, C, _, _, ⟨c, hc⟩, _, _, h2⟩ := abcSeq_pow_two_odd_num k ht
    have hC_ne : (C : ℝ) ≠ 0 := by
      exact_mod_cast (by omega : C ≠ 0)
    have hc_ne : abcSeq (2 ^ (k + 2)) t 2 ≠ 0 := by
      rw [h2]
      exact div_ne_zero hC_ne (by positivity)
    have hsq_pos : 0 < (abcSeq (2 ^ (k + 2)) t 2) ^ 2 := sq_pos_of_ne_zero hc_ne
    have h1_pos : (0 : ℝ) < ((2 ^ (k + 2) : ℕ) : ℝ) - 1 := by linarith
    have h2_pos : (0 : ℝ) < ((2 ^ (k + 2) : ℕ) : ℝ) - 2 := by linarith
    positivity
  · rw [unnormProbA0_marked_eq_zero, zero_div]
  · have hzero : (fun t : ℕ ↦ unnormProbA0 (2 ^ (k + 2)) uStar t uStar /
        (∑ v : Fin (2 ^ (k + 2)), unnormProbA0 (2 ^ (k + 2)) uStar t v)) = fun _ ↦ 0 := by
      ext t
      rw [unnormProbA0_marked_eq_zero, zero_div]
    rw [hzero]
    exact tendsto_const_nhds

/-! ### 2. Odd-Step Evaluation on $K_{10}$ at $t = 7 \approx \pi\sqrt{10/2}$ -/

private lemma abcSeq_ten_seven :
    abcSeq 10 7 0 = 100069 / 78125 ∧
      abcSeq 10 7 1 = -103629 / 78125 ∧
      abcSeq 10 7 2 = -1931 / 78125 := by
  simp only [abcSeq_succ, abcSeq_zero, abcStep_zero, abcStep_one, abcStep_two, Pi.zero_apply]
  norm_num

/-- On the complete graph of order `N = 10` at odd step `t = 7` (nearest integer to
`π * √(10 / 2) ≈ 7.0248`), the marked-vertex finding probability satisfies
`findingProb 10 uStar 7 uStar < 1 / 2`. -/
theorem findingProb_ten_seven_lt_half (uStar : Fin 10) :
    findingProb 10 uStar 7 uStar < 1 / 2 := by
  obtain ⟨h0, h1, h2⟩ := abcSeq_ten_seven
  rw [findingProb_marked_eq (by omega) uStar 7, normSqVec_def,
    alphaVec_zero, alphaVec_one, alphaVec_two, h0, h1, h2]
  push_cast
  have hs9 : Real.sqrt ((10 : ℝ) - 1) ^ 2 = 9 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hs72 : Real.sqrt (((10 : ℝ) - 1) * ((10 : ℝ) - 2)) ^ 2 = 72 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  rw [mul_pow, mul_pow, mul_pow, hs9, hs72]
  norm_num

/-! ### 3. Displayed Perturbation Matrices and First-Order Trace Identities -/

/-- Candidate $3 \times 3$ matrix with `(1, 1)` entry `1 / 3` instead of `1 / 2`, whose failure
of idempotence distinguishes it from the orthogonal eigenprojection `PMinusOne`. -/
noncomputable def printedPMinusOne : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 2, 1 / 2, 0; 1 / 2, 1 / 3, 0; 0, 0, 0]

theorem printedPMinusOne_def :
    printedPMinusOne = !![1 / 2, 1 / 2, 0; 1 / 2, 1 / 3, 0; 0, 0, 0] := by
  rfl

/-- Algebraic verification that `TMat 0 2 2 = 1 ≠ 2`, `printedPMinusOne` is not idempotent, and
`Matrix.trace (TTildeOneC * POnePlus) = Complex.I ≠ -5 / 4`. -/
theorem step2_displayed_discrepancies :
    TMat 0 2 2 = 1 ∧ TMat 0 2 2 ≠ 2 ∧
      printedPMinusOne * printedPMinusOne ≠ printedPMinusOne ∧
      Matrix.trace (TTildeOneC * POnePlus) = Complex.I ∧
      Matrix.trace (TTildeOneC * POnePlus) ≠ (-5 / 4 : ℂ) := by
  have hT22 : TMat 0 2 2 = 1 := by simp [TMat_22]
  have hP : printedPMinusOne * printedPMinusOne ≠ printedPMinusOne := by
    intro h
    have h11 := congrFun (congrFun h 1) 1
    simp only [printedPMinusOne_def, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one] at h11
    norm_num at h11
  have htr : Matrix.trace (TTildeOneC * POnePlus) = Complex.I := by
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    rw [TTildeOneC_eq, POnePlus_eq]
    simp only [Matrix.trace, one_div, Complex.ofReal_inv, Matrix.smul_of, Matrix.smul_cons,
      smul_eq_mul, mul_zero, mul_one, Matrix.smul_empty, mul_neg, Matrix.cons_mul,
      Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.vecMul_cons, Matrix.head_cons, zero_smul,
      Matrix.tail_cons, Matrix.empty_vecMul, add_zero, zero_add, neg_smul, Matrix.neg_cons,
      neg_neg, Matrix.neg_empty, Matrix.add_cons, Matrix.empty_add_empty, Matrix.empty_mul,
      Equiv.symm_apply_apply, Matrix.diag_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hne]
    ring
  have htr_ne : Matrix.trace (TTildeOneC * POnePlus) ≠ (-5 / 4 : ℂ) := by
    rw [htr]
    intro h
    have him := congrArg Complex.im h
    norm_num at him
  exact ⟨hT22, by linarith, hP, htr, htr_ne⟩

/-! ### 4. Missing Normalization Denominator Witnesses (`main01.tex:259, 381`) -/

/-- Step 1 (`main01.tex:259`) and Step 4 (`main01.tex:381`) omit dividing by `‖α_t‖^2` when
writing the finding probability in terms of `α_t(0)` (`(1)` in 1-based indexing):
- At `N = 4, t = 1`, `findingProb 4 uStar 1 uStar = 1 / 4 ≠ 3 / 4 = alphaVec 4 1 0 ^ 2`.
- For every `2 ≤ N`, `limitDist N uStar uStar = 1 / 2`, whereas
  `alphaInf N 0 ^ 2 = N - 1 ≠ 1 / 2` and `(eps N * alphaInf N 0) ^ 2 = 2 - 2 / N ≠ 1 / 2`
  (converging to `(√2)^2 = 2 ≠ 1 / 2`). -/
theorem norm_denominator_discrepancies :
    (∀ uStar : Fin 4,
      findingProb 4 uStar 1 uStar = 1 / 4 ∧
        alphaVec 4 1 0 ^ 2 = 3 / 4 ∧
        findingProb 4 uStar 1 uStar ≠ alphaVec 4 1 0 ^ 2) ∧
    (∀ {N : ℕ}, 2 ≤ N → ∀ uStar : Fin N,
      limitDist N uStar uStar = 1 / 2 ∧
        alphaInf N 0 ^ 2 = (N : ℝ) - 1 ∧
        alphaInf N 0 ^ 2 ≠ 1 / 2 ∧
        (eps N * alphaInf N 0) ^ 2 = 2 - 2 / (N : ℝ) ∧
        (eps N * alphaInf N 0) ^ 2 ≠ 1 / 2) ∧
    (Real.sqrt 2 ^ 2 = 2 ∧ Real.sqrt 2 ^ 2 ≠ (1 / 2 : ℝ)) := by
  refine ⟨fun uStar ↦ ?_, fun {N} hN uStar ↦ ?_, ?_⟩
  · have h0 : abcSeq 4 1 0 = 1 / 2 := by
      simp [abcSeq_succ, abcSeq_zero, abcStep_zero]
      norm_num
    have h1 : abcSeq 4 1 1 = -1 / 2 := by
      simp [abcSeq_succ, abcSeq_zero, abcStep_one]
      norm_num
    have h2 : abcSeq 4 1 2 = 1 / 2 := by
      simp [abcSeq_succ, abcSeq_zero, abcStep_two]
      norm_num
    have hs3 : Real.sqrt ((4 : ℝ) - 1) ^ 2 = 3 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    have hs6 : Real.sqrt (((4 : ℝ) - 1) * ((4 : ℝ) - 2)) ^ 2 = 6 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    have ha0 : alphaVec 4 1 0 ^ 2 = 3 / 4 := by
      rw [alphaVec_zero, h0, mul_pow]
      push_cast
      rw [hs3]
      norm_num
    have ha1 : alphaVec 4 1 1 ^ 2 = 3 / 4 := by
      rw [alphaVec_one, h1, mul_pow]
      push_cast
      rw [hs3]
      norm_num
    have ha2 : alphaVec 4 1 2 ^ 2 = 3 / 2 := by
      rw [alphaVec_two, h2, mul_pow]
      push_cast
      rw [hs6]
      norm_num
    have hfp : findingProb 4 uStar 1 uStar = 1 / 4 := by
      rw [findingProb_marked_eq (by omega) uStar 1, normSqVec_def, ha0, ha1, ha2]
      norm_num
    exact ⟨hfp, ha0, by linarith⟩
  · have hNreal : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hNpos : (0 : ℝ) < N := by linarith
    have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by linarith
    have haInf : alphaInf N 0 ^ 2 = (N : ℝ) - 1 := by
      rw [alphaInf_zero, Real.sq_sqrt hN1]
    have haInf_ne : alphaInf N 0 ^ 2 ≠ 1 / 2 := by linarith
    have hepsInf : (eps N * alphaInf N 0) ^ 2 = 2 - 2 / (N : ℝ) := by
      rw [mul_pow, eps_sq (by omega), haInf]
      field_simp
    have h2N_ge : 1 ≤ 2 - 2 / (N : ℝ) := by
      have : 2 / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr hNreal
      linarith
    have hepsInf_ne : (eps N * alphaInf N 0) ^ 2 ≠ 1 / 2 := by linarith
    exact ⟨limitDist_eq_half hN uStar, haInf, haInf_ne, hepsInf, hepsInf_ne⟩
  · have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    exact ⟨hs, by linarith⟩

/-! ### 5. Additional Step 2, Step 3, and Step 4 Theorem 1–3 Display Witnesses -/

/-- Second-order reduction matrix printed in Step 2 (`main01.tex:327`), using $P_1 T^{(1)} P_1$
instead of $P_1 T^{(2)} P_1$ as its leading term. -/
noncomputable def printedTTildeTwoC : Matrix (Fin 3) (Fin 3) ℂ :=
  (POne * TOne * POne - POne * TOne * POne * TOne * SOne -
    POne * TOne * SOne * TOne * POne - SOne * TOne * POne * TOne * POne).map Complex.ofReal

theorem printedTTildeTwoC_def :
    printedTTildeTwoC =
      (POne * TOne * POne - POne * TOne * POne * TOne * SOne -
        POne * TOne * SOne * TOne * POne -
        SOne * TOne * POne * TOne * POne).map Complex.ofReal := by
  rfl

/-- Step 2 reduction witnesses (`main01.tex:326, 327, 332, 334`):
1. Printed `-TTildeOneC` (`main01.tex:326`) differs from `TTildeOneC` and satisfies
   `(-TTildeOneC) *ᵥ vOnePlus = (-Complex.I) • vOnePlus ≠ Complex.I • vOnePlus`.
2. Printed `printedTTildeTwoC` (`main01.tex:327`) differs from `TTildeTwoC` and has
   `(Matrix.trace (printedTTildeTwoC * POnePlus)).im = 1`, so its trace is not `-5 / 4`.
3. Setting both $\bs{v}_{1,\pm i}$ to `vOnePlus` (`main01.tex:332`) fails the `-i`-eigenvector
   relation and violates `P_1 = v_{1,+i} v_{1,+i}^* + v_{1,-i} v_{1,-i}^*` (`main01.tex:334`). -/
theorem step2_reduction_discrepancies :
    -TTildeOneC ≠ TTildeOneC ∧
      (-TTildeOneC) *ᵥ vOnePlus = (-Complex.I) • vOnePlus ∧
      (-TTildeOneC) *ᵥ vOnePlus ≠ Complex.I • vOnePlus ∧
      printedTTildeTwoC ≠ TTildeTwoC ∧
      (Matrix.trace (printedTTildeTwoC * POnePlus)).im = 1 ∧
      Matrix.trace (printedTTildeTwoC * POnePlus) ≠ (-5 / 4 : ℂ) ∧
      TTildeOneC *ᵥ vOnePlus ≠ (-Complex.I) • vOnePlus ∧
      (2 : ℂ) • POnePlus ≠ POne.map Complex.ofReal := by
  have hv_ne : (-Complex.I) • vOnePlus ≠ Complex.I • vOnePlus := by
    intro h
    have h2 := congrFun h 2
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, vOnePlus_def] at h2
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h2
    have him := congrArg Complex.im h2
    simp only [Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_div] at him
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hflip_action : (-TTildeOneC) *ᵥ vOnePlus = (-Complex.I) • vOnePlus := by
    rw [Matrix.neg_mulVec, TTildeOneC_mulVec_vOnePlus, neg_smul]
  have hflip_ne : -TTildeOneC ≠ TTildeOneC := by
    intro h
    have hact := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M *ᵥ vOnePlus) h
    rw [hflip_action, TTildeOneC_mulVec_vOnePlus] at hact
    exact hv_ne hact
  have hp2_eq : POne * TTwo * POne = !![-(1 / 2 : ℝ), 1 / 2, 0; 1 / 2, -(1 / 2), 0; 0, 0, -2] := by
    ext i j
    induction i using fin3_cases <;> induction j using fin3_cases <;>
      simp [POne_def, TTwo_def, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hdiff_mat :
      printedTTildeTwoC =
        TTildeTwoC + TTildeOneC - (POne * TTwo * POne).map Complex.ofReal := by
    rw [printedTTildeTwoC_def, TTildeTwoC_def, TTildeOneC_def]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, Complex.ofReal_sub]
    ring
  have htr_real :
      (Matrix.trace ((POne * TTwo * POne).map Complex.ofReal * POnePlus)).im = 0 := by
    rw [hp2_eq, POnePlus_eq]
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]
  have htr_p2 : (Matrix.trace (printedTTildeTwoC * POnePlus)).im = 1 := by
    rw [hdiff_mat, sub_mul, add_mul, Matrix.trace_sub, Matrix.trace_add,
      kato_eigOne_second_order.1, step2_displayed_discrepancies.2.2.2.1]
    simp only [Complex.sub_im, Complex.add_im, htr_real]
    norm_num
  have htr_p2_ne : Matrix.trace (printedTTildeTwoC * POnePlus) ≠ (-5 / 4 : ℂ) := by
    intro h
    have him := congrArg Complex.im h
    rw [htr_p2] at him
    norm_num at him
  have hp2_ne : printedTTildeTwoC ≠ TTildeTwoC := by
    intro h
    have htr := congrArg (fun M ↦ (Matrix.trace (M * POnePlus)).im) h
    rw [htr_p2, kato_eigOne_second_order.1] at htr
    norm_num at htr
  have hv_plus_ne_minus : TTildeOneC *ᵥ vOnePlus ≠ (-Complex.I) • vOnePlus := by
    rw [TTildeOneC_mulVec_vOnePlus]
    exact Ne.symm hv_ne
  have h2p_ne : (2 : ℂ) • POnePlus ≠ POne.map Complex.ofReal := by
    intro h
    have h02 := congrFun (congrFun h 0) 2
    rw [POnePlus_eq, POne_def] at h02
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Complex.ofReal_zero] at h02
    have him := congrArg Complex.im h02
    simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.neg_im,
      Complex.div_ofNat_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_im, mul_zero, add_zero, zero_mul, one_mul, zero_add] at him
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  exact ⟨hflip_ne, hflip_action, by rw [hflip_action]; exact hv_ne,
    hp2_ne, htr_p2, htr_p2_ne, hv_plus_ne_minus, h2p_ne⟩

/-- Step 3 (`main01.tex:349, 359-360`) and Step 4 Theorem 1 (`main01.tex:371, 376-379`)
display witnesses:
1. Using `P_1` for `P_{-1}` in `T(0)` (`main01.tex:349`) yields `0 ≠ TZero`.
2. For all `0 < ε` with `ε^2 ≤ 1 / 2`, `Re((1 - eigPlus ε)⁻¹) > 0`, whereas the printed phase
   factor `(I / ε) * exp((5/4) I ε)` (`main01.tex:359, 371, 376-377`) has strictly negative
   real part `< 0` (opposite sign to `(I / ε) * exp(-(5/4) I ε)`).
3. The vector `-(1 / √2) • [-I, I, 0]` printed at `main01.tex:379` is purely imaginary at
   coordinate `0` and differs from `-2 Im(P_{1,+} b_0) = [√2, -√2, 0]`. -/
theorem step3_4_displayed_discrepancies :
    -(POne.map Complex.ofReal) + POnePlus + POneMinus = 0 ∧
      -(POne.map Complex.ofReal) + POnePlus + POneMinus ≠ TZero.map Complex.ofReal ∧
    (∀ {ε : ℝ}, 0 < ε → ε ^ 2 ≤ 1 / 2 →
      0 < ((1 - eigPlus ε)⁻¹).re ∧
        ((Complex.I / (ε : ℂ)) * Complex.exp ((5 / 4 : ℂ) * Complex.I * (ε : ℂ))).re < 0 ∧
        0 < ((Complex.I / (ε : ℂ)) * Complex.exp (-(5 / 4 : ℂ) * Complex.I * (ε : ℂ))).re ∧
        (1 - eigPlus ε)⁻¹ ≠
          (Complex.I / (ε : ℂ)) * Complex.exp ((5 / 4 : ℂ) * Complex.I * (ε : ℂ))) ∧
    (((-(1 / Real.sqrt 2 : ℝ) : ℂ) • ![-(Complex.I : ℂ), Complex.I, 0]) 0 =
        Complex.I / (Real.sqrt 2 : ℂ) ∧
      (((-(1 / Real.sqrt 2 : ℝ) : ℂ) • ![-(Complex.I : ℂ), Complex.I, 0]) 0).im ≠ 0 ∧
      ((-(1 / Real.sqrt 2 : ℝ) : ℂ) • ![-(Complex.I : ℂ), Complex.I, 0]) ≠
        fun i ↦ ((-2 * ((POnePlus *ᵥ vecC (bVec 0)) i).im : ℝ) : ℂ)) := by
  have h349_eq : -(POne.map Complex.ofReal) + POnePlus + POneMinus = 0 := by
    rw [add_assoc, POnePlus_add_POneMinus, neg_add_cancel]
  have h349_ne : -(POne.map Complex.ofReal) + POnePlus + POneMinus ≠ TZero.map Complex.ofReal := by
    rw [h349_eq]
    intro h
    have h22 := congrFun (congrFun h 2) 2
    simp only [Matrix.zero_apply, Matrix.map_apply, TZero_def, Matrix.of_apply, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Complex.ofReal_one] at h22
    norm_num at h22
  refine ⟨h349_eq, h349_ne, fun {ε} hεpos hε1 ↦ ?_, ?_⟩
  · have hε0 : 0 < ε ^ 2 := sq_pos_of_pos hεpos
    have hs_hi := (eigSum_bounds hε0 hε1).2.1
    have hε6 : ε ^ 6 ≤ (1 / 4) * ε ^ 2 := by
      have hsq : ε ^ 6 = ε ^ 2 * (ε ^ 2) ^ 2 := by ring
      nlinarith [sq_nonneg (ε ^ 2)]
    have hre_pos : 0 < (1 - eigPlus ε).re := by
      rw [Complex.sub_re, Complex.one_re, eigPlus_re]
      linarith
    have hne : 1 - eigPlus ε ≠ 0 := by
      intro hz
      rw [hz, Complex.zero_re] at hre_pos
      exact lt_irrefl 0 hre_pos
    have hns_pos : 0 < Complex.normSq (1 - eigPlus ε) := Complex.normSq_pos.mpr hne
    have hinv_re : 0 < ((1 - eigPlus ε)⁻¹).re := by
      rw [Complex.inv_re]
      exact div_pos hre_pos hns_pos
    have harg_pos : 0 < (5 / 4 : ℝ) * ε := by positivity
    have hε_lt : ε ≤ 3 / 4 := by nlinarith only [hεpos, hε1]
    have harg_lt1 : (5 / 4 : ℝ) * ε ≤ 1 := by linarith
    have hsin_gt := Real.sin_gt_sub_cube harg_pos
    have hcube : ((5 / 4 : ℝ) * ε) ^ 3 / 6 < (5 / 4 : ℝ) * ε := by
      have : ((5 / 4 : ℝ) * ε) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hsin_pos : 0 < Real.sin ((5 / 4 : ℝ) * ε) := by linarith
    have hexp_pos_eq :
        ((5 / 4 : ℂ) * Complex.I * (ε : ℂ)) = ((((5 / 4 : ℝ) * ε : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    have hexp_neg_eq :
        (-(5 / 4 : ℂ) * Complex.I * (ε : ℂ)) = (((-((5 / 4 : ℝ) * ε) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    have hdivI : Complex.I / (ε : ℂ) = ((1 / ε : ℝ) : ℂ) * Complex.I := by
      rw [Complex.ofReal_div, Complex.ofReal_one]; ring
    have hw_pos_re :
        ((Complex.I / (ε : ℂ)) * Complex.exp ((5 / 4 : ℂ) * Complex.I * (ε : ℂ))).re =
          -Real.sin ((5 / 4 : ℝ) * ε) / ε := by
      rw [hexp_pos_eq, hdivI, mul_assoc, Complex.re_ofReal_mul, Complex.I_mul_re,
        Complex.exp_ofReal_mul_I_im]
      ring
    have hw_neg_re :
        ((Complex.I / (ε : ℂ)) * Complex.exp (-(5 / 4 : ℂ) * Complex.I * (ε : ℂ))).re =
          Real.sin ((5 / 4 : ℝ) * ε) / ε := by
      rw [hexp_neg_eq, hdivI, mul_assoc, Complex.re_ofReal_mul, Complex.I_mul_re,
        Complex.exp_ofReal_mul_I_im, Real.sin_neg]
      ring
    have hw_pos_lt :
        ((Complex.I / (ε : ℂ)) * Complex.exp ((5 / 4 : ℂ) * Complex.I * (ε : ℂ))).re < 0 := by
      rw [hw_pos_re]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos hsin_pos) hεpos
    have hw_neg_gt :
        0 < ((Complex.I / (ε : ℂ)) * Complex.exp (-(5 / 4 : ℂ) * Complex.I * (ε : ℂ))).re := by
      rw [hw_neg_re]
      exact div_pos hsin_pos hεpos
    refine ⟨hinv_re, hw_pos_lt, hw_neg_gt, fun h ↦ ?_⟩
    have hre := congrArg Complex.re h
    linarith
  · have h0_eq :
        ((-(1 / Real.sqrt 2 : ℝ) : ℂ) • ![-(Complex.I : ℂ), Complex.I, 0]) 0 =
          Complex.I / (Real.sqrt 2 : ℂ) := by
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      push_cast
      ring
    have him_eq :
        (((-(1 / Real.sqrt 2 : ℝ) : ℂ) • ![-(Complex.I : ℂ), Complex.I, 0]) 0).im =
          1 / Real.sqrt 2 := by
      rw [h0_eq]
      have hdiv :
          Complex.I / ((Real.sqrt 2 : ℝ) : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I := by
        rw [Complex.ofReal_div, Complex.ofReal_one]; ring
      rw [hdiv, Complex.im_ofReal_mul, Complex.I_im, mul_one]
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have him_ne :
        (((-(1 / Real.sqrt 2 : ℝ) : ℂ) • ![-(Complex.I : ℂ), Complex.I, 0]) 0).im ≠ 0 := by
      rw [him_eq]
      positivity
    refine ⟨h0_eq, him_ne, fun h ↦ ?_⟩
    have h0 := congrArg Complex.im (congrFun h 0)
    simp only [Complex.ofReal_im] at h0
    exact him_ne h0

/-- Leading pulsation vector printed in Step 4 (`main01.tex:453`), carrying an overall factor
`i`, flipped signs on coordinates `0` and `1`, `+ c_t cos(ε t)` on coordinate `1`, missing `c_t` on
coordinate `2`, and `c_t = exp(-(5/4) ε^2 t)`. -/
noncomputable def printedStep4AlphaVec (ε : ℝ) (t : ℕ) : Fin 3 → ℂ :=
  (Complex.I / (ε : ℂ)) •
    ![-((Real.sqrt 2 : ℝ) : ℂ) *
        (1 - Real.exp (-(5 / 4 : ℝ) * ε ^ 2 * (t : ℝ)) * Real.cos (ε * (t : ℝ))),
      ((Real.sqrt 2 : ℝ) : ℂ) *
        (1 + Real.exp (-(5 / 4 : ℝ) * ε ^ 2 * (t : ℝ)) * Real.cos (ε * (t : ℝ))),
      (2 : ℂ) * Real.sin (ε * (t : ℝ))]

theorem printedStep4AlphaVec_def (ε : ℝ) (t : ℕ) :
    printedStep4AlphaVec ε t =
      (Complex.I / (ε : ℂ)) •
        ![-((Real.sqrt 2 : ℝ) : ℂ) *
            (1 - Real.exp (-(5 / 4 : ℝ) * ε ^ 2 * (t : ℝ)) * Real.cos (ε * (t : ℝ))),
          ((Real.sqrt 2 : ℝ) : ℂ) *
            (1 + Real.exp (-(5 / 4 : ℝ) * ε ^ 2 * (t : ℝ)) * Real.cos (ε * (t : ℝ))),
          (2 : ℂ) * Real.sin (ε * (t : ℝ))] := by
  rfl

/-- Step 4 Theorem 3 proof witnesses (`main01.tex:439, 453, 456`):
1. At `t = 0` for any `2 ≤ N`, `vecC (alphaVec N 0) = 0`, whereas `printedStep4AlphaVec (eps N) 0`
   has nonzero imaginary coordinate `1` equal to `2 √2 / eps N ≠ 0`.
2. At `N = 10, t = 7`, the squared norm `normSqVec (alphaVec 10 7)` exceeds `8`, whereas the
   printed normalization constant `4 * (1 + exp(-(5/4) ε^2 t)^2)` (`main01.tex:456`, missing
   `1 / ε^2`) is bounded above by `8`.
3. At `N = 10, t = 7`, the printed decay factor `exp(-(5/4) ε t^2)` (`main01.tex:439`) is strictly
   smaller than `exp(-(3/4) ε^2 t)` (at `t = N`, the exponents satisfy `-(5/4) ε N^2 < -(3/4) ε^2 N`
   for all `2 ≤ N`). -/
theorem step4_thm3_displayed_discrepancies :
    (∀ {N : ℕ}, 2 ≤ N →
      vecC (alphaVec N 0) = 0 ∧
        (printedStep4AlphaVec (eps N) 0 1).im = 2 * Real.sqrt 2 / eps N ∧
        (printedStep4AlphaVec (eps N) 0 1).im ≠ 0 ∧
        printedStep4AlphaVec (eps N) 0 ≠ vecC (alphaVec N 0)) ∧
    (8 < normSqVec (alphaVec 10 7) ∧
      4 * (1 + Real.exp (-(5 / 4 : ℝ) * (eps 10) ^ 2 * (7 : ℝ)) ^ 2) ≤ 8) ∧
    (Real.exp (-(5 / 4 : ℝ) * eps 10 * (7 : ℝ) ^ 2) <
      Real.exp (-(3 / 4 : ℝ) * (eps 10) ^ 2 * (7 : ℝ))) := by
  refine ⟨fun {N} hN ↦ ?_, ?_, ?_⟩
  · have hzero : vecC (alphaVec N 0) = 0 := by
      ext i
      simp [vecC_apply, alphaVec_zero_time]
    have h1_val :
        printedStep4AlphaVec (eps N) 0 1 =
          ((2 * Real.sqrt 2 / eps N : ℝ) : ℂ) * Complex.I := by
      rw [printedStep4AlphaVec_def]
      simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_zero, mul_zero, Real.exp_zero,
        Real.cos_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
      push_cast
      ring
    have him : (printedStep4AlphaVec (eps N) 0 1).im = 2 * Real.sqrt 2 / eps N := by
      rw [h1_val, Complex.im_ofReal_mul, Complex.I_im, mul_one]
    have heps : 0 < eps N := eps_pos (by omega)
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have him_ne : (printedStep4AlphaVec (eps N) 0 1).im ≠ 0 := by
      rw [him]
      positivity
    refine ⟨hzero, him, him_ne, fun h ↦ ?_⟩
    have h1 := congrArg Complex.im (congrFun h 1)
    rw [hzero] at h1
    exact him_ne (by simpa using h1)
  · obtain ⟨h0, h1, h2⟩ := abcSeq_ten_seven
    have hs9 : Real.sqrt ((10 : ℝ) - 1) ^ 2 = 9 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    have hs72 : Real.sqrt (((10 : ℝ) - 1) * ((10 : ℝ) - 2)) ^ 2 = 72 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    have hnorm8 : 8 < normSqVec (alphaVec 10 7) := by
      rw [normSqVec_def, alphaVec_zero, alphaVec_one, alphaVec_two, h0, h1, h2]
      push_cast
      rw [mul_pow, mul_pow, mul_pow, hs9, hs72]
      norm_num
    have hexp_le1 : Real.exp (-(5 / 4 : ℝ) * (eps 10) ^ 2 * (7 : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hsq : 0 ≤ (eps 10) ^ 2 := sq_nonneg _
      nlinarith
    have hexp_sq : Real.exp (-(5 / 4 : ℝ) * (eps 10) ^ 2 * (7 : ℝ)) ^ 2 ≤ 1 := by
      have hnn : 0 ≤ Real.exp (-(5 / 4 : ℝ) * (eps 10) ^ 2 * (7 : ℝ)) := (Real.exp_pos _).le
      nlinarith
    exact ⟨hnorm8, by linarith⟩
  · rw [Real.exp_lt_exp, eps_sq (by omega)]
    have heps_sq : (eps 10) ^ 2 = 1 / 5 := by rw [eps_sq (by omega)]; norm_num
    have hge : 1 / 5 < eps 10 := by
      have hpos : 0 < eps 10 := eps_pos (by omega)
      nlinarith
    nlinarith

end

end Papers.arxiv_2207_10633
