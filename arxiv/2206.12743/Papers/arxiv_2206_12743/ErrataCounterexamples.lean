module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arghya Datta, "On the distribution of
   polynomials having a given number of irreducible factors over finite fields",
   arXiv:2206.12743, https://arxiv.org/abs/2206.12743, DOI:
   https://doi.org/10.1007/s40993-022-00423-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12743.EulerCofactor
public import Papers.arxiv_2206_12743.RootFreeEstimates

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2206_12743.SelbergDelange

/-!
# Large-Factor Regime Hypothesis-Sharpness Counterexamples (`arxiv-2206.12743`)

Genuine-carrier counterexamples over `ZMod 3` ($q = 3 > 2$), proved under standard Lean axioms,
demonstrating that the standalone auxiliary statements of Propositions `\label{l9}` and
`\label{l14}` in Section 4 of Arghya Datta's
*On the distribution of polynomials having a given number of irreducible factors over finite fields*
(`arXiv:2206.12743`, `main-6.tex`) require the standing regime
hypotheses $\xi(n) \log n \le k \le n / B$ ($B \ge 2$, $\xi(n) \to \infty$) of `\label{l10}`.

## Main declarations

* `not_exists_tailRootFreeSum_le_without_upper_bound`: `tailRootFreeSum (ZMod 3) n k` is not
  uniformly $O(q^{n - k} (n - k)^{q - 2})$ across $1 \le k < n$ without an upper regime bound
  $k \le n / B$ ($B \ge 2$).
* `not_twisted_polyQ_sum_asymptotic_without_xi_tendsto`: the binomial-twisted `polyQ` sum over
  `ZMod 3` does not satisfy $\sim \frac{k^{q - 1} q e^{q Y}}{(q - 1)!} h(q)$ uniformly on
  $9 \log n \le k \le n / 2$ when $k / \log n$ does not tend to $+\infty$.
* `not_twisted_polyQ_sum_asymptotic_without_upper_bound`: the binomial-twisted `polyQ` sum over
  `ZMod 3` does not satisfy $\sim \frac{k^{q - 1} q e^{q Y}}{(q - 1)!} h(q)$ across
  $\sqrt{\log n} \log n \le k < n$ without an upper regime bound keeping $n - k \to \infty$.

## Source correspondence

* `main-6.tex` (`arXiv:2206.12743`): `\label{l9}` (lines 478–494) and
  `\label{l14}` (lines 514–573).

## Formalization Notes

* **`\label{l9}` (`arXiv:2206.12743`)**: omits $k \le n / B$ ($B \ge 2$) from `\label{l10}` (used on
  line 492); `not_exists_tailRootFreeSum_le_without_upper_bound` proves necessity over `ZMod 3`.
* **`\label{l14}` (`arXiv:2206.12743`)**: omits $\xi(n) \log n \le k \le n / B$ ($B \ge 2$,
  $\xi(n) \to \infty$) from `\label{l10}` (used on line 519);
  `not_twisted_polyQ_sum_asymptotic_without_xi_tendsto` and
  `not_twisted_polyQ_sum_asymptotic_without_upper_bound` prove necessity over `ZMod 3`. The `ZMod 2`
  counterexamples for `\label{l11}`, and `\label{l13}` are in
  `CharacteristicTwoSharpness.lean`; see `README.md#formalization-notes`.
-/

public section

open Filter Set
open scoped Real Topology

namespace Papers.arxiv_2206_12743

open Polynomial

/-! ### 1. Necessity of $k \le n / B$ for the Tail Root-Free Sum Bound -/

section TailCounterexample

private lemma one_le_rootFreeMonicOmegaCount_zmod_three_128_64 :
    1 ≤ rootFreeMonicOmegaCount (ZMod 3) 128 64 := by
  have hne :
      ((rootFreeMonicPolysOfDegree (ZMod 3) 2).filter fun f ↦ polyBigOmega f = 1).Nonempty :=
    Finset.card_pos.mp (by
      rw [← rootFreeMonicOmegaCount_def, rootFreeMonicOmegaCount_zmod_three_two_one]; decide)
  obtain ⟨P, hP⟩ := hne
  obtain ⟨⟨hPm, hPdeg, hPrf⟩, hPΩ⟩ :=
    (Finset.mem_filter.mp hP).imp_left mem_rootFreeMonicPolysOfDegree.mp
  rw [rootFreeMonicOmegaCount_def]
  refine Finset.card_pos.mpr ⟨P ^ 64, Finset.mem_filter.mpr ⟨mem_rootFreeMonicPolysOfDegree.mpr
    ⟨hPm.pow 64, by rw [hPm.natDegree_pow 64, hPdeg], fun a ha ↦ hPrf a ?_⟩, ?_⟩⟩
  · rw [IsRoot.def, eval_pow] at ha; exact eq_zero_of_pow_eq_zero ha
  · rw [polyBigOmega_pow hPm.ne_zero 64, hPΩ, mul_one]

/-- Over `ZMod 3`, `tailRootFreeSum (ZMod 3) n k` is not uniformly bounded by
`C * q ^ (n - k) * (n - k) ^ (q - 2)` across all `1 ≤ k < n` when no upper bound `k ≤ n / B`
($B \ge 2$) is imposed. -/
theorem not_exists_tailRootFreeSum_le_without_upper_bound :
    ¬ ∃ C > 0, ∀ n k : ℕ, 1 ≤ k → k < n →
      (tailRootFreeSum (ZMod 3) n k : ℝ) ≤
        C * (Nat.card (ZMod 3) : ℝ) ^ (n - k) *
          ((n - k : ℕ) : ℝ) ^ (Nat.card (ZMod 3) - 2) := by
  rintro ⟨C, _, hC⟩
  have hcard : Nat.card (ZMod 3) = 3 := Nat.card_zmod 3
  set B₀ : ℝ := C * (3 : ℝ) ^ (64 : ℕ) * (64 : ℝ)
  set M : ℕ := ⌊B₀⌋₊ + 1
  set k : ℕ := M + 64
  set n : ℕ := k + 64
  have hspec := hC n k (by omega) (by omega)
  have hsub : n - k = 64 := by omega
  have hrhs : C * (Nat.card (ZMod 3) : ℝ) ^ (n - k) *
      ((n - k : ℕ) : ℝ) ^ (Nat.card (ZMod 3) - 2) = B₀ := by rw [hcard, hsub]; norm_num [B₀]
  have hcut : Real.exp 1 * (Nat.card (ZMod 3) : ℝ) * Real.log ((n - k : ℕ) : ℝ) < (64 : ℝ) := by
    rw [hcard, hsub, show ((64 : ℕ) : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow]
    push_cast
    nlinarith [Real.exp_one_lt_d9, Real.log_two_lt_d9, Real.exp_pos 1, Real.log_pos one_lt_two]
  have hmem64 : 64 ∈ (Finset.Icc 1 k).filter (fun j : ℕ ↦
      Real.exp 1 * (Nat.card (ZMod 3) : ℝ) * Real.log ((n - k : ℕ) : ℝ) < (j : ℝ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by exact_mod_cast hcut⟩
  have hsingle : (M + 2).choose 2 * rootFreeMonicOmegaCount (ZMod 3) 128 64 ≤
      tailRootFreeSum (ZMod 3) n k := by
    have h := Finset.single_le_sum
      (f := fun j : ℕ ↦ (k - j + Nat.card (ZMod 3) - 1).choose (Nat.card (ZMod 3) - 1) *
        rootFreeMonicOmegaCount (ZMod 3) (n + j - k) j) (fun _ _ ↦ Nat.zero_le _) hmem64
    rwa [← tailRootFreeSum_def, hcard, show k - 64 + 3 - 1 = M + 2 by omega,
      show n + 64 - k = 128 by omega] at h
  have hchoose : M + 1 ≤ (M + 2).choose 2 := by
    rw [show M + 2 = (M + 1) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right]; omega
  have hlo : M + 1 ≤ tailRootFreeSum (ZMod 3) n k :=
    (by omega : M + 1 ≤ (M + 2).choose 2 * 1).trans
      ((Nat.mul_le_mul_left _ one_le_rootFreeMonicOmegaCount_zmod_three_128_64).trans hsingle)
  have hlt : B₀ < ((M + 1 : ℕ) : ℝ) := by dsimp [M]; push_cast; linarith [Nat.lt_floor_add_one B₀]
  linarith [(Nat.cast_le.mpr hlo).trans (hrhs ▸ hspec)]

end TailCounterexample

/-! ### 2. Necessity of $\xi(n) \to \infty$ and $k \le n / B$ in `\label{l14}` -/

section TwistedPolyQCounterexamples

private lemma abs_re_div_factorial_le (z : ℂ) (m : ℕ) :
    |z.re / (m.factorial : ℝ)| ≤ ‖z / (m.factorial : ℂ)‖ := by
  rw [abs_div, show |(m.factorial : ℝ)| = (m.factorial : ℝ) from abs_of_nonneg (Nat.cast_nonneg _),
    norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (Complex.abs_re_le_norm z) (Nat.cast_nonneg _)

private lemma sum_Icc_cauchy_eq (g h : ℕ → ℝ) (M : ℕ) :
    ∑ j ∈ Finset.Icc 1 M, ∑ i ∈ Finset.range j, g i * h (j - 1 - i) =
      ∑ l ∈ Finset.range M, h l * ∑ i ∈ Finset.range (M - l), g i := by
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sigma (Finset.Icc 1 M) (fun j ↦ Finset.range j)
      (fun x ↦ g x.2 * h (x.1 - 1 - x.2)),
    ← Finset.sum_sigma (Finset.range M) (fun l ↦ Finset.range (M - l))
      (fun y ↦ h y.1 * g y.2)]
  refine Finset.sum_bij' (fun ⟨j, i⟩ _ ↦ ⟨j - 1 - i, i⟩) (fun ⟨l, i⟩ _ ↦ ⟨l + i + 1, i⟩)
    (fun ⟨j, i⟩ hx ↦ ?_) (fun ⟨l, i⟩ hy ↦ ?_) (fun ⟨j, i⟩ hx ↦ ?_) (fun ⟨l, i⟩ _ ↦ ?_)
    (fun ⟨_, _⟩ _ ↦ mul_comm _ _)
  · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hx ⊢; omega
  · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hy ⊢; omega
  · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hx
    exact congrArg (fun k ↦ (⟨k, i⟩ : (_ : ℕ) × ℕ)) (by omega)
  · exact congrArg (fun k ↦ (⟨k, i⟩ : (_ : ℕ) × ℕ)) (by omega)

private lemma low_range_twisted_polyQ_le {k L M : ℕ} {Y C_Q : ℝ}
    (hY_pos : 0 < Y) (hCQ : 0 < C_Q) (hL_le_M : L ≤ M) (hM_le_k : M ≤ k)
    (hL_le : (L : ℝ) ≤ 2 * Y) (hM_le : (M : ℝ) ≤ 3 * Real.exp 1 * Y)
    (hQ_bound : ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ 3 * Real.exp 1 * Y →
      |polyQ (ZMod 3) j Y| ≤ C_Q * (Y ^ (j - 1) / ((j - 1).factorial : ℝ))) :
    ∑ j ∈ Finset.Icc 1 L, ((k - j + 2).choose 2 : ℝ) * (3 : ℝ) ^ j * polyQ (ZMod 3) j Y ≤
      (k : ℝ) ^ 2 * (3 * C_Q * ((9 / 10 : ℝ) ^ Y * Real.exp (3 * Y))) := by
  have hchoose_all : ∀ j ∈ Finset.Icc 1 M, ((k - j + 2).choose 2 : ℝ) ≤ (k : ℝ) ^ 2 :=
    fun j hj ↦ by
      obtain ⟨_, hjM⟩ := Finset.mem_Icc.mp hj
      have hj_le : j ≤ k := hjM.trans hM_le_k
      have hnat : (k - j + 2).choose 2 ≤ k ^ 2 := by
        rw [Nat.choose_two_right]
        have hmul : (k - j + 2) * (k - j + 2 - 1) ≤ (k + 1) * k :=
          Nat.mul_le_mul (by omega) (by omega)
        have hdiv := Nat.div_le_self ((k - j + 2) * (k - j + 2 - 1)) 2
        have hsq : (k + 1) * k ≤ 2 * k ^ 2 := by nlinarith
        omega
      exact_mod_cast hnat
  have hterm1 : ∀ j ∈ Finset.Icc 1 L,
      ((k - j + 2).choose 2 : ℝ) * (3 : ℝ) ^ j * polyQ (ZMod 3) j Y ≤
        (k : ℝ) ^ 2 *
          (3 * C_Q * ((9 / 4 : ℝ) ^ Y * ((2 * Y) ^ (j - 1) / ((j - 1).factorial : ℝ)))) := by
    intro j hj
    obtain ⟨hj1, hjL⟩ := Finset.mem_Icc.mp hj
    have hjM : j ≤ M := hjL.trans hL_le_M
    have hQ := hQ_bound j hj1 ((Nat.cast_le.mpr hjM).trans hM_le)
    have hj1_le_2Y : ((j - 1 : ℕ) : ℝ) ≤ 2 * Y := by
      rw [Nat.cast_sub hj1, Nat.cast_one]; linarith [(Nat.cast_le.mpr hjL).trans hL_le]
    have hpow32 : (3 / 2 : ℝ) ^ (j - 1) ≤ (9 / 4 : ℝ) ^ Y := by
      calc (3 / 2 : ℝ) ^ (j - 1)
          = (3 / 2 : ℝ) ^ (((j - 1 : ℕ) : ℝ)) := (Real.rpow_natCast _ _).symm
        _ ≤ (3 / 2 : ℝ) ^ (2 * Y) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hj1_le_2Y
        _ = ((3 / 2 : ℝ) ^ (2 : ℕ)) ^ Y := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
        _ = (9 / 4 : ℝ) ^ Y := by norm_num
    have h3j : (3 : ℝ) ^ j * |polyQ (ZMod 3) j Y| ≤
        3 * C_Q * ((9 / 4 : ℝ) ^ Y * ((2 * Y) ^ (j - 1) / ((j - 1).factorial : ℝ))) := by
      have h3pow : (3 : ℝ) ^ j = 3 * (3 : ℝ) ^ (j - 1) := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
      have h1 : (3 : ℝ) ^ j * (Y ^ (j - 1) / ((j - 1).factorial : ℝ)) =
          3 * ((3 / 2 : ℝ) ^ (j - 1) * ((2 * Y) ^ (j - 1) / ((j - 1).factorial : ℝ))) := by
        rw [h3pow, mul_pow, show (3 : ℝ) ^ (j - 1) = (3 / 2 : ℝ) ^ (j - 1) * (2 : ℝ) ^ (j - 1) by
          rw [← mul_pow]; norm_num]
        ring
      calc (3 : ℝ) ^ j * |polyQ (ZMod 3) j Y|
          ≤ (3 : ℝ) ^ j * (C_Q * (Y ^ (j - 1) / ((j - 1).factorial : ℝ))) :=
            mul_le_mul_of_nonneg_left hQ (by positivity)
        _ = C_Q * ((3 : ℝ) ^ j * (Y ^ (j - 1) / ((j - 1).factorial : ℝ))) := by ring
        _ ≤ 3 * C_Q * ((9 / 4 : ℝ) ^ Y * ((2 * Y) ^ (j - 1) / ((j - 1).factorial : ℝ))) := by
            rw [h1]; nlinarith [mul_le_mul_of_nonneg_right hpow32
              (by positivity : 0 ≤ (2 * Y) ^ (j - 1) / ((j - 1).factorial : ℝ))]
    calc ((k - j + 2).choose 2 : ℝ) * (3 : ℝ) ^ j * polyQ (ZMod 3) j Y
        ≤ ((k - j + 2).choose 2 : ℝ) * ((3 : ℝ) ^ j * |polyQ (ZMod 3) j Y|) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)) (Nat.cast_nonneg _)
      _ ≤ (k : ℝ) ^ 2 *
            (3 * C_Q * ((9 / 4 : ℝ) ^ Y * ((2 * Y) ^ (j - 1) / ((j - 1).factorial : ℝ)))) :=
          mul_le_mul (hchoose_all j (Finset.mem_Icc.mpr ⟨hj1, hjM⟩)) h3j (by positivity)
            (by positivity)
  have hsum_2Y : ∑ j ∈ Finset.Icc 1 L, (2 * Y) ^ (j - 1) / ((j - 1).factorial : ℝ) ≤
      Real.exp (2 * Y) := by
    let emb : ℕ ↪ ℕ := ⟨fun i ↦ i + 1, add_left_injective 1⟩
    have hsub : Finset.Icc 1 L ⊆ (Finset.range L).map emb := fun j hj ↦ by
      obtain ⟨hj1, hjL⟩ := Finset.mem_Icc.mp hj
      exact Finset.mem_map.mpr ⟨j - 1, Finset.mem_range.mpr (by omega), by dsimp [emb]; omega⟩
    calc ∑ j ∈ Finset.Icc 1 L, (2 * Y) ^ (j - 1) / ((j - 1).factorial : ℝ)
        ≤ ∑ j ∈ (Finset.range L).map emb, (2 * Y) ^ (j - 1) / ((j - 1).factorial : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = ∑ i ∈ Finset.range L, (2 * Y) ^ i / (i.factorial : ℝ) := by
          rw [Finset.sum_map]; exact Finset.sum_congr rfl fun i _ ↦ by simp [emb]
      _ ≤ Real.exp (2 * Y) := Real.sum_le_exp_of_nonneg (by positivity) L
  have h94 : (9 / 4 : ℝ) ^ Y * Real.exp (2 * Y) ≤ (9 / 10 : ℝ) ^ Y * Real.exp (3 * Y) := by
    have hbase : (9 / 4 : ℝ) ≤ (9 / 10 : ℝ) * Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (9 / 4 : ℝ) ^ Y * Real.exp (2 * Y)
        ≤ ((9 / 10 : ℝ) * Real.exp 1) ^ Y * Real.exp (2 * Y) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hbase hY_pos.le)
            (by positivity)
      _ = (9 / 10 : ℝ) ^ Y * (Real.exp Y * Real.exp (2 * Y)) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul, one_mul]; ring
      _ = (9 / 10 : ℝ) ^ Y * Real.exp (3 * Y) := by rw [← Real.exp_add]; congr 2; ring
  calc ∑ j ∈ Finset.Icc 1 L, ((k - j + 2).choose 2 : ℝ) * (3 : ℝ) ^ j * polyQ (ZMod 3) j Y
      ≤ ∑ j ∈ Finset.Icc 1 L, (k : ℝ) ^ 2 *
          (3 * C_Q * ((9 / 4 : ℝ) ^ Y * ((2 * Y) ^ (j - 1) / ((j - 1).factorial : ℝ)))) :=
        Finset.sum_le_sum hterm1
    _ = (k : ℝ) ^ 2 * (3 * C_Q * ((9 / 4 : ℝ) ^ Y *
          ∑ j ∈ Finset.Icc 1 L, (2 * Y) ^ (j - 1) / ((j - 1).factorial : ℝ))) := by
        simp_rw [← Finset.mul_sum]
    _ ≤ (k : ℝ) ^ 2 * (3 * C_Q * ((9 / 4 : ℝ) ^ Y * Real.exp (2 * Y))) := by gcongr
    _ ≤ (k : ℝ) ^ 2 * (3 * C_Q * ((9 / 10 : ℝ) ^ Y * Real.exp (3 * Y))) := by gcongr

private lemma sum_Icc_polyQ_zmod_three_le {M : ℕ} {Y h3 C_tail : ℝ}
    (hY_pos : 0 < Y) (hCtail : 0 < C_tail) (hh3 : 0 < h3)
    (hM_gt : 3 * Real.exp 1 * Y - 1 < (M : ℝ))
    (h_sum_a : ∀ R : ℕ, ∑ i ∈ Finset.range R, (3 : ℝ) ^ i *
      ((iteratedDeriv i (rootFreeEulerH (ZMod 3)) 0).re / (i.factorial : ℝ)) ≤
      h3 + C_tail * (1 / (2.9 : ℝ)) ^ R) :
    ∑ j ∈ Finset.Icc 1 M, (3 : ℝ) ^ j * polyQ (ZMod 3) j Y ≤
      (3 * h3 + 3 * C_tail * Real.exp 1 * (1 / 2 : ℝ) ^ Y) * Real.exp (3 * Y) := by
  let a : ℕ → ℝ := fun i ↦ (iteratedDeriv i (rootFreeEulerH (ZMod 3)) 0).re / (i.factorial : ℝ)
  have hrew : ∑ j ∈ Finset.Icc 1 M, (3 : ℝ) ^ j * polyQ (ZMod 3) j Y =
      3 * ∑ l ∈ Finset.range M, ((3 * Y) ^ l / (l.factorial : ℝ)) *
        ∑ i ∈ Finset.range (M - l), (3 : ℝ) ^ i * a i := by
    rw [← sum_Icc_cauchy_eq (fun i ↦ (3 : ℝ) ^ i * a i)
      (fun l ↦ (3 * Y) ^ l / (l.factorial : ℝ)) M, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [polyQ_def, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i ≤ j - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hi)
    have hpow3 : (3 : ℝ) ^ j = 3 * ((3 : ℝ) ^ i * (3 : ℝ) ^ (j - 1 - i)) := by
      rw [← pow_add, ← pow_succ', show i + (j - 1 - i) + 1 = j by omega]
    dsimp only [a]; rw [hpow3, mul_pow]; ring
  have hM_term : ∀ l ∈ Finset.range M,
      ((3 * Y) ^ l / (l.factorial : ℝ)) * ∑ i ∈ Finset.range (M - l), (3 : ℝ) ^ i * a i ≤
        ((3 * Y) ^ l / (l.factorial : ℝ)) * (h3 + C_tail * (1 / (2.9 : ℝ)) ^ (M - l)) :=
    fun l _ ↦ mul_le_mul_of_nonneg_left (h_sum_a (M - l)) (by positivity)
  have hsplit : ∑ l ∈ Finset.range M,
      ((3 * Y) ^ l / (l.factorial : ℝ)) * (h3 + C_tail * (1 / (2.9 : ℝ)) ^ (M - l)) =
      h3 * ∑ l ∈ Finset.range M, (3 * Y) ^ l / (l.factorial : ℝ) +
        C_tail * ∑ l ∈ Finset.range M,
          ((3 * Y) ^ l / (l.factorial : ℝ)) * (1 / (2.9 : ℝ)) ^ (M - l) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h29_term : ∀ l ∈ Finset.range M,
      ((3 * Y) ^ l / (l.factorial : ℝ)) * (1 / (2.9 : ℝ)) ^ (M - l) ≤
        (1 / (2.9 : ℝ)) ^ M * ((8.7 * Y) ^ l / (l.factorial : ℝ)) := fun l hl ↦ by
    have hlM : l ≤ M := (Finset.mem_range.mp hl).le
    have h1 : (1 / (2.9 : ℝ)) ^ M = (1 / (2.9 : ℝ)) ^ l * (1 / (2.9 : ℝ)) ^ (M - l) := by
      rw [← pow_add, Nat.add_sub_of_le hlM]
    have h2 : (8.7 * Y) ^ l = (2.9 : ℝ) ^ l * (3 * Y) ^ l := by rw [← mul_pow]; ring
    have hcancel : (1 / (2.9 : ℝ)) ^ l * (2.9 : ℝ) ^ l = 1 := by rw [← mul_pow]; norm_num
    rw [h1, h2]
    calc ((3 * Y) ^ l / (l.factorial : ℝ)) * (1 / (2.9 : ℝ)) ^ (M - l)
        = ((1 / (2.9 : ℝ)) ^ l * (2.9 : ℝ) ^ l) *
            (((3 * Y) ^ l / (l.factorial : ℝ)) * (1 / (2.9 : ℝ)) ^ (M - l)) := by
          rw [hcancel, one_mul]
      _ ≤ (1 / (2.9 : ℝ)) ^ l * (1 / (2.9 : ℝ)) ^ (M - l) *
            ((2.9 : ℝ) ^ l * (3 * Y) ^ l / (l.factorial : ℝ)) :=
          le_of_eq (by ring)
  have h29_exp : (1 / (2.9 : ℝ)) ^ M * Real.exp (8.7 * Y) ≤
      Real.exp 1 * ((1 / 2 : ℝ) ^ Y * Real.exp (3 * Y)) := by
    have h29_gt_e : Real.exp 1 ≤ 2.9 := by linarith [Real.exp_one_lt_d9]
    have hexp_diff : 8.7 * Y - (M : ℝ) ≤ 1 + (Y * Real.log (1 / 2) + 3 * Y) := by
      rw [one_div, Real.log_inv]; nlinarith [Real.exp_one_gt_d9, Real.log_two_lt_d9]
    calc (1 / (2.9 : ℝ)) ^ M * Real.exp (8.7 * Y)
        ≤ (1 / Real.exp 1) ^ M * Real.exp (8.7 * Y) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
            (one_div_le_one_div_of_le (Real.exp_pos 1) h29_gt_e) M) (by positivity)
      _ = Real.exp (8.7 * Y - (M : ℝ)) := by
          rw [one_div, ← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (1 + (Y * Real.log (1 / 2) + 3 * Y)) := Real.exp_le_exp.mpr hexp_diff
      _ = Real.exp 1 * ((1 / 2 : ℝ) ^ Y * Real.exp (3 * Y)) := by
          rw [Real.exp_add, Real.exp_add, Real.rpow_def_of_pos (by norm_num),
            mul_comm Y (Real.log (1 / 2))]
  calc ∑ j ∈ Finset.Icc 1 M, (3 : ℝ) ^ j * polyQ (ZMod 3) j Y
      = 3 * ∑ l ∈ Finset.range M, ((3 * Y) ^ l / (l.factorial : ℝ)) *
          ∑ i ∈ Finset.range (M - l), (3 : ℝ) ^ i * a i := hrew
    _ ≤ 3 * ∑ l ∈ Finset.range M, ((3 * Y) ^ l / (l.factorial : ℝ)) *
          (h3 + C_tail * (1 / (2.9 : ℝ)) ^ (M - l)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hM_term) (by norm_num)
    _ = 3 * (h3 * ∑ l ∈ Finset.range M, (3 * Y) ^ l / (l.factorial : ℝ) +
          C_tail * ∑ l ∈ Finset.range M,
            ((3 * Y) ^ l / (l.factorial : ℝ)) * (1 / (2.9 : ℝ)) ^ (M - l)) := by rw [hsplit]
    _ ≤ 3 * (h3 * Real.exp (3 * Y) + C_tail * ((1 / (2.9 : ℝ)) ^ M * Real.exp (8.7 * Y))) := by
        have hs1 := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 3 * Y) M
        have hs2 : ∑ l ∈ Finset.range M,
            ((3 * Y) ^ l / (l.factorial : ℝ)) * (1 / (2.9 : ℝ)) ^ (M - l) ≤
            (1 / (2.9 : ℝ)) ^ M * Real.exp (8.7 * Y) :=
          ((Finset.sum_le_sum h29_term).trans_eq (Finset.mul_sum _ _ _).symm).trans
            (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) M)
              (by positivity))
        gcongr
    _ ≤ (3 * h3 + 3 * C_tail * Real.exp 1 * (1 / 2 : ℝ) ^ Y) * Real.exp (3 * Y) := by
        have := mul_le_mul_of_nonneg_left h29_exp hCtail.le
        linarith

private lemma twisted_polyQ_sum_zmod_three_le {k m M L : ℕ} {Y h3 C_Q C_tail C_sh : ℝ}
    (hY : 49 < Y) (hCQ : 0 < C_Q) (hCtail : 0 < C_tail) (hCsh : 0 < C_sh) (hh3 : 0 < h3)
    (hm : 0 < (m : ℝ)) (hYm : Real.exp Y ≤ (m : ℝ))
    (hk : 9 * Y ≤ (k : ℝ)) (hk_hi : (k : ℝ) ≤ (19 / 2 : ℝ) * Y)
    (hM_le : (M : ℝ) ≤ 3 * Real.exp 1 * Y) (hM_gt : 3 * Real.exp 1 * Y - 1 < (M : ℝ))
    (hL_le : (L : ℝ) ≤ 2 * Y) (hL_gt : 2 * Y - 1 < (L : ℝ))
    (hQ_bound : ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ 3 * Real.exp 1 * Y →
      |polyQ (ZMod 3) j Y| ≤ C_Q * (Y ^ (j - 1) / ((j - 1).factorial : ℝ)))
    (h_sum_a : ∀ R : ℕ, ∑ i ∈ Finset.range R, (3 : ℝ) ^ i *
      ((iteratedDeriv i (rootFreeEulerH (ZMod 3)) 0).re / (i.factorial : ℝ)) ≤
      h3 + C_tail * (1 / (2.9 : ℝ)) ^ R)
    (h_shift : ∀ j : ℕ, (j : ℝ) ≤ 3 * Real.exp 1 * Y →
      0 ≤ polyQ (ZMod 3) j Y + C_sh * (Y ^ (j + 1) / ((j.factorial : ℝ) * (m : ℝ)))) :
    ∑ j ∈ Finset.Icc 1 M, ((k - j + 2).choose 2 : ℝ) * (3 : ℝ) ^ j * polyQ (ZMod 3) j Y ≤
      (64 / 100 + 20 * (C_Q + C_tail + C_sh) / (h3 * Y)) *
        ((k : ℝ) ^ 2 * 3 * Real.exp (3 * Y) * h3 / 2) := by
  have hY_pos : 0 < Y := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hM_lt_k : (M : ℝ) < (k : ℝ) := by nlinarith [Real.exp_one_lt_d9]
  have hM_le_k : M ≤ k := Nat.cast_le.mp hM_lt_k.le
  have hL_lt_M : (L : ℝ) < (M : ℝ) := by nlinarith [Real.exp_one_gt_d9]
  have hL_le_M : L ≤ M := Nat.cast_le.mp hL_lt_M.le
  have hchoose_hi : ∀ j ∈ Finset.Icc (L + 1) M,
      ((k - j + 2).choose 2 : ℝ) ≤ (64 / 100 : ℝ) * ((k : ℝ) ^ 2 / 2) := fun j hj ↦ by
    obtain ⟨hjL, hjM⟩ := Finset.mem_Icc.mp hj
    have hj_le_k : j ≤ k := hjM.trans hM_le_k
    have hj_gt_2Y : 2 * Y < (j : ℝ) := by
      have : (L + 1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjL
      linarith
    have hkj2_le : ((k - j + 2 : ℕ) : ℝ) ≤ (4 / 5 : ℝ) * (k : ℝ) := by
      have h15 : (1 / 5 : ℝ) * (k : ℝ) ≤ (19 / 10 : ℝ) * Y := by linarith
      rw [Nat.cast_add, Nat.cast_sub hj_le_k]; simp only [Nat.cast_ofNat]; linarith
    have hnat : ((k - j + 2).choose 2 : ℝ) ≤ ((k - j + 2 : ℕ) : ℝ) ^ 2 / 2 := by
      have h2nat : ((k - j + 2).choose 2) * 2 ≤ (k - j + 2) ^ 2 := by
        rw [Nat.choose_two_right, sq]
        exact (Nat.div_mul_le_self _ 2).trans (Nat.mul_le_mul_left _ (by omega))
      have h2r : (((k - j + 2).choose 2 : ℕ) : ℝ) * 2 ≤ ((k - j + 2 : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast h2nat
      linarith
    nlinarith [sq_nonneg ((k - j + 2 : ℕ) : ℝ)]
  have hS1 := low_range_twisted_polyQ_le hY_pos hCQ hL_le_M hM_le_k hL_le hM_le hQ_bound
  let δ : ℕ → ℝ := fun j ↦ C_sh * (Y ^ (j + 1) / ((j.factorial : ℝ) * (m : ℝ)))
  have hS2 : ∑ j ∈ Finset.Icc (L + 1) M,
      ((k - j + 2).choose 2 : ℝ) * (3 : ℝ) ^ j * polyQ (ZMod 3) j Y ≤
      (64 / 100 : ℝ) * ((k : ℝ) ^ 2 / 2) *
        ∑ j ∈ Finset.Icc 1 M, (3 : ℝ) ^ j * (polyQ (ZMod 3) j Y + δ j) := by
    have hterm2 : ∀ j ∈ Finset.Icc (L + 1) M,
        ((k - j + 2).choose 2 : ℝ) * (3 : ℝ) ^ j * polyQ (ZMod 3) j Y ≤
          (64 / 100 : ℝ) * ((k : ℝ) ^ 2 / 2) * ((3 : ℝ) ^ j * (polyQ (ZMod 3) j Y + δ j)) := by
      intro j hj
      obtain ⟨_, hjM⟩ := Finset.mem_Icc.mp hj
      have hδ_nn : 0 ≤ δ j := by dsimp [δ]; positivity
      have hQ_nn : 0 ≤ polyQ (ZMod 3) j Y + δ j := h_shift j ((Nat.cast_le.mpr hjM).trans hM_le)
      calc ((k - j + 2).choose 2 : ℝ) * (3 : ℝ) ^ j * polyQ (ZMod 3) j Y
          ≤ ((k - j + 2).choose 2 : ℝ) * ((3 : ℝ) ^ j * (polyQ (ZMod 3) j Y + δ j)) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (Nat.cast_nonneg _)
        _ ≤ (64 / 100 : ℝ) * ((k : ℝ) ^ 2 / 2) * ((3 : ℝ) ^ j * (polyQ (ZMod 3) j Y + δ j)) :=
            mul_le_mul_of_nonneg_right (hchoose_hi j hj) (mul_nonneg (by positivity) hQ_nn)
    have hsub : Finset.Icc (L + 1) M ⊆ Finset.Icc 1 M := fun j hj ↦ by
      obtain ⟨hjL, hjM⟩ := Finset.mem_Icc.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, hjM⟩
    calc ∑ j ∈ Finset.Icc (L + 1) M, ((k - j + 2).choose 2 : ℝ) * (3 : ℝ) ^ j * polyQ (ZMod 3) j Y
        ≤ ∑ j ∈ Finset.Icc (L + 1) M,
            (64 / 100 : ℝ) * ((k : ℝ) ^ 2 / 2) * ((3 : ℝ) ^ j * (polyQ (ZMod 3) j Y + δ j)) :=
          Finset.sum_le_sum hterm2
      _ ≤ ∑ j ∈ Finset.Icc 1 M,
            (64 / 100 : ℝ) * ((k : ℝ) ^ 2 / 2) * ((3 : ℝ) ^ j * (polyQ (ZMod 3) j Y + δ j)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ ↦
            mul_nonneg (by positivity) (mul_nonneg (by positivity)
              (h_shift j ((Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2).trans hM_le)))
      _ = (64 / 100 : ℝ) * ((k : ℝ) ^ 2 / 2) *
            ∑ j ∈ Finset.Icc 1 M, (3 : ℝ) ^ j * (polyQ (ZMod 3) j Y + δ j) := by
          rw [← Finset.mul_sum]
  have hT_Q := sum_Icc_polyQ_zmod_three_le hY_pos hCtail hh3 hM_gt h_sum_a
  have hT_δ :
      ∑ j ∈ Finset.Icc 1 M, (3 : ℝ) ^ j * δ j ≤ C_sh * (Y / (m : ℝ)) * Real.exp (3 * Y) := by
    have hterm : ∀ j ∈ Finset.Icc 1 M,
        (3 : ℝ) ^ j * δ j = C_sh * (Y / (m : ℝ)) * ((3 * Y) ^ j / (j.factorial : ℝ)) :=
      fun j _ ↦ by dsimp [δ]; rw [pow_succ', mul_pow]; ring
    have hsub : Finset.Icc 1 M ⊆ Finset.range (M + 1) := fun j hj ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
    calc ∑ j ∈ Finset.Icc 1 M, (3 : ℝ) ^ j * δ j
        = C_sh * (Y / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 M, (3 * Y) ^ j / (j.factorial : ℝ) := by
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      _ ≤ C_sh * (Y / (m : ℝ)) * ∑ j ∈ Finset.range (M + 1), (3 * Y) ^ j / (j.factorial : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity) (by positivity)
      _ ≤ C_sh * (Y / (m : ℝ)) * Real.exp (3 * Y) :=
          mul_le_mul_of_nonneg_left
            (Real.sum_le_exp_of_nonneg (by positivity) (M + 1)) (by positivity)
  have hS_split :
      ∑ j ∈ Finset.Icc 1 M, ((k - j + 2).choose 2 : ℝ) * (3 : ℝ) ^ j * polyQ (ZMod 3) j Y =
        (∑ j ∈ Finset.Icc 1 L, ((k - j + 2).choose 2 : ℝ) * (3 : ℝ) ^ j * polyQ (ZMod 3) j Y) +
          ∑ j ∈ Finset.Icc (L + 1) M,
            ((k - j + 2).choose 2 : ℝ) * (3 : ℝ) ^ j * polyQ (ZMod 3) j Y := by
    have hunion : Finset.Icc 1 L ∪ Finset.Icc (L + 1) M = Finset.Icc 1 M := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 L) (Finset.Icc (L + 1) M) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by simp only [Finset.mem_Icc] at hx1 hx2; omega
    rw [← hunion, Finset.sum_union hdisj]
  have h910_le : (9 / 10 : ℝ) ^ Y ≤ 10 / Y := by
    have hlog : 1 / 10 ≤ -Real.log (9 / 10) := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 10)]
    have hexp : Y / 10 ≤ Real.exp (Y * (-Real.log (9 / 10))) := by
      nlinarith [Real.add_one_le_exp (Y * (-Real.log (9 / 10)))]
    rw [Real.rpow_def_of_pos (by norm_num), show Real.log (9 / 10) * Y =
      -(Y * (-Real.log (9 / 10))) by ring, Real.exp_neg, show 10 / Y = (Y / 10)⁻¹ by
      field_simp [hY_pos.ne']]
    exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr hexp
  have h12_le : (1 / 2 : ℝ) ^ Y ≤ 2 / Y := by
    have hlog : 1 / 2 ≤ -Real.log (1 / 2) := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hexp : Y / 2 ≤ Real.exp (Y * (-Real.log (1 / 2))) := by
      nlinarith [Real.add_one_le_exp (Y * (-Real.log (1 / 2)))]
    rw [Real.rpow_def_of_pos (by norm_num), show Real.log (1 / 2) * Y =
      -(Y * (-Real.log (1 / 2))) by ring, Real.exp_neg, show 2 / Y = (Y / 2)⁻¹ by
      field_simp [hY_pos.ne']]
    exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr hexp
  have hYm_le : Y / (m : ℝ) ≤ 2 / Y := by
    have hexpY : Y ^ 2 / 2 ≤ (m : ℝ) := by
      have h := Real.sum_le_exp_of_nonneg hY_pos.le 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
      norm_num at h; linarith
    rw [div_le_div_iff₀ hm hY_pos]; nlinarith
  have hT_all : ∑ j ∈ Finset.Icc 1 M, (3 : ℝ) ^ j * (polyQ (ZMod 3) j Y + δ j) ≤
      (3 * h3 + 3 * C_tail * Real.exp 1 * (1 / 2 : ℝ) ^ Y +
        C_sh * (Y / (m : ℝ))) * Real.exp (3 * Y) := by
    rw [show (∑ j ∈ Finset.Icc 1 M, (3 : ℝ) ^ j * (polyQ (ZMod 3) j Y + δ j)) =
      (∑ j ∈ Finset.Icc 1 M, (3 : ℝ) ^ j * polyQ (ZMod 3) j Y) +
        ∑ j ∈ Finset.Icc 1 M, (3 : ℝ) ^ j * δ j by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    linarith
  have hstep1 :
      ∑ j ∈ Finset.Icc 1 M, ((k - j + 2).choose 2 : ℝ) * (3 : ℝ) ^ j * polyQ (ZMod 3) j Y ≤
        (k : ℝ) ^ 2 * (3 * C_Q * ((9 / 10 : ℝ) ^ Y * Real.exp (3 * Y))) +
          (64 / 100 : ℝ) * ((k : ℝ) ^ 2 / 2) *
            ((3 * h3 + 3 * C_tail * Real.exp 1 * (1 / 2 : ℝ) ^ Y +
              C_sh * (Y / (m : ℝ))) * Real.exp (3 * Y)) := by
    rw [hS_split]
    exact add_le_add hS1 (hS2.trans (mul_le_mul_of_nonneg_left hT_all (by positivity)))
  have h_err_bound : 2 * C_Q * (9 / 10 : ℝ) ^ Y / h3 +
      (64 / 100 : ℝ) * ((3 * C_tail * Real.exp 1 * (1 / 2 : ℝ) ^ Y +
        C_sh * (Y / (m : ℝ))) / (3 * h3)) ≤
      20 * (C_Q + C_tail + C_sh) / (h3 * Y) := by
    have h1 : 2 * C_Q * (9 / 10 : ℝ) ^ Y / h3 ≤ 20 * C_Q / (h3 * Y) := by
      rw [show 20 * C_Q / (h3 * Y) = 2 * C_Q * (10 / Y) / h3 by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h910_le (by positivity)) hh3.le
    have h2 : (64 / 100 : ℝ) * ((3 * C_tail * Real.exp 1 * (1 / 2 : ℝ) ^ Y +
        C_sh * (Y / (m : ℝ))) / (3 * h3)) ≤ 20 * (C_tail + C_sh) / (h3 * Y) := by
      have hnum : 3 * C_tail * Real.exp 1 * (1 / 2 : ℝ) ^ Y + C_sh * (Y / (m : ℝ)) ≤
          30 * (C_tail + C_sh) / Y := by
        have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have ha : 3 * C_tail * Real.exp 1 * (1 / 2 : ℝ) ^ Y ≤ 18 * C_tail / Y :=
          (mul_le_mul (mul_le_mul_of_nonneg_left he3 (by positivity)) h12_le
            (by positivity) (by positivity)).trans_eq (by ring)
        have hb : C_sh * (Y / (m : ℝ)) ≤ 2 * C_sh / Y :=
          (mul_le_mul_of_nonneg_left hYm_le hCsh.le).trans_eq (by ring)
        rw [show 30 * (C_tail + C_sh) / Y = 30 * C_tail / Y + 30 * C_sh / Y by
          rw [show 30 * (C_tail + C_sh) = 30 * C_tail + 30 * C_sh by ring, add_div]]
        exact (add_le_add ha hb).trans (add_le_add
          (div_le_div_of_nonneg_right (by linarith) hY_pos.le)
          (div_le_div_of_nonneg_right (by linarith) hY_pos.le))
      calc (64 / 100 : ℝ) * ((3 * C_tail * Real.exp 1 * (1 / 2 : ℝ) ^ Y +
            C_sh * (Y / (m : ℝ))) / (3 * h3))
          ≤ 1 * ((30 * (C_tail + C_sh) / Y) / (3 * h3)) :=
            mul_le_mul (by norm_num) (div_le_div_of_nonneg_right hnum (by positivity))
              (by positivity) zero_le_one
        _ = 10 * (C_tail + C_sh) / (h3 * Y) := by
            rw [one_mul, div_div, show 30 * (C_tail + C_sh) = 3 * (10 * (C_tail + C_sh)) by ring,
              show Y * (3 * h3) = 3 * (h3 * Y) by ring,
              mul_div_mul_left _ _ three_ne_zero]
        _ ≤ 20 * (C_tail + C_sh) / (h3 * Y) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
    rw [show 20 * (C_Q + C_tail + C_sh) / (h3 * Y) =
      20 * C_Q / (h3 * Y) + 20 * (C_tail + C_sh) / (h3 * Y) by
      rw [show 20 * (C_Q + C_tail + C_sh) = 20 * C_Q + 20 * (C_tail + C_sh) by ring, add_div]]
    exact add_le_add h1 h2
  have hD_pos : 0 < (k : ℝ) ^ 2 * 3 * Real.exp (3 * Y) * h3 / 2 := by positivity
  have halg : (k : ℝ) ^ 2 * (3 * C_Q * ((9 / 10 : ℝ) ^ Y * Real.exp (3 * Y))) +
      (64 / 100 : ℝ) * ((k : ℝ) ^ 2 / 2) *
        ((3 * h3 + 3 * C_tail * Real.exp 1 * (1 / 2 : ℝ) ^ Y +
          C_sh * (Y / (m : ℝ))) * Real.exp (3 * Y)) =
      ((64 / 100 : ℝ) +
        (2 * C_Q * (9 / 10 : ℝ) ^ Y / h3 +
          (64 / 100 : ℝ) * ((3 * C_tail * Real.exp 1 * (1 / 2 : ℝ) ^ Y +
            C_sh * (Y / (m : ℝ))) / (3 * h3)))) *
        ((k : ℝ) ^ 2 * 3 * Real.exp (3 * Y) * h3 / 2) := by
    field_simp [hh3.ne']; ring
  exact hstep1.trans
    (halg.trans_le (mul_le_mul_of_nonneg_right (add_le_add_right h_err_bound _) hD_pos.le))

/-- Over `ZMod 3`, the binomial-twisted `polyQ` sum does not satisfy the asymptotic
`k ^ (q - 1) * q * exp (q * Y) * h(q) / (q - 1)! * (1 + o(1))` uniformly for
`9 * log n ≤ k ≤ n / 2` when `k / log n` is held bounded (here `k = ⌈9 * log n⌉₊`). -/
theorem not_twisted_polyQ_sum_asymptotic_without_xi_tendsto :
    ¬ ∀ η > 0, ∀ᶠ n : ℕ in Filter.atTop, ∀ k : ℕ,
      9 * Real.log (n : ℝ) ≤ (k : ℝ) → (k : ℝ) ≤ (n : ℝ) / 2 →
        |(∑ j ∈ Finset.Icc 1
              ⌊Real.exp 1 * (Nat.card (ZMod 3) : ℝ) * Real.log ((n - k : ℕ) : ℝ)⌋₊,
            ((k - j + Nat.card (ZMod 3) - 1).choose (Nat.card (ZMod 3) - 1) : ℝ) *
              (Nat.card (ZMod 3) : ℝ) ^ j * polyQ (ZMod 3) j (Real.log ((n - k : ℕ) : ℝ))) /
          ((k : ℝ) ^ (Nat.card (ZMod 3) - 1) * (Nat.card (ZMod 3) : ℝ) *
            Real.exp ((Nat.card (ZMod 3) : ℝ) * Real.log ((n - k : ℕ) : ℝ)) *
            realRootFreeEulerH (ZMod 3) (Nat.card (ZMod 3) : ℝ) /
            (((Nat.card (ZMod 3) - 1).factorial : ℝ))) - 1| ≤ η := by
  intro hall
  have hcard : Nat.card (ZMod 3) = 3 := Nat.card_zmod 3
  have hcard_r : (Nat.card (ZMod 3) : ℝ) = 3 := by exact_mod_cast hcard
  have hq3 : 2 < Nat.card (ZMod 3) := by omega
  obtain ⟨N_ev, hEv⟩ := Filter.eventually_atTop.mp (hall (1 / 10) (by norm_num))
  obtain ⟨C_Q, hCQ_pos, hCQ⟩ := exists_abs_polyQ_le (ZMod 3) hq3
  obtain ⟨C_a, hCa_pos, hCa⟩ :=
    exists_norm_iteratedDeriv_rootFreeEulerH_div_factorial_le (ZMod 3) hq3
  obtain ⟨C_sh, hCsh_pos, hCsh⟩ := exists_rootFreeMonicOmegaCount_shift_sub_le (ZMod 3) hq3
  set h3 : ℝ := realRootFreeEulerH (ZMod 3) 3
  have hh3_pos : 0 < h3 := by
    dsimp [h3]; rw [← hcard_r]
    exact realRootFreeEulerH_pos (by norm_num) (by rw [hcard_r]; norm_num)
  let a : ℕ → ℝ := fun i ↦ (iteratedDeriv i (rootFreeEulerH (ZMod 3)) 0).re / (i.factorial : ℝ)
  have ha_le : ∀ i : ℕ, |a i| ≤ C_a * (1 / (8.7 : ℝ)) ^ i := fun i ↦ by
    have h1 := hCa i; rw [hcard_r, show (2.9 : ℝ) * 3 = 8.7 by norm_num] at h1
    exact (abs_re_div_factorial_le (iteratedDeriv i (rootFreeEulerH (ZMod 3)) 0) i).trans h1
  have hts_c := hasSum_re_taylorSeries_rootFreeEulerH (F := ZMod 3) (r := 3)
    (by rw [hcard_r]; norm_num)
  have hts : HasSum (fun i : ℕ ↦ a i * (3 : ℝ) ^ i) h3 :=
    hts_c.congr_fun fun _ ↦ rfl
  set C_tail : ℝ := (29 / 19 : ℝ) * C_a
  have hCtail_pos : 0 < C_tail := by dsimp [C_tail]; positivity
  have hsum_a : ∀ R : ℕ, ∑ i ∈ Finset.range R, (3 : ℝ) ^ i * a i ≤
      h3 + C_tail * (1 / (2.9 : ℝ)) ^ R := fun R ↦ by
    have hmaj : Summable (fun k : ℕ ↦ C_a * (3 / 8.7 : ℝ) ^ (k + R)) :=
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 8.7)
        (by norm_num : (3 / 8.7 : ℝ) < 1)).mul_left (C_a * (3 / 8.7 : ℝ) ^ R)).congr
        fun k ↦ by rw [pow_add]; ring
    have hterm : ∀ k : ℕ, ‖a (k + R) * (3 : ℝ) ^ (k + R)‖ ≤ C_a * (3 / 8.7 : ℝ) ^ (k + R) :=
      fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ (k + R))]
        have h3pow : (1 / 8.7 : ℝ) ^ (k + R) * (3 : ℝ) ^ (k + R) = (3 / 8.7 : ℝ) ^ (k + R) := by
          rw [← mul_pow]; norm_num
        exact (mul_le_mul_of_nonneg_right (ha_le (k + R)) (by positivity)).trans_eq
          (by rw [mul_assoc, h3pow])
    have hsn := hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
    have htail : |h3 - ∑ i ∈ Finset.range R, (3 : ℝ) ^ i * a i| ≤
        C_tail * (1 / (2.9 : ℝ)) ^ R := by
      rw [show h3 - ∑ i ∈ Finset.range R, (3 : ℝ) ^ i * a i =
        ∑' k : ℕ, a (k + R) * (3 : ℝ) ^ (k + R) by
          have := hts.summable.sum_add_tsum_nat_add R
          rw [hts.tsum_eq] at this
          rw [show (∑ i ∈ Finset.range R, (3 : ℝ) ^ i * a i) =
            ∑ i ∈ Finset.range R, a i * (3 : ℝ) ^ i from
            Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
          linarith, ← Real.norm_eq_abs]
      refine (norm_tsum_le_tsum_norm hsn).trans ((hsn.tsum_le_tsum hterm hmaj).trans_eq ?_)
      rw [show (fun k : ℕ ↦ C_a * (3 / 8.7 : ℝ) ^ (k + R)) =
        fun k : ℕ ↦ (C_a * (3 / 8.7 : ℝ) ^ R) * (3 / 8.7 : ℝ) ^ k from funext fun k ↦ by
          rw [pow_add]; ring,
        tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      have h387 : (3 / 8.7 : ℝ) ^ R = (1 / (2.9 : ℝ)) ^ R := by norm_num
      rw [h387]; dsimp [C_tail]; ring
    linarith [(neg_le_abs _).trans htail]
  set U₀ : ℝ := max 50 ((100 * (3 * C_Q + 3 * C_tail + C_sh) / h3) ^ 2 + 1)
  set n : ℕ := max (N_ev + 1) (⌈Real.exp U₀⌉₊ + 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set u : ℝ := Real.log (n : ℝ)
  have hu_gt : U₀ < u := by
    dsimp [u]; rw [← Real.log_exp U₀]; refine Real.log_lt_log (Real.exp_pos _) ?_
    have h1 : ⌈Real.exp U₀⌉₊ + 1 ≤ n := le_max_right _ _
    exact (Nat.le_ceil _).trans_lt ((by push_cast; linarith :
      (⌈Real.exp U₀⌉₊ : ℝ) < ((⌈Real.exp U₀⌉₊ + 1 : ℕ) : ℝ)).trans_le (by exact_mod_cast h1))
  have hu50 : 50 < u := (le_max_left _ _).trans_lt hu_gt
  have hu_pos : 0 < u := by linarith
  set k : ℕ := ⌈9 * u⌉₊
  have hk_ge_9u : 9 * u ≤ (k : ℝ) := Nat.le_ceil _
  have hk_lt_9u1 : (k : ℝ) < 9 * u + 1 := Nat.ceil_lt_add_one (by positivity)
  have hk_le_half : (k : ℝ) ≤ (n : ℝ) / 2 := by
    have hexp_u : u ^ 2 / 2 ≤ Real.exp u := by
      have h := Real.sum_le_exp_of_nonneg hu_pos.le 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
      norm_num at h; linarith
    have hn_eq : (n : ℝ) = Real.exp u := (Real.exp_log hn_pos).symm
    nlinarith
  have hk_lt_n : k < n := by
    exact_mod_cast (hk_le_half.trans_lt (by linarith : (n : ℝ) / 2 < (n : ℝ)))
  set m : ℕ := n - k
  have hm_ge_half : (n : ℝ) / 2 ≤ (m : ℝ) := by
    dsimp [m]; rw [Nat.cast_sub hk_lt_n.le]; linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  set Y : ℝ := Real.log (m : ℝ)
  have hY_le_u : Y ≤ u := Real.log_le_log hm_pos (by exact_mod_cast Nat.sub_le n k)
  have hY_ge_u1 : u - 1 ≤ Y := by
    have h1 : Real.exp (u - 1) ≤ (m : ℝ) := by
      rw [Real.exp_sub, Real.exp_log hn_pos]
      have he2 : 2 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      exact (div_le_div_of_nonneg_left hn_pos.le zero_lt_two he2).trans hm_ge_half
    exact (Real.log_exp (u - 1)) ▸ Real.log_le_log (Real.exp_pos _) h1
  have hY49 : 49 < Y := by linarith
  have hY_pos : 0 < Y := by linarith
  set M : ℕ := ⌊3 * Real.exp 1 * Y⌋₊
  set L : ℕ := ⌊2 * Y⌋₊
  set D : ℝ := (k : ℝ) ^ 2 * 3 * Real.exp (3 * Y) * h3 / 2
  have hD_pos : 0 < D := by dsimp [D]; positivity
  set S : ℝ := ∑ j ∈ Finset.Icc 1 M,
    ((k - j + 2).choose 2 : ℝ) * (3 : ℝ) ^ j * polyQ (ZMod 3) j Y
  have hspec : |S / D - 1| ≤ 1 / 10 := by
    have h0 := hEv n (by omega) k hk_ge_9u hk_le_half
    rw [hcard] at h0
    simp only [Nat.cast_ofNat, mul_comm (Real.exp 1) 3,
      show ∀ x, k - x + 3 - 1 = k - x + 2 by intro x; omega,
      show 3 - 1 = 2 by omega, Nat.factorial_two] at h0
    exact h0
  have hS_le : S ≤ (64 / 100 + 20 * (C_Q + C_tail + C_sh) / (h3 * Y)) * D :=
    twisted_polyQ_sum_zmod_three_le hY49 hCQ_pos hCtail_pos hCsh_pos hh3_pos hm_pos
      (Real.exp_log hm_pos).le (by linarith) (by linarith)
      (Nat.floor_le (by positivity)) (Nat.sub_one_lt_floor _)
      (Nat.floor_le (by positivity)) (Nat.sub_one_lt_floor _)
      (fun j hj1 hj3e ↦ hCQ Y hY_pos.le j hj1 (by rw [hcard_r]; linarith))
      hsum_a
      (fun j hj3e ↦ by
        have hsh := hCsh (m + k) k (by omega) j (by
          rw [show m + k - k = m by omega, hcard_r]; linarith)
        rw [show m + k - k = m by omega, show m + k + j - k = m + j by omega, hcard_r] at hsh
        change |(rootFreeMonicOmegaCount (ZMod 3) (m + j) j : ℝ) -
            (3 : ℝ) ^ (m + j) / (m : ℝ) * polyQ (ZMod 3) j Y| ≤
          C_sh * ((3 : ℝ) ^ (m + j) / (m : ℝ)) *
            (Y ^ (j + 1) / ((j.factorial : ℝ) * (m : ℝ))) at hsh
        have hnn : (0 : ℝ) ≤ (rootFreeMonicOmegaCount (ZMod 3) (m + j) j : ℝ) := Nat.cast_nonneg _
        have h1 := (le_abs_self _).trans hsh
        have h2 : (3 : ℝ) ^ (m + j) / (m : ℝ) * (-polyQ (ZMod 3) j Y) ≤
            (3 : ℝ) ^ (m + j) / (m : ℝ) *
              (C_sh * (Y ^ (j + 1) / ((j.factorial : ℝ) * (m : ℝ)))) := by
          rw [mul_neg]
          have h3' : -((3 : ℝ) ^ (m + j) / (m : ℝ) * polyQ (ZMod 3) j Y) ≤
              C_sh * ((3 : ℝ) ^ (m + j) / (m : ℝ)) *
                (Y ^ (j + 1) / ((j.factorial : ℝ) * (m : ℝ))) := by linarith
          linarith [show C_sh * ((3 : ℝ) ^ (m + j) / (m : ℝ)) *
              (Y ^ (j + 1) / ((j.factorial : ℝ) * (m : ℝ))) =
            (3 : ℝ) ^ (m + j) / (m : ℝ) *
              (C_sh * (Y ^ (j + 1) / ((j.factorial : ℝ) * (m : ℝ)))) by ring]
        linarith [le_of_mul_le_mul_left h2 (by positivity : 0 < (3 : ℝ) ^ (m + j) / (m : ℝ))])
  have hY_large : 100 * (C_Q + C_tail + C_sh) < h3 * Y := by
    have h1 : 100 * (3 * C_Q + 3 * C_tail + C_sh) / h3 < Y := by
      have hU : (100 * (3 * C_Q + 3 * C_tail + C_sh) / h3) ^ 2 + 1 < u :=
        (le_max_right _ _).trans_lt hu_gt
      have hsq : (100 * (3 * C_Q + 3 * C_tail + C_sh) / h3) ^ 2 < Y ^ 2 := by nlinarith
      nlinarith [show 0 ≤ 100 * (3 * C_Q + 3 * C_tail + C_sh) / h3 by positivity]
    have h2 : 100 * (3 * C_Q + 3 * C_tail + C_sh) < h3 * Y := by
      linarith [(div_lt_iff₀ hh3_pos).mp h1]
    linarith
  have herr_lt : 20 * (C_Q + C_tail + C_sh) / (h3 * Y) < 1 / 5 := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  have hSD_le : S / D ≤ 64 / 100 + 20 * (C_Q + C_tail + C_sh) / (h3 * Y) :=
    (div_le_iff₀ hD_pos).mpr hS_le
  linarith [(neg_le_abs _).trans hspec]

/-- Over `ZMod 3`, the binomial-twisted `polyQ` sum does not satisfy the asymptotic
`k ^ (q - 1) * q * exp (q * Y) * h(q) / (q - 1)! * (1 + o(1))` across
`√(log n) * log n ≤ k < n` when no upper bound `k ≤ n / B` ($B \ge 2$) keeps `n - k → ∞`. -/
theorem not_twisted_polyQ_sum_asymptotic_without_upper_bound :
    ¬ ∀ η > 0, ∀ᶠ n : ℕ in Filter.atTop, ∀ k : ℕ,
      Real.sqrt (Real.log (n : ℝ)) * Real.log (n : ℝ) ≤ (k : ℝ) → k < n →
        |(∑ j ∈ Finset.Icc 1
              ⌊Real.exp 1 * (Nat.card (ZMod 3) : ℝ) * Real.log ((n - k : ℕ) : ℝ)⌋₊,
            ((k - j + Nat.card (ZMod 3) - 1).choose (Nat.card (ZMod 3) - 1) : ℝ) *
              (Nat.card (ZMod 3) : ℝ) ^ j * polyQ (ZMod 3) j (Real.log ((n - k : ℕ) : ℝ))) /
          ((k : ℝ) ^ (Nat.card (ZMod 3) - 1) * (Nat.card (ZMod 3) : ℝ) *
            Real.exp ((Nat.card (ZMod 3) : ℝ) * Real.log ((n - k : ℕ) : ℝ)) *
            realRootFreeEulerH (ZMod 3) (Nat.card (ZMod 3) : ℝ) /
            (((Nat.card (ZMod 3) - 1).factorial : ℝ))) - 1| ≤ η := by
  intro hall
  obtain ⟨N_ev, hEv⟩ := Filter.eventually_atTop.mp (hall (1 / 2) (by norm_num))
  set n : ℕ := max N_ev 10000
  have hn_ge : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N_ev 10000
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlog_qtr : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ))
    rw [Real.log_rpow hn_pos] at h1; linarith
  have hlog_sq : Real.log (n : ℝ) ^ 2 ≤ 16 * Real.sqrt (n : ℝ) :=
    (pow_le_pow_left₀ hlog_pos.le hlog_qtr 2).trans_eq <| by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hn_pos.le,
        show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]; norm_num
  have h100 : (100 : ℝ) ≤ Real.sqrt (n : ℝ) :=
    (Real.le_sqrt (by norm_num) hn_pos.le).mpr (by linarith)
  have hlog_gt1 : 1 < Real.log (n : ℝ) := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hsq_le : Real.sqrt (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
    nlinarith [Real.sq_sqrt hlog_pos.le, Real.one_le_sqrt.mpr hlog_gt1.le]
  set k : ℕ := n - 1
  have hkn : k < n := by omega
  have hk_eq : (k : ℝ) = (n : ℝ) - 1 := by
    dsimp [k]; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hk_lo : Real.sqrt (Real.log (n : ℝ)) * Real.log (n : ℝ) ≤ (k : ℝ) := by
    rw [hk_eq]; nlinarith [Real.sq_sqrt hn_pos.le]
  have hspec := hEv n (le_max_left _ _) k hk_lo hkn
  have hsub : n - k = 1 := by omega
  rw [hsub] at hspec
  simp only [Nat.cast_one, Real.log_one, mul_zero, Nat.floor_zero,
    show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty, zero_div, zero_sub, abs_neg,
    abs_one] at hspec
  norm_num at hspec

end TwistedPolyQCounterexamples

end Papers.arxiv_2206_12743
