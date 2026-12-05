module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Burns, "Factorials and Legendre's
   three-square theorem: II", arXiv:2203.16469, https://arxiv.org/abs/2203.16469. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2203_16469.FourierTransfer

import all Papers.arxiv_2203_16469.FourierTransfer
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Asymptotic $\mathcal{O}(\sqrt{n})$ Bound for $\bar{S}(n)$ and $S(n)$

This module formalizes Section 5 of Rob Burns, *Factorials and Legendre's three-square
theorem: II* (`arXiv:2203.16469`), establishing uniform $\mathcal{O}(\sqrt{2^k})$ bounds on all
eight parity fibers $\bar{S}_{(x,y,z)}$, the binary shift lemmas of Hajdu and Papp, the shifted
dyadic interval estimate, and the main asymptotic theorem
$\bar{S}(n) = n / 8 + \mathcal{O}(\sqrt{n})$.

## Main declarations

- `Papers.arxiv_2203_16469.sbarTripleCount0_two_pow_sq_bound`,
  `Papers.arxiv_2203_16469.sbarTripleCount0_three_mul_two_pow_sq_bound`,
  `Papers.arxiv_2203_16469.sbarTripleCount0_two_pow_bound`,
  `Papers.arxiv_2203_16469.sbarTripleCount0_three_mul_two_pow_bound`,
  `Papers.arxiv_2203_16469.sbarTripleCount_two_pow_bound`,
  `Papers.arxiv_2203_16469.sbarTripleCount_three_mul_two_pow_bound`,
  `Papers.arxiv_2203_16469.sbarTripleCount_two_pow_isBigO`,
  `Papers.arxiv_2203_16469.sbarTripleCount_three_mul_two_pow_isBigO`:
  uniform $\mathcal{O}(\sqrt{2^k})$ estimates for all eight parity fibers at $2^k$ and
  $3 \cdot 2^k$.
- `Papers.arxiv_2203_16469.sbarTripleIntervalCount_two_pow_bound`,
  `Papers.arxiv_2203_16469.sbarTripleIntervalCount_two_pow_succ_three_bound`,
  `Papers.arxiv_2203_16469.sbarTripleIntervalCount_three_quarter_bound`,
  `Papers.arxiv_2203_16469.errata_sbarsubreg_third_line`:
  dyadic subinterval bounds and a disproof of the typo $2^k / 8$ in the third line of the source
  subinterval display.
- `Papers.arxiv_2203_16469.lemma_hp3_1`, `Papers.arxiv_2203_16469.subregion`,
  `Papers.arxiv_2203_16469.lemma_hp3_3`,
  `Papers.arxiv_2203_16469.sbarIntervalCount_shifted_two_pow_bound`,
  `Papers.arxiv_2203_16469.errata_binary_decomp_t_bound_counterexample`:
  Hajdu–Papp Lemmas 3.1 and 3.3, the uniform shifted dyadic interval bound (Lemma 5.3), and a
  counterexample to the incidental remark $t < 2^{f_l}$ in the proof of Theorem 5.4.
- `Papers.arxiv_2203_16469.sbarCount_bound`,
  `Papers.arxiv_2203_16469.sbarCount_asymptotic`,
  `Papers.arxiv_2203_16469.sCount_asymptotic`:
  the explicit uniform bound $|\bar{S}(n) - n / 8| \le 48 \sqrt{n}$ and the asymptotic estimates
  $\bar{S}(n) = n / 8 + \mathcal{O}(\sqrt{n})$ and $S(n) = 7 n / 8 + \mathcal{O}(\sqrt{n})$.

## Source correspondence

- `factorial-Part2.tex`:
  - : `sbarTripleCount_two_pow_bound`, `sbarTripleCount_three_mul_two_pow_bound`,
    `sbarTripleCount_two_pow_isBigO`, `sbarTripleCount_three_mul_two_pow_isBigO`.
  - , : `sbarTripleIntervalCount_two_pow_bound`,
    `sbarTripleIntervalCount_two_pow_succ_three_bound`,
    `sbarTripleIntervalCount_three_quarter_bound`.
  - : `lemma_hp3_1`.
  - , : `subregion`, `lemma_hp3_3`.
  - : `sbarIntervalCount_shifted_two_pow_bound`.
  - Main theorem of Section 5: `sbarCount_bound`, `sbarCount_asymptotic`, `sCount_asymptotic`.

## Formalization Notes

- In the third line of , the paper prints
  $\bar{S}_{(x,y,z)}(3 \cdot 2^{k-2}, 2^k) = \frac{1}{8} 2^k + \mathcal{O}(\sqrt{2^k})$ instead of
  $\frac{1}{8} 2^{k-2} + \mathcal{O}(\sqrt{2^k})$ (the author corrects this to $2^{k-2} / 8$ in
  ). Disproved in `errata_sbarsubreg_third_line`.
- In the proof of the final theorem of Section 5, the paper writes that the odd prefix $t$ in
  $\bar{S}(t \cdot 2^{f_l}, t \cdot 2^{f_l} + 2^{f_{l+1}})$ satisfies $t < 2^{f_l}$ to invoke
  ; this fails whenever $f_1 \ge 2 f_l$ (witnessed by
  `errata_binary_decomp_t_bound_counterexample`), while `sbarIntervalCount_shifted_two_pow_bound`
  holds uniformly for all $t \in \mathbb{N}$ without any upper bound on $t$.
-/

public section

namespace Papers.arxiv_2203_16469

/-! ### Uniform $\mathcal{O}(\sqrt{2^k})$ bounds for all eight parity fibers -/

section FiberBounds

private lemma base_two_pow_sq_bound_decide :
    ∀ t : Bool × Bool × Bool, ∀ r : Fin 24,
      (sbarTripleCount0TwoPowEval t (r.val + 2) - 2 ^ (r.val + 2)) ^ 2 ≤
        256 * 2 ^ (r.val + 2) := by
  decide

private lemma base_three_mul_two_pow_sq_bound_decide :
    ∀ t : Bool × Bool × Bool, ∀ r : Fin 24,
      (sbarTripleCount0ThreeTwoPowEval t (r.val + 2) - 3 * 2 ^ (r.val + 2)) ^ 2 ≤
        256 * 2 ^ (r.val + 2) := by
  decide

/-- Uniform integer squared-error bound on $[0, 2^k)$ for every parity fiber and all $k \ge 2$:
$(8 \bar{S}^0_{(x,y,z)}(2^k) - 2^k)^2 \le 256 \cdot 2^k$. -/
theorem sbarTripleCount0_two_pow_sq_bound (t : ZMod 2 × ZMod 2 × ZMod 2) {k : ℕ} (hk : 2 ≤ k) :
    (8 * (sbarTripleCount0 t (2 ^ k) : ℤ) - 2 ^ k) ^ 2 ≤ 256 * 2 ^ k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hrec : ∀ q : ℕ, ∀ r : Fin 24,
      (8 * (sbarTripleCount0 t (2 ^ (24 * q + r.val + 2)) : ℤ) - 2 ^ (24 * q + r.val + 2)) ^ 2 ≤
        256 * 2 ^ (24 * q + r.val + 2) := by
    intro q
    induction q with
    | zero =>
        intro r
        simp only [mul_zero, zero_add]
        rw [eight_mul_sbarTripleCount0_two_pow_eq_eval t (by omega)]
        exact base_two_pow_sq_bound_decide (tripleToBool t) r
    | succ q ih =>
        intro r
        have hexp : 24 * (q + 1) + r.val + 2 = (24 * q + r.val + 2) + 24 := by omega
        rw [hexp, sbarTripleCount0_two_pow_add_24 t (by omega), mul_pow]
        have hsq : (4096 : ℤ) ^ 2 = (2 : ℤ) ^ 24 := by decide
        have hpow : (2 : ℤ) ^ (24 * q + r.val + 2 + 24) =
            (2 : ℤ) ^ 24 * (2 : ℤ) ^ (24 * q + r.val + 2) := by
          rw [pow_add, mul_comm]
        rw [hsq, hpow]
        calc
          (2 : ℤ) ^ 24 * (8 * (sbarTripleCount0 t (2 ^ (24 * q + r.val + 2)) : ℤ) -
              2 ^ (24 * q + r.val + 2)) ^ 2
            ≤ (2 : ℤ) ^ 24 * (256 * 2 ^ (24 * q + r.val + 2)) :=
              mul_le_mul_of_nonneg_left (ih r) (by decide)
          _ = 256 * (2 ^ 24 * 2 ^ (24 * q + r.val + 2)) := by ring
  have hm : m = 24 * (m / 24) + m % 24 := (Nat.div_add_mod m 24).symm
  simpa only [← hm] using hrec (m / 24) ⟨m % 24, Nat.mod_lt m (by decide)⟩

/-- Uniform integer squared-error bound on $[0, 3 \cdot 2^k)$ for every parity fiber and all
$k \ge 2$: $(8 \bar{S}^0_{(x,y,z)}(3 \cdot 2^k) - 3 \cdot 2^k)^2 \le 256 \cdot 2^k$. -/
theorem sbarTripleCount0_three_mul_two_pow_sq_bound (t : ZMod 2 × ZMod 2 × ZMod 2) {k : ℕ}
    (hk : 2 ≤ k) :
    (8 * (sbarTripleCount0 t (3 * 2 ^ k) : ℤ) - 3 * 2 ^ k) ^ 2 ≤ 256 * 2 ^ k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hrec : ∀ q : ℕ, ∀ r : Fin 24,
      (8 * (sbarTripleCount0 t (3 * 2 ^ (24 * q + r.val + 2)) : ℤ) -
          3 * 2 ^ (24 * q + r.val + 2)) ^ 2 ≤
        256 * 2 ^ (24 * q + r.val + 2) := by
    intro q
    induction q with
    | zero =>
        intro r
        simp only [mul_zero, zero_add]
        rw [eight_mul_sbarTripleCount0_three_mul_two_pow_eq_eval t (by omega)]
        exact base_three_mul_two_pow_sq_bound_decide (tripleToBool t) r
    | succ q ih =>
        intro r
        have hexp : 24 * (q + 1) + r.val + 2 = (24 * q + r.val + 2) + 24 := by omega
        rw [hexp, sbarTripleCount0_three_mul_two_pow_add_24 t (by omega), mul_pow]
        have hsq : (4096 : ℤ) ^ 2 = (2 : ℤ) ^ 24 := by decide
        have hpow : (2 : ℤ) ^ (24 * q + r.val + 2 + 24) =
            (2 : ℤ) ^ 24 * (2 : ℤ) ^ (24 * q + r.val + 2) := by
          rw [pow_add, mul_comm]
        rw [hsq, hpow]
        calc
          (2 : ℤ) ^ 24 * (8 * (sbarTripleCount0 t (3 * 2 ^ (24 * q + r.val + 2)) : ℤ) -
              3 * 2 ^ (24 * q + r.val + 2)) ^ 2
            ≤ (2 : ℤ) ^ 24 * (256 * 2 ^ (24 * q + r.val + 2)) :=
              mul_le_mul_of_nonneg_left (ih r) (by decide)
          _ = 256 * (2 ^ 24 * 2 ^ (24 * q + r.val + 2)) := by ring
  have hm : m = 24 * (m / 24) + m % 24 := (Nat.div_add_mod m 24).symm
  simpa only [← hm] using hrec (m / 24) ⟨m % 24, Nat.mod_lt m (by decide)⟩

private lemma sbarTripleCount0_le (t : ZMod 2 × ZMod 2 × ZMod 2) (n : ℕ) :
    sbarTripleCount0 t n ≤ n := by
  rw [sbarTripleCount0_def]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)

private lemma real_abs_le_two_sqrt_of_sq_bound {a b c : ℝ} (hc : 0 ≤ c)
    (hsq : (8 * a - b) ^ 2 ≤ 256 * c) :
    |a - b / 8| ≤ 2 * Real.sqrt c := by
  have hsq' : (a - b / 8) ^ 2 ≤ (2 * Real.sqrt c) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc]
    linarith
  have habs := Real.abs_le_sqrt hsq'
  rwa [Real.sqrt_sq (by positivity)] at habs

/-- Uniform real bound on $[0, 2^k)$ for every parity fiber and all $k \in \mathbb{N}$:
$|\bar{S}^0_{(x,y,z)}(2^k) - 2^k / 8| \le 2 \sqrt{2^k}$. -/
theorem sbarTripleCount0_two_pow_bound (t : ZMod 2 × ZMod 2 × ZMod 2) (k : ℕ) :
    |(sbarTripleCount0 t (2 ^ k) : ℝ) - (2 ^ k : ℝ) / 8| ≤ 2 * Real.sqrt (2 ^ k) := by
  by_cases hk : 2 ≤ k
  · have hsqR : (8 * (sbarTripleCount0 t (2 ^ k) : ℝ) - (2 ^ k : ℝ)) ^ 2 ≤
        256 * (2 ^ k : ℝ) := by
      exact_mod_cast sbarTripleCount0_two_pow_sq_bound t hk
    exact real_abs_le_two_sqrt_of_sq_bound (by positivity) hsqR
  · have hle : (sbarTripleCount0 t (2 ^ k) : ℝ) ≤ (2 ^ k : ℝ) := by
      exact_mod_cast sbarTripleCount0_le t (2 ^ k)
    have h0 : (0 : ℝ) ≤ (sbarTripleCount0 t (2 ^ k) : ℝ) := Nat.cast_nonneg _
    have h1 : (1 : ℝ) ≤ Real.sqrt (2 ^ k) := by
      rw [Real.one_le_sqrt]
      exact_mod_cast Nat.one_le_pow k 2 (by decide)
    have hpow : (2 ^ k : ℝ) ≤ 2 := by
      have hk1 : k ≤ 1 := by omega
      have hnat : 2 ^ k ≤ 2 := by interval_cases k <;> decide
      exact_mod_cast hnat
    rw [abs_le]
    constructor <;> linarith

/-- Uniform real bound on $[0, 3 \cdot 2^k)$ for every parity fiber and all $k \in \mathbb{N}$:
$|\bar{S}^0_{(x,y,z)}(3 \cdot 2^k) - 3 \cdot 2^k / 8| \le 2 \sqrt{2^k}$. -/
theorem sbarTripleCount0_three_mul_two_pow_bound (t : ZMod 2 × ZMod 2 × ZMod 2) (k : ℕ) :
    |(sbarTripleCount0 t (3 * 2 ^ k) : ℝ) - 3 * (2 ^ k : ℝ) / 8| ≤ 2 * Real.sqrt (2 ^ k) := by
  by_cases hk : 2 ≤ k
  · have hsqR : (8 * (sbarTripleCount0 t (3 * 2 ^ k) : ℝ) - 3 * (2 ^ k : ℝ)) ^ 2 ≤
        256 * (2 ^ k : ℝ) := by
      exact_mod_cast sbarTripleCount0_three_mul_two_pow_sq_bound t hk
    exact real_abs_le_two_sqrt_of_sq_bound (by positivity) hsqR
  · have h0 : (0 : ℝ) ≤ (sbarTripleCount0 t (3 * 2 ^ k) : ℝ) := Nat.cast_nonneg _
    have hT : ∀ b0 b1 b2 : Fin 2,
        Theta (b0.val + 2 * (b1.val + 2 * b2.val)) =
          thetaOutput (thetaStep (thetaStep (thetaStep .empty b0) b1) b2) := by
      intro b0 b1 b2
      have h := (thetaDFAO_output_eval [b0, b1, b2]).symm
      simpa [Nat.ofDigits_cons, Nat.ofDigits_nil, thetaDFAO.eval_cons,
        TauCeti.DFAO.evalFrom_cons, TauCeti.DFAO.evalFrom_nil] using h
    have h0v : Theta 0 = (0, 0, 0) := Theta_zero
    have h1v : Theta 1 = (0, 0, 0) := by
      simpa [thetaStep_empty, thetaStep_one, thetaStep_geTwo, thetaOutput_geTwo,
        boolToZMod2_def] using hT 1 0 0
    have h2v : Theta 2 = (1, 0, 0) := by
      simpa [thetaStep_empty, thetaStep_one, thetaStep_geTwo, thetaOutput_geTwo,
        boolToZMod2_def] using hT 0 1 0
    have h3v : Theta 3 = (1, 1, 0) := by
      simpa [thetaStep_empty, thetaStep_one, thetaStep_geTwo, thetaOutput_geTwo,
        boolToZMod2_def] using hT 1 1 0
    have h4v : Theta 4 = (1, 1, 0) := by
      simpa [thetaStep_empty, thetaStep_one, thetaStep_geTwo, thetaOutput_geTwo,
        boolToZMod2_def] using hT 0 0 1
    have h5v : Theta 5 = (1, 0, 1) := by
      simpa [thetaStep_empty, thetaStep_one, thetaStep_geTwo, thetaOutput_geTwo,
        boolToZMod2_def] using hT 1 0 1
    have hk1 : k ≤ 1 := by omega
    interval_cases k
    · have hcard : sbarTripleCount0 t 3 ≤ 2 := by
        rw [sbarTripleCount0_def, Finset.card_filter, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0v, h1v,
          h2v]
        rcases t with ⟨x, y, z⟩
        fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
      have hcardR : (sbarTripleCount0 t 3 : ℝ) ≤ 2 := by exact_mod_cast hcard
      norm_num at h0 ⊢
      rw [abs_le]
      constructor <;> linarith
    · have hcard : sbarTripleCount0 t 6 ≤ 2 := by
        rw [sbarTripleCount0_def, Finset.card_filter, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0v, h1v,
          h2v, h3v, h4v, h5v]
        rcases t with ⟨x, y, z⟩
        fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
      have hcardR : (sbarTripleCount0 t 6 : ℝ) ≤ 2 := by exact_mod_cast hcard
      have hsq2 : (1 : ℝ) < Real.sqrt 2 := Real.one_lt_sqrt_two
      norm_num at h0 ⊢
      rw [abs_le]
      constructor <;> linarith

private lemma abs_sbarTripleCount_sub_count0_le_one (t : ZMod 2 × ZMod 2 × ZMod 2) {n : ℕ}
    (hn : 1 ≤ n) :
    |(sbarTripleCount t n : ℝ) - (sbarTripleCount0 t n : ℝ)| ≤ 1 := by
  have h := sbarTripleCount_add_zero_eq_sbarTripleCount0_add_end t hn
  have hR : (sbarTripleCount t n : ℝ) + (if Theta 0 = t then (1 : ℝ) else 0) =
      (sbarTripleCount0 t n : ℝ) + (if Theta n = t then (1 : ℝ) else 0) := by
    have h' : ((sbarTripleCount t n + if Theta 0 = t then 1 else 0 : ℕ) : ℝ) =
        ((sbarTripleCount0 t n + if Theta n = t then 1 else 0 : ℕ) : ℝ) := by
      exact_mod_cast h
    simpa [Nat.cast_add, apply_ite Nat.cast] using h'
  have hdiff : (sbarTripleCount t n : ℝ) - (sbarTripleCount0 t n : ℝ) =
      (if Theta n = t then (1 : ℝ) else 0) - (if Theta 0 = t then (1 : ℝ) else 0) := by
    linarith
  rw [hdiff]
  split_ifs <;> norm_num

/-- Uniform real bound on $[1, 2^k]$ for every parity fiber and all $k \in \mathbb{N}$:
$|\bar{S}_{(x,y,z)}(2^k) - 2^k / 8| \le 3 \sqrt{2^k}$. -/
theorem sbarTripleCount_two_pow_bound (t : ZMod 2 × ZMod 2 × ZMod 2) (k : ℕ) :
    |(sbarTripleCount t (2 ^ k) : ℝ) - (2 ^ k : ℝ) / 8| ≤ 3 * Real.sqrt (2 ^ k) := by
  have h0 := sbarTripleCount0_two_pow_bound t k
  have hdiff := abs_sbarTripleCount_sub_count0_le_one t (Nat.one_le_pow k 2 (by decide))
  have h1 : (1 : ℝ) ≤ Real.sqrt (2 ^ k) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast Nat.one_le_pow k 2 (by decide)
  have htri : |(sbarTripleCount t (2 ^ k) : ℝ) - (2 ^ k : ℝ) / 8| ≤
      |(sbarTripleCount t (2 ^ k) : ℝ) - (sbarTripleCount0 t (2 ^ k) : ℝ)| +
        |(sbarTripleCount0 t (2 ^ k) : ℝ) - (2 ^ k : ℝ) / 8| := by
    simpa [sub_add_sub_cancel] using abs_add_le
      ((sbarTripleCount t (2 ^ k) : ℝ) - (sbarTripleCount0 t (2 ^ k) : ℝ))
      ((sbarTripleCount0 t (2 ^ k) : ℝ) - (2 ^ k : ℝ) / 8)
  linarith

/-- Uniform real bound on $[1, 3 \cdot 2^k]$ for every parity fiber and all $k \in \mathbb{N}$:
$|\bar{S}_{(x,y,z)}(3 \cdot 2^k) - 3 \cdot 2^k / 8| \le 3 \sqrt{2^k}$. -/
theorem sbarTripleCount_three_mul_two_pow_bound (t : ZMod 2 × ZMod 2 × ZMod 2) (k : ℕ) :
    |(sbarTripleCount t (3 * 2 ^ k) : ℝ) - 3 * (2 ^ k : ℝ) / 8| ≤ 3 * Real.sqrt (2 ^ k) := by
  have h0 := sbarTripleCount0_three_mul_two_pow_bound t k
  have hpos : 1 ≤ 3 * 2 ^ k := by
    have := Nat.one_le_pow k 2 (by decide)
    omega
  have hdiff := abs_sbarTripleCount_sub_count0_le_one t hpos
  have h1 : (1 : ℝ) ≤ Real.sqrt (2 ^ k) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast Nat.one_le_pow k 2 (by decide)
  have htri : |(sbarTripleCount t (3 * 2 ^ k) : ℝ) - 3 * (2 ^ k : ℝ) / 8| ≤
      |(sbarTripleCount t (3 * 2 ^ k) : ℝ) - (sbarTripleCount0 t (3 * 2 ^ k) : ℝ)| +
        |(sbarTripleCount0 t (3 * 2 ^ k) : ℝ) - 3 * (2 ^ k : ℝ) / 8| := by
    simpa [sub_add_sub_cancel] using abs_add_le
      ((sbarTripleCount t (3 * 2 ^ k) : ℝ) - (sbarTripleCount0 t (3 * 2 ^ k) : ℝ))
      ((sbarTripleCount0 t (3 * 2 ^ k) : ℝ) - 3 * (2 ^ k : ℝ) / 8)
  linarith

/-- Asymptotic estimate for every parity fiber on dyadic prefixes:
$\bar{S}_{(x,y,z)}(2^k) = 2^k / 8 + \mathcal{O}(\sqrt{2^k})$. -/
theorem sbarTripleCount_two_pow_isBigO (t : ZMod 2 × ZMod 2 × ZMod 2) :
    (fun k : ℕ ↦ (sbarTripleCount t (2 ^ k) : ℝ) - (2 ^ k : ℝ) / 8) =O[Filter.atTop]
      (fun k : ℕ ↦ Real.sqrt (2 ^ k)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨3, Filter.Eventually.of_forall fun k ↦ ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact sbarTripleCount_two_pow_bound t k

/-- Asymptotic estimate for every parity fiber on $3 \cdot 2^k$ prefixes:
$\bar{S}_{(x,y,z)}(3 \cdot 2^k) = 3 \cdot 2^k / 8 + \mathcal{O}(\sqrt{2^k})$. -/
theorem sbarTripleCount_three_mul_two_pow_isBigO (t : ZMod 2 × ZMod 2 × ZMod 2) :
    (fun k : ℕ ↦ (sbarTripleCount t (3 * 2 ^ k) : ℝ) - 3 * (2 ^ k : ℝ) / 8) =O[Filter.atTop]
      (fun k : ℕ ↦ Real.sqrt (2 ^ k)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨3, Filter.Eventually.of_forall fun k ↦ ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact sbarTripleCount_three_mul_two_pow_bound t k

private lemma sbarTripleIntervalCount_cast_eq_sub (t : ZMod 2 × ZMod 2 × ZMod 2) {m n : ℕ}
    (hmn : m ≤ n) :
    (sbarTripleIntervalCount t m n : ℝ) =
      (sbarTripleCount t n : ℝ) - (sbarTripleCount t m : ℝ) := by
  have h := sbarTripleIntervalCount_add_sbarTripleIntervalCount t (Nat.zero_le m) hmn
  rw [sbarTripleIntervalCount_zero, sbarTripleIntervalCount_zero] at h
  have hR : (sbarTripleCount t m : ℝ) + (sbarTripleIntervalCount t m n : ℝ) =
      (sbarTripleCount t n : ℝ) := by
    exact_mod_cast h
  linarith

/-- Uniform bound on $(2^k, 2^{k+1}]$ for every parity fiber:
$|\bar{S}_{(x,y,z)}(2^k, 2^{k+1}) - 2^k / 8| \le 8 \sqrt{2^k}$. -/
theorem sbarTripleIntervalCount_two_pow_bound (t : ZMod 2 × ZMod 2 × ZMod 2) (k : ℕ) :
    |(sbarTripleIntervalCount t (2 ^ k) (2 ^ (k + 1)) : ℝ) - (2 ^ k : ℝ) / 8| ≤
      8 * Real.sqrt (2 ^ k) := by
  rw [sbarTripleIntervalCount_cast_eq_sub t (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))]
  have h1 := sbarTripleCount_two_pow_bound t (k + 1)
  have h2 := sbarTripleCount_two_pow_bound t k
  have hsq : Real.sqrt (2 ^ (k + 1) : ℝ) = Real.sqrt 2 * Real.sqrt (2 ^ k : ℝ) := by
    rw [pow_succ', Real.sqrt_mul (by norm_num)]
  have hmul : Real.sqrt 2 * Real.sqrt (2 ^ k : ℝ) ≤ (3 / 2) * Real.sqrt (2 ^ k : ℝ) :=
    mul_le_mul_of_nonneg_right Real.sqrt_two_lt_three_halves.le (Real.sqrt_nonneg _)
  have hpow : (2 ^ (k + 1) : ℝ) = 2 * (2 ^ k : ℝ) := by rw [pow_succ']
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [Real.sqrt_nonneg (2 ^ k : ℝ)]

/-- Uniform bound on $(2^{k+1}, 3 \cdot 2^k]$ for every parity fiber:
$|\bar{S}_{(x,y,z)}(2^{k+1}, 3 \cdot 2^k) - 2^k / 8| \le 8 \sqrt{2^k}$. -/
theorem sbarTripleIntervalCount_two_pow_succ_three_bound (t : ZMod 2 × ZMod 2 × ZMod 2) (k : ℕ) :
    |(sbarTripleIntervalCount t (2 ^ (k + 1)) (3 * 2 ^ k) : ℝ) - (2 ^ k : ℝ) / 8| ≤
      8 * Real.sqrt (2 ^ k) := by
  rw [sbarTripleIntervalCount_cast_eq_sub t (by rw [pow_succ']; omega)]
  have h1 := sbarTripleCount_three_mul_two_pow_bound t k
  have h2 := sbarTripleCount_two_pow_bound t (k + 1)
  have hsq : Real.sqrt (2 ^ (k + 1) : ℝ) = Real.sqrt 2 * Real.sqrt (2 ^ k : ℝ) := by
    rw [pow_succ', Real.sqrt_mul (by norm_num)]
  have hmul : Real.sqrt 2 * Real.sqrt (2 ^ k : ℝ) ≤ (3 / 2) * Real.sqrt (2 ^ k : ℝ) :=
    mul_le_mul_of_nonneg_right Real.sqrt_two_lt_three_halves.le (Real.sqrt_nonneg _)
  have hpow : (2 ^ (k + 1) : ℝ) = 2 * (2 ^ k : ℝ) := by rw [pow_succ']
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [Real.sqrt_nonneg (2 ^ k : ℝ)]

/-- Uniform bound on $(3 \cdot 2^{k-2}, 2^k]$ for every parity fiber and all $k \ge 2$:
$|\bar{S}_{(x,y,z)}(3 \cdot 2^{k-2}, 2^k) - 2^{k-2} / 8| \le 5 \sqrt{2^k}$. -/
theorem sbarTripleIntervalCount_three_quarter_bound (t : ZMod 2 × ZMod 2 × ZMod 2) {k : ℕ}
    (hk : 2 ≤ k) :
    |(sbarTripleIntervalCount t (3 * 2 ^ (k - 2)) (2 ^ k) : ℝ) - (2 ^ (k - 2) : ℝ) / 8| ≤
      5 * Real.sqrt (2 ^ k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [sbarTripleIntervalCount_cast_eq_sub t (by rw [pow_add]; omega)]
  have h1 := sbarTripleCount_two_pow_bound t (m + 2)
  have h2 := sbarTripleCount_three_mul_two_pow_bound t m
  have hsq : Real.sqrt (2 ^ (m + 2) : ℝ) = 2 * Real.sqrt (2 ^ m : ℝ) := by
    rw [pow_add, show (2 ^ 2 : ℝ) = 4 by norm_num, mul_comm, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hpow : (2 ^ (m + 2) : ℝ) = 4 * (2 ^ m : ℝ) := by rw [pow_add]; ring
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [Real.sqrt_nonneg (2 ^ m : ℝ)]

/-- Disproof of the typographical main term $2^k / 8$ for the top quarter interval:
$\bar{S}_{(x,y,z)}(3 \cdot 2^{k-2}, 2^k) - 2^k / 8$ is not $\mathcal{O}(\sqrt{2^k})$ because its
actual main term is $2^{k-2} / 8$, leaving a discrepancy of $\frac{3}{32} 2^k \gg \sqrt{2^k}$. -/
theorem errata_sbarsubreg_third_line (t : ZMod 2 × ZMod 2 × ZMod 2) :
    ¬ ((fun k : ℕ ↦ (sbarTripleIntervalCount t (3 * 2 ^ (k - 2)) (2 ^ k) : ℝ) - (2 ^ k : ℝ) / 8)
        =O[Filter.atTop] (fun k : ℕ ↦ Real.sqrt (2 ^ k))) := by
  intro hbigO
  rw [Asymptotics.isBigO_iff] at hbigO
  obtain ⟨C, hC⟩ := hbigO
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N, hN⟩ := hC
  obtain ⟨M, hM⟩ := exists_nat_gt (max (32 * (C + 5)) 0)
  let m : ℕ := max N (max 2 (2 * M))
  have hmN : N ≤ m := le_max_left _ _
  have hm2 : 2 ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hmM : 2 * M ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have hbound := hN m hmN
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hbound
  have htrue := sbarTripleIntervalCount_three_quarter_bound t hm2
  have hpow : (2 ^ m : ℝ) = 4 * (2 ^ (m - 2) : ℝ) := by
    have : m = (m - 2) + 2 := by omega
    conv_lhs => rw [this, pow_add]
    ring
  rw [abs_le] at hbound htrue
  have hsqrt_le : (M : ℝ) ≤ Real.sqrt (2 ^ m : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]
    have hM2 : M ^ 2 ≤ 2 ^ (2 * M) := by
      have h1 : M ≤ 2 ^ M := (Nat.lt_two_pow_self (n := M)).le
      calc
        M ^ 2 = M * M := by ring
        _ ≤ 2 ^ M * 2 ^ M := Nat.mul_le_mul h1 h1
        _ = 2 ^ (2 * M) := by rw [← pow_add, two_mul]
    exact_mod_cast hM2.trans (Nat.pow_le_pow_right (by decide) hmM)
  have hsq : Real.sqrt (2 ^ m : ℝ) * Real.sqrt (2 ^ m : ℝ) = (2 ^ m : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have hpos : 0 < Real.sqrt (2 ^ m : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hineq : (3 / 32 : ℝ) * (Real.sqrt (2 ^ m : ℝ) * Real.sqrt (2 ^ m : ℝ)) ≤
      (5 + C) * Real.sqrt (2 ^ m : ℝ) := by
    rw [hsq]
    linarith
  have hMgt : 32 * (C + 5) < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM
  nlinarith

end FiberBounds

/-! ### Binary-shift lemmas and dyadic subregions -/

section HajduPappLemmas

/-- Binary-shift additivity of $\gamma$ modulo $2$: for every $k \in \mathbb{N}$ and
$0 \le i < 2^k$,
$\gamma(t \cdot 2^k + i) \equiv \gamma(i) + \gamma(t \cdot 2^k) \pmod{2}$. -/
theorem lemma_hp3_1 {k t i : ℕ} (hi : i < 2 ^ k) :
    (gamma (t * 2 ^ k + i) : ZMod 2) = (gamma i : ZMod 2) + (gamma (t * 2 ^ k) : ZMod 2) := by
  rw [gamma_mul_two_pow_add t k i hi, Nat.cast_add]

/-- The four equal-sized quarter subregions $I_1, I_2, I_3, I_4$ of $[0, 2^s)$, indexed by
`j : Fin 4` (`j = 0, 1, 2, 3` corresponding to $I_1, I_2, I_3, I_4$). -/
def subregion (s : ℕ) (j : Fin 4) : Set ℕ :=
  {i | j.val * 2 ^ (s - 2) ≤ i ∧ i < (j.val + 1) * 2 ^ (s - 2)}

/-- Defining formula for `subregion`. -/
theorem subregion_def (s : ℕ) (j : Fin 4) :
    subregion s j = {i | j.val * 2 ^ (s - 2) ≤ i ∧ i < (j.val + 1) * 2 ^ (s - 2)} := by
  rfl

/-- Membership characterization for `subregion`. -/
@[simp, grind =]
theorem mem_subregion_iff {s : ℕ} {j : Fin 4} {i : ℕ} :
    i ∈ subregion s j ↔ j.val * 2 ^ (s - 2) ≤ i ∧ i < (j.val + 1) * 2 ^ (s - 2) := by
  rfl

private lemma bitWindow3_mul_two_pow_add_low {t k i m : ℕ} (hm : m + 2 < k) :
    bitWindow3 (t * 2 ^ k + i) m = bitWindow3 i m := by
  rw [bitWindow3_eq_div_mod_eight, bitWindow3_eq_div_mod_eight]
  have hpow : 2 ^ k = 2 ^ m * (8 * 2 ^ (k - m - 3)) := by
    have hk : k = m + 3 + (k - m - 3) := by omega
    conv_lhs => rw [hk, pow_add, pow_add]
    ring
  rw [hpow,
    show t * (2 ^ m * (8 * 2 ^ (k - m - 3))) = 2 ^ m * (8 * (t * 2 ^ (k - m - 3))) by ring,
    Nat.mul_add_div (Nat.two_pow_pos m), Nat.mul_add_mod]

private lemma bitWindow3_mul_two_pow_add_high {t k i m : ℕ} (hi : i < 2 ^ k) :
    bitWindow3 (t * 2 ^ k + i) (k + m) = bitWindow3 t m := by
  rw [bitWindow3_eq_div_mod_eight, bitWindow3_eq_div_mod_eight, pow_add,
    ← Nat.div_div_eq_div_mul, mul_comm t (2 ^ k), Nat.mul_add_div (Nat.two_pow_pos k),
    Nat.div_eq_of_lt hi, add_zero]

private lemma bitWindow3_mul_two_pow_add_top1 {t k i : ℕ} (hk : 2 ≤ k) (hi : i < 2 ^ k) :
    bitWindow3 (t * 2 ^ k + i) (k - 2) = (4 * (t % 2) + i / 2 ^ (k - 2)) % 8 := by
  rw [bitWindow3_eq_div_mod_eight]
  have hpow : 2 ^ k = 2 ^ (k - 2) * 4 := by
    have : k = (k - 2) + 2 := by omega
    conv_lhs => rw [this, pow_add]
    ring
  rw [hpow, show t * (2 ^ (k - 2) * 4) = 2 ^ (k - 2) * (4 * t) by ring,
    Nat.mul_add_div (Nat.two_pow_pos (k - 2))]
  have hdiv : i / 2 ^ (k - 2) < 4 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (k - 2))]
    omega
  omega

private lemma bitWindow3_mul_two_pow_add_top2 {t k i : ℕ} (hk : 2 ≤ k) (hi : i < 2 ^ k) :
    bitWindow3 (t * 2 ^ k + i) (k - 1) = (2 * (t % 4) + i / 2 ^ (k - 1)) % 8 := by
  rw [bitWindow3_eq_div_mod_eight]
  have hpow : 2 ^ k = 2 ^ (k - 1) * 2 := by
    have : k = (k - 1) + 1 := by omega
    conv_lhs => rw [this, pow_add]
    ring
  rw [hpow, show t * (2 ^ (k - 1) * 2) = 2 ^ (k - 1) * (2 * t) by ring,
    Nat.mul_add_div (Nat.two_pow_pos (k - 1))]
  have hdiv : i / 2 ^ (k - 1) < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (k - 1))]
    omega
  omega

private lemma div_subregion_eq {k i : ℕ} {j : Fin 4} (hi : i ∈ subregion k j) :
    i / 2 ^ (k - 2) = j.val := by
  have hpos : 0 < 2 ^ (k - 2) := Nat.two_pow_pos (k - 2)
  have h1 : j.val ≤ i / 2 ^ (k - 2) := (Nat.le_div_iff_mul_le hpos).mpr hi.1
  have h2 : i / 2 ^ (k - 2) < j.val + 1 := (Nat.div_lt_iff_lt_mul hpos).mpr hi.2
  omega

private lemma div_subregion_half_eq {k i : ℕ} {j : Fin 4} (hk : 2 ≤ k) (hi : i ∈ subregion k j) :
    i / 2 ^ (k - 1) = j.val / 2 := by
  rw [show k - 1 = (k - 2) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul, div_subregion_eq hi]

private lemma subregion_lt_two_pow {k i : ℕ} {j : Fin 4} (hk : 2 ≤ k) (hi : i ∈ subregion k j) :
    i < 2 ^ k := by
  have hpow : 2 ^ k = 4 * 2 ^ (k - 2) := by
    have : k = (k - 2) + 2 := by omega
    conv_lhs => rw [this, pow_add]
    ring
  exact lt_of_lt_of_le hi.2 (hpow ▸ Nat.mul_le_mul_right _ (by omega : j.val + 1 ≤ 4))

private lemma window_count_subregion (P : ℕ → Prop) [DecidablePred P]
    (t : ℕ) {k i : ℕ} {j : Fin 4} (hk : 2 ≤ k) (hi : i ∈ subregion k j) :
    let ind : ℕ → ℕ := fun w ↦ if P w then 1 else 0
    (∑ m ∈ Finset.range (k + (t + 1)), ind (bitWindow3 (t * 2 ^ k + i) m)) +
        ind j.val + ind (j.val / 2) =
      (∑ m ∈ Finset.range k, ind (bitWindow3 i m)) +
        (∑ m ∈ Finset.range (t + 1), ind (bitWindow3 t m)) +
        ind ((4 * (t % 2) + j.val) % 8) + ind ((2 * (t % 4) + j.val / 2) % 8) := by
  intro ind
  have hilt : i < 2 ^ k := subregion_lt_two_pow hk hi
  have hsplit : ∀ f : ℕ → ℕ, ∑ m ∈ Finset.range k, f m =
      (∑ m ∈ Finset.range (k - 2), f m) + f (k - 2) + f (k - 1) := by
    intro f
    have hk2 : k = (k - 2) + 2 := by omega
    conv_lhs => rw [hk2, Finset.sum_range_succ, Finset.sum_range_succ]
    rw [show k - 2 + 1 = k - 1 by omega]
  rw [Finset.sum_range_add, hsplit, hsplit]
  have hlow : ∑ m ∈ Finset.range (k - 2), ind (bitWindow3 (t * 2 ^ k + i) m) =
      ∑ m ∈ Finset.range (k - 2), ind (bitWindow3 i m) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' : m < k - 2 := Finset.mem_range.mp hm
    rw [bitWindow3_mul_two_pow_add_low (by omega)]
  have hhigh : ∑ m ∈ Finset.range (t + 1), ind (bitWindow3 (t * 2 ^ k + i) (k + m)) =
      ∑ m ∈ Finset.range (t + 1), ind (bitWindow3 t m) :=
    Finset.sum_congr rfl fun m _ ↦ by rw [bitWindow3_mul_two_pow_add_high hilt]
  have htop1 : bitWindow3 (t * 2 ^ k + i) (k - 2) = (4 * (t % 2) + j.val) % 8 := by
    rw [bitWindow3_mul_two_pow_add_top1 hk hilt, div_subregion_eq hi]
  have htop2 : bitWindow3 (t * 2 ^ k + i) (k - 1) = (2 * (t % 4) + j.val / 2) % 8 := by
    rw [bitWindow3_mul_two_pow_add_top2 hk hilt, div_subregion_half_eq hk hi]
  have hitop1 : bitWindow3 i (k - 2) = j.val := by
    rw [bitWindow3_eq_div_mod_eight, div_subregion_eq hi, Nat.mod_eq_of_lt (by omega)]
  have hitop2 : bitWindow3 i (k - 1) = j.val / 2 := by
    rw [bitWindow3_eq_div_mod_eight, div_subregion_half_eq hk hi, Nat.mod_eq_of_lt (by omega)]
  rw [hlow, hhigh, htop1, htop2, hitop1, hitop2]
  omega

private def deltaA3 (t : ℕ) (j : Fin 4) : ℕ :=
  let f : ℕ → ℕ := fun w ↦ if w = 3 ∨ w = 4 then 1 else 0
  alpha3 t + f ((4 * (t % 2) + j.val) % 8) + f ((2 * (t % 4) + j.val / 2) % 8) +
    f j.val + f (j.val / 2)

private def deltaA5 (t : ℕ) (j : Fin 4) : ℕ :=
  let f : ℕ → ℕ := fun w ↦ if w = 5 ∨ w = 6 then 1 else 0
  alpha5 t + f ((4 * (t % 2) + j.val) % 8) + f ((2 * (t % 4) + j.val / 2) % 8) +
    f j.val + f (j.val / 2)

private lemma zmod2_solve_add {a b c d e : ℕ} (h : a + b + c = d + e) :
    (a : ZMod 2) = (d : ZMod 2) + (e : ZMod 2) + (b : ZMod 2) + (c : ZMod 2) := by
  have hZ : (a : ZMod 2) + (b : ZMod 2) + (c : ZMod 2) = (d : ZMod 2) + (e : ZMod 2) := by
    have h' := congrArg (Nat.cast (R := ZMod 2)) h
    simpa [Nat.cast_add] using h'
  have h2 : ∀ x : ZMod 2, x + x = 0 := fun x ↦ by fin_cases x <;> decide
  calc
    (a : ZMod 2)
      = (a : ZMod 2) + ((b : ZMod 2) + (b : ZMod 2)) + ((c : ZMod 2) + (c : ZMod 2)) := by
          rw [h2, h2, add_zero, add_zero]
    _ = ((a : ZMod 2) + (b : ZMod 2) + (c : ZMod 2)) + (b : ZMod 2) + (c : ZMod 2) := by ring
    _ = (d : ZMod 2) + (e : ZMod 2) + (b : ZMod 2) + (c : ZMod 2) := by rw [hZ]

private lemma alpha3_zmod2_subregion (t : ℕ) {k i : ℕ} {j : Fin 4} (hk : 2 ≤ k)
    (hi : i ∈ subregion k j) :
    (alpha3 (t * 2 ^ k + i) : ZMod 2) = (alpha3 i : ZMod 2) + (deltaA3 t j : ZMod 2) := by
  have hilt : i < 2 ^ k := subregion_lt_two_pow hk hi
  have htlt : t < 2 ^ (t + 1) :=
    Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self t))
  have htotlt : t * 2 ^ k + i < 2 ^ (k + (t + 1)) := by
    rw [pow_add, mul_comm (2 ^ k) (2 ^ (t + 1))]
    have hmul : (t + 1) * 2 ^ k ≤ 2 ^ (t + 1) * 2 ^ k := Nat.mul_le_mul_right _ htlt
    have : t * 2 ^ k + i < (t + 1) * 2 ^ k := by rw [add_mul, one_mul]; omega
    exact lt_of_lt_of_le this hmul
  have hw := window_count_subregion (fun w ↦ w = 3 ∨ w = 4) t hk hi
  dsimp only at hw
  have h1 := alpha3_eq_card_range_of_lt htotlt
  have h2 := alpha3_eq_card_range_of_lt hilt
  have h3 := alpha3_eq_card_range_of_lt htlt
  rw [Finset.card_filter] at h1 h2 h3
  rw [← h1, ← h2, ← h3] at hw
  have hsol := zmod2_solve_add (by omega :
    alpha3 (t * 2 ^ k + i) + (if j.val = 3 ∨ j.val = 4 then 1 else 0) +
        (if j.val / 2 = 3 ∨ j.val / 2 = 4 then 1 else 0) =
      alpha3 i + (alpha3 t +
        (if (4 * (t % 2) + j.val) % 8 = 3 ∨ (4 * (t % 2) + j.val) % 8 = 4 then 1 else 0) +
        (if (2 * (t % 4) + j.val / 2) % 8 = 3 ∨ (2 * (t % 4) + j.val / 2) % 8 = 4 then 1 else 0)))
  dsimp only [deltaA3]
  simp only [Nat.cast_add] at hsol ⊢
  rw [hsol]
  ring

private lemma alpha5_zmod2_subregion (t : ℕ) {k i : ℕ} {j : Fin 4} (hk : 2 ≤ k)
    (hi : i ∈ subregion k j) :
    (alpha5 (t * 2 ^ k + i) : ZMod 2) = (alpha5 i : ZMod 2) + (deltaA5 t j : ZMod 2) := by
  have hilt : i < 2 ^ k := subregion_lt_two_pow hk hi
  have htlt : t < 2 ^ (t + 1) :=
    Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self t))
  have htotlt : t * 2 ^ k + i < 2 ^ (k + (t + 1)) := by
    rw [pow_add, mul_comm (2 ^ k) (2 ^ (t + 1))]
    have hmul : (t + 1) * 2 ^ k ≤ 2 ^ (t + 1) * 2 ^ k := Nat.mul_le_mul_right _ htlt
    have : t * 2 ^ k + i < (t + 1) * 2 ^ k := by rw [add_mul, one_mul]; omega
    exact lt_of_lt_of_le this hmul
  have hw := window_count_subregion (fun w ↦ w = 5 ∨ w = 6) t hk hi
  dsimp only at hw
  have h1 := alpha5_eq_card_range_of_lt htotlt
  have h2 := alpha5_eq_card_range_of_lt hilt
  have h3 := alpha5_eq_card_range_of_lt htlt
  rw [Finset.card_filter] at h1 h2 h3
  rw [← h1, ← h2, ← h3] at hw
  have hsol := zmod2_solve_add (by omega :
    alpha5 (t * 2 ^ k + i) + (if j.val = 5 ∨ j.val = 6 then 1 else 0) +
        (if j.val / 2 = 5 ∨ j.val / 2 = 6 then 1 else 0) =
      alpha5 i + (alpha5 t +
        (if (4 * (t % 2) + j.val) % 8 = 5 ∨ (4 * (t % 2) + j.val) % 8 = 6 then 1 else 0) +
        (if (2 * (t % 4) + j.val / 2) % 8 = 5 ∨ (2 * (t % 4) + j.val / 2) % 8 = 6 then 1 else 0)))
  dsimp only [deltaA5]
  simp only [Nat.cast_add] at hsol ⊢
  rw [hsol]
  ring

private lemma zmod8_pow_eq_of_zmod2_eq {u : ZMod 8} (hu : u ^ 2 = 1) {a b : ℕ}
    (h : (a : ZMod 2) = (b : ZMod 2)) : u ^ a = u ^ b := by
  have ha : u ^ a = u ^ (a % 2) := by
    conv_lhs => rw [← Nat.div_add_mod a 2, pow_add, pow_mul, hu, one_pow, one_mul]
  have hb : u ^ b = u ^ (b % 2) := by
    conv_lhs => rw [← Nat.div_add_mod b 2, pow_add, pow_mul, hu, one_pow, one_mul]
  have hmod : a % 2 = b % 2 := by
    have hval := congrArg ZMod.val h
    simpa [ZMod.val_natCast] using hval
  rw [ha, hb, hmod]

/-- Binary-shift multiplicativity modulo $8$ on dyadic subregions: for every $k \ge 2$, every
$t \in \mathbb{N}$, and every quadrant $j \in \mathrm{Fin}\,4$, there exists
$c \in \{1, 3, 5, 7\}$ such that
$3^{\alpha_3(t \cdot 2^k + i)} (-1)^{\alpha_5(t \cdot 2^k + i)} \equiv
c \cdot 3^{\alpha_3(i)} (-1)^{\alpha_5(i)} \pmod{8}$ for all $i \in I_j$. -/
theorem lemma_hp3_3 {k t : ℕ} (hk : 2 ≤ k) (j : Fin 4) :
    ∃ c ∈ ({1, 3, 5, 7} : Finset ℕ), ∀ i ∈ subregion k j,
      (3 : ZMod 8) ^ alpha3 (t * 2 ^ k + i) * (-1 : ZMod 8) ^ alpha5 (t * 2 ^ k + i) =
        (c : ZMod 8) * ((3 : ZMod 8) ^ alpha3 i * (-1 : ZMod 8) ^ alpha5 i) := by
  let u : ZMod 8 := (3 : ZMod 8) ^ deltaA3 t j * (-1 : ZMod 8) ^ deltaA5 t j
  refine ⟨u.val, ?_, ?_⟩
  · have h3sq : (3 : ZMod 8) ^ 2 = 1 := by decide
    have hm1sq : (-1 : ZMod 8) ^ 2 = 1 := by decide
    have hu : u = (3 : ZMod 8) ^ (deltaA3 t j % 2) * (-1 : ZMod 8) ^ (deltaA5 t j % 2) := by
      dsimp only [u]
      have h1 : (3 : ZMod 8) ^ deltaA3 t j = (3 : ZMod 8) ^ (deltaA3 t j % 2) := by
        conv_lhs =>
          rw [← Nat.div_add_mod (deltaA3 t j) 2, pow_add, pow_mul, h3sq, one_pow, one_mul]
      have h2 : (-1 : ZMod 8) ^ deltaA5 t j = (-1 : ZMod 8) ^ (deltaA5 t j % 2) := by
        conv_lhs =>
          rw [← Nat.div_add_mod (deltaA5 t j) 2, pow_add, pow_mul, hm1sq, one_pow, one_mul]
      rw [h1, h2]
    rw [hu]
    have ha : deltaA3 t j % 2 < 2 := Nat.mod_lt _ (by decide)
    have hb : deltaA5 t j % 2 < 2 := Nat.mod_lt _ (by decide)
    interval_cases (deltaA3 t j % 2) <;> interval_cases (deltaA5 t j % 2) <;> decide
  · intro i hi
    have h3 : (3 : ZMod 8) ^ alpha3 (t * 2 ^ k + i) =
        (3 : ZMod 8) ^ (alpha3 i + deltaA3 t j) := by
      apply zmod8_pow_eq_of_zmod2_eq (by decide)
      rw [alpha3_zmod2_subregion t hk hi, Nat.cast_add]
    have h5 : (-1 : ZMod 8) ^ alpha5 (t * 2 ^ k + i) =
        (-1 : ZMod 8) ^ (alpha5 i + deltaA5 t j) := by
      apply zmod8_pow_eq_of_zmod2_eq (by decide)
      rw [alpha5_zmod2_subregion t hk hi, Nat.cast_add]
    rw [h3, h5, pow_add, pow_add, ZMod.natCast_zmod_val]
    dsimp only [u]
    ring

private lemma exists_shift_subregion {t r : ℕ} (hr : 2 ≤ r) (j : Fin 4) :
    ∃ shift : ZMod 2 × ZMod 2 × ZMod 2, ∀ i ∈ subregion r j,
      Theta (t * 2 ^ r + i) = (0, 0, 1) ↔ Theta i = shift := by
  let s1 : ZMod 2 := (gamma (t * 2 ^ r) : ZMod 2)
  let s2 : ZMod 2 := (deltaA3 t j : ZMod 2)
  let s3 : ZMod 2 := 1 + (deltaA5 t j : ZMod 2)
  refine ⟨(s1, s2, s3), fun i hi ↦ ?_⟩
  have hilt : i < 2 ^ r := subregion_lt_two_pow hr hi
  rw [Theta_def, Theta_def, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq,
    lemma_hp3_1 hilt, alpha3_zmod2_subregion t hr hi, alpha5_zmod2_subregion t hr hi]
  have h2 : ∀ x : ZMod 2, x + x = 0 := fun x ↦ by fin_cases x <;> decide
  have heq1 : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by
    intro a b
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, h2]⟩
    calc
      a = a + (b + b) := by rw [h2, add_zero]
      _ = (a + b) + b := by ring
      _ = b := by rw [h, zero_add]
  have heq2 : ∀ a b : ZMod 2, a + b = 1 ↔ a = 1 + b := by
    intro a b
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · calc
        a = a + (b + b) := by rw [h2, add_zero]
        _ = (a + b) + b := by ring
        _ = 1 + b := by rw [h]
    · calc
        a + b = (1 + b) + b := by rw [h]
        _ = 1 + (b + b) := by ring
        _ = 1 := by rw [h2, add_zero]
  rw [heq1, heq1, heq2]

end HajduPappLemmas

/-! ### Shifted dyadic interval bound -/

section ShiftedIntervalBound

private lemma card_filter_Ico_sub_Ioc_le_one (P : ℕ → Prop) [DecidablePred P] (a b : ℕ)
    (hab : a ≤ b) :
    |(((Finset.Ioc a b).filter P).card : ℝ) - (((Finset.Ico a b).filter P).card : ℝ)| ≤ 1 := by
  by_cases heq : a = b
  · subst heq; simp
  · have hlt : a < b := lt_of_le_of_ne hab heq
    have h1 : Finset.Icc a b = insert a (Finset.Ioc a b) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    have h2 : Finset.Icc a b = insert b (Finset.Ico a b) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    have hc1 : ((Finset.Icc a b).filter P).card =
        ((Finset.Ioc a b).filter P).card + if P a then 1 else 0 := by
      rw [h1, Finset.filter_insert]
      split_ifs with ha
      · rw [Finset.card_insert_of_notMem (by simp)]
      · rfl
    have hc2 : ((Finset.Icc a b).filter P).card =
        ((Finset.Ico a b).filter P).card + if P b then 1 else 0 := by
      rw [h2, Finset.filter_insert]
      split_ifs with hb
      · rw [Finset.card_insert_of_notMem (by simp)]
      · rfl
    have hR : (((Finset.Ioc a b).filter P).card : ℝ) + (if P a then (1 : ℝ) else 0) =
        (((Finset.Ico a b).filter P).card : ℝ) + (if P b then (1 : ℝ) else 0) := by
      have hnat : ((Finset.Ioc a b).filter P).card + (if P a then 1 else 0) =
          ((Finset.Ico a b).filter P).card + (if P b then 1 else 0) := by omega
      have hcast : ((((Finset.Ioc a b).filter P).card + if P a then 1 else 0 : ℕ) : ℝ) =
          ((((Finset.Ico a b).filter P).card + if P b then 1 else 0 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      simpa [Nat.cast_add, apply_ite Nat.cast] using hcast
    have hdiff : (((Finset.Ioc a b).filter P).card : ℝ) - (((Finset.Ico a b).filter P).card : ℝ) =
        (if P b then (1 : ℝ) else 0) - (if P a then (1 : ℝ) else 0) := by
      linarith
    rw [hdiff]
    split_ifs <;> norm_num

private lemma card_Ico_shift (a m : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.Ico a (a + m)).filter P).card =
      ((Finset.range m).filter (fun i ↦ P (a + i))).card := by
  have hmap : Finset.Ico a (a + m) = (Finset.range m).map (addLeftEmbedding a) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
    refine ⟨fun ⟨hlo, hhi⟩ ↦ ⟨x - a, by omega, by omega⟩, ?_⟩
    rintro ⟨i, hi, rfl⟩
    omega
  rw [hmap, Finset.filter_map, Finset.card_map]
  rfl

private lemma card_Ico_eq_sub_range (P : ℕ → Prop) [DecidablePred P] {a b : ℕ} (hab : a ≤ b) :
    (((Finset.Ico a b).filter P).card : ℝ) =
      (((Finset.range b).filter P).card : ℝ) - (((Finset.range a).filter P).card : ℝ) := by
  have hunion : Finset.range a ∪ Finset.Ico a b = Finset.range b := by
    ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range a) (Finset.Ico a b) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2; rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega
  have hcard : ((Finset.range a).filter P).card + ((Finset.Ico a b).filter P).card =
      ((Finset.range b).filter P).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
      ← Finset.filter_union, hunion]
  have hR : (((Finset.range a).filter P).card : ℝ) + (((Finset.Ico a b).filter P).card : ℝ) =
      (((Finset.range b).filter P).card : ℝ) := by
    exact_mod_cast hcard
  linarith

private lemma card_range_four_quadrants (P : ℕ → Prop) [DecidablePred P] (m : ℕ) :
    ((Finset.range (4 * m)).filter P).card =
      ((Finset.Ico 0 m).filter P).card + ((Finset.Ico m (2 * m)).filter P).card +
        ((Finset.Ico (2 * m) (3 * m)).filter P).card +
        ((Finset.Ico (3 * m) (4 * m)).filter P).card := by
  have h1 := Finset.Ico_union_Ico_eq_Ico (Nat.zero_le m) (by omega : m ≤ 2 * m)
  have h2 := Finset.Ico_union_Ico_eq_Ico (Nat.zero_le (2 * m)) (by omega : 2 * m ≤ 3 * m)
  have h3 := Finset.Ico_union_Ico_eq_Ico (Nat.zero_le (3 * m)) (by omega : 3 * m ≤ 4 * m)
  have hr : Finset.Ico 0 (4 * m) = Finset.range (4 * m) := by ext x; simp
  rw [← hr, ← h3, Finset.filter_union,
    Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive 0 (3 * m) (4 * m))),
    ← h2, Finset.filter_union,
    Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive 0 (2 * m) (3 * m))),
    ← h1, Finset.filter_union,
    Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive 0 m (2 * m)))]

/-- Uniform shifted dyadic interval bound for all $r < s$ and all $t \in \mathbb{N}$ (requiring
neither $t < 2^s$ nor $t$ odd):
$|\bar{S}(t \cdot 2^s, t \cdot 2^s + 2^r) - 2^r / 8| \le 12 \sqrt{2^r}$. -/
theorem sbarIntervalCount_shifted_two_pow_bound (r s t : ℕ) (hrs : r < s) :
    |(sbarIntervalCount (t * 2 ^ s) (t * 2 ^ s + 2 ^ r) : ℝ) - (2 ^ r : ℝ) / 8| ≤
      12 * Real.sqrt (2 ^ r) := by
  by_cases hr : 2 ≤ r
  · have hbase : t * 2 ^ s = (t * 2 ^ (s - r)) * 2 ^ r := by
      have : s = (s - r) + r := by omega
      conv_lhs => rw [this, pow_add]
      ring
    set t' := t * 2 ^ (s - r)
    rw [hbase, sbarIntervalCount_eq_sbarTripleIntervalCount, sbarTripleIntervalCount_def]
    have hend := card_filter_Ico_sub_Ioc_le_one (fun n ↦ Theta n = (0, 0, 1))
      (t' * 2 ^ r) (t' * 2 ^ r + 2 ^ r) (Nat.le_add_right _ _)
    rw [card_Ico_shift (t' * 2 ^ r) (2 ^ r)] at hend
    set m := 2 ^ (r - 2)
    have h4m : 2 ^ r = 4 * m := by
      have : r = (r - 2) + 2 := by omega
      conv_lhs => rw [this, pow_add]
      ring
    have hsplit : ((Finset.range (2 ^ r)).filter
          (fun i ↦ Theta (t' * 2 ^ r + i) = (0, 0, 1))).card =
        ((Finset.Ico 0 m).filter (fun i ↦ Theta (t' * 2 ^ r + i) = (0, 0, 1))).card +
        ((Finset.Ico m (2 * m)).filter (fun i ↦ Theta (t' * 2 ^ r + i) = (0, 0, 1))).card +
        ((Finset.Ico (2 * m) (3 * m)).filter (fun i ↦ Theta (t' * 2 ^ r + i) = (0, 0, 1))).card +
        ((Finset.Ico (3 * m) (4 * m)).filter
          (fun i ↦ Theta (t' * 2 ^ r + i) = (0, 0, 1))).card := by
      have hrange : Finset.range (2 ^ r) = Finset.range (4 * m) := congrArg Finset.range h4m
      rw [hrange]
      exact card_range_four_quadrants (fun i ↦ Theta (t' * 2 ^ r + i) = (0, 0, 1)) m
    obtain ⟨sh0, hsh0⟩ := exists_shift_subregion (t := t') hr 0
    obtain ⟨sh1, hsh1⟩ := exists_shift_subregion (t := t') hr 1
    obtain ⟨sh2, hsh2⟩ := exists_shift_subregion (t := t') hr 2
    obtain ⟨sh3, hsh3⟩ := exists_shift_subregion (t := t') hr 3
    have h2m : 2 * m = 2 ^ (r - 1) := by
      rw [show r - 1 = (r - 2) + 1 by omega, pow_succ']
    have hq0 : ((Finset.Ico 0 m).filter (fun i ↦ Theta (t' * 2 ^ r + i) = (0, 0, 1))).card =
        sbarTripleCount0 sh0 (2 ^ (r - 2)) := by
      have hIco0 : Finset.Ico 0 m = Finset.range (2 ^ (r - 2)) := by ext x; simp [m]
      rw [sbarTripleCount0_def, hIco0]
      congr 1
      refine Finset.filter_congr fun i hi ↦
        hsh0 i ⟨by omega, by simpa using Finset.mem_range.mp hi⟩
    have hq1 : (((Finset.Ico m (2 * m)).filter
          (fun i ↦ Theta (t' * 2 ^ r + i) = (0, 0, 1))).card : ℝ) =
        (sbarTripleCount0 sh1 (2 ^ (r - 1)) : ℝ) - (sbarTripleCount0 sh1 (2 ^ (r - 2)) : ℝ) := by
      have hcongr :
          (Finset.Ico m (2 * m)).filter (fun i ↦ Theta (t' * 2 ^ r + i) = (0, 0, 1)) =
            (Finset.Ico m (2 * m)).filter (fun i ↦ Theta i = sh1) :=
        Finset.filter_congr fun i hi ↦ by
          rw [Finset.mem_Ico] at hi
          exact hsh1 i ⟨by simpa [m] using hi.1, by simpa [m] using hi.2⟩
      rw [hcongr, card_Ico_eq_sub_range _ (by omega), h2m, sbarTripleCount0_def,
        sbarTripleCount0_def]
    have hq2 : (((Finset.Ico (2 * m) (3 * m)).filter
          (fun i ↦ Theta (t' * 2 ^ r + i) = (0, 0, 1))).card : ℝ) =
        (sbarTripleCount0 sh2 (3 * 2 ^ (r - 2)) : ℝ) -
          (sbarTripleCount0 sh2 (2 ^ (r - 1)) : ℝ) := by
      have hcongr :
          (Finset.Ico (2 * m) (3 * m)).filter (fun i ↦ Theta (t' * 2 ^ r + i) = (0, 0, 1)) =
            (Finset.Ico (2 * m) (3 * m)).filter (fun i ↦ Theta i = sh2) :=
        Finset.filter_congr fun i hi ↦ by
          rw [Finset.mem_Ico] at hi
          exact hsh2 i ⟨by simpa [m] using hi.1, by simpa [m] using hi.2⟩
      rw [hcongr, card_Ico_eq_sub_range _ (by omega), h2m, sbarTripleCount0_def,
        sbarTripleCount0_def]
    have hq3 : (((Finset.Ico (3 * m) (4 * m)).filter
          (fun i ↦ Theta (t' * 2 ^ r + i) = (0, 0, 1))).card : ℝ) =
        (sbarTripleCount0 sh3 (2 ^ r) : ℝ) - (sbarTripleCount0 sh3 (3 * 2 ^ (r - 2)) : ℝ) := by
      have hcongr :
          (Finset.Ico (3 * m) (4 * m)).filter (fun i ↦ Theta (t' * 2 ^ r + i) = (0, 0, 1)) =
            (Finset.Ico (3 * m) (4 * m)).filter (fun i ↦ Theta i = sh3) :=
        Finset.filter_congr fun i hi ↦ by
          rw [Finset.mem_Ico] at hi
          exact hsh3 i ⟨by simpa [m] using hi.1, by simpa [m] using hi.2⟩
      rw [hcongr, card_Ico_eq_sub_range _ (by omega), ← h4m, sbarTripleCount0_def,
        sbarTripleCount0_def]
    have hsplitR : (((Finset.range (2 ^ r)).filter
          (fun i ↦ Theta (t' * 2 ^ r + i) = (0, 0, 1))).card : ℝ) =
        (sbarTripleCount0 sh0 (2 ^ (r - 2)) : ℝ) +
        ((sbarTripleCount0 sh1 (2 ^ (r - 1)) : ℝ) - (sbarTripleCount0 sh1 (2 ^ (r - 2)) : ℝ)) +
        ((sbarTripleCount0 sh2 (3 * 2 ^ (r - 2)) : ℝ) -
          (sbarTripleCount0 sh2 (2 ^ (r - 1)) : ℝ)) +
        ((sbarTripleCount0 sh3 (2 ^ r) : ℝ) - (sbarTripleCount0 sh3 (3 * 2 ^ (r - 2)) : ℝ)) := by
      have hcast : (((Finset.range (2 ^ r)).filter
            (fun i ↦ Theta (t' * 2 ^ r + i) = (0, 0, 1))).card : ℝ) =
          (((Finset.Ico 0 m).filter (fun i ↦ Theta (t' * 2 ^ r + i) = (0, 0, 1))).card : ℝ) +
          (((Finset.Ico m (2 * m)).filter
            (fun i ↦ Theta (t' * 2 ^ r + i) = (0, 0, 1))).card : ℝ) +
          (((Finset.Ico (2 * m) (3 * m)).filter
            (fun i ↦ Theta (t' * 2 ^ r + i) = (0, 0, 1))).card : ℝ) +
          (((Finset.Ico (3 * m) (4 * m)).filter
            (fun i ↦ Theta (t' * 2 ^ r + i) = (0, 0, 1))).card : ℝ) := by
        exact_mod_cast hsplit
      rw [hcast, hq0, hq1, hq2, hq3]
    have hb0 := sbarTripleCount0_two_pow_bound sh0 (r - 2)
    have hb1a := sbarTripleCount0_two_pow_bound sh1 (r - 1)
    have hb1b := sbarTripleCount0_two_pow_bound sh1 (r - 2)
    have hb2a := sbarTripleCount0_three_mul_two_pow_bound sh2 (r - 2)
    have hb2b := sbarTripleCount0_two_pow_bound sh2 (r - 1)
    have hb3a := sbarTripleCount0_two_pow_bound sh3 r
    have hb3b := sbarTripleCount0_three_mul_two_pow_bound sh3 (r - 2)
    have hpow2 : (2 ^ (r - 2) : ℝ) = (2 ^ r : ℝ) / 4 := by
      have : (2 ^ r : ℝ) = 4 * (2 ^ (r - 2) : ℝ) := by exact_mod_cast h4m
      linarith
    have hpow1 : (2 ^ (r - 1) : ℝ) = (2 ^ r : ℝ) / 2 := by
      have : r = (r - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ']
      ring
    have hsq_le2 : Real.sqrt (2 ^ (r - 2) : ℝ) ≤ Real.sqrt (2 ^ r : ℝ) / 2 := by
      rw [hpow2, Real.sqrt_div (by positivity),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hsq_le1 : Real.sqrt (2 ^ (r - 1) : ℝ) ≤ Real.sqrt (2 ^ r : ℝ) :=
      Real.sqrt_le_sqrt (by linarith [show (0 : ℝ) ≤ (2 ^ r : ℝ) by positivity])
    have h1 : (1 : ℝ) ≤ Real.sqrt (2 ^ r : ℝ) := by
      rw [Real.one_le_sqrt]
      exact_mod_cast Nat.one_le_pow r 2 (by decide)
    rw [abs_le] at hend hb0 hb1a hb1b hb2a hb2b hb3a hb3b ⊢
    constructor <;> linarith
  · have hle : sbarIntervalCount (t * 2 ^ s) (t * 2 ^ s + 2 ^ r) ≤ 2 ^ r := by
      rw [sbarIntervalCount_def]
      exact (Finset.card_filter_le _ _).trans_eq (by simp)
    have hleR : (sbarIntervalCount (t * 2 ^ s) (t * 2 ^ s + 2 ^ r) : ℝ) ≤ (2 ^ r : ℝ) := by
      exact_mod_cast hle
    have h0 : (0 : ℝ) ≤ (sbarIntervalCount (t * 2 ^ s) (t * 2 ^ s + 2 ^ r) : ℝ) :=
      Nat.cast_nonneg _
    have h1 : (1 : ℝ) ≤ Real.sqrt (2 ^ r : ℝ) := by
      rw [Real.one_le_sqrt]
      exact_mod_cast Nat.one_le_pow r 2 (by decide)
    have hpow : (2 ^ r : ℝ) ≤ 2 := by
      have hr1 : r ≤ 1 := by omega
      have hnat : 2 ^ r ≤ 2 := by interval_cases r <;> decide
      exact_mod_cast hnat
    rw [abs_le]
    constructor <;> linarith

/-- Counterexample showing that the odd prefix $t$ in a binary decomposition interval
$(t \cdot 2^{f_l}, t \cdot 2^{f_l} + 2^{f_{l+1}}]$ need not satisfy $t < 2^{f_l}$: for
$n = 2^{10} + 2^1 + 2^0$ with exponents $f_1 = 10 > f_2 = 1 > f_3 = 0$, the prefix
$2^{10} + 2^1 = t \cdot 2^{f_2}$ has $t = 513$ odd, yet $t \ge 2^{f_2} = 2$. -/
theorem errata_binary_decomp_t_bound_counterexample :
    ∃ t : ℕ, Odd t ∧ 2 ^ 10 + 2 ^ 1 = t * 2 ^ 1 ∧ ¬ (t < 2 ^ 1) :=
  ⟨513, ⟨256, rfl⟩, by decide, by decide⟩

end ShiftedIntervalBound

/-! ### Main asymptotic theorem for $\bar{S}(n)$ and $S(n)$ -/

section MainAsymptotic

private def setBits (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun i ↦ (n / 2 ^ i) % 2 = 1)

private lemma mem_setBits_iff {n i : ℕ} :
    i ∈ setBits n ↔ i < n + 1 ∧ (n / 2 ^ i) % 2 = 1 := by
  simp [setBits]

private lemma setBits_zero : setBits 0 = ∅ := by
  ext i; simp [setBits]

private lemma padicValNat_two_div_odd {n : ℕ} (hn : 0 < n) :
    2 ^ padicValNat 2 n ∣ n ∧ (n / 2 ^ padicValNat 2 n) % 2 = 1 ∧
      2 ^ (padicValNat 2 n + 1) ∣ (n - 2 ^ padicValNat 2 n) := by
  set r := padicValNat 2 n
  set d := Nat.divMaxPow n 2
  have hmul : d * 2 ^ r = n := Nat.divMaxPow_mul_pow_padicValNat 2 n
  have hdvd : 2 ^ r ∣ n := ⟨d, by linarith⟩
  have hdiv : n / 2 ^ r = d := by
    conv_lhs => rw [← hmul]
    exact Nat.mul_div_cancel d (Nat.two_pow_pos r)
  have hnot2 : ¬ 2 ∣ d := by
    rintro ⟨q, hq⟩
    have hpow : 2 ^ (r + 1) ∣ n := by
      refine ⟨q, ?_⟩
      rw [← hmul, hq, pow_succ]
      ring
    have hle : r + 1 ≤ multiplicity 2 n :=
      (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mp hpow
    have hr_def : r = multiplicity 2 n := Nat.padicValNat_def
    omega
  have hdodd : d % 2 = 1 := by omega
  have hnext : 2 ^ (r + 1) ∣ (n - 2 ^ r) := by
    refine ⟨d / 2, ?_⟩
    have hdeq : d = 2 * (d / 2) + 1 := by omega
    have hne : n = 2 ^ r * (2 * (d / 2)) + 2 ^ r := by
      calc
        n = d * 2 ^ r := hmul.symm
        _ = (2 * (d / 2) + 1) * 2 ^ r := by rw [← hdeq]
        _ = 2 ^ r * (2 * (d / 2)) + 2 ^ r := by ring
    have hsub : n - 2 ^ r = 2 ^ r * (2 * (d / 2)) := by omega
    rw [hsub, pow_succ]
    ring
  exact ⟨hdvd, by rwa [hdiv], hnext⟩

private lemma setBits_sub_lowest {n : ℕ} (hn : 0 < n) :
    2 ^ padicValNat 2 n ≤ n ∧
      padicValNat 2 n ∉ setBits (n - 2 ^ padicValNat 2 n) ∧
      setBits n = insert (padicValNat 2 n) (setBits (n - 2 ^ padicValNat 2 n)) := by
  set r := padicValNat 2 n
  obtain ⟨hdvd, hodd, hdvd_next⟩ := padicValNat_two_div_odd hn
  have hle : 2 ^ r ≤ n := Nat.le_of_dvd hn hdvd
  set n' := n - 2 ^ r
  have hsum : n = n' + 2 ^ r := (Nat.sub_add_cancel hle).symm
  have hbit_ne : ∀ i : ℕ, i ≠ r → (n / 2 ^ i) % 2 = (n' / 2 ^ i) % 2 := by
    intro i hir
    by_cases hlt : i < r
    · rcases dvd_trans (Nat.pow_dvd_pow 2 (by omega : i + 1 ≤ r)) hdvd with ⟨a, ha⟩
      rcases dvd_trans (Nat.pow_dvd_pow 2 (by omega : i + 1 ≤ r + 1)) hdvd_next with ⟨b, hb⟩
      have h1 : n / 2 ^ i = 2 * a := by
        rw [ha, pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos i)]
      have h2 : n' / 2 ^ i = 2 * b := by
        rw [hb, pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos i)]
      rw [h1, h2]
      omega
    · have hdiv_eq : n / 2 ^ i = n' / 2 ^ i := by
        rcases hdvd_next with ⟨q, hq⟩
        have hrem : 2 ^ r < 2 ^ (r + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self r)
        have hpow : 2 ^ i = 2 ^ (r + 1) * 2 ^ (i - (r + 1)) := by
          have : i = (r + 1) + (i - (r + 1)) := by omega
          conv_lhs => rw [this, pow_add]
        rw [hsum, hq, hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          Nat.mul_add_div (Nat.two_pow_pos (r + 1)), Nat.div_eq_of_lt hrem, add_zero,
          Nat.mul_div_cancel_left _ (Nat.two_pow_pos (r + 1))]
      rw [hdiv_eq]
  have hrnot : r ∉ setBits n' := by
    rw [mem_setBits_iff]
    rintro ⟨_, hbit⟩
    rcases hdvd_next with ⟨q, hq⟩
    have hdiv : n' / 2 ^ r = 2 * q := by
      rw [hq, pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos r)]
    rw [hdiv] at hbit
    omega
  refine ⟨hle, hrnot, ?_⟩
  ext i
  simp only [mem_setBits_iff, Finset.mem_insert]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, hbit⟩
    by_cases hir : i = r
    · exact Or.inl hir
    · have hbit' : (n' / 2 ^ i) % 2 = 1 := by rwa [← hbit_ne i hir]
      have hle' : 2 ^ i ≤ n' := by
        by_contra hlt'
        rw [Nat.div_eq_of_lt (Nat.not_le.mp hlt')] at hbit'
        omega
      exact Or.inr ⟨lt_of_lt_of_le Nat.lt_two_pow_self (by omega), hbit'⟩
  · rintro (rfl | ⟨hi', hbit'⟩)
    · exact ⟨lt_of_lt_of_le Nat.lt_two_pow_self (by omega), hodd⟩
    · have hir : i ≠ r := fun heq ↦ hrnot (mem_setBits_iff.mpr ⟨by omega, heq ▸ hbit'⟩)
      have hbit : (n / 2 ^ i) % 2 = 1 := by rwa [hbit_ne i hir]
      have hle_n : 2 ^ i ≤ n := by
        by_contra hlt'
        rw [Nat.div_eq_of_lt (Nat.not_le.mp hlt')] at hbit
        omega
      exact ⟨lt_of_lt_of_le Nat.lt_two_pow_self (by omega), hbit⟩

private lemma sbarCount_sub_bound_sum_setBits (n : ℕ) :
    |(sbarCount n : ℝ) - (n : ℝ) / 8| ≤
      12 * ∑ i ∈ setBits n, Real.sqrt (2 ^ i : ℝ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [setBits_zero]
    · have hn : 0 < n := Nat.pos_of_ne_zero hn0
      obtain ⟨hle, hrnot, hbits⟩ := setBits_sub_lowest hn
      set r := padicValNat 2 n
      set n' := n - 2 ^ r
      have hsum_bits : ∑ i ∈ setBits n, Real.sqrt (2 ^ i : ℝ) =
          Real.sqrt (2 ^ r : ℝ) + ∑ i ∈ setBits n', Real.sqrt (2 ^ i : ℝ) := by
        rw [hbits, Finset.sum_insert hrnot]
      rcases eq_or_ne n' 0 with hn'0 | hn'ne
      · have hneq : n = 2 ^ r := by omega
        have hbits_sing : setBits n = {r} := by
          rw [hbits, hn'0, setBits_zero]
          rfl
        rw [hbits_sing, Finset.sum_singleton, hneq, sbarCount_eq_sbarTripleCount]
        have hb := sbarTripleCount_two_pow_bound (0, 0, 1) r
        have hcast : ((2 ^ r : ℕ) : ℝ) = (2 ^ r : ℝ) := by push_cast; rfl
        rw [hcast]
        linarith [Real.sqrt_nonneg (2 ^ r : ℝ)]
      · have hn'pos : 0 < n' := Nat.pos_of_ne_zero hn'ne
        have hn'lt : n' < n := by have := Nat.two_pow_pos r; omega
        obtain ⟨hdvd_s, _, _⟩ := padicValNat_two_div_odd hn'pos
        obtain ⟨_, _, hdvd_next⟩ := padicValNat_two_div_odd hn
        set s := padicValNat 2 n'
        have hrs : r < s := by
          have hle_s : r + 1 ≤ multiplicity 2 n' :=
            (Nat.pow_dvd_iff_le_multiplicity (by decide) hn'ne).mp hdvd_next
          have hs_def : s = multiplicity 2 n' := Nat.padicValNat_def
          omega
        set t := n' / 2 ^ s
        have hn'_eq : n' = t * 2 ^ s := (Nat.div_mul_cancel hdvd_s).symm
        have hn_eq : n = t * 2 ^ s + 2 ^ r := by omega
        have hcount_add :
            sbarCount n = sbarCount n' + sbarIntervalCount (t * 2 ^ s) (t * 2 ^ s + 2 ^ r) := by
          have h := sbarIntervalCount_add_sbarIntervalCount (Nat.zero_le n') (by omega : n' ≤ n)
          rw [sbarIntervalCount_zero, sbarIntervalCount_zero] at h
          rw [← h, hn'_eq, hn_eq]
        have hcountR : (sbarCount n : ℝ) - (n : ℝ) / 8 =
            ((sbarCount n' : ℝ) - (n' : ℝ) / 8) +
              ((sbarIntervalCount (t * 2 ^ s) (t * 2 ^ s + 2 ^ r) : ℝ) - (2 ^ r : ℝ) / 8) := by
          have h1 : (sbarCount n : ℝ) = (sbarCount n' : ℝ) +
              (sbarIntervalCount (t * 2 ^ s) (t * 2 ^ s + 2 ^ r) : ℝ) := by
            exact_mod_cast hcount_add
          have h2 : (n : ℝ) = (n' : ℝ) + (2 ^ r : ℝ) := by
            have : n = n' + 2 ^ r := by omega
            exact_mod_cast this
          linarith
        have hih := ih n' hn'lt
        have hstep := sbarIntervalCount_shifted_two_pow_bound r s t hrs
        have htri : |(sbarCount n : ℝ) - (n : ℝ) / 8| ≤
            |(sbarCount n' : ℝ) - (n' : ℝ) / 8| +
              |(sbarIntervalCount (t * 2 ^ s) (t * 2 ^ s + 2 ^ r) : ℝ) - (2 ^ r : ℝ) / 8| := by
          rw [hcountR]
          exact abs_add_le _ _
        rw [hsum_bits]
        linarith

private lemma sqrt_two_pow_eq (i : ℕ) : Real.sqrt (2 ^ i : ℝ) = (Real.sqrt 2) ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]

private lemma geom_sum_sqrt_two (m : ℕ) :
    (Real.sqrt 2 - 1) * ∑ i ∈ Finset.range (m + 1), (Real.sqrt 2) ^ i =
      (Real.sqrt 2) ^ (m + 1) - 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

private lemma sum_setBits_sqrt_le (n : ℕ) :
    ∑ i ∈ setBits n, Real.sqrt (2 ^ i : ℝ) ≤ 4 * Real.sqrt n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [setBits_zero]
  · have hsub : setBits n ⊆ Finset.range (Nat.log 2 n + 1) := by
      intro i hi
      rw [mem_setBits_iff] at hi
      rw [Finset.mem_range]
      have hle : 2 ^ i ≤ n := by
        by_contra hlt
        have h0 : n / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.not_le.mp hlt)
        rw [h0] at hi
        omega
      have hlog : i ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hle
      omega
    have hsum_le : ∑ i ∈ setBits n, Real.sqrt (2 ^ i : ℝ) ≤
        ∑ i ∈ Finset.range (Nat.log 2 n + 1), (Real.sqrt 2) ^ i := by
      calc
        ∑ i ∈ setBits n, Real.sqrt (2 ^ i : ℝ)
          ≤ ∑ i ∈ Finset.range (Nat.log 2 n + 1), Real.sqrt (2 ^ i : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Real.sqrt_nonneg _)
        _ = ∑ i ∈ Finset.range (Nat.log 2 n + 1), (Real.sqrt 2) ^ i :=
            Finset.sum_congr rfl fun i _ ↦ sqrt_two_pow_eq i
    have hpos : 0 < Real.sqrt 2 - 1 := sub_pos.mpr Real.one_lt_sqrt_two
    have hsum_eq : ∑ i ∈ Finset.range (Nat.log 2 n + 1), (Real.sqrt 2) ^ i =
        (Real.sqrt 2 + 1) * ((Real.sqrt 2) ^ (Nat.log 2 n + 1) - 1) := by
      calc
        ∑ i ∈ Finset.range (Nat.log 2 n + 1), (Real.sqrt 2) ^ i
          = (Real.sqrt 2 - 1)⁻¹ *
              ((Real.sqrt 2 - 1) * ∑ i ∈ Finset.range (Nat.log 2 n + 1), (Real.sqrt 2) ^ i) := by
            rw [inv_mul_cancel_left₀ hpos.ne']
        _ = (Real.sqrt 2 + 1) * ((Real.sqrt 2) ^ (Nat.log 2 n + 1) - 1) := by
            rw [Real.inv_sqrt_two_sub_one, geom_sum_sqrt_two]
    have hpow_le : (Real.sqrt 2) ^ (Nat.log 2 n) ≤ Real.sqrt n := by
      rw [← sqrt_two_pow_eq]
      exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.pow_log_le_self 2 hn0)
    have hcoeff : (Real.sqrt 2 + 1) * Real.sqrt 2 ≤ 4 := by
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      linarith [Real.sqrt_two_lt_three_halves,
        show (Real.sqrt 2 + 1) * Real.sqrt 2 = Real.sqrt 2 * Real.sqrt 2 + Real.sqrt 2 by ring]
    have h1 : (Real.sqrt 2 + 1) * ((Real.sqrt 2) ^ (Nat.log 2 n + 1) - 1) ≤
        ((Real.sqrt 2 + 1) * Real.sqrt 2) * (Real.sqrt 2) ^ (Nat.log 2 n) := by
      rw [pow_succ]
      nlinarith [Real.sqrt_nonneg 2]
    have h2 : ((Real.sqrt 2 + 1) * Real.sqrt 2) * (Real.sqrt 2) ^ (Nat.log 2 n) ≤
        4 * (Real.sqrt 2) ^ (Nat.log 2 n) :=
      mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (Real.sqrt_nonneg 2) _)
    linarith

/-- Explicit uniform error bound for $\bar{S}(n)$ across all $n \in \mathbb{N}$:
$|\bar{S}(n) - n / 8| \le 48 \sqrt{n}$. -/
theorem sbarCount_bound (n : ℕ) :
    |(sbarCount n : ℝ) - (n : ℝ) / 8| ≤ 48 * Real.sqrt n := by
  linarith [sbarCount_sub_bound_sum_setBits n, sum_setBits_sqrt_le n]

/-- Main asymptotic bound for $\bar{S}(n)$: $\bar{S}(n) = n / 8 + \mathcal{O}(\sqrt{n})$. -/
theorem sbarCount_asymptotic :
    (fun n : ℕ ↦ (sbarCount n : ℝ) - (n : ℝ) / 8) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt n) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨48, Filter.Eventually.of_forall fun n ↦ ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact sbarCount_bound n

/-- Equivalent asymptotic bound for $S(n)$: $S(n) = 7 n / 8 + \mathcal{O}(\sqrt{n})$. -/
theorem sCount_asymptotic :
    (fun n : ℕ ↦ (sCount n : ℝ) - 7 * (n : ℝ) / 8) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt n) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨48, Filter.Eventually.of_forall fun n ↦ ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hpart : (sCount n : ℝ) + (sbarCount n : ℝ) = (n : ℝ) := by
    exact_mod_cast sCount_add_sbarCount n
  have hrew : (sCount n : ℝ) - 7 * (n : ℝ) / 8 = -((sbarCount n : ℝ) - (n : ℝ) / 8) := by
    linarith
  rw [hrew, abs_neg]
  exact sbarCount_bound n

end MainAsymptotic

end Papers.arxiv_2203_16469
