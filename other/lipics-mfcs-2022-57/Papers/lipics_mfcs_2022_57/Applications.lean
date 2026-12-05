module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lane A. Hemaspaandra, Mandar Juvekar, Arian
   Nadjimzadah, and Patrick A. Phillips, "Gaps, Ambiguity, and Establishing Complexity-Class
   Containments via Iterative Constant-Setting", lipics-mfcs-2022-57, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2022.57. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2022_57.ConstantSetting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Size
import Mathlib.NumberTheory.Bertrand

/-!
# Complexity-Class Containment Applications (Theorems 4.1–4.15)

This module formalizes the complexity-class containment applications in Section 4 of Hemaspaandra,
Juvekar, Nadjimzadah, and Phillips, *"Gaps, Ambiguity, and Establishing Complexity-Class
Containments via Iterative Constant-Setting"* (MFCS 2022), up through Theorem 4.14 and
Corollary 4.15:

* `Papers.lipics_mfcs_2022_57.bertrand_primes_addConstNongappy`: `PRIMES` is
  `(n + O(1))`-nongappy via Bertrand's postulate.
* `Papers.lipics_mfcs_2022_57.theorem_4_1`, `corollary_4_2`: `(n + O(1))`-nongappy P-printable
  subsets yield `FewP ⊆ RC_T`.
* `Papers.lipics_mfcs_2022_57.theorem_4_10`, `corollary_4_11`: `O(n)`-nongappy P-printable
  subsets yield `UP_{≤ O(log n)} ⊆ RC_T`.
* `Papers.lipics_mfcs_2022_57.theorem_4_13`: `n^k`-nongappy (`k > 1`) P-printable subsets yield
  `UP_{≤ O(1) + log log n / (2 log k)} ⊆ RC_T`.
* `Papers.lipics_mfcs_2022_57.mersennePRIMES_pPrintable`: `MersennePRIMES` is P-printable via
  the Lucas–Lehmer primality test.
* `Papers.lipics_mfcs_2022_57.theorem_4_14`, `corollary_4_15`: the Lenstra–Pomerance–Wagstaff
  Conjecture implies `MersennePRIMES` has `n^{1+ε}`-nongappy P-printable subsets for all `ε > 0`,
  and hence `UP_{≤ O(log log n)} ⊆ RC_{PRIMES}` (and `⊆ RC_{MersennePRIMES}`).
-/

public section

namespace Papers.lipics_mfcs_2022_57

open Cslib.Complexity Turing.MultiTapeTM Filter Topology

/-! ### Common logarithm and P-printable subset helpers -/

lemma nat_size_mersenne {k : ℕ} (hk : 1 ≤ k) : (mersenne k).size = k := by
  apply le_antisymm
  · refine Nat.size_le.2 ?_
    dsimp [mersenne]
    have hpow := Nat.one_le_pow k 2 (by decide)
    omega
  · by_contra hlt
    push Not at hlt
    have hsz : (mersenne k).size ≤ k - 1 := by omega
    have hlt' : mersenne k < 2 ^ (k - 1) := Nat.size_le.1 hsz
    dsimp [mersenne] at hlt'
    have h1 : 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ k := by
      rw [← Nat.two_mul, ← Nat.pow_succ']
      congr 1
      omega
    have h2 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow (k - 1) 2 (by decide)
    omega

lemma pPrintable_filter_size_ge {S : Set ℕ} (hS : PPrintable S) (n₀ : ℕ) :
    PPrintable {m ∈ S | n₀ ≤ m.size} := by
  obtain ⟨hpos, enum, henum_poly, henum_spec⟩ := hS
  refine ⟨fun m hm => hpos m hm.1,
    fun n => (enum n).filter fun m => decide (n₀ ≤ m.size), ?_, fun n m => ?_⟩
  · have htest : ComputableInPolyTime (fun p : ℕ × ℕ => decide (n₀ ≤ p.2.size))
        (encPair encUnary encNat) encBool :=
      ComputableInPolyTime.unary_le' (ComputableInPolyTime.const n₀)
        (ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.snd encUnary encNat))
    exact ComputableInPolyTime.filterWith htest ComputableInPolyTime.id' henum_poly
  · simp only [List.mem_filter, decide_eq_true_eq, henum_spec, Set.mem_ofPred_eq]
    tauto

lemma log2p_lt_nat_log_add_one (n : ℕ) :
    log2p (n : ℝ) < (Nat.log 2 (n + 2) : ℝ) + 1 := by
  by_cases hn : n ≤ 1
  · have hle : (n : ℝ) ≤ 1 := by exact_mod_cast hn
    rw [log2p_of_le_one hle]
    have : (0 : ℝ) ≤ Nat.log 2 (n + 2) := Nat.cast_nonneg _
    linarith
  · push Not at hn
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hn_pos : (0 : ℝ) < n := by linarith
    rw [log2p_of_one_le h1, Real.logb_lt_iff_lt_rpow one_lt_two hn_pos]
    have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self one_lt_two n
    have hmono : Nat.log 2 n ≤ Nat.log 2 (n + 2) := Nat.log_mono_right (by omega)
    have hpow : 2 ^ (Nat.log 2 n + 1) ≤ 2 ^ (Nat.log 2 (n + 2) + 1) :=
      Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hmono)
    have hr : (n : ℝ) < (2 : ℝ) ^ ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hlt.trans_le hpow
    push_cast at hr
    exact hr

lemma log2p_log2p_lt_nat_log_add_two (n : ℕ) :
    log2p (log2p (n : ℝ)) < (Nat.log 2 (Nat.log 2 (n + 4) + 1) : ℝ) + 1 := by
  have h1 : log2p (n : ℝ) < (Nat.log 2 (n + 4) + 1 : ℕ) := by
    have hlt := log2p_lt_nat_log_add_one n
    have hmono : Nat.log 2 (n + 2) ≤ Nat.log 2 (n + 4) := Nat.log_mono_right (by omega)
    have hmono_r : (Nat.log 2 (n + 2) : ℝ) ≤ Nat.log 2 (n + 4) := by exact_mod_cast hmono
    push_cast
    linarith
  have h1_le : (1 : ℝ) ≤ (Nat.log 2 (n + 4) + 1 : ℕ) := by
    exact_mod_cast Nat.succ_pos (Nat.log 2 (n + 4))
  have hmono_log := log2p_monotone h1.le
  have hlt2 := log2p_lt_nat_log_add_one (Nat.log 2 (n + 4) + 1)
  by_cases hx : log2p (n : ℝ) ≤ 1
  · rw [log2p_of_le_one hx]
    have : (0 : ℝ) ≤ Nat.log 2 (Nat.log 2 (n + 4) + 1) := Nat.cast_nonneg _
    linarith
  · push Not at hx
    have hpos : 0 < Nat.log 2 (n + 4) + 1 := Nat.succ_pos _
    have hle_exp : Nat.log 2 (n + 4) + 1 < 2 ^ (Nat.log 2 (Nat.log 2 (n + 4) + 1) + 1) :=
      Nat.lt_pow_succ_log_self one_lt_two _
    have hx_lt : log2p (n : ℝ) < (2 ^ (Nat.log 2 (Nat.log 2 (n + 4) + 1) + 1) : ℕ) :=
      h1.trans (by exact_mod_cast hle_exp)
    rw [log2p_of_one_le hx.le, Real.logb_lt_iff_lt_rpow one_lt_two (lt_trans zero_lt_one hx)]
    have hx_r : log2p (n : ℝ) < (2 : ℝ) ^ ((Nat.log 2 (Nat.log 2 (n + 4) + 1) + 1 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hx_lt
    push_cast at hx_r
    exact hx_r

lemma bigO_bound_exists {f g : ℕ → ℝ} (hfg : f ∈ BigO g) (hg_nn : ∀ n, 0 ≤ g n) :
    ∃ K : ℕ, 0 < K ∧ ∀ n, f n ≤ (K : ℝ) * max 1 (g n) := by
  obtain ⟨c, hc, n₀, _, hbig⟩ := hfg
  let C₀ := Finset.sup (Finset.range n₀) fun n => ⌈f n⌉₊
  refine ⟨max c C₀ + 1, Nat.succ_pos _, fun n => ?_⟩
  have hcK : (c : ℝ) ≤ (max c C₀ + 1 : ℕ) := by
    exact_mod_cast (le_max_left c C₀).trans (Nat.le_succ _)
  by_cases hn : n₀ ≤ n
  · have h1 := hbig n hn
    have h2 : g n ≤ max 1 (g n) := le_max_right 1 _
    have h3 : (c : ℝ) * g n ≤ (max c C₀ + 1 : ℕ) * max 1 (g n) :=
      mul_le_mul hcK h2 (hg_nn n) (Nat.cast_nonneg _)
    exact h1.trans h3
  · push Not at hn
    have hsup : ⌈f n⌉₊ ≤ C₀ := Finset.le_sup (f := fun n => ⌈f n⌉₊) (Finset.mem_range.2 hn)
    have h1 : f n ≤ (⌈f n⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈f n⌉₊ : ℝ) ≤ (max c C₀ + 1 : ℕ) := by
      exact_mod_cast (hsup.trans (le_max_right c C₀)).trans (Nat.le_succ _)
    have h3 : 1 ≤ max 1 (g n) := le_max_left 1 _
    nlinarith [Nat.cast_nonneg (α := ℝ) (max c C₀ + 1)]

/-! ### Bertrand's postulate, Theorem 4.1, and Corollary 4.2 -/

/-- `PRIMES` is `(n + O(1))`-nongappy (equivalently `nongappy_value`), by Bertrand's postulate. -/
theorem bertrand_primes_addConstNongappy : IsAddConstNongappy PRIMES := by
  rw [isAddConstNongappy_iff_isNongappyValue]
  refine ⟨⟨2, Nat.prime_two⟩, fun _ hp => primes_pos hp, 2, zero_lt_two, fun p hp => ?_⟩
  obtain ⟨q, hq, hpq, hq2p⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  refine ⟨q, hq, hpq, ?_⟩
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  exact (div_le_iff₀ hp_pos).2 (by exact_mod_cast hq2p)

/-- **Theorem 4.1** (Borchert–Hemaspaandra–Rothe [7, Thm. 3.4]):
If `T ⊆ ℕ⁺` has an `(n + O(1))`-nongappy, P-printable subset, then `FewP ⊆ RC_T`. -/
theorem theorem_4_1 {α : Type} {enc : α ↪ List Bool}
    {T S : Set ℕ} (hST : S ⊆ T) (hS_print : PPrintable S) (hS_gap : IsAddConstNongappy S) :
    FewP enc ⊆ RC enc T := by
  obtain ⟨_, _, k₀, _, hgap⟩ :=
    isNongappyValue_iff_length_gap.1 (isAddConstNongappy_iff_isNongappyValue.1 hS_gap)
  let K : ℕ := max k₀ 2
  have hK2 : 2 ≤ K := le_max_right k₀ 2
  let F : ℝ → ℝ := fun t => t + (K : ℝ)
  have hF_gap : IsNongappy F S := by
    refine ⟨hS_gap.1, hS_gap.2.1, fun m hm => ?_⟩
    obtain ⟨m', hm', hmm', hlen⟩ := hgap m hm
    have hkK : k₀ ≤ K := le_max_left k₀ 2
    exact ⟨m', hm', hmm', by dsimp [F]; exact_mod_cast hlen.trans (Nat.add_le_add_left hkK _)⟩
  have hF_it : ∀ (r : ℕ) (t : ℝ), F^[r] t = t + (r : ℝ) * (K : ℝ) := by
    intro r
    induction r with
    | zero => intro t; simp
    | succ r ih =>
      intro t
      rw [Function.iterate_succ_apply', ih t]
      dsimp [F]
      push_cast
      ring
  intro L hL
  rw [FewP_eq_UPle_poly, Set.mem_iUnion] at hL
  obtain ⟨p, hpL⟩ := hL
  let j : ℕ → ℕ := fun n => p.eval n + 1
  have hj_pos : ∀ n, 0 < j n := fun n => Nat.succ_pos _
  have hj_poly : ComputableInPolyTime j encUnary encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_eval p).prod (ComputableInPolyTime.const 1))
  have hjL : L ∈ UPle enc j :=
    UPle_mono enc (fun n => Nat.le_succ _) hpL
  let s₁ := smallestAtLeastSize S 1
  let lam : ℝ := 4 + (s₁.size : ℝ)
  let coeffSum : ℕ := ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i
  let C : ℕ := ⌈lam⌉₊ + (coeffSum + 1) * K + 1
  have hbig : (fun n => F^[j n] lam) ∈ BigO (fun n => (n : ℝ) ^ (p.natDegree + 1)) := by
    refine ⟨C, Nat.succ_pos _, 1, Nat.one_pos, fun n hn => ?_⟩
    dsimp only
    rw [hF_it]
    have heval : p.eval n ≤ coeffSum * n ^ p.natDegree := by
      rw [Polynomial.eval_eq_sum_range]
      calc ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * n ^ i
          ≤ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * n ^ p.natDegree := by
            refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
            exact Nat.pow_le_pow_right hn (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
        _ = coeffSum * n ^ p.natDegree := by rw [← Finset.sum_mul]
    have hpow_le : n ^ p.natDegree ≤ n ^ (p.natDegree + 1) :=
      Nat.pow_le_pow_right hn (Nat.le_succ _)
    have hj_le : j n ≤ (coeffSum + 1) * n ^ (p.natDegree + 1) := by
      have h1 : 1 ≤ n ^ (p.natDegree + 1) := Nat.one_le_pow _ _ hn
      dsimp [j]
      calc p.eval n + 1 ≤ coeffSum * n ^ p.natDegree + 1 := Nat.add_le_add_right heval 1
        _ ≤ coeffSum * n ^ (p.natDegree + 1) + n ^ (p.natDegree + 1) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hpow_le) h1
        _ = (coeffSum + 1) * n ^ (p.natDegree + 1) := by ring
    have hj_r : ((j n : ℝ) * K) ≤ ((coeffSum + 1) * K : ℕ) * (n : ℝ) ^ (p.natDegree + 1) := by
      have h' : (j n : ℝ) ≤ ((coeffSum + 1 : ℕ) : ℝ) * (n : ℝ) ^ (p.natDegree + 1) := by
        exact_mod_cast hj_le
      calc (j n : ℝ) * (K : ℝ)
          ≤ ((coeffSum + 1 : ℕ) : ℝ) * (n : ℝ) ^ (p.natDegree + 1) * (K : ℝ) :=
            mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg _)
        _ = ((coeffSum + 1) * K : ℕ) * (n : ℝ) ^ (p.natDegree + 1) := by push_cast; ring
    have hlam_r : lam ≤ (⌈lam⌉₊ : ℝ) * (n : ℝ) ^ (p.natDegree + 1) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ (p.natDegree + 1) := by exact_mod_cast Nat.one_le_pow _ _ hn
      nlinarith [Nat.le_ceil lam]
    have hC_r : (⌈lam⌉₊ : ℝ) + ((coeffSum + 1) * K : ℕ) ≤ (C : ℝ) := by
      dsimp [C]; push_cast; linarith
    have hn_nn : 0 ≤ (n : ℝ) ^ (p.natDegree + 1) := by positivity
    calc lam + (j n : ℝ) * (K : ℝ)
        ≤ (⌈lam⌉₊ : ℝ) * (n : ℝ) ^ (p.natDegree + 1) +
            ((coeffSum + 1) * K : ℕ) * (n : ℝ) ^ (p.natDegree + 1) := add_le_add hlam_r hj_r
      _ = ((⌈lam⌉₊ : ℝ) + ((coeffSum + 1) * K : ℕ)) * (n : ℝ) ^ (p.natDegree + 1) := by ring
      _ ≤ (C : ℝ) * (n : ℝ) ^ (p.natDegree + 1) := mul_le_mul_of_nonneg_right hC_r hn_nn
  exact theorem_4_7 (n₀ := 1) Nat.one_pos
    (fun _ _ _ h => by linarith)
    (fun t _ => add_le_add_right (Nat.cast_le.2 hK2) t)
    (fun t ht c hc => by
      have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
      have hK_nn : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      nlinarith)
    hj_pos hj_poly hST hS_print hF_gap (Nat.succ_pos p.natDegree) hbig hjL

/-- **Corollary 4.2**: If `PRIMES` contains an `(n + O(1))`-nongappy, P-printable subset, then
`FewP ⊆ RC_{PRIMES}`. -/
theorem corollary_4_2 {α : Type} {enc : α ↪ List Bool}
    {S : Set ℕ} (hSP : S ⊆ PRIMES) (hS_print : PPrintable S) (hS_gap : IsAddConstNongappy S) :
    FewP enc ⊆ RC enc PRIMES :=
  theorem_4_1 hSP hS_print hS_gap

/-! ### Theorem 4.10 and Corollary 4.11 (`O(n)`-nongappiness) -/

/-- **Theorem 4.10**: If `T ⊆ ℕ⁺` has an `O(n)`-nongappy, P-printable subset, then
`UP_{≤ O(log n)} ⊆ RC_T`. -/
theorem theorem_4_10 {α : Type} {enc : α ↪ List Bool}
    {T S : Set ℕ} (hST : S ⊆ T) (hS_print : PPrintable S) (hS_gap : IsLinearNongappy S) :
    UPleClass enc (BigO (fun n => log2p (n : ℝ))) ⊆ RC enc T := by
  obtain ⟨k₀, _, hgap0⟩ := isLinearNongappy_iff_exists_mul.1 hS_gap
  let k : ℕ := max k₀ 2
  have hk2 : 2 ≤ k := le_max_right k₀ 2
  let F : ℝ → ℝ := fun t => (k : ℝ) * t
  have hF_gap : IsNongappy F S := by
    refine ⟨hgap0.1, hgap0.2.1, fun m hm => ?_⟩
    obtain ⟨m', hm', hmm', hlen⟩ := hgap0.2.2 m hm
    have hk0k : (k₀ : ℝ) ≤ k := by exact_mod_cast le_max_left k₀ 2
    exact ⟨m', hm', hmm', hlen.trans (mul_le_mul_of_nonneg_right hk0k (Nat.cast_nonneg _))⟩
  have hF_it : ∀ (r : ℕ) (t : ℝ), F^[r] t = (k : ℝ) ^ r * t := by
    intro r
    induction r with
    | zero => intro t; simp
    | succ r ih =>
      intro t
      rw [Function.iterate_succ_apply', ih t]
      dsimp [F]
      ring
  intro L hL
  rw [mem_UPleClass_iff] at hL
  rcases hL with ⟨f, hf_bigO, _, hfL⟩
  obtain ⟨d, hd_pos, hfd⟩ := bigO_bound_exists hf_bigO (fun n => log2p_nonneg _)
  let j : ℕ → ℕ := fun n => d * (Nat.log 2 (n + 2) + 1)
  have hj_pos : ∀ n, 0 < j n := fun n => Nat.mul_pos hd_pos (Nat.succ_pos _)
  have hj_poly : ComputableInPolyTime j encUnary encUnary := by
    have hlog : ComputableInPolyTime (fun n => Nat.log 2 (n + 2) + 1) encUnary encUnary :=
      ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_log_two.comp
          (ComputableInPolyTime.unary_add.comp
            (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 2)))).prod
          (ComputableInPolyTime.const 1))
    exact ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const d).prod hlog)
  have hjL : L ∈ UPle enc j := by
    rw [UPle_eq_UPleReal]
    refine UPleReal_mono enc (fun n => ?_) hfL
    have h1 : max 1 (log2p (n : ℝ)) ≤ (Nat.log 2 (n + 2) + 1 : ℕ) := by
      refine max_le ?_ (by push_cast; exact (log2p_lt_nat_log_add_one n).le)
      exact_mod_cast Nat.succ_pos (Nat.log 2 (n + 2))
    have h2 := (hfd n).trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d))
    simpa [j, Nat.cast_mul] using h2
  let s₁ := smallestAtLeastSize S 2
  let lam : ℝ := 4 + (s₁.size : ℝ)
  let B : ℕ := (k ^ d).size
  have hk_pow_B : k ^ d ≤ 2 ^ B := (Nat.lt_size_self (k ^ d)).le
  let C : ℕ := 2 ^ B * 2 ^ B * (⌈lam⌉₊ + 1) + 1
  have hbig : (fun n => F^[j n] lam) ∈ BigO (fun n => (n : ℝ) ^ (B + 1)) := by
    refine ⟨C, Nat.succ_pos _, 2, by decide, fun n hn => ?_⟩
    dsimp only
    rw [hF_it]
    have hnat : k ^ j n ≤ 2 ^ B * 2 ^ B * n ^ B := by
      have hn2 : n + 2 ≤ 2 * n := by omega
      calc k ^ j n
          = (k ^ d) ^ (Nat.log 2 (n + 2) + 1) := by dsimp [j]; rw [pow_mul]
        _ ≤ (2 ^ B) ^ (Nat.log 2 (n + 2) + 1) := Nat.pow_le_pow_left hk_pow_B _
        _ = 2 ^ B * (2 ^ Nat.log 2 (n + 2)) ^ B := by
          rw [pow_succ, ← pow_mul, Nat.mul_comm B, pow_mul, mul_comm]
        _ ≤ 2 ^ B * (n + 2) ^ B :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) B)
        _ ≤ 2 ^ B * (2 * n) ^ B :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn2 B)
        _ = 2 ^ B * 2 ^ B * n ^ B := by rw [mul_pow, mul_assoc]
    have hpow_le : n ^ B ≤ n ^ (B + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ B)
    have hr1 : (k : ℝ) ^ j n ≤ ((2 ^ B * 2 ^ B : ℕ) : ℝ) * (n : ℝ) ^ (B + 1) := by
      have h1 : k ^ j n ≤ 2 ^ B * 2 ^ B * n ^ (B + 1) :=
        hnat.trans (Nat.mul_le_mul_left _ hpow_le)
      exact_mod_cast h1
    have hlam_nn : 0 ≤ lam := by dsimp [lam]; positivity
    have hlam_le : lam ≤ (⌈lam⌉₊ + 1 : ℕ) := by
      have := Nat.le_ceil lam
      push_cast
      linarith
    have hres := mul_le_mul hr1 hlam_le hlam_nn (by positivity)
    calc (k : ℝ) ^ j n * lam
        ≤ ((2 ^ B * 2 ^ B : ℕ) : ℝ) * (n : ℝ) ^ (B + 1) * ((⌈lam⌉₊ + 1 : ℕ) : ℝ) := hres
      _ = ((2 ^ B * 2 ^ B * (⌈lam⌉₊ + 1) : ℕ) : ℝ) * (n : ℝ) ^ (B + 1) := by push_cast; ring
      _ ≤ (C : ℝ) * (n : ℝ) ^ (B + 1) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast Nat.le_succ _
  exact theorem_4_7 (n₀ := 2) (by decide)
    (fun _ _ _ h => by dsimp [F]; exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
    (fun t ht => by
      dsimp [F]
      have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      have ht_r : (2 : ℝ) ≤ t := by exact_mod_cast ht
      nlinarith)
    (fun t _ c _ => by dsimp [F]; ring_nf; rfl)
    hj_pos hj_poly hST hS_print hF_gap (Nat.succ_pos B) hbig hjL

/-- **Corollary 4.11**: If `PRIMES` has an `O(n)`-nongappy, P-printable subset, then
`UP_{≤ O(log n)} ⊆ RC_{PRIMES}`. -/
theorem corollary_4_11 {α : Type} {enc : α ↪ List Bool}
    {S : Set ℕ} (hSP : S ⊆ PRIMES) (hS_print : PPrintable S) (hS_gap : IsLinearNongappy S) :
    UPleClass enc (BigO (fun n => log2p (n : ℝ))) ⊆ RC enc PRIMES :=
  theorem_4_10 hSP hS_print hS_gap

/-! ### Theorem 4.13 (`n^k`-nongappiness) -/

private lemma rpow_sub_one_ge_two {k : ℝ} (hk : 1 < k) :
    ∃ n₀ : ℕ, 4 ≤ n₀ ∧ ∀ t : ℝ, (n₀ : ℝ) ≤ t → (2 : ℝ) ≤ t ^ (k - 1) := by
  have hk1 : 0 < k - 1 := sub_pos.2 hk
  let B : ℝ := (2 : ℝ) ^ (1 / (k - 1))
  refine ⟨max 4 (⌈B⌉₊ + 1), le_max_left _ _, fun t ht => ?_⟩
  have hBt : B ≤ t := by
    have hle1 : B ≤ ⌈B⌉₊ := Nat.le_ceil B
    have hle2 : ((⌈B⌉₊ + 1 : ℕ) : ℝ) ≤ ((max 4 (⌈B⌉₊ + 1) : ℕ) : ℝ) :=
      Nat.cast_le.2 (le_max_right 4 (⌈B⌉₊ + 1))
    have hle3 : (⌈B⌉₊ : ℝ) ≤ ((⌈B⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact hle1.trans (hle3.trans (hle2.trans ht))
  have hB_pos : 0 < B := Real.rpow_pos_of_pos zero_lt_two _
  have hpow := Real.rpow_le_rpow hB_pos.le hBt hk1.le
  have hBeq : B ^ (k - 1) = 2 := by
    dsimp [B]
    rw [← Real.rpow_mul zero_le_two, one_div_mul_cancel hk1.ne', Real.rpow_one]
  rwa [hBeq] at hpow

private lemma iterate_rpow_eq {k : ℝ} :
    ∀ (r : ℕ) {t : ℝ}, 0 ≤ t → (fun x : ℝ => x ^ k)^[r] t = t ^ (k ^ r) := by
  intro r
  induction r with
  | zero => intro t ht; simp [Real.rpow_one]
  | succ r ih =>
    intro t ht
    rw [Function.iterate_succ_apply', ih ht, ← Real.rpow_mul ht, pow_succ]

private lemma theorem_4_13_bigO {k : ℝ} (hk : 1 < k) {a b M : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hM : 0 < M) (hq_hi : (a : ℝ) / b < 1 / Real.logb 2 k) {lam : ℝ} (hlam_pos : 1 ≤ lam) :
    (fun n => (fun t : ℝ => t ^ k)^[M + (a * Nat.log 2 (Nat.log 2 (n + 4) + 1)) / b]
      (((M + (a * Nat.log 2 (Nat.log 2 (n + 4) + 1)) / b : ℕ) : ℝ) * lam)) ∈
      BigO (fun n => (n : ℝ) ^ 2) := by
  let j : ℕ → ℕ := fun n => M + (a * Nat.log 2 (Nat.log 2 (n + 4) + 1)) / b
  have hj_pos : ∀ n, 0 < j n := fun n => Nat.add_pos_left hM _
  have hlogk_pos : 0 < Real.logb 2 k := Real.logb_pos one_lt_two hk
  let θ : ℝ := ((a : ℝ) / b) * Real.logb 2 k
  have hθ_lt : θ < 1 := (lt_div_iff₀ hlogk_pos).1 hq_hi
  let pExp : ℝ := (1 - θ) / 2
  have hpExp_pos : 0 < pExp := by dsimp [pExp]; linarith
  have hlog_asymptotic : ∀ᶠ y : ℝ in atTop,
      Real.logb 2 ((M + ((a : ℝ) / b + 1) * y + 2) * lam) ≤ y ^ pExp := by
    have ho : (fun y : ℝ => Real.log y) =o[atTop] (fun y : ℝ => y ^ pExp) :=
      isLittleO_log_rpow_atTop hpExp_pos
    have hconst : ∀ᶠ y : ℝ in atTop, 1 ≤ y := eventually_ge_atTop 1
    let C₁ : ℝ := (M + ((a : ℝ) / b + 1) + 2) * lam + 1
    have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
    have hlog_C : ∀ᶠ y : ℝ in atTop,
        Real.log ((M + ((a : ℝ) / b + 1) * y + 2) * lam) ≤ Real.log C₁ + Real.log y := by
      filter_upwards [eventually_ge_atTop 1] with y hy
      have hpos1 : 0 < (M + ((a : ℝ) / b + 1) * y + 2) * lam := by positivity
      have hle1 : (M + ((a : ℝ) / b + 1) * y + 2) * lam ≤ C₁ * y := by
        dsimp [C₁]
        have hMa : (M : ℝ) ≤ (M : ℝ) * y := le_mul_of_one_le_right (Nat.cast_nonneg _) hy
        have h2y : (2 : ℝ) ≤ 2 * y := by linarith
        nlinarith [hlam_pos]
      rw [← Real.log_mul hC₁_pos.ne' (by linarith)]
      exact Real.log_le_log hpos1 hle1
    have hbound1 := ho.bound (show (0 : ℝ) < Real.log 2 / 2 by positivity)
    have hbound2 : ∀ᶠ y : ℝ in atTop, Real.log C₁ ≤ (Real.log 2 / 2) * y ^ pExp := by
      have htend : Tendsto (fun y : ℝ => y ^ pExp) atTop atTop :=
        tendsto_rpow_atTop hpExp_pos
      exact (htend.eventually_ge_atTop (|Real.log C₁| / (Real.log 2 / 2))).mono fun y hy => by
        have := (div_le_iff₀ (show 0 < Real.log 2 / 2 by positivity)).1 hy
        linarith [le_abs_self (Real.log C₁)]
    filter_upwards [hconst, hlog_C, hbound1, hbound2] with y hy hlc hb1 hb2
    have hln2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hy_pow_nn : 0 ≤ y ^ pExp := Real.rpow_nonneg (by linarith) _
    have hlog_pos : 0 ≤ Real.log y := Real.log_nonneg hy
    have hb1' : Real.log y ≤ (Real.log 2 / 2) * y ^ pExp := by
      simpa [Real.norm_eq_abs, abs_of_nonneg hlog_pos, abs_of_nonneg hy_pow_nn] using hb1
    have hsum : Real.log ((M + ((a : ℝ) / b + 1) * y + 2) * lam) ≤ Real.log 2 * y ^ pExp := by
      linarith
    rw [Real.logb]
    exact (div_le_iff₀ hln2).2 (by linarith)
  have hpow_asymptotic : ∀ᶠ y : ℝ in atTop, k ^ M * y ^ (θ + pExp) ≤ y := by
    have hq_lt : θ + pExp < 1 := by dsimp [pExp]; linarith
    have hq_sub : 0 < 1 - (θ + pExp) := by linarith
    have htend : Tendsto (fun y : ℝ => y ^ (1 - (θ + pExp))) atTop atTop :=
      tendsto_rpow_atTop hq_sub
    filter_upwards [eventually_ge_atTop 1, htend.eventually_ge_atTop (k ^ M)] with y hy hkM
    have hmul := mul_le_mul_of_nonneg_right hkM (Real.rpow_nonneg (show 0 ≤
      y by linarith) (θ + pExp))
    have hexp : y ^ (1 - (θ + pExp)) * y ^ (θ + pExp) = y := by
      rw [← Real.rpow_add (show 0 < y by linarith), sub_add_cancel, Real.rpow_one]
    exact hmul.trans_eq hexp
  obtain ⟨Y, hY⟩ := (hlog_asymptotic.and hpow_asymptotic).exists_forall_of_atTop
  let N₀ : ℕ := max 16 (2 ^ (⌈Y⌉₊ + 1))
  refine ⟨1, Nat.one_pos, N₀, by dsimp [N₀]; positivity, fun n hn => ?_⟩
  have hn16 : 16 ≤ n := (le_max_left 16 _).trans hn
  have hN2 : 2 ^ (⌈Y⌉₊ + 1) ≤ n := (le_max_right 16 _).trans hn
  have hy_val : Y ≤ ((Nat.log 2 (n + 4) + 1 : ℕ) : ℝ) := by
    have h1 : ⌈Y⌉₊ + 1 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le one_lt_two (by omega)).2 hN2
    have h2 : Nat.log 2 n ≤ Nat.log 2 (n + 4) := Nat.log_mono_right (by omega)
    have h3 : Y ≤ ⌈Y⌉₊ := Nat.le_ceil Y
    have h4 : (⌈Y⌉₊ : ℝ) ≤ ((Nat.log 2 (n + 4) + 1 : ℕ) : ℝ) :=
      Nat.cast_le.2 (by omega)
    exact h3.trans h4
  set y : ℝ := ((Nat.log 2 (n + 4) + 1 : ℕ) : ℝ)
  obtain ⟨hlog_y, hpow_y⟩ := hY y hy_val
  have hj_pos_r : 1 ≤ (j n : ℝ) * lam := by
    have : (1 : ℝ) ≤ j n := by exact_mod_cast hj_pos n
    nlinarith [hlam_pos]
  dsimp only
  rw [iterate_rpow_eq (j n) (by linarith)]
  have hk_eq : k = (2 : ℝ) ^ Real.logb 2 k :=
    (Real.rpow_logb zero_lt_two (by norm_num) (by linarith)).symm
  have hj_bound : (j n : ℝ) ≤ M + ((a : ℝ) / b) * Real.logb 2 y := by
    have hdiv : (((a * Nat.log 2 (Nat.log 2 (n + 4) + 1)) / b : ℕ) : ℝ) ≤
        ((a : ℝ) / b) * (Nat.log 2 (Nat.log 2 (n + 4) + 1) : ℝ) := by
      have hb_r : (0 : ℝ) < b := by exact_mod_cast hb
      rw [show ((a : ℝ) / b) * (Nat.log 2 (Nat.log 2 (n + 4) + 1) : ℝ) =
          ((a * Nat.log 2 (Nat.log 2 (n + 4) + 1) : ℕ) : ℝ) / b by push_cast; ring]
      exact (le_div_iff₀ hb_r).2 (by exact_mod_cast Nat.div_mul_le_self _ b)
    have hlog_eq : (Nat.log 2 (Nat.log 2 (n + 4) + 1) : ℝ) ≤ Real.logb 2 y := by
      have hy1 : Nat.log 2 (n + 4) + 1 ≠ 0 := Nat.succ_ne_zero _
      have hpow : (2 ^ Nat.log 2 (Nat.log 2 (n + 4) + 1) : ℝ) ≤ y := by
        have hnat := Nat.pow_log_le_self 2 hy1
        have hnat_r : ((2 ^ Nat.log 2 (Nat.log 2 (n + 4) + 1) : ℕ) : ℝ) ≤ y :=
          Nat.cast_le.2 hnat
        simpa [Nat.cast_pow] using hnat_r
      have hy_pos : 0 < y := by dsimp [y]; positivity
      rw [Real.le_logb_iff_rpow_le one_lt_two hy_pos]
      simpa [Real.rpow_natCast] using hpow
    have hab_nn : 0 ≤ (a : ℝ) / b := by positivity
    dsimp [j]
    push_cast
    linarith [mul_le_mul_of_nonneg_left hlog_eq hab_nn]
  have hkj_le : k ^ (j n) ≤ k ^ M * y ^ θ := by
    calc k ^ (j n) = k ^ (j n : ℝ) := (Real.rpow_natCast k _).symm
      _ ≤ k ^ (M + ((a : ℝ) / b) * Real.logb 2 y) :=
        Real.rpow_le_rpow_of_exponent_le hk.le hj_bound
      _ = k ^ (M : ℝ) * k ^ (((a : ℝ) / b) * Real.logb 2 y) :=
        Real.rpow_add (by linarith) _ _
      _ = k ^ M * ((2 : ℝ) ^ Real.logb 2 k) ^ (((a : ℝ) / b) * Real.logb 2 y) := by
        rw [Real.rpow_natCast]; conv_lhs => rhs; lhs; rw [hk_eq]
      _ = k ^ M * (2 : ℝ) ^ (Real.logb 2 y * θ) := by
        rw [← Real.rpow_mul (by positivity)]
        congr 2; ring
      _ = k ^ M * ((2 : ℝ) ^ Real.logb 2 y) ^ θ := by
        rw [← Real.rpow_mul (by positivity)]
      _ = k ^ M * y ^ θ := by
        rw [Real.rpow_logb zero_lt_two (by norm_num) (by dsimp [y]; positivity)]
  have hjlam_le : (j n : ℝ) * lam ≤ (M + ((a : ℝ) / b + 1) * y + 2) * lam := by
    have hlog_le_y : Real.logb 2 y ≤ y := by
      have hy_gt : (1 : ℝ) < y := by
        have h16 : 4 ≤ Nat.log 2 (n + 4) := by
          have : 2 ^ 4 ≤ n + 4 := (by decide : 2 ^ 4 ≤ 16).trans (by omega)
          exact (Nat.le_log_iff_pow_le one_lt_two (by omega)).2 this
        have hgt : 1 < Nat.log 2 (n + 4) + 1 := by omega
        dsimp [y]
        exact_mod_cast hgt
      have hlt := log2p_lt_self hy_gt
      rw [log2p_of_one_le hy_gt.le] at hlt
      exact hlt.le
    have hj_le2 : (j n : ℝ) ≤ M + ((a : ℝ) / b + 1) * y + 2 := by
      have hab_nn : 0 ≤ (a : ℝ) / b := by positivity
      have hy_nn : 0 ≤ y := by dsimp [y]; positivity
      have hmul := mul_le_mul_of_nonneg_left hlog_le_y hab_nn
      linarith only [hj_bound, hmul, hy_nn]
    exact mul_le_mul_of_nonneg_right hj_le2 (by linarith)
  have hlog_jlam : Real.logb 2 ((j n : ℝ) * lam) ≤ y ^ pExp :=
    (Real.logb_le_logb_of_le one_lt_two (by positivity) hjlam_le).trans hlog_y
  have hexp_le : k ^ (j n) * Real.logb 2 ((j n : ℝ) * lam) ≤ y := by
    have hlog_nn : 0 ≤ Real.logb 2 ((j n : ℝ) * lam) := Real.logb_nonneg one_lt_two hj_pos_r
    calc k ^ (j n) * Real.logb 2 ((j n : ℝ) * lam)
        ≤ (k ^ M * y ^ θ) * y ^ pExp := mul_le_mul hkj_le hlog_jlam hlog_nn (by positivity)
      _ = k ^ M * y ^ (θ + pExp) := by
        rw [mul_assoc, ← Real.rpow_add (by dsimp [y]; positivity)]
      _ ≤ y := hpow_y
  have hy_le_n2 : y ≤ Real.logb 2 ((n : ℝ) ^ 2) := by
    have hy_nat : Nat.log 2 (n + 4) + 1 ≤ 2 * Nat.log 2 n := by
      have h4 : n + 4 < 2 * n := by omega
      have hlog1 : Nat.log 2 (n + 4) ≤ Nat.log 2 (2 * n) := Nat.log_mono_right h4.le
      have hlog2 : Nat.log 2 (2 * n) = Nat.log 2 n + 1 := by
        rw [mul_comm 2 n]
        exact Nat.log_mul_base one_lt_two (by omega)
      have hlogn : 4 ≤ Nat.log 2 n :=
        (Nat.le_log_iff_pow_le one_lt_two (by omega)).2 ((by decide : 2 ^ 4 ≤ 16).trans hn16)
      omega
    have hpow : (2 : ℝ) ^ y ≤ (n : ℝ) ^ 2 := by
      have h1 : 2 ^ (Nat.log 2 (n + 4) + 1) ≤ (2 ^ Nat.log 2 n) ^ 2 := by
        calc 2 ^ (Nat.log 2 (n + 4) + 1) ≤ 2 ^ (2 * Nat.log 2 n) :=
              Nat.pow_le_pow_right (by decide) hy_nat
          _ = (2 ^ Nat.log 2 n) ^ 2 := by rw [mul_comm 2, pow_mul]
      have h2 : (2 ^ Nat.log 2 n) ^ 2 ≤ n ^ 2 :=
        Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) 2
      have h3 : (2 : ℝ) ^ y ≤ (n : ℝ) ^ 2 := by
        dsimp [y]
        rw [Real.rpow_natCast]
        exact_mod_cast h1.trans h2
      exact h3
    exact (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).2 hpow
  have hfinal := hexp_le.trans hy_le_n2
  rw [mul_comm (k ^ (j n)), Real.le_logb_iff_rpow_le one_lt_two (by positivity),
    Real.rpow_mul (by linarith),
    Real.rpow_logb zero_lt_two (by norm_num) (by linarith)] at hfinal
  rw [Nat.cast_one, one_mul]
  exact hfinal

private lemma nat_lt_mul_div_succ (x b : ℕ) (hb : 0 < b) : x < b * (x / b + 1) := by
  have h := Nat.div_add_mod x b
  have hm := Nat.mod_lt x hb
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- **Theorem 4.13**: If there exists `k : ℝ` with `k > 1` such that `T ⊆ ℕ⁺` has an
`n^k`-nongappy, P-printable subset, then `UP_{≤ O(1) + log log n / (2 log k)} ⊆ RC_T`. -/
theorem theorem_4_13 {α : Type} {enc : α ↪ List Bool}
    {k : ℝ} (hk : 1 < k) {T S : Set ℕ}
    (hST : S ⊆ T) (hS_print : PPrintable S) (hS_gap : IsNongappy (fun t => t ^ k) S) :
    UPleClass enc {f : ℕ → ℝ | ∃ g ∈ BigO (fun _ => (1 : ℝ)),
        ∀ n, f n ≤ g n + log2p (log2p (n : ℝ)) / (2 * log2p k)} ⊆ RC enc T := by
  obtain ⟨n₀, hn₀4, hn₀_pow⟩ := rpow_sub_one_ge_two hk
  have hn₀_pos : 0 < n₀ := by omega
  have hlogk_pos : 0 < Real.logb 2 k := Real.logb_pos one_lt_two hk
  have hlog2pk : log2p k = Real.logb 2 k := log2p_of_one_le hk.le
  have hk_nn : 0 ≤ k := zero_le_one.trans hk.le
  have hrat : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      1 / (2 * Real.logb 2 k) < (a : ℝ) / b ∧ (a : ℝ) / b < 1 / Real.logb 2 k := by
    have hlt : 1 / (2 * Real.logb 2 k) < 1 / Real.logb 2 k :=
      one_div_lt_one_div_of_lt hlogk_pos (by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have hq_pos : 0 < (q : ℝ) := lt_trans (one_div_pos.2 (by linarith)) hq1
    have hq_num : 0 < q.num := Rat.num_pos.2 (Rat.cast_pos.1 hq_pos)
    have hcast : (q : ℝ) = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
      rw [Rat.cast_def]
      have hnum_z : q.num = (q.num.natAbs : ℤ) := (Int.natAbs_of_nonneg hq_num.le).symm
      have hnum : (q.num : ℝ) = (q.num.natAbs : ℝ) := by
        conv_lhs => rw [hnum_z, Int.cast_natCast]
      rw [hnum]
    refine ⟨q.num.natAbs, q.den, Int.natAbs_pos.2 hq_num.ne', q.pos, ?_, ?_⟩
    · rwa [← hcast]
    · rwa [← hcast]
  obtain ⟨a, b, ha_pos, hb_pos, hq_lo, hq_hi⟩ := hrat
  intro L hL
  rw [mem_UPleClass_iff] at hL
  rcases hL with ⟨f, ⟨g, hg_bigO, hf_le⟩, _, hfL⟩
  obtain ⟨Cg, _, hCg⟩ := bigO_bound_exists hg_bigO (fun _ => zero_le_one)
  obtain ⟨M, hM_pos, hM_ge⟩ :
      ∃ M : ℕ, 0 < M ∧ (Cg : ℝ) + (2 : ℝ) / (2 * Real.logb 2 k) + 2 ≤ M := by
    refine ⟨Cg + ⌈(2 : ℝ) / (2 * Real.logb 2 k)⌉₊ + 2, Nat.add_pos_right _ (by decide), ?_⟩
    push_cast
    linarith [Nat.le_ceil ((2 : ℝ) / (2 * Real.logb 2 k))]
  let j : ℕ → ℕ := fun n => M + (a * Nat.log 2 (Nat.log 2 (n + 4) + 1)) / b
  have hj_pos : ∀ n, 0 < j n := fun n => Nat.add_pos_left hM_pos _
  have hj_poly : ComputableInPolyTime j encUnary encUnary := by
    have hlog1 : ComputableInPolyTime (fun n => Nat.log 2 (n + 4) + 1) encUnary encUnary :=
      ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_log_two.comp
          (ComputableInPolyTime.unary_add.comp
            (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 4)))).prod
          (ComputableInPolyTime.const 1))
    have hlog2 : ComputableInPolyTime (fun n => Nat.log 2 (Nat.log 2 (n + 4) + 1))
        encUnary encUnary :=
      ComputableInPolyTime.unary_log_two.comp hlog1
    have hmul : ComputableInPolyTime (fun n => a * Nat.log 2 (Nat.log 2 (n + 4) + 1))
        encUnary encUnary :=
      ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const a).prod hlog2)
    have hdiv : ComputableInPolyTime (fun n => (a * Nat.log 2 (Nat.log 2 (n + 4) + 1)) / b)
        encUnary encUnary :=
      ComputableInPolyTime.unary_div.comp (hmul.prod (ComputableInPolyTime.const b))
    exact ComputableInPolyTime.unary_add.comp ((ComputableInPolyTime.const M).prod hdiv)
  have hjL : L ∈ UPle enc j := by
    rw [UPle_eq_UPleReal]
    refine UPleReal_mono enc (fun n => ?_) hfL
    obtain ⟨ll, hll_eq⟩ : ∃ ll : ℕ, ll = Nat.log 2 (Nat.log 2 (n + 4) + 1) := ⟨_, rfl⟩
    have h1 := hf_le n
    have hg_le : g n ≤ (Cg : ℝ) := by
      have hC := hCg n
      rw [max_self, mul_one] at hC
      exact hC
    have hll_r : log2p (log2p (n : ℝ)) ≤ (ll : ℝ) + 2 := by
      rw [hll_eq]
      linarith only [log2p_log2p_lt_nat_log_add_two n]
    have hdiv_le : log2p (log2p (n : ℝ)) / (2 * log2p k) ≤
        ((ll : ℝ) + 2) / (2 * Real.logb 2 k) := by
      rw [hlog2pk]
      exact div_le_div_of_nonneg_right hll_r (by linarith)
    have hq_term : (ll : ℝ) / (2 * Real.logb 2 k) ≤ ((a * ll) / b : ℕ) + 1 := by
      have hll_nn : (0 : ℝ) ≤ ll := Nat.cast_nonneg _
      have hmul : (ll : ℝ) * (1 / (2 * Real.logb 2 k)) ≤ (ll : ℝ) * ((a : ℝ) / b) :=
        mul_le_mul_of_nonneg_left hq_lo.le hll_nn
      have hnat_div_r : ((a * ll : ℕ) : ℝ) < ((((a * ll) / b : ℕ) : ℝ) + 1) * (b : ℝ) := by
        rw [mul_comm ((((a * ll) / b : ℕ) : ℝ) + 1) (b : ℝ)]
        exact_mod_cast nat_lt_mul_div_succ (a * ll) b hb_pos
      have hb_r : (0 : ℝ) < b := by exact_mod_cast hb_pos
      have hfrac : (ll : ℝ) * ((a : ℝ) / b) < (((a * ll) / b : ℕ) : ℝ) + 1 := by
        rw [show (ll : ℝ) * ((a : ℝ) / b) = ((a * ll : ℕ) : ℝ) / (b : ℝ) by push_cast; ring]
        exact (div_lt_iff₀ hb_r).2 hnat_div_r
      calc (ll : ℝ) / (2 * Real.logb 2 k) = (ll : ℝ) * (1 / (2 * Real.logb 2 k)) := by ring
        _ ≤ (ll : ℝ) * ((a : ℝ) / b) := hmul
        _ ≤ (((a * ll) / b : ℕ) : ℝ) + 1 := hfrac.le
    have hj_eq : (j n : ℝ) = (M : ℝ) + (((a * ll) / b : ℕ) : ℝ) := by
      dsimp [j]; rw [← hll_eq]; push_cast; rfl
    have hsum : ((ll : ℝ) + 2) / (2 * Real.logb 2 k) =
        (ll : ℝ) / (2 * Real.logb 2 k) + 2 / (2 * Real.logb 2 k) := by ring
    rw [hj_eq]
    linarith only [h1, hg_le, hdiv_le, hsum, hq_term, hM_ge]
  obtain ⟨lam, hlam_eq⟩ : ∃ lam : ℝ, lam = 4 + ((smallestAtLeastSize S n₀).size : ℝ) := ⟨_, rfl⟩
  have hlam_pos : 1 ≤ lam := by
    rw [hlam_eq]
    linarith [Nat.cast_nonneg (α := ℝ) (smallestAtLeastSize S n₀).size]
  have hbig := theorem_4_13_bigO hk ha_pos hb_pos hM_pos hq_hi hlam_pos
  rw [hlam_eq] at hbig
  exact theorem_4_12_of_real_scaling hn₀_pos
    (fun _ _ ht1 ht12 => Real.rpow_le_rpow (by linarith) ht12 hk_nn)
    (fun t ht => by
      have h2 := hn₀_pow t ht
      have h4 : (4 : ℝ) ≤ t := (by exact_mod_cast hn₀4 : (4 : ℝ) ≤ n₀).trans ht
      have heq : t ^ k = t * t ^ (k - 1) := by
        conv_lhs => rw [show k = 1 + (k - 1) by ring]
        rw [Real.rpow_add (by linarith), Real.rpow_one]
      rw [heq]
      nlinarith)
    (fun t ht c hc => by
      have ht_nn : 0 ≤ t := (by positivity : (0 : ℝ) ≤ n₀).trans ht
      have hc_nn : 0 ≤ c := by linarith
      rw [Real.mul_rpow hc_nn ht_nn]
      have hck : c ≤ c ^ k := by
        calc c = c ^ (1 : ℝ) := (Real.rpow_one c).symm
          _ ≤ c ^ k := Real.rpow_le_rpow_of_exponent_le hc hk.le
      exact mul_le_mul_of_nonneg_right hck (Real.rpow_nonneg ht_nn k))
    hj_pos hj_poly hST hS_print hS_gap hbig hjL

/-! ### Mersenne Primes: P-printability, Theorem 4.14, and Corollary 4.15 -/

private def llStep (q s : ℕ) : ℕ := (s * s + (q - 2)) % q

private def llRes (k : ℕ) : ℕ := (llStep (2 ^ k - 1))^[k - 2] (4 % (2 ^ k - 1))

private lemma llStep_iterate_eq_sModNat (q : ℕ) (i : ℕ) :
    (llStep q)^[i] (4 % q) = LucasLehmer.norm_num_ext.sModNat q i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [llStep, LucasLehmer.norm_num_ext.sModNat, sq]

private def testMersenneExp (k : ℕ) : Bool :=
  if k = 2 then true else if k ≤ 2 then false else decide (llRes k = 0)

private lemma testMersenneExp_iff {k : ℕ} :
    testMersenneExp k = true ↔ (mersenne k).Prime := by
  dsimp [testMersenneExp]
  split_ifs with h2 hle2
  · subst h2
    exact iff_of_true rfl (by decide : (mersenne 2).Prime)
  · simp only [false_iff]
    interval_cases k
    · simp [mersenne, Nat.not_prime_zero]
    · simp [mersenne, Nat.not_prime_one]
    · contradiction
  · have hk3 : 3 ≤ k := by omega
    rw [decide_eq_true_eq]
    dsimp [llRes]
    rw [llStep_iterate_eq_sModNat, ← Int.natCast_inj, Int.natCast_zero,
      LucasLehmer.norm_num_ext.sModNat_eq_sMod k (k - 2) (by omega),
      ← LucasLehmer.residue_eq_zero_iff_sMod_eq_zero k (by omega)]
    exact ⟨fun h => lucas_lehmer_sufficiency k (by omega) h,
      fun hp => lucas_lehmer_necessity k hk3 hp⟩

private lemma computableInPolyTime_llRes :
    ComputableInPolyTime llRes encUnary encNat := by
  have hq : ComputableInPolyTime (fun k : ℕ => 2 ^ k - 1) encUnary encNat :=
    ComputableInPolyTime.binary_sub' ComputableInPolyTime.binary_two_pow
      (ComputableInPolyTime.const 1)
  have hcount : ComputableInPolyTime (fun k : ℕ => k - 2) encUnary encUnary :=
    ComputableInPolyTime.unary_sub.comp
      (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 2))
  have hinit : ComputableInPolyTime (fun k : ℕ => 4 % (2 ^ k - 1)) encUnary encNat :=
    ComputableInPolyTime.binary_mod' (ComputableInPolyTime.const 4) hq
  have hstep : ComputableInPolyTime (fun p : ℕ × ℕ => llStep p.1 p.2)
      (encPair encNat encNat) encNat := by
    have hp1 := ComputableInPolyTime.fst encNat encNat
    have hp2 := ComputableInPolyTime.snd encNat encNat
    have hsq := ComputableInPolyTime.binary_mul' hp2 hp2
    have hq2 := ComputableInPolyTime.binary_sub' hp1 (ComputableInPolyTime.const 2)
    have hadd := ComputableInPolyTime.binary_add' hsq hq2
    exact ComputableInPolyTime.binary_mod' hadd hp1
  have hbound : PolyBounded (fun k : ℕ => (encUnary k).length) (fun k => k + 3) :=
    PolyBounded.of_forall_le 3 1 fun k => by simp [encUnary_apply]; omega
  refine ComputableInPolyTime.iterateWith hq hcount hinit hstep hbound (fun k i hi => ?_)
  rw [encNat_apply, Nat.size_eq_bits_len]
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · have hi0 : i = 0 := by omega
    subst hi0
    simp only [Function.iterate_zero, id_eq]
    have hsz : (4 % (2 ^ k - 1)).size ≤ 3 := by
      interval_cases k <;> decide
    omega
  · have hq_pos : 0 < 2 ^ k - 1 := by
      have : 4 ≤ 2 ^ k := (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hk2)
      omega
    have hlt_q : (llStep (2 ^ k - 1))^[i] (4 % (2 ^ k - 1)) < 2 ^ k - 1 := by
      cases i with
      | zero => exact Nat.mod_lt _ hq_pos
      | succ i' =>
        rw [Function.iterate_succ_apply']
        exact Nat.mod_lt _ hq_pos
    have hlt_pow : (llStep (2 ^ k - 1))^[i] (4 % (2 ^ k - 1)) < 2 ^ k := by omega
    exact (Nat.size_le.2 hlt_pow).trans (Nat.le_add_right k 3)

private lemma computableInPolyTime_testMersenneExp :
    ComputableInPolyTime testMersenneExp encUnary encBool := by
  have heq : testMersenneExp =
      fun k : ℕ => decide (k = 2) || (decide (2 < k) && decide (llRes k ≤ 0)) := by
    funext k
    dsimp [testMersenneExp]
    split_ifs <;> simp_all
  rw [heq]
  have h1 : ComputableInPolyTime (fun k : ℕ => decide (k = 2)) encUnary encBool :=
    ComputableInPolyTime.unary_eq' ComputableInPolyTime.id' (ComputableInPolyTime.const 2)
  have h2 : ComputableInPolyTime (fun k : ℕ => decide (2 < k)) encUnary encBool :=
    ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 2) ComputableInPolyTime.id'
  have h3 : ComputableInPolyTime (fun k : ℕ => decide (llRes k ≤ 0)) encUnary encBool :=
    ComputableInPolyTime.binary_le' computableInPolyTime_llRes (ComputableInPolyTime.const 0)
  exact ComputableInPolyTime.bool_or.comp
    (h1.prod (ComputableInPolyTime.bool_and.comp (h2.prod h3)))

/-- `MersennePRIMES` is P-printable unconditionally via the Lucas–Lehmer primality test. -/
theorem mersennePRIMES_pPrintable : PPrintable MersennePRIMES := by
  let enum : ℕ → List ℕ := fun n =>
    ((List.range (n + 1)).filter testMersenneExp).map mersenne
  refine ⟨fun _ hp => hp.1.pos, enum, ?_, fun n m => ?_⟩
  · have hrange : ComputableInPolyTime (fun n : ℕ => List.range (n + 1))
        encUnary (encList encUnary) :=
      ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_add.comp
          (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 1)))
    have hfilt : ComputableInPolyTime (fun n : ℕ => (List.range (n + 1)).filter testMersenneExp)
        encUnary (encList encUnary) :=
      (ComputableInPolyTime.filter computableInPolyTime_testMersenneExp).comp hrange
    have hmers : ComputableInPolyTime mersenne encUnary encNat :=
      ComputableInPolyTime.binary_sub' ComputableInPolyTime.binary_two_pow
        (ComputableInPolyTime.const 1)
    exact (ComputableInPolyTime.map hmers).comp hfilt
  · simp only [enum, List.mem_map, List.mem_filter, List.mem_range, mem_MersennePRIMES_iff]
    constructor
    · rintro ⟨k, ⟨hk_lt, hk_test⟩, rfl⟩
      have hp : (mersenne k).Prime := testMersenneExp_iff.1 hk_test
      have hk1 : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        subst hk0
        exact Nat.not_prime_zero hp
      refine ⟨⟨hp, k, rfl⟩, ?_⟩
      rw [nat_size_mersenne hk1]
      omega
    · rintro ⟨⟨hp, k, rfl⟩, hsz⟩
      have hk1 : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        subst hk0
        exact Nat.not_prime_zero hp
      rw [nat_size_mersenne hk1] at hsz
      exact ⟨k, ⟨Nat.lt_succ_of_le hsz, testMersenneExp_iff.2 hp⟩, rfl⟩

/-- **Theorem 4.14**: If the Lenstra–Pomerance–Wagstaff Conjecture holds, then for each `ε > 0`
the primes (and even `MersennePRIMES`) have an `n^(1 + ε)`-nongappy, P-printable subset. -/
theorem theorem_4_14 (hlpw : LenstraPomeranceWagstaffConjecture) {ε : ℝ} (hε : 0 < ε) :
    ∃ S ⊆ MersennePRIMES, PPrintable S ∧ IsNongappy (fun t => t ^ (1 + ε)) S := by
  obtain ⟨hinf, htend⟩ := hlpw
  let C : ℝ := Real.exp Real.eulerMascheroniConstant
  have hC_pos : 0 < C := Real.exp_pos _
  let δ : ℝ := ε / (3 * (2 + ε))
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 := by
    dsimp [δ]
    rw [div_lt_one (by positivity)]
    linarith
  have hratio_gt : (1 + δ) / (1 - δ) < 1 + ε / 2 := by
    have h1 : (1 - δ) > 0 := sub_pos.2 hδ_lt
    rw [div_lt_iff₀ h1]
    have heq : 1 - δ = (6 + 2 * ε) / (3 * (2 + ε)) := by dsimp [δ]; field_simp; ring
    have heq2 : 1 + δ = (6 + 4 * ε) / (3 * (2 + ε)) := by dsimp [δ]; field_simp; ring
    rw [heq, heq2]
    have hmul : (1 + ε / 2) * ((6 + 2 * ε) / (3 * (2 + ε))) - (6 + 4 * ε) / (3 * (2 + ε)) =
        (ε + ε ^ 2) / (3 * (2 + ε)) := by field_simp; ring
    have hdiff_pos : 0 < (ε + ε ^ 2) / (3 * (2 + ε)) := by positivity
    linarith
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 htend δ hδ_pos
  have hlog_floor : ∀ᶠ n : ℕ in atTop,
      Real.logb 2 (⌊(n : ℝ) ^ (1 + ε)⌋₊ : ℝ) ≥ (1 + ε / 2) * Real.logb 2 (n : ℝ) := by
    have htend_log : Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ)) atTop atTop :=
      (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
    have hsub : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ (n : ℝ) ^ (1 + ε) := by
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn_r : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have h1 : (2 : ℝ) ^ (1 : ℝ) ≤ (n : ℝ) ^ (1 + ε) :=
        (Real.rpow_le_rpow (by norm_num) hn_r zero_le_one).trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
      simpa using h1
    have hlog_ge : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ (n : ℝ) ∧
        (1 + ε / 2) * Real.logb 2 (n : ℝ) ≤ Real.logb 2 ((n : ℝ) ^ (1 + ε) / 2) := by
      filter_upwards [eventually_ge_atTop 2,
        htend_log.eventually_ge_atTop (2 / ε)] with n hn hln
      refine ⟨by exact_mod_cast hn, ?_⟩
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      rw [Real.logb_div (Real.rpow_pos_of_pos hn_pos _).ne' (by norm_num),
        Real.logb_rpow_eq_mul_logb_of_pos hn_pos, Real.logb_self_eq_one one_lt_two]
      have hdiv_le : 1 ≤ (ε / 2) * Real.logb 2 (n : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hln (by positivity : 0 ≤ ε / 2)
        have heq1 : (ε / 2) * (2 / ε) = 1 := by field_simp
        linarith
      linarith
    filter_upwards [hsub, hlog_ge] with n h2 ⟨_, hle⟩
    have hfl : (n : ℝ) ^ (1 + ε) / 2 ≤ (⌊(n : ℝ) ^ (1 + ε)⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one ((n : ℝ) ^ (1 + ε))
      linarith
    exact hle.trans (Real.logb_le_logb_of_le one_lt_two (by positivity) hfl)
  obtain ⟨N₂, hN₂⟩ := hlog_floor.exists_forall_of_atTop
  let n₀ := max 4 (max N₁ N₂)
  refine ⟨{m ∈ MersennePRIMES | n₀ ≤ m.size}, fun _ hm => hm.1,
    pPrintable_filter_size_ge mersennePRIMES_pPrintable n₀, ?_⟩
  have hS_ne : {m ∈ MersennePRIMES | n₀ ≤ m.size}.Nonempty := by
    obtain ⟨m, hm, hm_gt⟩ := hinf.exists_gt (2 ^ n₀)
    exact ⟨m, hm, (Nat.lt_size.2 hm_gt.le).le⟩
  refine ⟨hS_ne, fun m hm => hm.1.1.pos, fun m hm => ?_⟩
  rcases hm with ⟨⟨hm_prime, k, rfl⟩, hk_size⟩
  have hk1 : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0
    exact Nat.not_prime_zero hm_prime
  rw [nat_size_mersenne hk1] at hk_size
  let M : ℕ := ⌊(k : ℝ) ^ (1 + ε)⌋₊
  have hk4 : 4 ≤ k := (le_max_left 4 _).trans hk_size
  have hkN₁ : N₁ ≤ k := ((le_max_left N₁ N₂).trans (le_max_right 4 _)).trans hk_size
  have hkN₂ : N₂ ≤ k := ((le_max_right N₁ N₂).trans (le_max_right 4 _)).trans hk_size
  have hk_lt_M : k < M := by
    have hk_r : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
    have hM_lt := hN₂ k hkN₂
    have hk_pos : (0 : ℝ) < k := by linarith
    have hM_pos : (0 : ℝ) < M := by
      have : (2 : ℝ) ≤ (k : ℝ) ^ (1 + ε) := by
        have h1 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
        exact h1.trans (by
          simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : (1 : ℝ) ≤
            1 + ε))
      have : 2 ≤ M := Nat.le_floor (by exact_mod_cast this)
      exact_mod_cast (by omega : 0 < M)
    have hlt_log : Real.logb 2 (k : ℝ) < Real.logb 2 (M : ℝ) := by
      have hlog_pos : 0 < Real.logb 2 (k : ℝ) := Real.logb_pos one_lt_two hk_r
      nlinarith
    exact_mod_cast (Real.logb_lt_logb_iff one_lt_two hk_pos hM_pos).1 hlt_log
  have hMN₁ : N₁ ≤ M := hkN₁.trans hk_lt_M.le
  have hμk := hN₁ k hkN₁
  have hμM := hN₁ M hMN₁
  rw [Real.dist_eq, abs_lt] at hμk hμM
  have hk_log_pos : 0 < log2p (k : ℝ) := by
    rw [log2p_of_one_le (by exact_mod_cast (by omega : 1 ≤ k))]
    exact Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < k))
  have hM_log_pos : 0 < log2p (M : ℝ) := by
    rw [log2p_of_one_le (by exact_mod_cast (by omega : 1 ≤ M))]
    exact Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < M))
  have hμ_lt : mersenneCounting k < mersenneCounting M := by
    have h1 : (mersenneCounting k : ℝ) < (1 + δ) * (C * log2p (k : ℝ)) := by
      have := hμk.2
      rw [sub_lt_iff_lt_add, div_lt_iff₀ (mul_pos hC_pos hk_log_pos)] at this
      linarith
    have h2 : (1 - δ) * (C * log2p (M : ℝ)) < (mersenneCounting M : ℝ) := by
      have := hμM.1
      rw [lt_sub_iff_add_lt, lt_div_iff₀ (mul_pos hC_pos hM_log_pos)] at this
      linarith
    have h3 : (1 + δ) * (C * log2p (k : ℝ)) < (1 - δ) * (C * log2p (M : ℝ)) := by
      have hlogM := hN₂ k hkN₂
      rw [log2p_of_one_le (by exact_mod_cast (by omega : 1 ≤ k)),
        log2p_of_one_le (by exact_mod_cast (by omega : 1 ≤ M))]
      have hlog_k_pos : 0 < Real.logb 2 (k : ℝ) :=
        Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < k))
      have h4 : (1 + δ) * Real.logb 2 (k : ℝ) < (1 - δ) * ((1 + ε / 2) * Real.logb 2 (k : ℝ)) := by
        have h1δ : 0 < 1 - δ := sub_pos.2 hδ_lt
        have h' := (div_lt_iff₀ h1δ).1 hratio_gt
        nlinarith [mul_lt_mul_of_pos_right h' hlog_k_pos]
      have h5 : (1 - δ) * ((1 + ε / 2) * Real.logb 2 (k : ℝ)) ≤
          (1 - δ) * Real.logb 2 (M : ℝ) :=
        mul_le_mul_of_nonneg_left hlogM (by linarith)
      have h6 : (1 + δ) * Real.logb 2 (k : ℝ) < (1 - δ) * Real.logb 2 (M : ℝ) := h4.trans_le h5
      have := mul_lt_mul_of_pos_left h6 hC_pos
      linarith
    exact_mod_cast (h1.trans h3).trans h2
  have hex : ∃ j ∈ Finset.Ioc k M, (mersenne j).Prime := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.range (M + 1)).filter (fun j => (mersenne j).Prime) ⊆
        (Finset.range (k + 1)).filter (fun j => (mersenne j).Prime) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      refine ⟨?_, hj.2⟩
      by_contra hgt
      exact hall j (Finset.mem_Ioc.2 ⟨by omega, by omega⟩) hj.2
    have hcard := Finset.card_le_card hsub
    simp_rw [mersenneCounting_eq] at hμ_lt
    omega
  obtain ⟨j, hj_mem, hj_prime⟩ := hex
  rw [Finset.mem_Ioc] at hj_mem
  have hj1 : 1 ≤ j := by omega
  refine ⟨mersenne j, ⟨⟨hj_prime, j, rfl⟩, ?_⟩, ?_, ?_⟩
  · rw [nat_size_mersenne hj1]; omega
  · exact strictMono_mersenne hj_mem.1
  · rw [nat_size_mersenne hk1, nat_size_mersenne hj1]
    exact (by exact_mod_cast hj_mem.2 : (j : ℝ) ≤ M).trans (Nat.floor_le (by positivity))

/-- **Corollary 4.15**: If the Lenstra–Pomerance–Wagstaff Conjecture holds, then
`UP_{≤ O(log log n)} ⊆ RC_{PRIMES}` (indeed, `⊆ RC_{MersennePRIMES}`). -/
theorem corollary_4_15 {α : Type} {enc : α ↪ List Bool}
    (hlpw : LenstraPomeranceWagstaffConjecture) :
    UPleClass enc (BigO (fun n => log2p (log2p (n : ℝ)))) ⊆ RC enc MersennePRIMES ∧
      UPleClass enc (BigO (fun n => log2p (log2p (n : ℝ)))) ⊆ RC enc PRIMES := by
  have hmain : UPleClass enc (BigO (fun n => log2p (log2p (n : ℝ)))) ⊆ RC enc MersennePRIMES := by
    intro L hL
    rw [mem_UPleClass_iff] at hL
    rcases hL with ⟨f, hf_bigO, hf1, hfL⟩
    obtain ⟨K, hK_pos, hf_bound⟩ := bigO_bound_exists hf_bigO (fun _ => log2p_nonneg _)
    let ε : ℝ := 2 ^ (1 / (4 * (K : ℝ))) - 1
    have hpow_gt : 1 < (2 : ℝ) ^ (1 / (4 * (K : ℝ))) :=
      Real.one_lt_rpow one_lt_two (by positivity)
    have hε_pos : 0 < ε := sub_pos.2 hpow_gt
    obtain ⟨S, hSM, hS_print, hS_gap⟩ := theorem_4_14 hlpw hε_pos
    have hlogk_eq : Real.logb 2 (1 + ε) = 1 / (4 * (K : ℝ)) := by
      have : 1 + ε = (2 : ℝ) ^ (1 / (4 * (K : ℝ))) := by dsimp [ε]; ring
      rw [this, Real.logb_rpow zero_lt_two (by norm_num)]
    have hlog2pk : log2p (1 + ε) = 1 / (4 * (K : ℝ)) := by
      rw [log2p_of_one_le (by linarith), hlogk_eq]
    have hinv_gt : (K : ℝ) < 1 / (2 * log2p (1 + ε)) := by
      rw [hlog2pk]
      have hK_pos_r : (0 : ℝ) < K := by exact_mod_cast hK_pos
      have heq : 1 / (2 * (1 / (4 * (K : ℝ)))) = 2 * (K : ℝ) := by field_simp; ring
      linarith
    have hf_in : f ∈ {f : ℕ → ℝ | ∃ g ∈ BigO (fun _ => (1 : ℝ)),
        ∀ n, f n ≤ g n + log2p (log2p (n : ℝ)) / (2 * log2p (1 + ε))} := by
      refine ⟨fun _ => (K : ℝ), ⟨K, hK_pos, 1, Nat.one_pos, fun _ _ => by simp⟩, fun n => ?_⟩
      have hlog_nn : 0 ≤ log2p (log2p (n : ℝ)) := log2p_nonneg _
      have h1 := hf_bound n
      by_cases hx : log2p (log2p (n : ℝ)) ≤ 1
      · rw [max_eq_left hx, mul_one] at h1
        have h2 : 0 ≤ log2p (log2p (n : ℝ)) / (2 * log2p (1 + ε)) :=
          div_nonneg hlog_nn (by rw [hlog2pk]; positivity)
        linarith
      · push Not at hx
        rw [max_eq_right hx.le] at h1
        have h2 : (K : ℝ) * log2p (log2p (n : ℝ)) ≤
            log2p (log2p (n : ℝ)) / (2 * log2p (1 + ε)) := by
          rw [div_eq_mul_one_div, mul_comm (log2p (log2p (n : ℝ)))]
          exact mul_le_mul_of_nonneg_right hinv_gt.le hlog_nn
        linarith [(by exact_mod_cast hK_pos.le : (0 : ℝ) ≤ K)]
    have hmem : L ∈ UPleClass enc {f : ℕ → ℝ | ∃ g ∈ BigO (fun _ => (1 : ℝ)),
        ∀ n, f n ≤ g n + log2p (log2p (n : ℝ)) / (2 * log2p (1 + ε))} := by
      rw [mem_UPleClass_iff]
      exact ⟨f, hf_in, hf1, hfL⟩
    exact theorem_4_13 (by linarith) hSM hS_print hS_gap hmem
  exact ⟨hmain, hmain.trans (RC_mono enc mersennePRIMES_subset_PRIMES)⟩

end Papers.lipics_mfcs_2022_57
