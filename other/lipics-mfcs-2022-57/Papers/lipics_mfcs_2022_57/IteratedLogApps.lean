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

public import Papers.lipics_mfcs_2022_57.Applications
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Further Containment Applications and Witnesses (Theorem 4.19 & Corollary 4.20)

This module formalizes Theorem 4.19 (Parts 1–4) and Corollary 4.20 (Parts 1–4) of Section 4 of
Hemaspaandra, Juvekar, Nadjimzadah, and Phillips, *"Gaps, Ambiguity, and Establishing
Complexity-Class Containments via Iterative Constant-Setting"* (MFCS 2022):

* `Papers.lipics_mfcs_2022_57.theorem_4_19_part1`, `theorem_4_19_part2`,
  `theorem_4_19_part3`, `theorem_4_19_part4`: `O(n log n)`, `n^(log n)`, `n^((log n)^O(1))`, and
  `2^n`-nongappy containments.
* `Papers.lipics_mfcs_2022_57.corollary_4_20_part1`, `corollary_4_20_part2`,
  `corollary_4_20_part3`, `corollary_4_20_part4`: the corresponding implications for `RC_{PRIMES}`.
-/

public section

namespace Papers.lipics_mfcs_2022_57

open Cslib.Complexity Turing.MultiTapeTM Filter Topology

/-! ### Auxiliary lemmas -/

private lemma le_of_logb_two_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : Real.logb 2 a ≤ Real.logb 2 b) : a ≤ b := by
  have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h
  rwa [Real.rpow_logb zero_lt_two (by norm_num) ha,
    Real.rpow_logb zero_lt_two (by norm_num) hb] at this

private lemma computableInPolyTime_log_add_one {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encUnary encUnary) :
    ComputableInPolyTime (fun n => Nat.log 2 (f n) + 1) encUnary encUnary :=
  ComputableInPolyTime.unary_add.comp
    ((ComputableInPolyTime.unary_log_two.comp hf).prod (ComputableInPolyTime.const 1))

private lemma computableInPolyTime_const_add (c : ℕ) {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encUnary encUnary) :
    ComputableInPolyTime (fun n => c + f n) encUnary encUnary :=
  ComputableInPolyTime.unary_add.comp ((ComputableInPolyTime.const c).prod hf)

private lemma computableInPolyTime_add_const (c : ℕ) {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encUnary encUnary) :
    ComputableInPolyTime (fun n => f n + c) encUnary encUnary :=
  ComputableInPolyTime.unary_add.comp (hf.prod (ComputableInPolyTime.const c))

private lemma computableInPolyTime_const_mul (c : ℕ) {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encUnary encUnary) :
    ComputableInPolyTime (fun n => c * f n) encUnary encUnary :=
  ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const c).prod hf)

private lemma computableInPolyTime_div_const (c : ℕ) {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encUnary encUnary) :
    ComputableInPolyTime (fun n => f n / c) encUnary encUnary :=
  ComputableInPolyTime.unary_div.comp (hf.prod (ComputableInPolyTime.const c))

private lemma computableInPolyTime_sqrt_log :
    ComputableInPolyTime (fun n : ℕ => (Nat.log 2 (n + 2) + 1).sqrt) encUnary encUnary := by
  have harg : ComputableInPolyTime (fun n : ℕ => Nat.log 2 (n + 2) + 1) encUnary encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_log_two.comp
        (ComputableInPolyTime.unary_add.comp
          (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 2)))).prod
        (ComputableInPolyTime.const 1))
  have hsqrt : ComputableInPolyTime (fun n : ℕ => (Nat.log 2 (n + 2) + 1).sqrt)
      encUnary encNat :=
    ComputableInPolyTime.binary_sqrt' (ComputableInPolyTime.unary_to_binary.comp harg)
  have hcap : ComputableInPolyTime (fun n : ℕ => n + 2) encUnary encUnary :=
    ComputableInPolyTime.unary_add.comp
      (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 2))
  have hmin := ComputableInPolyTime.binary_min_unary' hcap hsqrt
  convert hmin using 1
  funext n
  have h1 : Nat.log 2 (n + 2) + 1 ≤ n + 2 := by
    have hlog := Nat.log_le_self 2 (n + 2)
    by_cases h0 : Nat.log 2 (n + 2) = 0
    · omega
    · have := Nat.pow_log_le_self 2 (by omega : n + 2 ≠ 0)
      have h2m : Nat.log 2 (n + 2) + 1 ≤ 2 ^ Nat.log 2 (n + 2) := by
        induction Nat.log 2 (n + 2) with
        | zero => omega
        | succ k ih =>
          rw [Nat.pow_succ]
          have := Nat.one_le_pow k 2 (by decide)
          omega
      omega
  have hsq : (Nat.log 2 (n + 2) + 1).sqrt ≤ n + 2 :=
    (Nat.sqrt_le_self _).trans h1
  exact (Nat.min_eq_right hsq).symm

private lemma rpow_sub_log_bound {q : ℝ} (hq0 : 0 < q) :
    ∀ᶠ x : ℝ in atTop, Real.logb 2 x ≤ x ^ q := by
  have ho : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ q) :=
    isLittleO_log_rpow_atTop hq0
  have hln2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  filter_upwards [eventually_ge_atTop 1, ho.bound hln2] with x hx hb
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hpow_nn : 0 ≤ x ^ q := Real.rpow_nonneg (by linarith) q
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog_nn, abs_of_nonneg hpow_nn] at hb
  rw [Real.logb]
  exact (div_le_iff₀ hln2).2 (by linarith)

private lemma log2p_3_lt (n : ℕ) :
    log2p (log2p (log2p (n : ℝ))) <
      (Nat.log 2 (Nat.log 2 (Nat.log 2 (n + 16) + 1) + 1) : ℝ) + 1 := by
  have h2 := log2p_log2p_lt_nat_log_add_two n
  have hmono : Nat.log 2 (n + 4) + 1 ≤ Nat.log 2 (n + 16) + 1 :=
    Nat.succ_le_succ (Nat.log_mono_right (by omega))
  have hll2 : log2p (log2p (n : ℝ)) <
      ((Nat.log 2 (Nat.log 2 (n + 16) + 1) + 1 : ℕ) : ℝ) + 1 := by
    have hlog := Nat.log_mono_right (b := 2) hmono
    have hlog_r : (Nat.log 2 (Nat.log 2 (n + 4) + 1) : ℝ) ≤
        Nat.log 2 (Nat.log 2 (n + 16) + 1) := by exact_mod_cast hlog
    push_cast
    linarith
  by_cases h1 : log2p (log2p (n : ℝ)) ≤ 1
  · rw [log2p_of_le_one h1]
    have : (0 : ℝ) ≤ Nat.log 2 (Nat.log 2 (Nat.log 2 (n + 16) + 1) + 1) := Nat.cast_nonneg _
    linarith
  · push Not at h1
    set m := Nat.log 2 (Nat.log 2 (n + 16) + 1) + 1
    have hlt_pow : m + 1 ≤ 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self one_lt_two m
    have hlt2 : log2p (log2p (n : ℝ)) < ((2 ^ (Nat.log 2 m + 1) : ℕ) : ℝ) := by
      have hpow_r : ((m : ℝ) + 1) ≤ ((2 ^ (Nat.log 2 m + 1) : ℕ) : ℝ) := by
        exact_mod_cast hlt_pow
      have hll : log2p (log2p (n : ℝ)) < (m : ℝ) + 1 := by
        dsimp [m]; exact hll2
      exact hll.trans_le hpow_r
    rw [log2p_of_one_le h1.le, Real.logb_lt_iff_lt_rpow one_lt_two (lt_trans zero_lt_one h1)]
    have hlt_r : log2p (log2p (n : ℝ)) < (2 : ℝ) ^ ((Nat.log 2 m + 1 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hlt2
    push_cast at hlt_r
    exact hlt_r

private lemma log2p_4_lt (n : ℕ) :
    log2p (log2p (log2p (log2p (n : ℝ)))) <
      (Nat.log 2 (Nat.log 2 (Nat.log 2 (Nat.log 2 (n + 16) + 1) + 1) + 1) : ℝ) + 1 := by
  have h3 := log2p_3_lt n
  set m := Nat.log 2 (Nat.log 2 (Nat.log 2 (n + 16) + 1) + 1) + 1
  by_cases h1 : log2p (log2p (log2p (n : ℝ))) ≤ 1
  · rw [log2p_of_le_one h1]
    have : (0 : ℝ) ≤ Nat.log 2 m := Nat.cast_nonneg _
    linarith
  · push Not at h1
    have hlt_pow : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self one_lt_two m
    have h3' : log2p (log2p (log2p (n : ℝ))) < ((2 ^ (Nat.log 2 m + 1) : ℕ) : ℝ) := by
      have hpow_r : (m : ℝ) < ((2 ^ (Nat.log 2 m + 1) : ℕ) : ℝ) := by exact_mod_cast hlt_pow
      have hm_r : log2p (log2p (log2p (n : ℝ))) < (m : ℝ) := by
        dsimp [m]; push_cast; exact h3
      exact hm_r.trans hpow_r
    rw [log2p_of_one_le h1.le, Real.logb_lt_iff_lt_rpow one_lt_two (lt_trans zero_lt_one h1)]
    have h3_r : log2p (log2p (log2p (n : ℝ))) < (2 : ℝ) ^ ((Nat.log 2 m + 1 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast h3'
    push_cast at h3_r
    exact h3_r

/-! ### Theorem 4.19 Part 1 (`O(n log n)`-nongappiness) -/

/-- **Theorem 4.19 (1)**: If `T ⊆ ℕ⁺` has an `O(n log n)`-nongappy, P-printable subset, then
`UP_{≤ O(√(log n))} ⊆ RC_T`. -/
theorem theorem_4_19_part1 {α : Type} {enc : α ↪ List Bool}
    {T S : Set ℕ} (hST : S ⊆ T) (hS_print : PPrintable S) (hS_gap : IsNLogNNongappy S) :
    UPleClass enc (BigO (fun n => Real.sqrt (log2p (n : ℝ)))) ⊆ RC enc T := by
  obtain ⟨⟨m₀, hm₀⟩, hS_pos, f_gap, hf_bigO, hgap⟩ := hS_gap
  obtain ⟨C₀, _, hC₀⟩ := bigO_bound_exists hf_bigO
    (fun n => mul_nonneg (Nat.cast_nonneg n) (log2p_nonneg n))
  let C : ℕ := max C₀ 4
  have hC4 : 4 ≤ C := le_max_right C₀ 4
  let S' : Set ℕ := {m ∈ S | 4 ≤ m.size}
  have hS'T : S' ⊆ T := fun _ hm => hST hm.1
  have hS'_print : PPrintable S' := pPrintable_filter_size_ge hS_print 4
  let F : ℝ → ℝ := fun t => (C : ℝ) * t * log2p t
  have hS'_gap : IsNongappy F S' := by
    have hS_inf : S.Infinite := by
      rw [Set.infinite_iff_exists_gt]
      intro N
      have hex : ∀ d : ℕ, ∃ m ∈ S, m₀ + d ≤ m := by
        intro d
        induction d with
        | zero => exact ⟨m₀, hm₀, le_rfl⟩
        | succ d ih =>
          rcases ih with ⟨m, hmS, hmd⟩
          obtain ⟨m', hm'S, hmm', _⟩ := hgap m hmS
          exact ⟨m', hm'S, by omega⟩
      obtain ⟨m, hmS, hm⟩ := hex (N + 1)
      exact ⟨m, hmS, by omega⟩
    have hne : S'.Nonempty := by
      obtain ⟨m, hmS, hm⟩ := hS_inf.exists_gt (2 ^ 4)
      exact ⟨m, hmS, (Nat.lt_size.2 hm.le).le⟩
    refine ⟨hne, fun m hm => hS_pos m hm.1, fun m hm => ?_⟩
    obtain ⟨m', hm'S, hmm', hlen⟩ := hgap m hm.1
    have h4 : 4 ≤ m'.size := hm.2.trans (Nat.size_le_size hmm'.le)
    refine ⟨m', ⟨hm'S, h4⟩, hmm', hlen.trans ?_⟩
    have h1 : (m.size : ℝ) * log2p (m.size : ℝ) ≥ 8 := by
      have hm4 : (4 : ℝ) ≤ m.size := by exact_mod_cast hm.2
      have hlog : (2 : ℝ) ≤ log2p (m.size : ℝ) := by
        rw [log2p_of_one_le (by linarith)]
        exact (Real.le_logb_iff_rpow_le one_lt_two (by linarith)).2
          (by rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]; linarith)
      nlinarith
    have hmax : max 1 ((m.size : ℝ) * log2p (m.size : ℝ)) = (m.size : ℝ) * log2p (m.size : ℝ) :=
      max_eq_right (by linarith)
    have hC₀_le : (C₀ : ℝ) ≤ C := by exact_mod_cast le_max_left C₀ 4
    have hbound := hC₀ m.size
    rw [hmax] at hbound
    calc f_gap m.size ≤ (C₀ : ℝ) * ((m.size : ℝ) * log2p (m.size : ℝ)) := hbound
      _ ≤ (C : ℝ) * ((m.size : ℝ) * log2p (m.size : ℝ)) :=
        mul_le_mul_of_nonneg_right hC₀_le (by linarith)
      _ = F (m.size : ℝ) := by dsimp [F]; ring
  intro L hL
  rw [mem_UPleClass_iff] at hL
  rcases hL with ⟨g, hg_bigO, _, hgL⟩
  obtain ⟨d, hd_pos, hgd⟩ := bigO_bound_exists hg_bigO (fun _ => Real.sqrt_nonneg _)
  let j : ℕ → ℕ := fun n => d * ((Nat.log 2 (n + 2) + 1).sqrt + 1)
  have hj_pos : ∀ n, 0 < j n := fun n => Nat.mul_pos hd_pos (Nat.succ_pos _)
  have hj_poly : ComputableInPolyTime j encUnary encUnary :=
    ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.const d).prod
        (ComputableInPolyTime.unary_add.comp
          (computableInPolyTime_sqrt_log.prod (ComputableInPolyTime.const 1))))
  have hjL : L ∈ UPle enc j := by
    rw [UPle_eq_UPleReal]
    refine UPleReal_mono enc (fun n => ?_) hgL
    have hlog_lt := log2p_lt_nat_log_add_one n
    have hsqrt_le : Real.sqrt (log2p (n : ℝ)) ≤
        ((Nat.log 2 (n + 2) + 1).sqrt + 1 : ℕ) := by
      have h1 : Real.sqrt (log2p (n : ℝ)) ≤ Real.sqrt ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by push_cast; exact hlog_lt.le)
      have hlt : Nat.log 2 (n + 2) + 1 < ((Nat.log 2 (n + 2) + 1).sqrt + 1) ^ 2 :=
        Nat.lt_succ_sqrt' _
      have h2 : Real.sqrt ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ) ≤
          ((Nat.log 2 (n + 2) + 1).sqrt + 1 : ℕ) := by
        rw [Real.sqrt_le_iff]
        refine ⟨Nat.cast_nonneg _, ?_⟩
        exact_mod_cast hlt.le
      exact h1.trans h2
    have hmax : max 1 (Real.sqrt (log2p (n : ℝ))) ≤
        ((Nat.log 2 (n + 2) + 1).sqrt + 1 : ℕ) := by
      refine max_le ?_ hsqrt_le
      exact_mod_cast Nat.succ_pos _
    have := (hgd n).trans (mul_le_mul_of_nonneg_left hmax (Nat.cast_nonneg d))
    simpa [j, Nat.cast_mul] using this
  let s₁ := smallestAtLeastSize S' 4
  let lam : ℝ := 4 + (s₁.size : ℝ)
  have hlam4 : 4 ≤ lam := by dsimp [lam]; linarith [Nat.cast_nonneg (α := ℝ) s₁.size]
  have hstep_log : ∀ᶠ n : ℕ in atTop,
      (16 : ℝ) ≤ n ∧
      Real.logb 2 ((j n : ℝ) * lam) +
        (j n : ℝ) * (Real.logb 2 (C : ℝ) + Real.logb 2 (Real.logb 2 (n : ℝ))) ≤
          Real.logb 2 (n : ℝ) := by
    have ht_log : Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ)) atTop atTop :=
      (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
    have hrpow := ht_log.eventually (rpow_sub_log_bound (show (0 : ℝ) < 1 / 4 by norm_num))
    have ht_root : Tendsto (fun y : ℝ => y ^ ((1 : ℝ) / 4)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    let M₁ : ℝ := 2 * (d : ℝ) * (Real.logb 2 (C : ℝ) + 4) + 1
    filter_upwards [eventually_ge_atTop 16, hrpow, ht_log.eventually_ge_atTop 4,
      (ht_root.comp ht_log).eventually_ge_atTop (4 * M₁),
      ht_log.eventually_ge_atTop (4 * Real.logb 2 ((2 * d * lam + 1) + 1))] with
        n hn16 hrb hl4 hrt hlj
    refine ⟨by exact_mod_cast hn16, ?_⟩
    set Ln : ℝ := Real.logb 2 (n : ℝ)
    dsimp only [Function.comp_apply] at hrt
    have hL4 : 4 ≤ Ln := hl4
    have hj_bound : (j n : ℝ) ≤ 2 * (d : ℝ) * Real.sqrt Ln := by
      have hlog_nat : (Nat.log 2 (n + 2) + 1 : ℝ) ≤ Ln + 2 := by
        have h1 : (Nat.log 2 (n + 2) : ℝ) ≤ Real.logb 2 (n + 2 : ℕ) := by
          have hpow : (2 ^ Nat.log 2 (n + 2) : ℝ) ≤ (n + 2 : ℕ) := by
            exact_mod_cast Nat.pow_log_le_self 2 (by omega)
          rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity)]
          simpa [Real.rpow_natCast] using hpow
        have h2 : Real.logb 2 (n + 2 : ℕ) ≤ Real.logb 2 (2 * n : ℝ) :=
          Real.logb_le_logb_of_le one_lt_two (by positivity)
            (by exact_mod_cast (by omega : n + 2 ≤ 2 * n))
        have h3 : Real.logb 2 (2 * n : ℝ) = 1 + Ln := by
          rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one one_lt_two]
        linarith
      have hsq1 : ((Nat.log 2 (n + 2) + 1).sqrt : ℝ) ≤ Real.sqrt (Ln + 2) := by
        have hle : ((Nat.log 2 (n + 2) + 1).sqrt ^ 2 : ℝ) ≤ Ln + 2 := by
          have : ((Nat.log 2 (n + 2) + 1).sqrt ^ 2 : ℕ) ≤ Nat.log 2 (n + 2) + 1 := Nat.sqrt_le' _
          exact (by exact_mod_cast this : ((Nat.log 2 (n + 2) + 1).sqrt ^ 2 : ℝ) ≤
            (Nat.log 2 (n + 2) + 1 : ℝ)).trans hlog_nat
        exact Real.le_sqrt_of_sq_le hle
      have hsq2 : Real.sqrt (Ln + 2) ≤ 2 * Real.sqrt Ln - 1 := by
        have hsqL : 2 ≤ Real.sqrt Ln := by
          have : (2 : ℝ) ^ 2 ≤ Ln := by linarith
          exact Real.le_sqrt_of_sq_le this
        have hsq_exp : (2 * Real.sqrt Ln - 1) ^ 2 = 4 * Ln - 4 * Real.sqrt Ln + 1 := by
          rw [sub_sq, mul_pow, Real.sq_sqrt (by linarith)]; ring
        have hsq_le : Ln + 2 ≤ (2 * Real.sqrt Ln - 1) ^ 2 := by
          have : Real.sqrt Ln ≤ Ln := by
            have := Real.sqrt_le_sqrt (show Ln ≤ Ln * Ln by nlinarith)
            simpa [Real.sqrt_mul_self (by linarith : 0 ≤ Ln)] using this
          nlinarith
        exact Real.sqrt_le_iff.2 ⟨by linarith, hsq_le⟩
      have hj_le : ((Nat.log 2 (n + 2) + 1).sqrt : ℝ) + 1 ≤ 2 * Real.sqrt Ln := by linarith
      dsimp [j]
      push_cast
      calc (d : ℝ) * (((Nat.log 2 (n + 2) + 1).sqrt : ℝ) + 1)
          ≤ (d : ℝ) * (2 * Real.sqrt Ln) :=
            mul_le_mul_of_nonneg_left hj_le (Nat.cast_nonneg _)
        _ = 2 * (d : ℝ) * Real.sqrt Ln := by ring
    have hjlam_le : (j n : ℝ) * lam ≤ (2 * (d : ℝ) * lam + 1) * Ln := by
      have hsq_L : Real.sqrt Ln ≤ Ln := by
        have := Real.sqrt_le_sqrt (show Ln ≤ Ln * Ln by nlinarith)
        simpa [Real.sqrt_mul_self (by linarith : 0 ≤ Ln)] using this
      have hj_r : (j n : ℝ) ≤ 2 * (d : ℝ) * Ln :=
        hj_bound.trans (mul_le_mul_of_nonneg_left hsq_L (by positivity))
      have hmul := mul_le_mul_of_nonneg_right hj_r (by linarith : 0 ≤ lam)
      nlinarith
    have hterm1 : Real.logb 2 ((j n : ℝ) * lam) ≤ Ln / 2 := by
      have hjlam_pos : 0 < (j n : ℝ) * lam := by
        have : (1 : ℝ) ≤ j n := by exact_mod_cast hj_pos n
        positivity
      have h1 : Real.logb 2 ((j n : ℝ) * lam) ≤ Real.logb 2 ((2 * d * lam + 1) * Ln) :=
        Real.logb_le_logb_of_le one_lt_two hjlam_pos hjlam_le
      have h2 : Real.logb 2 ((2 * d * lam + 1) * Ln) =
          Real.logb 2 (2 * d * lam + 1) + Real.logb 2 Ln :=
        Real.logb_mul (by positivity) (by linarith)
      have h3 : Real.logb 2 (2 * d * lam + 1) ≤ Ln / 4 := by
        have hlt1 : Real.logb 2 (2 * d * lam + 1) ≤ Real.logb 2 ((2 * d * lam + 1) + 1) :=
          Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith)
        linarith
      have h4 : Real.logb 2 Ln ≤ Ln / 4 := by
        have hlogC : 0 ≤ Real.logb 2 (C : ℝ) :=
          Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ C))
        have hM1 : 1 ≤ M₁ := by dsimp [M₁]; nlinarith [show (0 : ℝ) ≤ d by positivity]
        have hLn4 : 4 ≤ Ln ^ ((1 : ℝ) / 4) := by linarith
        have h1' : 4 * Ln ^ ((1 : ℝ) / 4) ≤ Ln ^ ((1 : ℝ) / 4) * Ln ^ ((1 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right hLn4 (by positivity)
        have hsq_prod : Ln ^ ((1 : ℝ) / 4) * Ln ^ ((1 : ℝ) / 4) = Real.sqrt Ln := by
          rw [← Real.rpow_add (by linarith), Real.sqrt_eq_rpow]
          norm_num
        have hsq_L : Real.sqrt Ln ≤ Ln := by
          have := Real.sqrt_le_sqrt (show Ln ≤ Ln * Ln by nlinarith)
          simpa [Real.sqrt_mul_self (by linarith : 0 ≤ Ln)] using this
        have h_pow_le : Ln ^ ((1 : ℝ) / 4) ≤ Ln / 4 := by linarith
        exact hrb.trans h_pow_le
      linarith
    have hterm2 : (j n : ℝ) * (Real.logb 2 (C : ℝ) + Real.logb 2 Ln) ≤ Ln / 2 := by
      have hlogL_pos : 0 ≤ Real.logb 2 Ln := Real.logb_nonneg one_lt_two (by linarith)
      have hlogC_pos : 0 ≤ Real.logb 2 (C : ℝ) :=
        Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ C))
      have h1 : Real.logb 2 (C : ℝ) + Real.logb 2 Ln ≤
          (Real.logb 2 (C : ℝ) + 4) * Ln ^ ((1 : ℝ) / 4) := by
        have hL1 : 1 ≤ Ln ^ ((1 : ℝ) / 4) := Real.one_le_rpow (by linarith) (by norm_num)
        nlinarith [hrb]
      have hsq_eq : Real.sqrt Ln = Ln ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow Ln
      have hprod : Real.sqrt Ln * Ln ^ ((1 : ℝ) / 4) = Ln ^ ((3 : ℝ) / 4) := by
        rw [hsq_eq, ← Real.rpow_add (by linarith)]; norm_num
      have hprod2 : Ln ^ ((3 : ℝ) / 4) * Ln ^ ((1 : ℝ) / 4) = Ln := by
        rw [← Real.rpow_add (by linarith)]; norm_num
      have h2 : (j n : ℝ) * (Real.logb 2 (C : ℝ) + Real.logb 2 Ln) ≤
          M₁ * Ln ^ ((3 : ℝ) / 4) := by
        have hmul := mul_le_mul hj_bound h1 (by positivity) (by positivity)
        have hM : 2 * (d : ℝ) * (Real.logb 2 (C : ℝ) + 4) ≤ M₁ := by dsimp [M₁]; linarith
        calc (j n : ℝ) * (Real.logb 2 (C : ℝ) + Real.logb 2 Ln)
            ≤ (2 * (d : ℝ) * Real.sqrt Ln) *
                ((Real.logb 2 (C : ℝ) + 4) * Ln ^ ((1 : ℝ) / 4)) := hmul
          _ = (2 * (d : ℝ) * (Real.logb 2 (C : ℝ) + 4)) *
                (Real.sqrt Ln * Ln ^ ((1 : ℝ) / 4)) := by ring
          _ = (2 * (d : ℝ) * (Real.logb 2 (C : ℝ) + 4)) * Ln ^ ((3 : ℝ) / 4) := by rw [hprod]
          _ ≤ M₁ * Ln ^ ((3 : ℝ) / 4) := mul_le_mul_of_nonneg_right hM (by positivity)
      have h3 : 4 * M₁ * Ln ^ ((3 : ℝ) / 4) ≤ Ln := by
        have hmul := mul_le_mul_of_nonneg_right hrt (show 0 ≤ Ln ^ ((3 : ℝ) / 4) by positivity)
        calc 4 * M₁ * Ln ^ ((3 : ℝ) / 4)
            ≤ Ln ^ ((1 : ℝ) / 4) * Ln ^ ((3 : ℝ) / 4) := hmul
          _ = Ln ^ ((3 : ℝ) / 4) * Ln ^ ((1 : ℝ) / 4) := by ring
          _ = Ln := hprod2
      linarith
    linarith
  obtain ⟨N₀, hN₀⟩ := hstep_log.exists_forall_of_atTop
  have hbig : (fun n => F^[j n] ((j n : ℝ) * lam)) ∈ BigO (fun n => (n : ℝ) ^ 1) := by
    refine ⟨1, Nat.one_pos, max 16 N₀, by positivity, fun n hn => ?_⟩
    have hnN₀ : N₀ ≤ n := (le_max_right 16 N₀).trans hn
    obtain ⟨hn16, hbound_n⟩ := hN₀ n hnN₀
    have hrec : ∀ r ≤ j n,
        F^[r] ((j n : ℝ) * lam) ≤ (n : ℝ) ∧
        4 ≤ F^[r] ((j n : ℝ) * lam) ∧
        Real.logb 2 (F^[r] ((j n : ℝ) * lam)) ≤
          Real.logb 2 ((j n : ℝ) * lam) +
            (r : ℝ) * (Real.logb 2 (C : ℝ) + Real.logb 2 (Real.logb 2 (n : ℝ))) := by
      intro r hr
      induction r with
      | zero =>
        have hlam_ge : 4 ≤ (j n : ℝ) * lam := by
          have : (1 : ℝ) ≤ j n := by exact_mod_cast hj_pos n
          nlinarith
        have hj_le_log : Real.logb 2 ((j n : ℝ) * lam) ≤ Real.logb 2 (n : ℝ) := by
          have hlogC : 0 ≤ Real.logb 2 (C : ℝ) :=
            Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ C))
          have hloglog : 0 ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) := by
            have : 2 ≤ Real.logb 2 (n : ℝ) :=
              (Real.le_logb_iff_rpow_le one_lt_two (by linarith)).2
                (by rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]; linarith)
            exact Real.logb_nonneg one_lt_two (by linarith)
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (j n)) (add_nonneg hlogC hloglog)]
        have hval_le : (j n : ℝ) * lam ≤ (n : ℝ) :=
          le_of_logb_two_le (by linarith) (by linarith) hj_le_log
        simp only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_mul, add_zero]
        exact ⟨hval_le, hlam_ge, le_rfl⟩
      | succ r ih =>
        obtain ⟨hih_le, hih_4, hih_log⟩ := ih (Nat.le_of_succ_le hr)
        rw [Function.iterate_succ_apply']
        set x := F^[r] ((j n : ℝ) * lam)
        have hFx_pos : 0 < F x := by
          dsimp [F]
          have hlog2 : 2 ≤ log2p x := by
            rw [log2p_of_one_le (by linarith)]
            exact (Real.le_logb_iff_rpow_le one_lt_two (by linarith)).2
              (by rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]; linarith)
          have hCr : (4 : ℝ) ≤ C := by exact_mod_cast hC4
          have hCx : 16 ≤ (C : ℝ) * x := by nlinarith
          nlinarith
        have hx_log : log2p x = Real.logb 2 x := log2p_of_one_le (by linarith)
        have hlogx_le : log2p x ≤ Real.logb 2 (n : ℝ) := by
          rw [hx_log]
          exact Real.logb_le_logb_of_le one_lt_two (by linarith) hih_le
        have hF_le : F x ≤ (C : ℝ) * x * Real.logb 2 (n : ℝ) := by
          dsimp [F]
          have hCx_nn : 0 ≤ (C : ℝ) * x := by positivity
          exact mul_le_mul_of_nonneg_left hlogx_le hCx_nn
        have hF_log_le : Real.logb 2 (F x) ≤
            Real.logb 2 x + (Real.logb 2 (C : ℝ) + Real.logb 2 (Real.logb 2 (n : ℝ))) := by
          have hlogn_pos : 0 < Real.logb 2 (n : ℝ) :=
            Real.logb_pos one_lt_two (by linarith)
          have h1 := Real.logb_le_logb_of_le one_lt_two hFx_pos hF_le
          have h2 : Real.logb 2 ((C : ℝ) * x * Real.logb 2 (n : ℝ)) =
              Real.logb 2 (C : ℝ) + Real.logb 2 x + Real.logb 2 (Real.logb 2 (n : ℝ)) := by
            rw [Real.logb_mul (by positivity) hlogn_pos.ne',
              Real.logb_mul (by positivity) (by linarith)]
          linarith
        have hlogC : 0 ≤ Real.logb 2 (C : ℝ) :=
          Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ C))
        have hloglog : 0 ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) := by
          have : 2 ≤ Real.logb 2 (n : ℝ) :=
            (Real.le_logb_iff_rpow_le one_lt_two (by linarith)).2
              (by rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]; linarith)
          exact Real.logb_nonneg one_lt_two (by linarith)
        have hr_le : ((r + 1 : ℕ) : ℝ) ≤ j n := by exact_mod_cast hr
        have hlog_step : Real.logb 2 (F x) ≤
            Real.logb 2 ((j n : ℝ) * lam) +
              ((r + 1 : ℕ) : ℝ) * (Real.logb 2 (C : ℝ) + Real.logb 2 (Real.logb 2 (n : ℝ))) := by
          push_cast; linarith
        have hlog_n : Real.logb 2 (F x) ≤ Real.logb 2 (n : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_right hr_le (add_nonneg hlogC hloglog)
          linarith
        have hval_n : F x ≤ n := le_of_logb_two_le hFx_pos (by linarith) hlog_n
        have hFx_4 : 4 ≤ F x := by
          dsimp [F]
          have hlog2 : 2 ≤ log2p x := by
            rw [log2p_of_one_le (by linarith)]
            exact (Real.le_logb_iff_rpow_le one_lt_two (by linarith)).2
              (by rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]; linarith)
          have hCr : (4 : ℝ) ≤ C := by exact_mod_cast hC4
          have hCx : 16 ≤ (C : ℝ) * x := by nlinarith
          nlinarith
        exact ⟨hval_n, hFx_4, hlog_step⟩
    simpa using (hrec (j n) le_rfl).1
  exact theorem_4_12_of_real_scaling (n₀ := 4) (by decide)
    (fun t₁ t₂ ht₁ ht12 => by
      have ht1_4 : (4 : ℝ) ≤ t₁ := by simpa using ht₁
      dsimp [F]
      exact mul_le_mul (mul_le_mul_of_nonneg_left ht12 (Nat.cast_nonneg _))
        (log2p_monotone ht12) (log2p_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (by linarith)))
    (fun t ht => by
      have ht4 : (4 : ℝ) ≤ t := by simpa using ht
      dsimp [F]
      have hC_r : (4 : ℝ) ≤ C := by exact_mod_cast hC4
      have hlog : 2 ≤ log2p t := by
        rw [log2p_of_one_le (by linarith)]
        exact (Real.le_logb_iff_rpow_le one_lt_two (by linarith)).2
          (by rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]; linarith)
      have hCt : 16 ≤ (C : ℝ) * t := by nlinarith
      nlinarith)
    (fun t ht c hc => by
      have ht4 : (4 : ℝ) ≤ t := by simpa using ht
      dsimp [F]
      have hlog : log2p t ≤ log2p (c * t) := log2p_monotone (le_mul_of_one_le_left (by linarith) hc)
      calc c * ((C : ℝ) * t * log2p t) = ((C : ℝ) * (c * t)) * log2p t := by ring
        _ ≤ ((C : ℝ) * (c * t)) * log2p (c * t) :=
          mul_le_mul_of_nonneg_left hlog (mul_nonneg (Nat.cast_nonneg _) (by nlinarith)))
    hj_pos hj_poly hS'T hS'_print hS'_gap hbig hjL

/-! ### Theorem 4.19 Parts 2 & 3 (`n^{log n}` and `n^{(log n)^{O(1)}}`-nongappiness) -/

private lemma polyLogExp_iterate_eq {d : ℕ} (hd : 1 ≤ d) :
    ∀ (r : ℕ) {t : ℝ}, 8 ≤ t →
      Real.logb 2 ((fun x : ℝ => x ^ (log2p x) ^ d)^[r] t) =
        (Real.logb 2 t) ^ ((d + 1) ^ r) ∧
      8 ≤ (fun x : ℝ => x ^ (log2p x) ^ d)^[r] t := by
  intro r
  induction r with
  | zero => intro t ht; simp [ht]
  | succ r ih =>
    intro t ht
    obtain ⟨ih_log, ih_8⟩ := ih ht
    rw [Function.iterate_succ_apply']
    set x := (fun x : ℝ => x ^ (log2p x) ^ d)^[r] t
    have hlog_eq : Real.logb 2 (x ^ (log2p x) ^ d) = (Real.logb 2 x) ^ (d + 1) := by
      rw [log2p_of_one_le (by linarith), Real.logb_rpow_eq_mul_logb_of_pos (by linarith)]
      ring
    have hFx_8 : 8 ≤ x ^ (log2p x) ^ d := by
      have hlogx : 3 ≤ Real.logb 2 x :=
        (Real.le_logb_iff_rpow_le one_lt_two (by linarith)).2
          (by rw [show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num]; linarith)
      have h1 : 3 ≤ (Real.logb 2 x) ^ (d + 1) := by
        have : (3 : ℝ) ^ 1 ≤ (Real.logb 2 x) ^ (d + 1) :=
          (pow_le_pow_left₀ (by norm_num) hlogx _).trans
            (pow_le_pow_right₀ (by linarith) (by omega : 1 ≤ d + 1))
        simpa using this
      have hFx_pos : 0 < x ^ (log2p x) ^ d := by positivity
      rw [← hlog_eq] at h1
      have h8 := (Real.le_logb_iff_rpow_le one_lt_two hFx_pos).1 h1
      rw [show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num] at h8
      exact h8
    refine ⟨?_, hFx_8⟩
    rw [hlog_eq, ih_log, ← pow_mul, pow_succ]

private lemma polyLogExp_finish_bigO {d : ℕ} (hd : 1 ≤ d) {S' : Set ℕ}
    (hS'_gap : IsNongappy (fun t => t ^ (log2p t) ^ d) S')
    {j : ℕ → ℕ} (hj_pos : ∀ n, 0 < j n)
    (hj_le_log : ∀ᶠ n : ℕ in atTop,
      (16 : ℝ) ≤ n ∧
      (d + 1 : ℝ) ^ j n *
        Real.logb 2 (Real.logb 2 ((j n : ℝ) * (4 + ((smallestAtLeastSize S' 8).size : ℝ)))) ≤
          Real.logb 2 (Real.logb 2 (n : ℝ))) :
    (fun n => (fun t : ℝ => t ^ (log2p t) ^ d)^[j n]
      ((j n : ℝ) * (4 + ((smallestAtLeastSize S' 8).size : ℝ)))) ∈
        BigO (fun n => (n : ℝ) ^ 1) := by
  let lam := 4 + ((smallestAtLeastSize S' 8).size : ℝ)
  have hlam8 : 8 ≤ lam := by
    have : 8 ≤ (smallestAtLeastSize S' 8).size := (smallestAtLeastSize_mem hS'_gap 8).2
    have : (8 : ℝ) ≤ (smallestAtLeastSize S' 8).size := by exact_mod_cast this
    dsimp [lam]; linarith
  obtain ⟨N₀, hN₀⟩ := hj_le_log.exists_forall_of_atTop
  refine ⟨1, Nat.one_pos, max 16 N₀, by positivity, fun n hn => ?_⟩
  obtain ⟨hn16, hbound⟩ := hN₀ n ((le_max_right 16 N₀).trans hn)
  have hj1 : 1 ≤ j n := hj_pos n
  have hjlam8 : 8 ≤ (j n : ℝ) * lam := by
    have : (1 : ℝ) ≤ j n := by exact_mod_cast hj1
    nlinarith
  obtain ⟨hlog_it, _⟩ := polyLogExp_iterate_eq hd (j n) hjlam8
  have hlog_jl_gt : 3 ≤ Real.logb 2 ((j n : ℝ) * lam) :=
    (Real.le_logb_iff_rpow_le one_lt_two (by linarith)).2
      (by rw [show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num]; linarith)
  have hlogn_pos : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos one_lt_two (by linarith)
  have hstep1 : Real.logb 2 (Real.logb 2 ((j n : ℝ) * lam) ^ ((d + 1) ^ j n)) ≤
      Real.logb 2 (Real.logb 2 (n : ℝ)) := by
    rw [Real.logb_pow]
    push_cast
    exact hbound
  have hstep2 : (Real.logb 2 ((j n : ℝ) * lam)) ^ ((d + 1) ^ j n) ≤ Real.logb 2 (n : ℝ) :=
    le_of_logb_two_le (by positivity) hlogn_pos hstep1
  rw [← hlog_it] at hstep2
  have hF_pos : 0 < (fun x : ℝ => x ^ (log2p x) ^ d)^[j n] ((j n : ℝ) * lam) :=
    lt_of_lt_of_le (by norm_num) (polyLogExp_iterate_eq hd (j n) hjlam8).2
  have hfinal := le_of_logb_two_le hF_pos (by linarith) hstep2
  dsimp only
  rw [Nat.cast_one, one_mul, pow_one]
  exact hfinal

private lemma theorem_4_19_part2_hj_le_log (M : ℕ) (hM : 0 < M) {lam : ℝ} (hlam : 8 ≤ lam) :
    ∀ᶠ n : ℕ in atTop,
      (16 : ℝ) ≤ n ∧
      (1 + 1 : ℝ) ^ (M + (2 * Nat.log 2 (Nat.log 2 (Nat.log 2 (n + 16) + 1) + 1)) / 3) *
        Real.logb 2 (Real.logb 2
          (((M + (2 * Nat.log 2 (Nat.log 2 (Nat.log 2 (n + 16) + 1) + 1)) / 3 : ℕ) : ℝ) *
            lam)) ≤
          Real.logb 2 (Real.logb 2 (n : ℝ)) := by
  obtain ⟨j, hj_def⟩ : ∃ j : ℕ → ℕ,
      j = fun n => M + (2 * Nat.log 2 (Nat.log 2 (Nat.log 2 (n + 16) + 1) + 1)) / 3 := ⟨_, rfl⟩
  have hj_pos : ∀ n, 0 < j n := fun n => by rw [hj_def]; exact Nat.add_pos_left hM _
  have ht_log : Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
  have ht_ll : Tendsto (fun n : ℕ => Real.logb 2 (Real.logb 2 (n : ℝ))) atTop atTop :=
    (Real.tendsto_logb_atTop one_lt_two).comp ht_log
  have hrpow := ht_ll.eventually (rpow_sub_log_bound (show (0 : ℝ) < 1 / 6 by norm_num))
  have ht_root : Tendsto (fun y : ℝ => y ^ ((1 : ℝ) / 6)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  obtain ⟨K₀, hK₀_def⟩ : ∃ K₀ : ℝ, K₀ = max 1 (Real.logb 2 ((M + 2 : ℝ) * lam + 1)) := ⟨_, rfl⟩
  obtain ⟨K₁, hK₁_def⟩ : ∃ K₁ : ℝ, K₁ = max 0 (Real.logb 2 (K₀ + 1)) + 1 := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂_def⟩ : ∃ C₂ : ℝ, C₂ = (2 : ℝ) ^ (M + 1) * K₁ := ⟨_, rfl⟩
  filter_upwards [eventually_ge_atTop 256, hrpow, ht_ll.eventually_ge_atTop 8,
    (ht_root.comp ht_ll).eventually_ge_atTop C₂] with n hn256 hrb hll8 hrt
  dsimp only [Function.comp_apply] at hrt
  have hj_app : M + (2 * Nat.log 2 (Nat.log 2 (Nat.log 2 (n + 16) + 1) + 1)) / 3 = j n :=
    congrFun hj_def.symm n
  simp only [hj_app]
  refine ⟨by exact_mod_cast (by omega : 16 ≤ n), ?_⟩
  set z : ℝ := Real.logb 2 (Real.logb 2 (n : ℝ))
  have hz_pos : 0 < z := by linarith
  have hlog_n_le : Nat.log 2 (n + 16) + 1 ≤ 2 * Nat.log 2 n := by
    have h1 : n + 16 ≤ 2 * n := by omega
    have h2 : Nat.log 2 (n + 16) ≤ Nat.log 2 (2 * n) := Nat.log_mono_right h1
    have h3 : Nat.log 2 (2 * n) = Nat.log 2 n + 1 := by
      rw [mul_comm 2 n]; exact Nat.log_mul_base one_lt_two (by omega)
    have h4 : 8 ≤ Nat.log 2 n :=
      (Nat.le_log_iff_pow_le one_lt_two (by omega)).2 ((by decide : 2 ^ 8 ≤ 256).trans hn256)
    omega
  have hlog2_le : ((Nat.log 2 (Nat.log 2 (n + 16) + 1) + 1 : ℕ) : ℝ) ≤ z + 2 := by
    have hlog_le : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 n : ℝ) ≤ n := by
        rw [Real.rpow_natCast]; exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      rw [Real.le_logb_iff_rpow_le one_lt_two (by exact_mod_cast (by omega : 0 < n))]
      exact hpow
    have hln : 8 ≤ Nat.log 2 n :=
      (Nat.le_log_iff_pow_le one_lt_two (by omega)).2 ((by decide : 2 ^ 8 ≤ 256).trans hn256)
    have hnat : Nat.log 2 (Nat.log 2 (n + 16) + 1) + 1 ≤ Nat.log 2 (Nat.log 2 n) + 2 := by
      have := Nat.log_mono_right (b := 2) hlog_n_le
      rw [mul_comm 2, Nat.log_mul_base one_lt_two (by omega)] at this
      omega
    have h1 : (Nat.log 2 (Nat.log 2 n) : ℝ) ≤ z := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 (Nat.log 2 n) : ℝ) ≤ Nat.log 2 n := by
        rw [Real.rpow_natCast]; exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      exact (Real.le_logb_iff_rpow_le one_lt_two
        (Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < n)))).2
          (hpow.trans hlog_le)
    have h2 : ((Nat.log 2 (Nat.log 2 (n + 16) + 1) + 1 : ℕ) : ℝ) ≤
        (Nat.log 2 (Nat.log 2 n) : ℝ) + 2 := by
      exact_mod_cast hnat
    linarith only [h1, h2]
  obtain ⟨a2, ha2_def⟩ : ∃ a2 : ℕ, a2 = Nat.log 2 (Nat.log 2 (n + 16) + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨u, hu_def⟩ : ∃ u : ℕ, u = Nat.log 2 a2 := ⟨_, rfl⟩
  have ha2_pos : a2 ≠ 0 := by rw [ha2_def]; exact Nat.succ_ne_zero _
  have hu_le : (2 ^ u : ℝ) ≤ z + 2 := by
    have hpow : (2 ^ u : ℝ) ≤ (a2 : ℝ) := by
      rw [hu_def]
      exact_mod_cast Nat.pow_log_le_self 2 ha2_pos
    rw [ha2_def] at hpow
    exact hpow.trans hlog2_le
  have h2j : (1 + 1 : ℝ) ^ j n ≤ (2 : ℝ) ^ (M + 1) * z ^ ((2 : ℝ) / 3) := by
    have hj_le : (j n : ℝ) ≤ M + ((2 : ℝ) / 3) * u := by
      have hdiv : (((2 * u) / 3 : ℕ) : ℝ) ≤ ((2 : ℝ) / 3) * u := by
        rw [show ((2 : ℝ) / 3) * u = ((2 * u : ℕ) : ℝ) / 3 by push_cast; ring]
        exact (le_div_iff₀ (by norm_num)).2 (by exact_mod_cast Nat.div_mul_le_self (2 * u) 3)
      rw [← hj_app, ← ha2_def, ← hu_def]
      push_cast
      linarith only [hdiv]
    have h2eq : (1 + 1 : ℝ) ^ j n = (2 : ℝ) ^ (j n : ℝ) := by norm_num
    have hz2 : z + 2 ≤ 2 * z := by linarith only [hll8]
    have hp2 : (z + 2) ^ ((2 : ℝ) / 3) ≤ (2 : ℝ) ^ ((2 : ℝ) / 3) * z ^ ((2 : ℝ) / 3) := by
      rw [← Real.mul_rpow (by norm_num) hz_pos.le]
      exact Real.rpow_le_rpow (by linarith only [hz_pos]) hz2 (by norm_num)
    have h2_23 : (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ (2 : ℝ) := by
      calc (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hpow_u : (2 : ℝ) ^ (u : ℝ) ≤ z + 2 := by
      rw [Real.rpow_natCast]; exact hu_le
    have hz2_pow : (z + 2) ^ ((2 : ℝ) / 3) ≥ 0 := Real.rpow_nonneg (by linarith only [hz_pos]) _
    have h2u_pow : ((2 : ℝ) ^ (u : ℝ)) ^ ((2 : ℝ) / 3) ≤ (z + 2) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow (Real.rpow_nonneg zero_le_two _) hpow_u (by norm_num)
    have h2M_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (M : ℝ) := Real.rpow_nonneg zero_le_two _
    have hz23_nn : (0 : ℝ) ≤ z ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hz_pos.le _
    rw [h2eq]
    calc (2 : ℝ) ^ (j n : ℝ)
        ≤ (2 : ℝ) ^ (M + ((2 : ℝ) / 3) * u) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hj_le
      _ = (2 : ℝ) ^ (M : ℝ) * (2 : ℝ) ^ (((2 : ℝ) / 3) * u) :=
          Real.rpow_add zero_lt_two _ _
      _ = (2 : ℝ) ^ (M : ℝ) * ((2 : ℝ) ^ (u : ℝ)) ^ ((2 : ℝ) / 3) := by
          rw [← Real.rpow_mul zero_le_two, mul_comm ((2 : ℝ) / 3) u]
      _ ≤ (2 : ℝ) ^ (M : ℝ) * (z + 2) ^ ((2 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_left h2u_pow h2M_nn
      _ ≤ (2 : ℝ) ^ (M : ℝ) * ((2 : ℝ) ^ ((2 : ℝ) / 3) * z ^ ((2 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left hp2 h2M_nn
      _ ≤ (2 : ℝ) ^ (M : ℝ) * (2 * z ^ ((2 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2_23 hz23_nn) h2M_nn
      _ = (2 : ℝ) ^ (M + 1) * z ^ ((2 : ℝ) / 3) := by
          rw [Real.rpow_natCast, pow_succ]; ring
  have hj_le_z : (j n : ℝ) ≤ M + z + 2 := by
    have hu_z : (u : ℝ) ≤ z + 2 := by
      have : (u : ℝ) ≤ (2 ^ u : ℝ) := by exact_mod_cast Nat.lt_two_pow_self.le
      linarith only [this, hu_le]
    have hdiv_u : (((2 * u) / 3 : ℕ) : ℝ) ≤ u := by
      have : (2 * u) / 3 ≤ u := by omega
      exact_mod_cast this
    rw [← hj_app, ← ha2_def, ← hu_def]
    push_cast
    linarith only [hu_z, hdiv_u]
  have hlog_jl : Real.logb 2 (Real.logb 2 ((j n : ℝ) * lam)) ≤ K₁ * z ^ ((1 : ℝ) / 6) := by
    have hjlam_pos : 0 < (j n : ℝ) * lam := by
      have : (1 : ℝ) ≤ j n := by exact_mod_cast hj_pos n
      nlinarith only [this, hlam]
    have h1 : (j n : ℝ) * lam ≤ (M + z + 2) * lam :=
      mul_le_mul_of_nonneg_right hj_le_z (by linarith only [hlam])
    have h2 : (M + z + 2) * lam ≤ ((M + 2 : ℝ) * lam + 1) * z := by
      have hM_prod : (M : ℝ) * lam ≤ (M : ℝ) * lam * z :=
        le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg M) (by linarith only [hlam]))
          (by linarith only [hll8])
      nlinarith only [hll8, hlam, hM_prod]
    have hpos_m : 0 < ((M + 2 : ℝ) * lam + 1) := by positivity
    have h3 : Real.logb 2 ((j n : ℝ) * lam) ≤
        Real.logb 2 (((M + 2 : ℝ) * lam + 1) * z) :=
      Real.logb_le_logb_of_le one_lt_two hjlam_pos (h1.trans h2)
    have h4 : Real.logb 2 (((M + 2 : ℝ) * lam + 1) * z) =
        Real.logb 2 ((M + 2 : ℝ) * lam + 1) + Real.logb 2 z :=
      Real.logb_mul hpos_m.ne' hz_pos.ne'
    have hll_pos : 0 < Real.logb 2 ((j n : ℝ) * lam) := by
      have : 8 ≤ (j n : ℝ) * lam := by
        have : (1 : ℝ) ≤ j n := by exact_mod_cast hj_pos n
        nlinarith only [this, hlam]
      exact Real.logb_pos one_lt_two (by linarith only [this])
    have hz1 : 1 ≤ z ^ ((1 : ℝ) / 6) := Real.one_le_rpow (by linarith only [hll8]) (by norm_num)
    have hinner : Real.logb 2 ((j n : ℝ) * lam) ≤ (K₀ + 1) * z ^ ((1 : ℝ) / 6) := by
      have hK0 : Real.logb 2 ((M + 2 : ℝ) * lam + 1) ≤ K₀ := by
        rw [hK₀_def]; exact le_max_right 1 _
      have hK0_nn : 0 ≤ K₀ := by rw [hK₀_def]; exact zero_le_one.trans (le_max_left 1 _)
      calc Real.logb 2 ((j n : ℝ) * lam)
          ≤ Real.logb 2 ((M + 2 : ℝ) * lam + 1) + Real.logb 2 z := h3.trans h4.le
        _ ≤ K₀ + z ^ ((1 : ℝ) / 6) := add_le_add hK0 hrb
        _ ≤ K₀ * z ^ ((1 : ℝ) / 6) + 1 * z ^ ((1 : ℝ) / 6) :=
            add_le_add (le_mul_of_one_le_right hK0_nn hz1) (by ring_nf; rfl)
        _ = (K₀ + 1) * z ^ ((1 : ℝ) / 6) := by ring
    have hK0_pos : 0 < K₀ + 1 := by
      have : 1 ≤ K₀ := by rw [hK₀_def]; exact le_max_left 1 _
      linarith only [this]
    have h5 : Real.logb 2 (Real.logb 2 ((j n : ℝ) * lam)) ≤
        Real.logb 2 ((K₀ + 1) * z ^ ((1 : ℝ) / 6)) :=
          Real.logb_le_logb_of_le one_lt_two hll_pos hinner
    have hz16_pos : 0 < z ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hz_pos _
    have h6 : Real.logb 2 ((K₀ + 1) * z ^ ((1 : ℝ) / 6)) =
        Real.logb 2 (K₀ + 1) + (1 / 6 : ℝ) * Real.logb 2 z := by
      rw [Real.logb_mul hK0_pos.ne' hz16_pos.ne', Real.logb_rpow_eq_mul_logb_of_pos hz_pos]
    have hK1_le : Real.logb 2 (K₀ + 1) ≤ max 0 (Real.logb 2 (K₀ + 1)) := le_max_right 0 _
    have hK1_nn : 0 ≤ max 0 (Real.logb 2 (K₀ + 1)) := le_max_left 0 _
    have hlogz_nn : 0 ≤ Real.logb 2 z := Real.logb_nonneg one_lt_two (by linarith only [hll8])
    calc Real.logb 2 (Real.logb 2 ((j n : ℝ) * lam))
        ≤ Real.logb 2 (K₀ + 1) + (1 / 6 : ℝ) * Real.logb 2 z := h5.trans h6.le
      _ ≤ max 0 (Real.logb 2 (K₀ + 1)) + 1 * z ^ ((1 : ℝ) / 6) :=
          add_le_add hK1_le (by linarith only [hrb, hlogz_nn])
      _ ≤ max 0 (Real.logb 2 (K₀ + 1)) * z ^ ((1 : ℝ) / 6) + 1 * z ^ ((1 : ℝ) / 6) :=
          add_le_add (le_mul_of_one_le_right hK1_nn hz1) le_rfl
      _ = K₁ * z ^ ((1 : ℝ) / 6) := by rw [hK₁_def]; ring
  have hll_nn : 0 ≤ Real.logb 2 (Real.logb 2 ((j n : ℝ) * lam)) := by
    have h8 : 8 ≤ (j n : ℝ) * lam := by
      have : (1 : ℝ) ≤ j n := by exact_mod_cast hj_pos n
      nlinarith only [this, hlam]
    have h3 : 3 ≤ Real.logb 2 ((j n : ℝ) * lam) :=
      (Real.le_logb_iff_rpow_le one_lt_two (by linarith only [h8])).2
        (by rw [show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num]; linarith only [h8])
    exact Real.logb_nonneg one_lt_two (by linarith only [h3])
  have hprod : (1 + 1 : ℝ) ^ j n * Real.logb 2 (Real.logb 2 ((j n : ℝ) * lam)) ≤
      C₂ * z ^ ((5 : ℝ) / 6) := by
    have hmul := mul_le_mul h2j hlog_jl hll_nn (by positivity)
    calc (1 + 1 : ℝ) ^ j n * Real.logb 2 (Real.logb 2 ((j n : ℝ) * lam))
        ≤ ((2 : ℝ) ^ (M + 1) * z ^ ((2 : ℝ) / 3)) * (K₁ * z ^ ((1 : ℝ) / 6)) := hmul
      _ = C₂ * (z ^ ((2 : ℝ) / 3) * z ^ ((1 : ℝ) / 6)) := by rw [hC₂_def]; ring
      _ = C₂ * z ^ ((5 : ℝ) / 6) := by rw [← Real.rpow_add hz_pos]; norm_num
  have hfinal : C₂ * z ^ ((5 : ℝ) / 6) ≤ z := by
    have hmul := mul_le_mul_of_nonneg_right hrt (Real.rpow_nonneg hz_pos.le ((5 : ℝ) / 6))
    have hexp : z ^ ((1 : ℝ) / 6) * z ^ ((5 : ℝ) / 6) = z := by
      rw [← Real.rpow_add hz_pos]; norm_num
    exact hmul.trans_eq hexp
  exact hprod.trans hfinal

private lemma computableInPolyTime_part2_j (M : ℕ) :
    ComputableInPolyTime
      (fun n => M + (2 * Nat.log 2 (Nat.log 2 (Nat.log 2 (n + 16) + 1) + 1)) / 3)
      encUnary encUnary :=
  computableInPolyTime_const_add M <|
    computableInPolyTime_div_const 3 <|
      computableInPolyTime_const_mul 2 <|
        ComputableInPolyTime.unary_log_two.comp <|
          computableInPolyTime_log_add_one <|
            computableInPolyTime_log_add_one <|
              computableInPolyTime_add_const 16 ComputableInPolyTime.id'

/-- **Theorem 4.19 (2)**: If `T ⊆ ℕ⁺` has an `n^(log n)`-nongappy, P-printable subset, then
`UP_{≤ O(1) + 1/2 log log log n} ⊆ RC_T`. -/
theorem theorem_4_19_part2 {α : Type} {enc : α ↪ List Bool}
    {T S : Set ℕ} (hST : S ⊆ T) (hS_print : PPrintable S)
    (hS_gap : IsNongappy (fun t => t ^ log2p t) S) :
    UPleClass enc {f : ℕ → ℝ | ∃ g ∈ BigO (fun _ => (1 : ℝ)),
        ∀ n, f n ≤ g n + (1 / 2 : ℝ) * log2p (log2p (log2p (n : ℝ)))} ⊆ RC enc T := by
  let F : ℝ → ℝ := fun t => t ^ log2p t
  let S' : Set ℕ := {m ∈ S | 8 ≤ m.size}
  have hS_inf := isNongappy_infinite hS_gap
  have hS'_ne : S'.Nonempty := by
    obtain ⟨m, hmS, hm⟩ := hS_inf.exists_gt (2 ^ 8)
    exact ⟨m, hmS, (Nat.lt_size.2 hm.le).le⟩
  have hS'T : S' ⊆ T := fun _ hm => hST hm.1
  have hS'_print : PPrintable S' := pPrintable_filter_size_ge hS_print 8
  have hS'_gap : IsNongappy F S' := by
    refine ⟨hS'_ne, fun m hm => hS_gap.2.1 m hm.1, fun m hm => ?_⟩
    obtain ⟨m', hm'S, hmm', hlen⟩ := hS_gap.2.2 m hm.1
    exact ⟨m', ⟨hm'S, hm.2.trans (Nat.size_le_size hmm'.le)⟩, hmm', hlen⟩
  intro L hL
  rw [mem_UPleClass_iff] at hL
  rcases hL with ⟨f, ⟨g, hg_bigO, hf_le⟩, _, hfL⟩
  obtain ⟨Cg, _, hCg⟩ := bigO_bound_exists hg_bigO (fun _ => zero_le_one)
  let M : ℕ := Cg + 2
  have hM_pos : 0 < M := by dsimp [M]; omega
  let j : ℕ → ℕ :=
    fun n => M + (2 * Nat.log 2 (Nat.log 2 (Nat.log 2 (n + 16) + 1) + 1)) / 3
  have hj_pos : ∀ n, 0 < j n := fun n => Nat.add_pos_left hM_pos _
  have hj_poly : ComputableInPolyTime j encUnary encUnary := computableInPolyTime_part2_j M
  have hjL : L ∈ UPle enc j := by
    rw [UPle_eq_UPleReal]
    refine UPleReal_mono enc (fun n => ?_) hfL
    have hg_le : g n ≤ (Cg : ℝ) := by
      have hC := hCg n
      rw [max_self, mul_one] at hC
      exact hC
    have h3 := log2p_3_lt n
    set u := Nat.log 2 (Nat.log 2 (Nat.log 2 (n + 16) + 1) + 1)
    have hdiv : (1 / 2 : ℝ) * ((u : ℝ) + 1) ≤ (((2 * u) / 3 : ℕ) : ℝ) + 2 := by
      have hnat : 2 * u < 3 * ((2 * u) / 3 + 1) := by
        have := Nat.div_add_mod (2 * u) 3
        have := Nat.mod_lt (2 * u) (by decide : 0 < 3)
        rw [Nat.mul_add, Nat.mul_one]; omega
      have hnat_r : (2 * u : ℝ) < 3 * (((2 * u) / 3 : ℕ) + 1) := by exact_mod_cast hnat
      linarith
    have hj_eq : (j n : ℝ) = (Cg : ℝ) + 2 + (((2 * u) / 3 : ℕ) : ℝ) := by
      dsimp [j, M, u]; push_cast; ring
    have hf_n := hf_le n
    rw [hj_eq]
    linarith only [hf_n, hg_le, h3, hdiv]
  let s₁ := smallestAtLeastSize S' 8
  let lam : ℝ := 4 + (s₁.size : ℝ)
  have hlam8 : 8 ≤ lam := by
    have : 8 ≤ s₁.size := (smallestAtLeastSize_mem hS'_gap 8).2
    have : (8 : ℝ) ≤ s₁.size := by exact_mod_cast this
    dsimp [lam]; linarith
  have hj_le_log := theorem_4_19_part2_hj_le_log M hM_pos hlam8
  have hbig := polyLogExp_finish_bigO (d := 1) le_rfl
    (by simpa [pow_one] using hS'_gap : IsNongappy (fun t => t ^ (log2p t) ^ 1) S')
    hj_pos (by dsimp only [lam, s₁, j]; rw [Nat.cast_one]; exact hj_le_log)
  have hbig' : (fun n => F^[j n] ((j n : ℝ) * (4 + ((smallestAtLeastSize S' 8).size : ℝ)))) ∈
      BigO (fun n => (n : ℝ) ^ 1) := by
    have heq : (fun t : ℝ => t ^ (log2p t) ^ 1) = F := by funext t; simp [F]
    rwa [heq] at hbig
  refine theorem_4_12_of_real_scaling (n₀ := 8) (by decide)
    (fun t₁ t₂ ht₁ ht12 => by
      have ht1_8 : (8 : ℝ) ≤ t₁ := by simpa using ht₁
      dsimp [F]
      have h1 : (log2p t₁) ≤ (log2p t₂) := log2p_monotone ht12
      calc t₁ ^ log2p t₁ ≤ t₂ ^ log2p t₁ := Real.rpow_le_rpow (by linarith) ht12 (log2p_nonneg _)
        _ ≤ t₂ ^ log2p t₂ := Real.rpow_le_rpow_of_exponent_le (by linarith) h1)
    (fun t ht => by
      have ht8 : (8 : ℝ) ≤ t := by simpa using ht
      dsimp [F]
      have hlog : 3 ≤ log2p t := by
        rw [log2p_of_one_le (by linarith)]
        exact (Real.le_logb_iff_rpow_le one_lt_two (by linarith)).2
          (by rw [show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num]; linarith)
      have hpow : t ^ (3 : ℝ) ≤ t ^ log2p t := Real.rpow_le_rpow_of_exponent_le (by linarith) hlog
      have h3 : t ^ (3 : ℝ) = t * t * t := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [h3] at hpow
      have hsq : 64 ≤ t * t := by nlinarith
      have hcube : 64 * t ≤ t * t * t := by nlinarith
      linarith)
    (fun t ht c hc => by
      have ht8 : (8 : ℝ) ≤ t := by simpa using ht
      dsimp [F]
      have ht_nn : 0 ≤ t := by linarith
      have hc_nn : 0 ≤ c := by linarith
      rw [Real.mul_rpow hc_nn ht_nn]
      have hlog1 : 3 ≤ log2p (c * t) := by
        rw [log2p_of_one_le (by nlinarith)]
        exact (Real.le_logb_iff_rpow_le one_lt_two (by nlinarith)).2
          (by rw [show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num]; nlinarith)
      have h1 : c ≤ c ^ log2p (c * t) :=
        calc c = c ^ (1 : ℝ) := (Real.rpow_one c).symm
          _ ≤ c ^ log2p (c * t) := Real.rpow_le_rpow_of_exponent_le hc (by linarith)
      have h2 : t ^ log2p t ≤ t ^ log2p (c * t) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (log2p_monotone (by nlinarith))
      exact mul_le_mul h1 h2 (by positivity) (by positivity))
    hj_pos hj_poly hS'T hS'_print hS'_gap hbig' hjL

private lemma theorem_4_19_part3_hj_le_log (d M : ℕ) (hd : 1 ≤ d) (hM : 0 < M)
    {lam : ℝ} (hlam : 8 ≤ lam) :
    ∀ᶠ n : ℕ in atTop,
      (16 : ℝ) ≤ n ∧
      (d + 1 : ℝ) ^
        (M + Nat.log 2 (Nat.log 2 (Nat.log 2 (Nat.log 2 (n + 16) + 1) + 1) + 1)) *
        Real.logb 2 (Real.logb 2
          (((M + Nat.log 2 (Nat.log 2 (Nat.log 2 (Nat.log 2 (n + 16) + 1) + 1) + 1) : ℕ) : ℝ) *
            lam)) ≤
          Real.logb 2 (Real.logb 2 (n : ℝ)) := by
  obtain ⟨j, hj_def⟩ : ∃ j : ℕ → ℕ,
      j = fun n => M + Nat.log 2 (Nat.log 2 (Nat.log 2 (Nat.log 2 (n + 16) + 1) + 1) + 1) :=
    ⟨_, rfl⟩
  have hj_pos : ∀ n, 0 < j n := fun n => by rw [hj_def]; exact Nat.add_pos_left hM _
  let B : ℕ := (d + 1).size
  have hd_pow : d + 1 ≤ 2 ^ B := (Nat.lt_size_self (d + 1)).le
  have ht_log : Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
  have ht_ll : Tendsto (fun n : ℕ => Real.logb 2 (Real.logb 2 (n : ℝ))) atTop atTop :=
    (Real.tendsto_logb_atTop one_lt_two).comp ht_log
  let q : ℝ := 1 / (2 * ((B : ℝ) + 1))
  have hq_pos : 0 < q := by positivity
  have hrpow1 := ht_ll.eventually (rpow_sub_log_bound hq_pos)
  have hrpow2 := ht_ll.eventually (rpow_sub_log_bound (show (0 : ℝ) < 1 / 4 by norm_num))
  have ht_root : Tendsto (fun y : ℝ => y ^ ((1 : ℝ) / 4)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  obtain ⟨K₀, hK₀_def⟩ : ∃ K₀ : ℝ, K₀ = max 1 (Real.logb 2 ((M + 3 : ℝ) * lam + 1)) := ⟨_, rfl⟩
  obtain ⟨K₁, hK₁_def⟩ : ∃ K₁ : ℝ, K₁ = max 0 (Real.logb 2 (K₀ + 1)) + 1 := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂_def⟩ : ∃ C₂ : ℝ, C₂ = (d + 1 : ℝ) ^ M * (3 : ℝ) ^ B * K₁ := ⟨_, rfl⟩
  filter_upwards [eventually_ge_atTop 256, hrpow1, hrpow2, ht_ll.eventually_ge_atTop 8,
    (ht_root.comp ht_ll).eventually_ge_atTop C₂] with n hn256 hrb1 hrb2 hll8 hrt
  dsimp only [Function.comp_apply] at hrt
  have hj_app : M + Nat.log 2 (Nat.log 2 (Nat.log 2 (Nat.log 2 (n + 16) + 1) + 1) + 1) = j n :=
    congrFun hj_def.symm n
  simp only [hj_app]
  refine ⟨by exact_mod_cast (by omega : 16 ≤ n), ?_⟩
  set z : ℝ := Real.logb 2 (Real.logb 2 (n : ℝ))
  have hz_pos : 0 < z := by linarith
  have hlog_n_le : Nat.log 2 (n + 16) + 1 ≤ 2 * Nat.log 2 n := by
    have h1 : n + 16 ≤ 2 * n := by omega
    have h2 : Nat.log 2 (n + 16) ≤ Nat.log 2 (2 * n) := Nat.log_mono_right h1
    have h3 : Nat.log 2 (2 * n) = Nat.log 2 n + 1 := by
      rw [mul_comm 2 n]; exact Nat.log_mul_base one_lt_two (by omega)
    have h4 : 8 ≤ Nat.log 2 n :=
      (Nat.le_log_iff_pow_le one_lt_two (by omega)).2 ((by decide : 2 ^ 8 ≤ 256).trans hn256)
    omega
  have hlog2_le : ((Nat.log 2 (Nat.log 2 (n + 16) + 1) + 1 : ℕ) : ℝ) ≤ z + 2 := by
    have hlog_le : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 n : ℝ) ≤ n := by
        rw [Real.rpow_natCast]; exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      rw [Real.le_logb_iff_rpow_le one_lt_two (by exact_mod_cast (by omega : 0 < n))]
      exact hpow
    have hln : 8 ≤ Nat.log 2 n :=
      (Nat.le_log_iff_pow_le one_lt_two (by omega)).2 ((by decide : 2 ^ 8 ≤ 256).trans hn256)
    have hnat : Nat.log 2 (Nat.log 2 (n + 16) + 1) + 1 ≤ Nat.log 2 (Nat.log 2 n) + 2 := by
      have := Nat.log_mono_right (b := 2) hlog_n_le
      rw [mul_comm 2, Nat.log_mul_base one_lt_two (by omega)] at this
      omega
    have h1 : (Nat.log 2 (Nat.log 2 n) : ℝ) ≤ z := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 (Nat.log 2 n) : ℝ) ≤ Nat.log 2 n := by
        rw [Real.rpow_natCast]; exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      exact (Real.le_logb_iff_rpow_le one_lt_two
        (Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < n)))).2
          (hpow.trans hlog_le)
    have h2 : ((Nat.log 2 (Nat.log 2 (n + 16) + 1) + 1 : ℕ) : ℝ) ≤
        (Nat.log 2 (Nat.log 2 n) : ℝ) + 2 := by
      exact_mod_cast hnat
    linarith only [h1, h2]
  obtain ⟨a2, ha2_def⟩ : ∃ a2 : ℕ, a2 = Nat.log 2 (Nat.log 2 (n + 16) + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨a3, ha3_def⟩ : ∃ a3 : ℕ, a3 = Nat.log 2 a2 + 1 := ⟨_, rfl⟩
  obtain ⟨u, hu_def⟩ : ∃ u : ℕ, u = Nat.log 2 a3 := ⟨_, rfl⟩
  have ha2_pos : a2 ≠ 0 := by rw [ha2_def]; exact Nat.succ_ne_zero _
  have ha3_pos : a3 ≠ 0 := by rw [ha3_def]; exact Nat.succ_ne_zero _
  have ha3_le : (a3 : ℝ) ≤ Real.logb 2 z + 2 := by
    have ha2_le : (Nat.log 2 a2 : ℝ) ≤ Real.logb 2 (z + 2) := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 a2 : ℝ) ≤ (a2 : ℝ) := by
        rw [Real.rpow_natCast]; exact_mod_cast Nat.pow_log_le_self 2 ha2_pos
      have ha2_le_z : (a2 : ℝ) ≤ z + 2 := by rw [ha2_def]; exact hlog2_le
      exact (Real.le_logb_iff_rpow_le one_lt_two (by linarith only [hz_pos])).2
        (hpow.trans ha2_le_z)
    have hz2 : Real.logb 2 (z + 2) ≤ 1 + Real.logb 2 z := by
      have hle : z + 2 ≤ 2 * z := by linarith only [hll8]
      have := Real.logb_le_logb_of_le one_lt_two (by linarith only [hz_pos]) hle
      rw [Real.logb_mul (by norm_num) hz_pos.ne', Real.logb_self_eq_one one_lt_two] at this
      exact this
    rw [ha3_def]
    push_cast
    linarith only [ha2_le, hz2]
  have hpow_u : (d + 1 : ℝ) ^ j n ≤ (d + 1 : ℝ) ^ M * (3 : ℝ) ^ B * z ^ ((1 : ℝ) / 2) := by
    have hdu : (d + 1) ^ u ≤ a3 ^ B := by
      rw [hu_def]
      calc (d + 1) ^ Nat.log 2 a3 ≤ (2 ^ B) ^ Nat.log 2 a3 := Nat.pow_le_pow_left hd_pow _
        _ = (2 ^ Nat.log 2 a3) ^ B := by rw [← pow_mul, Nat.mul_comm B _, pow_mul]
        _ ≤ a3 ^ B := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 ha3_pos) B
    have hdu_r : (d + 1 : ℝ) ^ u ≤ (a3 : ℝ) ^ B := by exact_mod_cast hdu
    have hz_q : 1 ≤ z ^ q := Real.one_le_rpow (by linarith only [hll8]) hq_pos.le
    have ha3_r : (a3 : ℝ) ≤ 3 * z ^ q := by linarith only [ha3_le, hrb1, hz_q]
    have ha3_B : (a3 : ℝ) ^ B ≤ (3 : ℝ) ^ B * (z ^ q) ^ B := by
      calc (a3 : ℝ) ^ B ≤ (3 * z ^ q) ^ B := pow_le_pow_left₀ (Nat.cast_nonneg _) ha3_r B
        _ = (3 : ℝ) ^ B * (z ^ q) ^ B := mul_pow 3 _ B
    have hqB_le : (z ^ q) ^ B ≤ z ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast (z ^ q) B, ← Real.rpow_mul hz_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith only [hll8]) ?_
      dsimp [q]
      have hB1 : (0 : ℝ) < (B : ℝ) + 1 := by positivity
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      linarith only
    have hsplit : (d + 1 : ℝ) ^ j n = (d + 1 : ℝ) ^ M * (d + 1 : ℝ) ^ u := by
      rw [← hj_app, ← ha2_def, ← ha3_def, ← hu_def, pow_add]
    have hM_nn : (0 : ℝ) ≤ (d + 1 : ℝ) ^ M := by positivity
    have h3B_nn : (0 : ℝ) ≤ (3 : ℝ) ^ B := by positivity
    rw [hsplit]
    calc (d + 1 : ℝ) ^ M * (d + 1 : ℝ) ^ u
        ≤ (d + 1 : ℝ) ^ M * (a3 : ℝ) ^ B := mul_le_mul_of_nonneg_left hdu_r hM_nn
      _ ≤ (d + 1 : ℝ) ^ M * ((3 : ℝ) ^ B * (z ^ q) ^ B) := mul_le_mul_of_nonneg_left ha3_B hM_nn
      _ ≤ (d + 1 : ℝ) ^ M * ((3 : ℝ) ^ B * z ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqB_le h3B_nn) hM_nn
      _ = (d + 1 : ℝ) ^ M * (3 : ℝ) ^ B * z ^ ((1 : ℝ) / 2) := by ring
  have hj_le_z : (j n : ℝ) ≤ (M + 3 : ℝ) * z := by
    have hu_a3 : u ≤ a3 := by rw [hu_def]; exact Nat.log_le_self 2 a3
    have ha3_z : (a3 : ℝ) ≤ z + 2 := by
      have hlog_z : Real.logb 2 z ≤ z := by
        have := log2p_lt_self (show 1 < z by linarith only [hll8])
        rw [log2p_of_one_le (by linarith only [hll8])] at this
        exact this.le
      linarith only [ha3_le, hlog_z]
    have hj1 : (j n : ℝ) ≤ M + z + 2 := by
      have hu_r : (u : ℝ) ≤ a3 := by exact_mod_cast hu_a3
      rw [← hj_app, ← ha2_def, ← ha3_def, ← hu_def]
      push_cast; linarith only [hu_r, ha3_z]
    have hz1 : 1 ≤ z := by linarith only [hll8]
    nlinarith only [hj1, hz1]
  have hlog_jl : Real.logb 2 (Real.logb 2 ((j n : ℝ) * lam)) ≤ K₁ * z ^ ((1 : ℝ) / 4) := by
    have hjlam_pos : 0 < (j n : ℝ) * lam := by
      have : (1 : ℝ) ≤ j n := by exact_mod_cast hj_pos n
      nlinarith only [this, hlam]
    have h1 : (j n : ℝ) * lam ≤ ((M + 3 : ℝ) * lam + 1) * z := by
      have h1' : (j n : ℝ) * lam ≤ ((M + 3 : ℝ) * z) * lam :=
        mul_le_mul_of_nonneg_right hj_le_z (by linarith only [hlam])
      nlinarith only [h1', hz_pos]
    have hpos_m : 0 < ((M + 3 : ℝ) * lam + 1) := by positivity
    have h2 : Real.logb 2 ((j n : ℝ) * lam) ≤
        Real.logb 2 (((M + 3 : ℝ) * lam + 1) * z) :=
      Real.logb_le_logb_of_le one_lt_two hjlam_pos h1
    have h3 : Real.logb 2 (((M + 3 : ℝ) * lam + 1) * z) =
        Real.logb 2 ((M + 3 : ℝ) * lam + 1) + Real.logb 2 z :=
      Real.logb_mul hpos_m.ne' hz_pos.ne'
    have hll_pos : 0 < Real.logb 2 ((j n : ℝ) * lam) := by
      have : 8 ≤ (j n : ℝ) * lam := by
        have : (1 : ℝ) ≤ j n := by exact_mod_cast hj_pos n
        nlinarith only [this, hlam]
      exact Real.logb_pos one_lt_two (by linarith only [this])
    have hz1 : 1 ≤ z ^ ((1 : ℝ) / 4) := Real.one_le_rpow (by linarith only [hll8]) (by norm_num)
    have hinner : Real.logb 2 ((j n : ℝ) * lam) ≤ (K₀ + 1) * z ^ ((1 : ℝ) / 4) := by
      have hK0 : Real.logb 2 ((M + 3 : ℝ) * lam + 1) ≤ K₀ := by
        rw [hK₀_def]; exact le_max_right 1 _
      have hK0_nn : 0 ≤ K₀ := by rw [hK₀_def]; exact zero_le_one.trans (le_max_left 1 _)
      calc Real.logb 2 ((j n : ℝ) * lam)
          ≤ Real.logb 2 ((M + 3 : ℝ) * lam + 1) + Real.logb 2 z := h2.trans h3.le
        _ ≤ K₀ + z ^ ((1 : ℝ) / 4) := add_le_add hK0 hrb2
        _ ≤ K₀ * z ^ ((1 : ℝ) / 4) + 1 * z ^ ((1 : ℝ) / 4) :=
            add_le_add (le_mul_of_one_le_right hK0_nn hz1) (by ring_nf; rfl)
        _ = (K₀ + 1) * z ^ ((1 : ℝ) / 4) := by ring
    have hK0_pos : 0 < K₀ + 1 := by
      have : 1 ≤ K₀ := by rw [hK₀_def]; exact le_max_left 1 _
      linarith only [this]
    have h4 : Real.logb 2 (Real.logb 2 ((j n : ℝ) * lam)) ≤
        Real.logb 2 ((K₀ + 1) * z ^ ((1 : ℝ) / 4)) :=
          Real.logb_le_logb_of_le one_lt_two hll_pos hinner
    have hz14_pos : 0 < z ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hz_pos _
    have h5 : Real.logb 2 ((K₀ + 1) * z ^ ((1 : ℝ) / 4)) =
        Real.logb 2 (K₀ + 1) + (1 / 4 : ℝ) * Real.logb 2 z := by
      rw [Real.logb_mul hK0_pos.ne' hz14_pos.ne', Real.logb_rpow_eq_mul_logb_of_pos hz_pos]
    have hK1_le : Real.logb 2 (K₀ + 1) ≤ max 0 (Real.logb 2 (K₀ + 1)) := le_max_right 0 _
    have hK1_nn : 0 ≤ max 0 (Real.logb 2 (K₀ + 1)) := le_max_left 0 _
    have hlogz_nn : 0 ≤ Real.logb 2 z := Real.logb_nonneg one_lt_two (by linarith only [hll8])
    calc Real.logb 2 (Real.logb 2 ((j n : ℝ) * lam))
        ≤ Real.logb 2 (K₀ + 1) + (1 / 4 : ℝ) * Real.logb 2 z := h4.trans h5.le
      _ ≤ max 0 (Real.logb 2 (K₀ + 1)) + 1 * z ^ ((1 : ℝ) / 4) :=
          add_le_add hK1_le (by linarith only [hrb2, hlogz_nn])
      _ ≤ max 0 (Real.logb 2 (K₀ + 1)) * z ^ ((1 : ℝ) / 4) + 1 * z ^ ((1 : ℝ) / 4) :=
          add_le_add (le_mul_of_one_le_right hK1_nn hz1) le_rfl
      _ = K₁ * z ^ ((1 : ℝ) / 4) := by rw [hK₁_def]; ring
  have hll_nn : 0 ≤ Real.logb 2 (Real.logb 2 ((j n : ℝ) * lam)) := by
    have h8 : 8 ≤ (j n : ℝ) * lam := by
      have : (1 : ℝ) ≤ j n := by exact_mod_cast hj_pos n
      nlinarith only [this, hlam]
    have h3 : 3 ≤ Real.logb 2 ((j n : ℝ) * lam) :=
      (Real.le_logb_iff_rpow_le one_lt_two (by linarith only [h8])).2
        (by rw [show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num]; linarith only [h8])
    exact Real.logb_nonneg one_lt_two (by linarith only [h3])
  have hprod : (d + 1 : ℝ) ^ j n * Real.logb 2 (Real.logb 2 ((j n : ℝ) * lam)) ≤
      C₂ * z ^ ((3 : ℝ) / 4) := by
    have hmul := mul_le_mul hpow_u hlog_jl hll_nn (by positivity)
    calc (d + 1 : ℝ) ^ j n * Real.logb 2 (Real.logb 2 ((j n : ℝ) * lam))
        ≤ ((d + 1 : ℝ) ^ M * (3 : ℝ) ^ B * z ^ ((1 : ℝ) / 2)) * (K₁ * z ^ ((1 : ℝ) / 4)) := hmul
      _ = C₂ * (z ^ ((1 : ℝ) / 2) * z ^ ((1 : ℝ) / 4)) := by rw [hC₂_def]; ring
      _ = C₂ * z ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_add hz_pos]; norm_num
  have hfinal : C₂ * z ^ ((3 : ℝ) / 4) ≤ z := by
    have hmul := mul_le_mul_of_nonneg_right hrt (Real.rpow_nonneg hz_pos.le ((3 : ℝ) / 4))
    have hexp : z ^ ((1 : ℝ) / 4) * z ^ ((3 : ℝ) / 4) = z := by
      rw [← Real.rpow_add hz_pos]; norm_num
    exact hmul.trans_eq hexp
  exact hprod.trans hfinal

private lemma computableInPolyTime_part3_j (M : ℕ) :
    ComputableInPolyTime
      (fun n => M + Nat.log 2 (Nat.log 2 (Nat.log 2 (Nat.log 2 (n + 16) + 1) + 1) + 1))
      encUnary encUnary :=
  computableInPolyTime_const_add M <|
    ComputableInPolyTime.unary_log_two.comp <|
      computableInPolyTime_log_add_one <|
        computableInPolyTime_log_add_one <|
          computableInPolyTime_log_add_one <|
            computableInPolyTime_add_const 16 ComputableInPolyTime.id'

/-- **Theorem 4.19 (3)**: If `T ⊆ ℕ⁺` has an `n^((log n)^{O(1)})`-nongappy, P-printable subset,
then `UP_{≤ O(1) + 1/3 log log log log n} ⊆ RC_T`. -/
theorem theorem_4_19_part3 {α : Type} {enc : α ↪ List Bool}
    {T S : Set ℕ} (hST : S ⊆ T) (hS_print : PPrintable S)
    (hS_gap : IsPolyLogExpNongappy S) :
    UPleClass enc {f : ℕ → ℝ | ∃ g ∈ BigO (fun _ => (1 : ℝ)),
        ∀ n, f n ≤ g n + (1 / 3 : ℝ) * log2p (log2p (log2p (log2p (n : ℝ))))} ⊆ RC enc T := by
  obtain ⟨⟨m₀, hm₀⟩, hS_pos, f_exp, hf_exp_bigO, hgap⟩ := hS_gap
  obtain ⟨d, hd_pos, hfd⟩ := bigO_bound_exists hf_exp_bigO (fun _ => zero_le_one)
  let F : ℝ → ℝ := fun t => t ^ (log2p t) ^ d
  let S' : Set ℕ := {m ∈ S | 8 ≤ m.size}
  have hS_inf : S.Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro N
    have hex : ∀ r : ℕ, ∃ m ∈ S, m₀ + r ≤ m := by
      intro r
      induction r with
      | zero => exact ⟨m₀, hm₀, le_rfl⟩
      | succ r ih =>
        rcases ih with ⟨m, hmS, hmr⟩
        obtain ⟨m', hm'S, hmm', _⟩ := hgap m hmS
        exact ⟨m', hm'S, by omega⟩
    obtain ⟨m, hmS, hm⟩ := hex (N + 1)
    exact ⟨m, hmS, by omega⟩
  have hS'_ne : S'.Nonempty := by
    obtain ⟨m, hmS, hm⟩ := hS_inf.exists_gt (2 ^ 8)
    exact ⟨m, hmS, (Nat.lt_size.2 hm.le).le⟩
  have hS'T : S' ⊆ T := fun _ hm => hST hm.1
  have hS'_print : PPrintable S' := pPrintable_filter_size_ge hS_print 8
  have hS'_gap : IsNongappy F S' := by
    refine ⟨hS'_ne, fun m hm => hS_pos m hm.1, fun m hm => ?_⟩
    obtain ⟨m', hm'S, hmm', hlen⟩ := hgap m hm.1
    have hm8 : (8 : ℝ) ≤ m.size := by exact_mod_cast hm.2
    have hlog3 : 3 ≤ log2p (m.size : ℝ) := by
      rw [log2p_of_one_le (by linarith)]
      exact (Real.le_logb_iff_rpow_le one_lt_two (by linarith)).2
        (by rw [show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num]; linarith)
    have hf_le_d : f_exp m.size ≤ (d : ℝ) := by
      have := hfd m.size
      rwa [max_self, mul_one] at this
    have hexp_le : (log2p (m.size : ℝ)) ^ f_exp m.size ≤ (log2p (m.size : ℝ)) ^ (d : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hf_le_d
    have hpow_le : (m.size : ℝ) ^ (log2p (m.size : ℝ)) ^ f_exp m.size ≤ F (m.size : ℝ) := by
      dsimp [F]
      rw [← Real.rpow_natCast (log2p (m.size : ℝ)) d]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le
    exact ⟨m', ⟨hm'S, hm.2.trans (Nat.size_le_size hmm'.le)⟩, hmm', hlen.trans hpow_le⟩
  intro L hL
  rw [mem_UPleClass_iff] at hL
  rcases hL with ⟨f, ⟨g, hg_bigO, hf_le⟩, _, hfL⟩
  obtain ⟨Cg, _, hCg⟩ := bigO_bound_exists hg_bigO (fun _ => zero_le_one)
  let M : ℕ := Cg + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  let j : ℕ → ℕ :=
    fun n => M + Nat.log 2 (Nat.log 2 (Nat.log 2 (Nat.log 2 (n + 16) + 1) + 1) + 1)
  have hj_pos : ∀ n, 0 < j n := fun n => Nat.add_pos_left hM_pos _
  have hj_poly : ComputableInPolyTime j encUnary encUnary := computableInPolyTime_part3_j M
  have hjL : L ∈ UPle enc j := by
    rw [UPle_eq_UPleReal]
    refine UPleReal_mono enc (fun n => ?_) hfL
    have hg_le : g n ≤ (Cg : ℝ) := by
      have hC := hCg n
      rw [max_self, mul_one] at hC
      exact hC
    have h4 := log2p_4_lt n
    set u := Nat.log 2 (Nat.log 2 (Nat.log 2 (Nat.log 2 (n + 16) + 1) + 1) + 1)
    have hf_n := hf_le n
    have h13 : (1 / 3 : ℝ) * ((u : ℝ) + 1) ≤ (u : ℝ) + 1 := by
      have : (0 : ℝ) ≤ u := Nat.cast_nonneg _
      linarith
    have hj_eq : (j n : ℝ) = (Cg : ℝ) + 1 + (u : ℝ) := by
      dsimp [j, M, u]; push_cast; ring
    rw [hj_eq]
    linarith only [hf_n, hg_le, h4, h13]
  let s₁ := smallestAtLeastSize S' 8
  let lam : ℝ := 4 + (s₁.size : ℝ)
  have hlam8 : 8 ≤ lam := by
    have : 8 ≤ s₁.size := (smallestAtLeastSize_mem hS'_gap 8).2
    have : (8 : ℝ) ≤ s₁.size := by exact_mod_cast this
    dsimp [lam]; linarith
  have hj_le_log := theorem_4_19_part3_hj_le_log d M hd_pos hM_pos hlam8
  have hbig := polyLogExp_finish_bigO hd_pos hS'_gap hj_pos
    (by dsimp only [lam, s₁, j]; exact hj_le_log)
  refine theorem_4_12_of_real_scaling (n₀ := 8) (by decide)
    (fun t₁ t₂ ht₁ ht12 => by
      have ht1_8 : (8 : ℝ) ≤ t₁ := by simpa using ht₁
      dsimp [F]
      have hlog1 : 3 ≤ log2p t₁ := by
        rw [log2p_of_one_le (by linarith)]
        exact (Real.le_logb_iff_rpow_le one_lt_two (by linarith)).2
          (by rw [show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num]; linarith)
      have hexp : (log2p t₁) ^ d ≤ (log2p t₂) ^ d :=
        pow_le_pow_left₀ (log2p_nonneg _) (log2p_monotone ht12) d
      calc t₁ ^ (log2p t₁) ^ d ≤ t₂ ^ (log2p t₁) ^ d :=
            Real.rpow_le_rpow (by linarith) ht12 (by positivity)
        _ ≤ t₂ ^ (log2p t₂) ^ d := Real.rpow_le_rpow_of_exponent_le (by linarith) hexp)
    (fun t ht => by
      have ht8 : (8 : ℝ) ≤ t := by simpa using ht
      dsimp [F]
      have hlog : 3 ≤ log2p t := by
        rw [log2p_of_one_le (by linarith)]
        exact (Real.le_logb_iff_rpow_le one_lt_two (by linarith)).2
          (by rw [show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num]; linarith)
      have h3d : (3 : ℝ) ≤ (log2p t) ^ d := by
        calc (3 : ℝ) = (3 : ℝ) ^ 1 := (pow_one 3).symm
          _ ≤ (log2p t) ^ 1 := pow_le_pow_left₀ (by norm_num) hlog 1
          _ ≤ (log2p t) ^ d := pow_le_pow_right₀ (by linarith) hd_pos
      have hpow : t ^ (3 : ℝ) ≤ t ^ (log2p t) ^ d :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) h3d
      have h3 : t ^ (3 : ℝ) = t * t * t := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [h3] at hpow
      have hsq : 64 ≤ t * t := by nlinarith
      have hcube : 64 * t ≤ t * t * t := by nlinarith
      linarith)
    (fun t ht c hc => by
      have ht8 : (8 : ℝ) ≤ t := by simpa using ht
      dsimp [F]
      have ht_nn : 0 ≤ t := by linarith
      have hc_nn : 0 ≤ c := by linarith
      rw [Real.mul_rpow hc_nn ht_nn]
      have hlog1 : 3 ≤ log2p (c * t) := by
        rw [log2p_of_one_le (by nlinarith)]
        exact (Real.le_logb_iff_rpow_le one_lt_two (by nlinarith)).2
          (by rw [show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num]; nlinarith)
      have h1 : c ≤ c ^ (log2p (c * t)) ^ d := by
        have h3d : (1 : ℝ) ≤ (log2p (c * t)) ^ d := one_le_pow₀ (by linarith)
        calc c = c ^ (1 : ℝ) := (Real.rpow_one c).symm
          _ ≤ c ^ (log2p (c * t)) ^ d := Real.rpow_le_rpow_of_exponent_le hc h3d
      have h2 : t ^ (log2p t) ^ d ≤ t ^ (log2p (c * t)) ^ d :=
        Real.rpow_le_rpow_of_exponent_le (by linarith)
          (pow_le_pow_left₀ (log2p_nonneg _) (log2p_monotone (by nlinarith)) d)
      exact mul_le_mul h1 h2 (by positivity) (by positivity))
    hj_pos hj_poly hS'T hS'_print hS'_gap hbig hjL

/-! ### Theorem 4.19 Part 4 (`2^n`-nongappiness) -/

private lemma computableInPolyTime_logDoubleStarNat :
    ComputableInPolyTime logDoubleStarNat encUnary encUnary := by
  have heq : logDoubleStarNat =
      fun n : ℕ => ((List.range (n + 1)).filter fun k => decide (k ≤ (Nat.log 2)^[k] n)).foldl
        max 0 := by
    funext n
    cases n with
    | zero => exact logDoubleStarNat_zero
    | succ n => exact logDoubleStarNat_succ n
  rw [heq]
  have hiter : ComputableInPolyTime (fun p : ℕ × ℕ => (Nat.log 2)^[p.2] p.1)
      (encPair encUnary encUnary) encUnary := by
    have hbound : PolyBounded (fun p : ℕ × ℕ => (encPair encUnary encUnary p).length)
        (fun p : ℕ × ℕ => p.1) :=
      PolyBounded.self.mono fun p => by
        have h := length_le_encPair_left encUnary encUnary p
        simpa [encUnary_apply] using h
    refine ComputableInPolyTime.iterate
      (ComputableInPolyTime.snd encUnary encUnary)
      (ComputableInPolyTime.fst encUnary encUnary)
      ComputableInPolyTime.unary_log_two hbound (fun p i _ => ?_)
    simp only [encUnary_apply, List.length_replicate]
    have haux : ∀ m : ℕ, (Nat.log 2)^[m] p.1 ≤ p.1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Function.iterate_succ_apply']; exact (Nat.log_le_self 2 _).trans ih
    exact haux _
  have htest : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 ≤ (Nat.log 2)^[p.2] p.1))
      (encPair encUnary encUnary) encBool :=
    ComputableInPolyTime.unary_le' (ComputableInPolyTime.snd encUnary encUnary) hiter
  have hrange : ComputableInPolyTime (fun n : ℕ => List.range (n + 1))
      encUnary (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_add.comp
        (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 1)))
  have hfilt := ComputableInPolyTime.filterWithInput
    (test := fun n k => decide (k ≤ (Nat.log 2)^[k] n)) hrange htest
  exact (ComputableInPolyTime.unary_foldl_max 0).comp hfilt

/-- **Theorem 4.19 (4)**: If `T ⊆ ℕ⁺` has a `2^n`-nongappy, P-printable subset `S`, then
`UP_{≤ max(1, ⌊log^{\circledast}(n) / λ⌋)} ⊆ RC_T`, and hence also
`UP_{≤ max(1, ⌊(log*(n) - log*(log*(n) + 1) - 1) / λ⌋)} ⊆ RC_T`, where
`λ = 4 + min_{s ∈ S, |s| ≥ 2} |s|`. -/
theorem theorem_4_19_part4 {α : Type} {enc : α ↪ List Bool}
    {T S : Set ℕ} (hST : S ⊆ T) (hS_print : PPrintable S)
    (hS_gap : IsNongappy (fun t => (2 : ℝ) ^ t) S) :
    let L := 4 + (smallestAtLeastSize S 2).size
    UPle enc (fun n => max 1 (logDoubleStarNat n / L)) ⊆ RC enc T ∧
      UPle enc (fun n => Int.toNat (max 1
        (((logStarReal (n : ℝ) : ℤ) - logStarReal ((logStarReal (n : ℝ) : ℝ) + 1) - 1) /
          (L : ℤ)))) ⊆ RC enc T := by
  intro L
  let F : ℝ → ℝ := fun t => (2 : ℝ) ^ t
  let j : ℕ → ℕ := fun n => max 1 (logDoubleStarNat n / L)
  have hj_pos : ∀ n, 0 < j n := fun n => lt_of_lt_of_le Nat.one_pos (le_max_left 1 _)
  have hj_poly : ComputableInPolyTime j encUnary encUnary :=
    ComputableInPolyTime.unary_max' (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.unary_div.comp
        (computableInPolyTime_logDoubleStarNat.prod (ComputableInPolyTime.const L)))
  have h2pow_add : ∀ t : ℝ, 2 ≤ t → t + 2 ≤ F t := by
    intro t ht
    dsimp [F]
    have hexp : (2 : ℝ) ^ t = 4 * Real.exp ((t - 2) * Real.log 2) := by
      have h1 : t = 2 + (t - 2) := by ring
      conv_lhs => rw [h1]
      rw [Real.rpow_add zero_lt_two, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num,
        Real.rpow_def_of_pos zero_lt_two, mul_comm (Real.log 2)]
    have hlog2 : (0.69 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hbound : 1 + (t - 2) * Real.log 2 ≤ Real.exp ((t - 2) * Real.log 2) := by
      linarith [Real.add_one_le_exp ((t - 2) * Real.log 2)]
    rw [hexp]
    nlinarith
  have h2pow_sup : ∀ a b : ℝ, 2 ≤ a → 2 ≤ b → F a + F b ≤ F (a + b) := by
    intro a b ha hb
    dsimp [F]
    have ha4 : (4 : ℝ) ≤ (2 : ℝ) ^ a := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ha
      norm_num at this
      exact this
    have hb4 : (4 : ℝ) ≤ (2 : ℝ) ^ b := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hb
      norm_num at this
      exact this
    rw [Real.rpow_add zero_lt_two]
    nlinarith
  have hcancel : ∀ r : ℕ, ∀ y : ℝ, 1 < log2p^[r] y →
      F^[r] (log2p^[r] y) = y := by
    intro r
    induction r with
    | zero => intro y _; simp
    | succ r ih =>
      intro y hy
      rw [Function.iterate_succ_apply] at hy
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
      have hy1 : 1 < log2p y := by
        by_contra hle
        push Not at hle
        have : ∀ m : ℕ, ∀ z : ℝ, z ≤ 1 → log2p^[m] z ≤ 1 := by
          intro m
          induction m with
          | zero => intro z hz; simpa using hz
          | succ m ihm =>
            intro z hz
            rw [Function.iterate_succ_apply', log2p_of_le_one (ihm z hz)]
            norm_num
        linarith [this r (log2p y) hle]
      rw [ih (log2p y) hy]
      dsimp [F]
      have hy_ge : 1 ≤ y := by
        by_contra hle
        push Not at hle
        rw [log2p_of_le_one hle.le] at hy1
        linarith
      rw [log2p_of_one_le hy_ge, Real.rpow_logb zero_lt_two (by norm_num) (by linarith)]
  have hF_mono : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → ∀ r : ℕ, F^[r] t₁ ≤ F^[r] t₂ := by
    intro t₁ t₂ ht12 r
    induction r with
    | zero => exact ht12
    | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ih
  have hL_ge5 : 5 ≤ L := by
    have : 2 ≤ (smallestAtLeastSize S 2).size := (smallestAtLeastSize_mem hS_gap 2).2
    dsimp [L]; omega
  have hbig : (fun n => F^[j n] ((j n : ℝ) * (4 + ((smallestAtLeastSize S 2).size : ℝ)))) ∈
      BigO (fun n => (n : ℝ) ^ 1) := by
    refine ⟨1, Nat.one_pos, max 1 (2 ^ L), by positivity, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
    have hn2L : 2 ^ L ≤ n := (le_max_right 1 _).trans hn
    have hlam_eq : (4 + ((smallestAtLeastSize S 2).size : ℝ)) = (L : ℝ) := by
      dsimp [L]; push_cast; ring
    dsimp only
    rw [Nat.cast_one, one_mul, pow_one, hlam_eq]
    by_cases hsmall : logDoubleStarNat n < 2 * L
    · have hj1 : j n = 1 := by
        dsimp [j]
        have : logDoubleStarNat n / L ≤ 1 := Nat.div_lt_of_lt_mul (by omega) |> Nat.le_of_lt_succ
        omega
      rw [hj1]
      simp only [Function.iterate_one, Nat.cast_one, one_mul]
      dsimp [F]
      have : (2 : ℝ) ^ (L : ℝ) ≤ (n : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast hn2L
      exact this
    · push Not at hsmall
      have hdiv_ge : 2 ≤ logDoubleStarNat n / L := (Nat.le_div_iff_mul_le (by omega)).2 hsmall
      have hj_eq : j n = logDoubleStarNat n / L := max_eq_right (by omega)
      set k := logDoubleStar (n : ℝ)
      have hk_eq : logDoubleStarNat n = k := (logDoubleStar_nat_eq n).symm
      have hk_ge : 2 * L ≤ k := by rw [← hk_eq]; exact hsmall
      have hk_gt1 : 1 < k := by omega
      have hj_le_k : j n ≤ k := by
        rw [hj_eq, hk_eq]
        exact Nat.div_le_self k L
      have hjl_le_k : (j n : ℝ) * (L : ℝ) ≤ (k : ℝ) := by
        rw [hj_eq, hk_eq]
        exact_mod_cast Nat.div_mul_le_self k L
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hk_log : (k : ℝ) ≤ log2p^[k] (n : ℝ) := le_log2p_iterate_logDoubleStar hn_pos
      have hdecomp : log2p^[k] (n : ℝ) = log2p^[j n] (log2p^[k - j n] (n : ℝ)) := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hj_le_k]
      have h1_lt_tail : 1 < log2p^[j n] (log2p^[k - j n] (n : ℝ)) := by
        rw [← hdecomp]
        have : (1 : ℝ) < k := by exact_mod_cast hk_gt1
        linarith
      have hF_step : F^[j n] ((j n : ℝ) * (L : ℝ)) ≤
          F^[j n] (log2p^[j n] (log2p^[k - j n] (n : ℝ))) :=
        hF_mono _ _ (hjl_le_k.trans (hk_log.trans_eq hdecomp)) (j n)
      rw [hcancel (j n) (log2p^[k - j n] (n : ℝ)) h1_lt_tail] at hF_step
      have hlog_le_n : ∀ m : ℕ, log2p^[m] (n : ℝ) ≤ (n : ℝ) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Function.iterate_succ_apply']
          by_cases hm1 : log2p^[m] (n : ℝ) ≤ 1
          · rw [log2p_of_le_one hm1]
            exact_mod_cast Nat.zero_le n
          · push Not at hm1
            exact (log2p_lt_self hm1).le.trans ihm
      exact hF_step.trans (hlog_le_n (k - j n))
  have hpart1 : UPle enc j ⊆ RC enc T :=
    theorem_4_12 (n₀ := 2) (by decide)
      (fun _ _ _ h12 => Real.rpow_le_rpow_of_exponent_le (by norm_num) h12)
      h2pow_add h2pow_sup hj_pos hj_poly hST hS_print hS_gap hbig
  refine ⟨hpart1, ?_⟩
  refine (UPle_mono enc (fun n => ?_)).trans hpart1
  have hlb := logStar_sub_le_logDoubleStar (Nat.cast_nonneg n)
  rw [logDoubleStar_nat_eq n] at hlb
  have hdiv : ((logStarReal (n : ℝ) : ℤ) - logStarReal ((logStarReal (n : ℝ) : ℝ) + 1) - 1) /
      (L : ℤ) ≤ ((logDoubleStarNat n / L : ℕ) : ℤ) := by
    have h1 := Int.ediv_le_ediv (by exact_mod_cast (by omega : 0 < L) : (0 : ℤ) < L) hlb
    simpa [Int.natCast_ediv] using h1
  dsimp only [j]
  rw [Int.toNat_le]
  exact max_le (by exact_mod_cast le_max_left 1 (logDoubleStarNat n / L))
    (hdiv.trans (by exact_mod_cast le_max_right 1 (logDoubleStarNat n / L)))

/-! ### Corollary 4.20 (Primes instantiations) -/

/-- **Corollary 4.20 (1)**: If `PRIMES` has an `O(n log n)`-nongappy, P-printable subset, then
`UP_{≤ O(√(log n))} ⊆ RC_{PRIMES}`. -/
theorem corollary_4_20_part1 {α : Type} {enc : α ↪ List Bool}
    {S : Set ℕ} (hSP : S ⊆ PRIMES) (hS_print : PPrintable S) (hS_gap : IsNLogNNongappy S) :
    UPleClass enc (BigO (fun n => Real.sqrt (log2p (n : ℝ)))) ⊆ RC enc PRIMES :=
  theorem_4_19_part1 hSP hS_print hS_gap

/-- **Corollary 4.20 (2)**: If `PRIMES` has an `n^(log n)`-nongappy, P-printable subset, then
`UP_{≤ O(1) + 1/2 log log log n} ⊆ RC_{PRIMES}`. -/
theorem corollary_4_20_part2 {α : Type} {enc : α ↪ List Bool}
    {S : Set ℕ} (hSP : S ⊆ PRIMES) (hS_print : PPrintable S)
    (hS_gap : IsNongappy (fun t => t ^ log2p t) S) :
    UPleClass enc {f : ℕ → ℝ | ∃ g ∈ BigO (fun _ => (1 : ℝ)),
        ∀ n, f n ≤ g n + (1 / 2 : ℝ) * log2p (log2p (log2p (n : ℝ)))} ⊆ RC enc PRIMES :=
  theorem_4_19_part2 hSP hS_print hS_gap

/-- **Corollary 4.20 (3)**: If `PRIMES` has an `n^((log n)^{O(1)})`-nongappy, P-printable subset,
then `UP_{≤ O(1) + 1/3 log log log log n} ⊆ RC_{PRIMES}`. -/
theorem corollary_4_20_part3 {α : Type} {enc : α ↪ List Bool}
    {S : Set ℕ} (hSP : S ⊆ PRIMES) (hS_print : PPrintable S) (hS_gap : IsPolyLogExpNongappy S) :
    UPleClass enc {f : ℕ → ℝ | ∃ g ∈ BigO (fun _ => (1 : ℝ)),
        ∀ n, f n ≤ g n + (1 / 3 : ℝ) * log2p (log2p (log2p (log2p (n : ℝ))))} ⊆ RC enc PRIMES :=
  theorem_4_19_part3 hSP hS_print hS_gap

/-- **Corollary 4.20 (4)**: If `PRIMES` has a `2^n`-nongappy, P-printable subset `S`, then
`UP_{≤ max(1, ⌊log^{\circledast}(n) / λ⌋)} ⊆ RC_{PRIMES}` (and likewise with the `log*` lower
bound). -/
theorem corollary_4_20_part4 {α : Type} {enc : α ↪ List Bool}
    {S : Set ℕ} (hSP : S ⊆ PRIMES) (hS_print : PPrintable S)
    (hS_gap : IsNongappy (fun t => (2 : ℝ) ^ t) S) :
    let L := 4 + (smallestAtLeastSize S 2).size
    UPle enc (fun n => max 1 (logDoubleStarNat n / L)) ⊆ RC enc PRIMES ∧
      UPle enc (fun n => Int.toNat (max 1
        (((logStarReal (n : ℝ) : ℤ) - logStarReal ((logStarReal (n : ℝ) : ℝ) + 1) - 1) /
          (L : ℤ)))) ⊆ RC enc PRIMES :=
  theorem_4_19_part4 hSP hS_print hS_gap

end Papers.lipics_mfcs_2022_57
