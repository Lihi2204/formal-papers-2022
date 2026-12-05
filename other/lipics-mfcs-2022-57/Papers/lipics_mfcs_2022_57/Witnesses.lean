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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Joint Non-Vacuity Witnesses (`lipics-mfcs-2022-57`)

Concrete intended-domain witnesses demonstrating non-vacuity of the main gap and P-printability
hypotheses from Section 4:

* `Papers.lipics_mfcs_2022_57.witness_powers_of_two`: `S = {2^(k + 7) | k : ℕ}` is
  simultaneously P-printable and `(n + O(1))-`, `O(n)-`, `n^2-`, `O(n log n)-`, `n^{log n}-`,
  `n^{(log n)^{O(1)}}-`, and `2^n`-nongappy.
* `Papers.lipics_mfcs_2022_57.witness_mersennePRIMES_pPrintable`: `MersennePRIMES` is
  P-printable.
* `Papers.lipics_mfcs_2022_57.witness_PRIMES_addConstNongappy`: `PRIMES` is `(n + O(1))`-nongappy.
-/

public section

namespace Papers.lipics_mfcs_2022_57

open Cslib.Complexity Turing.MultiTapeTM

private lemma nat_size_two_pow (k : ℕ) : (2 ^ k).size = k + 1 := by
  apply le_antisymm
  · exact Nat.size_le.2 (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self k))
  · by_contra hlt
    push Not at hlt
    have hle : (2 ^ k).size ≤ k := by omega
    exact Nat.not_le_of_gt (Nat.size_le.1 hle) le_rfl

/-- The set of powers of two `S = {2^(k + 7) | k : ℕ}` is simultaneously P-printable and
`(n + O(1))-`, `O(n)-`, `n^2-`, `O(n log n)-`, `n^{log n}-`, `n^{(log n)^{O(1)}}-`, and
`2^n`-nongappy, witnessing non-vacuity of the main hypotheses on a concrete computable infinite
subset of `ℕ⁺`. -/
theorem witness_powers_of_two :
    let S : Set ℕ := {m : ℕ | ∃ k : ℕ, m = 2 ^ (k + 7)}
    PPrintable S ∧ IsAddConstNongappy S ∧ IsLinearNongappy S ∧
      IsNongappy (fun t => t ^ (2 : ℝ)) S ∧ IsNLogNNongappy S ∧
      IsNongappy (fun t => t ^ log2p t) S ∧ IsPolyLogExpNongappy S ∧
      IsNongappy (fun t => (2 : ℝ) ^ t) S := by
  intro S
  have hS_ne : S.Nonempty := ⟨2 ^ 7, 0, rfl⟩
  have hS_print : PPrintable S := by
    refine ⟨fun m ⟨k, hk⟩ => hk ▸ Nat.two_pow_pos (k + 7),
      fun n => (List.range (n - 7)).map (fun k => 2 ^ (k + 7)), ?_, fun n m => ?_⟩
    · have hpow : ComputableInPolyTime (fun k => 2 ^ (k + 7)) encUnary encNat :=
        ComputableInPolyTime.binary_two_pow.comp (ComputableInPolyTime.unary_add.comp
          (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 7)))
      have harg : ComputableInPolyTime (fun n => n - 7) encUnary encUnary :=
        ComputableInPolyTime.unary_sub.comp
          (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 7))
      exact (ComputableInPolyTime.map hpow).comp (ComputableInPolyTime.range.comp harg)
    · simp only [List.mem_map, List.mem_range, S, Set.mem_ofPred_eq]
      refine ⟨fun ⟨k, hk, hkm⟩ => ⟨⟨k, hkm.symm⟩, by rw [← hkm, nat_size_two_pow]; omega⟩, ?_⟩
      rintro ⟨⟨k, rfl⟩, hsz⟩
      rw [nat_size_two_pow] at hsz
      exact ⟨k, by omega, rfl⟩
  have h_gap_base : ∀ m ∈ S, ∃ m' ∈ S, m < m' ∧ m'.size ≤ m.size + 1 := by
    rintro m ⟨k, rfl⟩
    exact ⟨2 ^ (k + 1 + 7), ⟨k + 1, rfl⟩,
      Nat.pow_lt_pow_right one_lt_two (by omega), by simp only [nat_size_two_pow]; omega⟩
  have hm8 : ∀ m ∈ S, 8 ≤ m.size := by rintro m ⟨k, rfl⟩; rw [nat_size_two_pow]; omega
  have h_add : IsAddConstNongappy S := by
    rw [isAddConstNongappy_iff_isNongappyValue, isNongappyValue_iff_length_gap]
    exact ⟨hS_ne, hS_print.1, 1, Nat.one_pos, h_gap_base⟩
  have h_lin : IsLinearNongappy S := by
    rw [isLinearNongappy_iff_exists_mul]
    refine ⟨2, zero_lt_two, hS_ne, hS_print.1, fun m hm => ?_⟩
    obtain ⟨m', hm', hmm', hlen⟩ := h_gap_base m hm
    have hm1 := hm8 m hm
    have hlen_lin : (m'.size : ℝ) ≤ 2 * (m.size : ℝ) := by
      exact_mod_cast hlen.trans (by omega : m.size + 1 ≤ 2 * m.size)
    exact ⟨m', hm', hmm', hlen_lin⟩
  have h_sq : IsNongappy (fun t => t ^ (2 : ℝ)) S := by
    refine ⟨hS_ne, hS_print.1, fun m hm => ?_⟩
    obtain ⟨m', hm', hmm', hlen⟩ := h_gap_base m hm
    have hm1 : (8 : ℝ) ≤ m.size := by exact_mod_cast hm8 m hm
    have hlen_r : (m'.size : ℝ) ≤ (m.size : ℝ) + 1 := by exact_mod_cast hlen
    have hsq : (m.size : ℝ) + 1 ≤ (m.size : ℝ) ^ (2 : ℝ) := by
      rw [show (m.size : ℝ) ^ (2 : ℝ) = (m.size : ℝ) * (m.size : ℝ) from by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring]
      nlinarith
    exact ⟨m', hm', hmm', hlen_r.trans hsq⟩
  have h_nlogn : IsNLogNNongappy S := by
    refine ⟨hS_ne, hS_print.1, fun n => (n : ℝ) * log2p n + 2,
      ⟨2, zero_lt_two, 2, by decide, fun n hn => ?_⟩, fun m hm => ?_⟩
    · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hlog : 1 ≤ log2p (n : ℝ) := by
        rw [log2p_of_one_le (by linarith)]
        exact (Real.le_logb_iff_rpow_le one_lt_two (by linarith)).2
          (by rw [Real.rpow_one]; linarith)
      have hprod : (2 : ℝ) ≤ (n : ℝ) * log2p (n : ℝ) := by nlinarith
      dsimp only
      change (n : ℝ) * log2p (n : ℝ) + 2 ≤ ((2 : ℕ) : ℝ) * ((n : ℝ) * log2p (n : ℝ))
      norm_cast at *
      linarith
    · obtain ⟨m', hm', hmm', hlen⟩ := h_gap_base m hm
      have hm2 : (8 : ℝ) ≤ m.size := by exact_mod_cast hm8 m hm
      have hlen_r : (m'.size : ℝ) ≤ (m.size : ℝ) + 1 := by exact_mod_cast hlen
      have hlog : 1 ≤ log2p (m.size : ℝ) := by
        rw [log2p_of_one_le (by linarith)]
        exact (Real.le_logb_iff_rpow_le one_lt_two (by linarith)).2
          (by rw [Real.rpow_one]; linarith)
      exact ⟨m', hm', hmm', hlen_r.trans (by nlinarith)⟩
  have h_nlog_gap : ∀ m ∈ S, ∃ m' ∈ S, m < m' ∧
      (m'.size : ℝ) ≤ (m.size : ℝ) ^ log2p m.size := by
    intro m hm
    obtain ⟨m', hm', hmm', hlen⟩ := h_gap_base m hm
    have hm_r : (8 : ℝ) ≤ m.size := by exact_mod_cast hm8 m hm
    have hlen_r : (m'.size : ℝ) ≤ (m.size : ℝ) + 1 := by exact_mod_cast hlen
    have hlog3 : 3 ≤ log2p (m.size : ℝ) := by
      rw [log2p_of_one_le (by linarith)]
      exact (Real.le_logb_iff_rpow_le one_lt_two (by linarith)).2
        (by rw [show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num]; linarith)
    have hpow3 : (m.size : ℝ) + 1 ≤ (m.size : ℝ) ^ (3 : ℝ) := by
      rw [show (m.size : ℝ) ^ (3 : ℝ) = (m.size : ℝ) * (m.size : ℝ) * (m.size : ℝ) from by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring]
      nlinarith
    have hpow := hpow3.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hlog3)
    exact ⟨m', hm', hmm', hlen_r.trans hpow⟩
  refine ⟨hS_print, h_add, h_lin, h_sq, h_nlogn, ⟨hS_ne, hS_print.1, h_nlog_gap⟩,
    ⟨hS_ne, hS_print.1, fun _ => 1, ⟨1, Nat.one_pos, 1, Nat.one_pos, fun _ _ => by simp⟩,
      fun m hm => ?_⟩,
    ⟨hS_ne, hS_print.1, fun m hm => ?_⟩⟩
  · simpa using h_nlog_gap m hm
  · obtain ⟨m', hm', hmm', hlen⟩ := h_gap_base m hm
    have hlen_r : (m'.size : ℝ) ≤ (m.size : ℝ) + 1 := by exact_mod_cast hlen
    have hpow : m.size + 1 ≤ 2 ^ m.size := Nat.lt_two_pow_self
    have hpow_r : (m.size : ℝ) + 1 ≤ (2 : ℝ) ^ (m.size : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hpow
    exact ⟨m', hm', hmm', hlen_r.trans hpow_r⟩

/-- Witness: `MersennePRIMES` is P-printable (Theorem `mersennePRIMES_pPrintable`). -/
theorem witness_mersennePRIMES_pPrintable : PPrintable MersennePRIMES :=
  mersennePRIMES_pPrintable

/-- Witness: `PRIMES` is `(n + O(1))`-nongappy (Theorem `bertrand_primes_addConstNongappy`). -/
theorem witness_PRIMES_addConstNongappy : IsAddConstNongappy PRIMES :=
  bertrand_primes_addConstNongappy

end Papers.lipics_mfcs_2022_57
