module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoghan McDowell, "Large $p$-core
   $p'$-partitions and walks on the additive residue graph", arXiv:2207.01824,
   https://arxiv.org/abs/2207.01824. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_01824.AbacusSequence
public import Mathlib.Data.Nat.Prime.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Family of Large $p$-Core $p'$-Partitions

This module formalizes Section 3 (`\label{section:explicit}`, Proposition 3.1
`\label{prop:lower_bound}`) and the explicit partition column of Table 2 (`\label{tab:sizes}`)
of Eoghan McDowell, *Large $p$-core $p'$-partitions and walks on the additive residue graph*
(`arXiv:2207.01824v2`).

## Main declarations

- `Papers.«arxiv-2207.01824».explicitRowMult`,
  `Papers.«arxiv-2207.01824».explicitPartition`: the explicit row-multiplicity sequence
  $(p - 1, 2, p - 2, 2, p - 2, \dots, 2, p - 2, 1)$ and its reconstructed $p$-core partition.
- `Papers.«arxiv-2207.01824».beadMultOfRowMult_explicitRowMult`: closed-form bead multiplicities
  of the explicit family for odd $p \ge 3$.
- `Papers.«arxiv-2207.01824».isPCorePPrime_explicitPartition`: proof that `explicitPartition p`
  is a $p$-core $p'$-partition for every odd prime $p$.
- `Papers.«arxiv-2207.01824».ninetySix_mul_card_explicitPartition`,
  `Papers.«arxiv-2207.01824».card_rat_explicitPartition`: exact size formula
  $|\lambda| = \frac{1}{96}(p^6 + 6p^4 - 24p^3 + 89p^2 - 120p - 48)$ (Proposition 3.1).
- `Papers.«arxiv-2207.01824».explicitPartition_small_primes`: verification of exact partition
  sizes $(10, 187, 1326, 19134, 51655)$ for $p \in \{3, 5, 7, 11, 13\}$.

## Source correspondence

Source file: `p-core_pprime-partitions_arxiv2.tex`
(`arXiv:2207.01824v2`):

- Section 3, `\label{prop:lower_bound}`: `explicitRowMult`, `explicitPartition`,
  `beadMultOfRowMult_explicitRowMult`, `isPCorePPrime_explicitPartition`,
  `ninetySix_mul_card_explicitPartition`, `card_rat_explicitPartition`.
- Appendix, `\label{tab:sizes}` (Explicit partition column): `explicitPartition_small_primes`.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2207_01824

/-! ### Explicit row multiplicities and reconstructed partition -/

/-- Row multiplicities $(p - 1, 2, p - 2, 2, p - 2, \dots, 2, p - 2, 1)$ defining the explicit
family of large $p$-core $p'$-partitions for an odd prime $p$. -/
def explicitRowMult (p i : ℕ) : ℕ :=
  if i = 1 then p - 1 else if i = p - 1 then 1 else if Odd i then p - 2 else 2

/-- Definitional formula for `explicitRowMult`. -/
theorem explicitRowMult_def (p i : ℕ) :
    explicitRowMult p i =
      if i = 1 then p - 1 else if i = p - 1 then 1 else if Odd i then p - 2 else 2 :=
  rfl

/-- At `i = 1`, `explicitRowMult p 1 = p - 1`. -/
@[simp]
theorem explicitRowMult_one (p : ℕ) : explicitRowMult p 1 = p - 1 := by
  simp [explicitRowMult_def]

/-- For `3 ≤ p`, `explicitRowMult p (p - 1) = 1`. -/
theorem explicitRowMult_pred {p : ℕ} (hp : 3 ≤ p) : explicitRowMult p (p - 1) = 1 := by
  have hne : p - 1 ≠ 1 := by omega
  simp [explicitRowMult_def, hne]

/-- For odd `p` and odd `i` with `1 < i`, `explicitRowMult p i = p - 2`. -/
theorem explicitRowMult_of_odd {p i : ℕ} (hp_odd : Odd p) (hi1 : 1 < i) (hodd : Odd i) :
    explicitRowMult p i = p - 2 := by
  have hne1 : i ≠ 1 := by omega
  have hne_pred : i ≠ p - 1 := by obtain ⟨m, rfl⟩ := hp_odd; obtain ⟨k, rfl⟩ := hodd; omega
  simp [explicitRowMult_def, hne1, hne_pred, hodd]

/-- For even `i` with `1 < i < p - 1`, `explicitRowMult p i = 2`. -/
theorem explicitRowMult_of_even {p i : ℕ} (hi1 : 1 < i) (hip : i < p - 1) (heven : Even i) :
    explicitRowMult p i = 2 := by
  have hne1 : i ≠ 1 := by omega
  have hne_pred : i ≠ p - 1 := by omega
  have hnodd : ¬ Odd i := Nat.not_odd_iff_even.mpr heven
  simp [explicitRowMult_def, hne1, hne_pred, hnodd]

/-- The explicit rightmost $p$-core partition associated with `explicitRowMult p`. -/
def explicitPartition (p : ℕ) : Σ n : ℕ, Nat.Partition n :=
  ofRowMult p (explicitRowMult p)

/-- Definitional formula for `explicitPartition`. -/
theorem explicitPartition_def (p : ℕ) :
    explicitPartition p = ofRowMult p (explicitRowMult p) :=
  rfl

/-! ### Closed-form bead multiplicities -/

/-- Closed-form bead multiplicities of `explicitRowMult p` for odd `p` (`3 ≤ p`) and `1 ≤ i < p`:
`((i + 1) / 2) * p - 1` when `Odd i`, `((p - 1) / 2) * p` when `i = p - 1`, and `(i / 2) * p + 1`
when `Even i` and `i < p - 1`. -/
theorem beadMultOfRowMult_explicitRowMult {p i : ℕ} (hp : 3 ≤ p) (hp_odd : Odd p)
    (hi1 : 1 ≤ i) (hip : i < p) :
    beadMultOfRowMult (explicitRowMult p) i =
      if Odd i then ((i + 1) / 2) * p - 1
      else if i = p - 1 then ((p - 1) / 2) * p
      else (i / 2) * p + 1 := by
  obtain ⟨m, hp_eq⟩ := hp_odd
  induction i, hi1 using Nat.le_induction with
  | base => simp [beadMultOfRowMult_succ]
  | succ j hj ih =>
    rw [beadMultOfRowMult_succ, ih (by omega)]
    have hj_lt_pred : j < p - 1 := by omega
    rcases Nat.even_or_odd j with heven | hodd
    · obtain ⟨k, hj_eq⟩ := heven
      have hnodd_j : ¬ Odd j := Nat.not_odd_iff_even.mpr ⟨k, hj_eq⟩
      have hodd_succ : Odd (j + 1) := ⟨k, by omega⟩
      have hrow : explicitRowMult p (j + 1) = p - 2 :=
        explicitRowMult_of_odd ⟨m, hp_eq⟩ (by omega) hodd_succ
      simp only [hnodd_j, hj_lt_pred.ne, ↓reduceIte, hodd_succ, hrow]
      have hdiv1 : j / 2 = k := by omega
      have hdiv2 : (j + 1 + 1) / 2 = k + 1 := by omega
      rw [hdiv1, hdiv2, Nat.succ_mul]
      set A := k * p
      have hA : 3 ≤ A := by simpa [A] using Nat.mul_le_mul (by omega : 1 ≤ k) hp
      omega
    · obtain ⟨k, hj_eq⟩ := hodd
      have hodd_j : Odd j := ⟨k, hj_eq⟩
      have hnodd_succ : ¬ Odd (j + 1) := Nat.not_odd_iff_even.mpr ⟨k + 1, by omega⟩
      have hdiv1 : (j + 1) / 2 = k + 1 := by omega
      simp only [hodd_j, ↓reduceIte, hnodd_succ, hdiv1]
      set A := (k + 1) * p
      have hA : 3 ≤ A := by simpa [A] using Nat.mul_le_mul (Nat.succ_pos k) hp
      by_cases hlast : j + 1 = p - 1
      · have hrow : explicitRowMult p (j + 1) = 1 := by rw [hlast]; exact explicitRowMult_pred hp
        have hdiv2 : (p - 1) / 2 = k + 1 := by omega
        rw [hrow]
        simp only [hlast, ↓reduceIte, hdiv2]
        omega
      · have hrow : explicitRowMult p (j + 1) = 2 :=
          explicitRowMult_of_even (by omega) (by omega) ⟨k + 1, by omega⟩
        simp only [hlast, ↓reduceIte, hrow]
        omega

/-- Bead multiplicity of `explicitRowMult p` at an odd index `1 ≤ i < p`. -/
theorem beadMultOfRowMult_explicitRowMult_of_odd {p i : ℕ} (hp : 3 ≤ p) (hp_odd : Odd p)
    (hi1 : 1 ≤ i) (hip : i < p) (hodd : Odd i) :
    beadMultOfRowMult (explicitRowMult p) i = ((i + 1) / 2) * p - 1 := by
  rw [beadMultOfRowMult_explicitRowMult hp hp_odd hi1 hip]; simp [hodd]

/-- Bead multiplicity of `explicitRowMult p` at an even index `1 ≤ i < p - 1`. -/
theorem beadMultOfRowMult_explicitRowMult_of_even_lt {p i : ℕ} (hp : 3 ≤ p) (hp_odd : Odd p)
    (hi1 : 1 ≤ i) (hip : i < p - 1) (heven : Even i) :
    beadMultOfRowMult (explicitRowMult p) i = (i / 2) * p + 1 := by
  have hnodd : ¬ Odd i := Nat.not_odd_iff_even.mpr heven
  rw [beadMultOfRowMult_explicitRowMult hp hp_odd hi1 (by omega)]; simp [hnodd, hip.ne]

/-- Bead multiplicity of `explicitRowMult p` at `i = p - 1`. -/
theorem beadMultOfRowMult_explicitRowMult_pred {p : ℕ} (hp : 3 ≤ p) (hp_odd : Odd p) :
    beadMultOfRowMult (explicitRowMult p) (p - 1) = ((p - 1) / 2) * p := by
  have hnodd : ¬ Odd (p - 1) := by
    obtain ⟨m, hp_eq⟩ := hp_odd
    exact Nat.not_odd_iff_even.mpr ⟨m, by omega⟩
  rw [beadMultOfRowMult_explicitRowMult hp hp_odd (by omega) (by omega)]; simp [hnodd]

/-! ### $p$-core $p'$-partition verification -/

private def stepScan (p : ℕ) (z : ZMod p) (l : List ℕ) : List (ZMod p) :=
  (l.scanl (fun (acc : ZMod p) (x : ℕ) ↦ acc + (x : ZMod p)) z).tail

private theorem foldl_add_nat_zmod (p : ℕ) (z : ZMod p) (l : List ℕ) :
    l.foldl (fun (acc : ZMod p) (x : ℕ) ↦ acc + (x : ZMod p)) z = z + (l.sum : ZMod p) := by
  induction l generalizing z with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.sum_cons, Nat.cast_add]
    rw [ih (z + (a : ZMod p))]; ring

private theorem stepScan_append (p : ℕ) (z : ZMod p) (l₁ l₂ : List ℕ) :
    stepScan p z (l₁ ++ l₂) = stepScan p z l₁ ++ stepScan p (z + (l₁.sum : ZMod p)) l₂ := by
  simp only [stepScan, List.scanl_append, foldl_add_nat_zmod]
  cases l₁ with
  | nil => simp [List.scanl_nil]
  | cons a t => simp [List.scanl_cons]

private theorem mem_stepScan_replicate {p k a : ℕ} {z x : ZMod p}
    (hx : x ∈ stepScan p z (List.replicate k a)) :
    ∃ j < k, x = z + ((j + 1 : ℕ) : ZMod p) * (a : ZMod p) := by
  induction k generalizing z with
  | zero => simp [stepScan, List.scanl_nil] at hx
  | succ k ih =>
    simp only [List.replicate_succ, stepScan, List.scanl_cons, List.tail_cons] at hx
    cases k with
    | zero =>
      simp only [List.replicate_zero, List.scanl_nil, List.mem_singleton] at hx
      exact ⟨0, Nat.zero_lt_one, by simpa using hx⟩
    | succ k' =>
      simp only [List.replicate_succ, List.scanl_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨0, Nat.zero_lt_succ _, by simp⟩
      · have hx' : x ∈ stepScan p (z + (a : ZMod p)) (List.replicate (k' + 1) a) := by
          simp only [List.replicate_succ, stepScan, List.scanl_cons, List.tail_cons]; exact hx
        obtain ⟨j, hj, rfl⟩ := ih hx'
        refine ⟨j + 1, Nat.succ_lt_succ hj, ?_⟩
        push_cast; ring

private theorem zero_notMem_stepScan_replicate_odd {p a t : ℕ} (hp : Nat.Prime p)
    (ha1 : 1 ≤ a) (hap : a < p) (ht : t ≤ p - 2) :
    (0 : ZMod p) ∉ stepScan p (a : ZMod p) (List.replicate t a) := by
  intro hmem
  obtain ⟨j, hj, heq⟩ := mem_stepScan_replicate hmem
  have hprod : (((j + 2 : ℕ) * a : ℕ) : ZMod p) = 0 := by
    calc (((j + 2 : ℕ) * a : ℕ) : ZMod p)
      _ = (a : ZMod p) + ((j + 1 : ℕ) : ZMod p) * (a : ZMod p) := by push_cast; ring
      _ = 0 := heq.symm
  rw [ZMod.natCast_eq_zero_iff, hp.dvd_mul] at hprod
  rcases hprod with hdvd | hdvd <;> { have := Nat.le_of_dvd (by omega) hdvd; omega }

private def gapSeqOfPrefix (p r : ℕ) : List ℕ :=
  (List.range' 1 (2 * r - 1)).flatMap fun i ↦ List.replicate (explicitRowMult p i) i

private theorem gapSeqOfPrefix_succ (p k : ℕ) (hk : 1 ≤ k) :
    gapSeqOfPrefix p (k + 1) =
      gapSeqOfPrefix p k ++
        (List.replicate (explicitRowMult p (2 * k)) (2 * k) ++
          List.replicate (explicitRowMult p (2 * k + 1)) (2 * k + 1)) := by
  have hlen : 2 * (k + 1) - 1 = (2 * k - 1) + 2 := by omega
  have hstart : 1 + 1 * (2 * k - 1) = 2 * k := by omega
  unfold gapSeqOfPrefix
  rw [hlen, ← List.range'_append, hstart, List.flatMap_append]
  congr 1
  simp [List.range'_succ, List.range'_zero]

private theorem natCast_zmod_add_of_eq {p a b c : ℕ} (h : a + b = c) :
    (a : ZMod p) + (b : ZMod p) = (c : ZMod p) := by
  rw [← Nat.cast_add, h]

private theorem one_ne_zero_zmod {p : ℕ} (hp : Nat.Prime p) : (1 : ZMod p) ≠ 0 := by
  intro hzero
  have hzero' : ((1 : ℕ) : ZMod p) = 0 := by simpa using hzero
  rw [ZMod.natCast_eq_zero_iff] at hzero'
  have := hp.two_le
  have := Nat.le_of_dvd Nat.zero_lt_one hzero'
  omega

private theorem prefix_explicit_residue_props {p m r : ℕ} (hp : Nat.Prime p)
    (hp_eq : p = 2 * m + 1) (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    ((gapSeqOfPrefix p r).sum : ZMod p) = -((2 * r - 1 : ℕ) : ZMod p) ∧
      (0 : ZMod p) ∉ stepScan p 0 (gapSeqOfPrefix p r) := by
  have hp_pos : 0 < p := hp.pos
  have hp0 : ((p : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
  induction r, hr1 using Nat.le_induction with
  | base =>
    have hgap : gapSeqOfPrefix p 1 = List.replicate (p - 1) 1 := by
      simp [gapSeqOfPrefix, List.range'_one]
    rw [hgap]
    refine ⟨?_, ?_⟩
    · simp only [List.sum_replicate, smul_eq_mul, mul_one]
      have hpsub : ((p - 1 : ℕ) : ZMod p) + 1 = ((p : ℕ) : ZMod p) := by
        simpa using natCast_zmod_add_of_eq (p := p) (Nat.sub_add_cancel hp_pos)
      calc ((p - 1 : ℕ) : ZMod p)
        _ = (((p - 1 : ℕ) : ZMod p) + 1) - 1 := by ring
        _ = -((2 * 1 - 1 : ℕ) : ZMod p) := by rw [hpsub, hp0]; simp
    · intro hmem
      obtain ⟨j, hj, heq⟩ := mem_stepScan_replicate hmem
      have hj0 : (((j + 1 : ℕ)) : ZMod p) = 0 := by
        calc (((j + 1 : ℕ)) : ZMod p)
          _ = 0 + ((j + 1 : ℕ) : ZMod p) * ((1 : ℕ) : ZMod p) := by simp
          _ = 0 := heq.symm
      rw [ZMod.natCast_eq_zero_iff] at hj0
      have := Nat.le_of_dvd (by omega) hj0
      omega
  | succ k hk ih =>
    obtain ⟨ih_sum, ih_notMem⟩ := ih (by omega)
    rw [gapSeqOfPrefix_succ p k hk,
      explicitRowMult_of_even (by omega) (by omega) ⟨k, by omega⟩,
      explicitRowMult_of_odd ⟨m, hp_eq⟩ (by omega) ⟨k, rfl⟩]
    set z : ZMod p := -((2 * k - 1 : ℕ) : ZMod p)
    have hz_step1 : z + ((2 * k : ℕ) : ZMod p) = 1 := by
      have hk_eq : ((2 * k - 1 : ℕ) : ZMod p) + 1 = ((2 * k : ℕ) : ZMod p) := by
        simpa using natCast_zmod_add_of_eq (p := p) (Nat.sub_add_cancel (by omega : 1 ≤ 2 * k))
      calc z + ((2 * k : ℕ) : ZMod p)
        _ = -((2 * k - 1 : ℕ) : ZMod p) + (((2 * k - 1 : ℕ) : ZMod p) + 1) := by rw [hk_eq]
        _ = 1 := by ring
    have hz_step2 : z + (((List.replicate 2 (2 * k)).sum : ℕ) : ZMod p) =
        ((2 * k + 1 : ℕ) : ZMod p) := by
      simp only [List.replicate_succ, List.replicate_zero, List.sum_cons, List.sum_nil, add_zero,
        Nat.cast_add]
      calc z + (((2 * k : ℕ) : ZMod p) + ((2 * k : ℕ) : ZMod p))
        _ = (z + ((2 * k : ℕ) : ZMod p)) + ((2 * k : ℕ) : ZMod p) := by ring
        _ = ((2 * k : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p) := by rw [hz_step1, Nat.cast_one, add_comm]
    have hz_step3 : ((2 * k + 1 : ℕ) : ZMod p) +
        (((List.replicate (p - 2) (2 * k + 1)).sum : ℕ) : ZMod p) =
          -((2 * (k + 1) - 1 : ℕ) : ZMod p) := by
      simp only [List.sum_replicate, smul_eq_mul, Nat.cast_mul]
      have hp2 : ((p - 2 : ℕ) : ZMod p) + 2 = ((p : ℕ) : ZMod p) := by
        simpa using natCast_zmod_add_of_eq (p := p) (Nat.sub_add_cancel (by omega : 2 ≤ p))
      have hsucc_eq : ((2 * (k + 1) - 1 : ℕ) : ZMod p) = ((2 * k + 1 : ℕ) : ZMod p) := by
        congr 1
      rw [hsucc_eq]
      calc ((2 * k + 1 : ℕ) : ZMod p) + ((p - 2 : ℕ) : ZMod p) * ((2 * k + 1 : ℕ) : ZMod p)
        _ = (((p - 2 : ℕ) : ZMod p) + 2) * ((2 * k + 1 : ℕ) : ZMod p) -
              ((2 * k + 1 : ℕ) : ZMod p) := by ring
        _ = -((2 * k + 1 : ℕ) : ZMod p) := by rw [hp2, hp0]; ring
    refine ⟨?_, ?_⟩
    · rw [List.sum_append, List.sum_append, Nat.cast_add, Nat.cast_add, ih_sum, ← add_assoc]
      change (z + (((List.replicate 2 (2 * k)).sum : ℕ) : ZMod p)) +
        (((List.replicate (p - 2) (2 * k + 1)).sum : ℕ) : ZMod p) =
          -((2 * (k + 1) - 1 : ℕ) : ZMod p)
      rw [hz_step2, hz_step3]
    · rw [stepScan_append, ih_sum, zero_add, stepScan_append, hz_step2, List.mem_append,
        List.mem_append]
      push Not
      refine ⟨ih_notMem, ?_, zero_notMem_stepScan_replicate_odd hp (by omega) (by omega) le_rfl⟩
      simp only [List.replicate_succ, List.replicate_zero, stepScan, List.scanl_cons,
        List.scanl_nil, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false]
      push Not
      refine ⟨?_, ?_⟩
      · rw [hz_step1]
        exact (one_ne_zero_zmod hp).symm
      · have h2 : z + ((2 * k : ℕ) : ZMod p) + ((2 * k : ℕ) : ZMod p) =
            ((2 * k + 1 : ℕ) : ZMod p) := by
          rw [hz_step1, Nat.cast_succ, add_comm]
        rw [h2]
        intro hzero
        have hzero' : ((2 * k + 1 : ℕ) : ZMod p) = 0 := hzero.symm
        rw [ZMod.natCast_eq_zero_iff] at hzero'
        have := Nat.le_of_dvd (by omega) hzero'
        omega

/-- For an odd prime `p`, `0 : ZMod p` does not occur in
`abacusResidueSeqOfRowMult p (explicitRowMult p)`. -/
theorem zero_notMem_abacusResidueSeqOfRowMult_explicitRowMult {p : ℕ} (hp : Nat.Prime p)
    (hp_odd : Odd p) :
    (0 : ZMod p) ∉ abacusResidueSeqOfRowMult p (explicitRowMult p) := by
  obtain ⟨m, hp_eq⟩ := hp_odd
  have hm1 : 1 ≤ m := by have := hp.two_le; omega
  obtain ⟨hsum, hnotMem⟩ := prefix_explicit_residue_props hp hp_eq hm1 le_rfl
  have hlen : p - 1 = (2 * m - 1) + 1 := by omega
  have hstart : 1 + 1 * (2 * m - 1) = p - 1 := by omega
  have hgap : gapSeqOfRowMult p (explicitRowMult p) = gapSeqOfPrefix p m ++ [p - 1] := by
    rw [gapSeqOfRowMult_def, gapSeqOfPrefix, hlen, ← List.range'_append, hstart,
      List.flatMap_append]
    simp [List.range'_one, explicitRowMult_pred (p := p) (by omega)]
    omega
  rw [abacusResidueSeqOfRowMult_def]
  change (0 : ZMod p) ∉ stepScan p 0 (gapSeqOfRowMult p (explicitRowMult p))
  rw [hgap, stepScan_append, hsum, List.mem_append]
  push Not
  refine ⟨hnotMem, ?_⟩
  simp only [stepScan, List.scanl_cons, List.scanl_nil, List.tail_cons, List.mem_singleton]
  have hp0 : ((p : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
  have hp1 : ((p - 1 : ℕ) : ZMod p) + 1 = ((p : ℕ) : ZMod p) := by
    simpa using natCast_zmod_add_of_eq (p := p) (Nat.sub_add_cancel hp.pos)
  have hp2 : ((2 * m - 1 : ℕ) : ZMod p) + 2 = ((p : ℕ) : ZMod p) := by
    simpa using natCast_zmod_add_of_eq (p := p) (by omega : (2 * m - 1) + 2 = p)
  have hres : 0 + -((2 * m - 1 : ℕ) : ZMod p) + ((p - 1 : ℕ) : ZMod p) = 1 := by
    calc 0 + -((2 * m - 1 : ℕ) : ZMod p) + ((p - 1 : ℕ) : ZMod p)
      _ = (((p - 1 : ℕ) : ZMod p) + 1) - (((2 * m - 1 : ℕ) : ZMod p) + 2) + 1 := by ring
      _ = 1 := by rw [hp1, hp2, hp0]; ring
  rw [hres]
  exact (one_ne_zero_zmod hp).symm

/-- **Proposition 3.1 (first part)**: For every odd prime `p`, `explicitPartition p` is a
$p$-core $p'$-partition. -/
theorem isPCorePPrime_explicitPartition {p : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p) :
    IsPCorePPrime p (explicitPartition p).2 :=
  ⟨isCore_ofRowMult hp.one_lt.le (explicitRowMult p),
    (isPPrimePartition_ofRowMult_iff hp.two_le (explicitRowMult p)).mpr
      (zero_notMem_abacusResidueSeqOfRowMult_explicitRowMult hp hp_odd)⟩

/-! ### Exact size polynomial (Proposition 3.1) and Table 2 values -/

private theorem partial_sums_explicitRowMult {p m r : ℕ} (hp_eq : p = 2 * m + 1)
    (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    let b := beadMultOfRowMult (explicitRowMult p)
    (∑ i ∈ Finset.Icc 1 (2 * r - 1), (b i : ℤ)) = (r : ℤ) ^ 2 * (p : ℤ) - 1 ∧
      3 * (∑ i ∈ Finset.Icc 1 (2 * r - 1), (b i : ℤ) ^ 2) =
        (r : ℤ) * (2 * (r : ℤ) ^ 2 + 1) * (p : ℤ) ^ 2 - 6 * (r : ℤ) * (p : ℤ) +
          3 * (2 * (r : ℤ) - 1) ∧
      6 * (∑ i ∈ Finset.Icc 1 (2 * r - 1), (i : ℤ) * (b i : ℤ)) =
        (4 * (r : ℤ) * (2 * (r : ℤ) ^ 2 + 1) - 3 * (r : ℤ) * ((r : ℤ) + 1)) * (p : ℤ) -
          6 * (r : ℤ) := by
  intro b
  have hp3 : 3 ≤ p := by omega
  have hp_odd : Odd p := ⟨m, hp_eq⟩
  induction r, hr1 using Nat.le_induction with
  | base =>
    have hb1 : (b 1 : ℤ) = (p : ℤ) - 1 := by
      have hnat : b 1 = p - 1 := by simp [b, beadMultOfRowMult_succ]
      rw [hnat, Nat.cast_sub (by omega : 1 ≤ p)]; simp
    simp only [Nat.mul_one, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, hb1]
    refine ⟨by ring, by ring, by ring⟩
  | succ k hk ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih (by omega)
    have hsplit : ∀ f : ℕ → ℤ, ∑ i ∈ Finset.Icc 1 (2 * (k + 1) - 1), f i =
        (∑ i ∈ Finset.Icc 1 (2 * k - 1), f i) + f (2 * k) + f (2 * k + 1) := by
      intro f
      have htop1 : 2 * (k + 1) - 1 = (2 * k) + 1 := by omega
      have htop2 : 2 * k = (2 * k - 1) + 1 := by omega
      rw [htop1, Finset.sum_Icc_succ_top (by omega), htop2, Finset.sum_Icc_succ_top (by omega)]
      simp only [← htop2]
    have hb_even : (b (2 * k) : ℤ) = (k : ℤ) * (p : ℤ) + 1 := by
      have hnat : b (2 * k) = k * p + 1 := by
        have h := beadMultOfRowMult_explicitRowMult_of_even_lt (i := 2 * k) hp3 hp_odd
          (by omega) (by omega) ⟨k, by omega⟩
        have hdiv : 2 * k / 2 = k := by omega
        rwa [hdiv] at h
      exact_mod_cast hnat
    have hb_odd : (b (2 * k + 1) : ℤ) = ((k : ℤ) + 1) * (p : ℤ) - 1 := by
      have hnat : b (2 * k + 1) = (k + 1) * p - 1 := by
        have h := beadMultOfRowMult_explicitRowMult_of_odd (i := 2 * k + 1) hp3 hp_odd
          (by omega) (by omega) ⟨k, rfl⟩
        have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
        rwa [hdiv] at h
      rw [hnat, Nat.cast_sub (by nlinarith : 1 ≤ (k + 1) * p)]; push_cast; ring
    rw [hsplit _, hsplit _, hsplit _]
    have h2' : 3 * ((∑ i ∈ Finset.Icc 1 (2 * k - 1), (b i : ℤ) ^ 2) +
        (b (2 * k) : ℤ) ^ 2 + (b (2 * k + 1) : ℤ) ^ 2) =
        (k : ℤ) * (2 * (k : ℤ) ^ 2 + 1) * (p : ℤ) ^ 2 - 6 * (k : ℤ) * (p : ℤ) +
          3 * (2 * (k : ℤ) - 1) + 3 * (b (2 * k) : ℤ) ^ 2 + 3 * (b (2 * k + 1) : ℤ) ^ 2 := by
      linarith
    have h3' : 6 * ((∑ i ∈ Finset.Icc 1 (2 * k - 1), (i : ℤ) * (b i : ℤ)) +
        ((2 * k : ℕ) : ℤ) * (b (2 * k) : ℤ) + ((2 * k + 1 : ℕ) : ℤ) * (b (2 * k + 1) : ℤ)) =
        (4 * (k : ℤ) * (2 * (k : ℤ) ^ 2 + 1) - 3 * (k : ℤ) * ((k : ℤ) + 1)) * (p : ℤ) -
          6 * (k : ℤ) + 6 * (((2 * k : ℕ) : ℤ) * (b (2 * k) : ℤ)) +
          6 * (((2 * k + 1 : ℕ) : ℤ) * (b (2 * k + 1) : ℤ)) := by
      linarith
    rw [ih1, h2', h3', hb_even, hb_odd]; push_cast
    refine ⟨by ring, by ring, by ring⟩

/-- **Proposition 3.1 (cleared-denominator integer form)**: For every odd prime `p`,
$$96 |\lambda| = p^6 + 6p^4 - 24p^3 + 89p^2 - 120p - 48.$$ -/
theorem ninetySix_mul_card_explicitPartition {p : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p) :
    96 * ((explicitPartition p).1 : ℤ) =
      (p : ℤ) ^ 6 + 6 * (p : ℤ) ^ 4 - 24 * (p : ℤ) ^ 3 +
        89 * (p : ℤ) ^ 2 - 120 * (p : ℤ) - 48 := by
  obtain ⟨m, hp_eq⟩ := hp_odd
  have hm1 : 1 ≤ m := by have := hp.two_le; omega
  have hp3 : 3 ≤ p := by omega
  set b := beadMultOfRowMult (explicitRowMult p)
  obtain ⟨hs1_pre, hs2_pre, hs3_pre⟩ := partial_sums_explicitRowMult hp_eq hm1 le_rfl
  have hico_split : ∀ f : ℕ → ℤ,
      ∑ i ∈ Finset.Ico 1 p, f i = (∑ i ∈ Finset.Icc 1 (2 * m - 1), f i) + f (2 * m) := by
    intro f
    have hico : Finset.Ico 1 p = Finset.Icc 1 (2 * m) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    have htop : 2 * m = (2 * m - 1) + 1 := by omega
    rw [hico, htop, Finset.sum_Icc_succ_top (by omega)]; simp only [← htop]
  have hb_last : (b (2 * m) : ℤ) = (m : ℤ) * (p : ℤ) := by
    have hnat : b (2 * m) = m * p := by
      have h := beadMultOfRowMult_explicitRowMult_pred hp3 ⟨m, hp_eq⟩
      have hp_sub : p - 1 = 2 * m := by omega
      have hdiv : 2 * m / 2 = m := by omega
      rw [hp_sub, hdiv] at h; exact h
    exact_mod_cast hnat
  have hs1 : ∑ i ∈ Finset.Ico 1 p, (b i : ℤ) = ((m : ℤ) ^ 2 + (m : ℤ)) * (p : ℤ) - 1 := by
    rw [hico_split, hs1_pre, hb_last]; ring
  have hs2 : 3 * ∑ i ∈ Finset.Ico 1 p, (b i : ℤ) ^ 2 =
      (2 * (m : ℤ) ^ 3 + 3 * (m : ℤ) ^ 2 + (m : ℤ)) * (p : ℤ) ^ 2 -
        6 * (m : ℤ) * (p : ℤ) + 3 * (2 * (m : ℤ) - 1) := by
    rw [hico_split, mul_add, hs2_pre, hb_last]; ring
  have hs3 : 6 * ∑ i ∈ Finset.Ico 1 p, (i : ℤ) * (b i : ℤ) =
      (8 * (m : ℤ) ^ 3 + 9 * (m : ℤ) ^ 2 + (m : ℤ)) * (p : ℤ) - 6 * (m : ℤ) := by
    rw [hico_split, mul_add, hs3_pre, hb_last]; push_cast; ring
  have h2 := two_mul_card_ofBeadMult_int hp.one_lt.le b
  have h48 : 96 * ((explicitPartition p).1 : ℤ) =
      48 * (∑ i ∈ Finset.Ico 1 p, (b i : ℤ)) *
        (1 - (∑ i ∈ Finset.Ico 1 p, (b i : ℤ)) - (p : ℤ)) +
        16 * (p : ℤ) * (3 * ∑ i ∈ Finset.Ico 1 p, (b i : ℤ) ^ 2) +
        16 * (6 * ∑ i ∈ Finset.Ico 1 p, (i : ℤ) * (b i : ℤ)) := by
    rw [explicitPartition_def, ofRowMult_def]; linarith
  have hp_cast : (p : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hp_eq
  rw [h48, hs1, hs2, hs3, hp_cast]; ring

/-- **Proposition 3.1 (rational form)**: For every odd prime `p`,
$$|\lambda| = \frac{1}{96}(p^6 + 6p^4 - 24p^3 + 89p^2 - 120p - 48).$$ -/
theorem card_rat_explicitPartition {p : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p) :
    ((explicitPartition p).1 : ℚ) =
      ((p : ℚ) ^ 6 + 6 * (p : ℚ) ^ 4 - 24 * (p : ℚ) ^ 3 +
        89 * (p : ℚ) ^ 2 - 120 * (p : ℚ) - 48) / 96 := by
  have h : (96 * ((explicitPartition p).1 : ℤ) : ℚ) =
      ((p : ℤ) ^ 6 + 6 * (p : ℤ) ^ 4 - 24 * (p : ℤ) ^ 3 +
        89 * (p : ℤ) ^ 2 - 120 * (p : ℤ) - 48 : ℚ) := by
    exact_mod_cast ninetySix_mul_card_explicitPartition hp hp_odd
  push_cast at h
  linarith

/-- Concrete size verification for `explicitPartition p` at small odd primes
`p ∈ {3, 5, 7, 11, 13}`, yielding `(10, 187, 1326, 19134, 51655)` (matching the explicit
partition column of Table 2 in `arXiv:2207.01824v2`). -/
theorem explicitPartition_small_primes :
    (explicitPartition 3).1 = 10 ∧
      (explicitPartition 5).1 = 187 ∧
      (explicitPartition 7).1 = 1326 ∧
      (explicitPartition 11).1 = 19134 ∧
      (explicitPartition 13).1 = 51655 := by
  have h3 := ninetySix_mul_card_explicitPartition Nat.prime_three (by decide : Odd 3)
  have h5 := ninetySix_mul_card_explicitPartition Nat.prime_five (by decide : Odd 5)
  have h7 := ninetySix_mul_card_explicitPartition Nat.prime_seven (by decide : Odd 7)
  have h11 := ninetySix_mul_card_explicitPartition (by decide : Nat.Prime 11) (by decide : Odd 11)
  have h13 := ninetySix_mul_card_explicitPartition (by decide : Nat.Prime 13) (by decide : Odd 13)
  norm_num at h3 h5 h7 h11 h13
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

end Papers.arxiv_2207_01824
