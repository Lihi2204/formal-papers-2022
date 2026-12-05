module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borko Bošković, Jana Herzog, Janez Brest,
   "Parallel Self-Avoiding Walks for a Low-Autocorrelation Binary Sequences Problem",
   arXiv:2210.15962, https://arxiv.org/abs/2210.15962, DOI:
   https://doi.org/10.1016/j.jocs.2024.102260. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import PaperLib.InformationTheory.Coding.AperiodicAutocorrelation
public import Papers.arxiv_2210_15962.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Certified Verification of Table 1 Best-Known Sequences and Skew-Symmetric Optimality Gap

This module provides kernel-verified proofs (strictly under standard Lean axioms, without
`native_decide`) of two concrete mathematical contributions of Bošković, Herzog, and Brest
(`arXiv:2210.15962`):

1. **Certified Kronecker-multiplication autocorrelation evaluator (`kroneckerEnergy`,
   `kroneckerSkewHexEnergy`)**: encodes `{0, 1}`-bits in base `512 = 2^9` using binary-tree
   recursion of depth `d ≤ 8`, computes all autocorrelation lags simultaneously via three `Nat`
   multiplications, and proves exact equality with `CodingTheory.sidelobeEnergy` for every binary
   sequence of length `L ≤ 2 ^ d` (`L < 512`).
2. **All 17 new best-known skew-symmetric sequences of Table 1 (,
   `main.tex:498-525`)**: decodes every hexadecimal half-sequence for
   `L ∈ {171, 185, 193, 197, 199, 219, 223, 225, 229, 231, 235, 237, 239, 241, 243, 245, 247}`,
   proving `IsBinarySeq`, `IsSkewSymmetricSeq`, the exact claimed sidelobe energy `E(S_best)`,
   the exact rational Golay merit factor `F(S_best) = L^2 / (2 * E(S_best))`, and the paper's
   comparison bounds (`F(S_247) > 9.36`, `F(S_247) < 10`, `F(S_247) > 6.4382`, and `F > 9` on 14
   of the 17 sequences).
3. **Strict suboptimality of the skew-symmetric subspace (`main.tex:162-163, 600-601`)**:
   proves that for `L = 19`, every skew-symmetric binary sequence has sidelobe energy `≥ 33`,
   while an explicit non-skew binary sequence achieves energy `29 < 33` (and strictly higher merit
   factor `361 / 58 > 361 / 66`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2210_15962

open CodingTheory

/-! ### 1. Certified Binary-Tree Base-512 Kronecker-Multiplication Evaluator -/

/-- Binary-tree evaluation `∑ i < 2 ^ d, g (off + i) * 512 ^ i` with recursion depth `d`. -/
def polyEvalPow (g : ℕ → ℕ) (off : ℕ) : ℕ → ℕ
  | 0 => g off
  | d + 1 => polyEvalPow g off d + (polyEvalPow g (off + 2 ^ d) d <<< (9 * 2 ^ d))

private lemma polyEvalPow_eq_sum (g : ℕ → ℕ) :
    ∀ (d off : ℕ), polyEvalPow g off d = ∑ i ∈ Finset.range (2 ^ d), g (off + i) * 512 ^ i
  | 0, off => by simp [polyEvalPow]
  | d + 1, off => by
    rw [polyEvalPow, Nat.shiftLeft_eq, polyEvalPow_eq_sum g d off,
      polyEvalPow_eq_sum g d (off + 2 ^ d)]
    have hpow2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    have hpow512 : (2 : ℕ) ^ (9 * 2 ^ d) = 512 ^ (2 ^ d) := by
      rw [pow_mul]
      have h512 : (2 : ℕ) ^ 9 = 512 := by decide
      rw [h512]
    rw [hpow2, Finset.sum_range_add, hpow512, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : off + 2 ^ d + i = off + (2 ^ d + i) := by omega
    rw [h1, pow_add]
    ring

/-- Zero-padded evaluation of `g` on `[0, L)` via `polyEvalPow` of depth `d` (`L ≤ 2 ^ d`). -/
private lemma polyEvalPow_pad_eq_sum (L d : ℕ) (hLd : L ≤ 2 ^ d) (g : ℕ → ℕ) :
    polyEvalPow (fun i ↦ if i < L then g i else 0) 0 d = ∑ i ∈ Finset.range L, g i * 512 ^ i := by
  rw [polyEvalPow_eq_sum]
  simp only [zero_add]
  have hsub : Finset.range L ⊆ Finset.range (2 ^ d) := Finset.range_mono hLd
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    simp [hi]
  · intro i _ hi
    rw [Finset.mem_range] at hi
    simp [hi]

/-- Auxiliary base-`B` bound: if every digit `d r < B`, then `∑ r < m, d r * B ^ r < B ^ m`. -/
private lemma sum_range_lt_pow {B : ℕ} (hB : 0 < B) (d : ℕ → ℕ) :
    ∀ m : ℕ, (∀ r < m, d r < B) → ∑ r ∈ Finset.range m, d r * B ^ r < B ^ m
  | 0, _ => by simp
  | m + 1, hd => by
    rw [Finset.sum_range_succ, pow_succ']
    have hih := sum_range_lt_pow hB d m (fun r hr ↦ hd r (by omega))
    have hdm : d m + 1 ≤ B := hd m (by omega)
    have hmul : (d m + 1) * B ^ m ≤ B * B ^ m := Nat.mul_le_mul_right (B ^ m) hdm
    nlinarith

/-- Base-`B` digit extraction: if `∀ r < M, d r < B`, then `(∑ r < M, d r * B^r) / B^m % B = d m`
for every `m < M`. -/
private lemma digit_sum_pow {B M m : ℕ} (hB : 0 < B) (hm : m < M) (d : ℕ → ℕ)
    (hd : ∀ r < M, d r < B) :
    ((∑ r ∈ Finset.range M, d r * B ^ r) / B ^ m) % B = d m := by
  have hM : M = m + 1 + (M - (m + 1)) := by omega
  have hsplit :
      ∑ r ∈ Finset.range M, d r * B ^ r =
        (∑ r ∈ Finset.range m, d r * B ^ r) +
        B ^ m * (d m + B * ∑ j ∈ Finset.range (M - (m + 1)), d (m + 1 + j) * B ^ j) := by
    conv_lhs => rw [hM]
    rw [Finset.sum_range_add, Finset.sum_range_succ]
    have htail :
        ∑ j ∈ Finset.range (M - (m + 1)), d (m + 1 + j) * B ^ (m + 1 + j) =
          B ^ m * (B * ∑ j ∈ Finset.range (M - (m + 1)), d (m + 1 + j) * B ^ j) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hexp : B ^ (m + 1 + j) = B ^ m * (B * B ^ j) := by
        rw [pow_add, pow_add, pow_one]
        ring
      rw [hexp]
      ring
    rw [htail]
    ring
  rw [hsplit, Nat.add_mul_div_left _ _ (Nat.pow_pos hB)]
  have hlow : (∑ r ∈ Finset.range m, d r * B ^ r) / B ^ m = 0 :=
    Nat.div_eq_of_lt (sum_range_lt_pow hB d m (fun r hr ↦ hd r (by omega)))
  rw [hlow, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd m hm)]

/-- Convolution of two length-`L` natural sequences at index `m`. -/
private def natConv (a c : ℕ → ℕ) (L m : ℕ) : ℕ :=
  ∑ i ∈ (Finset.range L).filter (fun i ↦ i ≤ m ∧ m - i < L), a i * c (m - i)

/-- Product of two base-`B` polynomial sums equals the base-`B` polynomial sum of their
convolution. -/
private lemma mul_sum_range_eq_conv (B L : ℕ) (a c : ℕ → ℕ) :
    (∑ i ∈ Finset.range L, a i * B ^ i) * (∑ j ∈ Finset.range L, c j * B ^ j) =
      ∑ m ∈ Finset.range (2 * L), natConv a c L m * B ^ m := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hmaps : ∀ p ∈ (Finset.range L ×ˢ Finset.range L), p.1 + p.2 ∈ Finset.range (2 * L) := by
    intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [natConv, Finset.sum_mul]
  refine Finset.sum_nbij (fun p : ℕ × ℕ ↦ p.1) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hp.1.1, by omega, by omega⟩
  · intro p hp q hq heq
    rw [Finset.mem_coe, Finset.mem_filter] at hp hq
    dsimp only at heq
    exact Prod.ext heq (by omega)
  · intro i hi
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
    refine ⟨(i, m - i), ?_, rfl⟩
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨⟨hi.1, hi.2.2⟩, by omega⟩
  · intro p hp
    rw [Finset.mem_filter] at hp
    have hsub : m - p.1 = p.2 := by omega
    rw [hsub, ← hp.2, pow_add]
    ring

/-- Upper bound on convolution coefficients of `{0, 1}`-valued sequences: `natConv a c L m ≤ L`. -/
private lemma natConv_le (L m : ℕ) (a c : ℕ → ℕ)
    (ha : ∀ i < L, a i ≤ 1) (hc : ∀ j < L, c j ≤ 1) :
    natConv a c L m ≤ L := by
  rw [natConv]
  calc
    ∑ i ∈ (Finset.range L).filter (fun i ↦ i ≤ m ∧ m - i < L), a i * c (m - i)
      ≤ ∑ _i ∈ (Finset.range L).filter (fun i ↦ i ≤ m ∧ m - i < L), 1 := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [Finset.mem_filter, Finset.mem_range] at hi
        exact Nat.mul_le_mul (ha i hi.1) (hc (m - i) hi.2.2)
    _ = ((Finset.range L).filter (fun i ↦ i ≤ m ∧ m - i < L)).card := by simp
    _ ≤ (Finset.range L).card := Finset.card_filter_le _ _
    _ = L := Finset.card_range L

/-- At index `m = L - 1 + k` (`k < L`), `natConv a c L (L - 1 + k)` equals the exact lag-`k`
correlation `∑ t : Fin (L - k), a (t + k) * c (L - 1 - t)`. -/
private lemma natConv_lag (L k : ℕ) (hk : k < L) (a c : ℕ → ℕ) :
    natConv a c L (L - 1 + k) =
      ∑ t : Fin (L - k), a (t.1 + k) * c (L - 1 - t.1) := by
  rw [natConv]
  refine (Finset.sum_nbij (fun t : Fin (L - k) ↦ t.1 + k) ?_ ?_ ?_ ?_).symm
  · intro t _
    rw [Finset.mem_filter, Finset.mem_range]
    omega
  · intro t₁ _ t₂ _ heq
    dsimp only at heq
    exact Fin.ext (by omega)
  · intro i hi
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
    refine ⟨⟨i - k, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by dsimp only; omega⟩
  · intro t _
    have hsub : L - 1 + k - (t.1 + k) = L - 1 - t.1 := by omega
    rw [hsub]

/-- Core Kronecker-multiplication extraction lemma in base `512` using binary-tree evaluation of
depth `d` (`L ≤ 2 ^ d`, `L < 512`). -/
private lemma kronecker_mul_digit (L d k : ℕ) (hLd : L ≤ 2 ^ d) (hL : L < 512) (hk : k < L)
    (a c : ℕ → ℕ) (ha : ∀ i < L, a i ≤ 1) (hc : ∀ j < L, c j ≤ 1) :
    ((polyEvalPow (fun i ↦ if i < L then a i else 0) 0 d *
      polyEvalPow (fun i ↦ if i < L then c i else 0) 0 d) >>> (9 * (L - 1 + k))) &&& 511 =
      ∑ t : Fin (L - k), a (t.1 + k) * c (L - 1 - t.1) := by
  have h511 : (511 : ℕ) = 2 ^ 9 - 1 := by decide
  have h512 : (2 : ℕ) ^ 9 = 512 := by decide
  rw [h511, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul, h512]
  rw [polyEvalPow_pad_eq_sum L d hLd a, polyEvalPow_pad_eq_sum L d hLd c]
  rw [mul_sum_range_eq_conv 512 L a c]
  have hm : L - 1 + k < 2 * L := by omega
  rw [digit_sum_pow (by decide : 0 < 512) hm (natConv a c L)
    (fun r _ ↦ lt_of_le_of_lt (natConv_le L r a c ha hc) hL)]
  exact natConv_lag L k hk a c

/-- Binary-tree energy accumulator of depth `d`, summing squared autocorrelation terms over
lags `k ∈ [start, start + 2 ^ d) ∩ [0, L)`. -/
def energyTree (L start pr po ro : ℕ) : ℕ → ℤ
  | 0 =>
    if start < L then
      let ck : ℤ := ((L - start : ℕ) : ℤ) - 2 * ((ro &&& 511 : ℕ) : ℤ) -
        2 * ((po &&& 511 : ℕ) : ℤ) + 4 * ((pr &&& 511 : ℕ) : ℤ)
      ck * ck
    else 0
  | d + 1 =>
    let sh := 9 * 2 ^ d
    energyTree L start pr po ro d +
      energyTree L (start + 2 ^ d) (pr >>> sh) (po >>> sh) (ro >>> sh) d

private lemma shiftRight_shiftRight_mul (x a b : ℕ) :
    (x >>> (9 * a)) >>> (9 * b) = x >>> (9 * (a + b)) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, ← pow_add]
  congr 2
  omega

/-- Exact closed form of `energyTree` as a finite sum over `Finset.range (2 ^ d)`. -/
private lemma energyTree_eq_sum (L : ℕ) :
    ∀ (d start pr po ro : ℕ),
      energyTree L start pr po ro d =
        ∑ j ∈ Finset.range (2 ^ d),
          if start + j < L then
            (((L - (start + j) : ℕ) : ℤ) - 2 * (((ro >>> (9 * j)) &&& 511 : ℕ) : ℤ) -
              2 * (((po >>> (9 * j)) &&& 511 : ℕ) : ℤ) +
              4 * (((pr >>> (9 * j)) &&& 511 : ℕ) : ℤ)) ^ 2
          else 0
  | 0, start, pr, po, ro => by
    simp [energyTree, sq]
  | d + 1, start, pr, po, ro => by
    rw [energyTree, energyTree_eq_sum L d start pr po ro,
      energyTree_eq_sum L d (start + 2 ^ d) (pr >>> (9 * 2 ^ d)) (po >>> (9 * 2 ^ d))
        (ro >>> (9 * 2 ^ d))]
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    rw [hpow, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hst : start + 2 ^ d + j = start + (2 ^ d + j) := by omega
    rw [hst, shiftRight_shiftRight_mul ro, shiftRight_shiftRight_mul po,
      shiftRight_shiftRight_mul pr]

/-- Certified binary-tree base-512 Kronecker-multiplication evaluator of recursion depth `d`
(`L ≤ 2 ^ d`, `L < 512`) for the sidelobe energy of any length-`L` binary sequence given by
`bitFn : ℕ → ℕ`. -/
def kroneckerEnergy (L d : ℕ) (bitFn : ℕ → ℕ) : ℤ :=
  let P := polyEvalPow (fun i ↦ if i < L then bitFn i else 0) 0 d
  let R := polyEvalPow (fun i ↦ if i < L then bitFn (L - 1 - i) else 0) 0 d
  let O := polyEvalPow (fun i ↦ if i < L then 1 else 0) 0 d
  energyTree L 1 ((P * R) >>> (9 * L)) ((P * O) >>> (9 * L)) ((O * R) >>> (9 * L)) d

/-- Soundness theorem for `kroneckerEnergy`: for any `L ≤ 2 ^ d` with `L < 512`, any `{0, 1}`-valued
`bitFn`, and any integer sequence `x : Fin L → ℤ` with `x i = 1 - 2 * bitFn i`,
`CodingTheory.sidelobeEnergy x` equals `kroneckerEnergy L d bitFn` identically. -/
theorem sidelobeEnergy_eq_kroneckerEnergy (L d : ℕ) (hLd : L ≤ 2 ^ d) (hL : L < 512)
    (bitFn : ℕ → ℕ) (hbit : ∀ i < L, bitFn i ≤ 1) (x : Fin L → ℤ)
    (hx : ∀ i : Fin L, x i = 1 - 2 * (bitFn i.1 : ℤ)) :
    sidelobeEnergy x = kroneckerEnergy L d bitFn := by
  rw [sidelobeEnergy_def, kroneckerEnergy, energyTree_eq_sum]
  have hsub : Finset.range (L - 1) ⊆ Finset.range (2 ^ d) := Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · refine (Finset.sum_nbij (fun j ↦ 1 + j) ?_ ?_ ?_ ?_).symm
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Ico]
      omega
    · intro a _ b _ hab
      dsimp only at hab
      omega
    · intro u hu
      rw [Finset.mem_coe, Finset.mem_Ico] at hu
      refine ⟨u - 1, ?_, by dsimp only; omega⟩
      rw [Finset.mem_coe, Finset.mem_range]
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      have hk : 1 + j < L := by omega
      simp only [hk, ↓reduceIte]
      have hLadd : L + j = L - 1 + (1 + j) := by omega
      rw [shiftRight_shiftRight_mul, shiftRight_shiftRight_mul, shiftRight_shiftRight_mul, hLadd]
      have hrev : ∀ i < L, bitFn (L - 1 - i) ≤ 1 := fun i hi ↦ hbit (L - 1 - i) (by omega)
      have hpr := kronecker_mul_digit L d (1 + j) hLd hL hk bitFn (fun i ↦ bitFn (L - 1 - i))
        hbit hrev
      have hpo := kronecker_mul_digit L d (1 + j) hLd hL hk bitFn (fun _ ↦ 1) hbit
        (fun _ _ ↦ le_rfl)
      have hor := kronecker_mul_digit L d (1 + j) hLd hL hk (fun _ ↦ 1)
        (fun i ↦ bitFn (L - 1 - i)) (fun _ _ ↦ le_rfl) hrev
      rw [hpr, hpo, hor]
      congr 1
      rw [aperiodicAutocorr_apply]
      have hterm : ∀ t : Fin (L - (1 + j)),
          x ⟨t.1, by omega⟩ * x ⟨t.1 + (1 + j), by omega⟩ =
            1 - 2 * (bitFn t.1 : ℤ) - 2 * (bitFn (t.1 + (1 + j)) : ℤ) +
              4 * ((bitFn (t.1 + (1 + j)) * bitFn t.1 : ℕ) : ℤ) := by
        intro t
        rw [hx ⟨t.1, by omega⟩, hx ⟨t.1 + (1 + j), by omega⟩, Nat.cast_mul]
        ring
      have hrev_idx : ∀ t : Fin (L - (1 + j)), L - 1 - (L - 1 - t.1) = t.1 := by
        intro t; omega
      have hsum_pr :
          ((∑ t : Fin (L - (1 + j)),
              bitFn (t.1 + (1 + j)) * bitFn (L - 1 - (L - 1 - t.1)) : ℕ) : ℤ) =
            ∑ t : Fin (L - (1 + j)), ((bitFn (t.1 + (1 + j)) * bitFn t.1 : ℕ) : ℤ) := by
        push_cast
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [hrev_idx t]
      have hsum_po :
          ((∑ t : Fin (L - (1 + j)), bitFn (t.1 + (1 + j)) * 1 : ℕ) : ℤ) =
            ∑ t : Fin (L - (1 + j)), (bitFn (t.1 + (1 + j)) : ℤ) := by
        push_cast
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp
      have hsum_or :
          ((∑ t : Fin (L - (1 + j)), 1 * bitFn (L - 1 - (L - 1 - t.1)) : ℕ) : ℤ) =
            ∑ t : Fin (L - (1 + j)), (bitFn t.1 : ℤ) := by
        push_cast
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [hrev_idx t, one_mul]
      rw [hsum_pr, hsum_po, hsum_or]
      have hLcard : ((L - (1 + j) : ℕ) : ℤ) = ∑ _t : Fin (L - (1 + j)), (1 : ℤ) := by
        simp
      rw [hLcard, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine (Finset.sum_congr rfl fun t _ ↦ hterm t).symm
  · intro j _ hj
    rw [Finset.mem_range] at hj
    have hnot : ¬ 1 + j < L := by omega
    simp [hnot]

/-- Direct bit function of the skew-symmetric binary sequence `decodeHexSeq D hexVal`
of length `2 * D - 1`: returns `0` for spin `+1` and `1` for spin `-1`. -/
def skewHexBit (D hexVal j : ℕ) : ℕ :=
  if j < D then
    if Nat.testBit hexVal (D - 1 - j) then 1 else 0
  else
    if xor (Nat.testBit hexVal (j + 1 - D)) ((j + 1 - D) % 2 == 1) then 1 else 0

/-- Fast certified sidelobe energy evaluator of depth `d` (`2 * D - 1 ≤ 2 ^ d`) for hexadecimal
skew-symmetric sequences of half-length `D`. -/
def kroneckerSkewHexEnergy (D d hexVal : ℕ) : ℤ :=
  kroneckerEnergy (2 * D - 1) d (skewHexBit D hexVal)

/-- Helper: `(-1 : ℤ) ^ m * boolToSign b = 1 - 2 * (if xor b (m % 2 == 1) then 1 else 0)`. -/
private lemma neg_one_pow_mul_boolToSign (m : ℕ) (b : Bool) :
    (-1 : ℤ) ^ m * boolToSign b =
      1 - 2 * ((if xor b (m % 2 == 1) then (1 : ℕ) else 0) : ℤ) := by
  have hmod : (-1 : ℤ) ^ m = (-1 : ℤ) ^ (m % 2) := by
    conv_lhs => rw [← Nat.div_add_mod m 2, pow_add, pow_mul]
    norm_num
  rw [hmod]
  have hlt : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases hlt with h0 | h1
  · cases b <;> simp [h0]
  · cases b <;> simp [h1]

/-- Exact soundness of `kroneckerSkewHexEnergy`: for every `D` with `2 * D - 1 ≤ 2 ^ d` and
`2 * D - 1 < 512`, `sidelobeEnergy (decodeHexSeq D hexVal) = kroneckerSkewHexEnergy D d hexVal`. -/
theorem sidelobeEnergy_decodeHexSeq_eq_kronecker {D d : ℕ} (hLd : 2 * D - 1 ≤ 2 ^ d)
    (hL : 2 * D - 1 < 512) (hexVal : ℕ) :
    sidelobeEnergy (decodeHexSeq D hexVal) = kroneckerSkewHexEnergy D d hexVal := by
  refine sidelobeEnergy_eq_kroneckerEnergy (2 * D - 1) d hLd hL (skewHexBit D hexVal) ?_ _ ?_
  · intro i _
    unfold skewHexBit
    split_ifs <;> decide
  · intro i
    rw [decodeHexSeq_eq]
    by_cases hi : i.1 < D
    · rw [skewOfBool_lt _ hi, decodeHexHalf_apply]
      unfold skewHexBit
      simp only [hi, ↓reduceIte]
      cases Nat.testBit hexVal (D - 1 - i.1) <;> norm_num
    · have hge : D ≤ i.1 := by omega
      rw [skewOfBool_ge _ hge, decodeHexHalf_apply]
      have hidx : D - 1 - (2 * D - 2 - i.1) = i.1 + 1 - D := by omega
      rw [hidx]
      unfold skewHexBit
      simp only [hi, ↓reduceIte]
      simpa using neg_one_pow_mul_boolToSign (i.1 + 1 - D) (Nat.testBit hexVal (i.1 + 1 - D))

/-- Unified verification helper for Table 1 entries: given a kernel proof
`kroneckerSkewHexEnergy D 8 hexVal = E`, certifies `IsBinarySeq`, `IsSkewSymmetricSeq`, exact
`sidelobeEnergy = E`, and exact `golayMeritFactor = (2 * D - 1)^2 / (2 * E)`. -/
private lemma verify_table1_entry {D : ℕ} (hD : 1 ≤ D) (hLd : 2 * D - 1 ≤ 2 ^ 8)
    (hL : 2 * D - 1 < 512) (hexVal : ℕ) (E : ℤ) (hE : kroneckerSkewHexEnergy D 8 hexVal = E) :
    let s := decodeHexSeq D hexVal
    IsBinarySeq s ∧
      IsSkewSymmetricSeq s ∧
      sidelobeEnergy s = E ∧
      golayMeritFactor s = ((2 * D - 1 : ℕ) : ℝ) ^ 2 / (2 * (E : ℝ)) := by
  have hsE : sidelobeEnergy (decodeHexSeq D hexVal) = E := by
    rw [sidelobeEnergy_decodeHexSeq_eq_kronecker hLd hL hexVal, hE]
  refine ⟨isBinarySeq_decodeHexSeq D hexVal, isSkewSymmetricSeq_decodeHexSeq hD hexVal, hsE, ?_⟩
  rw [golayMeritFactor_def, hsE]

/-! ### 2. All 17 New Best-Known Skew-Symmetric Sequences of Table 1 -/

/-- Table 1 (`main.tex:507`): `L = 171`, `D = 86`, `0x07F018C27F3C01849035B3`. -/
def table1Seq171 : Fin 171 → ℤ := decodeHexSeq 86 0x07F018C27F3C01849035B3

/-- Table 1 (`main.tex:508`): `L = 185`, `D = 93`, `0x0119ED2F78CF6800A4DE0623`. -/
def table1Seq185 : Fin 185 → ℤ := decodeHexSeq 93 0x0119ED2F78CF6800A4DE0623

/-- Table 1 (`main.tex:509`): `L = 193`, `D = 97`, `0x020C18D1A749035A04EFECC5A`. -/
def table1Seq193 : Fin 193 → ℤ := decodeHexSeq 97 0x020C18D1A749035A04EFECC5A

/-- Table 1 (`main.tex:510`): `L = 197`, `D = 99`, `0x11556D25B59128BF09CDD2641`. -/
def table1Seq197 : Fin 197 → ℤ := decodeHexSeq 99 0x11556D25B59128BF09CDD2641

/-- Table 1 (`main.tex:511`): `L = 199`, `D = 100`, `0x0B09049607E02FB345D6C88E7`. -/
def table1Seq199 : Fin 199 → ℤ := decodeHexSeq 100 0x0B09049607E02FB345D6C88E7

/-- Table 1 (`main.tex:512`): `L = 219`, `D = 110`, `0x0F1B163E62ACAA8F7814BF89231D`. -/
def table1Seq219 : Fin 219 → ℤ := decodeHexSeq 110 0x0F1B163E62ACAA8F7814BF89231D

/-- Table 1 (`main.tex:513`): `L = 223`, `D = 112`, `0x03DC43EE6531A21CD95E148C084A`. -/
def table1Seq223 : Fin 223 → ℤ := decodeHexSeq 112 0x03DC43EE6531A21CD95E148C084A

/-- Table 1 (`main.tex:514`): `L = 225`, `D = 113`, `0x06AF8A172B0EB88ADF54E5A74C629`. -/
def table1Seq225 : Fin 225 → ℤ := decodeHexSeq 113 0x06AF8A172B0EB88ADF54E5A74C629

/-- Table 1 (`main.tex:515`): `L = 229`, `D = 115`, `0x0F81FF03DFF1E7BCE6CB9B1517328`. -/
def table1Seq229 : Fin 229 → ℤ := decodeHexSeq 115 0x0F81FF03DFF1E7BCE6CB9B1517328

/-- Table 1 (`main.tex:516`): `L = 231`, `D = 116`, `0x0240D99121A078037EFF306D34A2D`. -/
def table1Seq231 : Fin 231 → ℤ := decodeHexSeq 116 0x0240D99121A078037EFF306D34A2D

/-- Table 1 (`main.tex:517`): `L = 235`, `D = 118`, `0x2D663B94D7EBFBD5B4884CA45ED23C`. -/
def table1Seq235 : Fin 235 → ℤ := decodeHexSeq 118 0x2D663B94D7EBFBD5B4884CA45ED23C

/-- Table 1 (`main.tex:518`): `L = 237`, `D = 119`, `0x6D663B94D7EBFBD5B4884CA45ED23C`. -/
def table1Seq237 : Fin 237 → ℤ := decodeHexSeq 119 0x6D663B94D7EBFBD5B4884CA45ED23C

/-- Table 1 (`main.tex:519`): `L = 239`, `D = 120`, `0xB64DB6017C0BAB48183C45C48C1A76`. -/
def table1Seq239 : Fin 239 → ℤ := decodeHexSeq 120 0xB64DB6017C0BAB48183C45C48C1A76

/-- Table 1 (`main.tex:520`): `L = 241`, `D = 121`, `0x0B64DB6017C0BAB48183C45C48C1A76`. -/
def table1Seq241 : Fin 241 → ℤ := decodeHexSeq 121 0x0B64DB6017C0BAB48183C45C48C1A76

/-- Table 1 (`main.tex:521`): `L = 243`, `D = 122`, `0x2E7FC23843DADB804E1B3771FBE57E3`. -/
def table1Seq243 : Fin 243 → ℤ := decodeHexSeq 122 0x2E7FC23843DADB804E1B3771FBE57E3

/-- Table 1 (`main.tex:522`): `L = 245`, `D = 123`, `0x1C38F1EFD72180453AC7548DCFC5F19`. -/
def table1Seq245 : Fin 245 → ℤ := decodeHexSeq 123 0x1C38F1EFD72180453AC7548DCFC5F19

/-- Table 1 (`main.tex:523`): `L = 247`, `D = 124`, `0x3FF9FE03FE31FDEC1870F23887276E5`. -/
def table1Seq247 : Fin 247 → ℤ := decodeHexSeq 124 0x3FF9FE03FE31FDEC1870F23887276E5

/-- Verification of Table 1 row `L = 171`: `E = 1669`, `F = 171^2 / 3338 ≈ 8.7600`. -/
theorem table1Seq171_spec :
    IsBinarySeq table1Seq171 ∧ IsSkewSymmetricSeq table1Seq171 ∧
      sidelobeEnergy table1Seq171 = 1669 ∧
      golayMeritFactor table1Seq171 = (171 : ℝ) ^ 2 / (2 * 1669) := by
  simpa [table1Seq171] using
    verify_table1_entry (D := 86) (by decide) (by decide) (by decide)
      0x07F018C27F3C01849035B3 1669 (by decide)

/-- Verification of Table 1 row `L = 185`: `E = 1932`, `F = 185^2 / 3864 ≈ 8.8574`. -/
theorem table1Seq185_spec :
    IsBinarySeq table1Seq185 ∧ IsSkewSymmetricSeq table1Seq185 ∧
      sidelobeEnergy table1Seq185 = 1932 ∧
      golayMeritFactor table1Seq185 = (185 : ℝ) ^ 2 / (2 * 1932) := by
  simpa [table1Seq185] using
    verify_table1_entry (D := 93) (by decide) (by decide) (by decide)
      0x0119ED2F78CF6800A4DE0623 1932 (by decide)

/-- Verification of Table 1 row `L = 193`: `E = 2040`, `F = 193^2 / 4080 ≈ 9.1297`. -/
theorem table1Seq193_spec :
    IsBinarySeq table1Seq193 ∧ IsSkewSymmetricSeq table1Seq193 ∧
      sidelobeEnergy table1Seq193 = 2040 ∧
      golayMeritFactor table1Seq193 = (193 : ℝ) ^ 2 / (2 * 2040) := by
  simpa [table1Seq193] using
    verify_table1_entry (D := 97) (by decide) (by decide) (by decide)
      0x020C18D1A749035A04EFECC5A 2040 (by decide)

/-- Verification of Table 1 row `L = 197`: `E = 2162`, `F = 197^2 / 4324 ≈ 8.9753`. -/
theorem table1Seq197_spec :
    IsBinarySeq table1Seq197 ∧ IsSkewSymmetricSeq table1Seq197 ∧
      sidelobeEnergy table1Seq197 = 2162 ∧
      golayMeritFactor table1Seq197 = (197 : ℝ) ^ 2 / (2 * 2162) := by
  simpa [table1Seq197] using
    verify_table1_entry (D := 99) (by decide) (by decide) (by decide)
      0x11556D25B59128BF09CDD2641 2162 (by decide)

/-- Verification of Table 1 row `L = 199`: `E = 2187`, `F = 199^2 / 4374 ≈ 9.0537`. -/
theorem table1Seq199_spec :
    IsBinarySeq table1Seq199 ∧ IsSkewSymmetricSeq table1Seq199 ∧
      sidelobeEnergy table1Seq199 = 2187 ∧
      golayMeritFactor table1Seq199 = (199 : ℝ) ^ 2 / (2 * 2187) := by
  simpa [table1Seq199] using
    verify_table1_entry (D := 100) (by decide) (by decide) (by decide)
      0x0B09049607E02FB345D6C88E7 2187 (by decide)

/-- Verification of Table 1 row `L = 219`: `E = 2605`, `F = 219^2 / 5210 ≈ 9.2056`. -/
theorem table1Seq219_spec :
    IsBinarySeq table1Seq219 ∧ IsSkewSymmetricSeq table1Seq219 ∧
      sidelobeEnergy table1Seq219 = 2605 ∧
      golayMeritFactor table1Seq219 = (219 : ℝ) ^ 2 / (2 * 2605) := by
  simpa [table1Seq219] using
    verify_table1_entry (D := 110) (by decide) (by decide) (by decide)
      0x0F1B163E62ACAA8F7814BF89231D 2605 (by decide)

/-- Verification of Table 1 row `L = 223`: `E = 2727`, `F = 223^2 / 5454 ≈ 9.1179`. -/
theorem table1Seq223_spec :
    IsBinarySeq table1Seq223 ∧ IsSkewSymmetricSeq table1Seq223 ∧
      sidelobeEnergy table1Seq223 = 2727 ∧
      golayMeritFactor table1Seq223 = (223 : ℝ) ^ 2 / (2 * 2727) := by
  simpa [table1Seq223] using
    verify_table1_entry (D := 112) (by decide) (by decide) (by decide)
      0x03DC43EE6531A21CD95E148C084A 2727 (by decide)

/-- Verification of Table 1 row `L = 225`: `E = 2768`, `F = 225^2 / 5536 ≈ 9.1447`. -/
theorem table1Seq225_spec :
    IsBinarySeq table1Seq225 ∧ IsSkewSymmetricSeq table1Seq225 ∧
      sidelobeEnergy table1Seq225 = 2768 ∧
      golayMeritFactor table1Seq225 = (225 : ℝ) ^ 2 / (2 * 2768) := by
  simpa [table1Seq225] using
    verify_table1_entry (D := 113) (by decide) (by decide) (by decide)
      0x06AF8A172B0EB88ADF54E5A74C629 2768 (by decide)

/-- Verification of Table 1 row `L = 229`: `E = 2810`, `F = 229^2 / 5620 ≈ 9.3311`. -/
theorem table1Seq229_spec :
    IsBinarySeq table1Seq229 ∧ IsSkewSymmetricSeq table1Seq229 ∧
      sidelobeEnergy table1Seq229 = 2810 ∧
      golayMeritFactor table1Seq229 = (229 : ℝ) ^ 2 / (2 * 2810) := by
  simpa [table1Seq229] using
    verify_table1_entry (D := 115) (by decide) (by decide) (by decide)
      0x0F81FF03DFF1E7BCE6CB9B1517328 2810 (by decide)

/-- Verification of Table 1 row `L = 231`: `E = 2963`, `F = 231^2 / 5926 ≈ 9.0046`. -/
theorem table1Seq231_spec :
    IsBinarySeq table1Seq231 ∧ IsSkewSymmetricSeq table1Seq231 ∧
      sidelobeEnergy table1Seq231 = 2963 ∧
      golayMeritFactor table1Seq231 = (231 : ℝ) ^ 2 / (2 * 2963) := by
  simpa [table1Seq231] using
    verify_table1_entry (D := 116) (by decide) (by decide) (by decide)
      0x0240D99121A078037EFF306D34A2D 2963 (by decide)

/-- Verification of Table 1 row `L = 235`: `E = 2965`, `F = 235^2 / 5930 ≈ 9.3128`. -/
theorem table1Seq235_spec :
    IsBinarySeq table1Seq235 ∧ IsSkewSymmetricSeq table1Seq235 ∧
      sidelobeEnergy table1Seq235 = 2965 ∧
      golayMeritFactor table1Seq235 = (235 : ℝ) ^ 2 / (2 * 2965) := by
  simpa [table1Seq235] using
    verify_table1_entry (D := 118) (by decide) (by decide) (by decide)
      0x2D663B94D7EBFBD5B4884CA45ED23C 2965 (by decide)

/-- Verification of Table 1 row `L = 237`: `E = 3118`, `F = 237^2 / 6236 ≈ 9.0072`. -/
theorem table1Seq237_spec :
    IsBinarySeq table1Seq237 ∧ IsSkewSymmetricSeq table1Seq237 ∧
      sidelobeEnergy table1Seq237 = 3118 ∧
      golayMeritFactor table1Seq237 = (237 : ℝ) ^ 2 / (2 * 3118) := by
  simpa [table1Seq237] using
    verify_table1_entry (D := 119) (by decide) (by decide) (by decide)
      0x6D663B94D7EBFBD5B4884CA45ED23C 3118 (by decide)

/-- Verification of Table 1 row `L = 239`: `E = 3055`, `F = 239^2 / 6110 ≈ 9.3488`. -/
theorem table1Seq239_spec :
    IsBinarySeq table1Seq239 ∧ IsSkewSymmetricSeq table1Seq239 ∧
      sidelobeEnergy table1Seq239 = 3055 ∧
      golayMeritFactor table1Seq239 = (239 : ℝ) ^ 2 / (2 * 3055) := by
  simpa [table1Seq239] using
    verify_table1_entry (D := 120) (by decide) (by decide) (by decide)
      0xB64DB6017C0BAB48183C45C48C1A76 3055 (by decide)

/-- Verification of Table 1 row `L = 241`: `E = 3216`, `F = 241^2 / 6432 ≈ 9.0300`. -/
theorem table1Seq241_spec :
    IsBinarySeq table1Seq241 ∧ IsSkewSymmetricSeq table1Seq241 ∧
      sidelobeEnergy table1Seq241 = 3216 ∧
      golayMeritFactor table1Seq241 = (241 : ℝ) ^ 2 / (2 * 3216) := by
  simpa [table1Seq241] using
    verify_table1_entry (D := 121) (by decide) (by decide) (by decide)
      0x0B64DB6017C0BAB48183C45C48C1A76 3216 (by decide)

/-- Verification of Table 1 row `L = 243`: `E = 3233`, `F = 243^2 / 6466 ≈ 9.1322`. -/
theorem table1Seq243_spec :
    IsBinarySeq table1Seq243 ∧ IsSkewSymmetricSeq table1Seq243 ∧
      sidelobeEnergy table1Seq243 = 3233 ∧
      golayMeritFactor table1Seq243 = (243 : ℝ) ^ 2 / (2 * 3233) := by
  simpa [table1Seq243] using
    verify_table1_entry (D := 122) (by decide) (by decide) (by decide)
      0x2E7FC23843DADB804E1B3771FBE57E3 3233 (by decide)

/-- Verification of Table 1 row `L = 245`: `E = 3226`, `F = 245^2 / 6452 ≈ 9.3033`. -/
theorem table1Seq245_spec :
    IsBinarySeq table1Seq245 ∧ IsSkewSymmetricSeq table1Seq245 ∧
      sidelobeEnergy table1Seq245 = 3226 ∧
      golayMeritFactor table1Seq245 = (245 : ℝ) ^ 2 / (2 * 3226) := by
  simpa [table1Seq245] using
    verify_table1_entry (D := 123) (by decide) (by decide) (by decide)
      0x1C38F1EFD72180453AC7548DCFC5F19 3226 (by decide)

/-- Verification of Table 1 row `L = 247`: `E = 3259`, `F = 247^2 / 6518 ≈ 9.3601`. -/
theorem table1Seq247_spec :
    IsBinarySeq table1Seq247 ∧ IsSkewSymmetricSeq table1Seq247 ∧
      sidelobeEnergy table1Seq247 = 3259 ∧
      golayMeritFactor table1Seq247 = (247 : ℝ) ^ 2 / (2 * 3259) := by
  simpa [table1Seq247] using
    verify_table1_entry (D := 124) (by decide) (by decide) (by decide)
      0x3FF9FE03FE31FDEC1870F23887276E5 3259 (by decide)

/-- Quantitative bounds reported in Section 4.2 & Section 5 (`main.tex:577-579, 620-622`):
the best Table 1 sequence `table1Seq247` achieves merit factor strictly above the constructive
bound `6.4382` and strictly above `9.3600`, while remaining below the Jedwab challenge threshold
`10`. -/
theorem table1Seq247_meritFactor_bounds :
    (64382 / 10000 : ℝ) < golayMeritFactor table1Seq247 ∧
      (93600 / 10000 : ℝ) < golayMeritFactor table1Seq247 ∧
      golayMeritFactor table1Seq247 < 10 := by
  rw [table1Seq247_spec.2.2.2]
  constructor <;> [norm_num; constructor <;> norm_num]

/-- Quantitative claim from Section 4.2 (`main.tex:569-570`): all 14 new best-known sequences
from `L = 199` through `L = 247` (plus `L = 193`) have Golay merit factor strictly above `9`. -/
theorem table1_fourteen_meritFactor_gt_nine :
    9 < golayMeritFactor table1Seq193 ∧
      9 < golayMeritFactor table1Seq199 ∧
      9 < golayMeritFactor table1Seq219 ∧
      9 < golayMeritFactor table1Seq223 ∧
      9 < golayMeritFactor table1Seq225 ∧
      9 < golayMeritFactor table1Seq229 ∧
      9 < golayMeritFactor table1Seq231 ∧
      9 < golayMeritFactor table1Seq235 ∧
      9 < golayMeritFactor table1Seq237 ∧
      9 < golayMeritFactor table1Seq239 ∧
      9 < golayMeritFactor table1Seq241 ∧
      9 < golayMeritFactor table1Seq243 ∧
      9 < golayMeritFactor table1Seq245 ∧
      9 < golayMeritFactor table1Seq247 := by
  rw [table1Seq193_spec.2.2.2, table1Seq199_spec.2.2.2, table1Seq219_spec.2.2.2,
    table1Seq223_spec.2.2.2, table1Seq225_spec.2.2.2, table1Seq229_spec.2.2.2,
    table1Seq231_spec.2.2.2, table1Seq235_spec.2.2.2, table1Seq237_spec.2.2.2,
    table1Seq239_spec.2.2.2, table1Seq241_spec.2.2.2, table1Seq243_spec.2.2.2,
    table1Seq245_spec.2.2.2, table1Seq247_spec.2.2.2]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

/-! ### 3. Strict Suboptimality of the Skew-Symmetric Subspace at `L = 19` (`main.tex:163, 600`) -/

/-- Pack a Boolean half-sequence `h : Fin D → Bool` into its MSB-first natural number encoding
`< 2 ^ D`. -/
private def packHalfBits {D : ℕ} (h : Fin D → Bool) : ℕ :=
  ∑ i : Fin D, if h i then 2 ^ (D - 1 - i.1) else 0

/-- Bit extraction for `packHalfBits` via base-2 digit extraction (`digit_sum_pow`). -/
private lemma testBit_packHalfBits {D : ℕ} (h : Fin D → Bool) (i : Fin D) :
    Nat.testBit (packHalfBits h) (D - 1 - i.1) = h i := by
  let d : ℕ → ℕ := fun r ↦ if hr : r < D then (if h ⟨D - 1 - r, by omega⟩ then 1 else 0) else 0
  have hsum : packHalfBits h = ∑ r ∈ Finset.range D, d r * 2 ^ r := by
    rw [packHalfBits]
    refine Finset.sum_nbij (fun j : Fin D ↦ D - 1 - j.1) ?_ ?_ ?_ ?_
    · intro j _
      rw [Finset.mem_range]
      omega
    · intro a _ b _ hab
      dsimp only at hab
      exact Fin.ext (by omega)
    · intro r hr
      rw [Finset.mem_coe, Finset.mem_range] at hr
      refine ⟨⟨D - 1 - r, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by dsimp only; omega⟩
    · intro j _
      have hr : D - 1 - j.1 < D := by omega
      have hidx : (⟨D - 1 - (D - 1 - j.1), by omega⟩ : Fin D) = j := by
        apply Fin.ext; dsimp only; omega
      dsimp only [d]
      simp only [hr, ↓reduceDIte, hidx]
      cases h j <;> simp
  have hd_lt : ∀ r < D, d r < 2 := by
    intro r hr
    dsimp only [d]
    simp only [hr, ↓reduceDIte]
    split_ifs <;> decide
  have hdig := digit_sum_pow (by decide : 0 < 2) (by omega : D - 1 - i.1 < D) d hd_lt
  rw [← hsum] at hdig
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod, hdig]
  have hr : D - 1 - i.1 < D := by omega
  have hidx : (⟨D - 1 - (D - 1 - i.1), by omega⟩ : Fin D) = i := by
    apply Fin.ext; dsimp only; omega
  dsimp only [d]
  simp only [hr, ↓reduceDIte, hidx]
  cases h i <;> decide

/-- If the first two bits of a length-10 half-sequence are `false`, its packed value is `< 256`. -/
private lemma packHalfBits_lt_256 (h : Fin 10 → Bool) (h0 : h 0 = false) (h1 : h 1 = false) :
    packHalfBits h < 256 := by
  rw [packHalfBits]
  have hsum :
      ∑ i : Fin 10, (if h i then 2 ^ (10 - 1 - i.1) else 0) ≤
        ∑ i : Fin 10, if i.1 < 2 then 0 else 2 ^ (10 - 1 - i.1) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i.1 < 2
    · have hi01 : i = 0 ∨ i = 1 := by
        have : i.1 = 0 ∨ i.1 = 1 := by omega
        rcases this with hval | hval
        · exact Or.inl (Fin.ext hval)
        · exact Or.inr (Fin.ext hval)
      rcases hi01 with rfl | rfl <;> simp [h0, h1]
    · simp only [hi, ↓reduceIte]
      split_ifs
      · exact le_rfl
      · exact Nat.zero_le _
  have hval : (∑ i : Fin 10, if i.1 < 2 then 0 else 2 ^ (10 - 1 - i.1)) = 255 := by decide
  omega

/-- Binary-tree universal Boolean checker over `[start, start + 2 ^ d)` of recursion depth `d`. -/
private def allPow (P : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => P start
  | d + 1 => allPow P start d && allPow P (start + 2 ^ d) d

private lemma allPow_eq_true (P : ℕ → Bool) :
    ∀ (d start : ℕ), allPow P start d = true →
      ∀ k, start ≤ k → k < start + 2 ^ d → P k = true
  | 0, start, h, k, h1, h2 => by
    have hk : k = start := by omega
    subst hk
    exact h
  | d + 1, start, h, k, h1, h2 => by
    rw [allPow, Bool.and_eq_true] at h
    have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    by_cases hlt : k < start + 2 ^ d
    · exact allPow_eq_true P d start h.1 k h1 hlt
    · exact allPow_eq_true P d (start + 2 ^ d) h.2 k (by omega) (by omega)

/-- Exhaustive binary-tree kernel check over all `256` normalized length-19 skew-symmetric
sequences (`0 ≤ hexVal < 256`, depth `8`): every one has sidelobe energy `≥ 33`. -/
private lemma skew19_all_256_ge_33 :
    allPow (fun v ↦ decide (33 ≤ kroneckerSkewHexEnergy 10 5 v)) 0 8 = true := by
  decide

/-- Universal lower bound on the `L = 19` skew-symmetric search space: every skew-symmetric binary
sequence of length `19` has sidelobe energy at least `33`. -/
theorem skewBinarySeq19_sidelobeEnergy_ge_33 {x : Fin 19 → ℤ}
    (hbin : IsBinarySeq x) (hsk : IsSkewSymmetricSeq x) :
    33 ≤ sidelobeEnergy x := by
  -- Step 1: normalize `x 0 = 1` via `seqNeg` (preserving energy, binarity, and skew-symmetry).
  let y : Fin 19 → ℤ := if x 0 = 1 then x else seqNeg x
  have hyE : sidelobeEnergy y = sidelobeEnergy x := by
    dsimp only [y]
    split_ifs
    · rfl
    · exact sidelobeEnergy_seqNeg x
  have hyBin : IsBinarySeq y := by
    dsimp only [y]
    split_ifs
    · exact hbin
    · exact hbin.seqNeg
  have hySk : IsSkewSymmetricSeq y := by
    dsimp only [y]
    split_ifs
    · exact hsk
    · exact hsk.seqNeg
  have hy0 : y 0 = 1 := by
    dsimp only [y]
    split_ifs with h0
    · exact h0
    · rcases (isBinarySeq_iff.mp hbin) 0 with h1 | hm1
      · exact (h0 h1).elim
      · simp [seqNeg_apply, hm1]
  -- Step 2: normalize `z 0 = 1` and `z 1 = 1` via `seqAltNeg`.
  let z : Fin 19 → ℤ := if y 1 = 1 then y else seqAltNeg y
  have hzE : sidelobeEnergy z = sidelobeEnergy x := by
    rw [← hyE]
    dsimp only [z]
    split_ifs
    · rfl
    · exact sidelobeEnergy_seqAltNeg y
  have hzBin : IsBinarySeq z := by
    dsimp only [z]
    split_ifs
    · exact hyBin
    · exact hyBin.seqAltNeg
  have hzSk : IsSkewSymmetricSeq z := by
    dsimp only [z]
    split_ifs
    · exact hySk
    · exact hySk.seqAltNeg
  have hz0 : z 0 = 1 := by
    dsimp only [z]
    split_ifs
    · exact hy0
    · simp [seqAltNeg_apply, hy0]
  have hz1 : z 1 = 1 := by
    dsimp only [z]
    split_ifs with h1
    · exact h1
    · rcases (isBinarySeq_iff.mp hyBin) 1 with h1' | hm1
      · exact (h1 h1').elim
      · simp [seqAltNeg_apply, hm1]
  -- Step 3: pack `z` into a `< 256` hex value and apply the certified Kronecker bound.
  let h : Fin 10 → Bool := skewBinaryEquiv (D := 10) (by decide) ⟨z, hzBin, hzSk⟩
  have hz_eq : skewOfBool h = z := by
    rw [← skewBinaryEquiv_symm_val (D := 10) (by decide) h]
    exact congrArg Subtype.val ((skewBinaryEquiv (D := 10) (by decide)).symm_apply_apply _)
  have hh0 : h 0 = false := by
    have h0 := congrFun hz_eq 0
    rw [skewOfBool_lt h (by decide), hz0] at h0
    cases hv : h 0
    · rfl
    · simp [hv] at h0
  have hh1 : h 1 = false := by
    have h1 := congrFun hz_eq 1
    rw [skewOfBool_lt h (by decide), hz1] at h1
    cases hv : h 1
    · rfl
    · simp [hv] at h1
  let v := packHalfBits h
  have hv_lt : v < 256 := packHalfBits_lt_256 h hh0 hh1
  have hdec : decodeHexHalf 10 v = h := by
    ext i
    rw [decodeHexHalf_apply]
    exact testBit_packHalfBits h i
  have hseq_eq : decodeHexSeq 10 v = z := by
    rw [decodeHexSeq_eq, hdec, hz_eq]
  rw [← hzE, ← hseq_eq, sidelobeEnergy_decodeHexSeq_eq_kronecker (d := 5) (by decide) (by decide) v]
  exact of_decide_eq_true
    (allPow_eq_true _ 8 0 skew19_all_256_ge_33 v (Nat.zero_le v) (by simpa using hv_lt))

/-- Bitmask encoding of an explicit length-19 non-skew binary sequence
`[-1, 1, -1, 1, 1, 1, 1, 1, 1, -1, 1, -1, -1, 1, 1, -1, -1, -1, 1]` achieving energy `29 < 33`. -/
def nonSkewWitness19 : Fin 19 → ℤ :=
  fun i ↦ boolToSign (Nat.testBit 0b0111001101000000101 i.1)

/-- The explicit length-19 witness is binary and achieves exact sidelobe energy `29`. -/
theorem nonSkewWitness19_spec :
    IsBinarySeq nonSkewWitness19 ∧
      sidelobeEnergy nonSkewWitness19 = 29 ∧
      golayMeritFactor nonSkewWitness19 = (19 : ℝ) ^ 2 / (2 * 29) := by
  have hbin : IsBinarySeq nonSkewWitness19 := by
    rw [isBinarySeq_iff]
    intro i
    exact boolToSign_eq_one_or_neg_one _
  have hE : sidelobeEnergy nonSkewWitness19 = 29 := by
    let bf : ℕ → ℕ := fun i ↦ if Nat.testBit 0b0111001101000000101 i then 1 else 0
    rw [sidelobeEnergy_eq_kroneckerEnergy 19 5 (by decide) (by decide) bf
      (fun i _ ↦ by dsimp only [bf]; split_ifs <;> decide)]
    · decide
    · intro i
      dsimp only [nonSkewWitness19, bf]
      cases Nat.testBit 0b0111001101000000101 i.1 <;> norm_num
  refine ⟨hbin, hE, ?_⟩
  rw [golayMeritFactor_def, hE]
  norm_num

/-- Formal proof of the paper's remark (`main.tex:162-163, 600-601`):
"optimal skew-symmetric sequences may not be optimal for the entire search space."
At length `L = 19`, `nonSkewWitness19` achieves strictly lower sidelobe energy (`29 < 33`)
and strictly higher Golay merit factor (`361 / 58 > 361 / 66`) than every skew-symmetric binary
sequence of length `19`. -/
theorem exists_nonSkew_strictly_better_than_all_skew_19 :
    ∃ y : Fin 19 → ℤ, IsBinarySeq y ∧
      ∀ x : Fin 19 → ℤ, IsBinarySeq x → IsSkewSymmetricSeq x →
        sidelobeEnergy y < sidelobeEnergy x ∧ golayMeritFactor x < golayMeritFactor y := by
  refine ⟨nonSkewWitness19, nonSkewWitness19_spec.1, fun x hxBin hxSk ↦ ?_⟩
  have h33 := skewBinarySeq19_sidelobeEnergy_ge_33 hxBin hxSk
  have hlt : sidelobeEnergy nonSkewWitness19 < sidelobeEnergy x := by
    rw [nonSkewWitness19_spec.2.1]
    omega
  exact ⟨hlt,
    (golayMeritFactor_lt_iff_sidelobeEnergy_gt (by decide) hxBin nonSkewWitness19_spec.1).mpr hlt⟩

end Papers.arxiv_2210_15962
