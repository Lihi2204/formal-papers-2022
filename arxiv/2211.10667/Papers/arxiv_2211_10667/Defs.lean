module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Huang, Shihao Zhang, Lvzhou Li,
   "Quantum Algorithms for Identifying Hidden Strings with Applications to Matroid Problems",
   arXiv:2211.10667, https://arxiv.org/abs/2211.10667, DOI:
   https://doi.org/10.1016/j.tcs.2023.114255. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Core Definitions for the Hidden String Problem (HSP)

This module formalizes the notations, oracles, and structural properties of the Hidden String
Problem (HSP) from Section 1.1 of Xiaowei Huang, Shihao Zhang, and Lvzhou Li,
*Quantum Algorithms for Identifying Hidden Strings with Applications to Matroid Problems*
(`arXiv:2211.10667`).

## Main definitions

* `Papers.arxiv_2211_10667.idxSet`: the index set `Idx(z) = {j | z j = true}` of `1`s in a bit
  string.
* `Papers.arxiv_2211_10667.singleBit`: the basis bit string `e_j` with a single `1` at `j`.
* `Papers.arxiv_2211_10667.bitAnd`, `bitOr`, `bitOrSet`: bitwise AND, bitwise OR, and bitwise OR
  over a finite set of bit strings.
* `Papers.arxiv_2211_10667.natDot`: the natural-number inner product `x · y = ∑ j, x_j y_j`.
* `Papers.arxiv_2211_10667.maxInnerProdOracle`, `maxInnerProdOracleInt`, `hspRankOracle`:
  the max inner product oracle `O^S_max` (Definition 1, Eq. (1)) and its specialization `r(x)`
  for HSP (Eq. (3)).
* `Papers.arxiv_2211_10667.subSetOracle`: the sub-set oracle `O^S_sub` (Definition 2, Eq. (2)).
* `Papers.arxiv_2211_10667.IsHSPPair`, `hspPairs`: the HSP promise `|s| = |s'|` and
  `|s ⊕ s'| = 2`, and the finite set of all valid unordered HSP pairs `{s, s'}`.
* `Papers.arxiv_2211_10667.deltaStrings`: the set `Δ_t` of strings obtained by flipping one `1`
  in `t` to `0`.

## Main results

* `Papers.arxiv_2211_10667.IsHSPPair.exists_diff_indices`: canonical characterization of an HSP
  pair via its unique two differing coordinates `i ≠ j`.
* `Papers.arxiv_2211_10667.IsHSPPair.hspRankOracle_eq_partition`: Eq. (6), partitioning
  `r(x)` according to `(x_i, x_j)`.
* `Papers.arxiv_2211_10667.subSetOracle_singleBit_eq_bitOrSet`: Eq. (11), recovering `x · t`
  from `O_sub(e_j)`.
* `Papers.arxiv_2211_10667.card_deltaStrings_eq_weight` and
  `Papers.arxiv_2211_10667.card_deltaStrings_ne_weight_sub_one`: proof that `|Δ_t| = |t|`
  (documenting the minor off-by-one typo `|Δ_t| = |t| - 1` at `main.tex:617`).
* `Papers.arxiv_2211_10667.exists_isHSPPair`: non-degenerate inhabitation of `IsHSPPair` for all
  `n ≥ 2`.
-/

public section

namespace Papers.arxiv_2211_10667

open Finset Cslib Cslib.BitString

variable {n : ℕ}

/-! ### Bit-string operations and notations -/

/-- The index set `Idx(z) = {j : Fin n | z j = true}` of `1`-bits in `z`. -/
@[expose] def idxSet (z : BitString n) : Finset (Fin n) :=
  univ.filter fun j => z j = true

@[simp] theorem mem_idxSet {z : BitString n} {j : Fin n} :
    j ∈ idxSet z ↔ z j = true := by
  simp [idxSet]

theorem card_idxSet (z : BitString n) : (idxSet z).card = weight z :=
  rfl

theorem weight_eq_sum_toNat (z : BitString n) :
    weight z = ∑ l : Fin n, (z l).toNat := by
  rw [weight, Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ => ?_
  cases z l <;> simp

/-- The bit string corresponding to a subset of coordinates `A ⊆ Fin n`. -/
@[expose] def ofIdxSet (A : Finset (Fin n)) : BitString n :=
  fun j => decide (j ∈ A)

@[simp] theorem ofIdxSet_apply (A : Finset (Fin n)) (j : Fin n) :
    ofIdxSet A j = decide (j ∈ A) := rfl

@[simp] theorem idxSet_ofIdxSet (A : Finset (Fin n)) : idxSet (ofIdxSet A) = A := by
  ext j
  simp

@[simp] theorem ofIdxSet_idxSet (z : BitString n) : ofIdxSet (idxSet z) = z := by
  funext j
  cases h : z j <;> simp [h]

theorem idxSet_injective : Function.Injective (idxSet (n := n)) :=
  Function.LeftInverse.injective ofIdxSet_idxSet

theorem ofIdxSet_injective : Function.Injective (ofIdxSet (n := n)) :=
  Function.LeftInverse.injective idxSet_ofIdxSet

/-- The basis string `e_j` with `1` at coordinate `j` and `0` elsewhere. -/
@[expose] def singleBit (j : Fin n) : BitString n :=
  fun l => decide (l = j)

@[simp] theorem singleBit_apply (j l : Fin n) : singleBit j l = decide (l = j) := rfl

@[simp] theorem idxSet_singleBit (j : Fin n) : idxSet (singleBit j) = {j} := by
  ext l
  simp

@[simp] theorem weight_singleBit (j : Fin n) : weight (singleBit j) = 1 := by
  rw [← card_idxSet, idxSet_singleBit, card_singleton]

/-- Bitwise AND of two `n`-bit strings. -/
@[expose] def bitAnd (x y : BitString n) : BitString n :=
  fun j => x j && y j

@[simp] theorem bitAnd_apply (x y : BitString n) (j : Fin n) :
    bitAnd x y j = (x j && y j) := rfl

theorem bitAnd_comm (x y : BitString n) : bitAnd x y = bitAnd y x := by
  funext j; simp [Bool.and_comm]

theorem idxSet_bitAnd (x y : BitString n) : idxSet (bitAnd x y) = idxSet x ∩ idxSet y := by
  ext j; simp

/-- Bitwise OR of two `n`-bit strings. -/
@[expose] def bitOr (x y : BitString n) : BitString n :=
  fun j => x j || y j

@[simp] theorem bitOr_apply (x y : BitString n) (j : Fin n) :
    bitOr x y j = (x j || y j) := rfl

theorem bitOr_comm (x y : BitString n) : bitOr x y = bitOr y x := by
  funext j; simp [Bool.or_comm]

theorem idxSet_bitOr (x y : BitString n) : idxSet (bitOr x y) = idxSet x ∪ idxSet y := by
  ext j; simp

theorem idxSet_add (x y : BitString n) :
    idxSet (x + y) = symmDiff (idxSet x) (idxSet y) := by
  ext j
  simp only [mem_idxSet, Pi.add_apply, Finset.mem_symmDiff]
  change (x j ^^ y j) = true ↔ (x j = true ∧ ¬y j = true) ∨ (y j = true ∧ ¬x j = true)
  cases x j <;> cases y j <;> decide

/-- The bitwise OR `⋁_{s ∈ S} s` of a finite set of `n`-bit strings. -/
@[expose] def bitOrSet (S : Finset (BitString n)) : BitString n :=
  fun j => decide (∃ s ∈ S, s j = true)

@[simp] theorem bitOrSet_apply_eq_true (S : Finset (BitString n)) (j : Fin n) :
    bitOrSet S j = true ↔ ∃ s ∈ S, s j = true := by
  simp [bitOrSet]

theorem bitOrSet_pair (s s' : BitString n) :
    bitOrSet ({s, s'} : Finset (BitString n)) = bitOr s s' := by
  funext j
  cases hs : s j <;> cases hs' : s' j <;> simp [bitOrSet, bitOr, hs, hs']

/-- The integer (natural-number) inner product `x · y = ∑ j, x_j y_j` of two `n`-bit strings. -/
@[expose] def natDot (x y : BitString n) : ℕ :=
  ∑ j : Fin n, (x j && y j).toNat

theorem natDot_comm (x y : BitString n) : natDot x y = natDot y x :=
  Finset.sum_congr rfl fun j _ => by rw [Bool.and_comm]

theorem natDot_eq_weight_bitAnd (x y : BitString n) : natDot x y = weight (bitAnd x y) := by
  rw [natDot, weight_eq_sum_toNat]
  rfl

theorem natDot_eq_card_inter (x y : BitString n) :
    natDot x y = (idxSet x ∩ idxSet y).card := by
  rw [natDot_eq_weight_bitAnd, ← card_idxSet, idxSet_bitAnd]

theorem natDot_le_weight_left (x y : BitString n) : natDot x y ≤ weight x := by
  rw [natDot_eq_card_inter, ← card_idxSet]
  exact Finset.card_le_card Finset.inter_subset_left

theorem natDot_le_weight_right (x y : BitString n) : natDot x y ≤ weight y := by
  rw [natDot_comm]
  exact natDot_le_weight_left y x

theorem natDot_eq_weight_left_iff (x y : BitString n) :
    natDot x y = weight x ↔ idxSet x ⊆ idxSet y := by
  rw [natDot_eq_card_inter, ← card_idxSet]
  constructor
  · intro h
    have heq : idxSet x ∩ idxSet y = idxSet x :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left h.ge
    rw [← heq]
    exact Finset.inter_subset_right
  · intro h
    rw [Finset.inter_eq_left.mpr h]

/-- Parity of the natural inner product coincides with the `𝔽₂` Boolean dot product `x ⬝ᵥ y`. -/
theorem neg_one_pow_natDot_eq_signVal (x y : BitString n) :
    (-1 : ℝ) ^ natDot x y = signVal (x ⬝ᵥ y) := by
  rw [natDot, dotProduct]
  have hgen : ∀ s : Finset (Fin n),
      (-1 : ℝ) ^ (∑ j ∈ s, (x j && y j).toNat) =
        signVal (∑ j ∈ s, x j * y j) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp [Bool.zero_eq_false]
    | cons a s ha ih =>
      rw [Finset.sum_cons, pow_add, Finset.sum_cons]
      change (-1 : ℝ) ^ (x a && y a).toNat * (-1 : ℝ) ^ (∑ j ∈ s, (x j && y j).toNat) =
        signVal ((x a && y a) ^^ (∑ j ∈ s, x j * y j))
      rw [signVal_xor, ← ih, signVal_eq_neg_one_pow]
  exact hgen univ

/-- Complex version of `neg_one_pow_natDot_eq_signVal`. -/
theorem neg_one_pow_natDot_eq_signVal_complex (x y : BitString n) :
    (-1 : ℂ) ^ natDot x y = ((signVal (x ⬝ᵥ y) : ℝ) : ℂ) := by
  have h := congrArg (Complex.ofReal : ℝ → ℂ) (neg_one_pow_natDot_eq_signVal x y)
  simpa using h

/-- Product of `signVal (y j)` over the `1`-bits of `x` equals `signVal (x ⬝ᵥ y)`. -/
theorem prod_signVal_idxSet (x y : BitString n) :
    (∏ j ∈ idxSet x, signVal (y j)) = signVal (x ⬝ᵥ y) := by
  rw [← neg_one_pow_natDot_eq_signVal, natDot]
  have hprod : (∏ j ∈ idxSet x, signVal (y j)) =
      ∏ j : Fin n, (-1 : ℝ) ^ (x j && y j).toNat := by
    rw [idxSet, Finset.prod_filter]
    refine Finset.prod_congr rfl fun j _ => ?_
    cases x j <;> cases y j <;> simp [signVal]
  rw [hprod, ← Finset.prod_pow_eq_pow_sum]

/-! ### Oracles (Definitions 1 and 2) -/

/-- **Definition 1 (Max Inner Product Oracle)** (`def:rank-oracle`, Eq. (1)):
for `S ⊆ {0, 1}^n`, `O^S_max(x) = max {x · s : s ∈ S}` (taking value `0` when `S = ∅`). -/
@[expose] def maxInnerProdOracle (S : Finset (BitString n)) (x : BitString n) : ℕ :=
  S.sup fun s => natDot x s

/-- Integer-valued version `O^S_max : {0, 1}^n → ℤ` matching the codomain in Definition 1. -/
@[expose] def maxInnerProdOracleInt (S : Finset (BitString n)) (x : BitString n) : ℤ :=
  (maxInnerProdOracle S x : ℤ)

theorem maxInnerProdOracle_pair (s s' x : BitString n) :
    maxInnerProdOracle ({s, s'} : Finset (BitString n)) x = max (natDot x s) (natDot x s') := by
  simp [maxInnerProdOracle]

theorem maxInnerProdOracle_image {α : Type*} (B : Finset α) (f : α → BitString n)
    (x : BitString n) :
    maxInnerProdOracle (B.image f) x = B.sup fun b => natDot x (f b) := by
  rw [maxInnerProdOracle, Finset.sup_image]
  rfl

/-- Specialization `r(x) = max(x · s, x · s')` of the max inner product oracle for HSP (Eq. (3)). -/
@[expose] def hspRankOracle (s s' : BitString n) (x : BitString n) : ℕ :=
  max (natDot x s) (natDot x s')

theorem hspRankOracle_comm (s s' x : BitString n) :
    hspRankOracle s s' x = hspRankOracle s' s x :=
  max_comm _ _

theorem hspRankOracle_eq_maxInnerProdOracle (s s' x : BitString n) :
    hspRankOracle s s' x = maxInnerProdOracle {s, s'} x :=
  (maxInnerProdOracle_pair s s' x).symm

/-- **Definition 2 (Sub-set Oracle)** (`def:sub-string-oracle`, Eq. (2)):
for `S ⊆ {0, 1}^n`, `O^S_sub(x) = 1` iff `∃ s ∈ S, Idx(x) ⊆ Idx(s)`. -/
@[expose] def subSetOracle (S : Finset (BitString n)) (x : BitString n) : Bool :=
  decide (∃ s ∈ S, idxSet x ⊆ idxSet s)

@[simp] theorem subSetOracle_eq_true (S : Finset (BitString n)) (x : BitString n) :
    subSetOracle S x = true ↔ ∃ s ∈ S, idxSet x ⊆ idxSet s := by
  simp [subSetOracle]

theorem subSetOracle_pair_eq_true (s s' x : BitString n) :
    subSetOracle {s, s'} x = true ↔ idxSet x ⊆ idxSet s ∨ idxSet x ⊆ idxSet s' := by
  simp [subSetOracle]

/-- Eq. (11) (Section 3.1): `O^S_sub(e_j) = (⋁_{s ∈ S} s)_j`. -/
theorem subSetOracle_singleBit_eq_bitOrSet (S : Finset (BitString n)) (j : Fin n) :
    subSetOracle S (singleBit j) = bitOrSet S j := by
  apply Bool.eq_iff_iff.mpr
  simp [idxSet_singleBit]

/-- Eq. (11) (Section 3.1): `x · t = ∑ j, x_j · O^S_sub(e_j)` for `t = ⋁_{s ∈ S} s`. -/
theorem natDot_bitOrSet_eq_sum_subSetOracle (S : Finset (BitString n)) (x : BitString n) :
    natDot x (bitOrSet S) = ∑ j : Fin n, (x j && subSetOracle S (singleBit j)).toNat := by
  rw [natDot]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [subSetOracle_singleBit_eq_bitOrSet]

/-! ### The Hidden String Problem (HSP) promise and structural characterization -/

/-- The **HSP promise** on a pair of `n`-bit strings `(s, s')`:
`|s| = |s'|` and `|s ⊕ s'| = 2`. -/
@[expose] def IsHSPPair (s s' : BitString n) : Prop :=
  weight s = weight s' ∧ weight (s + s') = 2

instance instDecidableIsHSPPair (s s' : BitString n) : Decidable (IsHSPPair s s') := by
  unfold IsHSPPair
  infer_instance

theorem isHSPPair_iff (s s' : BitString n) :
    IsHSPPair s s' ↔ weight s = weight s' ∧ weight (s + s') = 2 := Iff.rfl

theorem IsHSPPair.symm {s s' : BitString n} (h : IsHSPPair s s') : IsHSPPair s' s :=
  ⟨h.1.symm, by rw [add_comm]; exact h.2⟩

theorem IsHSPPair.ne {s s' : BitString n} (h : IsHSPPair s s') : s ≠ s' := by
  intro heq
  subst heq
  have h2 := h.2
  have hzero : s + s = 0 := by
    funext l
    change (s l ^^ s l) = false
    simp
  have hw0 : weight (0 : BitString n) = 0 := by
    simp [weight, Bool.zero_eq_false]
  rw [hzero, hw0] at h2
  omega

/-- The canonical differing-coordinates characterization of an HSP pair:
`s` and `s'` differ at exactly two indices `i ≠ j`, with `s i = true, s j = false,
s' i = false, s' j = true`, and agree on every other coordinate. -/
theorem IsHSPPair.exists_diff_indices {s s' : BitString n} (h : IsHSPPair s s') :
    ∃ i j : Fin n, i ≠ j ∧
      s i = true ∧ s j = false ∧ s' i = false ∧ s' j = true ∧
      ∀ l : Fin n, l ≠ i → l ≠ j → s l = s' l := by
  have hcard : (idxSet (s + s')).card = 2 := h.2
  obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hcard
  have hmem : ∀ l : Fin n, s l ≠ s' l ↔ l = a ∨ l = b := by
    intro l
    have h1 : l ∈ idxSet (s + s') ↔ l = a ∨ l = b := by
      rw [hset]; simp
    have h2 : s l ≠ s' l ↔ l ∈ idxSet (s + s') := by
      rw [mem_idxSet]
      change s l ≠ s' l ↔ (s l ^^ s' l) = true
      cases s l <;> cases s' l <;> decide
    exact h2.trans h1
  have ha_ne : s a ≠ s' a := (hmem a).mpr (Or.inl rfl)
  have hb_ne : s b ≠ s' b := (hmem b).mpr (Or.inr rfl)
  have hagree : ∀ l : Fin n, l ≠ a → l ≠ b → s l = s' l := by
    intro l hla hlb
    by_contra hne
    rcases (hmem l).mp hne with rfl | rfl <;> contradiction
  have hsum_eq : ∑ l : Fin n, (s l).toNat = ∑ l : Fin n, (s' l).toNat := by
    rw [← weight_eq_sum_toNat s, ← weight_eq_sum_toNat s', h.1]
  have hsplit : ∀ z : BitString n,
      ∑ l : Fin n, (z l).toNat =
        (z a).toNat + (z b).toNat +
          ∑ l ∈ (univ.erase a).erase b, (z l).toNat := by
    intro z
    have hba : b ∈ univ.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
    rw [← Finset.add_sum_erase univ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase (univ.erase a) _ hba]
    omega
  rw [hsplit s, hsplit s'] at hsum_eq
  have hrest : ∑ l ∈ (univ.erase a).erase b, (s l).toNat =
      ∑ l ∈ (univ.erase a).erase b, (s' l).toNat :=
    Finset.sum_congr rfl fun l hl => by
      have hlb : l ≠ b := (Finset.mem_erase.mp hl).1
      have hla : l ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      rw [hagree l hla hlb]
  have hab_sum : (s a).toNat + (s b).toNat = (s' a).toNat + (s' b).toNat := by omega
  cases hsa : s a <;> cases hsb : s b <;> cases hs'a : s' a <;> cases hs'b : s' b
  · exfalso; exact ha_ne (hsa.trans hs'a.symm)
  · exfalso; exact ha_ne (hsa.trans hs'a.symm)
  · exfalso; exact hb_ne (hsb.trans hs'b.symm)
  · exfalso; simp [hsa, hsb, hs'a, hs'b] at hab_sum
  · exfalso; exact ha_ne (hsa.trans hs'a.symm)
  · exfalso; exact ha_ne (hsa.trans hs'a.symm)
  · exact ⟨b, a, Ne.symm hab, hsb, hsa, hs'b, hs'a, fun l hlb hla => hagree l hla hlb⟩
  · exfalso; exact hb_ne (hsb.trans hs'b.symm)
  · exfalso; exact hb_ne (hsb.trans hs'b.symm)
  · exact ⟨a, b, hab, hsa, hsb, hs'a, hs'b, hagree⟩
  · exfalso; exact ha_ne (hsa.trans hs'a.symm)
  · exfalso; exact ha_ne (hsa.trans hs'a.symm)
  · exfalso; simp [hsa, hsb, hs'a, hs'b] at hab_sum
  · exfalso; exact hb_ne (hsb.trans hs'b.symm)
  · exfalso; exact ha_ne (hsa.trans hs'a.symm)
  · exfalso; exact ha_ne (hsa.trans hs'a.symm)

/-- Converse: two strings differing oppositely at exactly two coordinates form an HSP pair. -/
theorem isHSPPair_of_diff_indices {s s' : BitString n} {i j : Fin n} (hij : i ≠ j)
    (hsi : s i = true) (hsj : s j = false) (hs'i : s' i = false) (hs'j : s' j = true)
    (hagree : ∀ l : Fin n, l ≠ i → l ≠ j → s l = s' l) :
    IsHSPPair s s' := by
  constructor
  · rw [weight_eq_sum_toNat, weight_eq_sum_toNat]
    have hji : j ∈ univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (univ.erase i) _ hji,
      ← Finset.add_sum_erase univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (univ.erase i) _ hji]
    have hrest : ∑ l ∈ (univ.erase i).erase j, (s l).toNat =
        ∑ l ∈ (univ.erase i).erase j, (s' l).toNat :=
      Finset.sum_congr rfl fun l hl => by
        have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
        have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        rw [hagree l hli hlj]
    rw [hsi, hsj, hs'i, hs'j, hrest]
    simp
  · rw [← card_idxSet]
    have hset : idxSet (s + s') = {i, j} := by
      ext l
      simp only [mem_idxSet, Pi.add_apply, Finset.mem_insert, Finset.mem_singleton]
      change (s l ^^ s' l) = true ↔ l = i ∨ l = j
      by_cases hli : l = i
      · subst hli; simp [hsi, hs'i]
      · by_cases hlj : l = j
        · subst hlj; simp [hsj, hs'j]
        · rw [hagree l hli hlj]; simp [hli, hlj]
    rw [hset, Finset.card_pair hij]

theorem IsHSPPair.two_le_len {s s' : BitString n} (h : IsHSPPair s s') : 2 ≤ n := by
  obtain ⟨i, j, hij, _⟩ := h.exists_diff_indices
  have hcard : ({i, j} : Finset (Fin n)).card ≤ Fintype.card (Fin n) :=
    Finset.card_le_univ _
  rw [Finset.card_pair hij, Fintype.card_fin] at hcard
  exact hcard

theorem IsHSPPair.weight_bounds {s s' : BitString n} (h : IsHSPPair s s') :
    1 ≤ weight s ∧ weight s ≤ n - 1 := by
  obtain ⟨i, j, _, hsi, hsj, _⟩ := h.exists_diff_indices
  have hpos : 1 ≤ weight s := by
    rw [← card_idxSet]
    exact Finset.one_le_card.mpr ⟨i, by simp [hsi]⟩
  have hlt : weight s < n := by
    rw [← card_idxSet]
    calc (idxSet s).card
        < (univ : Finset (Fin n)).card :=
          Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun heq => by
            have : j ∈ idxSet s := heq ▸ Finset.mem_univ j
            simp [hsj] at this)
      _ = n := by simp
  exact ⟨hpos, by omega⟩

theorem IsHSPPair.hspRankOracle_lt {s s' : BitString n} (h : IsHSPPair s s') (x : BitString n) :
    hspRankOracle s s' x < n := by
  have ⟨_, hle⟩ := h.weight_bounds
  have hn : 2 ≤ n := h.two_le_len
  have h1 : natDot x s ≤ weight s := natDot_le_weight_right x s
  have h2 : natDot x s' ≤ weight s' := natDot_le_weight_right x s'
  rw [← h.1] at h2
  rw [hspRankOracle]
  omega

/-- Weights of the four strings `s ∧ s'`, `s`, `s'`, `s ∨ s'` are `w - 1, w, w, w + 1`. -/
theorem IsHSPPair.weight_bitAnd {s s' : BitString n} (h : IsHSPPair s s') :
    weight (bitAnd s s') + 1 = weight s := by
  obtain ⟨i, j, _, hsi, hsj, hs'i, _, hagree⟩ := h.exists_diff_indices
  have hset : idxSet s = insert i (idxSet (bitAnd s s')) := by
    ext l
    simp only [mem_idxSet, Finset.mem_insert, bitAnd_apply, Bool.and_eq_true]
    by_cases hli : l = i
    · subst hli; simp [hsi]
    · by_cases hlj : l = j
      · subst hlj; simp [hsj, hli]
      · rw [hagree l hli hlj]; simp [hli]
  have hnotmem : i ∉ idxSet (bitAnd s s') := by simp [hs'i]
  rw [← card_idxSet, ← card_idxSet, hset, Finset.card_insert_of_notMem hnotmem]

theorem IsHSPPair.weight_bitOr {s s' : BitString n} (h : IsHSPPair s s') :
    weight (bitOr s s') = weight s + 1 := by
  obtain ⟨i, j, _, hsi, hsj, _, hs'j, hagree⟩ := h.exists_diff_indices
  have hset : idxSet (bitOr s s') = insert j (idxSet s) := by
    ext l
    simp only [mem_idxSet, Finset.mem_insert, bitOr_apply, Bool.or_eq_true]
    by_cases hlj : l = j
    · subst hlj; simp [hs'j]
    · by_cases hli : l = i
      · subst hli; simp [hsi, hlj]
      · rw [hagree l hli hlj]; simp [hlj]
  have hnotmem : j ∉ idxSet s := by simp [hsj]
  rw [← card_idxSet, ← card_idxSet, hset, Finset.card_insert_of_notMem hnotmem]

/-- Eq. (6) of Section 2.1: on an HSP pair `(s, s')` differing at `(i, j)`,
`r(x) = (s ∧ s') · x` when `x_i = x_j = 0`, and `(s ∧ s') · x + 1` otherwise. -/
theorem IsHSPPair.hspRankOracle_eq_partition {s s' : BitString n} {i j : Fin n} (hij : i ≠ j)
    (hsi : s i = true) (hsj : s j = false) (hs'i : s' i = false) (hs'j : s' j = true)
    (hagree : ∀ l : Fin n, l ≠ i → l ≠ j → s l = s' l) (x : BitString n) :
    hspRankOracle s s' x =
      natDot x (bitAnd s s') + if x i = false ∧ x j = false then 0 else 1 := by
  have hji : j ∈ univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
  have hdot_s : natDot x s = natDot x (bitAnd s s') + (x i).toNat := by
    rw [natDot, natDot,
      ← Finset.add_sum_erase univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (univ.erase i) _ hji,
      ← Finset.add_sum_erase univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (univ.erase i) _ hji]
    have hrest : ∑ l ∈ (univ.erase i).erase j, (x l && s l).toNat =
        ∑ l ∈ (univ.erase i).erase j, (x l && bitAnd s s' l).toNat :=
      Finset.sum_congr rfl fun l hl => by
        have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
        have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        simp [bitAnd, hagree l hli hlj]
    rw [hrest]
    simp [bitAnd, hsi, hsj, hs'i, hs'j]
    omega
  have hdot_s' : natDot x s' = natDot x (bitAnd s s') + (x j).toNat := by
    rw [natDot, natDot,
      ← Finset.add_sum_erase univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (univ.erase i) _ hji,
      ← Finset.add_sum_erase univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (univ.erase i) _ hji]
    have hrest : ∑ l ∈ (univ.erase i).erase j, (x l && s' l).toNat =
        ∑ l ∈ (univ.erase i).erase j, (x l && bitAnd s s' l).toNat :=
      Finset.sum_congr rfl fun l hl => by
        have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
        have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        simp [bitAnd, hagree l hli hlj]
    rw [hrest]
    simp [bitAnd, hsi, hsj, hs'i, hs'j]
    omega
  rw [hspRankOracle, hdot_s, hdot_s']
  cases x i <;> cases x j <;> simp

/-- The finite set of all valid unordered HSP instances `{s, s'} ⊆ {0, 1}^n`. -/
@[expose] def hspPairs (n : ℕ) : Finset (Finset (BitString n)) :=
  univ.filter fun S => ∃ s s' : BitString n, IsHSPPair s s' ∧ S = {s, s'}

theorem mem_hspPairs {S : Finset (BitString n)} :
    S ∈ hspPairs n ↔ ∃ s s' : BitString n, IsHSPPair s s' ∧ S = {s, s'} := by
  simp [hspPairs]

theorem IsHSPPair.pair_mem_hspPairs {s s' : BitString n} (h : IsHSPPair s s') :
    ({s, s'} : Finset (BitString n)) ∈ hspPairs n :=
  mem_hspPairs.mpr ⟨s, s', h, rfl⟩

/-! ### The neighborhood `Δ_t` (Section 3.2) and source-note counterexample -/

/-- Flip bit `j` of a bit string `t`. -/
@[expose] def flipBit (t : BitString n) (j : Fin n) : BitString n :=
  t + singleBit j

@[simp] theorem flipBit_apply (t : BitString n) (j l : Fin n) :
    flipBit t j l = if l = j then !t j else t l := by
  change (t l ^^ decide (l = j)) = _
  by_cases h : l = j
  · subst h; simp
  · simp [h]

theorem flipBit_injective_on_idx (t : BitString n) :
    Function.Injective (flipBit t) := by
  intro j₁ j₂ h
  by_contra hne
  have h1 := congrFun h j₁
  simp [hne] at h1

/-- The set `Δ_t` of strings obtained by replacing exactly one `1` in `t` by `0`
(Section 3.2, `main.tex:617`). -/
@[expose] def deltaStrings (t : BitString n) : Finset (BitString n) :=
  (idxSet t).image (flipBit t)

theorem mem_deltaStrings {t x : BitString n} :
    x ∈ deltaStrings t ↔ ∃ j : Fin n, t j = true ∧ x = flipBit t j := by
  simp only [deltaStrings, Finset.mem_image, mem_idxSet]
  exact ⟨fun ⟨j, hj, hxj⟩ => ⟨j, hj, hxj.symm⟩, fun ⟨j, hj, hxj⟩ => ⟨j, hj, hxj.symm⟩⟩

/-- The exact cardinality of `Δ_t` is `|t|` (not `|t| - 1` as written in `main.tex:617`). -/
theorem card_deltaStrings_eq_weight (t : BitString n) :
    (deltaStrings t).card = weight t := by
  rw [deltaStrings, Finset.card_image_of_injective _ (flipBit_injective_on_idx t), card_idxSet]

/-- **Formalization note witness (`main.tex:617`, `arXiv:2211.10667`)**:
for every HSP pair `(s, s')` and `t = s ∨ s'`, `|Δ_t| = |t| ≠ |t| - 1` (since `|t| ≥ 2`). -/
theorem card_deltaStrings_ne_weight_sub_one {s s' : BitString n} (h : IsHSPPair s s') :
    (deltaStrings (bitOr s s')).card ≠ weight (bitOr s s') - 1 := by
  rw [card_deltaStrings_eq_weight, h.weight_bitOr]
  have ⟨hpos, _⟩ := h.weight_bounds
  omega

/-- For an HSP pair `(s, s')` and `t = s ∨ s'`, a string `x ∈ Δ_t` satisfies `O_sub(x) = 1`
if and only if `x = s` or `x = s'`. -/
theorem IsHSPPair.mem_deltaStrings_and_subSetOracle_iff {s s' : BitString n} (h : IsHSPPair s s')
    {x : BitString n} (hx : x ∈ deltaStrings (bitOr s s')) :
    subSetOracle {s, s'} x = true ↔ x = s ∨ x = s' := by
  obtain ⟨k, htk, rfl⟩ := mem_deltaStrings.mp hx
  have hcard_x : (idxSet (flipBit (bitOr s s') k)).card = weight s := by
    have hsub : idxSet (flipBit (bitOr s s') k) = (idxSet (bitOr s s')).erase k := by
      ext l
      simp only [mem_idxSet, flipBit_apply, Finset.mem_erase]
      by_cases hlk : l = k
      · subst hlk
        simp only [↓reduceIte, htk, Bool.not_true, Bool.false_eq_true, ne_eq, not_true_eq_false,
          false_and]
      · simp [hlk]
    rw [hsub, Finset.card_erase_of_mem (mem_idxSet.mpr htk), card_idxSet, h.weight_bitOr]
    omega
  rw [subSetOracle_pair_eq_true]
  constructor
  · rintro (hs | hs')
    · left
      exact idxSet_injective (Finset.eq_of_subset_of_card_le hs (by rw [card_idxSet, hcard_x]))
    · right
      exact idxSet_injective
        (Finset.eq_of_subset_of_card_le hs' (by rw [card_idxSet, ← h.1, hcard_x]))
  · rintro (heq | heq)
    · left; rw [heq]
    · right; rw [heq]

/-- Both hidden strings `s` and `s'` belong to `Δ_{s ∨ s'}`. -/
theorem IsHSPPair.mem_deltaStrings_left {s s' : BitString n} (h : IsHSPPair s s') :
    s ∈ deltaStrings (bitOr s s') := by
  obtain ⟨i, j, _, hsi, hsj, _, hs'j, hagree⟩ := h.exists_diff_indices
  refine mem_deltaStrings.mpr ⟨j, by simp [hs'j], ?_⟩
  funext l
  by_cases hlj : l = j
  · subst hlj; simp [hsj, hs'j]
  · by_cases hli : l = i
    · subst hli; simp [hsi, hlj]
    · simp [hlj, hagree l hli hlj]

theorem IsHSPPair.mem_deltaStrings_right {s s' : BitString n} (h : IsHSPPair s s') :
    s' ∈ deltaStrings (bitOr s s') := by
  rw [bitOr_comm]
  exact h.symm.mem_deltaStrings_left

/-! ### Non-degenerate intended-domain witness -/

/-- For every `n ≥ 2`, there exists a valid HSP pair `(e_0, e_1)`. -/
theorem exists_isHSPPair {n : ℕ} (hn : 2 ≤ n) :
    ∃ s s' : BitString n, IsHSPPair s s' := by
  refine ⟨singleBit ⟨0, by omega⟩, singleBit ⟨1, by omega⟩, ?_⟩
  refine isHSPPair_of_diff_indices (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
    (by simp) (by simp) (by simp) (by simp) (by simp) ?_
  intro l h0 h1
  simp [singleBit, h0, h1]

/-- Concrete `n = 3` counterexample witnessing `|Δ_{s ∨ s'}| = 2 ≠ 1 = |s ∨ s'| - 1`
(standing-hypothesis non-vacuity for the `main.tex:617` formalization note). -/
theorem deltaStrings_counterexample_three :
    let s : BitString 3 := singleBit 0
    let s' : BitString 3 := singleBit 1
    IsHSPPair s s' ∧ (deltaStrings (bitOr s s')).card = 2 ∧
      weight (bitOr s s') - 1 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · refine isHSPPair_of_diff_indices (i := 0) (j := 1) (by decide)
      (by decide) (by decide) (by decide) (by decide) ?_
    intro l h0 h1
    fin_cases l <;> simp_all
  · decide
  · decide

end Papers.arxiv_2211_10667
