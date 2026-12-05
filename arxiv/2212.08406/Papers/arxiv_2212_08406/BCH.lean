module

/- Source paper attribution (adapted work):
   Adapted from: Benjamin Gunby, Xiaoyu He, Bhargav Narayanan, and Sam Spiro,
   "Antichain Codes", arXiv:2212.08406v1 (2022-12-16), https://arxiv.org/abs/2212.08406v1.
   Copyright (c) 2022 the authors, licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.InformationTheory.Hamming
public import TauCeti.InformationTheory.Coding.Basic

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Quotient.Card
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Binary BCH Codes and Lower Bounds for Distance-$(2r+1)$ Codes

This module constructs binary narrow-sense BCH codes of designed minimum distance $2r + 1$ over
$\mathbb{F}_{2^m}$ (`GaloisField 2 m`) for arbitrary length $n \ge 1$ and $r \in \mathbb{N}$,
proving their minimum Hamming distance $\ge 2r + 1$ via Frobenius power-sum identities and
Vandermonde invertibility, together with the cardinality bound $2^n \le (2n)^r |C|$. Converting the
codewords to their coordinate-support subsets yields large distance-$(2r+1)$ set families in
$2^{[n]}$ (`Finset (Finset (Fin n))`) needed for the tightness construction of Gunby, He,
Narayanan, and Spiro (`arXiv:2212.08406`, Section 1).

## Main declarations

* `Papers.«arxiv-2212.08406».bchSyndromeMap`: $\mathbb{F}_2$-linear syndrome evaluation map
  `(Fin n → ZMod 2) →ₗ[ZMod 2] (Fin r → GaloisField 2 m)` at odd powers $1, 3, \dots, 2r - 1$
  of distinct nonzero evaluation points `α : Fin n ↪ (GaloisField 2 m)ˣ`.
* `Papers.«arxiv-2212.08406».bchCode`: the binary BCH linear code
  `LinearMap.ker (bchSyndromeMap α r)` as a `TauCeti.LinearCode (ZMod 2) (Fin n)`.
* `Papers.«arxiv-2212.08406».bchCode_hammingNorm_ge`: every nonzero codeword in `bchCode α r`
  has Hamming weight at least `2 * r + 1`.
* `Papers.«arxiv-2212.08406».two_pow_le_card_bchCode_mul`: cardinality bound
  `2 ^ n ≤ (2 ^ m) ^ r * Nat.card (bchCode α r)` for `m ≠ 0`.
* `Papers.«arxiv-2212.08406».exists_bch_distCode_finset`: for any `n ≥ 1` and `r : ℕ`, existence
  of a family `B : Finset (Finset (Fin n))` whose distinct pairs satisfy
  `2 * r + 1 ≤ #(symmDiff x y)` and `2 ^ n ≤ (2 * n) ^ r * #B`.
* `Papers.«arxiv-2212.08406».bchCode_fin_seven_witness`: concrete non-vacuity witness on `Fin 7`
  (`m = 3`, `r = 1`).

## Source correspondence

* `Temp_Antichains.tex`, Section 1 (`lines 107, 117`):
  existence of binary distance-$(2r+1)$ codes in $2^{[n]}$ of size $\Omega_r(2^n n^{-r})$.
-/

public section

namespace Papers.arxiv_2212_08406

open Finset TauCeti

section BCHConstruction

variable {n m : ℕ}

private lemma zmod_two_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  have hc : c.val < 2 := ZMod.val_lt c
  by_cases hc0 : c.val = 0
  · left; exact (ZMod.val_eq_zero c).mp hc0
  · right
    have hc1 : c.val = 1 := by omega
    calc c = ((c.val : ℕ) : ZMod 2) := (ZMod.natCast_zmod_val c).symm
      _ = ((1 : ℕ) : ZMod 2) := by rw [hc1]
      _ = 1 := Nat.cast_one

/-- The $\mathbb{F}_2$-linear BCH syndrome map evaluating odd powers $1, 3, \dots, 2r - 1$ at
distinct nonzero field elements `α : Fin n ↪ (GaloisField 2 m)ˣ`. -/
noncomputable def bchSyndromeMap (α : Fin n ↪ (GaloisField 2 m)ˣ) (r : ℕ) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin r → GaloisField 2 m) where
  toFun x j := ∑ i : Fin n, x i • ((α i : GaloisField 2 m) ^ (2 * (j : ℕ) + 1))
  map_add' x y := by
    ext j
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    ext j
    simp [mul_smul, Finset.smul_sum]

/-- Explicit evaluation formula for `Papers.«arxiv-2212.08406».bchSyndromeMap`. -/
theorem bchSyndromeMap_apply (α : Fin n ↪ (GaloisField 2 m)ˣ) (r : ℕ) (x : Fin n → ZMod 2)
    (j : Fin r) :
    bchSyndromeMap α r x j = ∑ i : Fin n, x i • ((α i : GaloisField 2 m) ^ (2 * (j : ℕ) + 1)) := by
  rfl

/-- The binary BCH linear code `bchCode α r` defined as the kernel of `bchSyndromeMap α r`. -/
noncomputable def bchCode (α : Fin n ↪ (GaloisField 2 m)ˣ) (r : ℕ) :
    LinearCode (ZMod 2) (Fin n) :=
  LinearMap.ker (bchSyndromeMap α r)

/-- Definitional unfolding of `Papers.«arxiv-2212.08406».bchCode` as a linear map kernel. -/
theorem bchCode_def (α : Fin n ↪ (GaloisField 2 m)ˣ) (r : ℕ) :
    bchCode α r = LinearMap.ker (bchSyndromeMap α r) := by
  rfl

/-- Explicit membership characterization of `Papers.«arxiv-2212.08406».bchCode`. -/
@[simp, grind =]
theorem mem_bchCode {α : Fin n ↪ (GaloisField 2 m)ˣ} {r : ℕ} {x : Fin n → ZMod 2} :
    x ∈ bchCode α r ↔
      ∀ j : Fin r, ∑ i : Fin n, x i • ((α i : GaloisField 2 m) ^ (2 * (j : ℕ) + 1)) = 0 := by
  simp [bchCode, LinearMap.mem_ker, funext_iff, bchSyndromeMap_apply]

private lemma sum_pow_two_char_two {ι K : Type*} [Field K] [CharP K 2] (s : Finset ι)
    (f : ι → K) : ∑ i ∈ s, (f i) ^ 2 = (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char, ih]

private lemma sum_support_pow_eq_zero_of_mem_bchCode {α : Fin n ↪ (GaloisField 2 m)ˣ} {r : ℕ}
    {x : Fin n → ZMod 2} (hx : x ∈ bchCode α r) :
    ∀ k : ℕ, 1 ≤ k → k ≤ 2 * r →
      ∑ i ∈ Finset.univ.filter (fun i ↦ x i ≠ 0), (α i : GaloisField 2 m) ^ k = 0 := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ x i ≠ 0
  have hodd : ∀ j : Fin r, ∑ i ∈ S, (α i : GaloisField 2 m) ^ (2 * (j : ℕ) + 1) = 0 := by
    intro j
    have hj := (mem_bchCode.mp hx) j
    have hsum :
        ∑ i : Fin n, x i • ((α i : GaloisField 2 m) ^ (2 * (j : ℕ) + 1)) =
          ∑ i ∈ S, (α i : GaloisField 2 m) ^ (2 * (j : ℕ) + 1) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases zmod_two_eq_zero_or_one (x i) with h0 | h1
      · simp [h0]
      · simp [h1]
    exact hsum.symm.trans hj
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk1 hk2
    rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩
    · have ht1 : 1 ≤ t := by omega
      have ht_lt : t < 2 * t := by omega
      have ht_le : t ≤ 2 * r := by omega
      have hih := ih t ht_lt ht1 ht_le
      have hpow :
          ∑ i ∈ S, (α i : GaloisField 2 m) ^ (2 * t) =
            ∑ i ∈ S, ((α i : GaloisField 2 m) ^ t) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← pow_mul, mul_comm]
      rw [hpow, sum_pow_two_char_two, hih, zero_pow two_ne_zero]
    · have htr : t < r := by omega
      exact hodd ⟨t, htr⟩

/-- Every nonzero codeword in `Papers.«arxiv-2212.08406».bchCode α r` has Hamming weight at least
`2 * r + 1`. -/
theorem bchCode_hammingNorm_ge {α : Fin n ↪ (GaloisField 2 m)ˣ} {r : ℕ}
    {x : Fin n → ZMod 2} (hx : x ∈ bchCode α r) (hx0 : x ≠ 0) :
    2 * r + 1 ≤ hammingNorm x := by
  classical
  by_contra hlt
  push Not at hlt
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ x i ≠ 0
  have hS_card : #S = hammingNorm x := rfl
  have hS_pos : 0 < #S := by
    rw [hS_card, hammingNorm_pos_iff]
    exact hx0
  have hS_le : #S ≤ 2 * r := by omega
  let e : Fin #S ≃ S := S.equivFin.symm
  let f : Fin #S → GaloisField 2 m := fun j ↦ (α (e j).1 : GaloisField 2 m)
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hval : α (e a).1 = α (e b).1 := Units.ext hab
    exact e.injective (Subtype.ext (α.injective hval))
  have hpow0 : ∀ t : Fin #S, ∑ j : Fin #S, f j * f j ^ (t : ℕ) = 0 := by
    intro t
    have hsum :
        ∑ j : Fin #S, f j * f j ^ (t : ℕ) =
          ∑ i ∈ S, (α i : GaloisField 2 m) ^ ((t : ℕ) + 1) := by
      have h1 :
          ∑ j : Fin #S, f j * f j ^ (t : ℕ) =
            ∑ j : Fin #S, (α (e j).1 : GaloisField 2 m) ^ ((t : ℕ) + 1) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [f, pow_succ']
      rw [h1]
      refine Finset.sum_bij (fun j _ ↦ (e j).1) (fun j _ ↦ (e j).2)
        (fun a _ b _ hab ↦ e.injective (Subtype.ext hab))
        (fun i hi ↦ ⟨e.symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)
    rw [hsum]
    exact sum_support_pow_eq_zero_of_mem_bchCode hx ((t : ℕ) + 1) (Nat.succ_pos _) (by omega)
  have hf0 : f = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf_inj hpow0
  have hj0 : f ⟨0, hS_pos⟩ = 0 := congrFun hf0 ⟨0, hS_pos⟩
  exact (α (e ⟨0, hS_pos⟩).1).ne_zero hj0

/-- Cardinality bound for `Papers.«arxiv-2212.08406».bchCode α r`: whenever `m ≠ 0`,
`2 ^ n ≤ (2 ^ m) ^ r * Nat.card (bchCode α r)`. -/
theorem two_pow_le_card_bchCode_mul (α : Fin n ↪ (GaloisField 2 m)ˣ) (r : ℕ) (hm : m ≠ 0) :
    2 ^ n ≤ (2 ^ m) ^ r * Nat.card (bchCode α r) := by
  classical
  let φ := bchSyndromeMap α r
  have : Finite (GaloisField 2 m) := inferInstance
  have : Fintype (GaloisField 2 m) := Fintype.ofFinite _
  have hcard_K : Fintype.card (GaloisField 2 m) = 2 ^ m := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 m hm]
  have hcard_cod : Fintype.card (Fin r → GaloisField 2 m) = (2 ^ m) ^ r := by
    rw [Fintype.card_fun, Fintype.card_fin, hcard_K]
  have hcard_dom : Nat.card (Fin n → ZMod 2) = 2 ^ n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hquot :
      Nat.card ((Fin n → ZMod 2) ⧸ bchCode α r) * Nat.card (bchCode α r) =
        Nat.card (Fin n → ZMod 2) := by
    rw [mul_comm]
    exact (Submodule.card_eq_card_quotient_mul_card (bchCode α r)).symm
  have hinj : Function.Injective (LinearMap.quotKerEquivRange φ) :=
    (LinearMap.quotKerEquivRange φ).injective
  have hle_range :
      Nat.card ((Fin n → ZMod 2) ⧸ bchCode α r) ≤ Nat.card (LinearMap.range φ) :=
    Nat.card_le_card_of_injective _ hinj
  have hle_cod : Nat.card (LinearMap.range φ) ≤ Nat.card (Fin r → GaloisField 2 m) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hle_pow : Nat.card ((Fin n → ZMod 2) ⧸ bchCode α r) ≤ (2 ^ m) ^ r := by
    refine (hle_range.trans hle_cod).trans_eq ?_
    rw [Nat.card_eq_fintype_card, hcard_cod]
  rw [← hcard_dom, ← hquot]
  exact Nat.mul_le_mul_right _ hle_pow

/-- Existence of a binary distance-`(2 * r + 1)` set family in `Finset (Fin n)` of size at least
`2 ^ n / (2 * n) ^ r` (`2 ^ n ≤ (2 * n) ^ r * #B`), constructed via the binary BCH code over
`GaloisField 2 m`. -/
theorem exists_bch_distCode_finset {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    ∃ B : Finset (Finset (Fin n)),
      ((B : Set (Finset (Fin n))).Pairwise fun x y ↦ 2 * r + 1 ≤ #(symmDiff x y)) ∧
      2 ^ n ≤ (2 * n) ^ r * #B := by
  classical
  let m : ℕ := max 1 (Nat.clog 2 (n + 1))
  have hm_pos : 1 ≤ m := le_max_left _ _
  have hm_ne : m ≠ 0 := by omega
  have hn_lt_pow : n + 1 ≤ 2 ^ m := by
    have h1 : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by norm_num) (n + 1)
    exact h1.trans (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  have hpow_le : 2 ^ m ≤ 2 * n := by
    by_cases hlog : Nat.clog 2 (n + 1) ≤ 1
    · have hm1 : m = 1 := by omega
      rw [hm1, pow_one]
      omega
    · have hm_eq : m = Nat.clog 2 (n + 1) := by omega
      have hclog_pos : 0 < Nat.clog 2 (n + 1) := by omega
      have hprev : 2 ^ (Nat.clog 2 (n + 1) - 1) < n + 1 := by
        by_contra! hle
        have hclog_le := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hle
        omega
      have hle_n : 2 ^ (Nat.clog 2 (n + 1) - 1) ≤ n := by omega
      have hsucc : Nat.clog 2 (n + 1) = (Nat.clog 2 (n + 1) - 1) + 1 := by omega
      rw [hm_eq, hsucc, pow_succ']
      exact Nat.mul_le_mul_left 2 hle_n
  let K := GaloisField 2 m
  have : Fintype K := Fintype.ofFinite K
  have hcard_K : Fintype.card K = 2 ^ m := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 m hm_ne]
  have hcard_units : n ≤ Fintype.card Kˣ := by
    have hu : Fintype.card Kˣ = Fintype.card K - 1 := Fintype.card_units K
    omega
  have hemb : Nonempty (Fin n ↪ Kˣ) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fin] using hcard_units)
  let α : Fin n ↪ Kˣ := Classical.arbitrary (Fin n ↪ Kˣ)
  let C := bchCode α r
  let supp : (Fin n → ZMod 2) → Finset (Fin n) := fun x ↦ Finset.univ.filter fun i ↦ x i ≠ 0
  have hsupp_inj : Function.Injective supp := by
    intro x y hxy
    ext i
    have hi : (i ∈ supp x) ↔ (i ∈ supp y) := by rw [hxy]
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases zmod_two_eq_zero_or_one (x i) with hx0 | hx1 <;>
      rcases zmod_two_eq_zero_or_one (y i) with hy0 | hy1 <;>
      simp_all
  let C_fin : Finset (Fin n → ZMod 2) := Finset.univ.filter fun x ↦ x ∈ C
  let B : Finset (Finset (Fin n)) := C_fin.image supp
  have hcard_C : #C_fin = Nat.card C := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe C_fin]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp [C_fin])
  have hcard_B : #B = Nat.card C := by
    rw [Finset.card_image_of_injective _ hsupp_inj, hcard_C]
  have hpow_B : 2 ^ n ≤ (2 * n) ^ r * #B := by
    rw [hcard_B]
    have h1 := two_pow_le_card_bchCode_mul α r hm_ne
    have h2 : (2 ^ m) ^ r ≤ (2 * n) ^ r := Nat.pow_le_pow_left hpow_le r
    exact h1.trans (Nat.mul_le_mul_right _ h2)
  have hdist : (B : Set (Finset (Fin n))).Pairwise fun X Y ↦ 2 * r + 1 ≤ #(symmDiff X Y) := by
    intro X hX Y hY hXY
    rw [Finset.mem_coe, Finset.mem_image] at hX hY
    obtain ⟨x, hxC, rfl⟩ := hX
    obtain ⟨y, hyC, rfl⟩ := hY
    have hxC' : x ∈ C := (Finset.mem_filter.mp hxC).2
    have hyC' : y ∈ C := (Finset.mem_filter.mp hyC).2
    have hne : x ≠ y := fun h ↦ hXY (congrArg supp h)
    have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hne
    have hsub_mem : x - y ∈ C := C.sub_mem hxC' hyC'
    have hnorm := bchCode_hammingNorm_ge hsub_mem hsub_ne
    have hsymm : symmDiff (supp x) (supp y) = Finset.univ.filter fun i ↦ (x - y) i ≠ 0 := by
      ext i
      simp only [supp, Finset.mem_symmDiff, Finset.mem_filter,
        Finset.mem_univ, true_and, Pi.sub_apply, sub_ne_zero]
      rcases zmod_two_eq_zero_or_one (x i) with hx0 | hx1 <;>
        rcases zmod_two_eq_zero_or_one (y i) with hy0 | hy1 <;>
        simp_all
    rw [hsymm]
    exact hnorm
  exact ⟨B, hdist, hpow_B⟩

/-- Concrete non-vacuity witness on `Fin 7` (`r = 1`): binary distance-`3` BCH code has size at
least `2 ^ 7 / 14 = 9` (in fact `2 ^ (7 - 3) = 16`). -/
theorem bchCode_fin_seven_witness :
    ∃ B : Finset (Finset (Fin 7)),
      ((B : Set (Finset (Fin 7))).Pairwise fun x y ↦ 3 ≤ #(symmDiff x y)) ∧
      2 ^ 7 ≤ 14 * #B := by
  simpa using exists_bch_distCode_finset (n := 7) (by omega) 1

end BCHConstruction

end Papers.arxiv_2212_08406
