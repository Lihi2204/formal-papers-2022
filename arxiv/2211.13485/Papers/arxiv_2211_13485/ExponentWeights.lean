module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Kaleyski, Kjetil Nesheim,
   Pantelimon Stănică, "An infinite family of 0-APN monomials with two parameters",
   arXiv:2211.13485 (v2), https://arxiv.org/abs/2211.13485. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_13485.Equivalence
public import TauCeti.Data.Nat.BitIndices

/-!
# Binary Weight Identities, Multiset Compression, and Gold–Inverse Equivalence

Establishes the binary Hamming weight, modular expansion, multiset power-of-two compression,
cyclotomic half-dimension symmetry, binary complementation, classical APN monomial algebraic
degrees, and Gold–Inverse representations for the two-parameter exponent family
$e(l, k) = \sum_{j=0}^{l-1} 2^{jk}$ modulo $2^n - 1$, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.13485».two_pow_mod_two_pow_sub_one_modEq`,
  `Papers.«arxiv-2211.13485».popcount_sum_two_pow`,
  `Papers.«arxiv-2211.13485».finset_eq_of_sum_two_pow_modEq`,
  `Papers.«arxiv-2211.13485».image_mod_eq_of_sum_two_pow_modEq`: uniqueness of modular sums of
  distinct powers of $2$ modulo $2^n - 1$.
* `Papers.«arxiv-2211.13485».two_multiset_two_pow_sum_modEq_iff`,
  `Papers.«arxiv-2211.13485».three_multiset_two_pow_sum_modEq_iff`,
  `Papers.«arxiv-2211.13485».four_multiset_two_pow_sum_modEq_iff`: exact classification of $2$-,
  $3$-, and $4$-element multisets over `ZMod n` with congruent power-of-two sums modulo $2^n - 1$.
* `Papers.«arxiv-2211.13485».expFamily_self_modEq_zero`,
  `Papers.«arxiv-2211.13485».expFamily_mod_modEq`,
  `Papers.«arxiv-2211.13485».popcount_expFamily_mod_eq`: periodicity and binary weight of
  $e(l, k) \bmod (2^n - 1)$ when $\gcd(k, n) = 1$.
* `Papers.«arxiv-2211.13485».inSameCyclotomicCoset_expFamily_sub`,
  `Papers.«arxiv-2211.13485».isCyclotomicEquivalent_expFamily_even`,
  `Papers.«arxiv-2211.13485».isCyclotomicEquivalent_expFamily_odd`: half-dimension cyclotomic
  symmetry of $e(l, k)$ in even and odd extension degrees.
* `Papers.«arxiv-2211.13485».popcount_expFamily_two_mul_lt`,
  `Papers.«arxiv-2211.13485».popcount_expFamily_half_add`,
  `Papers.«arxiv-2211.13485».popcount_expFamily_add_two_mul`,
  `Papers.«arxiv-2211.13485».expFamily_three_half_add_modEq`: binary weights and
  $3n/2$-periodicity of $e(l, 2t)$ modulo $2^n - 1$ when $\gcd(n, 2t) = 2$.
* `Papers.«arxiv-2211.13485».equivBitIndices_two_pow_sub_one_sub`,
  `Papers.«arxiv-2211.13485».equivBitIndices_neg_zmod_val`: binary ones'-complement decomposition
  of $-a \bmod (2^n - 1)$.
* `Papers.«arxiv-2211.13485».algebraicDegree_goldExp`,
  `Papers.«arxiv-2211.13485».algebraicDegree_kasamiExp`,
  `Papers.«arxiv-2211.13485».algebraicDegree_welchExp`,
  `Papers.«arxiv-2211.13485».algebraicDegree_evenNihoExp`,
  `Papers.«arxiv-2211.13485».algebraicDegree_oddNihoExp`,
  `Papers.«arxiv-2211.13485».algebraicDegree_inverseExp`,
  `Papers.«arxiv-2211.13485».algebraicDegree_dobbertinExp`: binary weights and algebraic degrees
  of the classical APN power functions.
* `Papers.«arxiv-2211.13485».goldExp_eq_expFamily`,
  `Papers.«arxiv-2211.13485».inverseExp_eq_expFamily`,
  `Papers.«arxiv-2211.13485».goldExp_mul_expFamily_eq_one`,
  `Papers.«arxiv-2211.13485».isCyclotomicEquivalent_goldExp_inv`: representations of Gold,
  Inverse, and odd-dimension Gold-inverse exponents in the $e(l, k)$ family.

## Source correspondence

* `main.tex` (`arXiv:2211.13485v2`):
  * Section 2, `\label{tableMonomials}` (`main.tex:288-312`) — Algebraic degrees of Gold, Kasami,
    Welch, Niho, Inverse, and Dobbertin APN monomials.
  * Section 4 (`main.tex:445-450`), `\label{lemUniqueExpansion}` (`main.tex:453-468`),
    `\label{obsCoprime}` (`main.tex:470-475`), `\label{lem2}` / `\label{lemHalfDimension}`
    (`main.tex:481-504`), `\label{lem:gcd2}` (`main.tex:507-583`), `\label{obsBinaryComplement}`
    (`main.tex:587-590`) — Multiset compression, unique modular binary expansion, coprime and
    $\gcd = 2$ weight identities, half-dimension coset symmetry, and binary complementation.
  * Section 4.1 (`main.tex:250, 594-597`) — Gold, Inverse, and Gold-inverse representations.

## Formalization notes

* `\label{obsCoprime}` (`main.tex:472-475`) writes $l < k$ and $\gcd(l, k) = 1$, whereas the
  preceding prose (`main.tex:470`) states the intended hypotheses $l < n$ and $\gcd(k, n) = 1$;
  `obsCoprime_counterexample` witnesses failure of the literal conditions at
  $(n, l, k) = (3, 2, 3)$, and `popcount_expFamily_mod_eq` proves the repaired identity for
  $l < n$ and $\gcd(k, n) = 1$.
* Section 1 (`main.tex:250`) and Section 4.1 (`main.tex:596`) write $e(2r, (n+1)/2)$ for the
  multiplicative inverse $\sum_{i=0}^{(n-1)/2} 2^{2ir}$ of $2^r + 1$ modulo $2^n - 1$ ($n$ odd,
  $\gcd(n, r) = 1$), swapping the length and step parameters of $e(l, k)$;
  `not_isCyclotomicEquivalent_goldExp_swapped_witness` disproves the swapped form at
  $(n, r) = (5, 1)$, and `goldExp_mul_expFamily_eq_one` / `isCyclotomicEquivalent_goldExp_inv`
  prove the repaired identity for $e((n+1)/2, 2r)$.
-/

public section

namespace Papers.arxiv_2211_13485

/-! ### Modular power-of-two sums and unique binary expansion -/

private theorem modEq_sum {ι : Type*} (s : Finset ι) {m : ℕ} {f g : ι → ℕ}
    (h : ∀ i ∈ s, f i ≡ g i [MOD m]) :
    (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [MOD m] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact (ZMod.natCast_eq_natCast_iff (f i) (g i) m).mpr (h i hi)

private theorem two_pow_self_zmod (n : ℕ) : (2 : ZMod (2 ^ n - 1)) ^ n = 1 := by
  have hsub : ((2 ^ n - 1 : ℕ) : ZMod (2 ^ n - 1)) = 0 := ZMod.natCast_self _
  rwa [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
    sub_eq_zero] at hsub

/-- Reducing the exponent modulo $n$ preserves $2^a$ modulo $2^n - 1$. -/
theorem two_pow_mod_two_pow_sub_one_modEq (n a : ℕ) :
    2 ^ a ≡ 2 ^ (a % n) [MOD 2 ^ n - 1] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  conv_lhs => rw [← Nat.div_add_mod a n]
  rw [pow_add, pow_mul, two_pow_self_zmod n, one_pow, one_mul]

private theorem equivBitIndices_sum_two_pow (A : Finset ℕ) :
    Finset.equivBitIndices (∑ i ∈ A, 2 ^ i) = A := by
  rw [Finset.equivBitIndices_apply, Finset.toFinset_bitIndices_sum_two_pow]

/-- The binary Hamming weight of a sum of distinct powers of $2$ over $A$ equals `#A`. -/
theorem popcount_sum_two_pow (A : Finset ℕ) :
    (∑ i ∈ A, 2 ^ i).popcount = A.card := by
  rw [Nat.popcount_def, equivBitIndices_sum_two_pow]

private theorem sum_range_two_pow (n : ℕ) : (∑ i ∈ Finset.range n, 2 ^ i) = 2 ^ n - 1 := by
  apply Finset.equivBitIndices.injective
  rw [equivBitIndices_sum_two_pow, Finset.equivBitIndices_two_pow_sub_one]

/-- Difference of geometric sums $\sum_{j=a}^{b-1} 2^j = 2^b - 2^a$ for $a \le b$. -/
theorem sum_Ico_two_pow {a b : ℕ} (hab : a ≤ b) :
    (∑ j ∈ Finset.Ico a b, 2 ^ j) = 2 ^ b - 2 ^ a := by
  have hsplit := Finset.sum_range_add_sum_Ico (fun j ↦ 2 ^ j) hab
  rw [sum_range_two_pow, sum_range_two_pow] at hsplit
  have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have h2 : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hab
  omega

/-- Any proper subset $A \subsetneq \{0, \dots, n-1\}$ has power-of-two sum strictly below
$2^n - 1$. -/
theorem sum_two_pow_lt_two_pow_sub_one {n : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.range n) (hcard : A.card < n) :
    ∑ i ∈ A, 2 ^ i < 2 ^ n - 1 := by
  have hlt_card : A.card < (Finset.range n).card := by simpa using hcard
  obtain ⟨x, hx_range, hx_not_mem⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
  rw [← sum_range_two_pow n]
  exact Finset.sum_lt_sum_of_subset hsub hx_range hx_not_mem (Nat.two_pow_pos x)
    (fun _ _ _ ↦ Nat.zero_le _)

/-- If $x \equiv \sum_{i \in A} 2^i \pmod{2^n - 1}$ for $A \subseteq \{0, \dots, n-1\}$ with
`#A < n`, then `(x % (2 ^ n - 1)).popcount = A.card`. -/
theorem popcount_mod_eq_card_of_modEq_sum_two_pow {n x : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.range n) (hcA : A.card < n)
    (hcong : x ≡ ∑ i ∈ A, 2 ^ i [MOD 2 ^ n - 1]) :
    (x % (2 ^ n - 1)).popcount = A.card := by
  have hmod : x % (2 ^ n - 1) = (∑ i ∈ A, 2 ^ i) % (2 ^ n - 1) := hcong
  rw [hmod, Nat.mod_eq_of_lt (sum_two_pow_lt_two_pow_sub_one hA hcA), popcount_sum_two_pow]

/-- Two proper subsets $A, B \subseteq \{0, \dots, n-1\}$ (`#A < n`, `#B < n`) with congruent
power-of-two sums modulo $2^n - 1$ are equal. -/
theorem finset_eq_of_sum_two_pow_modEq {n : ℕ} {A B : Finset ℕ}
    (hA : A ⊆ Finset.range n) (hB : B ⊆ Finset.range n)
    (hcA : A.card < n) (hcB : B.card < n)
    (hcong : (∑ i ∈ A, 2 ^ i) ≡ (∑ i ∈ B, 2 ^ i) [MOD 2 ^ n - 1]) :
    A = B := by
  have heq : (∑ i ∈ A, 2 ^ i) = ∑ i ∈ B, 2 ^ i := by
    rw [← Nat.mod_eq_of_lt (sum_two_pow_lt_two_pow_sub_one hA hcA),
      ← Nat.mod_eq_of_lt (sum_two_pow_lt_two_pow_sub_one hB hcB)]
    exact hcong
  rw [← equivBitIndices_sum_two_pow A, ← equivBitIndices_sum_two_pow B, heq]

/-- Uniqueness of modular sums of powers of $2$: if $a_1, \dots, a_M$ are pairwise distinct modulo
$n > 0$ and $b_1, \dots, b_M$ are pairwise distinct modulo $n$, then congruence of
$\sum_i 2^{a_i}$ and $\sum_i 2^{b_i}$ modulo $2^n - 1$ forces equality of their residue sets
modulo $n$. -/
theorem image_mod_eq_of_sum_two_pow_modEq {n M : ℕ} (hn : 0 < n) (a b : Fin M → ℕ)
    (ha : Function.Injective fun i ↦ a i % n)
    (hb : Function.Injective fun i ↦ b i % n)
    (hcong : (∑ i : Fin M, 2 ^ a i) ≡ (∑ i : Fin M, 2 ^ b i) [MOD 2 ^ n - 1]) :
    Finset.univ.image (fun i ↦ a i % n) = Finset.univ.image (fun i ↦ b i % n) := by
  let A := Finset.univ.image (fun i ↦ a i % n)
  let B := Finset.univ.image (fun i ↦ b i % n)
  have hA_sub : A ⊆ Finset.range n := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt (a i) hn)
  have hB_sub : B ⊆ Finset.range n := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt (b i) hn)
  have hcA : A.card = M := by
    rw [Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin]
  have hcB : B.card = M := by
    rw [Finset.card_image_of_injective _ hb, Finset.card_univ, Fintype.card_fin]
  have hM_le : M ≤ n := by simpa [hcA] using Finset.card_le_card hA_sub
  rcases hM_le.eq_or_lt with rfl | hlt
  · exact (Finset.eq_of_subset_of_card_le hA_sub (by simp [hcA])).trans
      (Finset.eq_of_subset_of_card_le hB_sub (by simp [hcB])).symm
  · have hmodA : (∑ i : Fin M, 2 ^ a i) ≡ (∑ x ∈ A, 2 ^ x) [MOD 2 ^ n - 1] := by
      rw [Finset.sum_image fun i _ j _ hij ↦ ha hij]
      exact modEq_sum Finset.univ fun i _ ↦ two_pow_mod_two_pow_sub_one_modEq n (a i)
    have hmodB : (∑ i : Fin M, 2 ^ b i) ≡ (∑ x ∈ B, 2 ^ x) [MOD 2 ^ n - 1] := by
      rw [Finset.sum_image fun i _ j _ hij ↦ hb hij]
      exact modEq_sum Finset.univ fun i _ ↦ two_pow_mod_two_pow_sub_one_modEq n (b i)
    exact finset_eq_of_sum_two_pow_modEq hA_sub hB_sub (hcA.trans_lt hlt) (hcB.trans_lt hlt)
      (hmodA.symm.trans (hcong.trans hmodB))

/-! ### Multiset power-of-two compression over `ZMod n` -/

/-- Binary carry step over `ZMod n`: $2^u + 2^u \equiv 2^{(u + 1) \bmod n} \pmod{2^n - 1}$. -/
theorem two_pow_val_add_self_modEq {n : ℕ} (hn : 0 < n) (u : ZMod n) :
    2 ^ u.val + 2 ^ u.val ≡ 2 ^ (u + 1).val [MOD 2 ^ n - 1] := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have hcast : ((u.val + 1 : ℕ) : ZMod n) = u + 1 := by simp
  have hval : (u + 1).val = (u.val + 1) % n := by rw [← hcast, ZMod.val_natCast]
  rw [← two_mul, ← pow_succ', hval]
  exact two_pow_mod_two_pow_sub_one_modEq n (u.val + 1)

private theorem exists_cons_cons_of_not_nodup {α : Type*} {X : Multiset α}
    (h : ¬ X.Nodup) : ∃ u : α, ∃ X' : Multiset α, X = u ::ₘ u ::ₘ X' := by
  classical
  rw [Multiset.nodup_iff_count_le_one] at h
  push Not at h
  rcases h with ⟨u, hu⟩
  have hu1 : u ∈ X := Multiset.count_pos.mp (by omega)
  have hcons1 : X = u ::ₘ X.erase u := (Multiset.cons_erase hu1).symm
  have hu2_cnt : 1 ≤ (X.erase u).count u := by rw [Multiset.count_erase_self]; omega
  have hu2 : u ∈ X.erase u := Multiset.count_pos.mp hu2_cnt
  exact ⟨u, (X.erase u).erase u, hcons1.trans (congrArg (u ::ₘ ·) (Multiset.cons_erase hu2).symm)⟩

private theorem multiset_card_eq_two {α : Type*} {X : Multiset α} (h : X.card = 2) :
    ∃ a b : α, X = a ::ₘ {b} := by
  obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (h ▸ Nat.two_pos)
  obtain ⟨X', rfl⟩ := Multiset.exists_cons_of_mem ha
  simp only [Multiset.card_cons] at h
  obtain ⟨b, rfl⟩ := Multiset.card_eq_one.mp (Nat.succ_inj.mp h)
  exact ⟨a, b, rfl⟩

private theorem nodup_multiset_sum_eq_finset_sum {n : ℕ} (hn : 0 < n) {X : Multiset (ZMod n)}
    (hnd : X.Nodup) :
    (X.map fun x : ZMod n ↦ 2 ^ x.val).sum = ∑ i ∈ X.toFinset.image ZMod.val, 2 ^ i := by
  let _ : NeZero n := ⟨hn.ne'⟩
  rw [Finset.sum_image (fun _ _ _ _ h ↦ ZMod.val_injective n h)]
  change (X.map fun x : ZMod n ↦ 2 ^ x.val).sum =
    (X.toFinset.val.map fun x : ZMod n ↦ 2 ^ x.val).sum
  rw [Multiset.toFinset_val, hnd.dedup]

private theorem toFinset_image_val_subset_range {n : ℕ} (hn : 0 < n) (X : Multiset (ZMod n)) :
    X.toFinset.image ZMod.val ⊆ Finset.range n := by
  let _ : NeZero n := ⟨hn.ne'⟩
  intro i hi
  rcases Finset.mem_image.mp hi with ⟨x, _, rfl⟩
  exact Finset.mem_range.mpr (ZMod.val_lt x)

private theorem toFinset_image_val_card_of_nodup {n : ℕ} (hn : 0 < n) {X : Multiset (ZMod n)}
    (hnd : X.Nodup) :
    (X.toFinset.image ZMod.val).card = X.card := by
  let _ : NeZero n := ⟨hn.ne'⟩
  rw [Finset.card_image_of_injective _ (ZMod.val_injective n),
    Multiset.toFinset_card_of_nodup hnd]

private theorem popcount_nodup_multiset_sum_mod {n : ℕ} (hn : 0 < n) {X : Multiset (ZMod n)}
    (hnd : X.Nodup) (hcard : X.card < n) :
    ((X.map fun x : ZMod n ↦ 2 ^ x.val).sum % (2 ^ n - 1)).popcount = X.card := by
  have hsub := toFinset_image_val_subset_range hn X
  have hc := toFinset_image_val_card_of_nodup hn hnd
  rw [nodup_multiset_sum_eq_finset_sum hn hnd,
    Nat.mod_eq_of_lt (sum_two_pow_lt_two_pow_sub_one hsub (hc.trans_lt hcard)),
    popcount_sum_two_pow, hc]

private theorem eq_of_nodup_multiset_sum_modEq {n : ℕ} (hn : 0 < n) {X Y : Multiset (ZMod n)}
    (hndX : X.Nodup) (hndY : Y.Nodup) (hcX : X.card < n) (hcY : Y.card < n)
    (hcong : (X.map fun x : ZMod n ↦ 2 ^ x.val).sum ≡
      (Y.map fun y : ZMod n ↦ 2 ^ y.val).sum [MOD 2 ^ n - 1]) :
    X = Y := by
  let _ : NeZero n := ⟨hn.ne'⟩
  rw [nodup_multiset_sum_eq_finset_sum hn hndX, nodup_multiset_sum_eq_finset_sum hn hndY] at hcong
  have himg := finset_eq_of_sum_two_pow_modEq
    (toFinset_image_val_subset_range hn X) (toFinset_image_val_subset_range hn Y)
    ((toFinset_image_val_card_of_nodup hn hndX).trans_lt hcX)
    ((toFinset_image_val_card_of_nodup hn hndY).trans_lt hcY) hcong
  have hfin : X.toFinset = Y.toFinset := Finset.image_injective (ZMod.val_injective n) himg
  have hval : X.toFinset.val = Y.toFinset.val := congrArg Finset.val hfin
  rwa [Multiset.toFinset_val, Multiset.toFinset_val, hndX.dedup, hndY.dedup] at hval

private theorem compress_pair_modEq {n : ℕ} (hn : 0 < n) (u : ZMod n) (X' : Multiset (ZMod n)) :
    ((u ::ₘ u ::ₘ X').map fun x : ZMod n ↦ 2 ^ x.val).sum ≡
      (((u + 1) ::ₘ X').map fun x : ZMod n ↦ 2 ^ x.val).sum [MOD 2 ^ n - 1] := by
  simp only [Multiset.map_cons, Multiset.sum_cons, ← add_assoc]
  exact (two_pow_val_add_self_modEq hn u).add_right _

private theorem popcount_multiset_sum_mod_le {n : ℕ} (hn : 0 < n) :
    ∀ (k : ℕ) (X : Multiset (ZMod n)), X.card = k → k < n →
      ((X.map fun x : ZMod n ↦ 2 ^ x.val).sum % (2 ^ n - 1)).popcount ≤ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro X hcard hk
    by_cases hnd : X.Nodup
    · rw [popcount_nodup_multiset_sum_mod hn hnd (hcard ▸ hk), hcard]
    · obtain ⟨u, X', rfl⟩ := exists_cons_cons_of_not_nodup hnd
      simp only [Multiset.card_cons] at hcard
      have hmod : (((u ::ₘ u ::ₘ X').map fun x : ZMod n ↦ 2 ^ x.val).sum) % (2 ^ n - 1) =
          ((((u + 1) ::ₘ X').map fun x : ZMod n ↦ 2 ^ x.val).sum) % (2 ^ n - 1) :=
        compress_pair_modEq hn u X'
      rw [hmod]
      have hle := ih (X'.card + 1) (by omega) ((u + 1) ::ₘ X') (by simp) (by omega)
      omega

private theorem not_nodup_of_sum_modEq_of_ne {n : ℕ} (hn : 0 < n) {X Y : Multiset (ZMod n)}
    (hcard : X.card = Y.card) (hlt : X.card < n)
    (hcong : (X.map fun x : ZMod n ↦ 2 ^ x.val).sum ≡
      (Y.map fun y : ZMod n ↦ 2 ^ y.val).sum [MOD 2 ^ n - 1])
    (hne : X ≠ Y) :
    ¬ X.Nodup ∧ ¬ Y.Nodup := by
  have hpop_eq : ((X.map fun x : ZMod n ↦ 2 ^ x.val).sum % (2 ^ n - 1)).popcount =
      ((Y.map fun y : ZMod n ↦ 2 ^ y.val).sum % (2 ^ n - 1)).popcount :=
    congrArg Nat.popcount hcong
  have hnot_both : ¬ (X.Nodup ∧ Y.Nodup) := fun ⟨hx, hy⟩ ↦
    hne (eq_of_nodup_multiset_sum_modEq hn hx hy hlt (hcard ▸ hlt) hcong)
  have hlt_of_not : ∀ {Z : Multiset (ZMod n)}, Z.card < n → ¬ Z.Nodup →
      ((Z.map fun x : ZMod n ↦ 2 ^ x.val).sum % (2 ^ n - 1)).popcount < Z.card := by
    intro Z hZ hndZ
    obtain ⟨u, Z', rfl⟩ := exists_cons_cons_of_not_nodup hndZ
    have hmod : (((u ::ₘ u ::ₘ Z').map fun x : ZMod n ↦ 2 ^ x.val).sum) % (2 ^ n - 1) =
        ((((u + 1) ::ₘ Z').map fun x : ZMod n ↦ 2 ^ x.val).sum) % (2 ^ n - 1) :=
      compress_pair_modEq hn u Z'
    rw [hmod]
    simp only [Multiset.card_cons] at hZ ⊢
    have hle :=
      popcount_multiset_sum_mod_le hn (Z'.card + 1) ((u + 1) ::ₘ Z') (by simp) (by omega)
    omega
  refine ⟨fun hndX ↦ ?_, fun hndY ↦ ?_⟩
  · have hpX := popcount_nodup_multiset_sum_mod hn hndX hlt
    have hpY := hlt_of_not (hcard ▸ hlt) (fun hndY ↦ hnot_both ⟨hndX, hndY⟩)
    omega
  · have hpY := popcount_nodup_multiset_sum_mod hn hndY (hcard ▸ hlt)
    have hpX := hlt_of_not hlt (fun hndX ↦ hnot_both ⟨hndX, hndY⟩)
    omega

/-- For $n \ge 3$, two $2$-element multisets over `ZMod n` have congruent power-of-two sums modulo
$2^n - 1$ if and only if they are equal. -/
theorem two_multiset_two_pow_sum_modEq_iff {n : ℕ} (hn : 3 ≤ n)
    (X Y : Multiset (ZMod n)) (hX : X.card = 2) (hY : Y.card = 2) :
    ((X.map fun x ↦ 2 ^ x.val).sum ≡ (Y.map fun y ↦ 2 ^ y.val).sum [MOD 2 ^ n - 1]) ↔ X = Y := by
  refine ⟨fun hcong ↦ ?_, fun h ↦ by rw [h]⟩
  by_contra hne
  have hn0 : 0 < n := by omega
  obtain ⟨hndX, hndY⟩ := not_nodup_of_sum_modEq_of_ne hn0 (hX.trans hY.symm)
    (by omega) hcong hne
  obtain ⟨u, X', rfl⟩ := exists_cons_cons_of_not_nodup hndX
  obtain ⟨v, Y', rfl⟩ := exists_cons_cons_of_not_nodup hndY
  simp only [Multiset.card_cons] at hX hY
  have hX' : X' = 0 := Multiset.card_eq_zero.mp (by omega)
  have hY' : Y' = 0 := Multiset.card_eq_zero.mp (by omega)
  subst hX' hY'
  have h1 : (((u + 1) ::ₘ 0).map fun x : ZMod n ↦ 2 ^ x.val).sum ≡
      (((v + 1) ::ₘ 0).map fun x : ZMod n ↦ 2 ^ x.val).sum [MOD 2 ^ n - 1] :=
    (compress_pair_modEq hn0 u 0).symm.trans (hcong.trans (compress_pair_modEq hn0 v 0))
  have heq1 := eq_of_nodup_multiset_sum_modEq hn0 (Multiset.nodup_singleton _)
    (Multiset.nodup_singleton _) (by simp; omega) (by simp; omega) h1
  exact hne (by rw [add_right_cancel (Multiset.singleton_inj.mp heq1)])

/-- For $n \ge 4$, two $3$-element multisets $X, Y$ over `ZMod n` have congruent power-of-two sums
modulo $2^n - 1$ if and only if $X = Y$ or $X = \{u, u, v + 1\}$ and $Y = \{v, v, u + 1\}$ for
some $u, v \in \mathrm{ZMod}\,n$. -/
theorem three_multiset_two_pow_sum_modEq_iff {n : ℕ} (hn : 4 ≤ n)
    (X Y : Multiset (ZMod n)) (hX : X.card = 3) (hY : Y.card = 3) :
    ((X.map fun x ↦ 2 ^ x.val).sum ≡ (Y.map fun y ↦ 2 ^ y.val).sum [MOD 2 ^ n - 1]) ↔
      X = Y ∨ ∃ u v : ZMod n, X = {u, u, v + 1} ∧ Y = {v, v, u + 1} := by
  have hn0 : 0 < n := by omega
  constructor
  · intro hcong
    by_cases hne : X = Y
    · exact Or.inl hne
    · obtain ⟨hndX, hndY⟩ := not_nodup_of_sum_modEq_of_ne hn0 (hX.trans hY.symm)
        (by omega) hcong hne
      obtain ⟨u, X', rfl⟩ := exists_cons_cons_of_not_nodup hndX
      obtain ⟨v, Y', rfl⟩ := exists_cons_cons_of_not_nodup hndY
      simp only [Multiset.card_cons] at hX hY
      obtain ⟨x₃, rfl⟩ := Multiset.card_eq_one.mp (show X'.card = 1 by omega)
      obtain ⟨y₃, rfl⟩ := Multiset.card_eq_one.mp (show Y'.card = 1 by omega)
      have h2 : (((u + 1) ::ₘ {x₃}).map fun x : ZMod n ↦ 2 ^ x.val).sum ≡
          (((v + 1) ::ₘ {y₃}).map fun x : ZMod n ↦ 2 ^ x.val).sum [MOD 2 ^ n - 1] :=
        (compress_pair_modEq hn0 u {x₃}).symm.trans (hcong.trans (compress_pair_modEq hn0 v {y₃}))
      have heq2 : ((u + 1) ::ₘ {x₃} : Multiset (ZMod n)) = (v + 1) ::ₘ {y₃} :=
        (two_multiset_two_pow_sum_modEq_iff (by omega) _ _ (by simp) (by simp)).mp h2
      have hmem : u + 1 ∈ ((v + 1) ::ₘ {y₃} : Multiset (ZMod n)) := by
        rw [← heq2]; exact Multiset.mem_cons_self (u + 1) {x₃}
      rcases Multiset.mem_cons.mp hmem with huv | huy
      · have huv' : u = v := add_right_cancel huv
        rw [huv] at heq2
        have hxy : x₃ = y₃ := Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp heq2)
        exact Or.inl (by rw [huv', hxy])
      · have huy' : u + 1 = y₃ := Multiset.mem_singleton.mp huy
        subst huy'
        have hswap : ((v + 1) ::ₘ {u + 1} : Multiset (ZMod n)) = (u + 1) ::ₘ {v + 1} :=
          Multiset.cons_swap (v + 1) (u + 1) 0
        rw [hswap] at heq2
        have hxv : x₃ = v + 1 := Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp heq2)
        subst hxv
        exact Or.inr ⟨u, v, rfl, rfl⟩
  · rintro (rfl | ⟨u, v, rfl, rfl⟩)
    · exact Nat.ModEq.rfl
    · calc
        (({u, u, v + 1} : Multiset (ZMod n)).map fun x ↦ 2 ^ x.val).sum
          ≡ (((u + 1) ::ₘ {v + 1}).map fun x : ZMod n ↦ 2 ^ x.val).sum [MOD 2 ^ n - 1] :=
            compress_pair_modEq hn0 u {v + 1}
        _ = (((v + 1) ::ₘ {u + 1}).map fun x : ZMod n ↦ 2 ^ x.val).sum := by
            simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
              Multiset.sum_singleton, add_comm]
        _ ≡ (({v, v, u + 1} : Multiset (ZMod n)).map fun y ↦ 2 ^ y.val).sum [MOD 2 ^ n - 1] :=
            (compress_pair_modEq hn0 v {u + 1}).symm

/-- For $n \ge 5$, two $4$-element multisets $X, Y$ over `ZMod n` have congruent power-of-two sums
modulo $2^n - 1$ if and only if $X = Y$, or $X = \{w, u, u, v + 1\}$ and $Y = \{w, v, v, u + 1\}$,
or $X = \{u, u, u + 1, v + 2\}$ and $Y = \{v, v, v + 1, u + 2\}$ for some elements of `ZMod n`. -/
theorem four_multiset_two_pow_sum_modEq_iff {n : ℕ} (hn : 5 ≤ n)
    (X Y : Multiset (ZMod n)) (hX : X.card = 4) (hY : Y.card = 4) :
    ((X.map fun x ↦ 2 ^ x.val).sum ≡ (Y.map fun y ↦ 2 ^ y.val).sum [MOD 2 ^ n - 1]) ↔
      X = Y ∨
        (∃ w u v : ZMod n, X = {w, u, u, v + 1} ∧ Y = {w, v, v, u + 1}) ∨
        (∃ u v : ZMod n, X = {u, u, u + 1, v + 2} ∧ Y = {v, v, v + 1, u + 2}) := by
  have hn0 : 0 < n := by omega
  constructor
  · intro hcong
    by_cases hcommon : ∃ w ∈ X, w ∈ Y
    · rcases hcommon with ⟨w, hwX, hwY⟩
      have hXc : X = w ::ₘ X.erase w := (Multiset.cons_erase hwX).symm
      have hYc : Y = w ::ₘ Y.erase w := (Multiset.cons_erase hwY).symm
      have hcX' : (X.erase w).card = 3 := by
        have := congrArg Multiset.card hXc; simp only [Multiset.card_cons] at this; omega
      have hcY' : (Y.erase w).card = 3 := by
        have := congrArg Multiset.card hYc; simp only [Multiset.card_cons] at this; omega
      have hcong' : ((X.erase w).map fun x : ZMod n ↦ 2 ^ x.val).sum ≡
          ((Y.erase w).map fun y : ZMod n ↦ 2 ^ y.val).sum [MOD 2 ^ n - 1] := by
        rw [hXc, hYc, Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons,
          Multiset.sum_cons] at hcong
        exact Nat.ModEq.add_left_cancel' (2 ^ w.val) hcong
      rcases (three_multiset_two_pow_sum_modEq_iff (by omega) _ _ hcX' hcY').mp hcong' with
          heq | ⟨u, v, hu, hv⟩
      · exact Or.inl (by rw [hXc, hYc, heq])
      · exact Or.inr (Or.inl ⟨w, u, v, by rw [hXc, hu]; rfl, by rw [hYc, hv]; rfl⟩)
    · push Not at hcommon
      have hne : X ≠ Y := by
        intro hEq
        obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < X.card by omega)
        exact hcommon x hx (hEq ▸ hx)
      obtain ⟨hndX, hndY⟩ := not_nodup_of_sum_modEq_of_ne hn0 (hX.trans hY.symm)
        (by omega) hcong hne
      obtain ⟨u, X', rfl⟩ := exists_cons_cons_of_not_nodup hndX
      obtain ⟨v, Y', rfl⟩ := exists_cons_cons_of_not_nodup hndY
      simp only [Multiset.card_cons] at hX hY
      obtain ⟨x₃, x₄, rfl⟩ := multiset_card_eq_two (show X'.card = 2 by omega)
      obtain ⟨y₃, y₄, rfl⟩ := multiset_card_eq_two (show Y'.card = 2 by omega)
      have hcong3 : (((u + 1) ::ₘ x₃ ::ₘ {x₄}).map fun x : ZMod n ↦ 2 ^ x.val).sum ≡
          (((v + 1) ::ₘ y₃ ::ₘ {y₄}).map fun y : ZMod n ↦ 2 ^ y.val).sum [MOD 2 ^ n - 1] :=
        (compress_pair_modEq hn0 u (x₃ ::ₘ {x₄})).symm.trans
          (hcong.trans (compress_pair_modEq hn0 v (y₃ ::ₘ {y₄})))
      rcases (three_multiset_two_pow_sum_modEq_iff (by omega) _ _ (by simp) (by simp)).mp
          hcong3 with heq3 | ⟨a', b', ha', hb'⟩
      · have hx₃_notY : x₃ ∉ (v ::ₘ v ::ₘ y₃ ::ₘ {y₄} : Multiset (ZMod n)) :=
          hcommon x₃ (by simp)
        have hx₄_notY : x₄ ∉ (v ::ₘ v ::ₘ y₃ ::ₘ {y₄} : Multiset (ZMod n)) :=
          hcommon x₄ (by simp)
        have hx₃_mem : x₃ ∈ ((v + 1) ::ₘ y₃ ::ₘ {y₄} : Multiset (ZMod n)) := by
          rw [← heq3]; simp
        have hx₄_mem : x₄ ∈ ((v + 1) ::ₘ y₃ ::ₘ {y₄} : Multiset (ZMod n)) := by
          rw [← heq3]; simp
        have hx₃_eq : x₃ = v + 1 := by
          simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx₃_mem hx₃_notY
          rcases hx₃_mem with rfl | rfl | rfl
          · rfl
          · exact False.elim (hx₃_notY (Or.inr (Or.inr (Or.inl rfl))))
          · exact False.elim (hx₃_notY (Or.inr (Or.inr (Or.inr rfl))))
        have hx₄_eq : x₄ = v + 1 := by
          simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx₄_mem hx₄_notY
          rcases hx₄_mem with rfl | rfl | rfl
          · rfl
          · exact False.elim (hx₄_notY (Or.inr (Or.inr (Or.inl rfl))))
          · exact False.elim (hx₄_notY (Or.inr (Or.inr (Or.inr rfl))))
        have hy₃_ne : y₃ ≠ v + 1 := fun h ↦ hx₃_notY (by simp [hx₃_eq, h])
        have hy₄_ne : y₄ ≠ v + 1 := fun h ↦ hx₃_notY (by simp [hx₃_eq, h])
        rw [hx₃_eq, hx₄_eq, Multiset.cons_swap (u + 1) (v + 1) {v + 1}] at heq3
        have heq2 := (Multiset.cons_inj_right (v + 1)).mp heq3
        have hv1_mem : v + 1 ∈ (y₃ ::ₘ {y₄} : Multiset (ZMod n)) := by rw [← heq2]; simp
        simp only [Multiset.mem_cons, Multiset.mem_singleton] at hv1_mem
        rcases hv1_mem with h | h
        · exact False.elim (hy₃_ne h.symm)
        · exact False.elim (hy₄_ne h.symm)
      · have ha'_memX : a' = x₃ ∨ a' = x₄ := by
          by_contra hnot
          push Not at hnot
          have ha'_mem : a' ∈ ((u + 1) ::ₘ x₃ ::ₘ {x₄} : Multiset (ZMod n)) := by
            rw [ha']; simp
          simp only [Multiset.mem_cons, Multiset.mem_singleton] at ha'_mem
          have ha'_u : a' = u + 1 := by
            rcases ha'_mem with h | h | h
            · exact h
            · exact False.elim (hnot.1 h)
            · exact False.elim (hnot.2 h)
          rw [← ha'_u, Multiset.insert_eq_cons, Multiset.insert_eq_cons] at ha'
          have ha'2 := (Multiset.cons_inj_right a').mp ha'
          have ha'_mem2 : a' ∈ (x₃ ::ₘ {x₄} : Multiset (ZMod n)) := by rw [ha'2]; simp
          simp only [Multiset.mem_cons, Multiset.mem_singleton] at ha'_mem2
          exact ha'_mem2.elim hnot.1 hnot.2
        have ha'_notY : a' ∉ (v ::ₘ v ::ₘ y₃ ::ₘ {y₄} : Multiset (ZMod n)) := by
          rcases ha'_memX with rfl | rfl <;> exact hcommon a' (by simp)
        have hb'_memY : b' = y₃ ∨ b' = y₄ := by
          by_contra hnot
          push Not at hnot
          have hb'_mem : b' ∈ ((v + 1) ::ₘ y₃ ::ₘ {y₄} : Multiset (ZMod n)) := by
            rw [hb']; simp
          simp only [Multiset.mem_cons, Multiset.mem_singleton] at hb'_mem
          have hb'_v : b' = v + 1 := by
            rcases hb'_mem with h | h | h
            · exact h
            · exact False.elim (hnot.1 h)
            · exact False.elim (hnot.2 h)
          rw [← hb'_v, Multiset.insert_eq_cons, Multiset.insert_eq_cons] at hb'
          have hb'2 := (Multiset.cons_inj_right b').mp hb'
          have hb'_mem2 : b' ∈ (y₃ ::ₘ {y₄} : Multiset (ZMod n)) := by rw [hb'2]; simp
          simp only [Multiset.mem_cons, Multiset.mem_singleton] at hb'_mem2
          exact hb'_mem2.elim hnot.1 hnot.2
        have hu_ne_b' : u ≠ b' := by
          rintro rfl
          rcases hb'_memY with rfl | rfl <;> exact hcommon u (by simp) (by simp)
        have hu1_mem : u + 1 ∈ ({a', a', b' + 1} : Multiset (ZMod n)) := by rw [← ha']; simp
        have hu1_eq : u + 1 = a' := by
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
            Multiset.mem_singleton] at hu1_mem
          rcases hu1_mem with h | h | h
          · exact h
          · exact h
          · exact False.elim (hu_ne_b' (add_right_cancel h))
        have hv_ne_a' : v ≠ a' := fun hva ↦ ha'_notY (by simp [hva])
        have hv1_mem : v + 1 ∈ ({b', b', a' + 1} : Multiset (ZMod n)) := by rw [← hb']; simp
        have hv1_eq : v + 1 = b' := by
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
            Multiset.mem_singleton] at hv1_mem
          rcases hv1_mem with h | h | h
          · exact h
          · exact h
          · exact False.elim (hv_ne_a' (add_right_cancel h))
        subst hu1_eq hv1_eq
        have hv2 : v + 1 + 1 = v + 2 := by rw [add_assoc, one_add_one_eq_two]
        have hu2 : u + 1 + 1 = u + 2 := by rw [add_assoc, one_add_one_eq_two]
        have hx_pair : (x₃ ::ₘ {x₄} : Multiset (ZMod n)) = (u + 1) ::ₘ {v + 2} :=
          (Multiset.cons_inj_right (u + 1)).mp (by simpa [Multiset.insert_eq_cons, hv2] using ha')
        have hy_pair : (y₃ ::ₘ {y₄} : Multiset (ZMod n)) = (v + 1) ::ₘ {u + 2} :=
          (Multiset.cons_inj_right (v + 1)).mp (by simpa [Multiset.insert_eq_cons, hu2] using hb')
        exact Or.inr (Or.inr ⟨u, v, by simp only [Multiset.insert_eq_cons, hx_pair],
          by simp only [Multiset.insert_eq_cons, hy_pair]⟩)
  · rintro (rfl | ⟨w, u, v, rfl, rfl⟩ | ⟨u, v, rfl, rfl⟩)
    · exact Nat.ModEq.rfl
    · simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons]
      refine Nat.ModEq.add_left _ ?_
      exact (three_multiset_two_pow_sum_modEq_iff (by omega)
        {u, u, v + 1} {v, v, u + 1} (by simp) (by simp)).mpr (Or.inr ⟨u, v, rfl, rfl⟩)
    · have hv2 : v + 2 = v + 1 + 1 := by rw [add_assoc, one_add_one_eq_two]
      have hu2 : u + 2 = u + 1 + 1 := by rw [add_assoc, one_add_one_eq_two]
      calc
        (({u, u, u + 1, v + 2} : Multiset (ZMod n)).map fun x ↦ 2 ^ x.val).sum
          ≡ (((u + 1) ::ₘ (u + 1) ::ₘ {v + 2}).map fun x : ZMod n ↦ 2 ^ x.val).sum
              [MOD 2 ^ n - 1] :=
            compress_pair_modEq hn0 u ((u + 1) ::ₘ {v + 2})
        _ ≡ (((u + 1 + 1) ::ₘ {v + 2}).map fun x : ZMod n ↦ 2 ^ x.val).sum [MOD 2 ^ n - 1] :=
            compress_pair_modEq hn0 (u + 1) {v + 2}
        _ = (((v + 1 + 1) ::ₘ {u + 2}).map fun x : ZMod n ↦ 2 ^ x.val).sum := by
            rw [← hu2, ← hv2]
            simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
              Multiset.sum_singleton, add_comm]
        _ ≡ (((v + 1) ::ₘ (v + 1) ::ₘ {u + 2}).map fun x : ZMod n ↦ 2 ^ x.val).sum
            [MOD 2 ^ n - 1] :=
            (compress_pair_modEq hn0 (v + 1) {u + 2}).symm
        _ ≡ (({v, v, v + 1, u + 2} : Multiset (ZMod n)).map fun y ↦ 2 ^ y.val).sum
            [MOD 2 ^ n - 1] :=
            (compress_pair_modEq hn0 v ((v + 1) ::ₘ {u + 2})).symm

/-! ### Periodicity and binary weight of $e(l, k)$ when $\gcd(k, n) = 1$ -/

/-- Additive length decomposition $e(a + b, k) = e(a, k) + 2^{ak} e(b, k)$. -/
theorem expFamily_add_left (a b k : ℕ) :
    expFamily (a + b) k = expFamily a k + 2 ^ (a * k) * expFamily b k := by
  rw [expFamily_def, expFamily_def, expFamily_def, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [add_mul, pow_add]

/-- Reducing the step parameter $k$ modulo $n$ preserves $e(l, k)$ modulo $2^n - 1$. -/
theorem expFamily_step_mod_modEq (n l k : ℕ) :
    expFamily l k ≡ expFamily l (k % n) [MOD 2 ^ n - 1] := by
  rw [expFamily_def, expFamily_def]
  refine modEq_sum (Finset.range l) fun j _ ↦ ?_
  have hmul : (j * (k % n)) % n = (j * k) % n := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  refine (two_pow_mod_two_pow_sub_one_modEq n (j * k)).trans ?_
  rw [← hmul]
  exact (two_pow_mod_two_pow_sub_one_modEq n (j * (k % n))).symm

private theorem injOn_mul_mod_of_coprime {n k l : ℕ} (hn : 0 < n) (hl : l ≤ n)
    (hk : Nat.Coprime k n) :
    Set.InjOn (fun j ↦ (j * k) % n) (Finset.range l) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have hu : IsUnit (k : ZMod n) := (ZMod.isUnit_iff_coprime k n).mpr hk
  intro i hi j hj hij
  have hi_lt : i < n := (Finset.mem_range.mp (Finset.mem_coe.mp hi)).trans_le hl
  have hj_lt : j < n := (Finset.mem_range.mp (Finset.mem_coe.mp hj)).trans_le hl
  have hmod : i * k ≡ j * k [MOD n] := hij
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_mul] at hmod
  have hval := congrArg ZMod.val (hu.mul_right_cancel hmod)
  rwa [ZMod.val_natCast_of_lt hi_lt, ZMod.val_natCast_of_lt hj_lt] at hval

/-- When $0 < n$ and $\gcd(k, n) = 1$, a full period $e(n, k)$ vanishes modulo $2^n - 1$. -/
theorem expFamily_self_modEq_zero {n k : ℕ} (hn : 0 < n) (hk : Nat.Coprime k n) :
    expFamily n k ≡ 0 [MOD 2 ^ n - 1] := by
  let f : ℕ → ℕ := fun j ↦ (j * k) % n
  have hf_inj : Set.InjOn f (Finset.range n) := injOn_mul_mod_of_coprime hn le_rfl hk
  have hf_sub : (Finset.range n).image f ⊆ Finset.range n := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt _ hn)
  have hf_eq : (Finset.range n).image f = Finset.range n :=
    Finset.eq_of_subset_of_card_le hf_sub (by rw [Finset.card_image_of_injOn hf_inj])
  have hsum : expFamily n k ≡ ∑ r ∈ (Finset.range n).image f, 2 ^ r [MOD 2 ^ n - 1] := by
    rw [expFamily_def, Finset.sum_image hf_inj]
    exact modEq_sum (Finset.range n) fun j _ ↦ two_pow_mod_two_pow_sub_one_modEq n (j * k)
  rw [hf_eq, sum_range_two_pow] at hsum
  exact hsum.trans (Nat.mod_self (2 ^ n - 1))

/-- When $0 < n$ and $\gcd(k, n) = 1$, $e(l, k) \equiv e(l \bmod n, k) \pmod{2^n - 1}$. -/
theorem expFamily_mod_modEq {n k : ℕ} (hn : 0 < n) (hk : Nat.Coprime k n) (l : ℕ) :
    expFamily l k ≡ expFamily (l % n) k [MOD 2 ^ n - 1] := by
  suffices ∀ q r : ℕ, expFamily (n * q + r) k ≡ expFamily r k [MOD 2 ^ n - 1] by
    conv_lhs => rw [← Nat.div_add_mod l n]
    exact this (l / n) (l % n)
  intro q r
  induction q with
  | zero => simp; rfl
  | succ q ih =>
    rw [show n * (q + 1) + r = (n * q + r) + n by ring, expFamily_add_left]
    have hzero : 2 ^ ((n * q + r) * k) * expFamily n k ≡ 0 [MOD 2 ^ n - 1] := by
      simpa using (expFamily_self_modEq_zero hn hk).mul_left (2 ^ ((n * q + r) * k))
    have hadd := ih.add hzero
    rwa [add_zero] at hadd

/-- For $l < n$ and $\gcd(k, n) = 1$, the binary Hamming weight of $e(l, k) \bmod (2^n - 1)$
equals $l$. -/
theorem popcount_expFamily_mod_eq {n l k : ℕ} (hl : l < n) (hk : Nat.Coprime k n) :
    (expFamily l k % (2 ^ n - 1)).popcount = l := by
  have hn : 0 < n := by omega
  let f : ℕ → ℕ := fun j ↦ (j * k) % n
  let A := (Finset.range l).image f
  have hf_inj : Set.InjOn f (Finset.range l) := injOn_mul_mod_of_coprime hn hl.le hk
  have hA_sub : A ⊆ Finset.range n := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt _ hn)
  have hA_card : A.card = l := by rw [Finset.card_image_of_injOn hf_inj, Finset.card_range]
  have hcong : expFamily l k ≡ ∑ r ∈ A, 2 ^ r [MOD 2 ^ n - 1] := by
    rw [expFamily_def, Finset.sum_image hf_inj]
    exact modEq_sum (Finset.range l) fun j _ ↦ two_pow_mod_two_pow_sub_one_modEq n (j * k)
  rw [popcount_mod_eq_card_of_modEq_sum_two_pow hA_sub (hA_card.trans_lt hl) hcong, hA_card]

/-- Counterexample showing that $l < k$ and $\gcd(l, k) = 1$ alone do not force
`(expFamily l k % (2 ^ n - 1)).popcount = l` when $\gcd(k, n) \ne 1$: at $(n, l, k) = (3, 2, 3)$,
$e(2, 3) = 9 \equiv 2 \pmod{7}$ has binary Hamming weight $1 \ne 2$. -/
theorem obsCoprime_counterexample :
    2 < 3 ∧ Nat.Coprime 2 3 ∧ (expFamily 2 3 % (2 ^ 3 - 1)).popcount ≠ 2 := by
  refine ⟨by omega, by decide, ?_⟩
  have hexp : expFamily 2 3 = 9 := by rw [expFamily_succ_left 1 3, expFamily_one_left]; omega
  have hmod : 9 % (2 ^ 3 - 1) = 2 ^ 1 := by omega
  rw [hexp, hmod, Nat.popcount_two_pow]
  omega

/-! ### Half-dimension cyclotomic coset symmetry -/

/-- Complementary-step coset symmetry: for $0 < n$ and $k \le n$, $e(l, n - k)$ and $e(l, k)$ lie
in the same $2$-cyclotomic coset modulo $2^n - 1$. -/
theorem inSameCyclotomicCoset_expFamily_sub {n l k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    InSameCyclotomicCoset n (expFamily l (n - k)) (expFamily l k) := by
  rcases l with _ | m
  · rw [expFamily_zero_left, expFamily_zero_left]
    exact InSameCyclotomicCoset.refl hn 0
  · rw [inSameCyclotomicCoset_iff_modEq hn]
    refine ⟨m * k, ?_⟩
    conv_lhs => rw [expFamily_def, Finset.mul_sum]
    conv_rhs => rw [expFamily_def, ← Finset.sum_range_reflect]
    refine modEq_sum (Finset.range (m + 1)) fun j hj ↦ ?_
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← pow_add, show m + 1 - 1 - j = m - j by omega]
    have hlin : m * k + j * (n - k) = (m - j) * k + j * n := by
      zify [hj_le, hk]
      ring
    have hrem : (m * k + j * (n - k)) % n = ((m - j) * k) % n := by
      rw [hlin, Nat.add_mul_mod_self_right]
    refine (two_pow_mod_two_pow_sub_one_modEq n (m * k + j * (n - k))).trans ?_
    rw [hrem]
    exact (two_pow_mod_two_pow_sub_one_modEq n ((m - j) * k)).symm

/-- In even dimension $n = 2m$ ($0 < m$, $k \le m$), $e(l, m - k)$ and $e(l, m + k)$ lie in the
same $2$-cyclotomic coset modulo $2^{2m} - 1$. -/
theorem inSameCyclotomicCoset_expFamily_even {l k m : ℕ} (hm : 0 < m) (hk : k ≤ m) :
    InSameCyclotomicCoset (2 * m) (expFamily l (m - k)) (expFamily l (m + k)) := by
  rw [← show 2 * m - (m + k) = m - k by omega]
  exact inSameCyclotomicCoset_expFamily_sub (by omega) (by omega)

/-- In even dimension $n = 2m$ ($0 < m$, $k \le m$), $e(l, m - k)$ and $e(l, m + k)$ are
cyclotomic equivalent modulo $2^{2m} - 1$. -/
theorem isCyclotomicEquivalent_expFamily_even {l k m : ℕ} (hm : 0 < m) (hk : k ≤ m) :
    IsCyclotomicEquivalent (2 * m) (expFamily l (m - k)) (expFamily l (m + k)) :=
  (inSameCyclotomicCoset_expFamily_even hm hk).isCyclotomicEquivalent

/-- In odd dimension $n = 2m + 1$ ($k \le m + 1$), $e(l, m + 1 - k)$ and $e(l, m + k)$ lie in the
same $2$-cyclotomic coset modulo $2^{2m + 1} - 1$. -/
theorem inSameCyclotomicCoset_expFamily_odd (l : ℕ) {k m : ℕ} (hk : k ≤ m + 1) :
    InSameCyclotomicCoset (2 * m + 1) (expFamily l (m + 1 - k)) (expFamily l (m + k)) := by
  rw [← show 2 * m + 1 - (m + k) = m + 1 - k by omega]
  exact inSameCyclotomicCoset_expFamily_sub (by omega) (by omega)

/-- In odd dimension $n = 2m + 1$ ($k \le m + 1$), $e(l, m + 1 - k)$ and $e(l, m + k)$ are
cyclotomic equivalent modulo $2^{2m + 1} - 1$. -/
theorem isCyclotomicEquivalent_expFamily_odd (l : ℕ) {k m : ℕ} (hk : k ≤ m + 1) :
    IsCyclotomicEquivalent (2 * m + 1) (expFamily l (m + 1 - k)) (expFamily l (m + k)) :=
  (inSameCyclotomicCoset_expFamily_odd l hk).isCyclotomicEquivalent

/-! ### Even-step weight and $3n/2$-periodicity when $\gcd(n, 2t) = 2$ -/

private theorem even_and_coprime_of_gcd_two_mul_eq_two {n t : ℕ}
    (hgcd : Nat.gcd n (2 * t) = 2) :
    n = 2 * (n / 2) ∧ Nat.Coprime (n / 2) t := by
  have hdvd : 2 ∣ n := hgcd ▸ Nat.gcd_dvd_left n (2 * t)
  have hn_eq : n = 2 * (n / 2) := (Nat.mul_div_cancel' hdvd).symm
  have hgcd' : 2 * Nat.gcd (n / 2) t = 2 := by rw [← Nat.gcd_mul_left, ← hn_eq, hgcd]
  exact ⟨hn_eq, Nat.coprime_iff_gcd_eq_one.mpr (by omega)⟩

private theorem sum_even_add_sum_odd_two_pow (h : ℕ) :
    (∑ x ∈ Finset.range h, 2 ^ (2 * x)) + (∑ x ∈ Finset.range h, 2 ^ (2 * x + 1)) =
      ∑ i ∈ Finset.range (2 * h), 2 ^ i := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, show 2 * (h + 1) = (2 * h + 1) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
    omega

private theorem expFamily_half_add_modEq {n t : ℕ} (hgcd : Nat.gcd n (2 * t) = 2) (a : ℕ) :
    expFamily (n / 2 + a) (2 * t) ≡
      expFamily (n / 2) (2 * t) + expFamily a (2 * t) [MOD 2 ^ n - 1] := by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · simp
  · obtain ⟨hn_eq, _⟩ := even_and_coprime_of_gcd_two_mul_eq_two hgcd
    rw [expFamily_add_left]
    have hmul : n / 2 * (2 * t) = t * n := by
      calc
        n / 2 * (2 * t) = t * (2 * (n / 2)) := by ring
        _ = t * n := by rw [← hn_eq]
    have hrem : (n / 2 * (2 * t)) % n = 0 := by rw [hmul, Nat.mul_mod_left]
    have hpow : 2 ^ (n / 2 * (2 * t)) ≡ 1 [MOD 2 ^ n - 1] := by
      simpa [hrem] using two_pow_mod_two_pow_sub_one_modEq n (n / 2 * (2 * t))
    have hprod := hpow.mul_right (expFamily a (2 * t))
    rw [one_mul] at hprod
    exact hprod.add_left (expFamily (n / 2) (2 * t))

private theorem expFamily_le_half_modEq_sum_even {n t m : ℕ} (hn : 0 < n)
    (hgcd : Nat.gcd n (2 * t) = 2) (hm : m ≤ n / 2) :
    expFamily m (2 * t) ≡
      ∑ i ∈ (Finset.range m).image (fun j ↦ 2 * ((j * t) % (n / 2))), 2 ^ i [MOD 2 ^ n - 1] := by
  obtain ⟨hn_eq, hcop⟩ := even_and_coprime_of_gcd_two_mul_eq_two hgcd
  have hh_pos : 0 < n / 2 := by omega
  have hinj_r : Set.InjOn (fun j ↦ (j * t) % (n / 2)) (Finset.range m) :=
    injOn_mul_mod_of_coprime hh_pos hm hcop.symm
  have hinj : Set.InjOn (fun j ↦ 2 * ((j * t) % (n / 2))) (Finset.range m) := by
    intro i hi j hj hij
    exact hinj_r hi hj (Nat.mul_left_cancel Nat.two_pos hij)
  rw [expFamily_def, Finset.sum_image hinj]
  refine modEq_sum (Finset.range m) fun j _ ↦ ?_
  have hmod : (j * (2 * t)) % n = 2 * ((j * t) % (n / 2)) := by
    conv_lhs => rw [hn_eq, show j * (2 * t) = 2 * (j * t) by ring]
    exact Nat.mul_mod_mul_left 2 (j * t) (n / 2)
  rw [← hmod]
  exact two_pow_mod_two_pow_sub_one_modEq n (j * (2 * t))

private theorem expFamily_half_modEq_sum_even_range {n t : ℕ} (hn : 0 < n)
    (hgcd : Nat.gcd n (2 * t) = 2) :
    expFamily (n / 2) (2 * t) ≡ ∑ x ∈ Finset.range (n / 2), 2 ^ (2 * x) [MOD 2 ^ n - 1] := by
  obtain ⟨hn_eq, hcop⟩ := even_and_coprime_of_gcd_two_mul_eq_two hgcd
  have hh_pos : 0 < n / 2 := by omega
  have hinj_r : Set.InjOn (fun j ↦ (j * t) % (n / 2)) (Finset.range (n / 2)) :=
    injOn_mul_mod_of_coprime hh_pos le_rfl hcop.symm
  have hsub_r : (Finset.range (n / 2)).image (fun j ↦ (j * t) % (n / 2)) ⊆
      Finset.range (n / 2) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt _ hh_pos)
  have himg_r : (Finset.range (n / 2)).image (fun j ↦ (j * t) % (n / 2)) =
      Finset.range (n / 2) :=
    Finset.eq_of_subset_of_card_le hsub_r (by rw [Finset.card_image_of_injOn hinj_r])
  have hbase := expFamily_le_half_modEq_sum_even hn hgcd le_rfl
  have himg2 : (Finset.range (n / 2)).image (fun j ↦ 2 * ((j * t) % (n / 2))) =
      (Finset.range (n / 2)).image (fun x ↦ 2 * x) := by
    rw [show (fun j ↦ 2 * ((j * t) % (n / 2))) =
      (fun x ↦ 2 * x) ∘ (fun j ↦ (j * t) % (n / 2)) from rfl, ← Finset.image_image, himg_r]
  rw [himg2, Finset.sum_image (fun x _ y _ hxy ↦ Nat.mul_left_cancel Nat.two_pos hxy)] at hbase
  exact hbase

private theorem expFamily_self_two_mul_modEq_sum_odd {n t : ℕ} (hn : 0 < n)
    (hgcd : Nat.gcd n (2 * t) = 2) :
    expFamily n (2 * t) ≡ ∑ x ∈ Finset.range (n / 2), 2 ^ (2 * x + 1) [MOD 2 ^ n - 1] := by
  obtain ⟨hn_eq, _⟩ := even_and_coprime_of_gcd_two_mul_eq_two hgcd
  have h1 : expFamily n (2 * t) ≡
      expFamily (n / 2) (2 * t) + expFamily (n / 2) (2 * t) [MOD 2 ^ n - 1] := by
    conv_lhs => rw [show n = n / 2 + n / 2 by omega]
    exact expFamily_half_add_modEq hgcd (n / 2)
  have h2 := expFamily_half_modEq_sum_even_range hn hgcd
  have h3 : (∑ x ∈ Finset.range (n / 2), 2 ^ (2 * x)) +
      (∑ x ∈ Finset.range (n / 2), 2 ^ (2 * x)) =
      ∑ x ∈ Finset.range (n / 2), 2 ^ (2 * x + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← two_mul, ← pow_succ']
  rw [← h3]
  exact h1.trans (h2.add h2)

private theorem popcount_expFamily_two_mul_of_le {n t m : ℕ} (hn : 0 < n)
    (hgcd : Nat.gcd n (2 * t) = 2) (hm : m ≤ n / 2) :
    (expFamily m (2 * t) % (2 ^ n - 1)).popcount = m := by
  obtain ⟨hn_eq, hcop⟩ := even_and_coprime_of_gcd_two_mul_eq_two hgcd
  have hh_pos : 0 < n / 2 := by omega
  let A := (Finset.range m).image (fun j ↦ 2 * ((j * t) % (n / 2)))
  have hinj_r : Set.InjOn (fun j ↦ (j * t) % (n / 2)) (Finset.range m) :=
    injOn_mul_mod_of_coprime hh_pos hm hcop.symm
  have hinj : Set.InjOn (fun j ↦ 2 * ((j * t) % (n / 2))) (Finset.range m) :=
    fun i hi j hj hij ↦ hinj_r hi hj (Nat.mul_left_cancel Nat.two_pos hij)
  have hA_sub : A ⊆ Finset.range n := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
    have hr_lt : (j * t) % (n / 2) < n / 2 := Nat.mod_lt _ hh_pos
    exact Finset.mem_range.mpr (by omega)
  have hA_card : A.card = m := by rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hcong := expFamily_le_half_modEq_sum_even hn hgcd hm
  rw [popcount_mod_eq_card_of_modEq_sum_two_pow hA_sub (by omega) hcong, hA_card]

/-- When $0 < n$ and $\gcd(n, 2t) = 2$, $e(n/2, 2t) \bmod (2^n - 1)$ has binary weight $n/2$. -/
theorem popcount_expFamily_half {n t : ℕ} (hn : 0 < n) (hgcd : Nat.gcd n (2 * t) = 2) :
    (expFamily (n / 2) (2 * t) % (2 ^ n - 1)).popcount = n / 2 :=
  popcount_expFamily_two_mul_of_le hn hgcd le_rfl

/-- When $0 < n$ and $\gcd(n, 2t) = 2$, $e(n, 2t) \bmod (2^n - 1)$ has binary weight $n/2$. -/
theorem popcount_expFamily_self_two_mul {n t : ℕ} (hn : 0 < n) (hgcd : Nat.gcd n (2 * t) = 2) :
    (expFamily n (2 * t) % (2 ^ n - 1)).popcount = n / 2 := by
  obtain ⟨hn_eq, _⟩ := even_and_coprime_of_gcd_two_mul_eq_two hgcd
  let A := (Finset.range (n / 2)).image (fun x ↦ 2 * x + 1)
  have hinj : Function.Injective (fun x : ℕ ↦ 2 * x + 1) := fun _ _ h ↦ by dsimp only at h; omega
  have hA_sub : A ⊆ Finset.range n := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨x, hx, rfl⟩
    have hx_lt := Finset.mem_range.mp hx
    exact Finset.mem_range.mpr (by omega)
  have hA_card : A.card = n / 2 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hcong : expFamily n (2 * t) ≡ ∑ i ∈ A, 2 ^ i [MOD 2 ^ n - 1] := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    exact expFamily_self_two_mul_modEq_sum_odd hn hgcd
  rw [popcount_mod_eq_card_of_modEq_sum_two_pow hA_sub (by omega) hcong, hA_card]

/-- When $\gcd(n, 2t) = 2$ and $m < n / 2$, $e(m, 2t) \bmod (2^n - 1)$ has binary weight $m$. -/
theorem popcount_expFamily_two_mul_lt {n t m : ℕ} (hgcd : Nat.gcd n (2 * t) = 2)
    (hm : m < n / 2) :
    (expFamily m (2 * t) % (2 ^ n - 1)).popcount = m :=
  popcount_expFamily_two_mul_of_le (by omega) hgcd hm.le

/-- When $\gcd(n, 2t) = 2$ and $m < n / 2$, $e(n / 2 + m, 2t) \bmod (2^n - 1)$ has binary weight
$n / 2$. -/
theorem popcount_expFamily_half_add {n t m : ℕ} (hgcd : Nat.gcd n (2 * t) = 2)
    (hm : m < n / 2) :
    (expFamily (n / 2 + m) (2 * t) % (2 ^ n - 1)).popcount = n / 2 := by
  obtain ⟨hn_eq, hcop⟩ := even_and_coprime_of_gcd_two_mul_eq_two hgcd
  have hn : 0 < n := by omega
  have hh_pos : 0 < n / 2 := by omega
  have hinj_r : Set.InjOn (fun j ↦ (j * t) % (n / 2)) (Finset.range (n / 2)) :=
    injOn_mul_mod_of_coprime hh_pos le_rfl hcop.symm
  let A₁ := (Finset.range m).image (fun j ↦ 2 * ((j * t) % (n / 2)) + 1)
  let A₂ := (Finset.Ico m (n / 2)).image (fun j ↦ 2 * ((j * t) % (n / 2)))
  have hinj₁ : Set.InjOn (fun j ↦ 2 * ((j * t) % (n / 2)) + 1) (Finset.range m) := by
    intro i hi j hj hij
    have hi' : i ∈ (Finset.range (n / 2) : Set ℕ) :=
      Finset.mem_coe.mpr (Finset.mem_range.mpr
        ((Finset.mem_range.mp (Finset.mem_coe.mp hi)).trans hm))
    have hj' : j ∈ (Finset.range (n / 2) : Set ℕ) :=
      Finset.mem_coe.mpr (Finset.mem_range.mpr
        ((Finset.mem_range.mp (Finset.mem_coe.mp hj)).trans hm))
    exact hinj_r hi' hj' (Nat.mul_left_cancel Nat.two_pos (Nat.add_right_cancel hij))
  have hinj₂ : Set.InjOn (fun j ↦ 2 * ((j * t) % (n / 2))) (Finset.Ico m (n / 2)) := by
    intro i hi j hj hij
    have hi' : i ∈ (Finset.range (n / 2) : Set ℕ) :=
      Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_coe.mp hi)).2)
    have hj' : j ∈ (Finset.range (n / 2) : Set ℕ) :=
      Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_coe.mp hj)).2)
    exact hinj_r hi' hj' (Nat.mul_left_cancel Nat.two_pos hij)
  have hdisj : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨j, _, hj⟩
    omega
  have hsub : A₁ ∪ A₂ ⊆ Finset.range n := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx₁ | hx₂
    · rcases Finset.mem_image.mp hx₁ with ⟨j, _, rfl⟩
      have := Nat.mod_lt (j * t) hh_pos
      exact Finset.mem_range.mpr (by omega)
    · rcases Finset.mem_image.mp hx₂ with ⟨j, _, rfl⟩
      have := Nat.mod_lt (j * t) hh_pos
      exact Finset.mem_range.mpr (by omega)
  have hcard : (A₁ ∪ A₂).card = n / 2 := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj₁,
      Finset.card_image_of_injOn hinj₂, Finset.card_range, Nat.card_Ico]
    omega
  have hsum_eq : (∑ j ∈ Finset.range (n / 2), 2 ^ (2 * ((j * t) % (n / 2)))) +
      (∑ j ∈ Finset.range m, 2 ^ (2 * ((j * t) % (n / 2)))) = ∑ x ∈ A₁ ∪ A₂, 2 ^ x := by
    rw [← Finset.sum_range_add_sum_Ico (fun j ↦ 2 ^ (2 * ((j * t) % (n / 2)))) hm.le,
      Finset.sum_union hdisj, Finset.sum_image hinj₁, Finset.sum_image hinj₂]
    have hdouble : (∑ j ∈ Finset.range m, 2 ^ (2 * ((j * t) % (n / 2)))) +
        (∑ j ∈ Finset.range m, 2 ^ (2 * ((j * t) % (n / 2)))) =
        ∑ j ∈ Finset.range m, 2 ^ (2 * ((j * t) % (n / 2)) + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← two_mul, ← pow_succ']
    rw [← hdouble]
    ring
  have hcong : expFamily (n / 2 + m) (2 * t) ≡ ∑ x ∈ A₁ ∪ A₂, 2 ^ x [MOD 2 ^ n - 1] := by
    have h1 := expFamily_half_add_modEq hgcd m
    have h2 := expFamily_le_half_modEq_sum_even hn hgcd le_rfl
    have h3 := expFamily_le_half_modEq_sum_even hn hgcd hm.le
    have hinj_h : Set.InjOn (fun j ↦ 2 * ((j * t) % (n / 2))) (Finset.range (n / 2)) :=
      fun i hi j hj hij ↦ hinj_r hi hj (Nat.mul_left_cancel Nat.two_pos hij)
    have hinj_m : Set.InjOn (fun j ↦ 2 * ((j * t) % (n / 2))) (Finset.range m) :=
      fun i hi j hj hij ↦
        (injOn_mul_mod_of_coprime hh_pos hm.le hcop.symm) hi hj
          (Nat.mul_left_cancel Nat.two_pos hij)
    rw [Finset.sum_image hinj_h] at h2
    rw [Finset.sum_image hinj_m] at h3
    rw [← hsum_eq]
    exact h1.trans (h2.add h3)
  rw [popcount_mod_eq_card_of_modEq_sum_two_pow hsub (by omega) hcong, hcard]

/-- When $\gcd(n, 2t) = 2$ and $m < n / 2$, $e(n + m, 2t) \bmod (2^n - 1)$ has binary weight
$n / 2 + m$. -/
theorem popcount_expFamily_add_two_mul {n t m : ℕ} (hgcd : Nat.gcd n (2 * t) = 2)
    (hm : m < n / 2) :
    (expFamily (n + m) (2 * t) % (2 ^ n - 1)).popcount = n / 2 + m := by
  obtain ⟨hn_eq, hcop⟩ := even_and_coprime_of_gcd_two_mul_eq_two hgcd
  have hn : 0 < n := by omega
  have hh_pos : 0 < n / 2 := by omega
  let O := (Finset.range (n / 2)).image (fun x ↦ 2 * x + 1)
  let E := (Finset.range m).image (fun j ↦ 2 * ((j * t) % (n / 2)))
  have hinj_O : Function.Injective (fun x : ℕ ↦ 2 * x + 1) :=
    fun _ _ h ↦ by dsimp only at h; omega
  have hinj_E : Set.InjOn (fun j ↦ 2 * ((j * t) % (n / 2))) (Finset.range m) := by
    have hinj_r := injOn_mul_mod_of_coprime hh_pos hm.le hcop.symm
    exact fun i hi j hj hij ↦ hinj_r hi hj (Nat.mul_left_cancel Nat.two_pos hij)
  have hdisj : Disjoint O E := by
    rw [Finset.disjoint_left]
    intro x hxO hxE
    rcases Finset.mem_image.mp hxO with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hxE with ⟨j, _, hj⟩
    omega
  have hsub : O ∪ E ⊆ Finset.range n := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxO | hxE
    · rcases Finset.mem_image.mp hxO with ⟨i, hi, rfl⟩
      have := Finset.mem_range.mp hi
      exact Finset.mem_range.mpr (by omega)
    · rcases Finset.mem_image.mp hxE with ⟨j, _, rfl⟩
      have := Nat.mod_lt (j * t) hh_pos
      exact Finset.mem_range.mpr (by omega)
  have hcard : (O ∪ E).card = n / 2 + m := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj_O,
      Finset.card_image_of_injOn hinj_E, Finset.card_range, Finset.card_range]
  have h2n : expFamily n (2 * t) ≡
      expFamily (n / 2) (2 * t) + expFamily (n / 2) (2 * t) [MOD 2 ^ n - 1] := by
    conv_lhs => rw [show n = n / 2 + n / 2 by omega]
    exact expFamily_half_add_modEq hgcd (n / 2)
  have hsplit_n : expFamily (n + m) (2 * t) ≡
      expFamily n (2 * t) + expFamily m (2 * t) [MOD 2 ^ n - 1] := by
    calc
      expFamily (n + m) (2 * t)
        = expFamily (n / 2 + (n / 2 + m)) (2 * t) := by
          rw [show n + m = n / 2 + (n / 2 + m) by omega]
      _ ≡ expFamily (n / 2) (2 * t) + expFamily (n / 2 + m) (2 * t) [MOD 2 ^ n - 1] :=
          expFamily_half_add_modEq hgcd (n / 2 + m)
      _ ≡ expFamily (n / 2) (2 * t) +
            (expFamily (n / 2) (2 * t) + expFamily m (2 * t)) [MOD 2 ^ n - 1] :=
          (expFamily_half_add_modEq hgcd m).add_left _
      _ = (expFamily (n / 2) (2 * t) + expFamily (n / 2) (2 * t)) +
            expFamily m (2 * t) := by ring
      _ ≡ expFamily n (2 * t) + expFamily m (2 * t) [MOD 2 ^ n - 1] :=
          h2n.symm.add_right _
  have hcong : expFamily (n + m) (2 * t) ≡ ∑ x ∈ O ∪ E, 2 ^ x [MOD 2 ^ n - 1] := by
    rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ hinj_O h)]
    exact hsplit_n.trans ((expFamily_self_two_mul_modEq_sum_odd hn hgcd).add
      (expFamily_le_half_modEq_sum_even hn hgcd hm.le))
  rw [popcount_mod_eq_card_of_modEq_sum_two_pow hsub (by omega) hcong, hcard]

/-- When $\gcd(n, 2t) = 2$, $e(3 \lfloor n/2 \rfloor, 2t)$ vanishes modulo $2^n - 1$. -/
theorem expFamily_three_half_modEq_zero {n t : ℕ} (hgcd : Nat.gcd n (2 * t) = 2) :
    expFamily (3 * (n / 2)) (2 * t) ≡ 0 [MOD 2 ^ n - 1] := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨hn_eq, _⟩ := even_and_coprime_of_gcd_two_mul_eq_two hgcd
    rw [show 3 * (n / 2) = n / 2 + n by omega]
    calc
      expFamily (n / 2 + n) (2 * t)
        ≡ expFamily (n / 2) (2 * t) + expFamily n (2 * t) [MOD 2 ^ n - 1] :=
          expFamily_half_add_modEq hgcd n
      _ ≡ (∑ x ∈ Finset.range (n / 2), 2 ^ (2 * x)) +
            (∑ x ∈ Finset.range (n / 2), 2 ^ (2 * x + 1)) [MOD 2 ^ n - 1] :=
          (expFamily_half_modEq_sum_even_range hn hgcd).add
            (expFamily_self_two_mul_modEq_sum_odd hn hgcd)
      _ = 2 ^ n - 1 := by rw [sum_even_add_sum_odd_two_pow, ← hn_eq, sum_range_two_pow]
      _ ≡ 0 [MOD 2 ^ n - 1] := Nat.mod_self (2 ^ n - 1)

/-- When $\gcd(n, 2t) = 2$, shifting the length parameter by $3 \lfloor n/2 \rfloor$ leaves
$e(\cdot, 2t)$ unchanged modulo $2^n - 1$. -/
theorem expFamily_three_half_add_modEq {n t : ℕ} (hgcd : Nat.gcd n (2 * t) = 2) (m : ℕ) :
    expFamily (3 * (n / 2) + m) (2 * t) ≡ expFamily m (2 * t) [MOD 2 ^ n - 1] := by
  rw [add_comm (3 * (n / 2)) m, expFamily_add_left]
  have hzero : 2 ^ (m * (2 * t)) * expFamily (3 * (n / 2)) (2 * t) ≡ 0 [MOD 2 ^ n - 1] := by
    simpa using (expFamily_three_half_modEq_zero hgcd).mul_left (2 ^ (m * (2 * t)))
  simpa using hzero.add_left (expFamily m (2 * t))

/-- Periodicity of $e(l, 2t)$ modulo $3 \lfloor n/2 \rfloor$ when $\gcd(n, 2t) = 2$. -/
theorem expFamily_two_mul_mod_three_half_modEq {n t : ℕ} (hgcd : Nat.gcd n (2 * t) = 2)
    (l : ℕ) :
    expFamily l (2 * t) ≡ expFamily (l % (3 * (n / 2))) (2 * t) [MOD 2 ^ n - 1] := by
  let P := 3 * (n / 2)
  suffices ∀ q r : ℕ, expFamily (P * q + r) (2 * t) ≡ expFamily r (2 * t) [MOD 2 ^ n - 1] by
    conv_lhs => rw [← Nat.div_add_mod l P]
    exact this (l / P) (l % P)
  intro q r
  induction q with
  | zero => simp; rfl
  | succ q ih =>
    rw [show P * (q + 1) + r = P + (P * q + r) by ring]
    exact (expFamily_three_half_add_modEq hgcd (P * q + r)).trans ih

/-! ### Binary complementation modulo $2^n - 1$ -/

/-- For $a < 2^n$, the `1`-bit index set of $2^n - 1 - a$ is the complement of the `1`-bit index
set of $a$ inside $\{0, \dots, n-1\}$. -/
theorem equivBitIndices_two_pow_sub_one_sub {n a : ℕ} (ha : a < 2 ^ n) :
    Finset.equivBitIndices (2 ^ n - 1 - a) = Finset.range n \ Finset.equivBitIndices a := by
  have hldiff : 2 ^ n - 1 - a = Nat.ldiff (2 ^ n - 1) a := by
    rw [Nat.eq_iff_testBit_eq]
    intro i
    rw [show 2 ^ n - 1 - a = 2 ^ n - (a + 1) by omega, Nat.testBit_two_pow_sub_succ ha,
      Nat.testBit_ldiff, Nat.testBit_two_pow_sub_one]
  rw [hldiff, Finset.equivBitIndices_ldiff, Finset.equivBitIndices_two_pow_sub_one]

/-- For $0 < n$ and a nonzero residue $a \in \mathrm{ZMod}(2^n - 1)$, the binary decomposition of
`(-a).val` is the complement of that of `a.val` inside `Finset.range n`. -/
theorem equivBitIndices_neg_zmod_val {n : ℕ} (hn : 0 < n) {a : ZMod (2 ^ n - 1)} (ha : a ≠ 0) :
    Finset.equivBitIndices (-a).val = Finset.range n \ Finset.equivBitIndices a.val := by
  let _ : NeZero (2 ^ n - 1) := ⟨Nat.sub_ne_zero_of_lt (Nat.one_lt_two_pow hn.ne')⟩
  have halt : a.val < 2 ^ n := (ZMod.val_lt a).trans_le (Nat.sub_le (2 ^ n) 1)
  have hneg : (-a).val = 2 ^ n - 1 - a.val := by simp [ZMod.neg_val, ha]
  rw [hneg, equivBitIndices_two_pow_sub_one_sub halt]

/-- For $0 < n$ and a nonzero residue $a \in \mathrm{ZMod}(2^n - 1)$, the binary Hamming weight of
`(-a).val` equals $n - \mathrm{wt}(a)$. -/
theorem popcount_neg_zmod_val {n : ℕ} (hn : 0 < n) {a : ZMod (2 ^ n - 1)} (ha : a ≠ 0) :
    (-a).val.popcount = n - a.val.popcount := by
  let _ : NeZero (2 ^ n - 1) := ⟨Nat.sub_ne_zero_of_lt (Nat.one_lt_two_pow hn.ne')⟩
  have halt : a.val < 2 ^ n := (ZMod.val_lt a).trans_le (Nat.sub_le (2 ^ n) 1)
  have hneg : (-a).val = 2 ^ n - 1 - a.val := by simp [ZMod.neg_val, ha]
  have hsum := Nat.popcount_two_pow_sub_one_sub halt
  rw [hneg]
  omega

/-! ### Binary weights and algebraic degrees of classical APN monomial families -/

private theorem sum_two_pow_lt_two_pow_of_subset_range {n : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.range n) : ∑ j ∈ A, 2 ^ j < 2 ^ n := by
  have hle : ∑ j ∈ A, 2 ^ j ≤ ∑ j ∈ Finset.range n, 2 ^ j := Finset.sum_le_sum_of_subset hsub
  rw [sum_range_two_pow] at hle
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  omega

/-- For $0 < i$, the Gold exponent $2^i + 1$ has binary Hamming weight $2$. -/
theorem popcount_goldExp {i : ℕ} (hi : 0 < i) : (goldExp i).popcount = 2 := by
  have heq : goldExp i = ∑ j ∈ ({0, i} : Finset ℕ), 2 ^ j := by
    rw [goldExp_def, Finset.sum_pair hi.ne]
    omega
  rw [heq, popcount_sum_two_pow, Finset.card_pair hi.ne]

/-- For $0 < i < n$, the Gold monomial $x \mapsto x^{2^i + 1}$ over $\mathbb{F}_{2^n}$ has
algebraic degree $2$. -/
theorem algebraicDegree_goldExp {n i : ℕ} (hi : 0 < i) (hin : i < n) :
    FiniteField.algebraicDegree (monomialFun n (goldExp i)) = 2 := by
  have hlt : goldExp i < 2 ^ n := by
    have heq : goldExp i = ∑ j ∈ ({0, i} : Finset ℕ), 2 ^ j := by
      rw [goldExp_def, Finset.sum_pair hi.ne]; omega
    rw [heq]
    refine sum_two_pow_lt_two_pow_of_subset_range fun j hj ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  rw [algebraicDegree_monomialFun (by omega) hlt, popcount_goldExp hi]

private theorem kasamiExp_eq_sum_insert_Ico {i : ℕ} (hi : 0 < i) :
    kasamiExp i = ∑ j ∈ insert 0 (Finset.Ico i (2 * i)), 2 ^ j := by
  have h0_not : 0 ∉ Finset.Ico i (2 * i) := by simp [hi.ne']
  rw [kasamiExp_def, Finset.sum_insert h0_not, sum_Ico_two_pow (by omega)]
  omega

/-- The Kasami exponent $2^{2i} - 2^i + 1$ has binary Hamming weight $i + 1$. -/
theorem popcount_kasamiExp (i : ℕ) : (kasamiExp i).popcount = i + 1 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [kasamiExp_def]; simp
  · have h0_not : 0 ∉ Finset.Ico i (2 * i) := by simp [hi.ne']
    rw [kasamiExp_eq_sum_insert_Ico hi, popcount_sum_two_pow,
      Finset.card_insert_of_notMem h0_not, Nat.card_Ico]
    omega

/-- For $2i < n$, the Kasami monomial $x \mapsto x^{2^{2i} - 2^i + 1}$ over $\mathbb{F}_{2^n}$ has
algebraic degree $i + 1$. -/
theorem algebraicDegree_kasamiExp {n i : ℕ} (hin : 2 * i < n) :
    FiniteField.algebraicDegree (monomialFun n (kasamiExp i)) = i + 1 := by
  have hn : 0 < n := by omega
  have hlt : kasamiExp i < 2 ^ n := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [kasamiExp_def]; simpa using Nat.one_lt_two_pow hn.ne'
    · rw [kasamiExp_eq_sum_insert_Ico hi]
      refine sum_two_pow_lt_two_pow_of_subset_range fun j hj ↦ ?_
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact Finset.mem_range.mpr hn
      · have := (Finset.mem_Ico.mp hj').2
        exact Finset.mem_range.mpr (by omega)
  rw [algebraicDegree_monomialFun hn hlt, popcount_kasamiExp]

/-- For $2 \le t$, the Welch exponent $2^t + 3$ has binary Hamming weight $3$. -/
theorem popcount_welchExp {t : ℕ} (ht : 2 ≤ t) : (welchExp t).popcount = 3 := by
  have heq : welchExp t = ∑ j ∈ ({0, 1, t} : Finset ℕ), 2 ^ j := by
    rw [welchExp_def, Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)]
    omega
  rw [heq, popcount_sum_two_pow, Finset.card_insert_of_notMem (by simp; omega),
    Finset.card_pair (by omega)]

/-- For $2 \le t$, the Welch monomial $x \mapsto x^{2^t + 3}$ over $\mathbb{F}_{2^{2t + 1}}$ has
algebraic degree $3$. -/
theorem algebraicDegree_welchExp {t : ℕ} (ht : 2 ≤ t) :
    FiniteField.algebraicDegree (monomialFun (2 * t + 1) (welchExp t)) = 3 := by
  have hlt : welchExp t < 2 ^ (2 * t + 1) := by
    have heq : welchExp t = ∑ j ∈ ({0, 1, t} : Finset ℕ), 2 ^ j := by
      rw [welchExp_def, Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)]
      omega
    rw [heq]
    refine sum_two_pow_lt_two_pow_of_subset_range fun j hj ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  rw [algebraicDegree_monomialFun (by omega) hlt, popcount_welchExp ht]

private theorem evenNihoExp_eq_sum {t : ℕ} (ht : 0 < t) :
    evenNihoExp t = ∑ j ∈ insert t (Finset.range (t / 2)), 2 ^ j := by
  have ht_not : t ∉ Finset.range (t / 2) := by simp only [Finset.mem_range]; omega
  rw [evenNihoExp_def, Finset.sum_insert ht_not, sum_range_two_pow,
    Nat.add_sub_assoc Nat.one_le_two_pow]

/-- The even-parameter Niho exponent $2^t + 2^{\lfloor t/2 \rfloor} - 1$ has binary Hamming weight
$\lfloor (t + 2) / 2 \rfloor$. -/
theorem popcount_evenNihoExp (t : ℕ) : (evenNihoExp t).popcount = (t + 2) / 2 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [evenNihoExp_def]; simp
  · have ht_not : t ∉ Finset.range (t / 2) := by simp only [Finset.mem_range]; omega
    rw [evenNihoExp_eq_sum ht, popcount_sum_two_pow, Finset.card_insert_of_notMem ht_not,
      Finset.card_range]
    omega

/-- The even-parameter Niho monomial $x \mapsto x^{2^t + 2^{\lfloor t/2 \rfloor} - 1}$ over
$\mathbb{F}_{2^{2t + 1}}$ has algebraic degree $\lfloor (t + 2) / 2 \rfloor$. -/
theorem algebraicDegree_evenNihoExp (t : ℕ) :
    FiniteField.algebraicDegree (monomialFun (2 * t + 1) (evenNihoExp t)) = (t + 2) / 2 := by
  have hlt : evenNihoExp t < 2 ^ (2 * t + 1) := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [evenNihoExp_def]; decide
    · rw [evenNihoExp_eq_sum ht]
      refine sum_two_pow_lt_two_pow_of_subset_range fun j hj ↦ ?_
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact Finset.mem_range.mpr (by omega)
      · have := Finset.mem_range.mp hj'
        exact Finset.mem_range.mpr (by omega)
  rw [algebraicDegree_monomialFun (by omega) hlt, popcount_evenNihoExp]

private theorem oddNihoExp_eq_sum {t : ℕ} (ht : 0 < t) :
    oddNihoExp t = ∑ j ∈ insert ((3 * t + 1) / 2) (Finset.range t), 2 ^ j := by
  have hm_not : (3 * t + 1) / 2 ∉ Finset.range t := by simp only [Finset.mem_range]; omega
  rw [oddNihoExp_def, Finset.sum_insert hm_not, sum_range_two_pow,
    add_comm (2 ^ t) (2 ^ ((3 * t + 1) / 2)), Nat.add_sub_assoc Nat.one_le_two_pow]

/-- The odd-parameter Niho exponent $2^t + 2^{\lfloor (3t + 1)/2 \rfloor} - 1$ has binary Hamming
weight $t + 1$. -/
theorem popcount_oddNihoExp (t : ℕ) : (oddNihoExp t).popcount = t + 1 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [oddNihoExp_def]; simp
  · have hm_not : (3 * t + 1) / 2 ∉ Finset.range t := by simp only [Finset.mem_range]; omega
    rw [oddNihoExp_eq_sum ht, popcount_sum_two_pow, Finset.card_insert_of_notMem hm_not,
      Finset.card_range, add_comm]

/-- The odd-parameter Niho monomial $x \mapsto x^{2^t + 2^{\lfloor (3t + 1)/2 \rfloor} - 1}$ over
$\mathbb{F}_{2^{2t + 1}}$ has algebraic degree $t + 1$. -/
theorem algebraicDegree_oddNihoExp (t : ℕ) :
    FiniteField.algebraicDegree (monomialFun (2 * t + 1) (oddNihoExp t)) = t + 1 := by
  have hlt : oddNihoExp t < 2 ^ (2 * t + 1) := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [oddNihoExp_def]; decide
    · rw [oddNihoExp_eq_sum ht]
      refine sum_two_pow_lt_two_pow_of_subset_range fun j hj ↦ ?_
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact Finset.mem_range.mpr (by omega)
      · have := Finset.mem_range.mp hj'
        exact Finset.mem_range.mpr (by omega)
  rw [algebraicDegree_monomialFun (by omega) hlt, popcount_oddNihoExp]

/-- The Inverse exponent $2^{2t} - 1$ has binary Hamming weight $2t$. -/
theorem popcount_inverseExp (t : ℕ) : (inverseExp t).popcount = 2 * t := by
  rw [inverseExp_def, Nat.popcount_two_pow_sub_one]

/-- The Inverse monomial $x \mapsto x^{2^{2t} - 1}$ over $\mathbb{F}_{2^{2t + 1}}$ has algebraic
degree $2t$. -/
theorem algebraicDegree_inverseExp (t : ℕ) :
    FiniteField.algebraicDegree (monomialFun (2 * t + 1) (inverseExp t)) = 2 * t := by
  have hlt : inverseExp t < 2 ^ (2 * t + 1) := by
    rw [inverseExp_def, pow_succ]
    have h1 : 1 ≤ 2 ^ (2 * t) := Nat.one_le_two_pow
    omega
  rw [algebraicDegree_monomialFun (by omega) hlt, popcount_inverseExp]

private theorem dobbertinExp_eq_sum {i : ℕ} (hi : 0 < i) :
    dobbertinExp i =
      ∑ j ∈ insert (4 * i) (insert (3 * i) (insert (2 * i) (Finset.range i))), 2 ^ j := by
  have h2_not : 2 * i ∉ Finset.range i := by simp only [Finset.mem_range]; omega
  have h3_not : 3 * i ∉ insert (2 * i) (Finset.range i) := by
    simp only [Finset.mem_insert, Finset.mem_range]; omega
  have h4_not : 4 * i ∉ insert (3 * i) (insert (2 * i) (Finset.range i)) := by
    simp only [Finset.mem_insert, Finset.mem_range]; omega
  rw [dobbertinExp_def, Finset.sum_insert h4_not, Finset.sum_insert h3_not,
    Finset.sum_insert h2_not, sum_range_two_pow, ← add_assoc, ← add_assoc,
    Nat.add_sub_assoc Nat.one_le_two_pow]

/-- For $0 < i$, the Dobbertin exponent $2^{4i} + 2^{3i} + 2^{2i} + 2^i - 1$ has binary Hamming
weight $i + 3$. -/
theorem popcount_dobbertinExp {i : ℕ} (hi : 0 < i) : (dobbertinExp i).popcount = i + 3 := by
  have h2_not : 2 * i ∉ Finset.range i := by simp only [Finset.mem_range]; omega
  have h3_not : 3 * i ∉ insert (2 * i) (Finset.range i) := by
    simp only [Finset.mem_insert, Finset.mem_range]; omega
  have h4_not : 4 * i ∉ insert (3 * i) (insert (2 * i) (Finset.range i)) := by
    simp only [Finset.mem_insert, Finset.mem_range]; omega
  rw [dobbertinExp_eq_sum hi, popcount_sum_two_pow, Finset.card_insert_of_notMem h4_not,
    Finset.card_insert_of_notMem h3_not, Finset.card_insert_of_notMem h2_not, Finset.card_range]

/-- For $0 < i$, the Dobbertin monomial $x \mapsto x^{2^{4i} + 2^{3i} + 2^{2i} + 2^i - 1}$ over
$\mathbb{F}_{2^{5i}}$ has algebraic degree $i + 3$. -/
theorem algebraicDegree_dobbertinExp {i : ℕ} (hi : 0 < i) :
    FiniteField.algebraicDegree (monomialFun (5 * i) (dobbertinExp i)) = i + 3 := by
  have hlt : dobbertinExp i < 2 ^ (5 * i) := by
    rw [dobbertinExp_eq_sum hi]
    refine sum_two_pow_lt_two_pow_of_subset_range fun j hj ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_range] at hj
    rcases hj with rfl | rfl | rfl | hj' <;> exact Finset.mem_range.mpr (by omega)
  rw [algebraicDegree_monomialFun (by omega) hlt, popcount_dobbertinExp hi]

/-! ### Gold, Inverse, and Gold-inverse representations in $e(l, k)$ -/

/-- For step $k = 1$, $e(l, 1) = 2^l - 1$. -/
@[simp]
theorem expFamily_one_right (l : ℕ) : expFamily l 1 = 2 ^ l - 1 := by
  rw [expFamily_def, ← sum_range_two_pow l]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_one]

/-- Every Gold exponent $2^k + 1$ equals $e(2, k)$. -/
theorem goldExp_eq_expFamily (k : ℕ) : goldExp k = expFamily 2 k := by
  rw [goldExp_def, expFamily_succ_left 1 k, expFamily_one_left, one_mul, add_comm]

/-- Every Inverse exponent $2^{2t} - 1$ ($n = 2t + 1$) equals $e(2t, 1) = e(n - 1, 1)$. -/
theorem inverseExp_eq_expFamily (t : ℕ) : inverseExp t = expFamily (2 * t) 1 := by
  rw [inverseExp_def, expFamily_one_right]

/-- Multiplicative inverse of the Gold exponent modulo $2^n - 1$: for odd $n$ and
$\gcd(n, r) = 1$, $(2^r + 1) \cdot e((n + 1)/2, 2r) \equiv 1 \pmod{2^n - 1}$. -/
theorem goldExp_mul_expFamily_eq_one {n r : ℕ} (hn : Odd n) (hcop : Nat.Coprime n r) :
    (goldExp r : ZMod (2 ^ n - 1)) *
      (expFamily ((n + 1) / 2) (2 * r) : ZMod (2 ^ n - 1)) = 1 := by
  rcases hn with ⟨m, rfl⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · change (_ : ZMod 1) = 1
    exact Subsingleton.elim _ _
  · have hn_pos : 0 < 2 * m + 1 := by omega
    let _ : NeZero (2 ^ (2 * m + 1) - 1) :=
      ⟨Nat.sub_ne_zero_of_lt (Nat.one_lt_two_pow hn_pos.ne')⟩
    have hcop_pow : Nat.Coprime (2 ^ r - 1) (2 ^ (2 * m + 1) - 1) := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.pow_sub_one_gcd_pow_sub_one,
        Nat.coprime_iff_gcd_eq_one.mp hcop.symm, pow_one]
    have hu : IsUnit ((2 ^ r - 1 : ℕ) : ZMod (2 ^ (2 * m + 1) - 1)) :=
      (ZMod.isUnit_iff_coprime (2 ^ r - 1) _).mpr hcop_pow
    rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega]
    have hsq : (2 ^ r - 1) * goldExp r = 2 ^ (2 * r) - 1 := by
      rw [goldExp_def, show 2 ^ (2 * r) = 2 ^ r * 2 ^ r by rw [two_mul, pow_add],
        mul_add, mul_one, Nat.sub_mul, one_mul]
      have hge : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      have hle : 2 ^ r ≤ 2 ^ r * 2 ^ r := Nat.le_mul_of_pos_left _ hge
      omega
    have hprod_nat : (2 ^ r - 1) * goldExp r * expFamily (m + 1) (2 * r) =
        2 ^ ((2 * m + 1) * r + r) - 1 := by
      rw [hsq, two_pow_sub_one_mul_expFamily,
        show (m + 1) * (2 * r) = (2 * m + 1) * r + r by ring]
    apply hu.mul_left_cancel
    have hmod : 2 ^ ((2 * m + 1) * r + r) ≡ 2 ^ r [MOD 2 ^ (2 * m + 1) - 1] := by
      have hrem : ((2 * m + 1) * r + r) % (2 * m + 1) = r % (2 * m + 1) := by
        rw [mul_comm (2 * m + 1) r, add_comm, Nat.add_mul_mod_self_right]
      exact (two_pow_mod_two_pow_sub_one_modEq (2 * m + 1) _).trans
        (hrem ▸ (two_pow_mod_two_pow_sub_one_modEq (2 * m + 1) r).symm)
    have hcast_eq : ((2 ^ ((2 * m + 1) * r + r) : ℕ) : ZMod (2 ^ (2 * m + 1) - 1)) =
        ((2 ^ r : ℕ) : ZMod (2 ^ (2 * m + 1) - 1)) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    rw [mul_one, ← mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul, hprod_nat,
      Nat.cast_sub Nat.one_le_two_pow, Nat.cast_sub Nat.one_le_two_pow, hcast_eq]

/-- For odd $n$ and $\gcd(n, r) = 1$, the Gold exponent $2^r + 1$ is cyclotomic equivalent modulo
$2^n - 1$ to its multiplicative inverse $e((n + 1)/2, 2r)$. -/
theorem isCyclotomicEquivalent_goldExp_inv {n r : ℕ} (hn : Odd n) (hcop : Nat.Coprime n r) :
    IsCyclotomicEquivalent n (goldExp r) (expFamily ((n + 1) / 2) (2 * r)) := by
  have hn_pos : 0 < n := by rcases hn with ⟨m, rfl⟩; omega
  refine (isCyclotomicEquivalent_iff hn_pos).mpr (Or.inr ⟨0, ?_⟩)
  rw [pow_zero]
  exact goldExp_mul_expFamily_eq_one hn hcop

/-- For odd $n$, $e((n - 1)/2 + 1, 1)$ is cyclotomic equivalent modulo $2^n - 1$ to the Gold
exponent $2^{(n + 1)/2} + 1$. -/
theorem isCyclotomicEquivalent_goldExp_half_succ_one {n : ℕ} (hn : Odd n) :
    IsCyclotomicEquivalent n (goldExp ((n + 1) / 2)) (expFamily ((n - 1) / 2 + 1) 1) := by
  rcases hn with ⟨m, rfl⟩
  have hn_pos : 0 < 2 * m + 1 := by omega
  have h1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  have h2 : (2 * m + 1 - 1) / 2 + 1 = m + 1 := by omega
  rw [h1, h2]
  have hcop : Nat.Coprime (2 * m + 1) (m + 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.dvd_one.mp
    have hd1 := Nat.gcd_dvd_left (2 * m + 1) (m + 1)
    have hd2 := Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right (2 * m + 1) (m + 1)) 2
    have hsub := Nat.dvd_sub hd2 hd1
    rwa [show 2 * (m + 1) - (2 * m + 1) = 1 by omega] at hsub
  have hinv := isCyclotomicEquivalent_goldExp_inv ⟨m, rfl⟩ hcop
  rw [h1] at hinv
  have hstep :
      expFamily (m + 1) (2 * (m + 1)) ≡ expFamily (m + 1) 1 [MOD 2 ^ (2 * m + 1) - 1] := by
    have hrem : (2 * (m + 1)) % (2 * m + 1) = 1 % (2 * m + 1) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.add_mod_left]
    refine (expFamily_step_mod_modEq (2 * m + 1) (m + 1) (2 * (m + 1))).trans ?_
    rw [hrem]
    exact (expFamily_step_mod_modEq (2 * m + 1) (m + 1) 1).symm
  have hcoset : InSameCyclotomicCoset (2 * m + 1)
      (expFamily (m + 1) (2 * (m + 1))) (expFamily (m + 1) 1) := by
    rw [inSameCyclotomicCoset_iff_modEq hn_pos]
    exact ⟨0, by simpa using hstep⟩
  exact hinv.trans hn_pos hcoset.isCyclotomicEquivalent

/-- At $n = 5$, $e((5 - 1)/2, 2) = e(2, 2)$ coincides with the Gold exponent $2^2 + 1$. -/
theorem expFamily_five_half_two_eq_goldExp :
    expFamily ((5 - 1) / 2) 2 = goldExp 2 :=
  (goldExp_eq_expFamily 2).symm

/-- Counterexample to the parameter-swapped formula $e(2r, (n + 1)/2)$ for the Gold inverse: at
$(n, r) = (5, 1)$, $n = 5$ is odd and $\gcd(5, 1) = 1$, yet $2^1 + 1 = 3$ is not cyclotomic
equivalent modulo $2^5 - 1 = 31$ to $e(2, 3) = 9$. -/
theorem not_isCyclotomicEquivalent_goldExp_swapped_witness :
    Odd 5 ∧ Nat.Coprime 5 1 ∧
      ¬ IsCyclotomicEquivalent 5 (goldExp 1) (expFamily (2 * 1) ((5 + 1) / 2)) := by
  refine ⟨⟨2, rfl⟩, Nat.coprime_one_right 5, ?_⟩
  rw [isCyclotomicEquivalent_iff (by omega), goldExp_def, show (5 + 1) / 2 = 3 by omega,
    show 2 * 1 = 2 by omega, expFamily_succ_left 1 3, expFamily_one_left]
  have hpow5 : ∀ a : ℕ, (2 : ZMod (2 ^ 5 - 1)) ^ a = (2 : ZMod (2 ^ 5 - 1)) ^ (a % 5) := by
    intro a
    conv_lhs => rw [← Nat.div_add_mod a 5]
    rw [pow_add, pow_mul, two_pow_self_zmod 5, one_pow, one_mul]
  rintro (⟨a, ha⟩ | ⟨a, ha⟩)
  · obtain ⟨i, hi⟩ : ∃ i : Fin 5, a % 5 = i.val := ⟨⟨a % 5, Nat.mod_lt a (by omega)⟩, rfl⟩
    rw [hpow5 a, hi] at ha
    change (2 : ZMod 31) ^ i.val * (3 : ZMod 31) = (9 : ZMod 31) at ha
    revert ha
    fin_cases i <;> decide
  · obtain ⟨i, hi⟩ : ∃ i : Fin 5, a % 5 = i.val := ⟨⟨a % 5, Nat.mod_lt a (by omega)⟩, rfl⟩
    rw [hpow5 a, hi] at ha
    change (3 : ZMod 31) * (9 : ZMod 31) = (2 : ZMod 31) ^ i.val at ha
    revert ha
    fin_cases i <;> decide

end Papers.arxiv_2211_13485

end
