module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Roman'kov, "Multi-recipient and
   threshold encryption based on hidden multipliers", arXiv:2210.06889 (v1),
   https://arxiv.org/abs/2210.06889, DOI: https://doi.org/10.46298/jgcc.2023.14.2.10150.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `(m, s)`-Threshold Encryption Based on Hidden Multipliers

This module formalizes Section 4 (, titled `"($m, n$)-threshold encryption
scheme"`) of Vitaly Roman'kov, *Multi-recipient and threshold encryption based on hidden
multipliers* (`arXiv:2210.06889v1`), proving all results under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `thresholdUniverse`, `thresholdShare`: explicit combinatorial model for Lemma 4.1, indexing
  threshold parameters by subsets `V ⊆ Fin s` of cardinality `< k`,
  and assigning to user `j : Fin s` the subcollection of subsets `V` with `j ∉ V`.
- `card_thresholdUniverse`, `card_thresholdUniverse_top`: exact cardinalities
  `l_k = ∑ r < k, s.choose r` and `l_s = 2 ^ s - 1`.
- `thresholdShare_subset_universe`, `thresholdUniverse_mono`, `thresholdShare_mono`,
  `thresholdUniverse_strictMono`, `thresholdShare_strictMono`: tower inclusions across
  thresholds `k₁ ≤ k₂` and strict inclusions for `k₁ < k₂ ≤ s`.
- `biUnion_thresholdShare_eq_of_le`, `biUnion_thresholdShare_ssubset_of_lt`,
  `biUnion_thresholdShare_eq_iff`, `exists_threshold_family`: exact threshold covering property
  characterizing when a coalition `C` recovers the full parameter universe `thresholdUniverse s k`.
- `thresholdRawKey`, `thresholdKey`, `thresholdEncrypt`, `thresholdDecrypt`: the `(m, s)`-threshold
  hidden-multiplier encryption scheme over an arbitrary commutative platform group `K`.
- `exists_thresholdKey_inv_coprime`, `thresholdDecrypt_of_le`, `thresholdDecrypt_ne_of_lt`,
  `thresholdDecrypt_unconstrained_inv_counterexample`: CRT existence of coprime modular inverses,
  authorized coalition decryption for `m ≤ C.card`, unauthorized non-recovery for `C.card < m`,
  and a counterexample on `(ZMod 1021)ˣ` when `tBarInv` is not chosen coprime to missing `t_α`.
- `orderOf_inv_mul_true`, `orderOf_inv_mul_false`, `not_exists_prime_dvd_orderOf_true`,
  `exists_prime_dvd_orderOf_false`, `exists_prime_dvd_orderOf_false_iff`,
  `exists_prime_dvd_orderOf_false_of_prime_pow`, `semantic_secrecy_composite_counterexample`:
  element-order distinguishing attack linking semantic secrecy to the intractability of computing
  element orders, together with a composite-order counterexample on `(ZMod 43)ˣ`.
- `instantiation211_*`: concrete intended-domain instantiation on `(ZMod 211)ˣ` (`s = 2`, `m = 2`,
  `d = 7`, `t_∅ = 2`, `t_{0} = 3`, `t_{1} = 5`).

## Source correspondence

- **Lemma 4.1**: `thresholdUniverse`, `thresholdShare`, `card_thresholdUniverse`,
  `card_thresholdUniverse_top`, `thresholdShare_subset_universe`, `thresholdUniverse_mono`,
  `thresholdShare_mono`, `thresholdUniverse_strictMono`, `thresholdShare_strictMono`,
  `biUnion_thresholdShare_eq_of_le`, `biUnion_thresholdShare_ssubset_of_lt`,
  `biUnion_thresholdShare_eq_iff`, and `exists_threshold_family`.
- **`(m, s)`-threshold encryption scheme**: `thresholdRawKey`, `thresholdKey`, `thresholdEncrypt`,
  `thresholdDecrypt`, `exists_thresholdKey_inv_coprime`, `thresholdDecrypt_of_le`,
  `thresholdDecrypt_ne_of_lt`, and `thresholdDecrypt_unconstrained_inv_counterexample`.
- **Properties and security**: `orderOf_inv_mul_true`, `orderOf_inv_mul_false`,
  `not_exists_prime_dvd_orderOf_true`, `exists_prime_dvd_orderOf_false`,
  `exists_prime_dvd_orderOf_false_iff`, `exists_prime_dvd_orderOf_false_of_prime_pow`, and
  `semantic_secrecy_composite_counterexample`.

## Formalization Notes

- **Parameter-letter typos in Section 4**: The paper oscillates between `s`, `n`, and `b` for the
  number of participants (`($m, n$)-threshold encryption scheme`, `|T(n)| = 2^s - 1`,
  `b = 2^s - 1`, `j ∈ ℕ_n`, `($m, b$) threshold encryption scheme`, `($k, b$) secret sharing
  scheme`), between `m` and `k` for the active threshold (`i ≤ l_m`, `z ≥ m`, `i ≤ l_k`), writes
  `t = \prod_{i=1}^r t_i` instead of `b`, writes `S_j` instead of `A_j`, and writes
  `\bar{t}_j = \prod_{i \in T(j)} t_i` in place of the user share set `T_j(s)` (`thresholdShare
  s s j`). Also Section 4 opens with `"version 2 ... described in Section \ref{sec:4}"` due to a
  duplicate  on Sections 3 and 4.
- **Coprimality of modular inverse representatives**: Without choosing `\bar{t}_j^{-}` coprime to
  the missing parameters `t_α`, an unauthorized coalition can accidentally annihilate a missing
  multiplier, as witnessed on `(ZMod 1021)ˣ` by
  `thresholdDecrypt_unconstrained_inv_counterexample` (`s = 2`, `m = 2`, `d = 17`, `\bar{t}_0 = 10`,
  `\bar{t}_0^{-} = 12`). By the Chinese Remainder Theorem (`exists_thresholdKey_inv_coprime`),
  a representative satisfying both `\tilde{t}_j ≡ 1 [MOD d]` and coprimality to all `t_α` always
  exists under the paper's setup.
- **Shared prime divisor condition in semantic secrecy**: In the Properties and security
  discussion, the paper writes `e_i = \exp(m_i)` and `e_i' = \exp(c^{-1} m_i)` (denoting element
  order `orderOf`) and states that for the candidate `m_2 ≠ m_1`, `e_2'` shares a prime divisor
  with `e_2`. Because `orderOf (c⁻¹ * m₂) = orderOf t * orderOf (m₁⁻¹ * m₂)`, a common prime
  divisor exists precisely when `1 < Nat.gcd (orderOf m₂) (orderOf (m₁⁻¹ * m₂))`
  (`exists_prime_dvd_orderOf_false_iff`), which holds unconditionally for prime-power message
  subgroups (`exists_prime_dvd_orderOf_false_of_prime_pow`), but fails for composite `d = 6` on
  `(ZMod 43)ˣ` (`semantic_secrecy_composite_counterexample`).
-/

public section

namespace Papers.arxiv_2210_06889

/-! ### Lemma 4.1: Combinatorial threshold sets -/

/-- The parameter universe `T(k)` of Lemma 4.1, realized explicitly as all
subsets of `Fin s` of cardinality strictly less than `k`. -/
@[expose] def thresholdUniverse (s k : ℕ) : Finset (Finset (Fin s)) :=
  (Finset.univ : Finset (Finset (Fin s))).filter (fun V ↦ V.card < k)

theorem thresholdUniverse_def (s k : ℕ) :
    thresholdUniverse s k =
      (Finset.univ : Finset (Finset (Fin s))).filter (fun V ↦ V.card < k) :=
  rfl

@[simp]
theorem mem_thresholdUniverse {s k : ℕ} {V : Finset (Fin s)} :
    V ∈ thresholdUniverse s k ↔ V.card < k := by
  simp [thresholdUniverse]

/-- The share collection `T_j(k)` assigned to user `j : Fin s` at threshold `k`, consisting of
all subsets `V ∈ thresholdUniverse s k` not containing `j`. -/
@[expose] def thresholdShare (s k : ℕ) (j : Fin s) : Finset (Finset (Fin s)) :=
  (thresholdUniverse s k).filter (fun V ↦ j ∉ V)

theorem thresholdShare_def (s k : ℕ) (j : Fin s) :
    thresholdShare s k j = (thresholdUniverse s k).filter (fun V ↦ j ∉ V) :=
  rfl

@[simp]
theorem mem_thresholdShare {s k : ℕ} {j : Fin s} {V : Finset (Fin s)} :
    V ∈ thresholdShare s k j ↔ V.card < k ∧ j ∉ V := by
  simp [thresholdShare]

private theorem thresholdUniverse_eq_biUnion_powersetCard (s k : ℕ) :
    thresholdUniverse s k =
      (Finset.range k).biUnion (fun r ↦ (Finset.univ : Finset (Fin s)).powersetCard r) := by
  ext V
  simp only [mem_thresholdUniverse, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_powersetCard, Finset.subset_univ, true_and]
  exact ⟨fun h ↦ ⟨V.card, h, rfl⟩, fun ⟨r, hr, hcard⟩ ↦ hcard ▸ hr⟩

/-- Cardinality of `T(k)`: `|T(k)| = ∑ r < k, s.choose r` (`l_k` in Lemma 4.1). -/
theorem card_thresholdUniverse (s k : ℕ) :
    (thresholdUniverse s k).card = ∑ r ∈ Finset.range k, s.choose r := by
  rw [thresholdUniverse_eq_biUnion_powersetCard, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr fun V hV₁ hV₂ ↦ hne ?_
    rw [Finset.mem_powersetCard] at hV₁ hV₂
    exact hV₁.2.symm.trans hV₂.2

/-- At the maximum threshold `k = s`, `|T(s)| = 2 ^ s - 1`. -/
theorem card_thresholdUniverse_top (s : ℕ) :
    (thresholdUniverse s s).card = 2 ^ s - 1 := by
  rw [card_thresholdUniverse]
  have hsum := Nat.sum_range_choose s
  rw [Finset.sum_range_succ, Nat.choose_self] at hsum
  omega

/-- Each participant's share set `T_j(k)` is a subset of `T(k)`. -/
theorem thresholdShare_subset_universe (s k : ℕ) (j : Fin s) :
    thresholdShare s k j ⊆ thresholdUniverse s k :=
  Finset.filter_subset _ _

/-- Monotonicity of `T(k)` in the threshold parameter: `T(k₁) ⊆ T(k₂)` for `k₁ ≤ k₂`. -/
theorem thresholdUniverse_mono {s k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    thresholdUniverse s k₁ ⊆ thresholdUniverse s k₂ := by
  intro V hV
  rw [mem_thresholdUniverse] at hV ⊢
  exact lt_of_lt_of_le hV hk

/-- Monotonicity of each participant's share set `T_j(k)` in `k`: `T_j(k₁) ⊆ T_j(k₂)` for
`k₁ ≤ k₂`. -/
theorem thresholdShare_mono {s k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (j : Fin s) :
    thresholdShare s k₁ j ⊆ thresholdShare s k₂ j := by
  intro V hV
  rw [mem_thresholdShare] at hV ⊢
  exact ⟨lt_of_lt_of_le hV.1 hk, hV.2⟩

/-- Strict monotonicity of `T(k)` for `k₁ < k₂ ≤ s` (Section 4, line 339):
`T(k₁) ⊂ T(k₂)`. -/
theorem thresholdUniverse_strictMono {s k₁ k₂ : ℕ} (hk : k₁ < k₂) (hks : k₂ ≤ s) :
    thresholdUniverse s k₁ ⊂ thresholdUniverse s k₂ := by
  rw [Finset.ssubset_iff_of_subset (thresholdUniverse_mono hk.le)]
  have hle : k₁ ≤ (Finset.univ : Finset (Fin s)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  rcases Finset.exists_subset_card_eq hle with ⟨V, _, hVcard⟩
  refine ⟨V, mem_thresholdUniverse.mpr (by omega), ?_⟩
  rw [mem_thresholdUniverse]
  omega

/-- Strict monotonicity of each user share set `T_j(k)` for `k₁ < k₂ ≤ s` (Section 4,
line 339): `T_j(k₁) ⊂ T_j(k₂)`. -/
theorem thresholdShare_strictMono {s k₁ k₂ : ℕ} (hk : k₁ < k₂) (hks : k₂ ≤ s) (j : Fin s) :
    thresholdShare s k₁ j ⊂ thresholdShare s k₂ j := by
  rw [Finset.ssubset_iff_of_subset (thresholdShare_mono hk.le j)]
  have hle : k₁ ≤ ((Finset.univ : Finset (Fin s)).erase j).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    omega
  rcases Finset.exists_subset_card_eq hle with ⟨V, hVsub, hVcard⟩
  have hjV : j ∉ V := fun hj ↦ (Finset.mem_erase.mp (hVsub hj)).1 rfl
  refine ⟨V, mem_thresholdShare.mpr ⟨by omega, hjV⟩, ?_⟩
  rw [mem_thresholdShare]
  omega

/-- Any coalition `C` of size at least `k` covers the entire universe `T(k)`. -/
theorem biUnion_thresholdShare_eq_of_le {s k : ℕ} {C : Finset (Fin s)}
    (hC : k ≤ C.card) :
    C.biUnion (thresholdShare s k) = thresholdUniverse s k := by
  refine Finset.Subset.antisymm ?_ ?_
  · intro V hV
    rcases Finset.mem_biUnion.mp hV with ⟨j, _, hjV⟩
    exact thresholdShare_subset_universe s k j hjV
  · intro V hV
    rw [mem_thresholdUniverse] at hV
    have hnotSub : ¬ C ⊆ V := fun hsub ↦
      Nat.not_lt.mpr (Finset.card_le_card hsub) (lt_of_lt_of_le hV hC)
    rcases Finset.not_subset.mp hnotSub with ⟨j, hjC, hjV⟩
    exact Finset.mem_biUnion.mpr ⟨j, hjC, mem_thresholdShare.mpr ⟨hV, hjV⟩⟩

/-- Any coalition `C` of size strictly less than `k` fails to cover `T(k)`, since
`C ∈ T(k)` is omitted by every member of `C`. -/
theorem biUnion_thresholdShare_ssubset_of_lt {s k : ℕ} {C : Finset (Fin s)}
    (hC : C.card < k) :
    C.biUnion (thresholdShare s k) ⊂ thresholdUniverse s k := by
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro V hV
    rcases Finset.mem_biUnion.mp hV with ⟨j, _, hjV⟩
    exact thresholdShare_subset_universe s k j hjV
  · intro heq
    have hmem : C ∈ C.biUnion (thresholdShare s k) := by
      rw [heq, mem_thresholdUniverse]
      exact hC
    rcases Finset.mem_biUnion.mp hmem with ⟨j, hjC, hj⟩
    exact (mem_thresholdShare.mp hj).2 hjC

/-- Characterization of authorized coalitions: `⋃ j ∈ C, T_j(k) = T(k)` if and only if
`k ≤ C.card`. -/
theorem biUnion_thresholdShare_eq_iff {s k : ℕ} (C : Finset (Fin s)) :
    C.biUnion (thresholdShare s k) = thresholdUniverse s k ↔ k ≤ C.card := by
  refine ⟨fun heq ↦ ?_, biUnion_thresholdShare_eq_of_le⟩
  by_contra hlt
  push Not at hlt
  exact (biUnion_thresholdShare_ssubset_of_lt hlt).ne heq

/-- Lemma 4.1: for any `s` and `1 ≤ k ≤ s`, there exist a nonempty set `T` of
size `∑ r < k, s.choose r` and subsets `T_share j ⊆ T` (`j : Fin s`) such that any `k` or more
subsets have union `T`, fewer than `k` subsets have union strictly smaller than `T`, and both
regimes are inhabited. -/
theorem exists_threshold_family (s k : ℕ) (hk : 1 ≤ k) (hks : k ≤ s) :
    ∃ (T : Finset (Finset (Fin s))) (T_share : Fin s → Finset (Finset (Fin s))),
      T.Nonempty ∧
      T.card = ∑ r ∈ Finset.range k, s.choose r ∧
      (∀ j, T_share j ⊆ T) ∧
      (∀ C : Finset (Fin s), k ≤ C.card → C.biUnion T_share = T) ∧
      (∀ C : Finset (Fin s), C.card < k → C.biUnion T_share ⊂ T) ∧
      (∃ C : Finset (Fin s), C.card = k ∧ C.biUnion T_share = T) ∧
      (∃ C : Finset (Fin s), C.card < k ∧ C.biUnion T_share ⊂ T) := by
  have hle : k ≤ (Finset.univ : Finset (Fin s)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hks
  rcases Finset.exists_subset_card_eq hle with ⟨C, _, hCcard⟩
  have hk0 : (∅ : Finset (Fin s)).card < k := by simp; omega
  exact ⟨thresholdUniverse s k, thresholdShare s k,
    ⟨∅, mem_thresholdUniverse.mpr hk0⟩,
    card_thresholdUniverse s k,
    thresholdShare_subset_universe s k,
    fun _ hC ↦ biUnion_thresholdShare_eq_of_le hC,
    fun _ hC ↦ biUnion_thresholdShare_ssubset_of_lt hC,
    ⟨C, hCcard, biUnion_thresholdShare_eq_of_le hCcard.ge⟩,
    ⟨∅, hk0, biUnion_thresholdShare_ssubset_of_lt hk0⟩⟩

/-! ### `(m, s)`-Threshold encryption scheme -/

/-- Raw key product `\bar{t}_j = ∏ α ∈ T_j(s), t α` for participant `j : Fin s`. -/
@[expose] def thresholdRawKey {s : ℕ} (t : Finset (Fin s) → ℕ) (j : Fin s) : ℕ :=
  ∏ α ∈ thresholdShare s s j, t α

theorem thresholdRawKey_def {s : ℕ} (t : Finset (Fin s) → ℕ) (j : Fin s) :
    thresholdRawKey t j = ∏ α ∈ thresholdShare s s j, t α :=
  rfl

/-- Private key `\tilde{t}_j = \bar{t}_j \cdot \bar{t}_j^{-}` distributed to participant
`j : Fin s`, where `tBarInv j` is the modular inverse `\bar{t}_j^{-1} (mod d)`. -/
@[expose] def thresholdKey {s : ℕ} (t : Finset (Fin s) → ℕ) (tBarInv : Fin s → ℕ) (j : Fin s) : ℕ :=
  thresholdRawKey t j * tBarInv j

theorem thresholdKey_def {s : ℕ} (t : Finset (Fin s) → ℕ) (tBarInv : Fin s → ℕ) (j : Fin s) :
    thresholdKey t tBarInv j = thresholdRawKey t j * tBarInv j :=
  rfl

/-- Dealer encryption `c = (∏ α ∈ T(m), g α) * f` at dynamic threshold `m`. -/
@[expose] def thresholdEncrypt {K : Type*} [CommGroup K] {s : ℕ} (m : ℕ)
    (g : Finset (Fin s) → K) (f : K) : K :=
  (∏ α ∈ thresholdUniverse s m, g α) * f

theorem thresholdEncrypt_def {K : Type*} [CommGroup K] {s : ℕ} (m : ℕ)
    (g : Finset (Fin s) → K) (f : K) :
    thresholdEncrypt m g f = (∏ α ∈ thresholdUniverse s m, g α) * f :=
  rfl

/-- Coalition decryption `c ^ (∏ j ∈ C, \tilde{t}_j)` computed sequentially by the members of `C`.
-/
@[expose] def thresholdDecrypt {K : Type*} [CommGroup K] {s : ℕ}
    (t : Finset (Fin s) → ℕ) (tBarInv : Fin s → ℕ) (C : Finset (Fin s)) (c : K) : K :=
  c ^ (∏ j ∈ C, thresholdKey t tBarInv j)

theorem thresholdDecrypt_def {K : Type*} [CommGroup K] {s : ℕ}
    (t : Finset (Fin s) → ℕ) (tBarInv : Fin s → ℕ) (C : Finset (Fin s)) (c : K) :
    thresholdDecrypt t tBarInv C c = c ^ (∏ j ∈ C, thresholdKey t tBarInv j) :=
  rfl

private theorem nat_modEq_prod {ι : Type*} (s : Finset ι) (a b : ι → ℕ) (d : ℕ)
    (h : ∀ i ∈ s, a i ≡ b i [MOD d]) :
    (∏ i ∈ s, a i) ≡ (∏ i ∈ s, b i) [MOD d] := by
  induction s using Finset.cons_induction with
  | empty => simp [Nat.ModEq.refl]
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    exact (h i (Finset.mem_cons_self i s)).mul
      (ih fun j hj ↦ h j (Finset.mem_cons_of_mem hj))

private theorem pow_eq_pow_of_modEq {K : Type*} [Monoid K] {f : K} {d a b : ℕ}
    (hf : f ^ d = 1) (hab : a ≡ b [MOD d]) :
    f ^ a = f ^ b := by
  have hAux : ∀ {x y : ℕ}, x ≤ y → x ≡ y [MOD d] → f ^ y = f ^ x := by
    intro x y hxy hmod
    have hdvd : d ∣ y - x := (Nat.modEq_iff_dvd' hxy).mp hmod
    rcases hdvd with ⟨q, hq⟩
    have hy : y = x + d * q := by omega
    rw [hy, pow_add, pow_mul, hf, one_pow, mul_one]
  rcases le_total a b with hle | hle
  · exact (hAux hle hab).symm
  · exact hAux hle hab.symm

private theorem nat_coprime_prod_right {ι : Type*} (s : Finset ι) (a : ℕ) (b : ι → ℕ)
    (h : ∀ i ∈ s, Nat.Coprime a (b i)) :
    Nat.Coprime a (∏ i ∈ s, b i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.prod_cons]
    exact (h i (Finset.mem_cons_self i s)).mul_right
      (ih fun j hj ↦ h j (Finset.mem_cons_of_mem hj))

/-- Existence of coprime modular inverse representatives `\bar{t}_j^{-}` via the Chinese
Remainder Theorem (Section 4, lines 349–358): whenever `d` is coprime to every parameter
`t α` (`α ∈ thresholdUniverse s s`), there exists `tBarInv : Fin s → ℕ` such that every
participant key satisfies `thresholdKey t tBarInv j ≡ 1 [MOD d]` and every `tBarInv j` is
coprime to every `t α` (`α ∈ thresholdUniverse s s`). -/
theorem exists_thresholdKey_inv_coprime {s d : ℕ} {t : Finset (Fin s) → ℕ}
    (hd_cop : ∀ α ∈ thresholdUniverse s s, Nat.Coprime d (t α)) :
    ∃ tBarInv : Fin s → ℕ,
      (∀ j : Fin s, thresholdKey t tBarInv j ≡ 1 [MOD d]) ∧
      (∀ α ∈ thresholdUniverse s s, ∀ j : Fin s, Nat.Coprime (t α) (tBarInv j)) := by
  set M := ∏ α ∈ thresholdUniverse s s, t α
  have hdM : Nat.Coprime d M :=
    nat_coprime_prod_right (thresholdUniverse s s) d t hd_cop
  have hraw : ∀ j : Fin s, Nat.Coprime (thresholdRawKey t j) d := fun j ↦
    (nat_coprime_prod_right (thresholdShare s s j) d t fun α hα ↦
      hd_cop α (thresholdShare_subset_universe s s j hα)).symm
  have hinv_exists : ∀ j : Fin s, ∃ u : ℕ, thresholdRawKey t j * u ≡ 1 [MOD d] := by
    intro j
    rcases lt_trichotomy d 1 with hd0 | rfl | hd1
    · have hd_eq : d = 0 := by omega
      subst hd_eq
      have hraw1 : thresholdRawKey t j = 1 := by simpa [Nat.Coprime] using hraw j
      exact ⟨1, by rw [hraw1, mul_one]⟩
    · exact ⟨1, Nat.modEq_one⟩
    · rcases Nat.exists_mul_mod_eq_one_of_coprime (hraw j) hd1 with ⟨u, _, hu⟩
      exact ⟨u, by rw [Nat.ModEq, hu, Nat.mod_eq_of_lt hd1]⟩
  choose u hu using hinv_exists
  refine ⟨fun j ↦ (Nat.chineseRemainder hdM (u j) 1).val, ?_, ?_⟩
  · intro j
    rw [thresholdKey_def]
    have hcrt := (Nat.chineseRemainder hdM (u j) 1).property.1
    exact ((Nat.ModEq.refl (thresholdRawKey t j)).mul hcrt).trans (hu j)
  · intro α hα j
    have hcrt := (Nat.chineseRemainder hdM (u j) 1).property.2
    have hmodα : (Nat.chineseRemainder hdM (u j) 1).val ≡ 1 [MOD t α] :=
      hcrt.of_dvd (Finset.dvd_prod_of_mem t hα)
    rw [Nat.ModEq] at hmodα
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, hmodα, ← Nat.gcd_rec, Nat.gcd_one_right]

/-- Authorized coalition decryption: any coalition `C` of size `m ≤ C.card` (`m ≤ s`)
recovers the plaintext `f`. -/
theorem thresholdDecrypt_of_le {K : Type*} [CommGroup K] {s m d : ℕ}
    (hms : m ≤ s) {t : Finset (Fin s) → ℕ} {tBarInv : Fin s → ℕ}
    {g : Finset (Fin s) → K} {f : K} {C : Finset (Fin s)}
    (hC : m ≤ C.card)
    (hg : ∀ α ∈ thresholdUniverse s m, (g α) ^ (t α) = 1)
    (hf : f ^ d = 1)
    (hkey : ∀ j ∈ C, thresholdKey t tBarInv j ≡ 1 [MOD d]) :
    thresholdDecrypt t tBarInv C (thresholdEncrypt m g f) = f := by
  set E := ∏ j ∈ C, thresholdKey t tBarInv j
  rw [thresholdDecrypt_def, thresholdEncrypt_def, mul_pow, ← Finset.prod_pow]
  have hmask : ∏ α ∈ thresholdUniverse s m, (g α) ^ E = 1 := by
    refine Finset.prod_eq_one fun α hα ↦ ?_
    have hαUnion : α ∈ C.biUnion (thresholdShare s m) := by
      rw [biUnion_thresholdShare_eq_of_le hC]
      exact hα
    rcases Finset.mem_biUnion.mp hαUnion with ⟨j, hjC, hjα⟩
    have hjαTop : α ∈ thresholdShare s s j := thresholdShare_mono hms j hjα
    have hdvdRaw : t α ∣ thresholdRawKey t j := Finset.dvd_prod_of_mem t hjαTop
    have hdvdKey : t α ∣ thresholdKey t tBarInv j := dvd_mul_of_dvd_left hdvdRaw _
    have hdvdE : t α ∣ E := dvd_trans hdvdKey (Finset.dvd_prod_of_mem _ hjC)
    rcases hdvdE with ⟨q, hq⟩
    rw [hq, pow_mul, hg α hα, one_pow]
  have hEmod : E ≡ 1 [MOD d] := by
    simpa [E] using nat_modEq_prod C (thresholdKey t tBarInv) (fun _ ↦ 1) d hkey
  have hfPow : f ^ E = f := by
    rw [pow_eq_pow_of_modEq hf hEmod, pow_one]
  rw [hmask, one_mul, hfPow]

/-- Unauthorized coalition non-recovery: any coalition `C` with `C.card < m` fails to recover
the plaintext `f`, because the hidden multiplier indexed by `C ∈ T(m)` is not annihilated. -/
theorem thresholdDecrypt_ne_of_lt {K : Type*} [CommGroup K] {s m d : ℕ}
    (hms : m ≤ s) {t : Finset (Fin s) → ℕ} {tBarInv : Fin s → ℕ}
    {g : Finset (Fin s) → K} {f : K} {C : Finset (Fin s)}
    (hC : C.card < m)
    (hg : ∀ α ∈ thresholdUniverse s m, (g α) ^ (t α) = 1 ∧ g α ≠ 1)
    (hf : f ^ d = 1)
    (hkey : ∀ j ∈ C, thresholdKey t tBarInv j ≡ 1 [MOD d])
    (hcop_inv : ∀ α ∈ thresholdUniverse s m, ∀ j ∈ C,
      α ∉ thresholdShare s s j → Nat.Coprime (t α) (tBarInv j))
    (hcop_t : (thresholdUniverse s s : Set (Finset (Fin s))).Pairwise
      (Function.onFun Nat.Coprime t)) :
    thresholdDecrypt t tBarInv C (thresholdEncrypt m g f) ≠ f := by
  intro heq
  set E := ∏ j ∈ C, thresholdKey t tBarInv j
  rw [thresholdDecrypt_def, thresholdEncrypt_def, mul_pow, ← Finset.prod_pow] at heq
  have hEmod : E ≡ 1 [MOD d] := by
    simpa [E] using nat_modEq_prod C (thresholdKey t tBarInv) (fun _ ↦ 1) d hkey
  have hfPow : f ^ E = f := by
    rw [pow_eq_pow_of_modEq hf hEmod, pow_one]
  rw [hfPow] at heq
  replace heq : ∏ α ∈ thresholdUniverse s m, (g α) ^ E = 1 :=
    mul_right_cancel (heq.trans (one_mul f).symm)
  have hCmem : C ∈ thresholdUniverse s m := mem_thresholdUniverse.mpr hC
  have hCtop : C ∈ thresholdUniverse s s := thresholdUniverse_mono hms hCmem
  have hCopE : Nat.Coprime (t C) E := by
    refine nat_coprime_prod_right C (t C) (thresholdKey t tBarInv) fun j hjC ↦ ?_
    rw [thresholdKey_def]
    refine Nat.Coprime.mul_right ?_ ?_
    · refine nat_coprime_prod_right (thresholdShare s s j) (t C) t fun β hβ ↦ ?_
      have hne : C ≠ β := fun hEq ↦ (mem_thresholdShare.mp (hEq ▸ hβ)).2 hjC
      exact hcop_t hCtop (thresholdShare_subset_universe s s j hβ) hne
    · refine hcop_inv C hCmem j hjC fun hIn ↦ ?_
      exact (mem_thresholdShare.mp hIn).2 hjC
  set U := (thresholdUniverse s m).erase C
  set M := ∏ α ∈ U, t α
  have hCopM : Nat.Coprime (t C) M := by
    refine nat_coprime_prod_right U (t C) t fun β hβ ↦ ?_
    have hβne : β ≠ C := Finset.ne_of_mem_erase hβ
    have hβmem : β ∈ thresholdUniverse s m := Finset.mem_of_mem_erase hβ
    exact hcop_t hCtop (thresholdUniverse_mono hms hβmem) hβne.symm
  have hPowM := congrArg (fun x : K ↦ x ^ M) heq
  rw [one_pow, ← Finset.prod_pow, ← Finset.mul_prod_erase _ _ hCmem] at hPowM
  have hRest : ∏ α ∈ U, ((g α) ^ E) ^ M = 1 := by
    refine Finset.prod_eq_one fun α hα ↦ ?_
    have hαmem : α ∈ thresholdUniverse s m := Finset.mem_of_mem_erase hα
    have hdvdM : t α ∣ M := Finset.dvd_prod_of_mem t hα
    rcases hdvdM with ⟨q, hq⟩
    rw [← pow_mul, hq, ← mul_assoc, mul_comm E (t α), mul_assoc, pow_mul,
      (hg α hαmem).1, one_pow]
  rw [hRest, mul_one, ← pow_mul] at hPowM
  have hdvd1 : orderOf (g C) ∣ t C := orderOf_dvd_of_pow_eq_one (hg C hCmem).1
  have hdvd2 : orderOf (g C) ∣ E * M := orderOf_dvd_of_pow_eq_one hPowM
  have hCopEM : Nat.Coprime (t C) (E * M) := hCopE.mul_right hCopM
  have hord1 : orderOf (g C) = 1 :=
    Nat.eq_one_of_dvd_one (hCopEM.gcd_eq_one ▸ Nat.dvd_gcd hdvd1 hdvd2)
  exact (hg C hCmem).2 (orderOf_eq_one_iff.mp hord1)

/-! ### Properties and security: Element-order distinguishing attack -/

/-- When `c = t * m₁` with `Nat.Coprime (orderOf t) (orderOf m₁)`, the candidate ratio `c⁻¹ * m₁`
equals `t⁻¹`, so its order equals `orderOf t` and is coprime to `orderOf m₁`. -/
theorem orderOf_inv_mul_true {K : Type*} [CommGroup K] {c t m₁ : K}
    (hc : c = t * m₁) (hcop : Nat.Coprime (orderOf t) (orderOf m₁)) :
    orderOf (c⁻¹ * m₁) = orderOf t ∧ Nat.Coprime (orderOf m₁) (orderOf (c⁻¹ * m₁)) := by
  have hratio : c⁻¹ * m₁ = t⁻¹ := by
    rw [hc, mul_inv_rev, mul_right_comm, inv_mul_cancel, one_mul]
  have hord : orderOf (c⁻¹ * m₁) = orderOf t := by
    rw [hratio, orderOf_inv]
  refine ⟨hord, ?_⟩
  rw [hord]
  exact hcop.symm

/-- For an incorrect candidate message `m₂`, `c⁻¹ * m₂ = t⁻¹ * (m₁⁻¹ * m₂)` has order
`orderOf t * orderOf (m₁⁻¹ * m₂)` whenever `orderOf t` is coprime to `orderOf (m₁⁻¹ * m₂)`. -/
theorem orderOf_inv_mul_false {K : Type*} [CommGroup K] {c t m₁ m₂ : K}
    (hc : c = t * m₁) (hcop : Nat.Coprime (orderOf t) (orderOf (m₁⁻¹ * m₂))) :
    orderOf (c⁻¹ * m₂) = orderOf t * orderOf (m₁⁻¹ * m₂) := by
  have hratio : c⁻¹ * m₂ = t⁻¹ * (m₁⁻¹ * m₂) := by
    rw [hc, mul_inv_rev, mul_left_comm, mul_assoc]
  rw [hratio]
  have hcop' : Nat.Coprime (orderOf t⁻¹) (orderOf (m₁⁻¹ * m₂)) := by
    rwa [orderOf_inv]
  rw [(Commute.all t⁻¹ (m₁⁻¹ * m₂)).orderOf_mul_eq_mul_orderOf_of_coprime hcop', orderOf_inv]

/-- For the true ciphertext `c = t * m₁` with `Nat.Coprime (orderOf t) (orderOf m₁)`, no prime
divides both `orderOf m₁` and `orderOf (c⁻¹ * m₁)`. -/
theorem not_exists_prime_dvd_orderOf_true {K : Type*} [CommGroup K] {c t m₁ : K}
    (hc : c = t * m₁) (hcop : Nat.Coprime (orderOf t) (orderOf m₁)) :
    ¬ ∃ p, Nat.Prime p ∧ p ∣ orderOf m₁ ∧ p ∣ orderOf (c⁻¹ * m₁) := by
  rintro ⟨p, hp, hpm, hpc⟩
  have hcop' := (orderOf_inv_mul_true hc hcop).2
  exact hp.not_dvd_one (hcop'.gcd_eq_one ▸ Nat.dvd_gcd hpm hpc)

/-- Whenever `1 < Nat.gcd (orderOf m₂) (orderOf (m₁⁻¹ * m₂))`, an attacker with an order oracle
distinguishes `m₂` from `m₁` via a shared prime divisor of `orderOf m₂` and `orderOf (c⁻¹ * m₂)`.
-/
theorem exists_prime_dvd_orderOf_false {K : Type*} [CommGroup K] {c t m₁ m₂ : K}
    (hc : c = t * m₁) (hcop : Nat.Coprime (orderOf t) (orderOf (m₁⁻¹ * m₂)))
    (hgcd : 1 < Nat.gcd (orderOf m₂) (orderOf (m₁⁻¹ * m₂))) :
    ∃ p, Nat.Prime p ∧ p ∣ orderOf m₂ ∧ p ∣ orderOf (c⁻¹ * m₂) := by
  rcases Nat.exists_prime_and_dvd (Nat.ne_of_gt hgcd) with ⟨p, hp, hpgcd⟩
  refine ⟨p, hp, dvd_trans hpgcd (Nat.gcd_dvd_left _ _), ?_⟩
  rw [orderOf_inv_mul_false hc hcop]
  exact dvd_mul_of_dvd_right (dvd_trans hpgcd (Nat.gcd_dvd_right _ _)) _

/-- Exact characterization of the shared prime divisor distinguishing criterion for `m₂`:
for an element `m₂` of finite order (`0 < orderOf m₂`), under `Nat.Coprime (orderOf t) (orderOf m₂)`
and `Nat.Coprime (orderOf t) (orderOf (m₁⁻¹ * m₂))`, `orderOf m₂` and `orderOf (c⁻¹ * m₂)` share
a prime divisor if and only if `1 < Nat.gcd (orderOf m₂) (orderOf (m₁⁻¹ * m₂))`. -/
theorem exists_prime_dvd_orderOf_false_iff {K : Type*} [CommGroup K] {c t m₁ m₂ : K}
    (hc : c = t * m₁) (hm₂ : 0 < orderOf m₂)
    (hcop₂ : Nat.Coprime (orderOf t) (orderOf m₂))
    (hcopDiff : Nat.Coprime (orderOf t) (orderOf (m₁⁻¹ * m₂))) :
    (∃ p, Nat.Prime p ∧ p ∣ orderOf m₂ ∧ p ∣ orderOf (c⁻¹ * m₂)) ↔
      1 < Nat.gcd (orderOf m₂) (orderOf (m₁⁻¹ * m₂)) := by
  refine ⟨?_, exists_prime_dvd_orderOf_false hc hcopDiff⟩
  rintro ⟨p, hp, hp₂, hpc⟩
  rw [orderOf_inv_mul_false hc hcopDiff] at hpc
  have hpDiff : p ∣ orderOf (m₁⁻¹ * m₂) := by
    rcases hp.dvd_mul.mp hpc with hpt | hpDiff
    · exact absurd (Nat.dvd_gcd hpt hp₂) (by rw [hcop₂.gcd_eq_one]; exact hp.not_dvd_one)
    · exact hpDiff
  exact lt_of_lt_of_le hp.one_lt
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm₂) (Nat.dvd_gcd hp₂ hpDiff))

private theorem prime_dvd_of_dvd_prime_pow {p q a n : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hdvd : n ∣ q ^ a) (hne : p ∣ n) :
    p = q :=
  (hq.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow (dvd_trans hne hdvd))).resolve_left hp.ne_one

/-- Specialization to a message subgroup of prime-power order `q ^ a` (`Nat.Prime q`): for any
distinct nontrivial messages `m₁ ≠ m₂`, a shared prime divisor distinguishes `m₂` from `m₁`. -/
theorem exists_prime_dvd_orderOf_false_of_prime_pow {K : Type*} [CommGroup K]
    {c t m₁ m₂ : K} {q a : ℕ} (hq : Nat.Prime q)
    (hc : c = t * m₁) (hne : m₁ ≠ m₂) (hm₂ : m₂ ≠ 1)
    (hpow₁ : m₁ ^ (q ^ a) = 1) (hpow₂ : m₂ ^ (q ^ a) = 1)
    (hcop : Nat.Coprime (orderOf t) q) :
    ∃ p, Nat.Prime p ∧ p ∣ orderOf m₂ ∧ p ∣ orderOf (c⁻¹ * m₂) := by
  have hdiffPow : (m₁⁻¹ * m₂) ^ (q ^ a) = 1 := by
    rw [mul_pow, inv_pow, hpow₁, hpow₂, inv_one, mul_one]
  have hdvdDiff : orderOf (m₁⁻¹ * m₂) ∣ q ^ a := orderOf_dvd_of_pow_eq_one hdiffPow
  have hdvd₂ : orderOf m₂ ∣ q ^ a := orderOf_dvd_of_pow_eq_one hpow₂
  have hordDiffNe : orderOf (m₁⁻¹ * m₂) ≠ 1 := by
    rw [ne_eq, orderOf_eq_one_iff, inv_mul_eq_one]
    exact hne
  have hord₂Ne : orderOf m₂ ≠ 1 := by
    rw [ne_eq, orderOf_eq_one_iff]
    exact hm₂
  rcases Nat.exists_prime_and_dvd hordDiffNe with ⟨p₁, hp₁, hdp₁⟩
  rcases Nat.exists_prime_and_dvd hord₂Ne with ⟨p₂, hp₂, hdp₂⟩
  have hqDiff : q ∣ orderOf (m₁⁻¹ * m₂) :=
    prime_dvd_of_dvd_prime_pow hp₁ hq hdvdDiff hdp₁ ▸ hdp₁
  have hq₂ : q ∣ orderOf m₂ :=
    prime_dvd_of_dvd_prime_pow hp₂ hq hdvd₂ hdp₂ ▸ hdp₂
  have hcopDiff : Nat.Coprime (orderOf t) (orderOf (m₁⁻¹ * m₂)) :=
    (hcop.pow_right a).coprime_dvd_right hdvdDiff
  have hpos₂ : 0 < orderOf m₂ :=
    Nat.pos_of_dvd_of_pos hdvd₂ (Nat.pos_of_ne_zero (pow_ne_zero a hq.ne_zero))
  have hgcd : 1 < Nat.gcd (orderOf m₂) (orderOf (m₁⁻¹ * m₂)) :=
    lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hpos₂)
      (Nat.dvd_gcd hq₂ hqDiff))
  exact exists_prime_dvd_orderOf_false hc hcopDiff hgcd

/-- Counterexample to the unconstrained shared-prime-divisor claim in Section 4 (lines 364–365):
in `(ZMod 43)ˣ` (`43` prime, `|F| = 6`, `|H| = 7`), take `t = 4` (order `7`), `m₁ = 7` (order `6`),
`m₂ = 42 = m₁ ^ 3` (order `2`, in `Subgroup.zpowers m₁`), and `c = t * m₁`. Then `m₁ ≠ m₂`, both
are nontrivial in the same cyclic message subgroup `F = Subgroup.zpowers m₁`, `orderOf t` is
coprime to both `orderOf m₁` and `orderOf m₂`, yet `orderOf (c⁻¹ * m₂) = 21` shares no prime
divisor with `orderOf m₂ = 2`. -/
theorem semantic_secrecy_composite_counterexample :
    let t : (ZMod 43)ˣ := ZMod.unitOfCoprime 4 (by decide)
    let m₁ : (ZMod 43)ˣ := ZMod.unitOfCoprime 7 (by decide)
    let m₂ : (ZMod 43)ˣ := ZMod.unitOfCoprime 42 (by decide)
    let c : (ZMod 43)ˣ := t * m₁
    Nat.Prime 43 ∧ m₁ ≠ m₂ ∧ m₁ ≠ 1 ∧ m₂ ≠ 1 ∧
      m₂ ∈ Subgroup.zpowers m₁ ∧
      orderOf t = 7 ∧ orderOf m₁ = 6 ∧ orderOf m₂ = 2 ∧
      Nat.Coprime (orderOf t) (orderOf m₁) ∧ Nat.Coprime (orderOf t) (orderOf m₂) ∧
      orderOf (c⁻¹ * m₂) = 21 ∧
      ¬ ∃ p, Nat.Prime p ∧ p ∣ orderOf m₂ ∧ p ∣ orderOf (c⁻¹ * m₂) := by
  dsimp only
  set t : (ZMod 43)ˣ := ZMod.unitOfCoprime 4 (by decide)
  set m₁ : (ZMod 43)ˣ := ZMod.unitOfCoprime 7 (by decide)
  set m₂ : (ZMod 43)ˣ := ZMod.unitOfCoprime 42 (by decide)
  have hm₂_mem : m₂ ∈ Subgroup.zpowers m₁ :=
    Subgroup.mem_zpowers_iff.mpr ⟨(3 : ℕ), by rw [zpow_natCast]; decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have ht_ord : orderOf t = 7 := orderOf_eq_prime (by decide) (by decide)
  have hm₂_ord : orderOf m₂ = 2 := orderOf_eq_prime (by decide) (by decide)
  have hm₁_ord : orderOf m₁ = 6 := by
    have hdvd : orderOf m₁ ∣ 6 := orderOf_dvd_of_pow_eq_one (by decide : m₁ ^ 6 = 1)
    have hpos : 0 < orderOf m₁ := Nat.pos_of_dvd_of_pos hdvd (by decide)
    have hle : orderOf m₁ ≤ 6 := Nat.le_of_dvd (by decide) hdvd
    have hpow := pow_orderOf_eq_one m₁
    rcases (by omega : orderOf m₁ = 1 ∨ orderOf m₁ = 2 ∨ orderOf m₁ = 3 ∨
        orderOf m₁ = 4 ∨ orderOf m₁ = 5 ∨ orderOf m₁ = 6) with h | h | h | h | h | h
    · rw [h] at hpow; exact absurd hpow (by decide)
    · rw [h] at hpow; exact absurd hpow (by decide)
    · rw [h] at hpow; exact absurd hpow (by decide)
    · rw [h] at hdvd; exact absurd hdvd (by decide)
    · rw [h] at hdvd; exact absurd hdvd (by decide)
    · exact h
  have hdiff_eq : m₁⁻¹ * m₂ = ZMod.unitOfCoprime 6 (by decide) := by
    rw [inv_mul_eq_iff_eq_mul]
    exact Units.ext (by decide)
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hdiff_ord : orderOf (m₁⁻¹ * m₂) = 3 := by
    rw [hdiff_eq]
    exact orderOf_eq_prime (by decide) (by decide)
  have hcop_diff : Nat.Coprime (orderOf t) (orderOf (m₁⁻¹ * m₂)) := by
    rw [ht_ord, hdiff_ord]; decide
  have hc_ord : orderOf ((t * m₁)⁻¹ * m₂) = 21 := by
    rw [orderOf_inv_mul_false rfl hcop_diff, ht_ord, hdiff_ord]
  have hno : ¬ ∃ p, Nat.Prime p ∧ p ∣ orderOf m₂ ∧ p ∣ orderOf ((t * m₁)⁻¹ * m₂) := by
    rintro ⟨p, hp, hp2, hp21⟩
    rw [hm₂_ord] at hp2
    rw [hc_ord] at hp21
    have hp_eq : p = 2 := (Nat.prime_two.eq_one_or_self_of_dvd p hp2).resolve_left hp.ne_one
    rw [hp_eq] at hp21
    exact absurd hp21 (by decide)
  refine ⟨by decide, by decide, by decide, by decide, hm₂_mem, ht_ord, hm₁_ord, hm₂_ord, ?_, ?_,
    hc_ord, hno⟩
  · rw [ht_ord, hm₁_ord]; decide
  · rw [ht_ord, hm₂_ord]; decide

/-! ### Concrete intended-domain instantiation on `(ZMod 211)ˣ` and inverse counterexample -/

/-- Parameter assignment `t_∅ = 2`, `t_{0} = 3`, `t_{1} = 5` for `(s, m, d) = (2, 2, 7)`. -/
@[expose] def paramT211 (α : Finset (Fin 2)) : ℕ :=
  if α = ∅ then 2
  else if α = ({0} : Finset (Fin 2)) then 3
  else if α = ({1} : Finset (Fin 2)) then 5
  else 1

/-- Modular inverses `\bar{t}_0^{-1} ≡ 5 (mod 7)` and `\bar{t}_1^{-1} ≡ 6 (mod 7)`. -/
@[expose] def invBar211 (j : Fin 2) : ℕ :=
  if j = 0 then 5 else 6

/-- Subgroup elements of orders `2, 3, 5` in `(ZMod 211)ˣ`: `210`, `14`, and `107`. -/
@[expose] def mask211 (α : Finset (Fin 2)) : (ZMod 211)ˣ :=
  if α = ∅ then ZMod.unitOfCoprime 210 (by decide)
  else if α = ({0} : Finset (Fin 2)) then ZMod.unitOfCoprime 14 (by decide)
  else if α = ({1} : Finset (Fin 2)) then ZMod.unitOfCoprime 107 (by decide)
  else 1

/-- Message element `171` of order `7` in `(ZMod 211)ˣ`. -/
@[expose] def msg211 : (ZMod 211)ˣ :=
  ZMod.unitOfCoprime 171 (by decide)

/-- Authorized coalition `{0, 1}` recovers `msg211` in `(ZMod 211)ˣ` for `s = 2`, `m = 2`,
`d = 7`, `t_∅ = 2`, `t_{0} = 3`, `t_{1} = 5`. -/
theorem instantiation211_authorized :
    thresholdDecrypt paramT211 invBar211 ({0, 1} : Finset (Fin 2))
      (thresholdEncrypt 2 mask211 msg211) = msg211 := by
  refine thresholdDecrypt_of_le (d := 7) (by decide) (by decide) ?_ ?_ ?_
  · intro α _
    fin_cases α <;> decide
  · decide
  · intro j _
    fin_cases j <;> decide

/-- Unauthorized singleton coalition `{0}` (`card = 1 < 2 = m`) fails to recover `msg211` in
`(ZMod 211)ˣ` under the same `(2, 2)`-threshold setup. -/
theorem instantiation211_unauthorized :
    thresholdDecrypt paramT211 invBar211 ({0} : Finset (Fin 2))
      (thresholdEncrypt 2 mask211 msg211) ≠ msg211 := by
  refine thresholdDecrypt_ne_of_lt (d := 7) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_
  · intro α hα
    fin_cases α <;> revert hα <;> decide
  · decide
  · intro j hj
    fin_cases j <;> revert hj <;> decide
  · intro α _ j hj hnot
    fin_cases α <;> fin_cases j <;> revert hj hnot <;> decide
  · intro α _ β _ hne
    fin_cases α <;> fin_cases β <;> revert hne <;> decide

/-- Counterexample showing that Section 4's threshold scheme (lines 349–358) fails unauthorized
non-recovery if `\bar{t}_j^{-}` is chosen as the canonical minimal modular inverse in
`{1, …, d - 1}` without enforcing coprimality to missing `t_α`: in `(ZMod 1021)ˣ` (`1021` prime,
`s = 2`, `m = 2`, `d = 17`, `t_∅ = 2`, `t_{0} = 3`, `t_{1} = 5`), `\bar{t}_0 = 10` has canonical
inverse `\bar{t}_0^{-} = 12` modulo `17` (`3 ∣ 12`), so `\tilde{t}_0 = 120` is divisible by all
three orders `2, 3, 5` and the unauthorized singleton `{0}` (`card = 1 < 2`) decrypts every
ciphertext to the exact plaintext `f`. -/
theorem thresholdDecrypt_unconstrained_inv_counterexample :
    let tBarInv : Fin 2 → ℕ := fun j ↦ if j = 0 then 12 else 3
    Nat.Prime 1021 ∧
      (thresholdUniverse 2 2 : Set (Finset (Fin 2))).Pairwise
        (Function.onFun Nat.Coprime paramT211) ∧
      (∀ α ∈ thresholdUniverse 2 2, Nat.Coprime 17 (paramT211 α)) ∧
      (∀ j : Fin 2, 1 ≤ tBarInv j ∧ tBarInv j < 17 ∧
        thresholdKey paramT211 tBarInv j ≡ 1 [MOD 17]) ∧
      ∃ (g : Finset (Fin 2) → (ZMod 1021)ˣ) (f : (ZMod 1021)ˣ),
        (∀ α ∈ thresholdUniverse 2 2, orderOf (g α) = paramT211 α ∧ g α ≠ 1) ∧
        orderOf f = 17 ∧ f ≠ 1 ∧
        ({0} : Finset (Fin 2)).card < 2 ∧
        thresholdDecrypt paramT211 tBarInv ({0} : Finset (Fin 2))
          (thresholdEncrypt 2 g f) = f := by
  dsimp only
  have hp : Nat.Prime 1021 := by
    by_contra hnp
    have hsq : (Nat.minFac 1021) ^ 2 ≤ 1021 := Nat.minFac_sq_le_self (by decide) hnp
    have hge : 2 ≤ Nat.minFac 1021 := (Nat.minFac_prime (by decide)).two_le
    have hdvd : Nat.minFac 1021 ∣ 1021 := Nat.minFac_dvd 1021
    have hlt : Nat.minFac 1021 < 32 := by nlinarith
    have hno : ∀ m ∈ Finset.range 32, 2 ≤ m → ¬ (m ∣ 1021) := by decide
    exact hno _ (Finset.mem_range.mpr hlt) hge hdvd
  have : Fact (Nat.Prime 1021) := ⟨hp⟩
  obtain ⟨gen, hgen⟩ := IsCyclic.exists_generator (α := (ZMod 1021)ˣ)
  have hord_gen : orderOf gen = 1020 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hgen, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  let g : Finset (Fin 2) → (ZMod 1021)ˣ := fun α ↦ gen ^ (1020 / paramT211 α)
  let f : (ZMod 1021)ˣ := gen ^ (1020 / 17)
  have hg_ord : ∀ α ∈ thresholdUniverse 2 2, orderOf (g α) = paramT211 α := by
    intro α hα
    have hdvd : paramT211 α ∣ orderOf gen := by
      rw [hord_gen]; fin_cases α <;> revert hα <;> decide
    have hpow := orderOf_pow_orderOf_div (by omega : orderOf gen ≠ 0) hdvd
    simpa [g, hord_gen] using hpow
  have hf_ord : orderOf f = 17 := by
    have hdvd17 : 17 ∣ orderOf gen := by rw [hord_gen]; decide
    have hpow := orderOf_pow_orderOf_div (by omega : orderOf gen ≠ 0) hdvd17
    simpa [f, hord_gen] using hpow
  refine ⟨hp, ?_, ?_, fun j ↦ by fin_cases j <;> decide, g, f, ?_, hf_ord, ?_, by decide, ?_⟩
  · intro α _ β _ hne
    fin_cases α <;> fin_cases β <;> revert hne <;> decide
  · intro α _
    fin_cases α <;> decide
  · intro α hα
    refine ⟨hg_ord α hα, ?_⟩
    intro h1
    have hord1 : orderOf (g α) = 1 := orderOf_eq_one_iff.mpr h1
    rw [hg_ord α hα] at hord1
    fin_cases α <;> revert hα hord1 <;> decide
  · intro h1
    have := orderOf_eq_one_iff.mpr h1
    omega
  · rw [thresholdDecrypt_def, thresholdEncrypt_def, mul_pow, ← Finset.prod_pow]
    have hE : (∏ j ∈ ({0} : Finset (Fin 2)),
        thresholdKey paramT211 (fun j ↦ if j = 0 then 12 else 3) j) = 120 := by decide
    rw [hE]
    have hmask : ∏ α ∈ thresholdUniverse 2 2, (g α) ^ 120 = 1 := by
      refine Finset.prod_eq_one fun α hα ↦ ?_
      have hdvd : paramT211 α ∣ 120 := by fin_cases α <;> revert hα <;> decide
      rcases hdvd with ⟨q, hq⟩
      have hgpow : (g α) ^ paramT211 α = 1 := hg_ord α hα ▸ pow_orderOf_eq_one (g α)
      rw [hq, pow_mul, hgpow, one_pow]
    have hf17 : f ^ 17 = 1 := hf_ord ▸ pow_orderOf_eq_one f
    have hfp : f ^ 120 = f := by
      rw [show (120 : ℕ) = 17 * 7 + 1 by decide, pow_add, pow_mul, hf17, one_pow, one_mul, pow_one]
    rw [hmask, one_mul, hfp]

end Papers.arxiv_2210_06889

end
