module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, George E. Andrews,
   Cristina Ballantine, "Refinements of Beck-type partition identities", arXiv:2204.00105,
   https://arxiv.org/abs/2204.00105. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# Refinements of Franklin's Identity and Andrews's Beck-Type Companion Identity

This module formalizes Franklin sets $\mathcal{O}(n; r, j)$ and $\mathcal{D}(n; r, j)$, their
$j = 1$ refinements $\mathcal{O}_u(n; r, 1)$ and $\mathcal{D}_u(n; r, 1)$, the bijection and
refined identity $\alpha_u^{(r)}(n) = \beta_u^{(r)}(n)$, the general Franklin identity
$|\mathcal{O}(n; r, j)| = |\mathcal{D}(n; r, j)|$ for all $j \in \mathbb{N}$, and Andrews's
Beck-type companion identity to Euler's partition theorem on Mathlib's `Nat.Partition n`.

## Main declarations

- **Franklin sets and $j = 1$ refinements**: `Nat.Partition.divPartFinset`,
  `Nat.Partition.divPartFinset_def`, `Nat.Partition.mem_divPartFinset`,
  `Nat.Partition.repeatedPartFinset`, `Nat.Partition.repeatedPartFinset_def`,
  `Nat.Partition.mem_repeatedPartFinset`, `Nat.Partition.divPartExactCount`,
  `Nat.Partition.divPartExactCount_def`, `Nat.Partition.mem_divPartExactCount`,
  `Nat.Partition.repeatedPartExactVal`, `Nat.Partition.repeatedPartExactVal_def`,
  `Nat.Partition.mem_repeatedPartExactVal`, `Nat.Partition.divPartFinset_zero_eq_restricted`,
  `Nat.Partition.divPartFinset_two_zero_eq_odds`,
  `Nat.Partition.repeatedPartFinset_zero_eq_countRestricted`,
  `Nat.Partition.repeatedPartFinset_two_zero_eq_distincts`,
  `Nat.Partition.divPartExactCount_zero_right`, `Nat.Partition.repeatedPartExactVal_zero_right`.
- **Refined and general Franklin identities**: `Nat.Partition.divPartExactCountEquiv`,
  `Nat.Partition.divPartExactCountEquiv_apply_count_div`,
  `Nat.Partition.divPartExactCountEquiv_apply_filter_repeated`,
  `Nat.Partition.divPartExactCountEquiv_symm_apply_filter_div`,
  `Nat.Partition.divPartExactCountEquiv_symm_apply_count_div`,
  `Nat.Partition.card_divPartExactCount_eq_card_repeatedPartExactVal`,
  `Nat.Partition.card_divPartFinset_one_eq_card_repeatedPartFinset_one`,
  `Nat.Partition.card_divPartFinset_eq_card_repeatedPartFinset`.
- **Andrews's Beck-type companion identity**: `Nat.Partition.sumOddsPartsCard`,
  `Nat.Partition.sumOddsPartsCard_def`, `Nat.Partition.sumDistinctsPartsCard`,
  `Nat.Partition.sumDistinctsPartsCard_def`,
  `Nat.Partition.sumDistinctsPartsCard_le_sumOddsPartsCard`,
  `Nat.Partition.andrews_beck_identity_nat`, `Nat.Partition.andrews_beck_identity`.
- **Concrete witnesses**: `Nat.Partition.franklin_beck_witnesses`,
  `Nat.Partition.franklin_general_witnesses`.

## Source correspondence

Source file: `main.tex` (Amdeberhan--Andrews--Ballantine):
- Section 1 (`\mathcal{O}(n;r,j)`, `\mathcal{D}(n;r,j)`, `\mathcal{O}_u(n;r,1)`,
  `\mathcal{D}_u(n;r,1)`): `Nat.Partition.divPartFinset`, `Nat.Partition.repeatedPartFinset`,
  `Nat.Partition.divPartExactCount`, `Nat.Partition.repeatedPartExactVal`.
- Section 1 (`|\mathcal{O}(n;r,j)| = |\mathcal{D}(n;r,j)|`):
  `Nat.Partition.card_divPartFinset_eq_card_repeatedPartFinset`.
- Section 1, Theorem `\label{T1}` & Section 3 (Combinatorial proof):
  `Nat.Partition.divPartExactCountEquiv`,
  `Nat.Partition.card_divPartExactCount_eq_card_repeatedPartExactVal`,
  `Nat.Partition.card_divPartFinset_one_eq_card_repeatedPartFinset_one`.
- Section 1, Theorem [Andrews]: `Nat.Partition.sumOddsPartsCard`,
  `Nat.Partition.sumDistinctsPartsCard`, `Nat.Partition.sumDistinctsPartsCard_le_sumOddsPartsCard`,
  `Nat.Partition.andrews_beck_identity_nat`, `Nat.Partition.andrews_beck_identity`.
-/

public section

namespace Papers.arxiv_2204_00105

namespace Nat.Partition

open _root_.Nat.Partition
open Finset

/-! ### Section 1: Franklin Sets and Refinements -/

/-- The finset of partitions of `n` having exactly `j` distinct part sizes divisible by `r`
(each part possibly repeated). -/
@[expose] def divPartFinset (n r j : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦ (p.parts.toFinset.filter (r ∣ ·)).card = j

/-- Definitional unfolding of `Nat.Partition.divPartFinset`. -/
theorem divPartFinset_def (n r j : ℕ) :
    divPartFinset n r j =
      Finset.univ.filter fun p ↦ (p.parts.toFinset.filter (r ∣ ·)).card = j :=
  rfl

@[simp, grind =]
theorem mem_divPartFinset {n r j : ℕ} {p : n.Partition} :
    p ∈ divPartFinset n r j ↔ (p.parts.toFinset.filter (r ∣ ·)).card = j := by
  simp [divPartFinset_def]

/-- The finset of partitions of `n` having exactly `j` distinct part sizes occurring at least `r`
times. -/
@[expose] def repeatedPartFinset (n r j : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦ (p.parts.toFinset.filter fun a ↦ r ≤ p.parts.count a).card = j

/-- Definitional unfolding of `Nat.Partition.repeatedPartFinset`. -/
theorem repeatedPartFinset_def (n r j : ℕ) :
    repeatedPartFinset n r j =
      Finset.univ.filter fun p ↦ (p.parts.toFinset.filter fun a ↦ r ≤ p.parts.count a).card = j :=
  rfl

@[simp, grind =]
theorem mem_repeatedPartFinset {n r j : ℕ} {p : n.Partition} :
    p ∈ repeatedPartFinset n r j ↔
      (p.parts.toFinset.filter fun a ↦ r ≤ p.parts.count a).card = j := by
  simp [repeatedPartFinset_def]

/-- The finset of partitions of `n` with a unique part size divisible by `r`, occurring with
multiplicity `u`. -/
@[expose] def divPartExactCount (n r u : ℕ) : Finset n.Partition :=
  (divPartFinset n r 1).filter fun p ↦ ∀ a ∈ p.parts, r ∣ a → p.parts.count a = u

/-- Definitional unfolding of `Nat.Partition.divPartExactCount`. -/
theorem divPartExactCount_def (n r u : ℕ) :
    divPartExactCount n r u =
      (divPartFinset n r 1).filter fun p ↦ ∀ a ∈ p.parts, r ∣ a → p.parts.count a = u :=
  rfl

@[simp, grind =]
theorem mem_divPartExactCount {n r u : ℕ} {p : n.Partition} :
    p ∈ divPartExactCount n r u ↔
      (p.parts.toFinset.filter (r ∣ ·)).card = 1 ∧
        ∀ a ∈ p.parts, r ∣ a → p.parts.count a = u := by
  simp [divPartExactCount_def]

/-- The finset of partitions of `n` with a unique part size occurring at least `r` times, that part
being equal to `u`. -/
@[expose] def repeatedPartExactVal (n r u : ℕ) : Finset n.Partition :=
  (repeatedPartFinset n r 1).filter fun p ↦ ∀ a ∈ p.parts, r ≤ p.parts.count a → a = u

/-- Definitional unfolding of `Nat.Partition.repeatedPartExactVal`. -/
theorem repeatedPartExactVal_def (n r u : ℕ) :
    repeatedPartExactVal n r u =
      (repeatedPartFinset n r 1).filter fun p ↦ ∀ a ∈ p.parts, r ≤ p.parts.count a → a = u :=
  rfl

@[simp, grind =]
theorem mem_repeatedPartExactVal {n r u : ℕ} {p : n.Partition} :
    p ∈ repeatedPartExactVal n r u ↔
      (p.parts.toFinset.filter fun a ↦ r ≤ p.parts.count a).card = 1 ∧
        ∀ a ∈ p.parts, r ≤ p.parts.count a → a = u := by
  simp [repeatedPartExactVal_def]

/-- Partitions with no part divisible by `r` coincide with `r`-regular partitions. -/
theorem divPartFinset_zero_eq_restricted (n r : ℕ) :
    divPartFinset n r 0 = restricted n (¬ r ∣ ·) := by
  ext p; simp [restricted, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- Partitions with no even part coincide with partitions into odd parts. -/
theorem divPartFinset_two_zero_eq_odds (n : ℕ) : divPartFinset n 2 0 = odds n := by
  rw [divPartFinset_zero_eq_restricted, odds]
  congrm Finset.univ.filter fun p ↦ ∀ a ∈ p.parts, ?_; rw [Nat.even_iff]; omega

/-- Partitions with no part repeated `r` or more times coincide with `countRestricted n r`. -/
theorem repeatedPartFinset_zero_eq_countRestricted (n r : ℕ) :
    repeatedPartFinset n r 0 = countRestricted n r := by
  ext p; simp [countRestricted, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- Partitions with no part repeated twice or more coincide with partitions into distinct parts. -/
theorem repeatedPartFinset_two_zero_eq_distincts (n : ℕ) :
    repeatedPartFinset n 2 0 = distincts n := by
  rw [repeatedPartFinset_zero_eq_countRestricted, countRestricted_two]

private lemma filter_card_eq_one_spec {s : Finset ℕ} (hs : s.card = 1) :
    s.sum id ∈ s ∧ ∀ a ∈ s, a = s.sum id := by
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hs; simp [hd]

/-- No partition in `divPartFinset n r 1` has multiplicity `0` for its divisible part. -/
@[simp]
theorem divPartExactCount_zero_right (n r : ℕ) : divPartExactCount n r 0 = ∅ := by
  ext p; simp only [mem_divPartExactCount, Finset.notMem_empty, iff_false, not_and]
  intro hcard hzero; obtain ⟨hd, _⟩ := filter_card_eq_one_spec hcard
  simp only [Finset.mem_filter, Multiset.mem_toFinset] at hd
  have := Multiset.count_pos.mpr hd.1; have := hzero _ hd.1 hd.2; omega

/-- No partition in `repeatedPartFinset n r 1` has `0` as its repeated part. -/
@[simp]
theorem repeatedPartExactVal_zero_right (n r : ℕ) : repeatedPartExactVal n r 0 = ∅ := by
  ext p; simp only [mem_repeatedPartExactVal, Finset.notMem_empty, iff_false, not_and]
  intro hcard hzero; obtain ⟨hd, _⟩ := filter_card_eq_one_spec hcard
  simp only [Finset.mem_filter, Multiset.mem_toFinset] at hd
  have := p.parts_pos hd.1; have := hzero _ hd.1 hd.2; omega

/-! ### Section 2: Refined Franklin Identity ($j = 1$) -/

private lemma replicate_le_of_le_count {s : Multiset ℕ} {a c : ℕ} (hca : c ≤ s.count a) :
    Multiset.replicate c a ≤ s := by
  rw [Multiset.le_iff_count]; intro b; rw [Multiset.count_replicate]
  split_ifs with hb <;> [exact hb ▸ hca; exact Nat.zero_le _]

private lemma mul_le_of_le_count {n a c : ℕ} (p : n.Partition) (hca : c ≤ p.parts.count a) :
    c * a ≤ n := by
  obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp (replicate_le_of_le_count hca)
  have hsum : (Multiset.replicate c a + t).sum = n := ht ▸ p.parts_sum
  simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hsum; omega

private def removeReplicate {n m a c : ℕ} (p : n.Partition) (hca : c ≤ p.parts.count a)
    (hm : m + c * a = n) : m.Partition where
  parts := p.parts - Multiset.replicate c a
  parts_pos hi := p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi)
  parts_sum := by
    have hsum : (p.parts - Multiset.replicate c a).sum + (Multiset.replicate c a).sum = n := by
      rw [← Multiset.sum_add, tsub_add_cancel_of_le (replicate_le_of_le_count hca), p.parts_sum]
    simp only [Multiset.sum_replicate, smul_eq_mul] at hsum; omega

private lemma removeReplicate_inj {n m a c : ℕ} {p₁ p₂ : n.Partition}
    (h₁ : c ≤ p₁.parts.count a) (h₂ : c ≤ p₂.parts.count a) (hm : m + c * a = n)
    (heq : removeReplicate p₁ h₁ hm = removeReplicate p₂ h₂ hm) : p₁ = p₂ :=
  _root_.Nat.Partition.ext (by
    rw [← tsub_add_cancel_of_le (replicate_le_of_le_count h₁),
      ← tsub_add_cancel_of_le (replicate_le_of_le_count h₂)]
    exact congrArg (· + Multiset.replicate c a) (congrArg _root_.Nat.Partition.parts heq))

private def addReplicate {n m a c : ℕ} (μ : m.Partition) (ha : 0 < a) (hm : m + c * a = n) :
    n.Partition where
  parts := μ.parts + Multiset.replicate c a
  parts_pos hi := (Multiset.mem_add.mp hi).elim μ.parts_pos fun h ↦
    (Multiset.mem_replicate.mp h).2 ▸ ha
  parts_sum := by rw [Multiset.sum_add, μ.parts_sum, Multiset.sum_replicate, smul_eq_mul, hm]

private lemma removeReplicate_addReplicate {n m a c : ℕ} (μ : m.Partition) (ha : 0 < a)
    (hm : m + c * a = n) (hca : c ≤ (addReplicate μ ha hm).parts.count a) :
    removeReplicate (addReplicate μ ha hm) hca hm = μ :=
  _root_.Nat.Partition.ext (by simp [removeReplicate, addReplicate])

private def uniqueDivPart {n : ℕ} (p : n.Partition) (r : ℕ) : ℕ :=
  (p.parts.toFinset.filter (r ∣ ·)).sum id

private lemma uniqueDivPart_spec {n r : ℕ} {p : n.Partition} (hp : p ∈ divPartFinset n r 1) :
    uniqueDivPart p r ∈ p.parts ∧ r ∣ uniqueDivPart p r ∧
      ∀ a ∈ p.parts, r ∣ a → a = uniqueDivPart p r := by
  obtain ⟨hd, huniq⟩ := filter_card_eq_one_spec (mem_divPartFinset.mp hp)
  simp only [Finset.mem_filter, Multiset.mem_toFinset] at hd
  exact ⟨hd.1, hd.2, fun a ha hra ↦
    huniq a (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ha, hra⟩)⟩

private noncomputable def glaisherEquiv {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    restricted m (¬ r ∣ ·) ≃ countRestricted m r :=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_coe]; exact card_restricted_eq_card_countRestricted m hr)

private lemma heq_sub_partition (P : ∀ m, m.Partition → Prop) {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    {p₁ : m₁.Partition} {p₂ : m₂.Partition} (hp : p₁.parts = p₂.parts) (h₁ : P m₁ p₁)
    (h₂ : P m₂ p₂) : HEq (⟨p₁, h₁⟩ : {p // P m₁ p}) (⟨p₂, h₂⟩ : {p // P m₂ p}) := by
  subst hm; exact heq_of_eq (Subtype.ext (_root_.Nat.Partition.ext hp))

private lemma addReplicate_hm (n u r k : ℕ) (h : u * (r * k) ≤ n) :
    (n - u * (r * k)) + (r * k) * u = n := by rw [show (r * k) * u = u * (r * k) by ring]; omega

private lemma divPart_hm (n u r k : ℕ) (h : u * (r * k) ≤ n) :
    (n - u * (r * k)) + u * (r * k) = n := by omega

private lemma divPart_fiber_mem_Icc {n r u : ℕ} (hu : 1 ≤ u) (hr : 1 ≤ r) {p : n.Partition}
    (hp : p ∈ divPartExactCount n r u) : uniqueDivPart p r / r ∈ Finset.Icc 1 (n / (u * r)) := by
  rw [mem_divPartExactCount] at hp
  obtain ⟨hmem, hdvd, _⟩ := uniqueDivPart_spec (mem_divPartFinset.mpr hp.1)
  have hsum_le : u * uniqueDivPart p r ≤ n := mul_le_of_le_count p (hp.2 _ hmem hdvd).symm.le
  refine Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (p.parts_pos hmem) hdvd) hr,
    (Nat.le_div_iff_mul_le (Nat.mul_pos hu hr)).mpr (by nlinarith [Nat.mul_div_cancel' hdvd])⟩

private lemma divPart_mul_le {n r u k : ℕ} (hu : 1 ≤ u) (hr : 1 ≤ r)
    (hk : k ∈ Finset.Icc 1 (n / (u * r))) : u * (r * k) ≤ n := by
  nlinarith [(Nat.le_div_iff_mul_le (Nat.mul_pos hu hr)).mp (Finset.mem_Icc.mp hk).2]

private lemma divPart_fiber_spec {n r u k : ℕ} {p : n.Partition}
    (hp : p ∈ divPartExactCount n r u) (hk : uniqueDivPart p r / r = k) :
    p.parts.count (r * k) = u ∧ ∀ a ∈ p.parts, r ∣ a → a = r * k := by
  have hp' := mem_divPartExactCount.mp hp
  obtain ⟨hmem, hdvd, huniq⟩ := uniqueDivPart_spec (mem_divPartFinset.mpr hp'.1)
  rw [show r * k = uniqueDivPart p r from hk ▸ Nat.mul_div_cancel' hdvd]
  exact ⟨hp'.2 _ hmem hdvd, huniq⟩

private lemma addReplicate_divPart_spec {n r u k : ℕ} (hu : 1 ≤ u) (hr : 1 ≤ r) (hk1 : 1 ≤ k)
    (hm : (n - u * (r * k)) + u * (r * k) = n) {μ : (n - u * (r * k)).Partition}
    (hμ : μ ∈ restricted (n - u * (r * k)) (¬ r ∣ ·)) :
    let p : n.Partition := addReplicate μ (Nat.mul_pos hr hk1) hm
    p.parts.toFinset.filter (r ∣ ·) = {r * k} ∧ p ∈ divPartExactCount n r u ∧
      uniqueDivPart p r / r = k ∧ p.parts.count (r * k) = u := by
  simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hμ
  let p : n.Partition := addReplicate μ (Nat.mul_pos hr hk1) hm
  have hnot : r * k ∉ μ.parts := fun hm' ↦ hμ (r * k) hm' (dvd_mul_right r k)
  have hfilt : p.parts.toFinset.filter (r ∣ ·) = {r * k} := by
    ext a; simp only [Finset.mem_filter, Multiset.mem_toFinset, Finset.mem_singleton, p,
      addReplicate, Multiset.mem_add, Multiset.mem_replicate]
    exact ⟨fun ⟨ha, hd⟩ ↦ ha.elim (fun haμ ↦ (hμ a haμ hd).elim) (·.2),
      fun h ↦ by subst h; exact ⟨Or.inr ⟨by omega, rfl⟩, dvd_mul_right r k⟩⟩
  have hcnt : p.parts.count (r * k) = u := by
    simp [p, addReplicate, Multiset.count_eq_zero.mpr hnot]
  refine ⟨hfilt, mem_divPartExactCount.mpr ⟨by rw [hfilt, Finset.card_singleton], fun a ha hd ↦ by
    have ha_mem : a ∈ p.parts.toFinset.filter (r ∣ ·) :=
      Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ha, hd⟩
    rw [hfilt, Finset.mem_singleton] at ha_mem; subst ha_mem; exact hcnt⟩,
    by rw [uniqueDivPart, hfilt, Finset.sum_singleton, id_eq, Nat.mul_div_right k hr], hcnt⟩

private def divPartSigmaEquiv {u r : ℕ} (hu : 1 ≤ u) (hr : 1 ≤ r) (n : ℕ) :
    divPartExactCount n r u ≃
      Σ k : Finset.Icc 1 (n / (u * r)), restricted (n - u * (r * k.1)) (¬ r ∣ ·) where
  toFun p :=
    let hk := divPart_fiber_mem_Icc hu hr p.2; let hspec := divPart_fiber_spec p.2 rfl
    have hm := divPart_hm n u r _ (divPart_mul_le hu hr hk)
    ⟨⟨uniqueDivPart p.1 r / r, hk⟩, ⟨removeReplicate p.1 hspec.1.symm.le hm, by
      simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and]
      intro a ha hdiv
      have ha_eq := hspec.2 a (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha) hdiv; subst ha_eq
      have h0 : (removeReplicate p.1 hspec.1.symm.le hm).parts.count
          (r * (uniqueDivPart p.1 r / r)) = 0 := by simp [removeReplicate, hspec.1]
      have := Multiset.count_pos.mpr ha; omega⟩⟩
  invFun x :=
    have hk := Finset.mem_Icc.mp x.1.2
    have hm := divPart_hm n u r x.1.1 (divPart_mul_le hu hr x.1.2)
    ⟨addReplicate x.2.1 (Nat.mul_pos hr hk.1) hm,
      (addReplicate_divPart_spec hu hr hk.1 hm x.2.2).2.1⟩
  left_inv p := Subtype.ext (_root_.Nat.Partition.ext (by
    dsimp only; simp only [addReplicate, removeReplicate]
    exact tsub_add_cancel_of_le (replicate_le_of_le_count (divPart_fiber_spec p.2 rfl).1.symm.le)))
  right_inv x := by
    rcases x with ⟨⟨k, hk⟩, ⟨μ, hμ⟩⟩; dsimp only
    have hm := divPart_hm n u r k (divPart_mul_le hu hr hk)
    have hk_eq := (addReplicate_divPart_spec hu hr (Finset.mem_Icc.mp hk).1 hm hμ).2.2.1
    refine Sigma.ext (Subtype.ext hk_eq) (heq_sub_partition (fun m p ↦ p ∈ restricted m (¬ r ∣ ·))
      (congrArg (fun t ↦ n - u * (r * t)) hk_eq) (by
        dsimp only [removeReplicate]; rw [hk_eq]; simp [addReplicate]) _ _)

private lemma card_divPartExactCount_eq_sum {n r u : ℕ} (hu : 1 ≤ u) (hr : 1 ≤ r) :
    #(divPartExactCount n r u) =
      ∑ k ∈ Finset.Icc 1 (n / (u * r)), #(restricted (n - u * (r * k)) (¬ r ∣ ·)) := by
  have h := Fintype.card_congr (divPartSigmaEquiv hu hr n)
  simp only [Fintype.card_coe, Fintype.card_sigma] at h
  rwa [Finset.sum_coe_sort (Finset.Icc 1 (n / (u * r)))
    fun k ↦ #(restricted (n - u * (r * k)) (¬ r ∣ ·))] at h

private def uniqueRepeatedPart {n : ℕ} (p : n.Partition) (r : ℕ) : ℕ :=
  (p.parts.toFinset.filter fun a ↦ r ≤ p.parts.count a).sum id

private lemma uniqueRepeatedPart_spec {n r : ℕ} {p : n.Partition}
    (hp : p ∈ repeatedPartFinset n r 1) :
    uniqueRepeatedPart p r ∈ p.parts ∧ r ≤ p.parts.count (uniqueRepeatedPart p r) ∧
      ∀ a ∈ p.parts, r ≤ p.parts.count a → a = uniqueRepeatedPart p r := by
  obtain ⟨hd, huniq⟩ := filter_card_eq_one_spec (mem_repeatedPartFinset.mp hp)
  simp only [Finset.mem_filter, Multiset.mem_toFinset] at hd
  exact ⟨hd.1, hd.2, fun a ha hra ↦
    huniq a (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ha, hra⟩)⟩

private lemma repeatedPart_fiber_mem_Icc {n r u : ℕ} (hu : 1 ≤ u) (hr : 2 ≤ r) {p : n.Partition}
    (hp : p ∈ repeatedPartExactVal n r u) : p.parts.count u / r ∈ Finset.Icc 1 (n / (u * r)) := by
  rw [mem_repeatedPartExactVal] at hp
  obtain ⟨hmem, hle, _⟩ := uniqueRepeatedPart_spec (mem_repeatedPartFinset.mpr hp.1)
  have hru : r ≤ p.parts.count u := hp.2 _ hmem hle ▸ hle
  refine Finset.mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr (by simpa),
    (Nat.le_div_iff_mul_le (Nat.mul_pos hu (by omega))).mpr ?_⟩
  have hle_n : p.parts.count u * u ≤ n := mul_le_of_le_count p (le_rfl : p.parts.count u ≤ _)
  nlinarith [Nat.div_mul_le_self (p.parts.count u) r]

private lemma repeatedPart_fiber_spec {n r u k : ℕ} (hr : 2 ≤ r) {p : n.Partition}
    (hp : p ∈ repeatedPartExactVal n r u) (hk : p.parts.count u / r = k) :
    r * k ≤ p.parts.count u ∧ p.parts.count u - r * k < r ∧
      ∀ a ∈ p.parts, a ≠ u → p.parts.count a < r := by
  rw [mem_repeatedPartExactVal] at hp
  have hdiv_le : r * k ≤ p.parts.count u := by rw [← hk, mul_comm]; exact Nat.div_mul_le_self _ r
  have hmod := Nat.div_add_mod' (p.parts.count u) r; rw [hk, mul_comm k r] at hmod
  have hlt := Nat.mod_lt (p.parts.count u) (by omega : 0 < r)
  exact ⟨hdiv_le, by omega, fun a ha hne ↦ by
    by_contra hge; push Not at hge; exact hne (hp.2 a ha hge)⟩

private lemma addReplicate_repeatedPart_spec {n r u k : ℕ} (hu : 1 ≤ u) (hr : 2 ≤ r)
    (hk1 : 1 ≤ k) (hm : (n - u * (r * k)) + (r * k) * u = n)
    {μ : (n - u * (r * k)).Partition} (hμ : μ ∈ countRestricted (n - u * (r * k)) r) :
    let p : n.Partition := addReplicate μ hu hm
    p ∈ repeatedPartExactVal n r u ∧ p.parts.count u / r = k := by
  simp only [countRestricted, Finset.mem_filter, Finset.mem_univ, true_and] at hμ
  let p : n.Partition := addReplicate μ hu hm
  have hμ_lt : ∀ a, μ.parts.count a < r := fun a ↦
    if ha : a ∈ μ.parts then hμ a ha else by rw [Multiset.count_eq_zero.mpr ha]; omega
  have hfilt : p.parts.toFinset.filter (fun a ↦ r ≤ p.parts.count a) = {u} := by
    ext a; simp only [Finset.mem_filter, Multiset.mem_toFinset, Finset.mem_singleton, p,
      addReplicate, Multiset.mem_add, Multiset.mem_replicate, Multiset.count_add,
      Multiset.count_replicate]
    refine ⟨fun ⟨_, hge⟩ ↦ by
      by_contra hne; have := hμ_lt a; simp only [Ne.symm hne, ↓reduceIte] at hge; omega, ?_⟩
    rintro rfl; refine ⟨Or.inr ⟨(Nat.mul_pos (by omega) hk1).ne', rfl⟩, ?_⟩
    simp only [↓reduceIte]; have hle : r ≤ r * k := Nat.le_mul_of_pos_right r hk1; omega
  refine ⟨mem_repeatedPartExactVal.mpr ⟨by rw [hfilt, Finset.card_singleton], fun a ha hge ↦ by
    have ha_mem : a ∈ p.parts.toFinset.filter fun b ↦ r ≤ p.parts.count b :=
      Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ha, hge⟩
    rwa [hfilt, Finset.mem_singleton] at ha_mem⟩, by
    have hcnt_u : p.parts.count u = μ.parts.count u + k * r := by simp [p, addReplicate, mul_comm]
    rw [hcnt_u, Nat.add_mul_div_right _ _ (by omega : 0 < r), Nat.div_eq_of_lt (hμ_lt u), zero_add]⟩

private def repeatedPartSigmaEquiv {u r : ℕ} (hu : 1 ≤ u) (hr : 2 ≤ r) (n : ℕ) :
    repeatedPartExactVal n r u ≃
      Σ k : Finset.Icc 1 (n / (u * r)), countRestricted (n - u * (r * k.1)) r where
  toFun q :=
    let hk := repeatedPart_fiber_mem_Icc hu hr q.2; let hspec := repeatedPart_fiber_spec hr q.2 rfl
    ⟨⟨q.1.parts.count u / r, hk⟩, ⟨removeReplicate q.1 hspec.1
      (addReplicate_hm n u r _ (divPart_mul_le hu (by omega) hk)), by
      simp only [countRestricted, Finset.mem_filter, Finset.mem_univ, true_and]
      intro a ha; by_cases hau : a = u
      · subst hau; simpa [removeReplicate] using hspec.2.1
      · simp only [removeReplicate, Multiset.count_sub, Multiset.count_replicate,
          Ne.symm hau, ↓reduceIte, Nat.sub_zero]
        exact hspec.2.2 a (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha) hau⟩⟩
  invFun x :=
    have hk := Finset.mem_Icc.mp x.1.2
    have hm := addReplicate_hm n u r x.1.1 (divPart_mul_le hu (by omega) x.1.2)
    ⟨addReplicate x.2.1 hu hm, (addReplicate_repeatedPart_spec hu hr hk.1 hm x.2.2).1⟩
  left_inv q := Subtype.ext (_root_.Nat.Partition.ext (by
    dsimp only; simp only [addReplicate, removeReplicate]
    exact tsub_add_cancel_of_le (replicate_le_of_le_count (repeatedPart_fiber_spec hr q.2 rfl).1)))
  right_inv x := by
    rcases x with ⟨⟨k, hk⟩, ⟨μ, hμ⟩⟩; dsimp only
    have hm := addReplicate_hm n u r k (divPart_mul_le hu (by omega) hk)
    have hk_eq := (addReplicate_repeatedPart_spec hu hr (Finset.mem_Icc.mp hk).1 hm hμ).2
    refine Sigma.ext (Subtype.ext hk_eq) (heq_sub_partition (fun m p ↦ p ∈ countRestricted m r)
      (congrArg (fun t ↦ n - u * (r * t)) hk_eq) (by
        dsimp only [removeReplicate]; rw [hk_eq]; simp [addReplicate]) _ _)

/-- Explicit combinatorial bijection between `divPartExactCount n r u` and
`repeatedPartExactVal n r u` for `u ≥ 1` and `r ≥ 2`: remove all `u` copies of the unique part
`r * k` divisible by `r`, apply Glaisher's bijection to the resulting `r`-regular partition, and
insert `r * k` copies of `u` (conversely, remove `k * r` copies of `u`, apply the inverse Glaisher
bijection, and insert `u` copies of `r * k`). -/
noncomputable def divPartExactCountEquiv {u r : ℕ} (hu : 1 ≤ u) (hr : 2 ≤ r) (n : ℕ) :
    divPartExactCount n r u ≃ repeatedPartExactVal n r u :=
  (divPartSigmaEquiv hu (by omega) n).trans
    ((Equiv.sigmaCongrRight fun (k : Finset.Icc 1 (n / (u * r))) ↦
        glaisherEquiv (by omega) (n - u * (r * k.1))).trans
      (repeatedPartSigmaEquiv hu hr n).symm)

@[simp]
theorem divPartExactCountEquiv_apply_count_div {u r n : ℕ} (hu : 1 ≤ u) (hr : 2 ≤ r)
    (p : divPartExactCount n r u) :
    (divPartExactCountEquiv hu hr n p).1.parts.count u / r =
      (p.1.parts.toFinset.filter (r ∣ ·)).sum id / r :=
  congrArg (fun x ↦ x.1.1) ((repeatedPartSigmaEquiv hu hr n).apply_symm_apply
    ((Equiv.sigmaCongrRight fun (k : Finset.Icc 1 (n / (u * r))) ↦
        glaisherEquiv (by omega) (n - u * (r * k.1)))
      (divPartSigmaEquiv hu (by omega) n p)))

@[simp]
theorem divPartExactCountEquiv_apply_filter_repeated {u r n : ℕ} (hu : 1 ≤ u) (hr : 2 ≤ r)
    (p : divPartExactCount n r u) :
    (divPartExactCountEquiv hu hr n p).1.parts.toFinset.filter
        (fun a ↦ r ≤ (divPartExactCountEquiv hu hr n p).1.parts.count a) = {u} := by
  have hmem := mem_repeatedPartExactVal.mp (divPartExactCountEquiv hu hr n p).2
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hmem.1
  have ha_mem : a ∈ (divPartExactCountEquiv hu hr n p).1.parts ∧
      r ≤ (divPartExactCountEquiv hu hr n p).1.parts.count a := by
    have := ha ▸ Finset.mem_singleton_self a; rwa [Finset.mem_filter, Multiset.mem_toFinset] at this
  rw [ha, hmem.2 a ha_mem.1 ha_mem.2]

private lemma divPartExactCountEquiv_symm_apply_spec {u r n : ℕ} (hu : 1 ≤ u) (hr : 2 ≤ r)
    (q : repeatedPartExactVal n r u) :
    ((divPartExactCountEquiv hu hr n).symm q).1.parts.toFinset.filter (r ∣ ·) =
        {r * (q.1.parts.count u / r)} ∧
      ((divPartExactCountEquiv hu hr n).symm q).1.parts.count
        (r * (q.1.parts.count u / r)) = u := by
  dsimp only [divPartExactCountEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.sigmaCongrRight, divPartSigmaEquiv, repeatedPartSigmaEquiv, Equiv.coe_fn_mk,
    Equiv.coe_fn_symm_mk]
  have hk := repeatedPart_fiber_mem_Icc hu hr q.2
  have hs := addReplicate_divPart_spec hu (by omega) (Finset.mem_Icc.mp hk).1
    (divPart_hm n u r _ (divPart_mul_le hu (by omega) hk))
    ((glaisherEquiv (r := r) (by omega) (n - u * (r * (q.1.parts.count u / r)))).symm
      (repeatedPartSigmaEquiv hu hr n q).2).2
  exact ⟨hs.1, hs.2.2.2⟩

@[simp]
theorem divPartExactCountEquiv_symm_apply_filter_div {u r n : ℕ} (hu : 1 ≤ u) (hr : 2 ≤ r)
    (q : repeatedPartExactVal n r u) :
    ((divPartExactCountEquiv hu hr n).symm q).1.parts.toFinset.filter (r ∣ ·) =
      {r * (q.1.parts.count u / r)} := (divPartExactCountEquiv_symm_apply_spec hu hr q).1

@[simp]
theorem divPartExactCountEquiv_symm_apply_count_div {u r n : ℕ} (hu : 1 ≤ u) (hr : 2 ≤ r)
    (q : repeatedPartExactVal n r u) :
    ((divPartExactCountEquiv hu hr n).symm q).1.parts.count (r * (q.1.parts.count u / r)) = u :=
  (divPartExactCountEquiv_symm_apply_spec hu hr q).2

/-- **Refined Franklin identity ($j = 1$)**: for `u ≥ 1`, `r ≥ 2`, and `n : ℕ`, the number of
partitions of `n` having a unique part size divisible by `r` repeated `u` times equals the number
of partitions of `n` having a unique part size occurring at least `r` times, with that part equal
to `u`. -/
theorem card_divPartExactCount_eq_card_repeatedPartExactVal {u r : ℕ} (hu : 1 ≤ u) (hr : 2 ≤ r)
    (n : ℕ) : #(divPartExactCount n r u) = #(repeatedPartExactVal n r u) := by
  rw [← Fintype.card_coe (divPartExactCount n r u),
    ← Fintype.card_coe (repeatedPartExactVal n r u)]
  exact Fintype.card_congr (divPartExactCountEquiv hu hr n)

private lemma card_divPartFinset_one_eq_sum (n r : ℕ) :
    #(divPartFinset n r 1) = ∑ u ∈ Finset.Icc 1 n, #(divPartExactCount n r u) := by
  rw [Finset.card_eq_sum_card_fiberwise (s := divPartFinset n r 1) (t := Finset.Icc 1 n)
    (f := fun p ↦ p.parts.count (uniqueDivPart p r)) (fun p hp ↦ by
      obtain ⟨hmem, _, _⟩ := uniqueDivPart_spec (Finset.mem_coe.mp hp)
      have hsum := mul_le_of_le_count p (le_rfl : p.parts.count (uniqueDivPart p r) ≤ _)
      have := p.parts_pos hmem
      exact Finset.mem_Icc.mpr ⟨Multiset.count_pos.mpr hmem, by nlinarith⟩)]
  exact Finset.sum_congr rfl fun u _ ↦ congrArg Finset.card (by
    ext p; simp only [Finset.mem_filter, mem_divPartFinset, mem_divPartExactCount]
    exact ⟨fun ⟨hp, h⟩ ↦ ⟨hp, fun a ha hd ↦
        (uniqueDivPart_spec (mem_divPartFinset.mpr hp)).2.2 a ha hd ▸ h⟩,
      fun ⟨hp, h⟩ ↦ let s := uniqueDivPart_spec (mem_divPartFinset.mpr hp); ⟨hp, h _ s.1 s.2.1⟩⟩)

private lemma card_repeatedPartFinset_one_eq_sum (n r : ℕ) :
    #(repeatedPartFinset n r 1) = ∑ u ∈ Finset.Icc 1 n, #(repeatedPartExactVal n r u) := by
  rw [Finset.card_eq_sum_card_fiberwise (s := repeatedPartFinset n r 1) (t := Finset.Icc 1 n)
    (f := fun p ↦ uniqueRepeatedPart p r) (fun p hp ↦ by
      obtain ⟨hmem, _, _⟩ := uniqueRepeatedPart_spec (Finset.mem_coe.mp hp)
      exact Finset.mem_Icc.mpr ⟨p.parts_pos hmem, p.le_of_mem_parts hmem⟩)]
  exact Finset.sum_congr rfl fun u _ ↦ congrArg Finset.card (by
    ext p; simp only [Finset.mem_filter, mem_repeatedPartFinset, mem_repeatedPartExactVal]
    exact ⟨fun ⟨hp, h⟩ ↦ ⟨hp, fun a ha hg ↦
        (uniqueRepeatedPart_spec (mem_repeatedPartFinset.mpr hp)).2.2 a ha hg ▸ h⟩,
      fun ⟨hp, h⟩ ↦
        let s := uniqueRepeatedPart_spec (mem_repeatedPartFinset.mpr hp); ⟨hp, h _ s.1 s.2.1⟩⟩)

/-- **Franklin's identity ($j = 1$)**: for `r ≥ 2` and `n : ℕ`, the number of partitions of `n`
with a unique part size divisible by `r` equals the number of partitions of `n` with a unique part
size occurring at least `r` times. -/
theorem card_divPartFinset_one_eq_card_repeatedPartFinset_one {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    #(divPartFinset n r 1) = #(repeatedPartFinset n r 1) := by
  rw [card_divPartFinset_one_eq_sum, card_repeatedPartFinset_one_eq_sum]
  exact Finset.sum_congr rfl fun u hu ↦
    card_divPartExactCount_eq_card_repeatedPartExactVal (Finset.mem_Icc.mp hu).1 hr n

private lemma card_filter_le_parts {n : ℕ} {M₁ M₂ : Multiset ℕ}
    (hpos₁ : ∀ x ∈ M₁, 0 < x) (hpos₂ : ∀ x ∈ M₂, 0 < x) (hsum : M₁.sum = M₂.sum) :
    #(Finset.univ.filter fun p : n.Partition ↦ M₁ ≤ p.parts) =
      #(Finset.univ.filter fun p : n.Partition ↦ M₂ ≤ p.parts) :=
  Finset.card_bij (fun p hp ↦ ⟨p.parts - M₁ + M₂, fun {x} hx ↦ (Multiset.mem_add.mp hx).elim
    (fun h ↦ p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) h)) (hpos₂ x), by
    have hle := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    rw [Multiset.sum_add, ← hsum, ← Multiset.sum_add, tsub_add_cancel_of_le hle, p.parts_sum]⟩)
    (fun _ _ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Multiset.le_iff_count]; simp)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ _root_.Nat.Partition.ext (by
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
      rw [← tsub_add_cancel_of_le h1,
        add_right_cancel (congrArg _root_.Nat.Partition.parts heq),
        tsub_add_cancel_of_le h2]))
    (fun q hq ↦ by
      have hq' := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
      refine ⟨⟨q.parts - M₂ + M₁, fun {x} hx ↦ (Multiset.mem_add.mp hx).elim
        (fun h ↦ q.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) h)) (hpos₁ x), by
        rw [Multiset.sum_add, hsum, ← Multiset.sum_add, tsub_add_cancel_of_le hq', q.parts_sum]⟩,
        Finset.mem_coe.mpr (by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Multiset.le_iff_count]; simp),
        _root_.Nat.Partition.ext (by
          dsimp only; rw [add_tsub_cancel_right, tsub_add_cancel_of_le hq'])⟩)

private lemma sum_powersetCard_card_filter_subset {n : ℕ}
    (f : n.Partition → Finset ℕ) (hf : ∀ p, f p ⊆ Finset.Icc 1 n) (m : ℕ) :
    (∑ S ∈ (Finset.Icc 1 n).powersetCard m, #(Finset.univ.filter fun p : n.Partition ↦ S ⊆ f p)) =
      ∑ j ∈ Finset.range (n + 1),
        #(Finset.univ.filter fun p : n.Partition ↦ #(f p) = j) * j.choose m := by
  have hrow : ∀ p : n.Partition,
      (∑ S ∈ (Finset.Icc 1 n).powersetCard m, if S ⊆ f p then 1 else 0) = (#(f p)).choose m :=
    fun p ↦ by rw [← Finset.card_filter, show ((Finset.Icc 1 n).powersetCard m).filter (· ⊆ f p) =
      (f p).powersetCard m by
        ext S; simp only [Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨fun ⟨⟨_, hc⟩, hs⟩ ↦ ⟨hs, hc⟩, fun ⟨hs, hc⟩ ↦ ⟨⟨hs.trans (hf p), hc⟩, hs⟩⟩,
      Finset.card_powersetCard]
  conv_lhs => arg 2; ext S; rw [Finset.card_filter]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun p _ ↦ hrow p, ← Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset n.Partition)) (t := Finset.range (n + 1)) (g := fun p ↦ #(f p))
    (fun p _ ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Finset.card_le_card (hf p)).trans (by simp)))))
    (fun p ↦ (#(f p)).choose m)]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2],
      Finset.sum_const, smul_eq_mul]

private lemma eq_of_sum_choose_eq {n : ℕ} {a b : ℕ → ℕ}
    (hmom : ∀ m, ∑ k ∈ Finset.range (n + 1), a k * k.choose m =
      ∑ k ∈ Finset.range (n + 1), b k * k.choose m) : ∀ k ≤ n, a k = b k := by
  suffices ∀ d k, k ≤ n → n - k = d → a k = b k from fun k hk ↦ this (n - k) k hk rfl
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro k hk hd
    have hk_mem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have heq := hmom k
    rw [← Finset.add_sum_erase _ _ hk_mem, ← Finset.add_sum_erase _ _ hk_mem] at heq
    have hrest : ∑ x ∈ (Finset.range (n + 1)).erase k, a x * x.choose k =
        ∑ x ∈ (Finset.range (n + 1)).erase k, b x * x.choose k := Finset.sum_congr rfl fun x hx ↦ by
      rw [Finset.mem_erase, Finset.mem_range] at hx
      rcases lt_or_gt_of_ne hx.1 with hlt | hgt
      · simp [Nat.choose_eq_zero_of_lt hlt]
      · rw [ih (n - x) (by omega) x (by omega) rfl]
    rw [hrest, Nat.choose_self, mul_one, mul_one] at heq; exact Nat.add_right_cancel heq

/-- **Franklin's identity**: for every `r ≥ 2`, `n : ℕ`, and `j : ℕ`, the number of partitions of
`n` having exactly `j` distinct part sizes divisible by `r` equals the number of partitions of `n`
having exactly `j` distinct part sizes occurring at least `r` times. -/
theorem card_divPartFinset_eq_card_repeatedPartFinset {r : ℕ} (hr : 2 ≤ r) (n j : ℕ) :
    #(divPartFinset n r j) = #(repeatedPartFinset n r j) := by
  let A : n.Partition → Finset ℕ := fun p ↦ (p.parts.toFinset.filter (r ∣ ·)).image (· / r)
  let B : n.Partition → Finset ℕ := fun p ↦ p.parts.toFinset.filter fun k ↦ r ≤ p.parts.count k
  have hA_sub : ∀ p, A p ⊆ Finset.Icc 1 n := fun p k hk ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_filter, Multiset.mem_toFinset] at ha
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (p.parts_pos ha.1) ha.2) (by omega),
      (Nat.div_le_self a r).trans (p.le_of_mem_parts ha.1)⟩
  have hB_sub : ∀ p, B p ⊆ Finset.Icc 1 n := fun p k hk ↦ by
    have hk' := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hk).1
    exact Finset.mem_Icc.mpr ⟨p.parts_pos hk', p.le_of_mem_parts hk'⟩
  have hA_card : ∀ p, #(A p) = #(p.parts.toFinset.filter (r ∣ ·)) := fun p ↦
    Finset.card_image_of_injOn fun a ha b hb hab ↦ by
      rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2, hab,
        Nat.mul_div_cancel' (Finset.mem_filter.mp hb).2]
  have hmom : ∀ m, ∑ k ∈ Finset.range (n + 1), #(divPartFinset n r k) * k.choose m =
      ∑ k ∈ Finset.range (n + 1), #(repeatedPartFinset n r k) * k.choose m := fun m ↦ by
    have hS : ∀ S ∈ (Finset.Icc 1 n).powersetCard m,
        #(Finset.univ.filter fun p : n.Partition ↦ S ⊆ A p) =
          #(Finset.univ.filter fun p : n.Partition ↦ S ⊆ B p) := fun S hS ↦ by
      have hSI := (Finset.mem_powersetCard.mp hS).1
      let M₁ : Multiset ℕ := S.val.map (r * ·)
      let M₂ : Multiset ℕ := S.val.bind (Multiset.replicate r)
      have hsub₁ : ∀ p : n.Partition, S ⊆ A p ↔ M₁ ≤ p.parts := fun p ↦ by
        rw [Multiset.le_iff_subset
          (S.nodup.map fun a b h ↦ Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) h)]
        refine ⟨fun hs x hx ↦ ?_, fun hs k hk ↦ Finset.mem_image.mpr ⟨r * k, Finset.mem_filter.mpr
          ⟨Multiset.mem_toFinset.mpr (hs (Multiset.mem_map.mpr ⟨k, hk, rfl⟩)), dvd_mul_right r k⟩,
          Nat.mul_div_right k (by omega)⟩⟩
        obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hx
        obtain ⟨a, ha, hak⟩ := Finset.mem_image.mp (hs hk)
        rw [Finset.mem_filter, Multiset.mem_toFinset] at ha
        rw [← hak, Nat.mul_div_cancel' ha.2]; exact ha.1
      have hsub₂ : ∀ p : n.Partition, S ⊆ B p ↔ M₂ ≤ p.parts := fun p ↦ by
        have hcnt : ∀ x, M₂.count x = if x ∈ S then r else 0 := fun x ↦ by
          change (S.val.bind (Multiset.replicate r)).count x = _; rw [Multiset.count_bind]
          change (∑ b ∈ S, (Multiset.replicate r b).count x) = _
          simp [Multiset.count_replicate, Finset.sum_ite_eq']
        rw [Multiset.le_iff_count]; simp_rw [hcnt]
        refine ⟨fun hs x ↦ ?_, fun hle k hk ↦ Finset.mem_filter.mpr
          ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by
            have hk' : r ≤ p.parts.count k := by simpa [hk] using hle k
            omega)), by simpa [hk] using hle k⟩⟩
        · split_ifs with hx
          · exact (Finset.mem_filter.mp (hs hx)).2
          · exact Nat.zero_le _
      simp_rw [hsub₁, hsub₂]; exact card_filter_le_parts
        (fun x hx ↦ by obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hx
                       exact Nat.mul_pos (by omega) (Finset.mem_Icc.mp (hSI hk)).1)
        (fun x hx ↦ by obtain ⟨k, hk, hxk⟩ := Multiset.mem_bind.mp hx
                       exact (Multiset.mem_replicate.mp hxk).2 ▸ (Finset.mem_Icc.mp (hSI hk)).1)
        (by simp [M₁, M₂, Multiset.sum_bind, Multiset.sum_replicate, smul_eq_mul])
    have h1 := sum_powersetCard_card_filter_subset A hA_sub m
    have h2 := sum_powersetCard_card_filter_subset B hB_sub m
    simp_rw [show ∀ k, Finset.univ.filter (fun p : n.Partition ↦ #(A p) = k) =
      divPartFinset n r k from fun k ↦ by ext p; simp [hA_card],
      show ∀ k, Finset.univ.filter (fun p : n.Partition ↦ #(B p) = k) =
        repeatedPartFinset n r k from fun _ ↦ rfl] at h1 h2
    rw [← h1, ← h2]; exact Finset.sum_congr rfl hS
  rcases le_or_gt j n with hj | hj
  · exact eq_of_sum_choose_eq hmom j hj
  · have h1 : divPartFinset n r j = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
      have hc := (Finset.card_le_card (hA_sub p)).trans (by simp : #(Finset.Icc 1 n) ≤ n)
      rw [hA_card, mem_divPartFinset.mp hp] at hc; omega
    have h2 : repeatedPartFinset n r j = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
      have hc := (Finset.card_le_card (hB_sub p)).trans (by simp : #(Finset.Icc 1 n) ≤ n)
      rw [mem_repeatedPartFinset.mp hp] at hc; omega
    rw [h1, h2]

/-! ### Section 3: Andrews's Beck-Type Companion Identity -/

/-- The total number of parts across all partitions of `n` into odd parts. -/
@[expose] def sumOddsPartsCard (n : ℕ) : ℕ :=
  ∑ p ∈ odds n, p.parts.card

/-- Definitional unfolding of `Nat.Partition.sumOddsPartsCard`. -/
theorem sumOddsPartsCard_def (n : ℕ) :
    sumOddsPartsCard n = ∑ p ∈ odds n, p.parts.card :=
  rfl

/-- The total number of parts across all partitions of `n` into distinct parts. -/
@[expose] def sumDistinctsPartsCard (n : ℕ) : ℕ :=
  ∑ p ∈ distincts n, p.parts.card

/-- Definitional unfolding of `Nat.Partition.sumDistinctsPartsCard`. -/
theorem sumDistinctsPartsCard_def (n : ℕ) :
    sumDistinctsPartsCard n = ∑ p ∈ distincts n, p.parts.card :=
  rfl

private lemma card_parts_eq_sum_Icc {n : ℕ} (p : n.Partition) :
    p.parts.card = ∑ d ∈ Finset.Icc 1 n, p.parts.count d := by
  rw [← Multiset.toFinset_sum_count_eq p.parts]
  exact Finset.sum_subset (fun a ha ↦ Finset.mem_Icc.mpr
    ⟨p.parts_pos (Multiset.mem_toFinset.mp ha), p.le_of_mem_parts (Multiset.mem_toFinset.mp ha)⟩)
    fun d _ hd ↦ Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hd)

private lemma sumOddsPartsCard_eq_double_sum (n : ℕ) :
    sumOddsPartsCard n = ∑ d ∈ (Finset.Icc 1 n).filter (¬ Even ·),
      ∑ k ∈ Finset.Icc 1 (n / d), #(odds (n - k * d)) := by
  have hrow : ∀ p ∈ odds n,
      p.parts.card = ∑ d ∈ (Finset.Icc 1 n).filter (¬ Even ·), p.parts.count d := fun p hp ↦ by
    simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [card_parts_eq_sum_Icc, Finset.sum_filter]; refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases hd : Even d
    · simp [hd, Multiset.count_eq_zero.mpr fun hmem ↦ hp d hmem hd]
    · simp [hd]
  rw [sumOddsPartsCard_def, Finset.sum_congr rfl hrow, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hd; obtain ⟨⟨hd1, _⟩, hd_odd⟩ := hd
  have hcnt : ∀ p : n.Partition, p.parts.count d =
      ∑ k ∈ Finset.Icc 1 (n / d), if k ≤ p.parts.count d then 1 else 0 := fun p ↦ by
    have hle : p.parts.count d ≤ n / d :=
      (Nat.le_div_iff_mul_le hd1).mpr (mul_le_of_le_count p le_rfl)
    rw [← Finset.sum_filter, show (Finset.Icc 1 (n / d)).filter (· ≤ p.parts.count d) =
        Finset.Icc 1 (p.parts.count d) by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega,
      Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]; omega
  rw [Finset.sum_congr rfl fun p _ ↦ hcnt p, Finset.sum_comm,
    Finset.sum_congr rfl fun k _ ↦ (Finset.card_filter _ _).symm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hm : (n - k * d) + k * d = n := by
    have := (Nat.le_div_iff_mul_le hd1).mp (Finset.mem_Icc.mp hk).2; omega
  exact Finset.card_bij
    (fun p hp ↦ removeReplicate p (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2 hm)
    (fun p hp ↦ by
      have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp' ⊢
      exact fun a ha ↦ hp'.1 a (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha))
    (fun _ _ _ _ heq ↦ removeReplicate_inj _ _ hm heq) (fun q hq ↦ by
      simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨addReplicate q hd1 hm, Finset.mem_coe.mpr (by
        simp only [Finset.mem_filter, odds, restricted, Finset.mem_univ, true_and, addReplicate,
          Multiset.mem_add, Multiset.mem_replicate, Multiset.count_add, Multiset.count_replicate,
          ↓reduceIte]
        exact ⟨fun a ha ↦ ha.elim (hq a) (fun ⟨_, rfl⟩ ↦ hd_odd), Nat.le_add_left k _⟩),
        removeReplicate_addReplicate q hd1 hm _⟩)

private lemma card_distincts_mem_add {n' m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n') :
    #((distincts n').filter fun p ↦ m ∈ p.parts) +
        #((distincts (n' - m)).filter fun q ↦ m ∈ q.parts) = #(distincts (n' - m)) := by
  rw [show #((distincts n').filter fun p ↦ m ∈ p.parts) =
      #((distincts (n' - m)).filter fun q ↦ m ∉ q.parts) from Finset.card_bij
    (fun p hp ↦ partitionWithPartEquiv hm1 hmn ⟨p, (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2⟩)
    (fun p hp ↦ by
      have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      simp only [distincts, Finset.mem_filter, Finset.mem_univ, true_and,
        partitionWithPartEquiv_apply_parts] at hp' ⊢
      exact ⟨hp'.1.erase m, Multiset.Nodup.notMem_erase hp'.1⟩)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ _root_.Nat.Partition.ext (by
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
      have hp := congrArg _root_.Nat.Partition.parts heq
      simp only [partitionWithPartEquiv_apply_parts] at hp
      rw [← Multiset.cons_erase h1, hp, Multiset.cons_erase h2]))
    (fun q hq ↦ by
      have hq' := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      simp only [distincts, Finset.mem_filter, Finset.mem_univ, true_and] at hq'
      let p := (partitionWithPartEquiv hm1 hmn).symm q
      refine ⟨p.1, Finset.mem_coe.mpr (by
        simp only [Finset.mem_filter, distincts, Finset.mem_univ, true_and, p,
          partitionWithPartEquiv_symm_apply_parts, Multiset.nodup_cons, Multiset.mem_cons,
          true_or, and_true]; exact ⟨hq'.2, hq'.1⟩), _root_.Nat.Partition.ext (by simp [p])⟩),
    add_comm]
  exact Finset.card_filter_add_card_filter_not (s := distincts (n' - m)) (fun q ↦ m ∈ q.parts)

private lemma card_distincts_mem_eq_alt_sum (n' m : ℕ) (hm : 1 ≤ m) :
    (#((distincts n').filter fun p ↦ m ∈ p.parts) : ℤ) =
      ∑ k ∈ Finset.Icc 1 (n' / m), (-1 : ℤ) ^ (k - 1) * (#(distincts (n' - k * m)) : ℤ) := by
  induction n' using Nat.strong_induction_on with
  | ind n' ih =>
    rcases lt_or_ge n' m with hlt | hle
    · rw [show (distincts n').filter (fun p ↦ m ∈ p.parts) = ∅ by
        ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ hmem; have := p.le_of_mem_parts hmem; omega, Nat.div_eq_of_lt hlt]; simp
    · have hih := ih (n' - m) (by omega)
      have hadd_z : (#((distincts n').filter fun p ↦ m ∈ p.parts) : ℤ) +
          (#((distincts (n' - m)).filter fun q ↦ m ∈ q.parts) : ℤ) =
          (#(distincts (n' - m)) : ℤ) := by exact_mod_cast card_distincts_mem_add hm hle
      have hsum_split : ∑ k ∈ Finset.Icc 1 ((n' - m) / m + 1),
          (-1 : ℤ) ^ (k - 1) * (#(distincts (n' - k * m)) : ℤ) =
            (#(distincts (n' - m)) : ℤ) - ∑ k ∈ Finset.Icc 1 ((n' - m) / m),
              (-1 : ℤ) ^ (k - 1) * (#(distincts ((n' - m) - k * m)) : ℤ) := by
        rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one,
          Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_add_of_pos_left (Nat.zero_lt_succ _))]
        simp only [Nat.sub_self, pow_zero, one_mul]
        rw [show ∑ k ∈ Finset.Ico 2 ((n' - m) / m + 2),
            (-1 : ℤ) ^ (k - 1) * (#(distincts (n' - k * m)) : ℤ) =
              -∑ j ∈ Finset.Icc 1 ((n' - m) / m),
                  (-1 : ℤ) ^ (j - 1) * (#(distincts ((n' - m) - j * m)) : ℤ) by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij' (fun k _ ↦ k - 1) (fun j _ ↦ j + 1)
            (fun k hk ↦ by rw [Finset.mem_Ico] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (fun j hj ↦ by rw [Finset.mem_Icc] at hj; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
            (fun k hk ↦ by rw [Finset.mem_Ico] at hk; omega) (fun _ _ ↦ by omega) (fun k hk ↦ ?_)
          rw [Finset.mem_Ico] at hk
          rw [show (-1 : ℤ) ^ (k - 1) = -((-1 : ℤ) ^ (k - 2)) by
              rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]; ring,
            show n' - k * m = (n' - m) - (k - 1) * m by
              rw [show k * m = (k - 1 + 1) * m by congr 1; omega, Nat.add_mul, Nat.one_mul]; omega]
          simp only [show k - 1 - 1 = k - 2 by omega]; ring, one_mul]; ring
      rw [show n' / m = (n' - m) / m + 1 by
        rw [← Nat.sub_add_cancel hle, Nat.add_div_right _ hm, Nat.sub_add_cancel hle],
        hsum_split, ← hih]; omega

private lemma sumDistinctsPartsCard_eq_double_sum (n : ℕ) :
    (sumDistinctsPartsCard n : ℤ) = ∑ m ∈ Finset.Icc 1 n,
      ∑ k ∈ Finset.Icc 1 (n / m), (-1 : ℤ) ^ (k - 1) * (#(odds (n - k * m)) : ℤ) := by
  have hrow : ∀ p ∈ distincts n,
      p.parts.card = ∑ m ∈ Finset.Icc 1 n, if m ∈ p.parts then 1 else 0 := fun p hp ↦ by
    simp only [distincts, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [card_parts_eq_sum_Icc]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs with hm
    · exact Multiset.count_eq_one_of_mem hp hm
    · exact Multiset.count_eq_zero.mpr hm
  rw [show sumDistinctsPartsCard n =
      ∑ m ∈ Finset.Icc 1 n, #((distincts n).filter fun p ↦ m ∈ p.parts) by
    rw [sumDistinctsPartsCard_def, Finset.sum_congr rfl hrow, Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ (Finset.card_filter _ _).symm, Nat.cast_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [card_distincts_mem_eq_alt_sum n m (Finset.mem_Icc.mp hm).1]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [card_odds_eq_card_distincts]

private lemma sum_Icc_div_eq_sum_pair {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → ℕ → α) :
    ∑ x ∈ Finset.Icc 1 n, ∑ y ∈ Finset.Icc 1 (n / x), f x y =
      ∑ xy ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun xy ↦ xy.1 * xy.2 ≤ n),
        f xy.1 xy.2 := by
  rw [Finset.sum_filter, Finset.sum_product]; refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx1 := (Finset.mem_Icc.mp hx).1; rw [← Finset.sum_filter]; congr 1; ext y
  simp only [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨hy1, hyn⟩ ↦ ?_, fun ⟨⟨hy1, _⟩, hxy⟩ ↦
    ⟨hy1, (Nat.le_div_iff_mul_le hx1).mpr (by linarith [show y * x = x * y by ring])⟩⟩
  have hxy : x * y ≤ n := by
    linarith [(Nat.le_div_iff_mul_le hx1).mp hyn, show x * y = y * x by ring]
  exact ⟨⟨hy1, by nlinarith⟩, hxy⟩

private lemma andrews_beck_diff_eq_sum_even (n : ℕ) :
    (sumOddsPartsCard n : ℤ) - (sumDistinctsPartsCard n : ℤ) =
      ((∑ xy ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
          (fun xy ↦ xy.1 * xy.2 ≤ n ∧ Even xy.1), #(odds (n - xy.1 * xy.2)) : ℕ) : ℤ) := by
  let S := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun xy ↦ xy.1 * xy.2 ≤ n
  have hodds : (sumOddsPartsCard n : ℤ) =
      ∑ xy ∈ S.filter (fun xy ↦ ¬ Even xy.1), (#(odds (n - xy.1 * xy.2)) : ℤ) := by
    rw [show sumOddsPartsCard n =
        ∑ xy ∈ S.filter (fun xy ↦ ¬ Even xy.1), #(odds (n - xy.1 * xy.2)) by
      rw [sumOddsPartsCard_eq_double_sum, Finset.sum_filter, show
          (∑ d ∈ Finset.Icc 1 n, if ¬ Even d then
            ∑ k ∈ Finset.Icc 1 (n / d), #(odds (n - k * d)) else 0) =
          ∑ x ∈ Finset.Icc 1 n, ∑ y ∈ Finset.Icc 1 (n / x),
            if ¬ Even x then #(odds (n - x * y)) else 0 from
        Finset.sum_congr rfl fun x _ ↦ by
          by_cases hx : Even x
          · simp [hx]
          · simp only [hx, not_false_eq_true, ↓reduceIte]
            exact Finset.sum_congr rfl fun y _ ↦ by rw [Nat.mul_comm],
        sum_Icc_div_eq_sum_pair, ← Finset.sum_filter], Nat.cast_sum]
  have hdist : (sumDistinctsPartsCard n : ℤ) =
      ∑ xy ∈ S, (-1 : ℤ) ^ (xy.1 - 1) * (#(odds (n - xy.1 * xy.2)) : ℤ) := by
    rw [sumDistinctsPartsCard_eq_double_sum, sum_Icc_div_eq_sum_pair]
    refine Finset.sum_bij (fun xy _ ↦ (xy.2, xy.1))
      (fun xy hxy ↦ by simp only [S, Finset.mem_filter, Finset.mem_product] at hxy ⊢
                       exact ⟨⟨hxy.1.2, hxy.1.1⟩, by simpa [mul_comm] using hxy.2⟩)
      (fun _ _ _ _ h ↦ by ext <;> simp_all)
      (fun yx hyx ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_product] at hyx ⊢
        exact ⟨(yx.2, yx.1), ⟨⟨hyx.1.2, hyx.1.1⟩, by simpa [mul_comm] using hyx.2⟩, rfl⟩)
      (fun xy _ ↦ by rw [Nat.mul_comm])
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun xy ↦ ¬ Even xy.1)
    (fun xy ↦ (-1 : ℤ) ^ (xy.1 - 1) * (#(odds (n - xy.1 * xy.2)) : ℤ))
  rw [show ∑ xy ∈ S.filter (fun xy ↦ ¬ Even xy.1),
      (-1 : ℤ) ^ (xy.1 - 1) * (#(odds (n - xy.1 * xy.2)) : ℤ) = (sumOddsPartsCard n : ℤ) by
    rw [hodds]; refine Finset.sum_congr rfl fun xy hxy ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hxy
    obtain ⟨t, _⟩ := Nat.not_even_iff_odd.mp hxy.2; rw [Even.neg_one_pow ⟨t, by omega⟩, one_mul],
    show ∑ xy ∈ S.filter (fun xy ↦ ¬ ¬ Even xy.1),
      (-1 : ℤ) ^ (xy.1 - 1) * (#(odds (n - xy.1 * xy.2)) : ℤ) =
        -((∑ xy ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
          (fun xy ↦ xy.1 * xy.2 ≤ n ∧ Even xy.1), #(odds (n - xy.1 * xy.2)) : ℕ) : ℤ) by
    rw [Nat.cast_sum, ← Finset.sum_neg_distrib, show S.filter (fun xy ↦ ¬ ¬ Even xy.1) =
        (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun xy ↦ xy.1 * xy.2 ≤ n ∧ Even xy.1) by
      ext xy; simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]; tauto]
    refine Finset.sum_congr rfl fun xy hxy ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hxy
    obtain ⟨t, _⟩ := hxy.2.2; rw [Odd.neg_one_pow ⟨t - 1, by omega⟩]; ring, ← hdist] at hsplit
  omega

private lemma sum_even_eq_card_divPartFinset (n : ℕ) :
    ∑ xy ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun xy ↦ xy.1 * xy.2 ≤ n ∧ Even xy.1),
        #(odds (n - xy.1 * xy.2)) = #(divPartFinset n 2 1) := by
  rw [Finset.sum_filter, Finset.sum_product_right, card_divPartFinset_one_eq_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  obtain ⟨hu1, _⟩ := Finset.mem_Icc.mp hu; rw [← Finset.sum_filter]
  rw [show ∑ x ∈ (Finset.Icc 1 n).filter (fun x ↦ x * u ≤ n ∧ Even x), #(odds (n - x * u)) =
      ∑ k ∈ Finset.Icc 1 (n / (u * 2)), #(restricted (n - u * (2 * k)) (¬ 2 ∣ ·)) from
    Finset.sum_bij' (fun x _ ↦ x / 2) (fun k _ ↦ 2 * k)
      (fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hx
        obtain ⟨t, _⟩ := hx.2.2; have hx2 : x / 2 * 2 = x := by omega
        exact Finset.mem_Icc.mpr ⟨by omega,
          (Nat.le_div_iff_mul_le (by omega : 0 < u * 2)).mpr (by nlinarith [hx.2.1, hx2])⟩)
      (fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
        have hm : 2 * k * u ≤ n := by
          nlinarith [(Nat.le_div_iff_mul_le (by omega : 0 < u * 2)).mp hk.2]
        exact ⟨⟨by omega, by nlinarith⟩, hm, ⟨k, by ring⟩⟩)
      (fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hx; obtain ⟨t, _⟩ := hx.2.2; omega)
      (fun _ _ ↦ by omega)
      (fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hx; obtain ⟨t, _⟩ := hx.2.2
        rw [show u * (2 * (x / 2)) = (2 * (x / 2)) * u by ring, show 2 * (x / 2) = x by omega,
          ← divPartFinset_two_zero_eq_odds, divPartFinset_zero_eq_restricted]),
    card_divPartExactCount_eq_sum hu1 (by omega : 1 ≤ 2)]

/-- **Andrews's Beck-type inequality**: the total number of parts in all partitions of `n` into
distinct parts is at most the total number of parts in all partitions of `n` into odd parts. -/
theorem sumDistinctsPartsCard_le_sumOddsPartsCard (n : ℕ) :
    sumDistinctsPartsCard n ≤ sumOddsPartsCard n := by
  have := andrews_beck_diff_eq_sum_even n; omega

/-- **Andrews's Beck-type identity (natural-number form)**: the excess of the total number of
parts in all partitions of `n` into odd parts over the total number of parts in all partitions of
`n` into distinct parts equals `#(divPartFinset n 2 1)`. -/
theorem andrews_beck_identity_nat (n : ℕ) :
    sumOddsPartsCard n - sumDistinctsPartsCard n = #(divPartFinset n 2 1) := by
  have h := andrews_beck_diff_eq_sum_even n; rw [sum_even_eq_card_divPartFinset] at h; omega

/-- **Andrews's Beck-type identity**: for every `n : ℕ`, the difference `a(n) - b(n)` between
the total number of parts in all partitions of `n` into odd parts and into distinct parts equals
both `#(divPartFinset n 2 1)` and `#(repeatedPartFinset n 2 1)`. -/
theorem andrews_beck_identity (n : ℕ) :
    (sumOddsPartsCard n : ℤ) - (sumDistinctsPartsCard n : ℤ) = (#(divPartFinset n 2 1) : ℤ) ∧
    (sumOddsPartsCard n : ℤ) - (sumDistinctsPartsCard n : ℤ) =
      (#(repeatedPartFinset n 2 1) : ℤ) := by
  have h1 : (sumOddsPartsCard n : ℤ) - (sumDistinctsPartsCard n : ℤ) =
      (#(divPartFinset n 2 1) : ℤ) := by
    have h := andrews_beck_diff_eq_sum_even n; rwa [sum_even_eq_card_divPartFinset] at h
  exact ⟨h1, h1.trans (congrArg Nat.cast
    (card_divPartFinset_one_eq_card_repeatedPartFinset_one (by omega) n))⟩

/-! ### Section 4: Concrete Non-Vacuity Witnesses -/

private lemma card_distincts_two : #(distincts 2) = 1 := by
  rw [show distincts 2 = {indiscrete 2} by
    ext p; simp only [distincts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hnodup ↦ _root_.Nat.Partition.ext ?_, fun h ↦ by subst h; simp [indiscrete_parts]⟩
    by_cases h2 : 2 ∈ p.parts
    · have h0 : p.parts.erase 2 = 0 := Multiset.eq_zero_of_forall_notMem fun a ha ↦ by
        have := p.parts_pos (Multiset.mem_of_mem_erase ha); have := Multiset.le_sum_of_mem ha
        have := p.parts_sum; rw [← Multiset.cons_erase h2, Multiset.sum_cons] at this; omega
      rw [← Multiset.cons_erase h2, h0, indiscrete_parts (by decide)]; rfl
    · exfalso
      have hle : p.parts ≤ {1} := Multiset.le_iff_count.mpr fun a ↦ by
        by_cases ha : a ∈ p.parts
        · have h1 : a = 1 := by
            have := p.parts_pos ha; have := p.le_of_mem_parts ha
            have hne : a ≠ 2 := fun h ↦ h2 (h ▸ ha)
            omega
          subst h1
          simpa using Multiset.nodup_iff_count_le_one.mp hnodup 1
        · simp [Multiset.count_eq_zero.mpr ha]
      obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hle
      have hsum : p.parts.sum + t.sum = ({1} : Multiset ℕ).sum := by
        rw [← Multiset.sum_add, ← ht]
      rw [p.parts_sum, Multiset.sum_singleton] at hsum
      omega]
  simp

private lemma card_divPartExactCount_four_two_one : #(divPartExactCount 4 2 1) = 2 := by
  rw [card_divPartExactCount_eq_sum (by omega : 1 ≤ 1) (by omega : 1 ≤ 2),
    show Finset.Icc 1 (4 / (1 * 2)) = {1, 2} by decide, Finset.sum_pair (by decide),
    ← divPartFinset_zero_eq_restricted, divPartFinset_two_zero_eq_odds,
    ← divPartFinset_zero_eq_restricted, divPartFinset_two_zero_eq_odds,
    show 4 - 1 * (2 * 1) = 2 from rfl, show 4 - 1 * (2 * 2) = 0 from rfl,
    card_odds_eq_card_distincts 2, card_odds_eq_card_distincts 0, card_distincts_two,
    show #(distincts 0) = 1 by rw [show distincts 0 = Finset.univ by ext p; simp [distincts]]; simp]

/-- Concrete non-vacuity and separation witnesses at `n = 4` and `n = 6`: both sides of the
refined Franklin identity and Andrews's identity are strictly positive at `n = 4`, while explicit
partitions of `6` distinguish `divPartFinset 6 2 1` from `repeatedPartFinset 6 2 1`. -/
theorem franklin_beck_witnesses :
    #(divPartExactCount 4 2 1) = 2 ∧ #(repeatedPartExactVal 4 2 1) = 2 ∧
    sumDistinctsPartsCard 4 < sumOddsPartsCard 4 ∧
    (ofSums 6 {6} (by simp) ∈ divPartFinset 6 2 1 ∧
      ofSums 6 {6} (by simp) ∉ repeatedPartFinset 6 2 1) ∧
    (ofSums 6 {3, 3} (by simp) ∈ repeatedPartFinset 6 2 1 ∧
      ofSums 6 {3, 3} (by simp) ∉ divPartFinset 6 2 1) ∧
    (ofSums 6 {2, 2, 2} (by simp) ∈ divPartExactCount 6 2 3 ∧
      ofSums 6 {2, 2, 2} (by simp) ∈ repeatedPartExactVal 6 2 2) := by
  have hc1 := card_divPartExactCount_four_two_one
  have hc2 : #(repeatedPartExactVal 4 2 1) = 2 := by
    rw [← card_divPartExactCount_eq_card_repeatedPartExactVal (by omega) (by omega) 4, hc1]
  have hlt : sumDistinctsPartsCard 4 < sumOddsPartsCard 4 := by
    have := andrews_beck_identity_nat 4
    have hsum : #(divPartExactCount 4 2 1) ≤ #(divPartFinset 4 2 1) := by
      rw [card_divPartFinset_one_eq_sum]
      exact Finset.single_le_sum (f := fun u ↦ #(divPartExactCount 4 2 u))
        (fun _ _ ↦ Nat.zero_le _) (by decide)
    omega
  refine ⟨hc1, hc2, hlt, ?_, ?_, ?_⟩ <;> simp only [mem_divPartFinset, mem_repeatedPartFinset,
    mem_divPartExactCount, mem_repeatedPartExactVal, ofSums_parts] <;> decide

/-- Concrete witnesses for the general Franklin identity at `j = 2`: `{4, 2, 1, 1}` lies in
`divPartFinset 8 2 2`, `{2, 2, 1, 1}` lies in `repeatedPartFinset 6 2 2`, and both sets at
`(n, r, j) = (6, 2, 2)` and `(8, 2, 2)` are nonempty of equal cardinality. -/
theorem franklin_general_witnesses :
    ofSums 8 {4, 2, 1, 1} (by simp) ∈ divPartFinset 8 2 2 ∧
    ofSums 6 {2, 2, 1, 1} (by simp) ∈ repeatedPartFinset 6 2 2 ∧
    0 < #(divPartFinset 6 2 2) ∧ #(divPartFinset 6 2 2) = #(repeatedPartFinset 6 2 2) ∧
    #(divPartFinset 8 2 2) = #(repeatedPartFinset 8 2 2) :=
  ⟨by simp only [mem_divPartFinset, ofSums_parts]; decide,
   by simp only [mem_repeatedPartFinset, ofSums_parts]; decide,
   Finset.card_pos.mpr ⟨ofSums 6 {4, 2} (by simp), by simp only [mem_divPartFinset]; decide⟩,
   card_divPartFinset_eq_card_repeatedPartFinset (by omega) 6 2,
   card_divPartFinset_eq_card_repeatedPartFinset (by omega) 8 2⟩

end Nat.Partition

end Papers.arxiv_2204_00105
