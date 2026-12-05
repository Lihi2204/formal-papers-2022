module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Allen, "On a Two-Parameter
   Family of Generalizations of Pascal's Triangle", arXiv:2209.01377,
   https://arxiv.org/abs/2209.01377. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01377.Basic
public import Papers.arxiv_2209_01377.ElementaryIdentities
public import Papers.arxiv_2209_01377.Polynomials

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

/-!
# Restricted Combinations and Comb Board Tilings

Formalization of Section 4 of Michael A. Allen, *On a Two-Parameter Family of
Generalizations of Pascal's Triangle* (`arXiv:2209.01377`), establishing the bijection between
subsets of $\{1, \ldots, n\}$ avoiding differences in $\{m, 2m, \ldots, (t - 1)m\}$ and
$(1, m - 1; t)$-comb tilings of an $(n + (t - 1)m)$-board, together with its enumerative and
polynomial corollaries.

## Main declarations

- `Papers.arxiv_2209_01377.restrictedSubsets`,
  `Papers.arxiv_2209_01377.restrictedSubsetCount`,
  `Papers.arxiv_2209_01377.allRestrictedSubsets`: subsets of $\{1, \ldots, n\}$ without pairs
  differing by multiples of $m$ up to $(t - 1)m$.
- `Papers.arxiv_2209_01377.restrictedSubsetEquivCombTiling`: explicit bijection
  with $(1, m - 1; t)$-comb board tilings.
- `Papers.arxiv_2209_01377.restrictedSubsetCount_eq_chb`: triangle formula.
- `Papers.arxiv_2209_01377.antidiagSum_eq_card_restrictedSubsets`: $(1, t - 1)$-antidiagonal sum
  identity.
- `Papers.arxiv_2209_01377.restrictedSubsetCount_eq_coeff_pow_mul`,
  `Papers.arxiv_2209_01377.card_allRestrictedSubsets_eq_pow_mul`: generalized Fibonacci polynomial
  and number corollaries.
- `Papers.arxiv_2209_01377.restrictedSubsetCount_one_eq_choose`: `Q = {1, ..., q}` (`m = 1`,
  `t = q + 1`) Pascal binomial specialization from the Section 7 discussion.

## Source correspondence

- `GenFibPwrTri_00.tex`:
  - Section 4 (`\label{s:comb}`, lines 461–543): Lemma `\label{L:ksub}`, Corollaries
    `\label{C:S=chb}` and `\label{C:A}`, and $(1, t)$-bonacci corollaries.
  - Section 7 (`\label{s:conc}` / Discussion, lines 1200–1205): `Q = {1, ..., q}` case.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2209_01377

open Finset

private lemma eq_of_parts_subset {α : Type*} [DecidableEq α] {s : Finset α}
    {P Q : Finpartition s} (hPQ : P.parts ⊆ Q.parts) : P = Q := by
  ext I; refine ⟨fun hI ↦ hPQ hI, fun hI ↦ ?_⟩
  rcases Q.nonempty_of_mem_parts hI with ⟨x, hx⟩
  rcases P.exists_mem (Q.subset hI hx) with ⟨J, hJ, hxJ⟩
  exact Q.eq_of_mem_parts (hPQ hJ) hI hxJ hx ▸ hJ

/-- The finite set of `k`-element subsets `s` of `{1, ..., n}` such that no two elements of `s`
differ by an element of `{m, 2m, ..., (t - 1)m}`. -/
def restrictedSubsets (m t n k : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).powersetCard k |>.filter
    (fun s ↦ ∀ a ∈ s, ∀ b ∈ s, ∀ q : ℕ, 1 ≤ q → q < t → a + q * m ≠ b)

/-- Unfolding lemma for `restrictedSubsets`. -/
theorem restrictedSubsets_def (m t n k : ℕ) :
    restrictedSubsets m t n k =
      ((Finset.Icc 1 n).powersetCard k |>.filter
        (fun s ↦ ∀ a ∈ s, ∀ b ∈ s, ∀ q : ℕ, 1 ≤ q → q < t → a + q * m ≠ b)) := rfl

@[simp, grind =]
theorem mem_restrictedSubsets_iff {m t n k : ℕ} {s : Finset ℕ} :
    s ∈ restrictedSubsets m t n k ↔
      s ⊆ Finset.Icc 1 n ∧ #s = k ∧
        ∀ a ∈ s, ∀ b ∈ s, ∀ q : ℕ, 1 ≤ q → q < t → a + q * m ≠ b := by
  simp [restrictedSubsets, Finset.mem_powersetCard, and_assoc]

/-- Number of `k`-element subsets of `{1, ..., n}` lacking pairs differing by `q * m` for
`1 ≤ q < t`. -/
def restrictedSubsetCount (m t n k : ℕ) : ℕ :=
  #(restrictedSubsets m t n k)

/-- Unfolding lemma for `restrictedSubsetCount`. -/
theorem restrictedSubsetCount_def (m t n k : ℕ) :
    restrictedSubsetCount m t n k = #(restrictedSubsets m t n k) := rfl

/-- The finite set of all subsets `s` of `{1, ..., n}` (of any size) lacking pairs differing by
`q * m` for `1 ≤ q < t`. -/
def allRestrictedSubsets (m t n : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).powerset.filter
    (fun s ↦ ∀ a ∈ s, ∀ b ∈ s, ∀ q : ℕ, 1 ≤ q → q < t → a + q * m ≠ b)

/-- Unfolding lemma for `allRestrictedSubsets`. -/
theorem allRestrictedSubsets_def (m t n : ℕ) :
    allRestrictedSubsets m t n =
      ((Finset.Icc 1 n).powerset.filter
        (fun s ↦ ∀ a ∈ s, ∀ b ∈ s, ∀ q : ℕ, 1 ≤ q → q < t → a + q * m ≠ b)) := rfl

@[simp, grind =]
theorem mem_allRestrictedSubsets_iff {m t n : ℕ} {s : Finset ℕ} :
    s ∈ allRestrictedSubsets m t n ↔
      s ⊆ Finset.Icc 1 n ∧
        ∀ a ∈ s, ∀ b ∈ s, ∀ q : ℕ, 1 ≤ q → q < t → a + q * m ≠ b := by
  simp [allRestrictedSubsets]

private lemma mem_Icc_of_unitComb_mem_parts {m t n a : ℕ} (ht : 2 ≤ t)
    {P : Finpartition (Finset.Icc 1 (n + (t - 1) * m))}
    (haP : unitComb m t a ∈ P.parts) : a ∈ Finset.Icc 1 n := by
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp
    (P.le haP (mem_unitComb_iff.mpr ⟨0, by omega, by simp⟩))).1
  have haN : a + (t - 1) * m ≤ n + (t - 1) * m := (Finset.mem_Icc.mp
    (P.le haP (mem_unitComb_iff.mpr ⟨t - 1, by omega, rfl⟩))).2
  exact Finset.mem_Icc.mpr ⟨ha1, by omega⟩

/-- Lemma 3: For `1 ≤ m`, `2 ≤ t`, and `n, k : ℕ`, there is an explicit
bijection between `k`-element subsets of `{1, ..., n}` lacking pairs differing by
`m, 2m, ..., (t - 1)m` and `(1, m - 1; t)`-comb tilings of an `(n + (t - 1)m)`-board using `k`
combs. -/
noncomputable def restrictedSubsetEquivCombTiling {m t : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t)
    (n k : ℕ) :
    { s : Finset ℕ // s ∈ restrictedSubsets m t n k } ≃
      { P : Finpartition (Finset.Icc 1 (n + (t - 1) * m)) //
        P ∈ boardCombTilings m t (n + (t - 1) * m) k } where
  toFun s :=
    let Q : Finpartition (Finset.Icc 1 (n + (t - 1) * m)) :=
      { parts := s.1.image (unitComb m t) ∪
          ((Finset.Icc 1 (n + (t - 1) * m) \ s.1.biUnion (unitComb m t)).image singleton)
        supIndep := by
          rw [Finset.supIndep_iff_pairwiseDisjoint]; intro A hA B hB hAB; change Disjoint A B
          simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
            Finset.mem_coe, Finset.mem_sdiff, Finset.mem_biUnion] at hA hB
          rcases hA with ⟨a, ha, rfl⟩ | ⟨x, ⟨_, hx⟩, rfl⟩
          · rcases hB with ⟨b, hb, rfl⟩ | ⟨y, ⟨_, hy⟩, rfl⟩
            · have hab : a ≠ b := fun h ↦ hAB (congrArg (unitComb m t) h)
              rw [Finset.disjoint_left]; intro z hza hzb
              rcases mem_unitComb_iff.mp hza with ⟨q₁, hq₁, rfl⟩
              rcases mem_unitComb_iff.mp hzb with ⟨q₂, hq₂, hEq⟩
              have hdiff := (mem_restrictedSubsets_iff.mp s.2).2.2
              rcases lt_trichotomy q₁ q₂ with hlt | rfl | hgt
              · have hqm : q₂ * m = q₁ * m + (q₂ - q₁) * m := by
                  rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
                exact hdiff b hb a ha (q₂ - q₁) (by omega) (by omega) (by omega)
              · exact hab (by omega)
              · have hqm : q₁ * m = q₂ * m + (q₁ - q₂) * m := by
                  rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
                exact hdiff a ha b hb (q₁ - q₂) (by omega) (by omega) (by omega)
            · exact Finset.disjoint_singleton_right.mpr fun hy_mem ↦ hy ⟨a, ha, hy_mem⟩
          · rcases hB with ⟨b, hb, rfl⟩ | ⟨y, ⟨_, hy⟩, rfl⟩
            · exact Finset.disjoint_singleton_left.mpr fun hx_mem ↦ hx ⟨b, hb, hx_mem⟩
            · exact Finset.disjoint_singleton.mpr fun h ↦ hAB (congrArg singleton h)
        sup_parts := by
          rw [Finset.sup_eq_biUnion]; ext x
          simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff,
            Finset.mem_Icc, id_eq]
          have hsub := (mem_restrictedSubsets_iff.mp s.2).1
          constructor
          · rintro ⟨I, ⟨a, ha, rfl⟩ | ⟨y, ⟨hy, _⟩, rfl⟩, hx⟩
            · have ha_mem := Finset.mem_Icc.mp (hsub ha)
              have hmax := le_max_of_mem_unitComb hx
              exact ⟨le_trans ha_mem.1 (le_of_mem_unitComb hx), by omega⟩
            · rw [Finset.mem_singleton.mp hx]; exact hy
          · intro hx; by_cases hmem : x ∈ s.1.biUnion (unitComb m t)
            · rcases Finset.mem_biUnion.mp hmem with ⟨a, ha, hxa⟩
              exact ⟨unitComb m t a, Or.inl ⟨a, ha, rfl⟩, hxa⟩
            · simp only [Finset.mem_biUnion] at hmem
              exact ⟨{x}, Or.inr ⟨x, ⟨hx, hmem⟩, rfl⟩, Finset.mem_singleton_self x⟩
        bot_notMem := by
          simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
          exact ⟨fun a _ hbot ↦
            (nonempty_unitComb (m := m) (t := t) (a := a) (by omega)).ne_empty
              (Finset.bot_eq_empty ▸ hbot),
            fun x _ hbot ↦ Finset.singleton_ne_empty x (Finset.bot_eq_empty ▸ hbot)⟩ }
    ⟨Q, by
      rw [mem_boardCombTilings_iff]; refine ⟨fun I hI ↦ ?_, ?_⟩
      · simp only [Q, Finset.mem_union, Finset.mem_image] at hI
        rcases hI with ⟨a, _, rfl⟩ | ⟨x, _, rfl⟩
        · exact isCombTile_unitComb m t a
        · exact isCombTile_singleton m t x
      · have hfilter : Q.parts.filter (fun I ↦ #I = t) = s.1.image (unitComb m t) := by
          ext I; simp only [Q, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro ⟨⟨a, ha, rfl⟩ | ⟨x, _, rfl⟩, hcard⟩
            · exact ⟨a, ha, rfl⟩
            · rw [Finset.card_singleton] at hcard; omega
          · rintro ⟨a, ha, rfl⟩; exact ⟨Or.inl ⟨a, ha, rfl⟩, card_unitComb hm t a⟩
        rw [combCount_def, hfilter,
          Finset.card_image_of_injective s.1 (fun _ _ h ↦ (unitComb_inj (by omega)).mp h),
          (mem_restrictedSubsets_iff.mp s.2).2.1]⟩
  invFun P :=
    ⟨(Finset.Icc 1 n).filter fun a ↦ unitComb m t a ∈ P.1.parts, by
      classical
      obtain ⟨hPt, hPc⟩ := mem_boardCombTilings_iff.mp P.2
      rw [mem_restrictedSubsets_iff]; refine ⟨Finset.filter_subset _ _, ?_, ?_⟩
      · have hbij :
            #(P.1.parts.filter fun I ↦ #I = t) =
              #((Finset.Icc 1 n).filter fun a ↦ unitComb m t a ∈ P.1.parts) := by
          refine Finset.card_bij
            (fun I (hI : I ∈ P.1.parts.filter fun J ↦ #J = t) ↦
              I.min' (Finset.card_pos.mp (by rw [(Finset.mem_filter.mp hI).2]; omega)))
            (fun I hI ↦ ?_) (fun I₁ hI₁ I₂ hI₂ hmin ↦ ?_) (fun a ha ↦
              ⟨unitComb m t a,
                Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).2, card_unitComb hm t a⟩,
                min'_unitComb (by omega : 1 ≤ t)⟩)
          · obtain ⟨hIP, hIcard⟩ := Finset.mem_filter.mp hI
            rcases hPt I hIP with ⟨x, rfl⟩ | ⟨a, rfl⟩
            · rw [Finset.card_singleton] at hIcard; omega
            · rw [min'_unitComb (by omega : 1 ≤ t)]
              exact Finset.mem_filter.mpr ⟨mem_Icc_of_unitComb_mem_parts ht hIP, hIP⟩
          · obtain ⟨hIP₁, hIc₁⟩ := Finset.mem_filter.mp hI₁
            obtain ⟨hIP₂, hIc₂⟩ := Finset.mem_filter.mp hI₂
            rcases hPt I₁ hIP₁ with ⟨x, rfl⟩ | ⟨a₁, rfl⟩
            · rw [Finset.card_singleton] at hIc₁; omega
            · rcases hPt I₂ hIP₂ with ⟨y, rfl⟩ | ⟨a₂, rfl⟩
              · rw [Finset.card_singleton] at hIc₂; omega
              · simp only [min'_unitComb (by omega : 1 ≤ t)] at hmin; rw [hmin]
        rw [← hbij, ← combCount_def, hPc]
      · intro a ha b hb q hq1 hqt hab
        have haP : unitComb m t a ∈ P.1.parts := (Finset.mem_filter.mp ha).2
        have hbP : unitComb m t b ∈ P.1.parts := (Finset.mem_filter.mp hb).2
        by_cases hEq : unitComb m t a = unitComb m t b
        · have hab_eq : a = b := (unitComb_inj (by omega : 1 ≤ t)).mp hEq
          rcases Nat.mul_eq_zero.mp (by omega : q * m = 0) with hq0 | hm0 <;> omega
        · exact Finset.disjoint_left.mp (P.1.disjoint haP hbP hEq)
            (mem_unitComb_iff.mpr ⟨q, hqt, hab⟩) (mem_unitComb_iff.mpr ⟨0, by omega, by simp⟩)⟩
  left_inv s := by
    apply Subtype.ext; ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨b, hb, hbEq⟩ | ⟨x, _, hxEq⟩⟩
      · rw [← (unitComb_inj (by omega : 1 ≤ t)).mp hbEq]; exact hb
      · have hcard := congrArg Finset.card hxEq
        rw [Finset.card_singleton, card_unitComb hm t a] at hcard; omega
    · intro ha
      exact ⟨Finset.mem_Icc.mp ((mem_restrictedSubsets_iff.mp s.2).1 ha), Or.inl ⟨a, ha, rfl⟩⟩
  right_inv P := by
    refine Subtype.ext (eq_of_parts_subset (fun I hI ↦ ?_)).symm
    dsimp only; rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases (mem_boardCombTilings_iff.mp P.2).1 I hI with ⟨x, rfl⟩ | ⟨a, rfl⟩
    · refine Or.inr ⟨x, Finset.mem_sdiff.mpr
        ⟨P.1.le hI (Finset.mem_singleton_self x), ?_⟩, rfl⟩
      rw [Finset.mem_biUnion]; rintro ⟨a, ha, hxa⟩
      have haP : unitComb m t a ∈ P.1.parts := (Finset.mem_filter.mp ha).2
      have hne : ({x} : Finset ℕ) ≠ unitComb m t a := fun h ↦ by
        have hcard := congrArg Finset.card h
        rw [Finset.card_singleton, card_unitComb hm t a] at hcard; omega
      exact Finset.disjoint_left.mp (P.1.disjoint hI haP hne) (Finset.mem_singleton_self x) hxa
    · exact Or.inl ⟨a, Finset.mem_filter.mpr ⟨mem_Icc_of_unitComb_mem_parts ht hI, hI⟩, rfl⟩

/-- Corollary 1: For `1 ≤ m`, `2 ≤ t`, and `n, k : ℕ`,
`restrictedSubsetCount m t n k = chb m t (n + (t - 1) * (m - k)) k`. -/
theorem restrictedSubsetCount_eq_chb {m t : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t) (n k : ℕ) :
    restrictedSubsetCount m t n k =
      chb m t ((n : ℤ) + ((t : ℤ) - 1) * ((m : ℤ) - k)) k := by
  have hcard : restrictedSubsetCount m t n k = ch m t ((n + (t - 1) * m : ℕ) : ℤ) k := by
    rw [restrictedSubsetCount_def]
    trans Fintype.card { s : Finset ℕ // s ∈ restrictedSubsets m t n k }
    · exact (Fintype.card_coe _).symm
    · rw [Fintype.card_congr (restrictedSubsetEquivCombTiling hm ht n k),
        Fintype.card_coe, ch_ofNat]
  rw [hcard, ch_eq_chb_int hm ht ((n + (t - 1) * m : ℕ) : ℤ) k]
  congr 1; have ht1 : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := Int.ofNat_sub (by omega)
  push_cast; rw [ht1]; ring

private lemma card_allRestrictedSubsets_eq_sum (m t n : ℕ) :
    #(allRestrictedSubsets m t n) =
      ∑ k ∈ Finset.range (n + 1), restrictedSubsetCount m t n k := by
  have hbij :
      #(allRestrictedSubsets m t n) =
        #((Finset.range (n + 1)).sigma (fun k ↦ restrictedSubsets m t n k)) := by
    refine Finset.card_bij (fun s _ ↦ ⟨#s, s⟩) ?_ (fun _ _ _ _ h ↦ congrArg Sigma.snd h) ?_
    · intro s hs; rw [mem_allRestrictedSubsets_iff] at hs
      have hle : #s ≤ #(Finset.Icc 1 n) := Finset.card_le_card hs.1
      rw [Nat.card_Icc] at hle
      exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
        mem_restrictedSubsets_iff.mpr ⟨hs.1, rfl, hs.2⟩⟩
    · rintro ⟨k, s⟩ hks
      rcases mem_restrictedSubsets_iff.mp (Finset.mem_sigma.mp hks).2 with ⟨hs1, hcard, hs2⟩
      exact ⟨s, mem_allRestrictedSubsets_iff.mpr ⟨hs1, hs2⟩, Sigma.ext hcard (heq_of_eq rfl)⟩
  rw [hbij, Finset.card_sigma]; rfl

/-- Corollary 2: For `1 ≤ m`, `2 ≤ t`, and `(t - 1) * m ≤ n`, the `n`-th
`(1, t - 1)`-antidiagonal sum of `chb m t` equals the total number of subsets of
`{1, ..., n - (t - 1) * m}` lacking pairs differing by `m, ..., (t - 1) * m`. -/
theorem antidiagSum_eq_card_restrictedSubsets {m t n : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t)
    (hn : (t - 1) * m ≤ n) :
    antidiagSum m t (t - 1) n = #(allRestrictedSubsets m t (n - (t - 1) * m)) := by
  set N := n - (t - 1) * m
  have hNn : N + (t - 1) * m = n := Nat.sub_add_cancel hn
  rw [antidiagSum_eq_sum_ch hm ht n, card_allRestrictedSubsets_eq_sum m t N]
  have hterm : ∀ k : ℕ, restrictedSubsetCount m t N k = ch m t n k := fun k ↦ by
    rw [restrictedSubsetCount_def]
    trans Fintype.card { s : Finset ℕ // s ∈ restrictedSubsets m t N k }
    · exact (Fintype.card_coe _).symm
    · rw [Fintype.card_congr (restrictedSubsetEquivCombTiling hm ht N k),
        Fintype.card_coe, hNn, ch_ofNat]
  simp_rw [hterm]
  set M := max (n / t) N
  have h1 :
      ∑ k ∈ Finset.range (n / t + 1), ch m t n k =
        ∑ k ∈ Finset.range (M + 1), ch m t n k := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left (n / t) N)))
      fun k _ hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    exact ch_eq_zero_of_lt_mul hm ht
      ((Nat.div_lt_iff_lt_mul (by omega : 0 < t)).mp (Nat.lt_of_succ_le hk))
  have h2 :
      ∑ k ∈ Finset.range (N + 1), ch m t n k =
        ∑ k ∈ Finset.range (M + 1), ch m t n k := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right (n / t) N)))
      fun k _ hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    have hNk : N < k := Nat.lt_of_succ_le hk
    rw [← hterm k, restrictedSubsetCount_def, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro s hs; rw [mem_restrictedSubsets_iff] at hs
    have hle : #s ≤ #(Finset.Icc 1 N) := Finset.card_le_card hs.1
    rw [Nat.card_Icc, hs.2.1] at hle; omega
  exact h1.trans h2.symm

/-- Corollary 3 (lines 529–535): For `1 ≤ m`, `2 ≤ t`, `r < m`, and `j, k : ℕ`,
`restrictedSubsetCount m t (m * j + r) k = [x^k] (f^{(t)}_{j+t-1}(x))^{m-r}
(f^{(t)}_{j+t}(x))^r`. -/
theorem restrictedSubsetCount_eq_coeff_pow_mul {m t r : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t)
    (hr : r < m) (j k : ℕ) :
    (restrictedSubsetCount m t (m * j + r) k : ℤ) =
      ((genFibPoly t (j + t - 1)) ^ (m - r) * (genFibPoly t (j + t)) ^ r).coeff k := by
  rw [restrictedSubsetCount_eq_chb hm ht (m * j + r) k]
  have hjt : ((j + t - 1 : ℕ) : ℤ) = (j : ℤ) + t - 1 := by omega
  have hsub :
      ((m * j + r : ℕ) : ℤ) + ((t : ℤ) - 1) * ((m : ℤ) - k) =
        (m : ℤ) * ((j + t - 1 : ℕ) : ℤ) + r - ((t : ℤ) - 1) * k := by
    push_cast; rw [hjt]; ring
  rw [hsub, chb_eq_coeff_pow_mul hm ht hr (j + t - 1) k]
  have hjt_succ : ((j + t - 1 : ℕ) : ℤ) + 1 = (j : ℤ) + t := by omega
  rw [hjt_succ, hjt]

/-- Corollary 4 (lines 537–542): For `1 ≤ m`, `2 ≤ t`, `r < m`, and `j : ℕ`,
`#(allRestrictedSubsets m t (m * j + r)) = (f^{(t)}_{j+t-1})^{m-r} (f^{(t)}_{j+t})^r`. -/
theorem card_allRestrictedSubsets_eq_pow_mul {m t r : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t)
    (hr : r < m) (j : ℕ) :
    #(allRestrictedSubsets m t (m * j + r)) =
      (genFibNum t (j + t - 1)) ^ (m - r) * (genFibNum t (j + t)) ^ r := by
  set N := m * (j + t - 1) + r
  have hjt : j + t - 1 = j + (t - 1) := by omega
  have hle : (t - 1) * m ≤ N := by
    rw [show N = m * (j + t - 1) + r from rfl, hjt, Nat.mul_add, Nat.mul_comm m (t - 1)]; omega
  have hsub : N - (t - 1) * m = m * j + r := by
    rw [show N = m * (j + t - 1) + r from rfl, hjt, Nat.mul_add, Nat.mul_comm m (t - 1)]; omega
  have had := antidiagSum_eq_card_restrictedSubsets hm ht hle
  rw [hsub] at had; rw [← had, antidiagSum_ofNat]
  have ht1 : (t - 1 : ℕ) + 1 = t := Nat.sub_add_cancel (by omega)
  have hcast : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := Int.ofNat_sub (by omega)
  rw [ht1]
  have hNZ : ((N : ℕ) : ℤ) = (m : ℤ) * ((j + t - 1 : ℕ) : ℤ) + r := by
    dsimp only [N]; push_cast; rfl
  simp_rw [hcast, hNZ]
  rw [sum_chb_antidiag_eq_pow_mul hm ht hr (j + t - 1)]
  have hjtZ : ((j + t - 1 : ℕ) : ℤ) = (j : ℤ) + t - 1 := by omega
  have hjt_succ : ((j + t - 1 : ℕ) : ℤ) + 1 = (j : ℤ) + t := by omega
  rw [hjt_succ, hjtZ]

/-- Section 7 (`\label{s:comb}` / Discussion, lines 1200–1205): when `Q = {1, ..., q}` (`m = 1`,
`t = q + 1`, `1 ≤ q`), the number of `k`-subsets of `{1, ..., n}` with no two elements differing
by `{1, ..., q}` equals the binomial count `(n + q - q * k).choose k` of `(q + 1)`-omino board
tilings of an `(n + q)`-board using `k` `(q + 1)`-ominoes, and `chb 1 (q + 1)` is Pascal's
triangle (`chb_one_left`). -/
theorem restrictedSubsetCount_one_eq_choose {q : ℕ} (hq : 1 ≤ q) (n k : ℕ) :
    restrictedSubsetCount 1 (q + 1) n k = (n + q - q * k).choose k := by
  rw [restrictedSubsetCount_eq_chb le_rfl (by omega : 2 ≤ q + 1) n k]
  simp only [Nat.cast_one]
  by_cases hle : q * k ≤ n + q
  · have harg : (n : ℤ) + ((q + 1 : ℕ) - 1) * (1 - k) = ((n + q - q * k : ℕ) : ℤ) := by
      have hcast : ((n + q - q * k : ℕ) : ℤ) = (n : ℤ) + q - q * k := by omega
      rw [hcast]; push_cast; ring
    rw [harg, chb_one_left (by omega : 2 ≤ q + 1)]
  · have hkpos : 1 ≤ k := by
      by_contra hk0
      have hk_eq : k = 0 := by omega
      subst hk_eq; simp at hle
    have harg : (n : ℤ) + ((q + 1 : ℕ) - 1) * (1 - k) < 0 := by
      have hlt : (n : ℤ) + q < q * k := by exact_mod_cast Nat.lt_of_not_ge hle
      push_cast; linarith
    have hsub0 : n + q - q * k = 0 := by omega
    rw [chb_of_neg_left 1 (q + 1) harg, hsub0, Nat.choose_eq_zero_of_lt hkpos]

end Papers.arxiv_2209_01377
