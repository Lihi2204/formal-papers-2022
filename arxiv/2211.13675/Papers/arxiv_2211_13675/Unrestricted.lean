module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, Connor Berson, Hoang Anh Just,
   "On Perfect Bases in Finite Abelian Groups", arXiv:2211.13675,
   https://arxiv.org/abs/2211.13675. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_13675.Defs
public import Mathlib.Data.ZMod.Basic

/-!
# Classification of Perfect Bases in Finite Abelian Groups

This module formalizes Section 2 and Theorems 1 and 2 of B. Bajnok, C. Berson, and H. A. Just,
*On Perfect Bases in Finite Abelian Groups*, `arXiv:2211.13675`:

1. **Disjointness and exact cardinality of difference sumsets**: if $A$ is a perfect $s$-basis of
   size $m \ge 2$ in a finite abelian group $G$ ($s \ge 2$), then the $s + 1$ subsets
   $-A, A - A, 2A - A, \dots, (s - 1)A - A, (s - 1)A$ are pairwise disjoint, and for each
   $1 \le h \le s - 1$,
   $$|hA - A| = m \binom{m + h - 2}{h} + \binom{m + h - 2}{h - 1}.$$
2. **Classification of perfect $s$-bases**: if $A$ is a perfect $s$-basis of a
   nontrivial finite abelian group $G$ ($s \ge 1$), then either $s = 1$ and $A = G \setminus \{0\}$,
   or $G \cong \mathbb{Z}_{s + 1}$ and $|A| = 1$.
3. **Equivalence with $B_s$ sets of order $s$**: $G$ has a perfect $s$-basis of
   size $m$ if and only if $G$ has a subset $B$ of size $m + 1$ that is both a $B_s$ set and an
   additive basis of order $s$; consequently, if $B \subseteq G$ is both a $B_s$ set and an additive
   basis of order $s$, then either $s = 1$ and $B = G$, or $G \cong \mathbb{Z}_{s + 1}$ and
   $|B| = 2$.

## Main declarations

- `Papers.arxiv_2211_13675.isPerfectAddBasis_classification`: Theorem 1.
- `Papers.arxiv_2211_13675.exists_isPerfectAddBasis_iff_exists_isAddBasisOfOrder`:
  equivalence between perfect $s$-bases of size $m$ and $B_s$-set bases of order $s$
  of size $m + 1$.
- `Papers.arxiv_2211_13675.isAddSidonOfOrder_and_isAddBasisOfOrder_classification`: Theorem 2.

## Source correspondence

- `main.tex`:
  - Section 1, lines 94–97: `isPerfectAddBasis_classification`.
  - Section 1, lines 102–109:
    `exists_isPerfectAddBasis_iff_exists_isAddSidonOfOrder_and_isAddBasisOfOrder`,
    `isAddSidonOfOrder_and_isAddBasisOfOrder_classification`.
  - Section 2, lines 136–169: helper lemmas for the disjointness and cardinality of
    $S = \bigcup_{h=0}^{s-1}(hA - A) \cup (s - 1)A$.

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace Papers.arxiv_2211_13675

section SectionTwoHelpers

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private lemma disjoint_hFold_sub_self_of_ne {A : Finset G} {s : ℕ}
    (hA : IsPerfectAddBasis A s) {h₁ h₂ : ℕ} (hh₁ : h₁ < s) (hh₂ : h₂ < s) (hne : h₁ ≠ h₂) :
    Disjoint (hFoldAddSumset A h₁ - A) (hFoldAddSumset A h₂ - A) := by
  rw [Finset.disjoint_left]
  intro g hg₁ hg₂
  rcases Finset.mem_sub.mp hg₁ with ⟨x₁, hx₁, a₁, ha₁, rfl⟩
  rcases Finset.mem_sub.mp hg₂ with ⟨x₂, hx₂, a₂, ha₂, heq⟩
  have hsum : x₁ + a₂ = x₂ + a₁ := by
    have : x₁ - a₁ + (a₁ + a₂) = x₂ - a₂ + (a₁ + a₂) := by rw [heq]
    abel_nf at this ⊢
    exact this
  have hx₁a₂ : x₁ + a₂ ∈ hFoldAddSumset A (h₁ + 1) := by
    rw [hFoldAddSumset_succ]
    exact Finset.add_mem_add hx₁ ha₂
  have hx₂a₁ : x₂ + a₁ ∈ hFoldAddSumset A (h₂ + 1) := by
    rw [hFoldAddSumset_succ]
    exact Finset.add_mem_add hx₂ ha₁
  have hdisj := hA.disjoint_hFoldAddSumset (by omega : h₁ + 1 ≤ s) (by omega : h₂ + 1 ≤ s)
    (by omega : h₁ + 1 ≠ h₂ + 1)
  rw [Finset.disjoint_left] at hdisj
  exact hdisj hx₁a₂ (hsum ▸ hx₂a₁)

private lemma disjoint_hFold_sub_self_pred {A : Finset G} {s : ℕ}
    (hA : IsPerfectAddBasis A s) {h : ℕ} (hh : h < s) :
    Disjoint (hFoldAddSumset A h - A) (hFoldAddSumset A (s - 1)) := by
  rw [Finset.disjoint_left]
  intro g hg₁ hg₂
  rcases Finset.mem_sub.mp hg₁ with ⟨x, hx, a, ha, rfl⟩
  have hxa : (x - a) + a ∈ hFoldAddSumset A s := by
    have hidx : s - 1 + 1 = s := by omega
    rw [← hidx, hFoldAddSumset_succ]
    exact Finset.add_mem_add hg₂ ha
  have hx' : x ∈ hFoldAddSumset A s := by simpa [sub_add_cancel] using hxa
  have hdisj := hA.disjoint_hFoldAddSumset (by omega : h ≤ s) le_rfl (by omega : h ≠ s)
  rw [Finset.disjoint_left] at hdisj
  exact hdisj hx hx'

private def badSet (A : Finset G) (s : ℕ) : Finset G :=
  ((Finset.range s).biUnion fun h ↦ hFoldAddSumset A h - A) ∪ hFoldAddSumset A (s - 1)

private lemma card_badSet_eq {A : Finset G} {s : ℕ} (hA : IsPerfectAddBasis A s) :
    (badSet A s).card =
      (∑ h ∈ Finset.range s, (hFoldAddSumset A h - A).card) + (hFoldAddSumset A (s - 1)).card := by
  unfold badSet
  rw [Finset.card_union_of_disjoint, Finset.card_biUnion]
  · intro h₁ hh₁ h₂ hh₂ hne
    dsimp only [Function.onFun]
    exact disjoint_hFold_sub_self_of_ne hA (Finset.mem_range.mp hh₁) (Finset.mem_range.mp hh₂) hne
  · rw [Finset.disjoint_biUnion_left]
    intro h hh
    exact disjoint_hFold_sub_self_pred hA (Finset.mem_range.mp hh)

private lemma card_hFold_zero_sub_self (A : Finset G) :
    (hFoldAddSumset A 0 - A).card = A.card := by
  have heq : hFoldAddSumset A 0 - A = -A := by
    ext g
    simp only [hFoldAddSumset_zero, Finset.mem_sub, Finset.mem_singleton, Finset.mem_neg]
    constructor
    · rintro ⟨_, rfl, a, ha, rfl⟩
      simpa using ha
    · rintro ⟨y, hy, rfl⟩
      exact ⟨0, rfl, y, hy, by simp⟩
  rw [heq, Finset.card_neg]

private lemma hFold_pred_subset_hFold_sub_self {A : Finset G} (hAne : A.Nonempty)
    {h : ℕ} (hh : 1 ≤ h) :
    hFoldAddSumset A (h - 1) ⊆ hFoldAddSumset A h - A := by
  intro g hg
  rcases hAne with ⟨a₀, ha₀⟩
  have hidx : h - 1 + 1 = h := by omega
  have hga₀ : g + a₀ ∈ hFoldAddSumset A h := by
    rw [← hidx, hFoldAddSumset_succ]
    exact Finset.add_mem_add hg ha₀
  exact Finset.mem_sub.mpr ⟨g + a₀, hga₀, a₀, ha₀, add_sub_cancel_right g a₀⟩

private lemma hFold_sub_self_sdiff_eq {A : Finset G} {s : ℕ} (hA : IsPerfectAddBasis A s)
    {h : ℕ} (hh1 : 1 ≤ h) (hhs : h < s) :
    (hFoldAddSumset A h - A) \ hFoldAddSumset A (h - 1) =
      A.biUnion fun a ↦ hFoldAddSumset (A.erase a) h - {a} := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  simp only [Nat.succ_sub_one]
  ext g
  simp only [Finset.mem_sdiff, Finset.mem_sub, Finset.mem_biUnion, mem_hFoldAddSumset_iff]
  constructor
  · rintro ⟨⟨x, ⟨m, hm, rfl⟩, a, ha, rfl⟩, hnot⟩
    refine ⟨a, ha, ?_⟩
    by_cases ham : a ∈ m
    · exfalso
      obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem (Sym.mem_coe.mpr ham)
      have ht_card : t.card = r := by
        have hm_card : (m : Multiset G).card = r + 1 := m.2
        rw [ht, Multiset.card_cons] at hm_card
        omega
      let m' : Sym G r := ⟨t, ht_card⟩
      apply hnot
      refine ⟨m', fun b hb ↦ hm b (Sym.mem_coe.mp (ht ▸ Multiset.mem_cons_of_mem hb)), ?_⟩
      have hsum : (m : Multiset G).sum = a + (m' : Multiset G).sum := by
        change (m : Multiset G).sum = a + t.sum
        rw [ht, Multiset.sum_cons]
      rw [hsum, add_sub_cancel_left]
    · refine ⟨(m : Multiset G).sum, ⟨m, fun b hb ↦ ?_, rfl⟩, a, Finset.mem_singleton_self a, rfl⟩
      exact Finset.mem_erase.mpr ⟨fun hba ↦ ham (hba ▸ hb), hm b hb⟩
  · rintro ⟨a, ha, x, ⟨m, hm, rfl⟩, c, hc, rfl⟩
    rw [Finset.mem_singleton] at hc
    subst c
    refine ⟨⟨(m : Multiset G).sum, ⟨m, fun b hb ↦ Finset.mem_of_mem_erase (hm b hb), rfl⟩,
      a, ha, rfl⟩, ?_⟩
    rintro ⟨m', hm', hsum'⟩
    have ha_not_m : a ∉ m := fun ham ↦ (Finset.ne_of_mem_erase (hm a ham)) rfl
    let m'' : Sym G (r + 1) := a ::ₛ m'
    have hm'' : ∀ b ∈ m'', b ∈ A := by
      intro b hb
      rcases Sym.mem_cons.mp hb with rfl | hb''
      · exact ha
      · exact hm' b hb''
    have hsum'' : (m'' : Multiset G).sum = (m : Multiset G).sum := by
      simp only [m'', Sym.coe_cons, Multiset.sum_cons, hsum', add_sub_cancel]
    have hsid := hA.isAddSidonOfOrder (by omega : r + 1 ≤ s)
    have hmeq : m = m'' := by
      by_contra hne
      have h2 : ({m, m''} : Finset (Sym G (r + 1))).card = 2 := Finset.card_pair hne
      have hle := hsid (m : Multiset G).sum {m, m''} fun k hk ↦ by
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact ⟨fun b hb ↦ Finset.mem_coe.mpr (Finset.mem_of_mem_erase (hm b hb)), rfl⟩
        · rw [Finset.mem_singleton.mp hk']
          exact ⟨fun b hb ↦ Finset.mem_coe.mpr (hm'' b hb), hsum''⟩
      omega
    apply ha_not_m
    rw [hmeq]
    exact Sym.mem_cons_self a m'

private lemma pairwiseDisjoint_erase_hFold_sub {A : Finset G} {s : ℕ}
    (hA : IsPerfectAddBasis A s) {h : ℕ} (hhs : h < s) :
    (A : Set G).PairwiseDisjoint fun a ↦ hFoldAddSumset (A.erase a) h - {a} := by
  intro a₁ ha₁ a₂ ha₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro g hg₁ hg₂
  rcases Finset.mem_sub.mp hg₁ with ⟨x₁, hx₁, b₁, hb₁, rfl⟩
  rcases Finset.mem_sub.mp hg₂ with ⟨x₂, hx₂, b₂, hb₂, heq⟩
  rw [Finset.mem_singleton] at hb₁ hb₂
  subst b₁ b₂
  rcases mem_hFoldAddSumset_iff.mp hx₁ with ⟨m₁, hm₁, rfl⟩
  rcases mem_hFoldAddSumset_iff.mp hx₂ with ⟨m₂, hm₂, rfl⟩
  have hsum : ((a₂ ::ₛ m₁ : Sym G (h + 1)) : Multiset G).sum =
      ((a₁ ::ₛ m₂ : Sym G (h + 1)) : Multiset G).sum := by
    simp only [Sym.coe_cons, Multiset.sum_cons]
    have h1 : (m₁ : Multiset G).sum - a₁ + (a₁ + a₂) = (m₂ : Multiset G).sum - a₂ + (a₁ + a₂) := by
      rw [heq]
    abel_nf at h1 ⊢
    exact h1
  have hsid := hA.isAddSidonOfOrder (by omega : h + 1 ≤ s)
  have hmeq : a₂ ::ₛ m₁ = a₁ ::ₛ m₂ := by
    by_contra hne_m
    have h2 : ({a₂ ::ₛ m₁, a₁ ::ₛ m₂} : Finset (Sym G (h + 1))).card = 2 := Finset.card_pair hne_m
    have hle := hsid ((a₁ ::ₛ m₂ : Sym G (h + 1)) : Multiset G).sum {a₂ ::ₛ m₁, a₁ ::ₛ m₂}
      fun k hk ↦ by
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · refine ⟨fun b hb ↦ Finset.mem_coe.mpr ?_, hsum⟩
          rcases Sym.mem_cons.mp hb with rfl | hb'
          · exact ha₂
          · exact Finset.mem_of_mem_erase (hm₁ b hb')
        · rw [Finset.mem_singleton.mp hk']
          refine ⟨fun b hb ↦ Finset.mem_coe.mpr ?_, rfl⟩
          rcases Sym.mem_cons.mp hb with rfl | hb'
          · exact ha₁
          · exact Finset.mem_of_mem_erase (hm₂ b hb')
    omega
  have ha₁_mem : a₁ ∈ a₂ ::ₛ m₁ := hmeq ▸ Sym.mem_cons_self a₁ m₂
  rcases Sym.mem_cons.mp ha₁_mem with rfl | ha₁_m₁
  · exact hne rfl
  · exact (Finset.ne_of_mem_erase (hm₁ a₁ ha₁_m₁)) rfl

private lemma card_hFold_sub_self {A : Finset G} {s : ℕ} (hA : IsPerfectAddBasis A s)
    (hm2 : 2 ≤ A.card) {h : ℕ} (hh1 : 1 ≤ h) (hhs : h < s) :
    (hFoldAddSumset A h - A).card =
      A.card * (A.card + h - 2).choose h + (A.card + h - 2).choose (h - 1) := by
  have hsub := hFold_pred_subset_hFold_sub_self (Finset.card_pos.mp (by omega : 0 < A.card)) hh1
  have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
  rw [hFold_sub_self_sdiff_eq hA hh1 hhs,
    Finset.card_biUnion (pairwiseDisjoint_erase_hFold_sub hA hhs)] at hsdiff
  have hsum_eq : (∑ a ∈ A, (hFoldAddSumset (A.erase a) h - {a}).card) =
      A.card * (A.card + h - 2).choose h := by
    have hconst : ∀ a ∈ A,
        (hFoldAddSumset (A.erase a) h - {a}).card = (A.card + h - 2).choose h := by
      intro a ha
      have hsub_sdiff : hFoldAddSumset (A.erase a) h - {a} =
          (hFoldAddSumset (A.erase a) h).image fun x ↦ x - a := by
        ext g
        simp
      rw [hsub_sdiff, Finset.card_image_of_injective _ (sub_left_injective)]
      have hcard_erase : (hFoldAddSumset (A.erase a) h).card = ((A.erase a).sym h).card := by
        rw [hFoldAddSumset_def, Finset.card_image_of_injOn]
        intro m₁ hm₁ m₂ hm₂ hsum
        have hsid := (hA.isAddSidonOfOrder (by omega : h ≤ s)).mono
          (Finset.coe_subset.mpr (Finset.erase_subset a A))
        by_contra hne
        have h2 : ({m₁, m₂} : Finset (Sym G h)).card = 2 := Finset.card_pair hne
        have hle := hsid (m₁ : Multiset G).sum {m₁, m₂} fun m hm ↦ by
          rcases Finset.mem_insert.mp hm with rfl | hm'
          · exact ⟨fun b hb ↦ Finset.mem_coe.mpr (Finset.mem_sym_iff.mp hm₁ b hb), rfl⟩
          · rw [Finset.mem_singleton.mp hm']
            exact ⟨fun b hb ↦ Finset.mem_coe.mpr (Finset.mem_sym_iff.mp hm₂ b hb), hsum.symm⟩
        omega
      rw [hcard_erase, card_sym_eq_choose, Finset.card_erase_of_mem ha]
      have hidx : A.card - 1 + h - 1 = A.card + h - 2 := by omega
      rw [hidx]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hpred : (hFoldAddSumset A (h - 1)).card = (A.card + h - 2).choose (h - 1) := by
    rw [hA.card_hFoldAddSumset (by omega : h - 1 ≤ s), card_sym_eq_choose]
    have hidx : A.card + (h - 1) - 1 = A.card + h - 2 := by omega
    rw [hidx]
  rw [hsum_eq, hpred] at hsdiff
  exact hsdiff.symm

private lemma sum_card_hFold_sub_self_aux {A : Finset G} {s : ℕ} (hA : IsPerfectAddBasis A s)
    (hm2 : 2 ≤ A.card) :
    ∀ t : ℕ, 2 ≤ t → t ≤ s →
      ∑ h ∈ Finset.range t, (hFoldAddSumset A h - A).card =
        A.card * (A.card + t - 2).choose (t - 1) + (A.card + t - 2).choose (t - 2) := by
  intro t ht2 hts
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht2
  induction k with
  | zero =>
    simp only [Nat.add_zero]
    rw [Finset.sum_range_succ, Finset.sum_range_one, card_hFold_zero_sub_self,
      card_hFold_sub_self hA hm2 le_rfl (by omega)]
    have h1 : A.card + 1 - 2 = A.card - 1 := by omega
    have h2 : A.card + 2 - 2 = A.card := by omega
    have h3 : (2 : ℕ) - 1 = 1 := rfl
    have h4 : (2 : ℕ) - 2 = 0 := rfl
    rw [h1, h2, h3, h4]
    simp only [Nat.choose_one_right, Nat.choose_zero_right]
    cases hAcard : A.card with
    | zero => omega
    | succ m => simp [Nat.mul_succ]; ring
  | succ k ih =>
    have ih' := ih (by omega : 2 ≤ 2 + k) (by omega : 2 + k ≤ s)
    have hidx1 : 2 + (k + 1) = (2 + k) + 1 := by omega
    rw [hidx1, Finset.sum_range_succ, ih', card_hFold_sub_self hA hm2 (by omega) (by omega)]
    have ha : A.card + (2 + k) - 2 = A.card + k := by omega
    have hc : 2 + k - 1 = k + 1 := by omega
    have hd : 2 + k - 2 = k := by omega
    have he : A.card + (2 + k + 1) - 2 = A.card + (k + 1) := by omega
    have hf : 2 + k + 1 - 1 = k + 2 := by omega
    have hg : 2 + k + 1 - 2 = k + 1 := by omega
    have hk2 : 2 + k = k + 2 := by omega
    rw [ha, hc, hd, he, hf, hg, hk2]
    have hcomb1 : (A.card + k).choose (k + 1) + (A.card + k).choose (k + 2) =
        (A.card + (k + 1)).choose (k + 2) := by
      simpa only [Nat.add_assoc, Nat.succ_eq_add_one] using
        (Nat.choose_succ_succ (A.card + k) (k + 1)).symm
    have hcomb2 : (A.card + k).choose k + (A.card + k).choose (k + 1) =
        (A.card + (k + 1)).choose (k + 1) := by
      simpa only [Nat.add_assoc, Nat.succ_eq_add_one] using
        (Nat.choose_succ_succ (A.card + k) k).symm
    calc
      A.card * (A.card + k).choose (k + 1) + (A.card + k).choose k +
          (A.card * (A.card + k).choose (k + 2) + (A.card + k).choose (k + 1)) =
        A.card * ((A.card + k).choose (k + 1) + (A.card + k).choose (k + 2)) +
          ((A.card + k).choose k + (A.card + k).choose (k + 1)) := by ring
      _ = A.card * (A.card + (k + 1)).choose (k + 2) + (A.card + (k + 1)).choose (k + 1) := by
        rw [hcomb1, hcomb2]

private lemma card_group_lt_card_badSet [Fintype G] {A : Finset G} {s : ℕ}
    (hA : IsPerfectAddBasis A s) (hm2 : 2 ≤ A.card) (hs2 : 2 ≤ s) :
    Fintype.card G < (badSet A s).card := by
  rw [hA.card_group_eq, card_badSet_eq hA, sum_card_hFold_sub_self_aux hA hm2 s hs2 le_rfl,
    hA.card_hFoldAddSumset (by omega : s - 1 ≤ s), card_sym_eq_choose]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs2
  have ha : A.card + (2 + k) - 2 = A.card + k := by omega
  have hc : 2 + k - 1 = k + 1 := by omega
  have hd : 2 + k - 2 = k := by omega
  have hidx1 : A.card + (2 + k) = A.card + k + 2 := by omega
  have hidx2 : (2 + k : ℕ) = k + 2 := by omega
  rw [ha, hc, hd, hidx1, hidx2]
  have hb' : A.card + (k + 1) - 1 = A.card + k := by omega
  rw [hb']
  have hcomb2 : (A.card + k + 1).choose (k + 1) + (A.card + k + 1).choose (k + 2) =
      (A.card + k + 2).choose (k + 2) := by
    simpa only [Nat.succ_eq_add_one] using
      (Nat.choose_succ_succ (A.card + k + 1) (k + 1)).symm
  have hcomb1 : (A.card + k).choose k + (A.card + k).choose (k + 1) =
      (A.card + k + 1).choose (k + 1) := by
    simpa only [Nat.succ_eq_add_one] using
      (Nat.choose_succ_succ (A.card + k) k).symm
  have h1 : (k + 2) * (A.card + k + 1).choose (k + 2) =
      A.card * (A.card + k + 1).choose (k + 1) := by
    have h := Nat.choose_succ_right_eq (A.card + k + 1) (k + 1)
    have hsub : A.card + k + 1 - (k + 1) = A.card := by omega
    rw [hsub, mul_comm, Nat.add_assoc k 1 1] at h
    simpa only [mul_comm] using h
  have h2 : (k + 1) * (A.card + k).choose (k + 1) =
      A.card * (A.card + k).choose k := by
    have h := Nat.choose_succ_right_eq (A.card + k) k
    have hsub : A.card + k - k = A.card := by omega
    rw [hsub, mul_comm] at h
    simpa only [mul_comm] using h
  have hpos : 1 ≤ (A.card + k).choose (k + 1) :=
    Nat.choose_pos (by omega : k + 1 ≤ A.card + k)
  have hstrict : (k + 2) * (A.card + k + 1).choose (k + 2) <
      (k + 2) * (A.card * (A.card + k).choose (k + 1)) := by
    have hlt1 : (A.card + k).choose k < (k + 1) * (A.card + k).choose (k + 1) := by
      nlinarith
    have hlt2 : (A.card + k + 1).choose (k + 1) < (k + 2) * (A.card + k).choose (k + 1) := by
      nlinarith
    have hlt3 : A.card * (A.card + k + 1).choose (k + 1) <
        (k + 2) * (A.card * (A.card + k).choose (k + 1)) := by
      nlinarith
    linarith
  have hlt : (A.card + k + 1).choose (k + 2) < A.card * (A.card + k).choose (k + 1) :=
    Nat.lt_of_mul_lt_mul_left hstrict
  linarith

end SectionTwoHelpers

section TheoremOne

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **Theorem 1**: If a subset $A$ of a nontrivial finite abelian group $G$ is a
perfect $s$-basis ($s \ge 1$), then either $s = 1$ and $A = G \setminus \{0\}$, or
$G \cong \mathbb{Z}_{s+1}$ and $|A| = 1$. -/
theorem isPerfectAddBasis_classification [DecidableEq G] [Nontrivial G] {s : ℕ} (hs : 0 < s)
    {A : Finset G} (hA : IsPerfectAddBasis A s) :
    (s = 1 ∧ A = Finset.univ.erase 0) ∨ (Nonempty (G ≃+ ZMod (s + 1)) ∧ A.card = 1) := by
  have hcardG := hA.card_group_eq
  have hG2 : 2 ≤ Fintype.card G := Fintype.one_lt_card
  have hA1 : 1 ≤ A.card := by
    by_contra h0
    have hA0 : A.card = 0 := by omega
    rw [hA0, zero_add, Nat.choose_self] at hcardG
    omega
  rcases eq_or_lt_of_le hA1 with hAeq1 | hA2
  · right
    refine ⟨?_, hAeq1.symm⟩
    have hG_eq : Fintype.card G = s + 1 := by
      rw [hcardG, ← hAeq1, add_comm, Nat.choose_succ_self_right]
    obtain ⟨a, haA⟩ := Finset.card_eq_one.mp hAeq1.symm
    have : NeZero (s + 1) := ⟨Nat.succ_ne_zero s⟩
    let φ : ZMod (s + 1) →+ G := ZMod.lift (s + 1)
      ⟨zmultiplesHom G a, by
        rw [zmultiplesHom_apply, natCast_zsmul, ← hG_eq, card_nsmul_eq_zero]⟩
    have hsurj : Function.Surjective φ := by
      intro g
      rcases hA.isAddBasis g with ⟨h, _, m, hm, rfl⟩
      have hm_rep : m = Sym.replicate h a :=
        Sym.eq_replicate.mpr fun b hb ↦ Finset.mem_singleton.mp (haA ▸ hm b hb)
      refine ⟨((h : ℤ) : ZMod (s + 1)), ?_⟩
      simp only [φ, ZMod.lift_coe, zmultiplesHom_apply, hm_rep, Sym.coe_replicate,
        Multiset.sum_replicate, natCast_zsmul]
    have hcard_eq : Fintype.card (ZMod (s + 1)) = Fintype.card G := by
      rw [ZMod.card, hG_eq]
    have hbij : Function.Bijective φ :=
      (Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hsurj, hcard_eq⟩
    exact ⟨(AddEquiv.ofBijective φ hbij).symm⟩
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hs) with hs1 | hs2
    · have hs_eq : s = 1 := hs1.symm
      subst hs_eq
      left
      refine ⟨rfl, ?_⟩
      have h0 : (0 : G) ∉ A := hA.zero_notMem Nat.zero_lt_one
      have hsub : A ⊆ Finset.univ.erase 0 := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun hx0 ↦ h0 (hx0 ▸ hx), Finset.mem_univ x⟩
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcardG,
        Nat.choose_one_right]
      omega
    · exfalso
      have hbad_le : (badSet A s).card ≤ Fintype.card G := Finset.card_le_univ _
      have hbad_gt := card_group_lt_card_badSet hA hA2 hs2
      omega

end TheoremOne

section TheoremTwo

variable {G : Type*} [AddCommGroup G]

private lemma coe_fill_zero_sum {s : ℕ} (i : Fin (s + 1)) (m : Sym G (s - i)) :
    ((m.fill (0 : G) i : Sym G s) : Multiset G).sum = (m : Multiset G).sum := by
  rw [Sym.coe_fill, Multiset.sum_add, Sym.coe_replicate, Multiset.sum_replicate, smul_zero,
    add_zero]

private noncomputable def insertZeroSymEquiv [DecidableEq G] {A : Finset G} (h0 : (0 : G) ∉ A)
    (s : ℕ) :
    { m : Sym G s // ∀ a ∈ m, a ∈ insert 0 A } ≃
      Σ h : Fin (s + 1), { m : Sym G h.1 // ∀ a ∈ m, a ∈ A } := by
  let e1 : { m : Sym G s // ∀ a ∈ m, a ∈ insert 0 A } ≃ (insert 0 A).sym s :=
    Equiv.subtypeEquivRight fun m ↦ Finset.mem_sym_iff.symm
  let e2 : (insert 0 A).sym s ≃ Σ i : Fin (s + 1), A.sym (s - i) :=
    Finset.symInsertEquiv h0
  let f3 : (Σ i : Fin (s + 1), A.sym (s - i)) →
      Σ h : Fin (s + 1), { m : Sym G h.1 // ∀ a ∈ m, a ∈ A } :=
    fun ⟨i, m⟩ ↦
      ⟨⟨s - i.1, Nat.sub_lt_succ s i.1⟩, ⟨m.1, fun a ha ↦ Finset.mem_sym_iff.mp m.2 a ha⟩⟩
  let e3 : (Σ i : Fin (s + 1), A.sym (s - i)) ≃
      Σ h : Fin (s + 1), { m : Sym G h.1 // ∀ a ∈ m, a ∈ A } :=
    Equiv.ofBijective f3
      ⟨by
        rintro ⟨i₁, m₁⟩ ⟨i₂, m₂⟩ heq
        have hi : i₁ = i₂ := Fin.ext (by
          have h1 : s - i₁.1 = s - i₂.1 := congrArg (fun p ↦ p.1.1) heq
          omega)
        subst hi
        have hm_sub :
            (⟨m₁.1, fun a ha ↦ Finset.mem_sym_iff.mp m₁.2 a ha⟩ :
              { m : Sym G (s - i₁.1) // ∀ a ∈ m, a ∈ A }) =
            ⟨m₂.1, fun a ha ↦ Finset.mem_sym_iff.mp m₂.2 a ha⟩ :=
          eq_of_heq (Sigma.mk.inj_iff.mp heq).2
        have hm_val : m₁.1 = m₂.1 :=
          congrArg
            (Subtype.val : { m : Sym G (s - i₁.1) // ∀ a ∈ m, a ∈ A } → Sym G (s - i₁.1))
            hm_sub
        exact congrArg (Sigma.mk i₁) (Subtype.ext hm_val),
       by
        rintro ⟨⟨hval, hlt⟩, m⟩
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ hlt)
        subst hk
        have hsub : hval + k - k = hval := Nat.add_sub_cancel hval k
        let i : Fin (hval + k + 1) := ⟨k, Nat.lt_succ_of_le (Nat.le_add_left k hval)⟩
        have hm' : ∃ m' : A.sym (hval + k - i.1),
            (⟨m'.1, fun a ha ↦ Finset.mem_sym_iff.mp m'.2 a ha⟩ :
              { m : Sym G (hval + k - i.1) // ∀ a ∈ m, a ∈ A }) ≍ m := by
          change ∃ m' : A.sym (hval + k - k), _
          generalize hval + k - k = r at hsub ⊢
          subst hsub
          exact ⟨⟨m.1, Finset.mem_sym_iff.mpr m.2⟩, HEq.rfl⟩
        rcases hm' with ⟨m', hm'_heq⟩
        exact ⟨⟨i, m'⟩, Sigma.ext (Fin.ext hsub) hm'_heq⟩⟩
  exact (e1.trans e2).trans e3

private lemma insertZeroSymEquiv_sum [DecidableEq G] {A : Finset G} (h0 : (0 : G) ∉ A) (s : ℕ)
    (p : { m : Sym G s // ∀ a ∈ m, a ∈ insert 0 A }) :
    ((insertZeroSymEquiv h0 s p).2.1 : Multiset G).sum = (p.1 : Multiset G).sum := by
  dsimp only [insertZeroSymEquiv, Equiv.trans_apply]
  set q := Finset.symInsertEquiv h0 ⟨p.1, Finset.mem_sym_iff.mpr p.2⟩
  have hfill : (q.2.1.fill 0 q.1 : Sym G s) = p.1 :=
    congrArg Subtype.val ((Finset.symInsertEquiv h0).symm_apply_apply _)
  rw [← hfill, coe_fill_zero_sum]
  rfl

private lemma insertZeroSymEquiv_symm_sum [DecidableEq G] {A : Finset G} (h0 : (0 : G) ∉ A)
    (s : ℕ) (q : Σ h : Fin (s + 1), { m : Sym G h.1 // ∀ a ∈ m, a ∈ A }) :
    (((insertZeroSymEquiv h0 s).symm q).1 : Multiset G).sum = (q.2.1 : Multiset G).sum := by
  have h := insertZeroSymEquiv_sum h0 s ((insertZeroSymEquiv h0 s).symm q)
  rw [(insertZeroSymEquiv h0 s).apply_symm_apply] at h
  exact h.symm

private lemma sym_map_sub_sum {s : ℕ} (m : Sym G s) (b₀ : G) :
    ((m.map (fun b ↦ b - b₀) : Sym G s) : Multiset G).sum + s • b₀ = (m : Multiset G).sum := by
  induction s with
  | zero =>
    rw [Sym.eq_nil_of_card_zero m]
    simp
  | succ s ih =>
    obtain ⟨a, t, rfl⟩ := Sym.exists_eq_cons_of_succ m
    simp only [Sym.map_cons, Sym.coe_cons, Multiset.sum_cons, succ_nsmul']
    have ih' := ih t
    have h1 : (a - b₀) + ((t.map (fun b ↦ b - b₀) : Sym G s) : Multiset G).sum +
        (b₀ + s • b₀) =
        a + (((t.map (fun b ↦ b - b₀) : Sym G s) : Multiset G).sum + s • b₀) := by
      abel
    rw [h1, ih']

private lemma sym_map_add_sum {s : ℕ} (m : Sym G s) (b₀ : G) :
    ((m.map (fun a ↦ a + b₀) : Sym G s) : Multiset G).sum = (m : Multiset G).sum + s • b₀ := by
  have h := sym_map_sub_sum (m.map (fun a ↦ a + b₀)) b₀
  have hmap : ((m.map (fun a ↦ a + b₀)).map (fun b ↦ b - b₀)) = m := by
    simp [Sym.map_map]
  rw [hmap] at h
  exact h.symm

/-- **Equivalence with $B_s$ sets of order $s$ (Section 1, lines 102–105)**: a finite abelian
group $G$ has a perfect $s$-basis of size $m$ ($s \ge 1$) if and only if $G$ has a subset $B$ of
size $m + 1$ that is both a $B_s$ set (`Set.IsAddSidonOfOrder (B : Set G) s 1`) and an additive
basis of order $s$. -/
theorem exists_isPerfectAddBasis_iff_exists_isAddBasisOfOrder
    {s : ℕ} (hs : 0 < s) (m : ℕ) :
    (∃ A : Finset G, A.card = m ∧ IsPerfectAddBasis A s) ↔
      (∃ B : Finset G, B.card = m + 1 ∧
        Set.IsAddSidonOfOrder (B : Set G) s 1 ∧ IsAddBasisOfOrder B s) := by
  classical
  constructor
  · rintro ⟨A, rfl, hA⟩
    have h0 : (0 : G) ∉ A := hA.zero_notMem hs
    refine ⟨insert 0 A, Finset.card_insert_of_notMem h0, ?_, ?_⟩
    · intro g F hF
      refine Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ ↦ ?_
      let p₁ : { m : Sym G s // ∀ a ∈ m, a ∈ insert 0 A } :=
        ⟨m₁, fun a ha ↦ Finset.mem_coe.mp ((hF m₁ hm₁).1 a ha)⟩
      let p₂ : { m : Sym G s // ∀ a ∈ m, a ∈ insert 0 A } :=
        ⟨m₂, fun a ha ↦ Finset.mem_coe.mp ((hF m₂ hm₂).1 a ha)⟩
      have hdrop : insertZeroSymEquiv h0 s p₁ = insertZeroSymEquiv h0 s p₂ :=
        (hA g).unique (by rw [insertZeroSymEquiv_sum]; exact (hF m₁ hm₁).2)
          (by rw [insertZeroSymEquiv_sum]; exact (hF m₂ hm₂).2)
      exact congrArg Subtype.val ((insertZeroSymEquiv h0 s).injective hdrop)
    · intro g
      rcases hA g with ⟨q, hsum, _⟩
      let p := (insertZeroSymEquiv h0 s).symm q
      exact ⟨p.1, p.2, by rw [insertZeroSymEquiv_symm_sum]; exact hsum⟩
  · rintro ⟨B, hBcard, hBsid, hBbas⟩
    have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
    rcases hBne with ⟨b₀, hb₀⟩
    let B' : Finset G := B.image fun b ↦ b - b₀
    have h0B' : (0 : G) ∈ B' := Finset.mem_image.mpr ⟨b₀, hb₀, sub_self b₀⟩
    have hB'card : B'.card = m + 1 := by
      rw [Finset.card_image_of_injective _ (sub_left_injective), hBcard]
    let A : Finset G := B'.erase 0
    have h0A : (0 : G) ∉ A := Finset.notMem_erase 0 B'
    have hinsA : insert 0 A = B' := Finset.insert_erase h0B'
    refine ⟨A, by rw [Finset.card_erase_of_mem h0B', hB'card, Nat.add_sub_cancel], ?_⟩
    intro g
    rcases hBbas (g + s • b₀) with ⟨mB, hmB, hsumB⟩
    let m' : Sym G s := mB.map fun b ↦ b - b₀
    have hm' : ∀ a ∈ m', a ∈ insert 0 A := by
      rw [hinsA]
      intro a ha
      rcases Sym.mem_map.mp ha with ⟨b, hb, rfl⟩
      exact Finset.mem_image.mpr ⟨b, hmB b hb, rfl⟩
    let res := insertZeroSymEquiv h0A s ⟨m', hm'⟩
    refine ⟨res, ?_, ?_⟩
    · dsimp only [res]
      rw [insertZeroSymEquiv_sum]
      have hmap_sum := sym_map_sub_sum mB b₀
      rw [← add_right_cancel_iff (a := s • b₀), hmap_sum, hsumB]
    · intro q hqsum
      let p := (insertZeroSymEquiv h0A s).symm q
      let mB₂ : Sym G s := p.1.map fun a ↦ a + b₀
      have hmB₂ : ∀ b ∈ mB₂, b ∈ B := by
        intro b hb
        rcases Sym.mem_map.mp hb with ⟨a, ha, rfl⟩
        have haB' : a ∈ B' := hinsA ▸ p.2 a ha
        rcases Finset.mem_image.mp haB' with ⟨c, hc, rfl⟩
        simpa [sub_add_cancel] using hc
      have hsumB₂ : (mB₂ : Multiset G).sum = g + s • b₀ := by
        dsimp only [mB₂]
        rw [sym_map_add_sum, insertZeroSymEquiv_symm_sum, hqsum]
      have hmBeq : mB₂ = mB := by
        by_contra hne
        have h2 : ({mB₂, mB} : Finset (Sym G s)).card = 2 := Finset.card_pair hne
        have hle := hBsid (g + s • b₀) ({mB₂, mB} : Finset (Sym G s)) fun k hk ↦ by
          rcases Finset.mem_insert.mp hk with rfl | hk'
          · exact ⟨fun b hb ↦ Finset.mem_coe.mpr (hmB₂ b hb), hsumB₂⟩
          · rw [Finset.mem_singleton.mp hk']
            exact ⟨fun b hb ↦ Finset.mem_coe.mpr (hmB b hb), hsumB⟩
        omega
      have hpeq : p = ⟨m', hm'⟩ := Subtype.ext <| by
        have hmap := congrArg (Sym.map fun b ↦ b - b₀) hmBeq
        simpa [mB₂, m', Sym.map_map, Function.comp_def] using hmap
      have hqeq : insertZeroSymEquiv h0A s p = res := congrArg (insertZeroSymEquiv h0A s) hpeq
      rwa [(insertZeroSymEquiv h0A s).apply_symm_apply] at hqeq

/-- **Theorem 2**: If a subset $B$ of a nontrivial finite abelian group $G$ is
both a $B_s$ set (`Set.IsAddSidonOfOrder (B : Set G) s 1`) and an additive basis of order $s$
($s \ge 1$), then either $s = 1$ and $B = G$, or $G \cong \mathbb{Z}_{s+1}$ and $|B| = 2$. -/
theorem isAddSidonOfOrder_and_isAddBasisOfOrder_classification [Fintype G] [Nontrivial G]
    {s : ℕ} (hs : 0 < s) {B : Finset G} (hBsid : Set.IsAddSidonOfOrder (B : Set G) s 1)
    (hBbas : IsAddBasisOfOrder B s) :
    (s = 1 ∧ B = Finset.univ) ∨ (Nonempty (G ≃+ ZMod (s + 1)) ∧ B.card = 2) := by
  have hBne : B.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rcases exists_ne (0 : G) with ⟨g, hg⟩
    rcases hBbas g with ⟨m, hm, rfl⟩
    have hm0 : m = Sym.replicate s 0 := by
      rcases Nat.exists_eq_succ_of_ne_zero hs.ne' with ⟨k, rfl⟩
      obtain ⟨a, _, hat⟩ := Sym.exists_eq_cons_of_succ m
      exact absurd (hm a (hat ▸ Sym.mem_cons_self a _)) (by simp [hemp])
    rw [hm0, Sym.coe_replicate, Multiset.sum_replicate, nsmul_zero] at hg
    exact hg rfl
  have hBpos : 1 ≤ B.card := Finset.card_pos.mpr hBne
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hBpos
  have hex : ∃ A : Finset G, A.card = m ∧ IsPerfectAddBasis A s :=
    (exists_isPerfectAddBasis_iff_exists_isAddBasisOfOrder hs m).mpr
      ⟨B, by omega, hBsid, hBbas⟩
  rcases hex with ⟨A, hAcard, hA⟩
  classical
  rcases isPerfectAddBasis_classification hs hA with ⟨rfl, _⟩ | ⟨hiso, hA1⟩
  · left
    refine ⟨rfl, ?_⟩
    have hB1 : ∀ g : G, g ∈ B := by
      intro g
      rcases hBbas g with ⟨mB, hmB, rfl⟩
      obtain ⟨a, t, rfl⟩ := Sym.exists_eq_cons_of_succ mB
      rw [Sym.eq_nil_of_card_zero t]
      simpa [Sym.coe_cons, Sym.coe_nil] using hmB a (Sym.mem_cons_self a _)
    exact Finset.eq_univ_of_forall hB1
  · right
    exact ⟨hiso, by omega⟩

end TheoremTwo

end Papers.arxiv_2211_13675
