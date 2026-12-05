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

import PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm
import Mathlib.Data.Nat.Choose.Sum

/-!
# General Infinite Families of Perfect Restricted $s$-Bases

This module formalizes all four propositions in Section 4 of B. Bajnok, C. Berson, and H. A. Just,
*On Perfect Bases in Finite Abelian Groups*, `arXiv:2211.13675`:

1. **The regime $m \le s$ (`Proposition 4`, lines 270–274)**: for positive integers $m \le s$, a
   finite abelian group $G$ has a perfect restricted $s$-basis of size $m$ if and only if
   $|G| = 2^m$.
2. **The regime $m = s + 1$ (`Proposition 5`, lines 280–284)**: for every positive integer $s$, the
   cyclic group $\mathbb{Z}_{2^{s+1}-1}$ has a perfect restricted $s$-basis of size $s + 1$,
   namely $\{1, 2, 4, \dots, 2^s\}$.
3. **The regime $m = 2s + 1$ in $\mathbb{Z}_2^{2s}$ (`Proposition 8`, lines 305–309)**: for every
   positive integer $s$, the elementary abelian $2$-group $\mathbb{Z}_2^{2s}$ has a perfect
   restricted $s$-basis of size $2s + 1$, namely $\{\mathbf{e}_1, \dots, \mathbf{e}_{2s},
   \mathbf{e}_1 + \dots + \mathbf{e}_{2s}\}$.
4. **The regime $m = 2s + 1$ in $\mathbb{Z}_2^{2s-2} \times \mathbb{Z}_4$ (`Proposition 9`,
   lines 327–331)**: for every positive integer $s$, the group $\mathbb{Z}_2^{2s-2} \times
   \mathbb{Z}_4$ has a perfect restricted $s$-basis of size $2s + 1$, namely
   $\{\mathbf{e}_i + \mathbf{f} \mid 1 \le i \le 2s - 2\} \cup \{2\mathbf{f}, 3\mathbf{f},
   \mathbf{e} + \mathbf{f}\}$.

## Main declarations

- `Papers.arxiv_2211_13675.exists_isPerfectRestrictedAddBasis_iff_card_eq_two_pow`:
  Proposition 4 ($m \le s$).
- `Papers.arxiv_2211_13675.exists_isPerfectRestrictedAddBasis_zmod_two_pow_sub_one`:
  Proposition 5 ($m = s + 1$).
- `Papers.arxiv_2211_13675.exists_isPerfectRestrictedAddBasis_elemAbelian2`:
  Proposition 8 ($m = 2s + 1$, elementary abelian $2$-group).
- `Papers.arxiv_2211_13675.exists_isPerfectRestrictedAddBasis_elemAbelian2_prod_zmod4`:
  Proposition 9 ($m = 2s + 1$, $\mathbb{Z}_2^{2s-2} \times \mathbb{Z}_4$).

## Source correspondence

- `main.tex` (Section 4, lines 259–331):
  - Lines 270–274: `exists_isPerfectRestrictedAddBasis_iff_card_eq_two_pow`.
  - Lines 280–284: `exists_isPerfectRestrictedAddBasis_zmod_two_pow_sub_one`.
  - Lines 305–309: `exists_isPerfectRestrictedAddBasis_elemAbelian2`.
  - Lines 327–331: `exists_isPerfectRestrictedAddBasis_elemAbelian2_prod_zmod4`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2211_13675

section BinaryExpansions

private lemma sum_two_pow_lt_two_pow {k : ℕ} {J : Finset ℕ} (hJ : J ⊆ Finset.range k) :
    ∑ j ∈ J, 2 ^ j < 2 ^ k := by
  induction k generalizing J with
  | zero =>
    rw [Finset.range_zero, Finset.subset_empty] at hJ
    subst hJ
    simp
  | succ k ih =>
    have hsub : J.erase k ⊆ Finset.range k := by
      intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hxk, hxJ⟩
      have hxk1 := Finset.mem_range.mp (hJ hxJ)
      exact Finset.mem_range.mpr (by omega)
    have hlt := ih hsub
    by_cases hk : k ∈ J
    · rw [← Finset.add_sum_erase J (fun j ↦ 2 ^ j) hk, pow_succ']
      omega
    · rw [Finset.erase_eq_of_notMem hk] at hlt
      calc ∑ j ∈ J, 2 ^ j < 2 ^ k := hlt
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ k)

private lemma exists_unique_binary_subset :
    ∀ (k n : ℕ), n < 2 ^ k → ∃! J : { J : Finset ℕ // J ⊆ Finset.range k }, ∑ j ∈ J.1, 2 ^ j = n
  | 0, n, hn => by
    have hn0 : n = 0 := by simpa using hn
    subst hn0
    refine ⟨⟨∅, Finset.empty_subset _⟩, rfl, fun J _ ↦ Subtype.ext ?_⟩
    simpa [Finset.range_zero, Finset.subset_empty] using J.2
  | k + 1, n, hn => by
    have hq : n / 2 < 2 ^ k := by
      rw [pow_succ'] at hn
      omega
    rcases exists_unique_binary_subset k (n / 2) hq with ⟨⟨J₀, hJ₀⟩, hsum₀, huniq₀⟩
    let J' : Finset ℕ := J₀.image (· + 1)
    have h0J' : 0 ∉ J' := by
      simp [J']
    have hJ'sub : J' ⊆ Finset.range (k + 1) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      have hyk := Finset.mem_range.mp (hJ₀ hy)
      exact Finset.mem_range.mpr (by omega)
    have hsumJ' : ∑ j ∈ J', 2 ^ j = 2 * (n / 2) := by
      rw [Finset.sum_image (fun a _ b _ h ↦ Nat.succ.inj h)]
      simp_rw [pow_succ', ← Finset.mul_sum, hsum₀]
    let J : Finset ℕ := if n % 2 = 1 then insert 0 J' else J'
    have hJsub : J ⊆ Finset.range (k + 1) := by
      dsimp only [J]
      split_ifs
      · exact Finset.insert_subset (Finset.mem_range.mpr (Nat.zero_lt_succ k)) hJ'sub
      · exact hJ'sub
    have hsumJ : ∑ j ∈ J, 2 ^ j = n := by
      dsimp only [J]
      split_ifs with hodd
      · rw [Finset.sum_insert h0J', pow_zero, hsumJ']
        omega
      · rw [hsumJ']
        omega
    refine ⟨⟨J, hJsub⟩, hsumJ, ?_⟩
    rintro ⟨K, hKsub⟩ hKsum
    apply Subtype.ext
    let K₀ : Finset ℕ := (K.erase 0).image (· - 1)
    have hK₀sub : K₀ ⊆ Finset.range k := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      rcases Finset.mem_erase.mp hx with ⟨hx0, hxK⟩
      have hxk1 := Finset.mem_range.mp (hKsub hxK)
      exact Finset.mem_range.mpr (by omega)
    have herase_eq : K.erase 0 = K₀.image (· + 1) := by
      ext x
      simp only [K₀, Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨hx0, hxK⟩
        refine ⟨x - 1, ⟨x, ⟨hx0, hxK⟩, rfl⟩, by omega⟩
      · rintro ⟨y, ⟨z, ⟨hz0, hzK⟩, rfl⟩, rfl⟩
        have h1 : z - 1 + 1 = z := by omega
        rw [h1]
        exact ⟨hz0, hzK⟩
    have hsum_erase : ∑ j ∈ K.erase 0, 2 ^ j = 2 * ∑ y ∈ K₀, 2 ^ y := by
      rw [herase_eq, Finset.sum_image (fun a _ b _ h ↦ Nat.succ.inj h)]
      simp_rw [pow_succ', ← Finset.mul_sum]
    have h0K_iff : 0 ∈ K ↔ n % 2 = 1 := by
      by_cases h0K : 0 ∈ K
      · have hdecomp := Finset.add_sum_erase K (fun j ↦ 2 ^ j) h0K
        rw [pow_zero, hsum_erase, hKsum] at hdecomp
        constructor <;> intro _ <;> omega
      · have hdecomp : ∑ j ∈ K, 2 ^ j = ∑ j ∈ K.erase 0, 2 ^ j := by
          rw [Finset.erase_eq_of_notMem h0K]
        rw [hsum_erase, hKsum] at hdecomp
        constructor
        · intro h; exact absurd h h0K
        · intro h; omega
    have hK₀sum : ∑ y ∈ K₀, 2 ^ y = n / 2 := by
      by_cases h0K : 0 ∈ K
      · have hdecomp := Finset.add_sum_erase K (fun j ↦ 2 ^ j) h0K
        rw [pow_zero, hsum_erase, hKsum] at hdecomp
        omega
      · have hdecomp : ∑ j ∈ K, 2 ^ j = ∑ j ∈ K.erase 0, 2 ^ j := by
          rw [Finset.erase_eq_of_notMem h0K]
        rw [hsum_erase, hKsum] at hdecomp
        omega
    have hK₀_eq : K₀ = J₀ := congrArg Subtype.val (huniq₀ ⟨K₀, hK₀sub⟩ hK₀sum)
    have herase_J' : K.erase 0 = J' := by
      rw [herase_eq, hK₀_eq]
    by_cases h0K : 0 ∈ K
    · have hodd : n % 2 = 1 := h0K_iff.mp h0K
      dsimp only [J]
      simp only [hodd, ↓reduceIte, ← herase_J', Finset.insert_erase h0K]
    · have heven : ¬ n % 2 = 1 := fun h ↦ h0K (h0K_iff.mpr h)
      dsimp only [J]
      simp only [heven, ↓reduceIte, ← herase_J', Finset.erase_eq_of_notMem h0K]

private def powersOfTwoZMod (k : ℕ) : Finset (ZMod (2 ^ k)) :=
  (Finset.range k).image fun j : ℕ ↦ ((2 ^ j : ℕ) : ZMod (2 ^ k))

private lemma powersOfTwoZMod_injOn (k : ℕ) :
    Set.InjOn (fun j : ℕ ↦ ((2 ^ j : ℕ) : ZMod (2 ^ k))) (Finset.range k : Set ℕ) := by
  intro a ha b hb heq
  have ha' := Finset.mem_range.mp ha
  have hb' := Finset.mem_range.mp hb
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right (by omega) ha'),
    ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right (by omega) hb')] at hval
  exact Nat.pow_right_injective (by omega) hval

private lemma card_powersOfTwoZMod (k : ℕ) : (powersOfTwoZMod k).card = k := by
  rw [powersOfTwoZMod, Finset.card_image_of_injOn (powersOfTwoZMod_injOn k), Finset.card_range]

private lemma zero_notMem_powersOfTwoZMod (k : ℕ) : (0 : ZMod (2 ^ k)) ∉ powersOfTwoZMod k := by
  simp only [powersOfTwoZMod, Finset.mem_image, Finset.mem_range, not_exists, not_and]
  intro j hj heq
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right (by omega) hj), ZMod.val_zero] at hval
  exact (Nat.two_pow_pos j).ne' hval

private lemma exists_unique_subset_powersOfTwoZMod (k : ℕ) (g : ZMod (2 ^ k)) :
    ∃! S : { S : Finset (ZMod (2 ^ k)) // S ⊆ powersOfTwoZMod k }, ∑ x ∈ S.1, x = g := by
  rcases exists_unique_binary_subset k g.val (ZMod.val_lt g) with ⟨⟨J, hJ⟩, hJsum, hJuniq⟩
  let f : ℕ → ZMod (2 ^ k) := fun j ↦ ((2 ^ j : ℕ) : ZMod (2 ^ k))
  let S : Finset (ZMod (2 ^ k)) := J.image f
  have hSsub : S ⊆ powersOfTwoZMod k := Finset.image_subset_image hJ
  have hSsum : ∑ x ∈ S, x = g := by
    rw [Finset.sum_image (fun a ha b hb h ↦ powersOfTwoZMod_injOn k (hJ ha) (hJ hb) h)]
    have hcast : (∑ j ∈ J, f j) = ((∑ j ∈ J, 2 ^ j : ℕ) : ZMod (2 ^ k)) := by
      simp [f]
    rw [hcast, hJsum, ZMod.natCast_zmod_val]
  refine ⟨⟨S, hSsub⟩, hSsum, ?_⟩
  rintro ⟨T, hTsub⟩ hTsum
  apply Subtype.ext
  let K : Finset ℕ := (Finset.range k).filter fun j ↦ f j ∈ T
  have hKsub : K ⊆ Finset.range k := Finset.filter_subset _ _
  have hTeq : K.image f = T := by
    ext x
    simp only [K, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨j, ⟨_, hjT⟩, rfl⟩; exact hjT
    · intro hxT
      rcases Finset.mem_image.mp (hTsub hxT) with ⟨j, hjr, rfl⟩
      exact ⟨j, ⟨Finset.mem_range.mp hjr, hxT⟩, rfl⟩
  have hKsum : ∑ j ∈ K, 2 ^ j = g.val := by
    have hlt := sum_two_pow_lt_two_pow hKsub
    have hcast : ((∑ j ∈ K, 2 ^ j : ℕ) : ZMod (2 ^ k)) = g := by
      have h1 : ∑ x ∈ T, x = ∑ j ∈ K, f j := by
        rw [← hTeq]
        exact Finset.sum_image (fun a ha b hb h ↦ powersOfTwoZMod_injOn k (hKsub ha) (hKsub hb) h)
      have h2 : (∑ j ∈ K, f j) = ((∑ j ∈ K, 2 ^ j : ℕ) : ZMod (2 ^ k)) := by
        simp [f]
      rw [← h2, ← h1, hTsum]
    rw [← ZMod.val_natCast_of_lt hlt, hcast]
  have hKJ : K = J := congrArg Subtype.val (hJuniq ⟨K, hKsub⟩ hKsum)
  change T = S
  rw [← hTeq, hKJ]

end BinaryExpansions

section PropositionFour

private lemma exists_isPerfectRestrictedAddBasis_pi_two_pow {ι : Type*} [Fintype ι]
    (k : ι → ℕ) {s : ℕ} (hms : ∑ i : ι, k i ≤ s) :
    ∃ A : Finset (∀ i : ι, ZMod (2 ^ (k i))),
      A.card = ∑ i : ι, k i ∧ IsPerfectRestrictedAddBasis A s := by
  classical
  let A : Finset (∀ i : ι, ZMod (2 ^ (k i))) :=
    Finset.univ.biUnion fun i : ι ↦ (powersOfTwoZMod (k i)).image (Pi.single i)
  have hdisj : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint
      fun i : ι ↦ (powersOfTwoZMod (k i)).image (Pi.single i) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hvi hvj
    rcases Finset.mem_image.mp hvi with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hvj with ⟨y, _, heq⟩
    have hcoord := congrFun heq i
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hij] at hcoord
    exact zero_notMem_powersOfTwoZMod (k i) (hcoord ▸ hx)
  have hAcard : A.card = ∑ i : ι, k i := by
    rw [Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_image_of_injective _ (Pi.single_injective i), card_powersOfTwoZMod]
  refine ⟨A, hAcard, ?_⟩
  intro g
  let S : Finset (∀ i : ι, ZMod (2 ^ (k i))) :=
    Finset.univ.biUnion fun i : ι ↦
      ((exists_unique_subset_powersOfTwoZMod (k i) (g i)).choose.1).image (Pi.single i)
  have hSA : S ⊆ A := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩
    rcases Finset.mem_image.mp hvi with ⟨x, hx, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨x,
      (exists_unique_subset_powersOfTwoZMod (k i) (g i)).choose.2 hx, rfl⟩⟩
  have hSc : S.card ≤ s := (Finset.card_le_card hSA).trans (hAcard ▸ hms)
  have hSsum : ∑ v ∈ S, v = g := by
    ext i
    rw [Finset.sum_apply, Finset.sum_biUnion]
    · rw [Finset.sum_eq_single i]
      · rw [Finset.sum_image (fun _ _ _ _ h ↦ Pi.single_injective i h)]
        simp only [Pi.single_eq_same]
        exact (exists_unique_subset_powersOfTwoZMod (k i) (g i)).choose_spec.1
      · intro j _ hji
        rw [Finset.sum_image (fun _ _ _ _ h ↦ Pi.single_injective j h)]
        simp [Pi.single_eq_of_ne (Ne.symm hji)]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    · intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      rcases Finset.mem_image.mp hv₁ with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hv₂ with ⟨_, _, heq⟩
      have hcoord := congrFun heq i₁
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hcoord
      exact zero_notMem_powersOfTwoZMod (k i₁) (hcoord ▸
        ((exists_unique_subset_powersOfTwoZMod (k i₁) (g i₁)).choose.2 hx))
  refine ⟨⟨S, hSA, hSc⟩, hSsum, ?_⟩
  rintro ⟨T, hTA, _⟩ hTsum
  apply Subtype.ext
  ext v
  constructor
  · intro hvT
    rcases Finset.mem_biUnion.mp (hTA hvT) with ⟨i, _, hvi⟩
    rcases Finset.mem_image.mp hvi with ⟨x, hx, rfl⟩
    let Ti : Finset (ZMod (2 ^ (k i))) :=
      (powersOfTwoZMod (k i)).filter fun y ↦ Pi.single i y ∈ T
    have hTisub : Ti ⊆ powersOfTwoZMod (k i) := Finset.filter_subset _ _
    have hTisum : ∑ y ∈ Ti, y = g i := by
      have hcoord := congrFun hTsum i
      rw [Finset.sum_apply] at hcoord
      have hT_split : (∑ w ∈ T, w i) = ∑ y ∈ Ti, y := by
        rw [← Finset.sum_subset (s₁ := Ti.image (Pi.single i)) (s₂ := T)]
        · rw [Finset.sum_image (fun _ _ _ _ h ↦ Pi.single_injective i h)]
          simp only [Pi.single_eq_same]
        · intro w hw
          rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
          exact (Finset.mem_filter.mp hy).2
        · intro w hwT hwNot
          rcases Finset.mem_biUnion.mp (hTA hwT) with ⟨j, _, hwj⟩
          rcases Finset.mem_image.mp hwj with ⟨y, hy, rfl⟩
          by_cases hji : j = i
          · subst hji
            exfalso
            apply hwNot
            exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hwT⟩, rfl⟩
          · exact Pi.single_eq_of_ne (M := fun i : ι ↦ ZMod (2 ^ (k i))) (Ne.symm hji) y
      rw [← hT_split, hcoord]
    have hTieq : Ti = (exists_unique_subset_powersOfTwoZMod (k i) (g i)).choose.1 :=
      congrArg Subtype.val ((exists_unique_subset_powersOfTwoZMod (k i) (g i)).unique
        (y₁ := ⟨Ti, hTisub⟩) hTisum
        (exists_unique_subset_powersOfTwoZMod (k i) (g i)).choose_spec.1)
    have hxTi : x ∈ Ti := Finset.mem_filter.mpr ⟨hx, hvT⟩
    rw [hTieq] at hxTi
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨x, hxTi, rfl⟩⟩
  · intro hvS
    rcases Finset.mem_biUnion.mp hvS with ⟨i, _, hvi⟩
    rcases Finset.mem_image.mp hvi with ⟨x, hx, rfl⟩
    let Ti : Finset (ZMod (2 ^ (k i))) :=
      (powersOfTwoZMod (k i)).filter fun y ↦ Pi.single i y ∈ T
    have hTisub : Ti ⊆ powersOfTwoZMod (k i) := Finset.filter_subset _ _
    have hTisum : ∑ y ∈ Ti, y = g i := by
      have hcoord := congrFun hTsum i
      rw [Finset.sum_apply] at hcoord
      have hT_split : (∑ w ∈ T, w i) = ∑ y ∈ Ti, y := by
        rw [← Finset.sum_subset (s₁ := Ti.image (Pi.single i)) (s₂ := T)]
        · rw [Finset.sum_image (fun _ _ _ _ h ↦ Pi.single_injective i h)]
          simp only [Pi.single_eq_same]
        · intro w hw
          rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
          exact (Finset.mem_filter.mp hy).2
        · intro w hwT hwNot
          rcases Finset.mem_biUnion.mp (hTA hwT) with ⟨j, _, hwj⟩
          rcases Finset.mem_image.mp hwj with ⟨y, hy, rfl⟩
          by_cases hji : j = i
          · subst hji
            exfalso
            apply hwNot
            exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hwT⟩, rfl⟩
          · exact Pi.single_eq_of_ne (M := fun i : ι ↦ ZMod (2 ^ (k i))) (Ne.symm hji) y
      rw [← hT_split, hcoord]
    have hTieq : Ti = (exists_unique_subset_powersOfTwoZMod (k i) (g i)).choose.1 :=
      congrArg Subtype.val ((exists_unique_subset_powersOfTwoZMod (k i) (g i)).unique
        (y₁ := ⟨Ti, hTisub⟩) hTisum
        (exists_unique_subset_powersOfTwoZMod (k i) (g i)).choose_spec.1)
    rw [← hTieq] at hx
    exact (Finset.mem_filter.mp hx).2

/-- **Proposition 4 (Section 4, lines 270–274)**: for positive integers $m \le s$, a finite
abelian group $G$ has a perfect restricted $s$-basis of size $m$ if and only if $|G| = 2^m$. -/
theorem exists_isPerfectRestrictedAddBasis_iff_card_eq_two_pow
    {G : Type*} [AddCommGroup G] [Finite G] {m s : ℕ} (_hm : 0 < m) (hms : m ≤ s) :
    (∃ A : Finset G, A.card = m ∧ IsPerfectRestrictedAddBasis A s) ↔
      Nat.card G = 2 ^ m := by
  let _ := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]
  constructor
  · rintro ⟨A, hAcard, hA⟩
    have hcardG := hA.card_group_eq
    rw [hAcard] at hcardG
    have hidx : s + 1 = (m + 1) + (s - m) := by omega
    rw [hidx, Finset.range_add_eq_union (m + 1) (s - m), Finset.sum_union,
      Nat.sum_range_choose m, Finset.sum_map] at hcardG
    · have hzero :
          (∑ x ∈ Finset.range (s - m), m.choose (addLeftEmbedding (m + 1) x)) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        change m.choose (m + 1 + x) = 0
        exact Nat.choose_eq_zero_of_lt (by omega : m < m + 1 + x)
      omega
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_map.mp hx2 with ⟨y, _, rfl⟩
      have hx1' := Finset.mem_range.mp hx1
      change m + 1 + y < m + 1 at hx1'
      omega
  · intro hcard
    classical
    obtain ⟨ι, p, e, _, hp, he, ⟨iso⟩⟩ := AddCommGroup.exists_pi_zmod_prime_pow_pos_addEquiv G
    let _ := Fintype.ofFinite ι
    have : ∀ i : ι, NeZero (p i ^ e i) := fun i ↦ ⟨pow_ne_zero _ (hp i).ne_zero⟩
    have hprod : ∏ i : ι, p i ^ e i = 2 ^ m := by
      have hc := Fintype.card_congr iso.toEquiv
      rw [Fintype.card_pi] at hc
      simp_rw [ZMod.card] at hc
      omega
    have hp2 : ∀ i : ι, p i = 2 := by
      intro i
      have hdvd : p i ∣ 2 ^ m := dvd_trans
        (dvd_pow_self (p i) (he i).ne')
        (hprod ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
      exact (Nat.prime_dvd_prime_iff_eq (hp i) Nat.prime_two).mp
        ((hp i).dvd_of_dvd_pow hdvd)
    have hsum_e : ∑ i : ι, e i = m := by
      have hpow : 2 ^ (∑ i : ι, e i) = 2 ^ m := by
        rw [← Finset.prod_pow_eq_pow_sum]
        simpa [hp2] using hprod
      exact Nat.pow_right_injective (by omega) hpow
    let iso2 : (∀ i : ι, ZMod (p i ^ e i)) ≃+ (∀ i : ι, ZMod (2 ^ e i)) :=
      AddEquiv.piCongrRight fun i ↦ (ZMod.ringEquivCongr (by rw [hp2 i])).toAddEquiv
    obtain ⟨B, hBcard, hB⟩ := exists_isPerfectRestrictedAddBasis_pi_two_pow e (hsum_e ▸ hms)
    refine ⟨B.map (iso.trans iso2).symm.toEquiv.toEmbedding, ?_, ?_⟩
    · rw [Finset.card_map, hBcard, hsum_e]
    · exact hB.addEquiv_congr (iso.trans iso2).symm

end PropositionFour

section PropositionFive

/-- **Proposition 5 (Section 4, lines 280–284)**: for every positive integer $s$, the cyclic group
$\mathbb{Z}_{2^{s+1}-1}$ has a perfect restricted $s$-basis of size $s + 1$. -/
theorem exists_isPerfectRestrictedAddBasis_zmod_two_pow_sub_one {s : ℕ} (hs : 0 < s) :
    ∃ A : Finset (ZMod (2 ^ (s + 1) - 1)),
      A.card = s + 1 ∧ IsPerfectRestrictedAddBasis A s := by
  have hmod_gt : 2 < 2 ^ (s + 1) - 1 := by
    have hpow : 2 ^ 2 ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ s + 1)
    omega
  have : NeZero (2 ^ (s + 1) - 1) := ⟨by omega⟩
  let f : ℕ → ZMod (2 ^ (s + 1) - 1) := fun j ↦ ((2 ^ j : ℕ) : ZMod (2 ^ (s + 1) - 1))
  have hinj : Set.InjOn f (Finset.range (s + 1) : Set ℕ) := by
    intro a ha b hb heq
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    have hlt_a : 2 ^ a < 2 ^ (s + 1) - 1 := by
      have h1 : 2 ^ a ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by omega : a ≤ s)
      have h2 : 2 ^ (s + 1) = 2 * 2 ^ s := pow_succ' 2 s
      have h3 : 2 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs
      omega
    have hlt_b : 2 ^ b < 2 ^ (s + 1) - 1 := by
      have h1 : 2 ^ b ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by omega : b ≤ s)
      have h2 : 2 ^ (s + 1) = 2 * 2 ^ s := pow_succ' 2 s
      have h3 : 2 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs
      omega
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hlt_a, ZMod.val_natCast_of_lt hlt_b] at hval
    exact Nat.pow_right_injective (by omega) hval
  let A : Finset (ZMod (2 ^ (s + 1) - 1)) := (Finset.range (s + 1)).image f
  have hAcard : A.card = s + 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hfull : ∑ j ∈ Finset.range (s + 1), 2 ^ j = 2 ^ (s + 1) - 1 := by
    generalize s + 1 = m
    induction m with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ']
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega
  refine ⟨A, hAcard, IsPerfectRestrictedAddBasis.of_card_group_eq ?_ ?_⟩
  · intro g
    have hg_lt : g.val < 2 ^ (s + 1) := lt_trans (ZMod.val_lt g) (by omega)
    rcases exists_unique_binary_subset (s + 1) g.val hg_lt with ⟨⟨J, hJ⟩, hJsum, _⟩
    have hJ_ne_univ : J ≠ Finset.range (s + 1) := by
      intro hJu
      change ∑ j ∈ J, 2 ^ j = g.val at hJsum
      rw [hJu, hfull] at hJsum
      have hgv := ZMod.val_lt g
      omega
    have hJ_ssub : J ⊂ Finset.range (s + 1) := Finset.ssubset_iff_subset_ne.mpr ⟨hJ, hJ_ne_univ⟩
    have hJ_card : J.card ≤ s := by
      have hlt := Finset.card_lt_card hJ_ssub
      rw [Finset.card_range] at hlt
      omega
    let S : Finset (ZMod (2 ^ (s + 1) - 1)) := J.image f
    refine ⟨S, Finset.image_subset_image hJ, (Finset.card_image_le).trans hJ_card, ?_⟩
    rw [Finset.sum_image (fun a ha b hb h ↦ hinj (hJ ha) (hJ hb) h)]
    have hcast : (∑ j ∈ J, f j) = ((∑ j ∈ J, 2 ^ j : ℕ) : ZMod (2 ^ (s + 1) - 1)) := by
      simp [f]
    rw [hcast, hJsum, ZMod.natCast_zmod_val]
  · rw [ZMod.card, hAcard]
    have hsum := Nat.sum_range_choose (s + 1)
    rw [Finset.sum_range_succ, Nat.choose_self] at hsum
    omega

end PropositionFive

section PropositionSix

/-- **Proposition 8 (Section 4, lines 305–309)**: for every positive integer $s$, the elementary
abelian $2$-group $\mathbb{Z}_2^{2s}$ has a perfect restricted $s$-basis of size $2s + 1$. -/
theorem exists_isPerfectRestrictedAddBasis_elemAbelian2 {s : ℕ} (hs : 0 < s) :
    ∃ A : Finset (Fin (2 * s) → ZMod 2),
      A.card = 2 * s + 1 ∧ IsPerfectRestrictedAddBasis A s := by
  let e : Fin (2 * s) → (Fin (2 * s) → ZMod 2) := fun i ↦ Pi.single i 1
  let eAll : Fin (2 * s) → ZMod 2 := fun _ ↦ 1
  have heAll_notMem : eAll ∉ Finset.univ.image e := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i heq
    have hj : ∃ j : Fin (2 * s), j ≠ i := by
      refine ⟨if i = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩, ?_⟩
      split_ifs with hi0
      · intro h
        have hval := congrArg Fin.val h
        have hi0' := congrArg Fin.val hi0
        simp at hval hi0'
        omega
      · exact Ne.symm hi0
    rcases hj with ⟨j, hji⟩
    have hcoord := congrFun heq j
    simp only [e, Pi.single_eq_of_ne hji, eAll] at hcoord
    revert hcoord
    decide
  have he_inj : Function.Injective e := by
    intro i j h
    by_contra hij
    have hc := congrFun h i
    simp only [e, Pi.single_eq_same, Pi.single_eq_of_ne hij] at hc
    revert hc
    decide
  let A : Finset (Fin (2 * s) → ZMod 2) := insert eAll (Finset.univ.image e)
  have hAcard : A.card = 2 * s + 1 := by
    rw [Finset.card_insert_of_notMem heAll_notMem,
      Finset.card_image_of_injective _ he_inj,
      Finset.card_fin]
  refine ⟨A, hAcard, IsPerfectRestrictedAddBasis.of_card_group_eq ?_ ?_⟩
  · intro g
    let J : Finset (Fin (2 * s)) := Finset.univ.filter fun i ↦ g i = 1
    by_cases hJ : J.card ≤ s
    · refine ⟨J.image e, Finset.Subset.trans (Finset.image_subset_image (Finset.subset_univ J))
        (Finset.subset_insert _ _), (Finset.card_image_le).trans hJ, ?_⟩
      rw [Finset.sum_image (fun _ _ _ _ h ↦ he_inj h)]
      ext i
      rw [Finset.sum_apply]
      by_cases hi : i ∈ J
      · rw [Finset.sum_eq_single i]
        · simp only [e, Pi.single_eq_same]
          exact ((Finset.mem_filter.mp hi).2).symm
        · intro j _ hji
          simp [e, Pi.single_eq_of_ne (Ne.symm hji)]
        · intro hni; exact absurd hi hni
      · rw [Finset.sum_eq_zero]
        · have hgi : g i ≠ 1 := fun h1 ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
          have hgi0 : g i = 0 := by
            generalize hgi' : g i = x
            fin_cases x
            · rfl
            · exact absurd hgi' hgi
          exact hgi0.symm
        · intro j hj
          have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
          simp [e, Pi.single_eq_of_ne (Ne.symm hji)]
    · let K : Finset (Fin (2 * s)) := Finset.univ \ J
      have hKcard : K.card ≤ s - 1 := by
        have hJK : J.card + K.card = 2 * s := by
          dsimp only [K]
          rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J), Finset.card_fin]
        omega
      let S : Finset (Fin (2 * s) → ZMod 2) := insert eAll (K.image e)
      have heAll_not_K : eAll ∉ K.image e := fun h ↦
        heAll_notMem (Finset.image_subset_image (Finset.subset_univ K) h)
      have hScard : S.card ≤ s := by
        rw [Finset.card_insert_of_notMem heAll_not_K]
        have h1 : (K.image e).card ≤ K.card := Finset.card_image_le
        omega
      refine ⟨S, Finset.insert_subset (Finset.mem_insert_self _ _)
        (Finset.Subset.trans (Finset.image_subset_image (Finset.subset_univ K))
          (Finset.subset_insert _ _)), hScard, ?_⟩
      rw [Finset.sum_insert heAll_not_K,
        Finset.sum_image (fun _ _ _ _ h ↦ he_inj h)]
      ext i
      rw [Pi.add_apply, Finset.sum_apply]
      by_cases hi : i ∈ K
      · rw [Finset.sum_eq_single i]
        · simp only [eAll, e, Pi.single_eq_same]
          have hgi : g i ≠ 1 := fun h1 ↦
            (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
          rcases Fin.exists_fin_two.mp ⟨g i, rfl⟩ with h0 | h1
          · rw [h0]; rfl
          · exact absurd h1 hgi
        · intro j _ hji
          simp [e, Pi.single_eq_of_ne (Ne.symm hji)]
        · intro hni; exact absurd hi hni
      · rw [Finset.sum_eq_zero]
        · have hiJ : i ∈ J := by
            by_contra hniJ
            exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hniJ⟩)
          simp only [eAll, add_zero]
          exact ((Finset.mem_filter.mp hiJ).2).symm
        · intro j hj
          have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
          simp [e, Pi.single_eq_of_ne (Ne.symm hji)]
  · rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, hAcard]
    have hfull := Nat.sum_range_choose (2 * s + 1)
    have hidx : 2 * s + 1 + 1 = (s + 1) + (s + 1) := by omega
    rw [hidx, Finset.range_add_eq_union (s + 1) (s + 1), Finset.sum_union, Finset.sum_map] at hfull
    · have hsym : (∑ x ∈ Finset.range (s + 1),
          (2 * s + 1).choose (addLeftEmbedding (s + 1) x)) =
          ∑ x ∈ Finset.range (s + 1), (2 * s + 1).choose x := by
        have h1 : (∑ x ∈ Finset.range (s + 1),
            (2 * s + 1).choose (addLeftEmbedding (s + 1) x)) =
            ∑ x ∈ Finset.range (s + 1), (2 * s + 1).choose (s + 1 - 1 - x) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hx' := Finset.mem_range.mp hx
          change (2 * s + 1).choose (s + 1 + x) = (2 * s + 1).choose (s + 1 - 1 - x)
          have hc := Nat.choose_symm (by omega : s + 1 + x ≤ 2 * s + 1)
          have hsub : 2 * s + 1 - (s + 1 + x) = s + 1 - 1 - x := by omega
          rw [hsub] at hc
          exact hc.symm
        rw [h1, Finset.sum_range_reflect (fun x ↦ (2 * s + 1).choose x) (s + 1)]
      rw [hsym, pow_succ', ← two_mul] at hfull
      omega
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_map.mp hx2 with ⟨y, _, rfl⟩
      have hx1' := Finset.mem_range.mp hx1
      change s + 1 + y < s + 1 at hx1'
      omega

end PropositionSix

end Papers.arxiv_2211_13675
