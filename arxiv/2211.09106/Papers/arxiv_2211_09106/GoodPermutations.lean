module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinrui Jia, Ola Svensson, Weiqiang Yuan,
   "The Exact Bipartite Matching Polytope Has Exponential Extension Complexity",
   arXiv:2211.09106, https://arxiv.org/abs/2211.09106. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Existence of Good Permutations (`lem:goodpermutations`)

This module proves Lemma `lem:goodpermutations` (`parts/proof.tex:863-908`) unconditionally under
standard Lean axioms via a purely combinatorial counting version of the probabilistic method:
for every sufficiently large `k` (explicitly `k ≥ 400000`), there exists a family of bijections
`σ_t : { x : Fin (2 * k + 3) // x ∉ t } ≃ Fin (2 * k)` indexed by 3-element subsets `t` of
`Fin (2 * k + 3)` such that every family `S` of at least `10 * k` triples contains `t, t' ∈ S`
and two elements `v₁, v₂ ∈ t' \ t` separated by `σ_t` across `{0, …, k - 1}` and
`{k, …, 2 * k - 1}`.

## Main definitions

* `Papers.arxiv_2211_09106.Triple`: 3-element subsets of `Fin m`.
* `Papers.arxiv_2211_09106.GoodPermFamily`: a family of bijections
  `σ : (t : Triple (2 * k + 3)) → ({ x : Fin (2 * k + 3) // x ∉ t.1 } ≃ Fin (2 * k))`
  satisfying the separation property of Lemma `lem:goodpermutations`.

## Main results

* `Papers.arxiv_2211_09106.goodPermK0`: explicit threshold `k₀ = 400000`.
* `Papers.arxiv_2211_09106.lemma_goodpermutations`: for all `k ≥ goodPermK0`, there exists a
  `GoodPermFamily k`.
-/

public section

namespace Papers.arxiv_2211_09106

open Finset

/-- A 3-element subset of `Fin m`. -/
abbrev Triple (m : ℕ) : Type :=
  { t : Finset (Fin m) // t.card = 3 }

/-- The separation property of Lemma `lem:goodpermutations` (`parts/proof.tex:863-866`) for a family
of bijections `σ_t : ([2k + 3] \ t) ≃ [2k]`: for every subset `S` of triples with `|S| ≥ 10k`,
there exist `t, t' ∈ S` and `v₁, v₂ ∈ t' \ t` such that `(σ_t v₁).val < k ≤ (σ_t v₂).val`. -/
def IsGoodPermFamily (k : ℕ)
    (σ : (t : Triple (2 * k + 3)) → ({ x : Fin (2 * k + 3) // x ∉ t.1 } ≃ Fin (2 * k))) : Prop :=
  ∀ S : Finset (Triple (2 * k + 3)), 10 * k ≤ S.card →
    ∃ t ∈ S, ∃ t' ∈ S, ∃ (v₁ v₂ : Fin (2 * k + 3)) (hv₁ : v₁ ∈ t'.1 ∧ v₁ ∉ t.1)
      (hv₂ : v₂ ∈ t'.1 ∧ v₂ ∉ t.1),
      (σ t ⟨v₁, hv₁.2⟩).val < k ∧ k ≤ (σ t ⟨v₂, hv₂.2⟩).val

/-- Explicit constant threshold `k₀ = 400000` (satisfying `k₀ ≥ 400`) above which the counting
union bound for Lemma `lem:goodpermutations` holds. -/
@[expose] def goodPermK0 : ℕ := 400000

/-- Explicit value of `goodPermK0`. -/
theorem goodPermK0_eq : goodPermK0 = 400000 := by rfl

/-- `goodPermK0` is strictly positive. -/
theorem goodPermK0_pos : 0 < goodPermK0 := by decide

/-- `goodPermK0` is at least `400`. -/
theorem goodPermK0_ge_400 : 400 ≤ goodPermK0 := by decide

/-- Every `s ≥ 100` satisfies `(2 * s + 3) ^ 12 < 2 ^ s`. -/
private theorem pow_twelve_lt_two_pow {s : ℕ} (hs : 100 ≤ s) :
    (2 * s + 3) ^ 12 < 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hstep : 32 * (2 * (n + 1) + 3) ≤ 33 * (2 * n + 3) := by omega
    have hpow : 32 ^ 12 * (2 * (n + 1) + 3) ^ 12 ≤ 33 ^ 12 * (2 * n + 3) ^ 12 := by
      rw [← mul_pow, ← mul_pow]
      exact Nat.pow_le_pow_left hstep 12
    have hconst : 33 ^ 12 < 2 * 32 ^ 12 := by norm_num
    have hpos : 0 < (2 * n + 3) ^ 12 := by positivity
    have h1 : 32 ^ 12 * (2 * (n + 1) + 3) ^ 12 < 2 * 32 ^ 12 * (2 * n + 3) ^ 12 :=
      lt_of_le_of_lt hpow (Nat.mul_lt_mul_of_pos_right hconst hpos)
    have h2 : (2 * (n + 1) + 3) ^ 12 < 2 * (2 * n + 3) ^ 12 := by
      have h32 : 0 < 32 ^ 12 := by positivity
      have h1' : 32 ^ 12 * (2 * (n + 1) + 3) ^ 12 < 32 ^ 12 * (2 * (2 * n + 3) ^ 12) := by
        linarith
      exact Nat.lt_of_mul_lt_mul_left h1'
    calc (2 * (n + 1) + 3) ^ 12
        < 2 * (2 * n + 3) ^ 12 := h2
      _ < 2 * 2 ^ n := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
      _ = 2 ^ (n + 1) := by ring

/-- Central binomial lower bound: `2 ^ (2 * k) ≤ (2 * k + 1) * (2 * k).choose k`. -/
private theorem two_pow_le_mul_centralBinom (k : ℕ) :
    2 ^ (2 * k) ≤ (2 * k + 1) * (2 * k).choose k := by
  have hsum := Nat.sum_range_choose (2 * k)
  calc 2 ^ (2 * k)
      = ∑ i ∈ Finset.range (2 * k + 1), (2 * k).choose i := hsum.symm
    _ ≤ ∑ _i ∈ Finset.range (2 * k + 1), (2 * k).choose k := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have := Nat.choose_le_middle i (2 * k)
        simpa [Nat.mul_div_cancel_left k (by norm_num : 0 < 2)] using this
    _ = (2 * k + 1) * (2 * k).choose k := by simp

/-- Crude upper bound `6 * n.choose 3 ≤ n ^ 3`. -/
private theorem six_mul_choose_three_le (n : ℕ) : 6 * n.choose 3 ≤ n ^ 3 := by
  have h : n.choose 3 * 6 = n * (n - 1) * (n - 2) := by
    have h1 := Nat.descFactorial_eq_factorial_mul_choose n 3
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one] at h1
    change (n - 2) * ((n - 1) * n) = 6 * n.choose 3 at h1
    have hcomm : (n - 2) * ((n - 1) * n) = n * (n - 1) * (n - 2) := by ring
    linarith
  have hle : n * (n - 1) * (n - 2) ≤ n * n * n :=
    Nat.mul_le_mul (Nat.mul_le_mul_left n (Nat.sub_le n 1)) (Nat.sub_le n 2)
  have hcube : n * n * n = n ^ 3 := by ring
  linarith

/-- For any fixed triple `t` in `Fin (2 * k + 3)`, at most `6 * k + 1` triples `t'` satisfy
`2 ≤ (t.1 ∩ t'.1).card`. -/
private theorem card_triples_inter_ge_two_le (k : ℕ) (t : Triple (2 * k + 3)) :
    (Finset.univ.filter fun t' : Triple (2 * k + 3) ↦ 2 ≤ (t.1 ∩ t'.1).card).card ≤
      6 * k + 1 := by
  classical
  let big := Finset.univ.filter fun t' : Triple (2 * k + 3) ↦ 2 ≤ (t.1 ∩ t'.1).card
  let target : Finset (Option (Fin (2 * k + 3) × Fin (2 * k + 3))) :=
    insert none ((t.1 ×ˢ (Finset.univ \ t.1)).image some)
  have htarget_card : target.card ≤ 6 * k + 1 := by
    have h1 : target.card ≤ ((t.1 ×ˢ (Finset.univ \ t.1)).image some).card + 1 :=
      Finset.card_insert_le none ((t.1 ×ˢ (Finset.univ \ t.1)).image some)
    have h2 : ((t.1 ×ˢ (Finset.univ \ t.1)).image some).card ≤
        (t.1 ×ˢ (Finset.univ \ t.1)).card := Finset.card_image_le
    have h3 : (t.1 ×ˢ (Finset.univ \ t.1)).card = 6 * k := by
      rw [Finset.card_product, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Fintype.card_fin, t.2]
      omega
    omega
  -- Map each `t' ∈ big` to `none` if `t' = t`, else `some (x, y)` with `x ∈ t \ t'`, `y ∈ t' \ t`
  have hmap : ∀ t' ∈ big, ∃ p ∈ target,
      match p with
      | none => t' = t
      | some (x, y) => t'.1 = insert y (t.1.erase x) := by
    intro t' ht'
    by_cases heq : t' = t
    · exact ⟨none, Finset.mem_insert_self _ _, heq⟩
    · have hge2 : 2 ≤ (t.1 ∩ t'.1).card := (Finset.mem_filter.mp ht').2
      have hne_set : t.1 ≠ t'.1 := fun h ↦ heq (Subtype.ext h.symm)
      have hlt3 : (t.1 ∩ t'.1).card < 3 := by
        by_contra hge3
        push Not at hge3
        have hle : (t.1 ∩ t'.1).card ≤ t.1.card := Finset.card_le_card Finset.inter_subset_left
        have heq_l : t.1 ∩ t'.1 = t.1 :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have heq_r : t.1 ∩ t'.1 = t'.1 :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [t'.2]; omega)
        exact hne_set (heq_l.symm.trans heq_r)
      have hcard_inter : (t.1 ∩ t'.1).card = 2 := by omega
      have hcard_s1 : (t.1 \ t'.1).card = 1 := by
        have := Finset.card_sdiff_add_card_inter t.1 t'.1
        rw [t.2, hcard_inter] at this
        omega
      have hcard_s2 : (t'.1 \ t.1).card = 1 := by
        have := Finset.card_sdiff_add_card_inter t'.1 t.1
        rw [t'.2, Finset.inter_comm, hcard_inter] at this
        omega
      rcases Finset.card_eq_one.mp hcard_s1 with ⟨x, hx⟩
      rcases Finset.card_eq_one.mp hcard_s2 with ⟨y, hy⟩
      have hx_mem : x ∈ t.1 \ t'.1 := by rw [hx]; simp
      have hy_mem : y ∈ t'.1 \ t.1 := by rw [hy]; simp
      have hx_t : x ∈ t.1 := (Finset.mem_sdiff.mp hx_mem).1
      have hy_not_t : y ∉ t.1 := (Finset.mem_sdiff.mp hy_mem).2
      refine ⟨some (x, y), Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨(x, y), Finset.mem_product.mpr ⟨hx_t, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy_not_t⟩⟩,
          rfl⟩), ?_⟩
      ext z
      simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · intro hz
        by_cases hzt : z ∈ t.1
        · right
          refine ⟨?_, hzt⟩
          intro hzx
          subst hzx
          exact (Finset.mem_sdiff.mp hx_mem).2 hz
        · left
          have hz_s : z ∈ t'.1 \ t.1 := Finset.mem_sdiff.mpr ⟨hz, hzt⟩
          rw [hy, Finset.mem_singleton] at hz_s
          exact hz_s
      · rintro (rfl | ⟨hzx, hzt⟩)
        · exact (Finset.mem_sdiff.mp hy_mem).1
        · by_contra hnot
          have hz_s : z ∈ t.1 \ t'.1 := Finset.mem_sdiff.mpr ⟨hzt, hnot⟩
          rw [hx, Finset.mem_singleton] at hz_s
          exact hzx hz_s
  choose f hf_mem hf_eq using hmap
  have hcard_le : big.card ≤ target.card := by
    refine Finset.card_le_card_of_injOn (fun t' ↦ if h : t' ∈ big then f t' h else none) ?_ ?_
    · intro t' ht'
      have ht'' : t' ∈ big := Finset.mem_coe.mp ht'
      simp only [ht'', ↓reduceDIte, Finset.mem_coe]
      exact hf_mem t' ht''
    · intro t₁ ht₁ t₂ ht₂ heq
      have ht₁' : t₁ ∈ big := Finset.mem_coe.mp ht₁
      have ht₂' : t₂ ∈ big := Finset.mem_coe.mp ht₂
      simp only [ht₁', ht₂', ↓reduceDIte] at heq
      have h1 := hf_eq t₁ ht₁'
      have h2 := hf_eq t₂ ht₂'
      rw [heq] at h1
      cases hp : f t₂ ht₂' with
      | none =>
        rw [hp] at h1 h2
        exact h1.trans h2.symm
      | some xy =>
        rcases xy with ⟨x, y⟩
        rw [hp] at h1 h2
        exact Subtype.ext (h1.trans h2.symm)
  exact hcard_le.trans htarget_card

/-- Complement of a triple `t` in `Fin (2 * k + 3)`. -/
private abbrev Compl (k : ℕ) (t : Triple (2 * k + 3)) : Type :=
  { x : Fin (2 * k + 3) // x ∉ t.1 }

/-- Cardinality of `Compl k t` is `2 * k`. -/
private theorem card_compl (k : ℕ) (t : Triple (2 * k + 3)) :
    Fintype.card (Compl k t) = 2 * k := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, t.2]
  omega

/-- A `k`-subset `A` of `Compl k t` is bad for `(t, S)` if every `t' ∈ S` with `|t ∩ t'| ≤ 1`
has `t' \ t` monochromatic with respect to `A`. -/
private def IsBadSubset {k : ℕ} (t : Triple (2 * k + 3))
    (S : Finset (Triple (2 * k + 3))) (A : Finset (Compl k t)) : Prop :=
  ∀ t' ∈ S, (t.1 ∩ t'.1).card ≤ 1 →
    ∀ u v : Compl k t, u.1 ∈ t'.1 → v.1 ∈ t'.1 → (u ∈ A ↔ v ∈ A)

private instance instDecidableIsBadSubset {k : ℕ} (t : Triple (2 * k + 3))
    (S : Finset (Triple (2 * k + 3))) (A : Finset (Compl k t)) :
    Decidable (IsBadSubset t S A) :=
  inferInstanceAs (Decidable (∀ t' ∈ S, (t.1 ∩ t'.1).card ≤ 1 →
    ∀ u v : Compl k t, u.1 ∈ t'.1 → v.1 ∈ t'.1 → (u ∈ A ↔ v ∈ A)))

/-- Key component-counting bound: for `k ≥ goodPermK0`, `t ∈ S`, and `S.card = 10 * k`, the number
of `k`-subsets `A` of `Compl k t` satisfying `IsBadSubset t S A` is strictly controlled so that
`badCount * (2 * k + 3) ^ 4 < (2 * k).choose k`. -/
private theorem card_badSubsets_mul_lt {k : ℕ} (hk : goodPermK0 ≤ k)
    (t : Triple (2 * k + 3)) (S : Finset (Triple (2 * k + 3))) (hS : S.card = 10 * k) :
    (Finset.univ.filter fun A : { s : Finset (Compl k t) // s.card = k } ↦
      IsBadSubset t S A.1).card * (2 * k + 3) ^ 4 < (2 * k).choose k := by
  classical
  let S' := S.filter fun t' ↦ (t.1 ∩ t'.1).card ≤ 1
  have hS'_card : 4 * k - 1 ≤ S'.card := by
    have hbad_le : (S.filter fun t' ↦ ¬ (t.1 ∩ t'.1).card ≤ 1).card ≤ 6 * k + 1 := by
      refine (Finset.card_le_card ?_).trans (card_triples_inter_ge_two_le k t)
      intro t' ht'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht' ⊢
      omega
    have hsplit := Finset.card_filter_add_card_filter_not (s := S)
      (p := fun t' ↦ (t.1 ∩ t'.1).card ≤ 1)
    rw [hS] at hsplit
    dsimp only [S']
    omega
  -- Equivalence relation on `Compl k t` generated by co-membership in `t' ∈ S'`
  let adj : Compl k t → Compl k t → Prop := fun u v ↦ ∃ t' ∈ S', u.1 ∈ t'.1 ∧ v.1 ∈ t'.1
  let setoid : Setoid (Compl k t) := ⟨Relation.EqvGen adj, Relation.EqvGen.is_equivalence adj⟩
  let Q := Quotient setoid
  let r : ℕ := Fintype.card Q
  -- Step 1: Every bad `k`-subset is constant on equivalence classes, hence `badCount ≤ 2 ^ r`
  let badFin := Finset.univ.filter fun A : { s : Finset (Compl k t) // s.card = k } ↦
    IsBadSubset t S A.1
  have hbad_le_pow : badFin.card ≤ 2 ^ r := by
    let toQ : { s : Finset (Compl k t) // s.card = k } → Finset Q :=
      fun A ↦ Finset.univ.filter fun q : Q ↦ ∃ u : Compl k t, Quotient.mk setoid u = q ∧ u ∈ A.1
    have hinj : Set.InjOn toQ (badFin : Set _) := by
      intro A hA B hB hAB
      have hA_bad : IsBadSubset t S A.1 := (Finset.mem_filter.mp hA).2
      have hB_bad : IsBadSubset t S B.1 := (Finset.mem_filter.mp hB).2
      have hconst : ∀ (C : Finset (Compl k t)), IsBadSubset t S C →
          ∀ u v : Compl k t, Relation.EqvGen adj u v → (u ∈ C ↔ v ∈ C) := by
        intro C hC u v huv
        induction huv with
        | rel x y hxy =>
          rcases hxy with ⟨t', ht', hx, hy⟩
          exact hC t' (Finset.mem_filter.mp ht').1 (Finset.mem_filter.mp ht').2 x y hx hy
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      apply Subtype.ext
      ext u
      have hmem : Quotient.mk setoid u ∈ toQ A ↔ Quotient.mk setoid u ∈ toQ B := by rw [hAB]
      simp only [toQ, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      constructor
      · intro hu
        rcases hmem.mp ⟨u, rfl, hu⟩ with ⟨v, hvq, hvB⟩
        exact (hconst B.1 hB_bad v u (Quotient.exact hvq)).mp hvB
      · intro hu
        rcases hmem.mpr ⟨u, rfl, hu⟩ with ⟨v, hvq, hvA⟩
        exact (hconst A.1 hA_bad v u (Quotient.exact hvq)).mp hvA
    have hle := Finset.card_le_card_of_injOn toQ (fun _ _ ↦ Finset.mem_univ _) hinj
    simpa [r, Fintype.card_finset] using hle
  -- Step 2: Count non-singleton elements `W` and show `2 * r + W.card ≤ 4 * k`
  let W : Finset (Compl k t) :=
    Finset.univ.filter fun u : Compl k t ↦ ∃ v : Compl k t, v ≠ u ∧ Relation.EqvGen adj u v
  let fiber (q : Q) : Finset (Compl k t) :=
    Finset.univ.filter fun u : Compl k t ↦ Quotient.mk setoid u = q
  have hfiber_bound : ∀ q : Q, 2 ≤ 2 * (fiber q).card - (fiber q ∩ W).card := by
    intro q
    rcases Quotient.exists_rep q with ⟨u₀, rfl⟩
    have hu₀ : u₀ ∈ fiber (Quotient.mk setoid u₀) := by simp [fiber]
    have hpos : 1 ≤ (fiber (Quotient.mk setoid u₀)).card := Finset.card_pos.mpr ⟨u₀, hu₀⟩
    by_cases hgt : 2 ≤ (fiber (Quotient.mk setoid u₀)).card
    · have hsub : fiber (Quotient.mk setoid u₀) ⊆ W := by
        intro u hu
        have hne : ∃ v ∈ fiber (Quotient.mk setoid u₀), v ≠ u := by
          by_contra hall
          push Not at hall
          have hle1 : (fiber (Quotient.mk setoid u₀)).card ≤ 1 :=
            Finset.card_le_one.mpr fun a ha b hb ↦ (hall a ha).trans (hall b hb).symm
          omega
        rcases hne with ⟨v, hv, hvu⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ u, v, hvu, ?_⟩
        have huq : Quotient.mk setoid u = Quotient.mk setoid u₀ := (Finset.mem_filter.mp hu).2
        have hvq : Quotient.mk setoid v = Quotient.mk setoid u₀ := (Finset.mem_filter.mp hv).2
        exact Quotient.exact (huq.trans hvq.symm)
      have hinter : fiber (Quotient.mk setoid u₀) ∩ W = fiber (Quotient.mk setoid u₀) :=
        Finset.inter_eq_left.mpr hsub
      rw [hinter]
      omega
    · have h1 : (fiber (Quotient.mk setoid u₀)).card = 1 := by omega
      have hdisj : fiber (Quotient.mk setoid u₀) ∩ W = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro u hu
        rcases Finset.mem_inter.mp hu with ⟨huf, huW⟩
        rcases (Finset.mem_filter.mp huW).2 with ⟨v, hvu, huv⟩
        have hvf : v ∈ fiber (Quotient.mk setoid u₀) := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ v, ?_⟩
          exact (Quotient.sound huv).symm.trans (Finset.mem_filter.mp huf).2
        have heq_uv : v = u := Finset.card_le_one.mp h1.le v hvf u huf
        exact hvu heq_uv
      rw [hdisj, Finset.card_empty, h1]
  have hsum_fiber : ∑ q : Q, (fiber q).card = 2 * k := by
    have := Finset.card_eq_sum_card_fiberwise (f := Quotient.mk setoid)
      (s := (Finset.univ : Finset (Compl k t))) (t := (Finset.univ : Finset Q))
      (fun _ _ ↦ Finset.mem_univ _)
    rw [Finset.card_univ, card_compl] at this
    exact this.symm
  have hsum_inter : ∑ q : Q, (fiber q ∩ W).card = W.card := by
    have := Finset.card_eq_sum_card_fiberwise (f := Quotient.mk setoid)
      (s := W) (t := (Finset.univ : Finset Q)) (fun _ _ ↦ Finset.mem_univ _)
    rw [this]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    congr 1
    ext u
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, fiber]
    exact and_comm
  have h2r_W : 2 * r + W.card ≤ 4 * k := by
    have hstep : ∑ q : Q, (2 + (fiber q ∩ W).card) ≤ ∑ q : Q, 2 * (fiber q).card := by
      refine Finset.sum_le_sum fun q _ ↦ ?_
      have hq := hfiber_bound q
      have hle : (fiber q ∩ W).card ≤ (fiber q).card :=
        Finset.card_le_card Finset.inter_subset_left
      omega
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, hsum_inter, hsum_fiber] at hstep
    change r * 2 + W.card ≤ 2 * (2 * k) at hstep
    omega
  -- Step 3: Every `t' ∈ S'` lies in `W.image Subtype.val ∪ t.1`, giving `6 * (4k - 1) ≤ (W + 3)^3`
  let U : Finset (Fin (2 * k + 3)) := W.image Subtype.val ∪ t.1
  have hU_card : U.card ≤ W.card + 3 := by
    calc U.card ≤ (W.image Subtype.val).card + t.1.card := Finset.card_union_le _ _
      _ ≤ W.card + 3 := by rw [t.2]; exact Nat.add_le_add_right Finset.card_image_le 3
  have hS'_sub : ∀ t' ∈ S', t'.1 ∈ U.powersetCard 3 := by
    intro t' ht'
    rw [Finset.mem_powersetCard]
    refine ⟨?_, t'.2⟩
    intro x hx
    by_cases hxt : x ∈ t.1
    · exact Finset.mem_union_right _ hxt
    · apply Finset.mem_union_left
      rw [Finset.mem_image]
      refine ⟨⟨x, hxt⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hcard_sdiff : 2 ≤ (t'.1 \ t.1).card := by
        have := Finset.card_sdiff_add_card_inter t'.1 t.1
        have hinter : (t'.1 ∩ t.1).card ≤ 1 := by
          rw [Finset.inter_comm]
          exact (Finset.mem_filter.mp ht').2
        rw [t'.2] at this
        omega
      have hx_sdiff : x ∈ t'.1 \ t.1 := Finset.mem_sdiff.mpr ⟨hx, hxt⟩
      have hne : ∃ y ∈ t'.1 \ t.1, y ≠ x := by
        by_contra hall
        push Not at hall
        have hle1 : (t'.1 \ t.1).card ≤ 1 :=
          Finset.card_le_one.mpr fun a ha b hb ↦ (hall a ha).trans (hall b hb).symm
        omega
      rcases hne with ⟨y, hy, hyx⟩
      rcases Finset.mem_sdiff.mp hy with ⟨hyt', hyt⟩
      exact ⟨⟨y, hyt⟩, fun h ↦ hyx (congrArg Subtype.val h),
        Relation.EqvGen.rel _ _ ⟨t', ht', hx, hyt'⟩⟩
  have hS'_le_choose : S'.card ≤ U.card.choose 3 := by
    have hinj : Set.InjOn (fun t' : Triple (2 * k + 3) ↦ t'.1) (S' : Set _) :=
      fun _ _ _ _ h ↦ Subtype.ext h
    have hle := Finset.card_le_card_of_injOn (fun t' : Triple (2 * k + 3) ↦ t'.1) hS'_sub hinj
    simpa [Finset.card_powersetCard] using hle
  -- Step 4: Deduce `s := 2 * k - r ≥ 100` and `(2*k+3)^4 * (2*k+1) < 2^s`
  let s : ℕ := 2 * k - r
  have hr_le : r ≤ 2 * k := by omega
  have hW_le_2s : W.card ≤ 2 * s := by omega
  have hcube_bound : 6 * (4 * k - 1) ≤ (2 * s + 3) ^ 3 := by
    have h1 : 6 * S'.card ≤ 6 * U.card.choose 3 := Nat.mul_le_mul_left 6 hS'_le_choose
    have h2 : 6 * U.card.choose 3 ≤ U.card ^ 3 := six_mul_choose_three_le U.card
    have h3 : U.card ^ 3 ≤ (2 * s + 3) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h4 : 6 * (4 * k - 1) ≤ 6 * S'.card := Nat.mul_le_mul_left 6 hS'_card
    omega
  have hs_ge : 100 ≤ s := by
    by_contra hlt
    have hs99 : 2 * s + 3 ≤ 201 := by omega
    have hpow : (2 * s + 3) ^ 3 ≤ 201 ^ 3 := Nat.pow_le_pow_left hs99 3
    have hk_low : 6 * (4 * goodPermK0 - 1) ≤ 6 * (4 * k - 1) := by omega
    have h201 : 201 ^ 3 < 6 * (4 * goodPermK0 - 1) := by
      simp only [goodPermK0]; norm_num
    omega
  have h2s_pow : (2 * s + 3) ^ 12 < 2 ^ s := pow_twelve_lt_two_pow hs_ge
  -- Compare `(2 * k + 3) ^ 4 * (2 * k + 1) ≤ (2 * k + 3) ^ 5` with `2 ^ s` via
  -- `10 * (2 * k + 3) ≤ 6 * (4 * k - 1) ≤ (2 * s + 3) ^ 3` and `(2 * s + 3) ^ 15 < 100000 * 2 ^ s`.
  have h15_gen : ∀ t : ℕ, 100 ≤ t → (2 * t + 3) ^ 15 < 100000 * 2 ^ t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have hstep : 32 * (2 * (n + 1) + 3) ≤ 33 * (2 * n + 3) := by omega
      have hpow : 32 ^ 15 * (2 * (n + 1) + 3) ^ 15 ≤ 33 ^ 15 * (2 * n + 3) ^ 15 := by
        rw [← mul_pow, ← mul_pow]
        exact Nat.pow_le_pow_left hstep 15
      have hconst : 33 ^ 15 < 2 * 32 ^ 15 := by norm_num
      have hpos : 0 < (2 * n + 3) ^ 15 := by positivity
      have h1 : 32 ^ 15 * (2 * (n + 1) + 3) ^ 15 < 32 ^ 15 * (2 * (2 * n + 3) ^ 15) := by
        have := lt_of_le_of_lt hpow (Nat.mul_lt_mul_of_pos_right hconst hpos)
        linarith
      have h2 : (2 * (n + 1) + 3) ^ 15 < 2 * (2 * n + 3) ^ 15 :=
        Nat.lt_of_mul_lt_mul_left h1
      calc (2 * (n + 1) + 3) ^ 15
          < 2 * (2 * n + 3) ^ 15 := h2
        _ < 2 * (100000 * 2 ^ n) := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
        _ = 100000 * 2 ^ (n + 1) := by ring
  have h15 : (2 * s + 3) ^ 15 < 100000 * 2 ^ s := h15_gen s hs_ge
  have h10k : 10 * (2 * k + 3) ≤ (2 * s + 3) ^ 3 := by
    have : 10 * (2 * k + 3) ≤ 6 * (4 * k - 1) := by
      simp only [goodPermK0] at hk
      omega
    exact this.trans hcube_bound
  have h5_lt : (2 * k + 3) ^ 4 * (2 * k + 1) < 2 ^ s := by
    have hpow5 : 100000 * (2 * k + 3) ^ 5 ≤ (2 * s + 3) ^ 15 := by
      calc 100000 * (2 * k + 3) ^ 5
          = (10 * (2 * k + 3)) ^ 5 := by ring
        _ ≤ ((2 * s + 3) ^ 3) ^ 5 := Nat.pow_le_pow_left h10k 5
        _ = (2 * s + 3) ^ 15 := by ring
    have hstrict : 100000 * (2 * k + 3) ^ 5 < 100000 * 2 ^ s := lt_of_le_of_lt hpow5 h15
    have h5 : (2 * k + 3) ^ 5 < 2 ^ s := Nat.lt_of_mul_lt_mul_left hstrict
    have hle : (2 * k + 3) ^ 4 * (2 * k + 1) ≤ (2 * k + 3) ^ 5 := by
      calc (2 * k + 3) ^ 4 * (2 * k + 1)
          ≤ (2 * k + 3) ^ 4 * (2 * k + 3) := Nat.mul_le_mul_left _ (by omega)
        _ = (2 * k + 3) ^ 5 := by ring
    exact lt_of_le_of_lt hle h5
  -- Step 5: Combine `badFin.card ≤ 2 ^ r`, `2 ^ (2 * k) ≤ (2 * k + 1) * choose (2*k) k`
  have hmul : badFin.card * (2 * k + 3) ^ 4 * (2 * k + 1) <
      (2 * k + 1) * (2 * k).choose k := by
    calc badFin.card * (2 * k + 3) ^ 4 * (2 * k + 1)
        ≤ 2 ^ r * ((2 * k + 3) ^ 4 * (2 * k + 1)) := by
          rw [mul_assoc]
          exact Nat.mul_le_mul_right _ hbad_le_pow
      _ < 2 ^ r * 2 ^ s := Nat.mul_lt_mul_of_pos_left h5_lt (by positivity)
      _ = 2 ^ (r + s) := (pow_add 2 r s).symm
      _ = 2 ^ (2 * k) := by congr 1; omega
      _ ≤ (2 * k + 1) * (2 * k).choose k := two_pow_le_mul_centralBinom k
  have hmul' : (2 * k + 1) * (badFin.card * (2 * k + 3) ^ 4) <
      (2 * k + 1) * (2 * k).choose k := by linarith
  exact Nat.lt_of_mul_lt_mul_left hmul'

/-- Lift a `k`-subset `A` of `Compl k t` to a bijection `σ : Compl k t ≃ Fin (2 * k)` mapping
`A` to `{0, …, k - 1}` and `Aᶜ` to `{k, …, 2 * k - 1}`. -/
private noncomputable def equivOfSubset {k : ℕ} {t : Triple (2 * k + 3)}
    (A : { s : Finset (Compl k t) // s.card = k }) : Compl k t ≃ Fin (2 * k) := by
  classical
  have hAc : (Finset.univ \ A.1).card = k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_compl, A.2]
    omega
  let e1 : { x : Compl k t // x ∈ A.1 } ≃ Fin k :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, A.2])
  let e2 : { x : Compl k t // x ∉ A.1 } ≃ Fin k :=
    Fintype.equivFinOfCardEq (by
      have : Fintype.card { x : Compl k t // x ∉ A.1 } = (Finset.univ \ A.1).card := by
        rw [Fintype.card_subtype]
        congr 1
        ext x
        simp
      rw [this, hAc])
  let eSplit : Compl k t ≃ { x : Compl k t // x ∈ A.1 } ⊕ { x : Compl k t // x ∉ A.1 } :=
    (Equiv.sumCompl (· ∈ A.1)).symm
  let eFin : Fin k ⊕ Fin k ≃ Fin (2 * k) :=
    (finSumFinEquiv (m := k) (n := k)).trans (finCongr (by omega))
  exact (eSplit.trans (Equiv.sumCongr e1 e2)).trans eFin

/-- Under `equivOfSubset A`, an element `x` has `(equivOfSubset A x).val < k` iff `x ∈ A.1`. -/
private theorem equivOfSubset_lt_iff {k : ℕ} {t : Triple (2 * k + 3)}
    (A : { s : Finset (Compl k t) // s.card = k }) (x : Compl k t) :
    (equivOfSubset A x).val < k ↔ x ∈ A.1 := by
  classical
  unfold equivOfSubset
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, finCongr_apply, Fin.val_cast]
  by_cases hx : x ∈ A.1
  · have hs : (Equiv.sumCompl (· ∈ A.1)).symm x = Sum.inl ⟨x, hx⟩ := by
      simp [Equiv.sumCompl_symm_apply_of_pos hx]
    rw [hs]
    simp [hx, finSumFinEquiv_apply_left]
  · have hs : (Equiv.sumCompl (· ∈ A.1)).symm x = Sum.inr ⟨x, hx⟩ := by
      simp [Equiv.sumCompl_symm_apply_of_neg hx]
    rw [hs]
    simp [hx, finSumFinEquiv_apply_right]

/-- **Lemma (`lem:goodpermutations`, `parts/proof.tex:863-908`)**:
for every `k ≥ goodPermK0` (`400000`), there exists a family of bijections
`σ_t : ([2k + 3] \ t) ≃ [2k]` satisfying `IsGoodPermFamily k σ`. -/
theorem lemma_goodpermutations {k : ℕ} (hk : goodPermK0 ≤ k) :
    ∃ σ : (t : Triple (2 * k + 3)) → ({ x : Fin (2 * k + 3) // x ∉ t.1 } ≃ Fin (2 * k)),
      IsGoodPermFamily k σ := by
  classical
  let KSub (t : Triple (2 * k + 3)) := { s : Finset (Compl k t) // s.card = k }
  let Ω := ∀ t : Triple (2 * k + 3), KSub t
  have hKSub_card : ∀ t : Triple (2 * k + 3), Fintype.card (KSub t) = (2 * k).choose k := by
    intro t
    have heq : Fintype.card (KSub t) =
        ((Finset.univ : Finset (Compl k t)).powersetCard k).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun s ↦ ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
          invFun := fun s ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [heq, Finset.card_powersetCard, Finset.card_univ, card_compl]
  -- Bad event for a fixed 10k-subset `S` of triples
  let Bad (S : Finset (Triple (2 * k + 3))) : Finset Ω :=
    Finset.univ.filter fun f : Ω ↦ ∀ t ∈ S, IsBadSubset t S (f t).1
  let allS : Finset (Finset (Triple (2 * k + 3))) :=
    (Finset.univ : Finset (Triple (2 * k + 3))).powersetCard (10 * k)
  -- Bound `|Bad S|` for every `S ∈ allS`
  have hBad_card : ∀ S ∈ allS, (Bad S).card * ((2 * k + 3) ^ 4) ^ (10 * k) < Fintype.card Ω := by
    intro S hS
    have hScard : S.card = 10 * k := (Finset.mem_powersetCard.mp hS).2
    let fiberBad (t : Triple (2 * k + 3)) : Finset (KSub t) :=
      if t ∈ S then Finset.univ.filter fun A : KSub t ↦ IsBadSubset t S A.1 else Finset.univ
    have hBad_eq : Bad S = Fintype.piFinset fiberBad := by
      ext f
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      simp only [Finset.mem_univ, true_and]
      constructor
      · intro hf t
        by_cases ht : t ∈ S
        · simp [fiberBad, ht, hf t ht]
        · simp [fiberBad, ht]
      · intro hf t ht
        have hft := hf t
        simp only [fiberBad, ht, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hft
        exact hft
    rw [hBad_eq, Fintype.card_piFinset, Fintype.card_pi]
    have hmul_prod : (∏ t : Triple (2 * k + 3), (fiberBad t).card) *
        ((2 * k + 3) ^ 4) ^ (10 * k) =
        ∏ t : Triple (2 * k + 3),
          ((fiberBad t).card * if t ∈ S then (2 * k + 3) ^ 4 else 1) := by
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
        Finset.filter_mem_eq_inter, Finset.univ_inter, hScard]
    rw [hmul_prod]
    have hneS : S.Nonempty :=
      Finset.card_pos.mp (by rw [hScard]; simp only [goodPermK0] at hk; omega)
    rcases hneS with ⟨t₀, ht₀⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀)]
    have hlt0 : (fiberBad t₀).card * (if t₀ ∈ S then (2 * k + 3) ^ 4 else 1) <
        Fintype.card (KSub t₀) := by
      simp only [fiberBad, ht₀, ↓reduceIte, hKSub_card t₀]
      exact card_badSubsets_mul_lt hk t₀ S hScard
    have hle_rest :
        ∏ t ∈ Finset.univ.erase t₀,
          ((fiberBad t).card * if t ∈ S then (2 * k + 3) ^ 4 else 1) ≤
        ∏ t ∈ Finset.univ.erase t₀, Fintype.card (KSub t) := by
      refine Finset.prod_le_prod fun t _ ↦ ?_
      by_cases ht : t ∈ S
      · simp only [fiberBad, ht, ↓reduceIte, hKSub_card t]
        exact (card_badSubsets_mul_lt hk t S hScard).le
      · simp [fiberBad, ht]
    have hpos_rest : 0 < ∏ t ∈ Finset.univ.erase t₀, Fintype.card (KSub t) := by
      refine Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun t _ ↦ ?_)
      rw [hKSub_card t]
      exact (Nat.choose_pos (by omega)).ne'
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hle_rest)
      (Nat.mul_lt_mul_of_pos_right hlt0 hpos_rest)
  -- Bound `allS.card ≤ ((2 * k + 3) ^ 4) ^ (10 * k)`
  have hallS_card : allS.card ≤ ((2 * k + 3) ^ 4) ^ (10 * k) := by
    have hcardT : Fintype.card (Triple (2 * k + 3)) ≤ (2 * k + 3) ^ 3 := by
      have heq : Fintype.card (Triple (2 * k + 3)) = (2 * k + 3).choose 3 := by
        have h1 : Fintype.card (Triple (2 * k + 3)) =
            ((Finset.univ : Finset (Fin (2 * k + 3))).powersetCard 3).card := by
          rw [← Fintype.card_coe]
          refine Fintype.card_congr
            { toFun := fun s ↦ ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
              invFun := fun s ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
        rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [heq]
      have h6 := six_mul_choose_three_le (2 * k + 3)
      omega
    have hpow : allS.card ≤ (Fintype.card (Triple (2 * k + 3))) ^ (10 * k) := by
      rw [Finset.card_powersetCard, Finset.card_univ]
      have h1 := Nat.descFactorial_eq_factorial_mul_choose
        (Fintype.card (Triple (2 * k + 3))) (10 * k)
      have h2 := Nat.descFactorial_le_pow (Fintype.card (Triple (2 * k + 3))) (10 * k)
      have h3 : (Fintype.card (Triple (2 * k + 3))).choose (10 * k) ≤
          (10 * k).factorial * (Fintype.card (Triple (2 * k + 3))).choose (10 * k) :=
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
      exact h3.trans (h1 ▸ h2)
    calc allS.card
        ≤ (Fintype.card (Triple (2 * k + 3))) ^ (10 * k) := hpow
      _ ≤ ((2 * k + 3) ^ 3) ^ (10 * k) := Nat.pow_le_pow_left hcardT _
      _ ≤ ((2 * k + 3) ^ 4) ^ (10 * k) :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) (by norm_num)) _
  -- Union bound: `|(allS.biUnion Bad)| < Fintype.card Ω`
  have hunion_lt : (allS.biUnion Bad).card < Fintype.card Ω := by
    have hpos_pow : 0 < ((2 * k + 3) ^ 4) ^ (10 * k) := by positivity
    have hsum_lt : (∑ S ∈ allS, (Bad S).card) * ((2 * k + 3) ^ 4) ^ (10 * k) <
        Fintype.card Ω * ((2 * k + 3) ^ 4) ^ (10 * k) := by
      have hallS_ne : allS.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have h0 : allS.card = 0 := by rw [hemp]; rfl
        rw [Finset.card_powersetCard, Finset.card_univ] at h0
        have hT : 10 * k ≤ Fintype.card (Triple (2 * k + 3)) := by
          have heq : Fintype.card (Triple (2 * k + 3)) = (2 * k + 3).choose 3 := by
            have h1 : Fintype.card (Triple (2 * k + 3)) =
                ((Finset.univ : Finset (Fin (2 * k + 3))).powersetCard 3).card := by
              rw [← Fintype.card_coe]
              refine Fintype.card_congr
                { toFun := fun s ↦ ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
                  invFun := fun s ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
                  left_inv := fun _ ↦ rfl
                  right_inv := fun _ ↦ rfl }
            rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          rw [heq]
          have hchoose : (2 * k + 3).choose 3 * 6 = (2 * k + 3) * (2 * k + 2) * (2 * k + 1) := by
            have h1 := Nat.descFactorial_eq_factorial_mul_choose (2 * k + 3) 3
            simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one] at h1
            have hsub1 : 2 * k + 3 - 1 = 2 * k + 2 := by omega
            have hsub2 : 2 * k + 3 - 2 = 2 * k + 1 := by omega
            change (2 * k + 3 - 2) * ((2 * k + 3 - 1) * (2 * k + 3)) =
              6 * (2 * k + 3).choose 3 at h1
            rw [hsub1, hsub2] at h1
            have hcomm : (2 * k + 1) * ((2 * k + 2) * (2 * k + 3)) =
                (2 * k + 3) * (2 * k + 2) * (2 * k + 1) := by ring
            linarith
          have hk10 : 60 * k ≤ (2 * k + 3) * (2 * k + 2) * (2 * k + 1) := by
            have hk100 : 100 ≤ k := by simp only [goodPermK0] at hk; omega
            have hexp : (2 * k + 3) * (2 * k + 2) * (2 * k + 1) =
                8 * k ^ 3 + 24 * k ^ 2 + 22 * k + 6 := by ring
            have hsq : k * k ≥ 100 * k := Nat.mul_le_mul_right k hk100
            have hge : 60 * k ≤ 24 * (k * k) := by omega
            have hsq' : k ^ 2 = k * k := sq k
            omega
          omega
        exact (Nat.choose_pos hT).ne' h0
      calc (∑ S ∈ allS, (Bad S).card) * ((2 * k + 3) ^ 4) ^ (10 * k)
          = ∑ S ∈ allS, (Bad S).card * ((2 * k + 3) ^ 4) ^ (10 * k) := Finset.sum_mul ..
        _ < ∑ _S ∈ allS, Fintype.card Ω := Finset.sum_lt_sum_of_nonempty hallS_ne hBad_card
        _ = allS.card * Fintype.card Ω := by simp
        _ ≤ ((2 * k + 3) ^ 4) ^ (10 * k) * Fintype.card Ω := Nat.mul_le_mul_right _ hallS_card
        _ = Fintype.card Ω * ((2 * k + 3) ^ 4) ^ (10 * k) := mul_comm _ _
    have hlt_sum : ∑ S ∈ allS, (Bad S).card < Fintype.card Ω :=
      Nat.lt_of_mul_lt_mul_right hsum_lt
    exact (Finset.card_biUnion_le).trans_lt hlt_sum
  -- Extract a good `f ∈ Ω \ allS.biUnion Bad`
  have hex : ∃ f : Ω, f ∉ allS.biUnion Bad := by
    by_contra hall
    push Not at hall
    have hsub : Finset.univ ⊆ allS.biUnion Bad := fun f _ ↦ hall f
    have := Finset.card_le_card hsub
    rw [Finset.card_univ] at this
    omega
  rcases hex with ⟨f, hf⟩
  refine ⟨fun t ↦ equivOfSubset (f t), fun S hS ↦ ?_⟩
  rcases Finset.exists_subset_card_eq hS with ⟨S₀, hS₀_sub, hS₀_card⟩
  have hS₀_mem : S₀ ∈ allS := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS₀_card⟩
  have hf_not : f ∉ Bad S₀ := fun h ↦ hf (Finset.mem_biUnion.mpr ⟨S₀, hS₀_mem, h⟩)
  have hf_not' : ¬ ∀ t ∈ S₀, IsBadSubset t S₀ (f t).1 := fun h ↦
    hf_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  unfold IsBadSubset at hf_not'
  push Not at hf_not'
  rcases hf_not' with ⟨t, ht, t', ht', _, u, v, hu, hv, hneq⟩
  rcases hneq with ⟨huA, hvA⟩ | ⟨huA, hvA⟩
  · refine ⟨t, hS₀_sub ht, t', hS₀_sub ht', u.1, v.1, ⟨hu, u.2⟩, ⟨hv, v.2⟩, ?_, ?_⟩
    · exact (equivOfSubset_lt_iff (f t) u).mpr huA
    · exact le_of_not_gt fun hlt ↦ hvA ((equivOfSubset_lt_iff (f t) v).mp hlt)
  · refine ⟨t, hS₀_sub ht, t', hS₀_sub ht', v.1, u.1, ⟨hv, v.2⟩, ⟨hu, u.2⟩, ?_, ?_⟩
    · exact (equivOfSubset_lt_iff (f t) v).mpr hvA
    · exact le_of_not_gt fun hlt ↦ huA ((equivOfSubset_lt_iff (f t) u).mp hlt)

/-- Elimination lemma for `IsGoodPermFamily` without unfolding the definition. -/
theorem IsGoodPermFamily.exists_separated {k : ℕ}
    {σ : (t : Triple (2 * k + 3)) → ({ x : Fin (2 * k + 3) // x ∉ t.1 } ≃ Fin (2 * k))}
    (hσ : IsGoodPermFamily k σ) (S : Finset (Triple (2 * k + 3))) (hS : 10 * k ≤ S.card) :
    ∃ t ∈ S, ∃ t' ∈ S, ∃ (v₁ v₂ : Fin (2 * k + 3)) (hv₁ : v₁ ∈ t'.1 ∧ v₁ ∉ t.1)
      (hv₂ : v₂ ∈ t'.1 ∧ v₂ ∉ t.1),
      (σ t ⟨v₁, hv₁.2⟩).val < k ∧ k ≤ (σ t ⟨v₂, hv₂.2⟩).val :=
  hσ S hS

end Papers.arxiv_2211_09106
