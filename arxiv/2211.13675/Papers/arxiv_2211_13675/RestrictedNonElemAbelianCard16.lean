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

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort

/-!
# Non-Existence of Perfect Restricted 2-Bases in $\mathbb{Z}_{16}$ and
  $\mathbb{Z}_2 \times \mathbb{Z}_8$

This module formalizes the index-2 parity/coset counting lemma and the non-existence of perfect
restricted $2$-bases in $\mathbb{Z}_{16}$ and $\mathbb{Z}_2 \times \mathbb{Z}_8$ from Section 3
(line 237) of B. Bajnok, C. Berson, and H. A. Just, *On Perfect Bases in Finite Abelian Groups*,
`arXiv:2211.13675`, using unit-scaling and shear automorphisms and exhaustive verification over
the reduced candidate sets.

## Main declarations

- `Papers.arxiv_2211_13675.not_exists_isPerfectRestrictedAddBasis_zmod_sixteen`
- `Papers.arxiv_2211_13675.not_exists_isPerfectRestrictedAddBasis_zmod_two_prod_zmod_eight`

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2211_13675

section CardSixteenImpossible

/-- Enumerates the 16 restricted sums of at most 2 elements from `{x0, x1, x2, x3, x4}`. -/
def sums5 {α : Type*} [Zero α] [Add α] (x0 x1 x2 x3 x4 : α) : List α :=
  [0, x0, x1, x2, x3, x4,
   x0 + x1, x0 + x2, x0 + x3, x0 + x4,
   x1 + x2, x1 + x3, x1 + x4,
   x2 + x3, x2 + x4,
   x3 + x4]

/-- Unfolding lemma for `sums5`. -/
theorem sums5_def {α : Type*} [Zero α] [Add α] (x0 x1 x2 x3 x4 : α) :
    sums5 x0 x1 x2 x3 x4 =
      [0, x0, x1, x2, x3, x4,
       x0 + x1, x0 + x2, x0 + x3, x0 + x4,
       x1 + x2, x1 + x3, x1 + x4,
       x2 + x3, x2 + x4,
       x3 + x4] :=
  rfl

private lemma mem_sums5_fin5 {G : Type*} [AddCommGroup G] (x0 x1 x2 x3 x4 : G) :
    ∀ i j : Fin 5, i ≠ j →
      (![x0, x1, x2, x3, x4] i) + (![x0, x1, x2, x3, x4] j) ∈ sums5 x0 x1 x2 x3 x4 := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | (simp [sums5]; done)
    | (rw [add_comm]; simp [sums5])

private lemma mem_sums5_of_subset {G : Type*} [AddCommGroup G] [DecidableEq G]
    {x0 x1 x2 x3 x4 : G} {S : Finset G} (hS : S ⊆ ({x0, x1, x2, x3, x4} : Finset G))
    (hSc : S.card ≤ 2) :
    (∑ x ∈ S, x) ∈ sums5 x0 x1 x2 x3 x4 := by
  have hex : ∀ y ∈ ({x0, x1, x2, x3, x4} : Finset G), ∃ i : Fin 5, ![x0, x1, x2, x3, x4] i = y := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
  rcases (by omega : S.card = 0 ∨ S.card = 1 ∨ S.card = 2) with h0 | h1 | h2
  · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
    simp [sums5]
  · rcases Finset.card_eq_one.mp h1 with ⟨a, hSa⟩
    subst hSa
    rw [Finset.sum_singleton]
    have ha := hS (Finset.mem_singleton_self a)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp [sums5]
  · rcases Finset.card_eq_two.mp h2 with ⟨a, b, hab, hSab⟩
    subst hSab
    rw [Finset.sum_pair hab]
    obtain ⟨i, rfl⟩ := hex a (hS (Finset.mem_insert_self a {b}))
    obtain ⟨j, rfl⟩ := hex b (hS (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
    exact mem_sums5_fin5 x0 x1 x2 x3 x4 i j (fun h ↦ hab (congrArg _ h))

/-- In a group of order 16, a 5-element perfect restricted 2-basis produces a duplicate-free
list `sums5` of all 16 restricted sums. -/
lemma nodup_sums5_of_isPerfectRestrictedAddBasis {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (hG : Fintype.card G = 16) {x0 x1 x2 x3 x4 : G}
    (hB : IsPerfectRestrictedAddBasis ({x0, x1, x2, x3, x4} : Finset G) 2) :
    (sums5 x0 x1 x2 x3 x4).Nodup := by
  let l := sums5 x0 x1 x2 x3 x4
  have hlen : Fintype.card (Fin l.length) = Fintype.card G := by
    rw [Fintype.card_fin, hG]
    rfl
  have hsurj : Function.Surjective fun i : Fin l.length ↦ l[i] := by
    intro g
    rcases hB g with ⟨⟨S, hSA, hSc⟩, hsum, _⟩
    have hmem : g ∈ l := hsum ▸ mem_sums5_of_subset hSA hSc
    rcases List.mem_iff_get.mp hmem with ⟨i, hi⟩
    exact ⟨i, hi⟩
  have hinj : Function.Injective fun i : Fin l.length ↦ l[i] :=
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hlen⟩).1
  exact List.nodup_iff_injective_get.mpr hinj

private lemma parity_count_card_sixteen {G : Type*} [AddCommGroup G] [Fintype G]
    (P : G → Prop) [DecidablePred P]
    (hP_zero : ¬ P 0)
    (hP_add : ∀ x y : G, P (x + y) ↔ (P x ↔ ¬ P y))
    (hP_half : (Finset.univ.filter P).card = 8)
    {A : Finset G} (hA : IsPerfectRestrictedAddBasis A 2) (hAcard : A.card = 5) :
    let k := (A.filter P).card
    k = 2 ∨ k = 4 := by
  classical
  intro k
  let A₁ := A.filter P
  let A₀ := A.filter fun x ↦ ¬ P x
  have hk_sum : k + A₀.card = 5 := by
    simpa [k, A₁, A₀, hAcard] using Finset.card_filter_add_card_filter_not (p := P) (s := A)
  let Q₁ : Finset (Finset G) := A.powerset.filter fun S ↦ S.card ≤ 2 ∧ P (∑ x ∈ S, x)
  let H₁ : Finset G := Finset.univ.filter P
  have hQ₁_card : Q₁.card = 8 := by
    have heqv : Q₁ ≃ H₁ :=
      { toFun := fun S ↦
          ⟨∑ x ∈ S.1, x, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp S.2).2.2⟩⟩
        invFun := fun v ↦
          let h := Classical.choose (hA v.1)
          ⟨h.1, Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr h.2.1, h.2.2,
              by rw [(Classical.choose_spec (hA v.1)).1]; exact (Finset.mem_filter.mp v.2).2⟩⟩
        left_inv := fun S ↦ by
          apply Subtype.ext
          dsimp only
          have hS := Finset.mem_filter.mp S.2
          have hu := (Classical.choose_spec (hA (∑ x ∈ S.1, x))).2
            ⟨S.1, Finset.mem_powerset.mp hS.1, hS.2.1⟩ rfl
          exact congrArg Subtype.val hu.symm
        right_inv := fun v ↦ Subtype.ext (Classical.choose_spec (hA v.1)).1 }
    rw [← Fintype.card_coe, Fintype.card_congr heqv, Fintype.card_coe]
    exact hP_half
  let Q1_1 : Finset (Finset G) := Q₁.filter fun S ↦ S.card = 1
  let Q1_2 : Finset (Finset G) := Q₁.filter fun S ↦ S.card = 2
  have hQ₁_split : Q₁ = Q1_1 ∪ Q1_2 := by
    ext S
    simp only [Q₁, Q1_1, Q1_2, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hS1, hS2, hS3⟩
      rcases (by omega : S.card = 0 ∨ S.card = 1 ∨ S.card = 2) with h0 | h1 | h2
      · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hS3
        exact absurd hS3 hP_zero
      · exact Or.inl ⟨⟨hS1, hS2, hS3⟩, h1⟩
      · exact Or.inr ⟨⟨hS1, hS2, hS3⟩, h2⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hQ1_1_eq : Q1_1 = A₁.image singleton := by
    ext S
    simp only [Q1_1, Q₁, A₁, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨⟨hSA, _, hSP⟩, hSc1⟩
      rcases Finset.card_eq_one.mp hSc1 with ⟨a, rfl⟩
      rw [Finset.sum_singleton] at hSP
      exact ⟨a, ⟨hSA (Finset.mem_singleton_self a), hSP⟩, rfl⟩
    · rintro ⟨a, ⟨haA, haP⟩, rfl⟩
      exact ⟨⟨Finset.singleton_subset_iff.mpr haA, by simp, by simpa using haP⟩, by simp⟩
  have hQ1_1_card : Q1_1.card = k := by
    rw [hQ1_1_eq, Finset.card_image_of_injective _ Finset.singleton_injective]
  have hQ1_2_card : Q1_2.card = k * (5 - k) := by
    let f : G × G → Finset G := fun p ↦ {p.1, p.2}
    have himg : (A₁ ×ˢ A₀).image f = Q1_2 := by
      ext S
      simp only [Finset.mem_image, Finset.mem_product, Q1_2, Q₁, Finset.mem_filter,
        Finset.mem_powerset, f]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
        have ha' := Finset.mem_filter.mp ha
        have hb' := Finset.mem_filter.mp hb
        have hab : a ≠ b := fun h ↦ hb'.2 (h ▸ ha'.2)
        refine ⟨⟨Finset.insert_subset ha'.1 (Finset.singleton_subset_iff.mpr hb'.1),
          by rw [Finset.card_pair hab], ?_⟩, Finset.card_pair hab⟩
        rw [Finset.sum_pair hab, hP_add]
        exact ⟨fun _ ↦ hb'.2, fun _ ↦ ha'.2⟩
      · rintro ⟨⟨hSA, _, hSP⟩, hSc2⟩
        rcases Finset.card_eq_two.mp hSc2 with ⟨x, y, hxy, rfl⟩
        rw [Finset.sum_pair hxy, hP_add] at hSP
        by_cases hx : P x
        · refine ⟨(x, y), ⟨Finset.mem_filter.mpr ⟨hSA (by simp), hx⟩,
            Finset.mem_filter.mpr ⟨hSA (by simp), hSP.mp hx⟩⟩, rfl⟩
        · have hy : P y := by
            by_contra hny
            exact hx (hSP.mpr hny)
          refine ⟨(y, x), ⟨Finset.mem_filter.mpr ⟨hSA (by simp), hy⟩,
            Finset.mem_filter.mpr ⟨hSA (by simp), hx⟩⟩, Finset.pair_comm y x⟩
    have hinj : Set.InjOn f (A₁ ×ˢ A₀ : Finset (G × G)) := by
      rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
      dsimp only [f] at heq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at h1 h2
      have ha₁ : P a₁ := (Finset.mem_filter.mp h1.1).2
      have hb₁ : ¬ P b₁ := (Finset.mem_filter.mp h1.2).2
      have ha₂ : P a₂ := (Finset.mem_filter.mp h2.1).2
      have hb₂ : ¬ P b₂ := (Finset.mem_filter.mp h2.2).2
      have ha_eq : a₁ = a₂ := by
        have hm : a₁ ∈ ({a₂, b₂} : Finset G) := heq ▸ Finset.mem_insert_self a₁ {b₁}
        rcases Finset.mem_insert.mp hm with rfl | hm'
        · rfl
        · rw [Finset.mem_singleton] at hm'
          exact absurd (hm' ▸ ha₁) hb₂
      have hb_eq : b₁ = b₂ := by
        have hm : b₁ ∈ ({a₂, b₂} : Finset G) := heq ▸ by simp
        rcases Finset.mem_insert.mp hm with rfl | hm'
        · exact absurd ha₂ hb₁
        · exact Finset.mem_singleton.mp hm'
      exact Prod.ext ha_eq hb_eq
    rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_product]
    have hA₀c : A₀.card = 5 - k := by omega
    rw [hA₀c]
  have hQ_disj : Disjoint Q1_1 Q1_2 :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have htot : k + k * (5 - k) = 8 := by
    rw [hQ₁_split, Finset.card_union_of_disjoint hQ_disj, hQ1_1_card, hQ1_2_card] at hQ₁_card
    exact hQ₁_card
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
    h | h | h | h | h | h <;> rw [h] at htot <;> simp_all

private theorem zmod16_check :
    ∀ b : Fin 16, 1 < b.val →
      ∀ c : Fin 16, b.val < c.val →
        ∀ d : Fin 16, c.val < d.val →
          ∀ e : Fin 16, d.val < e.val →
            (let k := 1 + (if b.val % 2 = 1 then 1 else 0) + (if c.val % 2 = 1 then 1 else 0) +
              (if d.val % 2 = 1 then 1 else 0) + (if e.val % 2 = 1 then 1 else 0)
             k = 2 ∨ k = 4) →
            ¬ (sums5 (1 : ZMod 16) (b.val : ZMod 16) (c.val : ZMod 16)
              (d.val : ZMod 16) (e.val : ZMod 16)).Nodup := by
  decide

/-- Non-existence of a perfect restricted $2$-basis in $\mathbb{Z}_{16}$ (Section 3, line 237). -/
theorem not_exists_isPerfectRestrictedAddBasis_zmod_sixteen :
    ¬ ∃ A : Finset (ZMod 16), IsPerfectRestrictedAddBasis A 2 := by
  rintro ⟨A, hA⟩
  have hcardG := hA.card_group_eq
  rw [ZMod.card, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hcardG
  simp only [Nat.choose_zero_right, Nat.choose_one_right] at hcardG
  have hAcard : A.card = 5 := by
    by_cases hle : A.card ≤ 6
    · rcases (by omega : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 ∨ A.card = 3 ∨
          A.card = 4 ∨ A.card = 5 ∨ A.card = 6) with h | h | h | h | h | h | h <;>
        rw [h] at hcardG <;> simp_all [Nat.choose]
    · have hmono : (6 : ℕ).choose 2 ≤ A.card.choose 2 := Nat.choose_mono 2 (by omega)
      have hc6 : (6 : ℕ).choose 2 = 15 := by decide
      omega
  have hk := parity_count_card_sixteen (fun x : ZMod 16 ↦ x.val % 2 = 1)
    (by decide) (by decide) (by decide) hA hAcard
  dsimp only at hk
  have hk_pos : 0 < (A.filter fun x : ZMod 16 ↦ x.val % 2 = 1).card := by omega
  obtain ⟨a, ha_mem⟩ := Finset.card_pos.mp hk_pos
  have haA : a ∈ A := (Finset.mem_filter.mp ha_mem).1
  have ha_odd : a.val % 2 = 1 := (Finset.mem_filter.mp ha_mem).2
  have hunit : IsUnit a := by
    rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_iff_coprime]
    have hcop : Nat.Coprime a.val (2 ^ 4) :=
      Nat.Coprime.pow_right 4 ((Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm)
    simpa using hcop
  let u : (ZMod 16)ˣ := hunit.unit
  let e : ZMod 16 ≃+ ZMod 16 := DistribMulAction.toAddEquiv (ZMod 16) u⁻¹
  have hB : IsPerfectRestrictedAddBasis (A.map e.toEquiv.toEmbedding) 2 := hA.addEquiv_congr e
  let B := A.map e.toEquiv.toEmbedding
  have hBcard : B.card = 5 := by simp [B, hAcard]
  have h0B : (0 : ZMod 16) ∉ B := hB.zero_notMem (by decide)
  have h1B : (1 : ZMod 16) ∈ B := by
    rw [Finset.mem_map]
    refine ⟨a, haA, ?_⟩
    simp only [Function.Embedding.coeFn_mk, e]
    have hu : (u : ZMod 16) = a := hunit.unit_spec
    rw [← hu]
    exact Units.inv_mul u
  have hkB := parity_count_card_sixteen (fun x : ZMod 16 ↦ x.val % 2 = 1)
    (by decide) (by decide) (by decide) hB hBcard
  dsimp only at hkB
  let toFin : ZMod 16 ↪ Fin 16 :=
    ⟨fun x ↦ ⟨x.val, x.val_lt⟩, fun x y h ↦ ZMod.val_injective 16 (congrArg Fin.val h)⟩
  let BFin : Finset (Fin 16) := B.map toFin
  have hBFin_card : BFin.card = 5 := by rw [Finset.card_map, hBcard]
  let l := BFin.sort (· ≤ ·)
  have hl_len : l.length = 5 := by rw [Finset.length_sort, hBFin_card]
  have hl_sorted : l.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hl_nodup : l.Nodup := Finset.sort_nodup _ _
  match hm : l with
  | [x0, x1, x2, x3, x4] =>
    have hBeq : B =
        ({(x0.val : ZMod 16), (x1.val : ZMod 16), (x2.val : ZMod 16),
          (x3.val : ZMod 16), (x4.val : ZMod 16)} : Finset (ZMod 16)) := by
      ext z
      have hmem : z ∈ B ↔ toFin z ∈ BFin := (Finset.mem_map' toFin).symm
      rw [hmem, ← Finset.mem_sort (· ≤ ·)]
      change toFin z ∈ l ↔ _
      rw [hm]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (h | h | h | h | h)
        · left; rw [← ZMod.natCast_zmod_val z]
          exact congrArg (fun u : Fin 16 ↦ (u.val : ZMod 16)) h
        · right; left; rw [← ZMod.natCast_zmod_val z]
          exact congrArg (fun u : Fin 16 ↦ (u.val : ZMod 16)) h
        · right; right; left; rw [← ZMod.natCast_zmod_val z]
          exact congrArg (fun u : Fin 16 ↦ (u.val : ZMod 16)) h
        · right; right; right; left; rw [← ZMod.natCast_zmod_val z]
          exact congrArg (fun u : Fin 16 ↦ (u.val : ZMod 16)) h
        · right; right; right; right; rw [← ZMod.natCast_zmod_val z]
          exact congrArg (fun u : Fin 16 ↦ (u.val : ZMod 16)) h
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · left; exact Fin.ext (ZMod.val_natCast_of_lt x0.2)
        · right; left; exact Fin.ext (ZMod.val_natCast_of_lt x1.2)
        · right; right; left; exact Fin.ext (ZMod.val_natCast_of_lt x2.2)
        · right; right; right; left; exact Fin.ext (ZMod.val_natCast_of_lt x3.2)
        · right; right; right; right; exact Fin.ext (ZMod.val_natCast_of_lt x4.2)
    have h01 : x0.val < x1.val := Nat.lt_of_le_of_ne
      ((List.pairwise_cons.mp hl_sorted).1 x1 (by simp))
      (fun h ↦ (List.nodup_cons.mp hl_nodup).1 (by simp [Fin.ext h]))
    have h12 : x1.val < x2.val := Nat.lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp hl_sorted).2).1 x2 (by simp))
      (fun h ↦ (List.nodup_cons.mp (List.nodup_cons.mp hl_nodup).2).1 (by simp [Fin.ext h]))
    have h23 : x2.val < x3.val := Nat.lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hl_sorted).2).2).1
        x3 (by simp))
      (fun h ↦ (List.nodup_cons.mp (List.nodup_cons.mp
        (List.nodup_cons.mp hl_nodup).2).2).1 (by simp [Fin.ext h]))
    have h34 : x3.val < x4.val := Nat.lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
        (List.pairwise_cons.mp hl_sorted).2).2).2).1 x4 (by simp))
      (fun h ↦ (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp
        (List.nodup_cons.mp hl_nodup).2).2).2).1 (by simp [Fin.ext h]))
    have hx0_pos : 0 < x0.val := by
      by_contra h0
      have hx00 : (x0.val : ZMod 16) = 0 := by
        have : x0.val = 0 := by omega
        rw [this]; rfl
      exact h0B (hBeq ▸ hx00 ▸ by simp)
    have hx0_one : x0.val = 1 := by
      have h1mem : (1 : ZMod 16) ∈
          ({(x0.val : ZMod 16), (x1.val : ZMod 16), (x2.val : ZMod 16),
            (x3.val : ZMod 16), (x4.val : ZMod 16)} : Finset (ZMod 16)) := hBeq ▸ h1B
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1mem
      have hv0 : (1 : ZMod 16).val = 1 := rfl
      rcases h1mem with h | h | h | h | h
      · have hv := congrArg ZMod.val h
        rw [hv0, ZMod.val_natCast_of_lt x0.2] at hv; exact hv.symm
      · have hv := congrArg ZMod.val h
        rw [hv0, ZMod.val_natCast_of_lt x1.2] at hv; omega
      · have hv := congrArg ZMod.val h
        rw [hv0, ZMod.val_natCast_of_lt x2.2] at hv; omega
      · have hv := congrArg ZMod.val h
        rw [hv0, ZMod.val_natCast_of_lt x3.2] at hv; omega
      · have hv := congrArg ZMod.val h
        rw [hv0, ZMod.val_natCast_of_lt x4.2] at hv; omega
    have hBeq' : ({(1 : ZMod 16), (x1.val : ZMod 16), (x2.val : ZMod 16),
        (x3.val : ZMod 16), (x4.val : ZMod 16)} : Finset (ZMod 16)) = B := by
      rw [hBeq, hx0_one]; simp
    have hk_sum : (B.filter fun x : ZMod 16 ↦ x.val % 2 = 1).card =
        1 + (if x1.val % 2 = 1 then 1 else 0) + (if x2.val % 2 = 1 then 1 else 0) +
        (if x3.val % 2 = 1 then 1 else 0) + (if x4.val % 2 = 1 then 1 else 0) := by
      rw [← hBeq', Finset.card_filter]
      have h1p : (1 : ZMod 16).val % 2 = 1 := rfl
      have hv0 : (1 : ZMod 16).val = 1 := rfl
      have hv1 : (x1.val : ZMod 16).val = x1.val := ZMod.val_natCast_of_lt x1.2
      have hv2 : (x2.val : ZMod 16).val = x2.val := ZMod.val_natCast_of_lt x2.2
      have hv3 : (x3.val : ZMod 16).val = x3.val := ZMod.val_natCast_of_lt x3.2
      have hv4 : (x4.val : ZMod 16).val = x4.val := ZMod.val_natCast_of_lt x4.2
      have hn12 : (x1.val : ZMod 16) ∉
          ({(x2.val : ZMod 16), (x3.val : ZMod 16), (x4.val : ZMod 16)} : Finset (ZMod 16)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h) <;> have := congrArg ZMod.val h <;> omega
      have hn23 : (x2.val : ZMod 16) ∉
          ({(x3.val : ZMod 16), (x4.val : ZMod 16)} : Finset (ZMod 16)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h) <;> have := congrArg ZMod.val h <;> omega
      have hn34 : (x3.val : ZMod 16) ≠ (x4.val : ZMod 16) := fun h ↦ by
        have := congrArg ZMod.val h; omega
      have hn01 : (1 : ZMod 16) ∉
          ({(x1.val : ZMod 16), (x2.val : ZMod 16),
            (x3.val : ZMod 16), (x4.val : ZMod 16)} : Finset (ZMod 16)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h | h) <;> have := congrArg ZMod.val h <;>
          rw [hv0] at this <;> omega
      rw [Finset.sum_insert hn01, Finset.sum_insert hn12, Finset.sum_insert hn23,
        Finset.sum_insert (Finset.notMem_singleton.mpr hn34), Finset.sum_singleton]
      simp only [h1p, ↓reduceIte, hv1, hv2, hv3, hv4]
      omega
    change IsPerfectRestrictedAddBasis B 2 at hB
    have hnd := nodup_sums5_of_isPerfectRestrictedAddBasis
      (by decide : Fintype.card (ZMod 16) = 16) (hBeq' ▸ hB)
    exact zmod16_check x1 (hx0_one ▸ h01) x2 h12 x3 h23 x4 h34 (hk_sum ▸ hkB) hnd
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp at hl_len

private def code2x8 (p : ZMod 2 × ZMod 8) : ℕ := p.1.val * 8 + p.2.val

private def decode2x8 (n : ℕ) : ZMod 2 × ZMod 8 := ((n / 8 : ℕ), (n % 8 : ℕ))

private lemma decode2x8_code2x8 (p : ZMod 2 × ZMod 8) : decode2x8 (code2x8 p) = p := by
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> decide

private lemma code2x8_decode2x8 (u : Fin 16) : code2x8 (decode2x8 u.val) = u.val := by
  fin_cases u <;> decide

private theorem zmod2x8_check :
    ∀ b : Fin 16, 1 < b.val →
      ∀ c : Fin 16, b.val < c.val →
        ∀ d : Fin 16, c.val < d.val →
          ∀ e : Fin 16, d.val < e.val →
            (let k := 1 + (if (decode2x8 b.val).2.val % 2 = 1 then 1 else 0) +
              (if (decode2x8 c.val).2.val % 2 = 1 then 1 else 0) +
              (if (decode2x8 d.val).2.val % 2 = 1 then 1 else 0) +
              (if (decode2x8 e.val).2.val % 2 = 1 then 1 else 0)
             k = 2 ∨ k = 4) →
            ¬ (sums5 ((0 : ZMod 2), (1 : ZMod 8)) (decode2x8 b.val) (decode2x8 c.val)
              (decode2x8 d.val) (decode2x8 e.val)).Nodup := by
  decide

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private def shearZMod2x8 (u : ZMod 2) (w : (ZMod 8)ˣ) :
    ZMod 2 × ZMod 8 ≃+ ZMod 2 × ZMod 8 where
  toFun p :=
    (p.1 + u * ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) p.2,
     ((w⁻¹ : (ZMod 8)ˣ) : ZMod 8) * p.2)
  invFun q :=
    (q.1 + u * ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) q.2,
     (w : ZMod 8) * q.2)
  left_inv p := by
    rcases p with ⟨x, y⟩
    have hw : ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) ((w⁻¹ : (ZMod 8)ˣ) : ZMod 8) = 1 := by
      have h1 : ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)
          ((w : ZMod 8) * ((w⁻¹ : (ZMod 8)ˣ) : ZMod 8)) = 1 := by
        rw [Units.mul_inv, map_one]
      rw [map_mul] at h1
      rcases zmod2_eq_zero_or_one
          (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) ((w⁻¹ : (ZMod 8)ˣ) : ZMod 8)) with
        h0 | h1'
      · rw [h0, mul_zero] at h1; exact absurd h1 (by decide)
      · exact h1'
    ext
    · dsimp only
      rw [map_mul, hw, one_mul, add_assoc]
      have h2 : u * ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) y +
          u * ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) y = 0 := by
        rcases zmod2_eq_zero_or_one (u * ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) y) with
          h0 | h1'
        · rw [h0]; rfl
        · rw [h1']; rfl
      rw [h2, add_zero]
    · dsimp only
      rw [← mul_assoc, Units.mul_inv, one_mul]
  right_inv q := by
    rcases q with ⟨x, y⟩
    have hw : ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) (w : ZMod 8) = 1 := by
      have h1 : ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)
          ((w : ZMod 8) * ((w⁻¹ : (ZMod 8)ˣ) : ZMod 8)) = 1 := by
        rw [Units.mul_inv, map_one]
      rw [map_mul] at h1
      rcases zmod2_eq_zero_or_one
          (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) (w : ZMod 8)) with h0 | h1'
      · rw [h0, zero_mul] at h1; exact absurd h1 (by decide)
      · exact h1'
    ext
    · dsimp only
      rw [map_mul, hw, one_mul, add_assoc]
      have h2 : u * ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) y +
          u * ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) y = 0 := by
        rcases zmod2_eq_zero_or_one (u * ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) y) with
          h0 | h1'
        · rw [h0]; rfl
        · rw [h1']; rfl
      rw [h2, add_zero]
    · dsimp only
      rw [← mul_assoc, Units.inv_mul, one_mul]
  map_add' p q := by
    rcases p with ⟨x₁, y₁⟩
    rcases q with ⟨x₂, y₂⟩
    ext
    · dsimp only [Prod.fst_add, Prod.snd_add]
      rw [map_add, mul_add]
      ring
    · dsimp only [Prod.snd_add]
      rw [mul_add]

/-- Non-existence of a perfect restricted $2$-basis in $\mathbb{Z}_2 \times \mathbb{Z}_8$
(Section 3, line 237). -/
theorem not_exists_isPerfectRestrictedAddBasis_zmod_two_prod_zmod_eight :
    ¬ ∃ A : Finset (ZMod 2 × ZMod 8), IsPerfectRestrictedAddBasis A 2 := by
  rintro ⟨A, hA⟩
  have hcardG := hA.card_group_eq
  rw [Fintype.card_prod, ZMod.card, ZMod.card, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hcardG
  simp only [Nat.choose_zero_right, Nat.choose_one_right] at hcardG
  have hAcard : A.card = 5 := by
    by_cases hle : A.card ≤ 6
    · rcases (by omega : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 ∨ A.card = 3 ∨
          A.card = 4 ∨ A.card = 5 ∨ A.card = 6) with h | h | h | h | h | h | h <;>
        rw [h] at hcardG <;> simp_all [Nat.choose]
    · have hmono : (6 : ℕ).choose 2 ≤ A.card.choose 2 := Nat.choose_mono 2 (by omega)
      have hc6 : (6 : ℕ).choose 2 = 15 := by decide
      omega
  have hk := parity_count_card_sixteen (fun p : ZMod 2 × ZMod 8 ↦ p.2.val % 2 = 1)
    (by decide) (by decide) (by decide) hA hAcard
  dsimp only at hk
  have hk_pos : 0 < (A.filter fun p : ZMod 2 × ZMod 8 ↦ p.2.val % 2 = 1).card := by omega
  obtain ⟨uv, huv_mem⟩ := Finset.card_pos.mp hk_pos
  have huvA : uv ∈ A := (Finset.mem_filter.mp huv_mem).1
  have hv_odd : uv.2.val % 2 = 1 := (Finset.mem_filter.mp huv_mem).2
  have hunit : IsUnit uv.2 := by
    rw [← ZMod.natCast_zmod_val uv.2, ZMod.isUnit_iff_coprime]
    have hcop : Nat.Coprime uv.2.val (2 ^ 3) :=
      Nat.Coprime.pow_right 3 ((Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm)
    simpa using hcop
  let w : (ZMod 8)ˣ := hunit.unit
  let e : ZMod 2 × ZMod 8 ≃+ ZMod 2 × ZMod 8 := shearZMod2x8 uv.1 w
  have hB : IsPerfectRestrictedAddBasis (A.map e.toEquiv.toEmbedding) 2 := hA.addEquiv_congr e
  let B := A.map e.toEquiv.toEmbedding
  have hBcard : B.card = 5 := by simp [B, hAcard]
  have h0B : ((0 : ZMod 2), (0 : ZMod 8)) ∉ B := hB.zero_notMem (by decide)
  have h01B : ((0 : ZMod 2), (1 : ZMod 8)) ∈ B := by
    rw [Finset.mem_map]
    refine ⟨uv, huvA, ?_⟩
    have hw : (w : ZMod 8) = uv.2 := hunit.unit_spec
    ext
    · change uv.1 + uv.1 * ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) uv.2 = 0
      have hcast : ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) uv.2 = 1 := by
        rw [← ZMod.natCast_zmod_val uv.2, map_natCast, ← ZMod.natCast_mod, hv_odd]
        rfl
      rw [hcast, mul_one]
      generalize uv.1 = u0
      fin_cases u0 <;> decide
    · change ((w⁻¹ : (ZMod 8)ˣ) : ZMod 8) * uv.2 = 1
      rw [← hw, Units.inv_mul]
  have hkB := parity_count_card_sixteen (fun p : ZMod 2 × ZMod 8 ↦ p.2.val % 2 = 1)
    (by decide) (by decide) (by decide) hB hBcard
  dsimp only at hkB
  have hcode_inj : Function.Injective code2x8 := fun p q h ↦ by
    have hp := decode2x8_code2x8 p
    rw [h, decode2x8_code2x8] at hp
    exact hp.symm
  have hcode_lt : ∀ p : ZMod 2 × ZMod 8, code2x8 p < 16 := fun ⟨a, b⟩ ↦ by
    fin_cases a <;> fin_cases b <;> decide
  let toFin : ZMod 2 × ZMod 8 ↪ Fin 16 :=
    ⟨fun p ↦ ⟨code2x8 p, hcode_lt p⟩, fun p q h ↦ hcode_inj (congrArg Fin.val h)⟩
  let BFin : Finset (Fin 16) := B.map toFin
  have hBFin_card : BFin.card = 5 := by rw [Finset.card_map, hBcard]
  let l := BFin.sort (· ≤ ·)
  have hl_len : l.length = 5 := by rw [Finset.length_sort, hBFin_card]
  have hl_sorted : l.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hl_nodup : l.Nodup := Finset.sort_nodup _ _
  match hm : l with
  | [x0, x1, x2, x3, x4] =>
    have hBeq : B =
        ({decode2x8 x0.val, decode2x8 x1.val, decode2x8 x2.val,
          decode2x8 x3.val, decode2x8 x4.val} : Finset (ZMod 2 × ZMod 8)) := by
      ext z
      have hmem : z ∈ B ↔ toFin z ∈ BFin := (Finset.mem_map' toFin).symm
      rw [hmem, ← Finset.mem_sort (· ≤ ·)]
      change toFin z ∈ l ↔ _
      rw [hm]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (h | h | h | h | h)
        · left; rw [← decode2x8_code2x8 z]
          exact congrArg (fun u : Fin 16 ↦ decode2x8 u.val) h
        · right; left; rw [← decode2x8_code2x8 z]
          exact congrArg (fun u : Fin 16 ↦ decode2x8 u.val) h
        · right; right; left; rw [← decode2x8_code2x8 z]
          exact congrArg (fun u : Fin 16 ↦ decode2x8 u.val) h
        · right; right; right; left; rw [← decode2x8_code2x8 z]
          exact congrArg (fun u : Fin 16 ↦ decode2x8 u.val) h
        · right; right; right; right; rw [← decode2x8_code2x8 z]
          exact congrArg (fun u : Fin 16 ↦ decode2x8 u.val) h
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · left; exact Fin.ext (code2x8_decode2x8 x0)
        · right; left; exact Fin.ext (code2x8_decode2x8 x1)
        · right; right; left; exact Fin.ext (code2x8_decode2x8 x2)
        · right; right; right; left; exact Fin.ext (code2x8_decode2x8 x3)
        · right; right; right; right; exact Fin.ext (code2x8_decode2x8 x4)
    have h01 : x0.val < x1.val := Nat.lt_of_le_of_ne
      ((List.pairwise_cons.mp hl_sorted).1 x1 (by simp))
      (fun h ↦ (List.nodup_cons.mp hl_nodup).1 (by simp [Fin.ext h]))
    have h12 : x1.val < x2.val := Nat.lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp hl_sorted).2).1 x2 (by simp))
      (fun h ↦ (List.nodup_cons.mp (List.nodup_cons.mp hl_nodup).2).1 (by simp [Fin.ext h]))
    have h23 : x2.val < x3.val := Nat.lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hl_sorted).2).2).1
        x3 (by simp))
      (fun h ↦ (List.nodup_cons.mp (List.nodup_cons.mp
        (List.nodup_cons.mp hl_nodup).2).2).1 (by simp [Fin.ext h]))
    have h34 : x3.val < x4.val := Nat.lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
        (List.pairwise_cons.mp hl_sorted).2).2).2).1 x4 (by simp))
      (fun h ↦ (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp
        (List.nodup_cons.mp hl_nodup).2).2).2).1 (by simp [Fin.ext h]))
    have hx0_pos : 0 < x0.val := by
      by_contra h0
      have hx00 : decode2x8 x0.val = ((0 : ZMod 2), (0 : ZMod 8)) := by
        have : x0.val = 0 := by omega
        rw [this]; decide
      exact h0B (hBeq ▸ hx00 ▸ by simp)
    have hc01 : code2x8 ((0 : ZMod 2), (1 : ZMod 8)) = 1 := rfl
    have hx0_one : x0.val = 1 := by
      have h1mem : ((0 : ZMod 2), (1 : ZMod 8)) ∈
          ({decode2x8 x0.val, decode2x8 x1.val, decode2x8 x2.val,
            decode2x8 x3.val, decode2x8 x4.val} : Finset (ZMod 2 × ZMod 8)) := hBeq ▸ h01B
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1mem
      rcases h1mem with h | h | h | h | h
      · have hv := congrArg code2x8 h
        rw [hc01, code2x8_decode2x8] at hv; exact hv.symm
      · have hv := congrArg code2x8 h
        rw [hc01, code2x8_decode2x8] at hv; omega
      · have hv := congrArg code2x8 h
        rw [hc01, code2x8_decode2x8] at hv; omega
      · have hv := congrArg code2x8 h
        rw [hc01, code2x8_decode2x8] at hv; omega
      · have hv := congrArg code2x8 h
        rw [hc01, code2x8_decode2x8] at hv; omega
    have hx0_dec : decode2x8 x0.val = ((0 : ZMod 2), (1 : ZMod 8)) := by
      rw [hx0_one]; decide
    have hBeq' : ({((0 : ZMod 2), (1 : ZMod 8)), decode2x8 x1.val, decode2x8 x2.val,
        decode2x8 x3.val, decode2x8 x4.val} : Finset (ZMod 2 × ZMod 8)) = B := by
      rw [hBeq, hx0_dec]
    have hk_sum : (B.filter fun p : ZMod 2 × ZMod 8 ↦ p.2.val % 2 = 1).card =
        1 + (if (decode2x8 x1.val).2.val % 2 = 1 then 1 else 0) +
        (if (decode2x8 x2.val).2.val % 2 = 1 then 1 else 0) +
        (if (decode2x8 x3.val).2.val % 2 = 1 then 1 else 0) +
        (if (decode2x8 x4.val).2.val % 2 = 1 then 1 else 0) := by
      rw [← hBeq', Finset.card_filter]
      have h1p : (((0 : ZMod 2), (1 : ZMod 8)).2.val % 2 = 1) := rfl
      have hdec_inj : ∀ u v : Fin 16, decode2x8 u.val = decode2x8 v.val → u = v := fun u v h ↦ by
        have hv := congrArg code2x8 h
        rw [code2x8_decode2x8, code2x8_decode2x8] at hv
        exact Fin.ext hv
      have hn12 : decode2x8 x1.val ∉
          ({decode2x8 x2.val, decode2x8 x3.val, decode2x8 x4.val} : Finset (ZMod 2 × ZMod 8)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h) <;> have := congrArg Fin.val (hdec_inj _ _ h) <;> omega
      have hn23 : decode2x8 x2.val ∉
          ({decode2x8 x3.val, decode2x8 x4.val} : Finset (ZMod 2 × ZMod 8)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h) <;> have := congrArg Fin.val (hdec_inj _ _ h) <;> omega
      have hn34 : decode2x8 x3.val ≠ decode2x8 x4.val := fun h ↦ by
        have := congrArg Fin.val (hdec_inj _ _ h); omega
      have hn01 : ((0 : ZMod 2), (1 : ZMod 8)) ∉
          ({decode2x8 x1.val, decode2x8 x2.val, decode2x8 x3.val,
            decode2x8 x4.val} : Finset (ZMod 2 × ZMod 8)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h | h) <;> have hv := congrArg code2x8 h <;>
          rw [hc01, code2x8_decode2x8] at hv <;> omega
      rw [Finset.sum_insert hn01, Finset.sum_insert hn12, Finset.sum_insert hn23,
        Finset.sum_insert (Finset.notMem_singleton.mpr hn34), Finset.sum_singleton]
      simp only [h1p, ↓reduceIte]
      omega
    change IsPerfectRestrictedAddBasis B 2 at hB
    have hnd := nodup_sums5_of_isPerfectRestrictedAddBasis
      (by decide : Fintype.card (ZMod 2 × ZMod 8) = 16) (hBeq' ▸ hB)
    exact zmod2x8_check x1 (hx0_one ▸ h01) x2 h12 x3 h23 x4 h34 (hk_sum ▸ hkB) hnd
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp at hl_len

end CardSixteenImpossible

end Papers.arxiv_2211_13675
