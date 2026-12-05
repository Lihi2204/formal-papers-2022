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

import Papers.arxiv_2211_13675.RestrictedNonElemAbelianCard16
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort

/-!
# Non-Existence of Perfect Restricted 2-Bases in $\mathbb{Z}_4 \times \mathbb{Z}_4$

This module formalizes the non-existence of perfect restricted $2$-bases in
$\mathbb{Z}_4 \times \mathbb{Z}_4$ from Section 3 (line 237) of B. Bajnok, C. Berson, and
H. A. Just, *On Perfect Bases in Finite Abelian Groups*, `arXiv:2211.13675`, using the
$2$-torsion quotient fiber equation and exhaustive verification over the filtered $5$-subsets.

## Main declarations

- `Papers.arxiv_2211_13675.not_exists_isPerfectRestrictedAddBasis_zmod_four_sq`

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2211_13675

section ZModFourSqImpossible

private def mod2Pair (p : ZMod 4 × ZMod 4) : ZMod 2 × ZMod 2 :=
  (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) p.1,
   ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) p.2)

private def code4x4 (p : ZMod 4 × ZMod 4) : ℕ := p.1.val * 4 + p.2.val

private def decode4x4 (n : ℕ) : ZMod 4 × ZMod 4 := ((n / 4 : ℕ), (n % 4 : ℕ))

private lemma decode4x4_code4x4 (p : ZMod 4 × ZMod 4) : decode4x4 (code4x4 p) = p := by
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> decide

private lemma code4x4_decode4x4 (u : Fin 16) : code4x4 (decode4x4 u.val) = u.val := by
  fin_cases u <;> decide

private def addCode4x4 (x y : ℕ) : ℕ :=
  ((x / 4 + y / 4) % 4) * 4 + (x % 4 + y % 4) % 4

private def cosetCode4x4 (x : ℕ) : ℕ :=
  ((x / 4) % 2) * 2 + (x % 4) % 2

private lemma addCode4x4_eq (p q : ZMod 4 × ZMod 4) :
    addCode4x4 (code4x4 p) (code4x4 q) = code4x4 (p + q) := by
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

private lemma cosetCode4x4_eq (p : ZMod 4 × ZMod 4) :
    cosetCode4x4 (code4x4 p) = (mod2Pair p).1.val * 2 + (mod2Pair p).2.val := by
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> decide

private def sums5Code4x4 (a b c d e : ℕ) : List ℕ :=
  [0, a, b, c, d, e,
   addCode4x4 a b, addCode4x4 a c, addCode4x4 a d, addCode4x4 a e,
   addCode4x4 b c, addCode4x4 b d, addCode4x4 b e,
   addCode4x4 c d, addCode4x4 c e,
   addCode4x4 d e]

private theorem zmod4x4_check :
    ∀ a : Fin 16, 0 < a.val →
      ∀ b : Fin 16, a.val < b.val →
        ∀ c : Fin 16, b.val < c.val →
          ∀ d : Fin 16, c.val < d.val →
            ∀ e : Fin 16, d.val < e.val →
              (let cs := [cosetCode4x4 a.val, cosetCode4x4 b.val, cosetCode4x4 c.val,
                 cosetCode4x4 d.val, cosetCode4x4 e.val]
               let k00 := cs.count 0
               let k01 := cs.count 1
               let k10 := cs.count 2
               let k11 := cs.count 3
               1 + k00 + k00.choose 2 + k01.choose 2 + k10.choose 2 + k11.choose 2 = 4) →
              ¬ (sums5Code4x4 a.val b.val c.val d.val e.val).Nodup := by
  decide

private lemma mod2Pair_add (p q : ZMod 4 × ZMod 4) :
    mod2Pair (p + q) = mod2Pair p + mod2Pair q := by
  ext <;> simp [mod2Pair, map_add]

private lemma mod2Pair_add_eq_zero_iff (p q : ZMod 4 × ZMod 4) :
    mod2Pair (p + q) = (0, 0) ↔ mod2Pair p = mod2Pair q := by
  rw [mod2Pair_add]
  generalize hp : mod2Pair p = c₁
  generalize hq : mod2Pair q = c₂
  fin_cases c₁ <;> fin_cases c₂ <;> decide

/-- Non-existence of a perfect restricted $2$-basis in $\mathbb{Z}_4 \times \mathbb{Z}_4$
(Section 3, line 237). -/
theorem not_exists_isPerfectRestrictedAddBasis_zmod_four_sq :
    ¬ ∃ A : Finset (ZMod 4 × ZMod 4), IsPerfectRestrictedAddBasis A 2 := by
  rintro ⟨A, hA⟩
  have hcardG := hA.card_group_eq
  rw [Fintype.card_prod, ZMod.card, Finset.sum_range_succ, Finset.sum_range_succ,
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
  have h0A : ((0 : ZMod 4), (0 : ZMod 4)) ∉ A := hA.zero_notMem (by decide)
  let A00 := A.filter fun p ↦ mod2Pair p = (0, 0)
  let A01 := A.filter fun p ↦ mod2Pair p = (0, 1)
  let A10 := A.filter fun p ↦ mod2Pair p = (1, 0)
  let A11 := A.filter fun p ↦ mod2Pair p = (1, 1)
  let Q0 : Finset (Finset (ZMod 4 × ZMod 4)) :=
    A.powerset.filter fun S ↦ S.card ≤ 2 ∧ mod2Pair (∑ x ∈ S, x) = (0, 0)
  let L0 : Finset (ZMod 4 × ZMod 4) := Finset.univ.filter fun p ↦ mod2Pair p = (0, 0)
  have hQ0_card : Q0.card = 4 := by
    have heqv : Q0 ≃ L0 :=
      { toFun := fun S ↦
          ⟨∑ x ∈ S.1, x, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp S.2).2.2⟩⟩
        invFun := fun v ↦
          let h := Classical.choose (hA v.1)
          ⟨h.1, Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr h.2.1, h.2.2,
              by rw [(Classical.choose_spec (hA v.1)).1]; exact (Finset.mem_filter.mp v.2).2⟩⟩
        left_inv := fun S ↦ Subtype.ext <| by
          dsimp only
          have hS := Finset.mem_filter.mp S.2
          have hu := (Classical.choose_spec (hA (∑ x ∈ S.1, x))).2
            ⟨S.1, Finset.mem_powerset.mp hS.1, hS.2.1⟩ rfl
          exact congrArg Subtype.val hu.symm
        right_inv := fun v ↦ Subtype.ext (Classical.choose_spec (hA v.1)).1 }
    rw [← Fintype.card_coe, Fintype.card_congr heqv, Fintype.card_coe]
    decide
  let Q0_0 : Finset (Finset (ZMod 4 × ZMod 4)) := Q0.filter fun S ↦ S.card = 0
  let Q0_1 : Finset (Finset (ZMod 4 × ZMod 4)) := Q0.filter fun S ↦ S.card = 1
  let Q0_2 : Finset (Finset (ZMod 4 × ZMod 4)) := Q0.filter fun S ↦ S.card = 2
  have hQ0_split : Q0 = Q0_0 ∪ Q0_1 ∪ Q0_2 := by
    ext S
    simp only [Q0, Q0_0, Q0_1, Q0_2, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hS1, hS2, hS3⟩
      rcases (by omega : S.card = 0 ∨ S.card = 1 ∨ S.card = 2) with h0 | h1 | h2
      · exact Or.inl (Or.inl ⟨⟨hS1, hS2, hS3⟩, h0⟩)
      · exact Or.inl (Or.inr ⟨⟨hS1, hS2, hS3⟩, h1⟩)
      · exact Or.inr ⟨⟨hS1, hS2, hS3⟩, h2⟩
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hQ0_0_eq : Q0_0 = {∅} := by
    ext S
    simp only [Q0_0, Q0, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · rintro ⟨_, h0⟩; exact Finset.card_eq_zero.mp h0
    · rintro rfl; exact ⟨⟨Finset.empty_subset A, by decide, by decide⟩, rfl⟩
  have hQ0_1_eq : Q0_1 = A00.image singleton := by
    ext S
    simp only [Q0_1, Q0, A00, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨⟨hSA, _, hSm⟩, hSc1⟩
      rcases Finset.card_eq_one.mp hSc1 with ⟨a, rfl⟩
      rw [Finset.sum_singleton] at hSm
      exact ⟨a, ⟨hSA (Finset.mem_singleton_self a), hSm⟩, rfl⟩
    · rintro ⟨a, ⟨haA, ham⟩, rfl⟩
      exact ⟨⟨Finset.singleton_subset_iff.mpr haA, by simp, by simpa using ham⟩, by simp⟩
  have hQ0_2_eq : Q0_2 =
      A00.powersetCard 2 ∪ A01.powersetCard 2 ∪ A10.powersetCard 2 ∪ A11.powersetCard 2 := by
    ext S
    simp only [Q0_2, Q0, A00, A01, A10, A11, Finset.mem_union, Finset.mem_filter,
      Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hSA, _, hSm⟩, hSc2⟩
      rcases Finset.card_eq_two.mp hSc2 with ⟨a, b, hab, rfl⟩
      rw [Finset.sum_pair hab, mod2Pair_add_eq_zero_iff] at hSm
      have haA := hSA (Finset.mem_insert_self a {b})
      have hbA := hSA (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      rcases hma : mod2Pair a with ⟨u, v⟩
      have hmb : mod2Pair b = (u, v) := hSm.symm.trans hma
      fin_cases u <;> fin_cases v
      · left; left; left
        refine ⟨fun x hx ↦ Finset.mem_filter.mpr ?_, Finset.card_pair hab⟩
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact ⟨haA, hma⟩
        · rw [Finset.mem_singleton] at hx'; subst hx'; exact ⟨hbA, hmb⟩
      · left; left; right
        refine ⟨fun x hx ↦ Finset.mem_filter.mpr ?_, Finset.card_pair hab⟩
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact ⟨haA, hma⟩
        · rw [Finset.mem_singleton] at hx'; subst hx'; exact ⟨hbA, hmb⟩
      · left; right
        refine ⟨fun x hx ↦ Finset.mem_filter.mpr ?_, Finset.card_pair hab⟩
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact ⟨haA, hma⟩
        · rw [Finset.mem_singleton] at hx'; subst hx'; exact ⟨hbA, hmb⟩
      · right
        refine ⟨fun x hx ↦ Finset.mem_filter.mpr ?_, Finset.card_pair hab⟩
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact ⟨haA, hma⟩
        · rw [Finset.mem_singleton] at hx'; subst hx'; exact ⟨hbA, hmb⟩
    · rintro (((⟨hS, hSc2⟩ | ⟨hS, hSc2⟩) | ⟨hS, hSc2⟩) | ⟨hS, hSc2⟩) <;>
      · rcases Finset.card_eq_two.mp hSc2 with ⟨a, b, hab, rfl⟩
        have ha := Finset.mem_filter.mp (hS (Finset.mem_insert_self a {b}))
        have hb := Finset.mem_filter.mp
          (hS (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
        refine ⟨⟨fun x hx ↦ (Finset.mem_filter.mp (hS hx)).1,
          by rw [Finset.card_pair hab], ?_⟩, Finset.card_pair hab⟩
        rw [Finset.sum_pair hab, mod2Pair_add_eq_zero_iff]
        exact ha.2.trans hb.2.symm
  have hQ0_2_card : Q0_2.card =
      A00.card.choose 2 + A01.card.choose 2 + A10.card.choose 2 + A11.card.choose 2 := by
    have hd1 : Disjoint (A00.powersetCard 2) (A01.powersetCard 2) :=
      Finset.disjoint_left.mpr fun S h1 h2 ↦ by
        rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp h1).2 with ⟨a, b, _, rfl⟩
        have c1 := (Finset.mem_filter.mp
          ((Finset.mem_powersetCard.mp h1).1 (Finset.mem_insert_self a {b}))).2
        have c2 := (Finset.mem_filter.mp
          ((Finset.mem_powersetCard.mp h2).1 (Finset.mem_insert_self a {b}))).2
        rw [c1] at c2; cases c2
    have hd2 : Disjoint (A00.powersetCard 2 ∪ A01.powersetCard 2) (A10.powersetCard 2) :=
      Finset.disjoint_left.mpr fun S h12 h3 ↦ by
        rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp h3).2 with ⟨a, b, _, rfl⟩
        have c3 := (Finset.mem_filter.mp
          ((Finset.mem_powersetCard.mp h3).1 (Finset.mem_insert_self a {b}))).2
        rcases Finset.mem_union.mp h12 with h1 | h2
        · have c1 := (Finset.mem_filter.mp
            ((Finset.mem_powersetCard.mp h1).1 (Finset.mem_insert_self a {b}))).2
          rw [c1] at c3; cases c3
        · have c2 := (Finset.mem_filter.mp
            ((Finset.mem_powersetCard.mp h2).1 (Finset.mem_insert_self a {b}))).2
          rw [c2] at c3; cases c3
    have hd3 : Disjoint (A00.powersetCard 2 ∪ A01.powersetCard 2 ∪ A10.powersetCard 2)
        (A11.powersetCard 2) :=
      Finset.disjoint_left.mpr fun S h123 h4 ↦ by
        rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp h4).2 with ⟨a, b, _, rfl⟩
        have c4 := (Finset.mem_filter.mp
          ((Finset.mem_powersetCard.mp h4).1 (Finset.mem_insert_self a {b}))).2
        rcases Finset.mem_union.mp h123 with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · have c1 := (Finset.mem_filter.mp
              ((Finset.mem_powersetCard.mp h1).1 (Finset.mem_insert_self a {b}))).2
            rw [c1] at c4; cases c4
          · have c2 := (Finset.mem_filter.mp
              ((Finset.mem_powersetCard.mp h2).1 (Finset.mem_insert_self a {b}))).2
            rw [c2] at c4; cases c4
        · have c3 := (Finset.mem_filter.mp
            ((Finset.mem_powersetCard.mp h3).1 (Finset.mem_insert_self a {b}))).2
          rw [c3] at c4; cases c4
    rw [hQ0_2_eq, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_powersetCard, Finset.card_powersetCard]
  have hd_01 : Disjoint Q0_0 Q0_1 :=
    Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega
  have hd_012 : Disjoint (Q0_0 ∪ Q0_1) Q0_2 :=
    Finset.disjoint_left.mpr fun S h01 h2 ↦ by
      have h2c := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h01 with h0 | h1
      · have h0c := (Finset.mem_filter.mp h0).2; omega
      · have h1c := (Finset.mem_filter.mp h1).2; omega
  have hQ0_1_card : Q0_1.card = A00.card := by
    rw [hQ0_1_eq, Finset.card_image_of_injective _ Finset.singleton_injective]
  have hfiber_eq :
      1 + A00.card + A00.card.choose 2 + A01.card.choose 2 + A10.card.choose 2 +
        A11.card.choose 2 = 4 := by
    have hc := hQ0_card
    rw [hQ0_split, Finset.card_union_of_disjoint hd_012, Finset.card_union_of_disjoint hd_01,
      hQ0_0_eq, Finset.card_singleton, hQ0_1_card, hQ0_2_card] at hc
    omega
  have hcode_inj : Function.Injective code4x4 := fun p q h ↦ by
    have hp := decode4x4_code4x4 p
    rw [h, decode4x4_code4x4] at hp
    exact hp.symm
  have hcode_lt : ∀ p : ZMod 4 × ZMod 4, code4x4 p < 16 := fun ⟨a, b⟩ ↦ by
    fin_cases a <;> fin_cases b <;> decide
  let toFin : ZMod 4 × ZMod 4 ↪ Fin 16 :=
    ⟨fun p ↦ ⟨code4x4 p, hcode_lt p⟩, fun p q h ↦ hcode_inj (congrArg Fin.val h)⟩
  let AFin : Finset (Fin 16) := A.map toFin
  have hAFin_card : AFin.card = 5 := by rw [Finset.card_map, hAcard]
  let l := AFin.sort (· ≤ ·)
  have hl_len : l.length = 5 := by rw [Finset.length_sort, hAFin_card]
  have hl_sorted : l.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hl_nodup : l.Nodup := Finset.sort_nodup _ _
  have hcount_eq : ∀ c : ZMod 2 × ZMod 2,
      (A.filter fun p ↦ mod2Pair p = c).card =
        (l.map fun x : Fin 16 ↦ cosetCode4x4 x.val).count (c.1.val * 2 + c.2.val) := by
    intro c
    have h1 : (A.filter fun p ↦ mod2Pair p = c).card =
        (AFin.filter fun x : Fin 16 ↦ cosetCode4x4 x.val = c.1.val * 2 + c.2.val).card := by
      refine Finset.card_bij (fun p _ ↦ toFin p) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpA, hpc⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_map_of_mem toFin hpA, ?_⟩
        change cosetCode4x4 (code4x4 p) = c.1.val * 2 + c.2.val
        rw [cosetCode4x4_eq, hpc]
      · intro p₁ _ p₂ _ h
        exact toFin.injective h
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxA, hxc⟩
        rcases Finset.mem_map.mp hxA with ⟨p, hpA, rfl⟩
        refine ⟨p, Finset.mem_filter.mpr ⟨hpA, ?_⟩, rfl⟩
        have hxc' : cosetCode4x4 (code4x4 p) = c.1.val * 2 + c.2.val := hxc
        rw [cosetCode4x4_eq] at hxc'
        rcases hmp : mod2Pair p with ⟨u, v⟩
        rcases c with ⟨cu, cv⟩
        rw [hmp] at hxc'
        fin_cases u <;> fin_cases v <;> fin_cases cu <;> fin_cases cv <;> simp_all <;> cases hxc'
    have hflt_nodup :
        (l.filter fun x : Fin 16 ↦ cosetCode4x4 x.val = c.1.val * 2 + c.2.val).Nodup :=
      hl_nodup.filter _
    have hflt_toFinset :
        (l.filter fun x : Fin 16 ↦ cosetCode4x4 x.val = c.1.val * 2 + c.2.val).toFinset =
          AFin.filter fun x : Fin 16 ↦ cosetCode4x4 x.val = c.1.val * 2 + c.2.val := by
      ext x
      simp [l]
    rw [h1, ← hflt_toFinset, List.toFinset_card_of_nodup hflt_nodup,
      List.count_eq_length_filter]
    simp only [List.filter_map, Function.comp_def, List.length_map]
    congr 1
  match hm : l with
  | [x0, x1, x2, x3, x4] =>
    have hAeq : A =
        ({decode4x4 x0.val, decode4x4 x1.val, decode4x4 x2.val,
          decode4x4 x3.val, decode4x4 x4.val} : Finset (ZMod 4 × ZMod 4)) := by
      ext z
      have hmem : z ∈ A ↔ toFin z ∈ AFin := (Finset.mem_map' toFin).symm
      rw [hmem, ← Finset.mem_sort (· ≤ ·)]
      change toFin z ∈ l ↔ _
      rw [hm]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (h | h | h | h | h)
        · left; rw [← decode4x4_code4x4 z]
          exact congrArg (fun u : Fin 16 ↦ decode4x4 u.val) h
        · right; left; rw [← decode4x4_code4x4 z]
          exact congrArg (fun u : Fin 16 ↦ decode4x4 u.val) h
        · right; right; left; rw [← decode4x4_code4x4 z]
          exact congrArg (fun u : Fin 16 ↦ decode4x4 u.val) h
        · right; right; right; left; rw [← decode4x4_code4x4 z]
          exact congrArg (fun u : Fin 16 ↦ decode4x4 u.val) h
        · right; right; right; right; rw [← decode4x4_code4x4 z]
          exact congrArg (fun u : Fin 16 ↦ decode4x4 u.val) h
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · left; exact Fin.ext (code4x4_decode4x4 x0)
        · right; left; exact Fin.ext (code4x4_decode4x4 x1)
        · right; right; left; exact Fin.ext (code4x4_decode4x4 x2)
        · right; right; right; left; exact Fin.ext (code4x4_decode4x4 x3)
        · right; right; right; right; exact Fin.ext (code4x4_decode4x4 x4)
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
      have hx00 : decode4x4 x0.val = ((0 : ZMod 4), (0 : ZMod 4)) := by
        have : x0.val = 0 := by omega
        rw [this]; decide
      exact h0A (hAeq ▸ hx00 ▸ by simp)
    have hfiber_list :
        let cs := [cosetCode4x4 x0.val, cosetCode4x4 x1.val, cosetCode4x4 x2.val,
          cosetCode4x4 x3.val, cosetCode4x4 x4.val]
        let k00 := cs.count 0
        let k01 := cs.count 1
        let k10 := cs.count 2
        let k11 := cs.count 3
        1 + k00 + k00.choose 2 + k01.choose 2 + k10.choose 2 + k11.choose 2 = 4 := by
      have c00 : A00.card = [cosetCode4x4 x0.val, cosetCode4x4 x1.val,
          cosetCode4x4 x2.val, cosetCode4x4 x3.val, cosetCode4x4 x4.val].count 0 :=
        hcount_eq (0, 0)
      have c01 : A01.card = [cosetCode4x4 x0.val, cosetCode4x4 x1.val,
          cosetCode4x4 x2.val, cosetCode4x4 x3.val, cosetCode4x4 x4.val].count 1 :=
        hcount_eq (0, 1)
      have c10 : A10.card = [cosetCode4x4 x0.val, cosetCode4x4 x1.val,
          cosetCode4x4 x2.val, cosetCode4x4 x3.val, cosetCode4x4 x4.val].count 2 :=
        hcount_eq (1, 0)
      have c11 : A11.card = [cosetCode4x4 x0.val, cosetCode4x4 x1.val,
          cosetCode4x4 x2.val, cosetCode4x4 x3.val, cosetCode4x4 x4.val].count 3 :=
        hcount_eq (1, 1)
      dsimp only
      rw [← c00, ← c01, ← c10, ← c11]
      exact hfiber_eq
    have hnd := nodup_sums5_of_isPerfectRestrictedAddBasis
      (by decide : Fintype.card (ZMod 4 × ZMod 4) = 16) (hAeq ▸ hA)
    have hmap : (sums5 (decode4x4 x0.val) (decode4x4 x1.val) (decode4x4 x2.val)
        (decode4x4 x3.val) (decode4x4 x4.val)).map code4x4 =
        sums5Code4x4 x0.val x1.val x2.val x3.val x4.val := by
      have hcode_dec : ∀ u : Fin 16, code4x4 (decode4x4 u.val) = u.val := fun u ↦ by
        fin_cases u <;> decide
      simp only [sums5_def, sums5Code4x4, List.map_cons, List.map_nil, ← addCode4x4_eq, hcode_dec]
      rfl
    exact zmod4x4_check x0 hx0_pos x1 h01 x2 h12 x3 h23 x4 h34 hfiber_list
      (hmap ▸ hnd.map hcode_inj)
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp at hl_len

end ZModFourSqImpossible

end Papers.arxiv_2211_13675
