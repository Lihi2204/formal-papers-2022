module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shir Peleg, Amir Shpilka, "Robust
   Sylvester-Gallai type theorem for quadratic polynomials", arXiv:2202.04932,
   https://arxiv.org/abs/2202.04932. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Papers.arxiv_2202_04932.DesignMatrix

/-!
# Dvir–Saraf–Wigderson Robust Sylvester–Gallai Theorem over `ℂ`

This module deduces Theorem 1.9 of Dvir–Saraf–Wigderson (2014) (`thm:DSW` in `arXiv:2202.04932`)
from the complex `(q, k, t)`-design matrix rank bound in `DesignMatrix.lean`.

## Main definitions

* `Papers.arxiv_2202_04932.PairwiseLinIndep`: pairwise linear independence of a finite set of
  vectors over `ℂ`.
* `Papers.arxiv_2202_04932.IsDeltaSGVectors`: projective/vector `δ`-SG configuration over `ℂ`.
* `Papers.arxiv_2202_04932.IsDeltaSGConfig`: affine `δ`-SG configuration in `ℂⁿ`
  (`def:delta-SGConf`).

## Main results

* `Papers.arxiv_2202_04932.dsw_robust_sg_vectors`: projective/vector version of Theorem 1.9 of
  DSW14 (`dim(span S) ≤ 12 / δ`).
* `Papers.arxiv_2202_04932.dsw_robust_sg`: affine version of `thm:DSW`
  (`dim(span S) ≤ 12 / δ + 1`).
-/

public section

namespace Papers.arxiv_2202_04932

open Finset Matrix

/-! ### Triple system on a special line (`s ≥ 3` points) -/

private lemma exists_line_triples {α : Type*} [DecidableEq α] (L : Finset α) (hL : 3 ≤ L.card) :
    ∃ T : Finset (Finset α),
      (∀ t ∈ T, t ⊆ L ∧ t.card = 3) ∧
      (∀ a ∈ L, (L.card : ℝ) - 1 ≤ 2 * ((T.filter fun t => a ∈ t).card : ℝ)) ∧
      (∀ a b, a ≠ b → (T.filter fun t => a ∈ t ∧ b ∈ t).card ≤ 2) := by
  classical
  set s := L.card with hs_def
  let e : Fin s ≃ L := (Fintype.equivFinOfCardEq (by simp [s])).symm
  have : NeZero s := ⟨by omega⟩
  let f : ZMod s → α := fun x => (e ⟨x.val, ZMod.val_lt x⟩).1
  have hf_inj : Function.Injective f := fun x y h => by
    have h1 := e.injective (Subtype.ext h)
    have h2 : x.val = y.val := congrArg Fin.val h1
    exact (ZMod.val_injective s) h2
  have hf_mem : ∀ x : ZMod s, f x ∈ L := fun x => (e ⟨x.val, ZMod.val_lt x⟩).2
  have hf_surj : ∀ a ∈ L, ∃ x : ZMod s, f x = a := by
    intro a ha
    let idx := e.symm ⟨a, ha⟩
    refine ⟨(idx.1 : ZMod s), ?_⟩
    simp only [f, ZMod.val_natCast_of_lt idx.2, Fin.eta]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨a, ha⟩)
  rcases Nat.lt_or_ge s 5 with hsmall | hlarge
  · refine ⟨L.powersetCard 3, ?_, ?_, ?_⟩
    · intro t ht; exact Finset.mem_powersetCard.mp ht
    · intro a ha
      have hcard : ((L.powersetCard 3).filter fun t => a ∈ t).card = (L.erase a).card.choose 2 := by
        let g : Finset α → Finset α := insert a
        have heq : (L.powersetCard 3).filter (fun t => a ∈ t) =
            ((L.erase a).powersetCard 2).image g := by
          ext t
          simp only [mem_filter, mem_powersetCard, mem_image, g]
          constructor
          · rintro ⟨⟨htL, ht3⟩, hat⟩
            refine ⟨t.erase a, ⟨?_, ?_⟩, Finset.insert_erase hat⟩
            · exact Finset.erase_subset_erase a htL
            · rw [Finset.card_erase_of_mem hat, ht3]
          · rintro ⟨u, ⟨huL, hu2⟩, rfl⟩
            have ha_not : a ∉ u := fun h => (Finset.notMem_erase a L) (huL h)
            refine ⟨⟨Finset.insert_subset ha (huL.trans (Finset.erase_subset a L)), ?_⟩,
              mem_insert_self a u⟩
            rw [card_insert_of_notMem ha_not, hu2]
        rw [heq, card_image_of_injOn, card_powersetCard]
        intro u₁ hu₁ u₂ hu₂ h
        have h1 : a ∉ u₁ := fun hx => (Finset.notMem_erase a L) ((mem_powersetCard.mp hu₁).1 hx)
        have h2 : a ∉ u₂ := fun hx => (Finset.notMem_erase a L) ((mem_powersetCard.mp hu₂).1 hx)
        have := congrArg (fun t => t.erase a) h
        simpa [g, Finset.erase_insert h1, Finset.erase_insert h2] using this
      rw [hcard, Finset.card_erase_of_mem ha]
      have hs34 : s = 3 ∨ s = 4 := by omega
      rcases hs34 with hs3 | hs4
      · rw [← hs_def, hs3]; norm_num
      · rw [← hs_def, hs4]; norm_num
    · intro a b hab
      by_cases ha : a ∈ L
      · by_cases hb : b ∈ L
        · have heq : ((L.powersetCard 3).filter fun t => a ∈ t ∧ b ∈ t) =
              ((L.erase a).erase b).image (fun c => ({a, b, c} : Finset α)) := by
            ext t
            simp only [mem_filter, mem_powersetCard, mem_image]
            constructor
            · rintro ⟨⟨htL, ht3⟩, hat, hbt⟩
              have hcard1 : ((t.erase a).erase b).card = 1 := by
                rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hbt⟩),
                  card_erase_of_mem hat, ht3]
              obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard1
              have hcmem : c ∈ (t.erase a).erase b := hc ▸ mem_singleton_self c
              refine ⟨c, mem_erase.mpr ⟨(mem_erase.mp hcmem).1,
                mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp hcmem).2).1,
                  htL (mem_of_mem_erase (mem_of_mem_erase hcmem))⟩⟩, ?_⟩
              ext x
              simp only [mem_insert, mem_singleton]
              constructor
              · rintro (rfl | rfl | rfl)
                · exact hat
                · exact hbt
                · exact mem_of_mem_erase (mem_of_mem_erase hcmem)
              · intro hx
                by_cases hxa : x = a
                · exact Or.inl hxa
                · by_cases hxb : x = b
                  · exact Or.inr (Or.inl hxb)
                  · right; right
                    have : x ∈ (t.erase a).erase b :=
                      mem_erase.mpr ⟨hxb, mem_erase.mpr ⟨hxa, hx⟩⟩
                    rw [hc] at this
                    exact mem_singleton.mp this
            · rintro ⟨c, hc, rfl⟩
              have hcb : c ≠ b := (mem_erase.mp hc).1
              have hca : c ≠ a := (mem_erase.mp (mem_erase.mp hc).2).1
              have hcL : c ∈ L := mem_of_mem_erase (mem_of_mem_erase hc)
              refine ⟨⟨?_, ?_⟩, mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _)⟩
              · intro x hx
                simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl | rfl <;> assumption
              · rw [card_insert_of_notMem (by simp [hab, hca.symm]),
                  card_insert_of_notMem (by simp [hcb.symm]), card_singleton]
          rw [heq]
          have hle := Finset.card_image_le (s := (L.erase a).erase b)
            (f := fun c => ({a, b, c} : Finset α))
          have hcb : ((L.erase a).erase b).card = s - 2 := by
            rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb⟩), card_erase_of_mem ha, ← hs_def]
            omega
          omega
        · have : ((L.powersetCard 3).filter fun t => a ∈ t ∧ b ∈ t) = ∅ := by
            ext t; simp only [mem_filter, mem_powersetCard, notMem_empty, iff_false, not_and]
            rintro ⟨htL, _⟩ _ hbt; exact hb (htL hbt)
          simp [this]
      · have : ((L.powersetCard 3).filter fun t => a ∈ t ∧ b ∈ t) = ∅ := by
          ext t; simp only [mem_filter, mem_powersetCard, notMem_empty, iff_false, not_and]
          rintro ⟨htL, _⟩ hat _; exact ha (htL hat)
        simp [this]
  · let T0 : Finset (Finset (ZMod s)) :=
      (univ : Finset (ZMod s)).powersetCard 3 |>.filter fun t => ∑ x ∈ t, x = 0
    let T1 : Finset (Finset (ZMod s)) :=
      (univ : Finset (ZMod s)).powersetCard 3 |>.filter fun t => ∑ x ∈ t, x = 1
    let Tz : Finset (Finset (ZMod s)) := T0 ∪ T1
    let T : Finset (Finset α) := Tz.image (Finset.image f)
    have h01 : (0 : ZMod s) ≠ 1 := by
      have : Fact (1 < s) := ⟨by omega⟩
      exact zero_ne_one
    have hT01_disj : Disjoint T0 T1 := by
      rw [Finset.disjoint_left]
      intro t ht0 ht1
      exact h01 ((mem_filter.mp ht0).2.symm.trans (mem_filter.mp ht1).2)
    have himg_inj : Function.Injective (Finset.image f) := Finset.image_injective hf_inj
    refine ⟨T, ?_, ?_, ?_⟩
    · intro t ht
      rcases mem_image.mp ht with ⟨u, hu, rfl⟩
      have hu3 : u.card = 3 := by
        rcases mem_union.mp hu with h | h
        · exact (mem_powersetCard.mp (mem_filter.mp h).1).2
        · exact (mem_powersetCard.mp (mem_filter.mp h).1).2
      refine ⟨fun a ha => ?_, by rw [card_image_of_injective u hf_inj, hu3]⟩
      rcases mem_image.mp ha with ⟨x, _, rfl⟩
      exact hf_mem x
    · intro a ha
      obtain ⟨x, rfl⟩ := hf_surj a ha
      have hdeg_r : ∀ r : ZMod s,
          let bad := ({x, r - 2 * x} : Finset (ZMod s)) ∪
            (univ.filter fun y : ZMod s => 2 * y = r - x)
          (univ \ bad).card = 2 * ((univ.powersetCard 3 |>.filter fun u =>
            ∑ z ∈ u, z = r ∧ x ∈ u).card) := by
        intro r
        dsimp only
        let goodY := univ \ (({x, r - 2 * x} : Finset (ZMod s)) ∪
          (univ.filter fun y : ZMod s => 2 * y = r - x))
        let Hr := (univ : Finset (ZMod s)).powersetCard 3 |>.filter fun u =>
          ∑ z ∈ u, z = r ∧ x ∈ u
        let φ : ZMod s → Finset (ZMod s) := fun y => {x, y, r - x - y}
        have hφ_mem : ∀ y ∈ goodY, φ y ∈ Hr := by
          intro y hy
          simp only [goodY, mem_sdiff, mem_univ, true_and, mem_union, mem_insert, mem_singleton,
            mem_filter, not_or] at hy
          obtain ⟨⟨hyx, hy2x⟩, hy2⟩ := hy
          have hzx : r - x - y ≠ x := fun h => hy2x (by linear_combination -h)
          have hzy : r - x - y ≠ y := fun h => hy2 (by linear_combination -h)
          have hcard3 : (φ y).card = 3 := by
            simp only [φ]
            rw [card_insert_of_notMem (by simp [Ne.symm hyx, Ne.symm hzx]),
              card_insert_of_notMem (by simp [Ne.symm hzy]), card_singleton]
          have hsumr : ∑ z ∈ φ y, z = r := by
            simp only [φ]
            rw [sum_insert (by simp [Ne.symm hyx, Ne.symm hzx]),
              sum_insert (by simp [Ne.symm hzy]), sum_singleton]
            ring
          exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hcard3⟩, hsumr,
            mem_insert_self _ _⟩
        have hfib : ∀ u ∈ Hr, (goodY.filter fun y => φ y = u).card = 2 := by
          intro u hu
          rcases mem_filter.mp hu with ⟨hu3, hsumu, hxu⟩
          have hcu : u.card = 3 := (mem_powersetCard.mp hu3).2
          have hce : (u.erase x).card = 2 := by rw [card_erase_of_mem hxu, hcu]
          have heq : goodY.filter (fun y => φ y = u) = u.erase x := by
            ext y
            simp only [mem_filter, mem_erase]
            constructor
            · rintro ⟨hy, rfl⟩
              have hyx : y ≠ x := by
                simp only [goodY, mem_sdiff, mem_univ, true_and, mem_union, mem_insert,
                  mem_singleton, not_or] at hy
                exact hy.1.1
              exact ⟨hyx, mem_insert_of_mem (mem_insert_self _ _)⟩
            · rintro ⟨hyx, hyu⟩
              have hcard1 : ((u.erase x).erase y).card = 1 := by
                rw [card_erase_of_mem (mem_erase.mpr ⟨hyx, hyu⟩), hce]
              obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
              have hzm : z ∈ (u.erase x).erase y := hz ▸ mem_singleton_self z
              have hzy : z ≠ y := (mem_erase.mp hzm).1
              have hzx : z ≠ x := (mem_erase.mp (mem_erase.mp hzm).2).1
              have hzu : z ∈ u := mem_of_mem_erase (mem_of_mem_erase hzm)
              have hu_eq : u = {x, y, z} := by
                ext w
                simp only [mem_insert, mem_singleton]
                constructor
                · intro hw
                  by_cases hwx : w = x; · exact Or.inl hwx
                  by_cases hwy : w = y; · exact Or.inr (Or.inl hwy)
                  right; right
                  have : w ∈ (u.erase x).erase y :=
                    mem_erase.mpr ⟨hwy, mem_erase.mpr ⟨hwx, hw⟩⟩
                  rw [hz] at this; exact mem_singleton.mp this
                · rintro (rfl | rfl | rfl) <;> assumption
              have hz_val : z = r - x - y := by
                rw [hu_eq, sum_insert (by simp [Ne.symm hyx, Ne.symm hzx]),
                  sum_insert (by simp [Ne.symm hzy]), sum_singleton] at hsumu
                linear_combination hsumu
              refine ⟨?_, ?_⟩
              · simp only [goodY, mem_sdiff, mem_univ, true_and, mem_union, mem_insert,
                  mem_singleton, mem_filter, not_or]
                refine ⟨⟨hyx, fun h => hzx (by rw [hz_val, h]; ring)⟩,
                  fun h => hzy (by rw [hz_val]; linear_combination -h)⟩
              · rw [hu_eq, hz_val]
          rw [heq, hce]
        have hcount := Finset.card_eq_sum_card_fiberwise hφ_mem
        rw [Finset.sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm] at hcount
        exact hcount
      have h2v : (2 : ZMod s).val = 2 := by
        simpa using ZMod.val_natCast_of_lt (a := 2) (by omega : 2 < s)
      have htwo_le : ∀ c : ZMod s, (univ.filter fun y : ZMod s => 2 * y = c).card ≤ 2 := by
        intro c
        by_cases hne : (univ.filter fun y : ZMod s => 2 * y = c).Nonempty
        · obtain ⟨y₀, hy₀⟩ := hne
          have hy₀' : 2 * y₀ = c := (mem_filter.mp hy₀).2
          have hsub : (univ.filter fun y : ZMod s => 2 * y = c) ⊆
              (univ.filter fun d : ZMod s => 2 * d = 0).image (fun d => y₀ + d) := by
            intro y hy
            refine mem_image.mpr ⟨y - y₀, mem_filter.mpr ⟨mem_univ _, ?_⟩, by ring⟩
            have hy' : 2 * y = c := (mem_filter.mp hy).2
            linear_combination hy' - hy₀'
          have hker : (univ.filter fun d : ZMod s => 2 * d = 0).card ≤ 2 := by
            have hsub2 : (univ.filter fun d : ZMod s => 2 * d = 0) ⊆
                ({0, ((s / 2 : ℕ) : ZMod s)} : Finset (ZMod s)) := by
              intro d hd
              have h2d : 2 * d = 0 := (mem_filter.mp hd).2
              have hval : (2 * d.val) % s = 0 := by
                have := congrArg ZMod.val h2d
                rwa [ZMod.val_mul, h2v, ZMod.val_zero] at this
              have hlt : d.val < s := ZMod.val_lt d
              rcases Nat.dvd_of_mod_eq_zero hval with ⟨q, hq⟩
              have hq01 : q = 0 ∨ q = 1 := by
                have hq2 : q < 2 := by nlinarith
                omega
              rcases hq01 with rfl | rfl
              · have h0 : d.val = 0 := by omega
                have hd0 : d = 0 := ZMod.val_injective s (by simpa using h0)
                rw [hd0]; exact mem_insert_self _ _
              · refine mem_insert_of_mem (mem_singleton.mpr ?_)
                apply ZMod.val_injective s
                rw [ZMod.val_natCast_of_lt (by omega)]
                omega
            exact (card_le_card hsub2).trans Finset.card_le_two
          exact (card_le_card hsub).trans (card_image_le.trans hker)
        · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne]
      have htwo_sum : (univ.filter fun y : ZMod s => 2 * y = 0 - x).card +
          (univ.filter fun y : ZMod s => 2 * y = 1 - x).card ≤ 2 := by
        by_cases heven : Even s
        · obtain ⟨k, hk⟩ := heven
          have hnotboth : ¬ ((univ.filter fun y : ZMod s => 2 * y = 0 - x).Nonempty ∧
              (univ.filter fun y : ZMod s => 2 * y = 1 - x).Nonempty) := by
            rintro ⟨⟨y₀, hy₀⟩, ⟨y₁, hy₁⟩⟩
            have h0 : 2 * y₀ = 0 - x := (mem_filter.mp hy₀).2
            have h1 : 2 * y₁ = 1 - x := (mem_filter.mp hy₁).2
            have hdiff : 2 * (y₁ - y₀) = 1 := by linear_combination h1 - h0
            have hval := congrArg ZMod.val hdiff
            have hs1 : (1 : ZMod s).val = 1 :=
              ZMod.val_one_eq_one_mod s ▸ Nat.mod_eq_of_lt (by omega)
            rw [ZMod.val_mul, h2v, hs1] at hval
            have hev : 2 ∣ s := ⟨k, by omega⟩
            have hmod : (2 * (y₁ - y₀).val) % s % 2 = (2 * (y₁ - y₀).val) % 2 :=
              Nat.mod_mod_of_dvd _ hev
            rw [hval] at hmod
            omega
          by_cases h0 : (univ.filter fun y : ZMod s => 2 * y = 0 - x).Nonempty
          · have h1 : (univ.filter fun y : ZMod s => 2 * y = 1 - x) = ∅ :=
              Finset.not_nonempty_iff_eq_empty.mp fun h1 => hnotboth ⟨h0, h1⟩
            rw [h1, card_empty, add_zero]; exact htwo_le _
          · rw [Finset.not_nonempty_iff_eq_empty.mp h0, card_empty, zero_add]; exact htwo_le _
        · have h1 : ∀ c : ZMod s, (univ.filter fun y : ZMod s => 2 * y = c).card ≤ 1 := by
            intro c
            refine Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ => ?_
            have hdiff : 2 * (y₁ - y₂) = 0 := by
              linear_combination (mem_filter.mp hy₁).2 - (mem_filter.mp hy₂).2
            have hval : (2 * (y₁ - y₂).val) % s = 0 := by
              have := congrArg ZMod.val hdiff
              rwa [ZMod.val_mul, h2v, ZMod.val_zero] at this
            have hlt : (y₁ - y₂).val < s := ZMod.val_lt _
            have hodd : s % 2 = 1 := by rw [Nat.even_iff] at heven; omega
            rcases Nat.dvd_of_mod_eq_zero hval with ⟨q, hq⟩
            have hq2 : q < 2 := by nlinarith
            have h0 : (y₁ - y₂).val = 0 := by
              rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl <;> omega
            have : y₁ - y₂ = 0 := ZMod.val_injective s (by simpa using h0)
            exact sub_eq_zero.mp this
          exact Nat.add_le_add (h1 _) (h1 _)
      have hcard_T : (T.filter fun t => f x ∈ t).card =
          ((T0.filter fun u => x ∈ u).card) + ((T1.filter fun u => x ∈ u).card) := by
        have h1 : T.filter (fun t => f x ∈ t) =
          (Tz.filter fun u => x ∈ u).image (Finset.image f) := by
          ext t
          simp only [T, mem_filter, mem_image]
          constructor
          · rintro ⟨⟨u, hu, rfl⟩, hfx⟩
            rcases mem_image.mp hfx with ⟨y, hyu, hyx⟩
            exact ⟨u, ⟨hu, hf_inj hyx ▸ hyu⟩, rfl⟩
          · rintro ⟨u, ⟨hu, hxu⟩, rfl⟩
            exact ⟨⟨u, hu, rfl⟩, mem_image_of_mem f hxu⟩
        rw [h1, card_image_of_injective _ himg_inj, show Tz.filter (fun u => x ∈ u) =
            (T0.filter fun u => x ∈ u) ∪ (T1.filter fun u => x ∈ u) from by
              ext u; simp only [Tz, mem_filter, mem_union]; tauto]
        exact card_union_of_disjoint (hT01_disj.mono (filter_subset _ _) (filter_subset _ _))
      have h0 := hdeg_r 0
      have h1 := hdeg_r 1
      dsimp only at h0 h1
      have hs0 : (univ \ (({x, 0 - 2 * x} : Finset (ZMod s)) ∪
          (univ.filter fun y : ZMod s => 2 * y = 0 - x))).card ≥
          s - (2 + (univ.filter fun y : ZMod s => 2 * y = 0 - x).card) := by
        have hcard_u : (univ : Finset (ZMod s)).card = s := by simp [ZMod.card]
        have hsub_le : (({x, 0 - 2 * x} : Finset (ZMod s)) ∪
            (univ.filter fun y : ZMod s => 2 * y = 0 - x)).card ≤
            2 + (univ.filter fun y : ZMod s => 2 * y = 0 - x).card :=
          (card_union_le _ _).trans (Nat.add_le_add_right Finset.card_le_two _)
        have := Finset.le_card_sdiff (({x, 0 - 2 * x} : Finset (ZMod s)) ∪
          (univ.filter fun y : ZMod s => 2 * y = 0 - x)) univ
        omega
      have hs1 : (univ \ (({x, 1 - 2 * x} : Finset (ZMod s)) ∪
          (univ.filter fun y : ZMod s => 2 * y = 1 - x))).card ≥
          s - (2 + (univ.filter fun y : ZMod s => 2 * y = 1 - x).card) := by
        have hcard_u : (univ : Finset (ZMod s)).card = s := by simp [ZMod.card]
        have hsub_le : (({x, 1 - 2 * x} : Finset (ZMod s)) ∪
            (univ.filter fun y : ZMod s => 2 * y = 1 - x)).card ≤
            2 + (univ.filter fun y : ZMod s => 2 * y = 1 - x).card :=
          (card_union_le _ _).trans (Nat.add_le_add_right Finset.card_le_two _)
        have := Finset.le_card_sdiff (({x, 1 - 2 * x} : Finset (ZMod s)) ∪
          (univ.filter fun y : ZMod s => 2 * y = 1 - x)) univ
        omega
      have hfil0 : (T0.filter fun u => x ∈ u) =
          (univ.powersetCard 3 |>.filter fun u => ∑ z ∈ u, z = 0 ∧ x ∈ u) := by
        ext u; simp [T0, and_assoc]
      have hfil1 : (T1.filter fun u => x ∈ u) =
          (univ.powersetCard 3 |>.filter fun u => ∑ z ∈ u, z = 1 ∧ x ∈ u) := by
        ext u; simp [T1, and_assoc]
      rw [hcard_T, hfil0, hfil1]
      have hnat : s - 1 ≤ 2 * (((univ.powersetCard 3 |>.filter fun u =>
          ∑ z ∈ u, z = 0 ∧ x ∈ u).card) +
          ((univ.powersetCard 3 |>.filter fun u =>
            ∑ z ∈ u, z = 1 ∧ x ∈ u).card)) := by omega
      have hcast : ((s - 1 : ℕ) : ℝ) ≤ 2 * (((univ.powersetCard 3 |>.filter fun u =>
          ∑ z ∈ u, z = 0 ∧ x ∈ u).card +
          (univ.powersetCard 3 |>.filter fun u =>
            ∑ z ∈ u, z = 1 ∧ x ∈ u).card : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one] at hcast
      simpa only [← hs_def] using hcast
    · intro a b hab
      by_cases ha : a ∈ L
      · by_cases hb : b ∈ L
        · obtain ⟨x, rfl⟩ := hf_surj a ha
          obtain ⟨y, rfl⟩ := hf_surj b hb
          have hxy : x ≠ y := fun h => hab (congrArg f h)
          have hsub : T.filter (fun t => f x ∈ t ∧ f y ∈ t) ⊆
              ({({x, y, 0 - x - y} : Finset (ZMod s)).image f,
                ({x, y, 1 - x - y} : Finset (ZMod s)).image f} : Finset (Finset α)) := by
            intro t ht
            rcases mem_filter.mp ht with ⟨htT, hxt, hyt⟩
            rcases mem_image.mp htT with ⟨u, hu, rfl⟩
            have hxu : x ∈ u := by
              rcases mem_image.mp hxt with ⟨x', hx', hfx⟩; exact hf_inj hfx ▸ hx'
            have hyu : y ∈ u := by
              rcases mem_image.mp hyt with ⟨y', hy', hfy⟩; exact hf_inj hfy ▸ hy'
            have hu_sum : (∑ z ∈ u, z = 0 ∨ ∑ z ∈ u, z = 1) ∧ u.card = 3 := by
              rcases mem_union.mp hu with h0 | h1
              · exact ⟨Or.inl (mem_filter.mp h0).2, (mem_powersetCard.mp (mem_filter.mp h0).1).2⟩
              · exact ⟨Or.inr (mem_filter.mp h1).2, (mem_powersetCard.mp (mem_filter.mp h1).1).2⟩
            have hce : ((u.erase x).erase y).card = 1 := by
              rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hyu⟩),
                card_erase_of_mem hxu, hu_sum.2]
            obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hce
            have hzm : z ∈ (u.erase x).erase y := hz ▸ mem_singleton_self z
            have hzy : z ≠ y := (mem_erase.mp hzm).1
            have hzx : z ≠ x := (mem_erase.mp (mem_erase.mp hzm).2).1
            have hzu : z ∈ u := mem_of_mem_erase (mem_of_mem_erase hzm)
            have hu_eq : u = {x, y, z} := by
              ext w
              simp only [mem_insert, mem_singleton]
              constructor
              · intro hw
                by_cases hwx : w = x; · exact Or.inl hwx
                by_cases hwy : w = y; · exact Or.inr (Or.inl hwy)
                right; right
                have : w ∈ (u.erase x).erase y := mem_erase.mpr ⟨hwy, mem_erase.mpr ⟨hwx, hw⟩⟩
                rw [hz] at this; exact mem_singleton.mp this
              · rintro (rfl | rfl | rfl) <;> assumption
            have hsum_xyz : ∑ w ∈ u, w = x + y + z := by
              rw [hu_eq, sum_insert (by simp [hxy, hzx.symm]),
                sum_insert (by simp [hzy.symm]), sum_singleton]; ring
            rcases hu_sum.1 with h0 | h1
            · rw [mem_insert, mem_singleton]
              left; congr 1
              have : z = 0 - x - y := by linear_combination h0 - hsum_xyz
              rw [hu_eq, this]
            · rw [mem_insert, mem_singleton]
              right; congr 1
              have : z = 1 - x - y := by linear_combination h1 - hsum_xyz
              rw [hu_eq, this]
          exact (card_le_card hsub).trans Finset.card_le_two
        · have : T.filter (fun t => a ∈ t ∧ b ∈ t) = ∅ := by
            ext t; simp only [T, mem_filter, mem_image, notMem_empty, iff_false, not_and]
            rintro ⟨u, _, rfl⟩ _ hbt
            rcases mem_image.mp hbt with ⟨y, _, rfl⟩
            exact hb (hf_mem y)
          simp [this]
      · have : T.filter (fun t => a ∈ t ∧ b ∈ t) = ∅ := by
          ext t; simp only [T, mem_filter, mem_image, notMem_empty, iff_false, not_and]
          rintro ⟨u, _, rfl⟩ hat _
          rcases mem_image.mp hat with ⟨x, _, rfl⟩
          exact ha (hf_mem x)
        simp [this]

/-! ### Robust Sylvester–Gallai theorems over `ℂ` (`def:delta-SGConf`, `thm:DSW`) -/

/-- A finite set of vectors over `ℂ` is pairwise linearly independent if all elements are nonzero
and every pair of distinct elements is linearly independent over `ℂ`. -/
@[expose] def PairwiseLinIndep {V : Type*} [AddCommGroup V] [Module ℂ V] (S : Finset V) : Prop :=
  (∀ v ∈ S, v ≠ 0) ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → LinearIndependent ℂ ![u, v]

/-- Vector/projective `δ`-SG configuration: a finite set `S` of pairwise linearly independent
vectors in `V` over `ℂ` such that for every `u ∈ S`, at least `δ * (|S| - 1)` vectors
`v ∈ S \ {u}` span a third vector `w ∈ S \ {u, v}`. -/
@[expose] def IsDeltaSGVectors {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Finset V) (δ : ℝ) : Prop :=
  PairwiseLinIndep S ∧
  ∀ u ∈ S, δ * ((S.card : ℝ) - 1) ≤
    ({v : V | v ∈ S ∧ v ≠ u ∧ ∃ w ∈ S, w ≠ u ∧ w ≠ v ∧
      w ∈ Submodule.span ℂ ({u, v} : Set V)}).ncard

/-- Affine `δ`-SG configuration (`def:delta-SGConf`): a finite set `S` of points in `ℂⁿ` such that
for every `u ∈ S`, at least `δ * (|S| - 1)` points `v ∈ S \ {u}` lie on an affine line containing
a third point `w ∈ S \ {u, v}`. -/
@[expose] def IsDeltaSGConfig {n : ℕ} (S : Finset (Fin n → ℂ)) (δ : ℝ) : Prop :=
  ∀ u ∈ S, δ * ((S.card : ℝ) - 1) ≤
    ({v : Fin n → ℂ | v ∈ S ∧ v ≠ u ∧ ∃ w ∈ S, w ≠ u ∧ w ≠ v ∧
      w ∈ affineSpan ℂ ({u, v} : Set (Fin n → ℂ))}).ncard

private lemma exists_triple_dep_coeffs {V : Type*} [AddCommGroup V] [Module ℂ V]
    {u v w : V} (huw : LinearIndependent ℂ ![u, w])
    (hvw : LinearIndependent ℂ ![v, w]) (hmem : w ∈ Submodule.span ℂ ({u, v} : Set V)) :
    ∃ a b c : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a • u + b • v + c • w = 0 := by
  rw [Submodule.mem_span_pair] at hmem
  rcases hmem with ⟨a, b, hab⟩
  have ha : a ≠ 0 := by
    intro ha0
    rw [ha0, zero_smul, zero_add] at hab
    have := linearIndependent_iff'.mp hvw univ ![b, -1] (by
      simp [Fin.sum_univ_two, hab]) 1 (mem_univ 1)
    norm_num at this
  have hb : b ≠ 0 := by
    intro hb0
    rw [hb0, zero_smul, add_zero] at hab
    have := linearIndependent_iff'.mp huw univ ![a, -1] (by
      simp [Fin.sum_univ_two, hab]) 1 (mem_univ 1)
    norm_num at this
  refine ⟨a, b, -1, ha, hb, by norm_num, ?_⟩
  rw [hab, neg_one_smul, add_neg_cancel]

private lemma range_pair_eq {V : Type*} (a b : V) : Set.range ![a, b] = {a, b} := by
  ext z
  simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- **Vector/projective Dvir–Saraf–Wigderson robust Sylvester–Gallai theorem over `ℂ`**:
if `S` is a finite set of pairwise linearly independent vectors in a `ℂ`-vector space forming a
`δ`-SG configuration (`0 < δ ≤ 1`), then `dim(span S) ≤ 12 / δ`. -/
theorem dsw_robust_sg_vectors {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Finset V) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hS : IsDeltaSGVectors S δ) :
    (Module.finrank ℂ (Submodule.span ℂ (S : Set V)) : ℝ) ≤ 12 / δ := by
  classical
  have hfin : Module.Finite ℂ (Submodule.span ℂ (S : Set V)) :=
    Module.Finite.span_of_finite ℂ (Finset.finite_toSet S)
  set D := Module.finrank ℂ (Submodule.span ℂ (S : Set V)) with hD_def
  rcases Nat.lt_or_ge S.card 3 with hsmall | hlarge
  · have hD_le : D ≤ S.card := finrank_span_finset_le_card S
    have hle2 : (D : ℝ) ≤ 2 := by exact_mod_cast (show D ≤ 2 by omega)
    have h12 : (12 : ℝ) ≤ 12 / δ := by rw [le_div_iff₀ hδ0]; nlinarith
    linarith
  let lineOf : V → V → Finset V := fun u v =>
    S.filter fun w => w ∈ Submodule.span ℂ ({u, v} : Set V)
  let specLines : Finset (Finset V) :=
    (S.offDiag.image fun p => lineOf p.1 p.2).filter fun L => 3 ≤ L.card
  have hspan_pair_eq : ∀ {a b x y : V}, LinearIndependent ℂ ![a, b] → LinearIndependent ℂ ![x, y] →
      a ∈ Submodule.span ℂ ({x, y} : Set V) → b ∈ Submodule.span ℂ ({x, y} : Set V) →
      Submodule.span ℂ ({a, b} : Set V) = Submodule.span ℂ ({x, y} : Set V) := by
    intro a b x y hab hxy hax hbx
    have hle : Submodule.span ℂ ({a, b} : Set V) ≤ Submodule.span ℂ ({x, y} : Set V) := by
      rw [Submodule.span_le]; rintro z (rfl | rfl) <;> assumption
    have hdim1 : Module.finrank ℂ (Submodule.span ℂ ({a, b} : Set V)) = 2 := by
      rw [← range_pair_eq a b, finrank_span_eq_card hab, Fintype.card_fin]
    have hdim2 : Module.finrank ℂ (Submodule.span ℂ ({x, y} : Set V)) = 2 := by
      rw [← range_pair_eq x y, finrank_span_eq_card hxy, Fintype.card_fin]
    have : Module.Finite ℂ (Submodule.span ℂ ({x, y} : Set V)) :=
      Module.Finite.span_of_finite ℂ (Set.toFinite _)
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim1, hdim2])
  have hline_unique : ∀ L₁ ∈ specLines, ∀ L₂ ∈ specLines, ∀ a ∈ L₁, ∀ b ∈ L₁,
      a ∈ L₂ → b ∈ L₂ → a ≠ b → L₁ = L₂ := by
    intro L₁ hL₁ L₂ hL₂ a ha₁ b hb₁ ha₂ hb₂ hab
    rcases mem_image.mp (mem_filter.mp hL₁).1 with ⟨⟨u₁, v₁⟩, hp₁, rfl⟩
    rcases mem_image.mp (mem_filter.mp hL₂).1 with ⟨⟨u₂, v₂⟩, hp₂, rfl⟩
    rcases mem_offDiag.mp hp₁ with ⟨hu₁, hv₁, huv₁⟩
    rcases mem_offDiag.mp hp₂ with ⟨hu₂, hv₂, huv₂⟩
    have haS : a ∈ S := (mem_filter.mp ha₁).1
    have hbS : b ∈ S := (mem_filter.mp hb₁).1
    have h1 := hspan_pair_eq (hS.1.2 a haS b hbS hab) (hS.1.2 u₁ hu₁ v₁ hv₁ huv₁)
      (mem_filter.mp ha₁).2 (mem_filter.mp hb₁).2
    have h2 := hspan_pair_eq (hS.1.2 a haS b hbS hab) (hS.1.2 u₂ hu₂ v₂ hv₂ huv₂)
      (mem_filter.mp ha₂).2 (mem_filter.mp hb₂).2
    ext w
    simp only [lineOf, mem_filter, ← h1, h2]
  have htriples : ∀ L ∈ specLines,
      ∃ T : Finset (Finset V),
        (∀ t ∈ T, t ⊆ L ∧ t.card = 3) ∧
        (∀ a ∈ L, (L.card : ℝ) - 1 ≤ 2 * ((T.filter fun t => a ∈ t).card : ℝ)) ∧
        (∀ a b, a ≠ b → (T.filter fun t => a ∈ t ∧ b ∈ t).card ≤ 2) :=
    fun L hL => exists_line_triples L (mem_filter.mp hL).2
  choose Tof hTof_sub hTof_deg hTof_pair using htriples
  let AllT : Finset (Finset V) := specLines.attach.biUnion fun L => Tof L.1 L.2
  have hTof_disj : ∀ L₁ L₂ : {L // L ∈ specLines}, L₁ ≠ L₂ →
      Disjoint (Tof L₁.1 L₁.2) (Tof L₂.1 L₂.2) := by
    intro L₁ L₂ hne
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    have ht3 := (hTof_sub L₁.1 L₁.2 t ht1).2
    obtain ⟨a, b, c, hab, _, _, rfl⟩ := Finset.card_eq_three.mp ht3
    have h1 := (hTof_sub L₁.1 L₁.2 _ ht1).1
    have h2 := (hTof_sub L₂.1 L₂.2 _ ht2).1
    exact hne (Subtype.ext (hline_unique L₁.1 L₁.2 L₂.1 L₂.2
      a (h1 (mem_insert_self _ _)) b (h1 (mem_insert_of_mem (mem_insert_self _ _)))
      (h2 (mem_insert_self _ _)) (h2 (mem_insert_of_mem (mem_insert_self _ _))) hab))
  have hall_dep : ∀ t ∈ AllT, ∃ row : S → ℂ,
      (∀ v : S, row v ≠ 0 ↔ v.1 ∈ t) ∧ ∑ v : S, row v • v.1 = 0 := by
    intro t ht
    rcases mem_biUnion.mp ht with ⟨L, _, htL⟩
    obtain ⟨htsub, ht3⟩ := hTof_sub L.1 L.2 t htL
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht3
    rcases mem_image.mp (mem_filter.mp L.2).1 with ⟨⟨u₀, v₀⟩, hp₀, hLeq⟩
    rcases mem_offDiag.mp hp₀ with ⟨hu₀, hv₀, huv₀⟩
    have haL : a ∈ L.1 := htsub (mem_insert_self _ _)
    have hbL : b ∈ L.1 := htsub (mem_insert_of_mem (mem_insert_self _ _))
    have hcL : c ∈ L.1 := htsub (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    rw [← hLeq] at haL hbL hcL
    have haS : a ∈ S := (mem_filter.mp haL).1
    have hbS : b ∈ S := (mem_filter.mp hbL).1
    have hcS : c ∈ S := (mem_filter.mp hcL).1
    have hspan_ab := hspan_pair_eq (hS.1.2 a haS b hbS hab) (hS.1.2 u₀ hu₀ v₀ hv₀ huv₀)
      (mem_filter.mp haL).2 (mem_filter.mp hbL).2
    have hc_mem : c ∈ Submodule.span ℂ ({a, b} : Set V) := hspan_ab ▸ (mem_filter.mp hcL).2
    obtain ⟨α, β, γ, hα, hβ, hγ, hlin⟩ :=
      exists_triple_dep_coeffs (hS.1.2 a haS c hcS hac) (hS.1.2 b hbS c hcS hbc) hc_mem
    refine ⟨fun v => if v.1 = a then α else if v.1 = b then β else if v.1 = c then γ else 0,
      ?_, ?_⟩
    · intro v
      simp only [mem_insert, mem_singleton]
      split_ifs with h1 h2 h3
      · simp [hα, h1]
      · simp [hβ, h2]
      · simp [hγ, h3]
      · simp [h1, h2, h3]
    · have hsum : ∑ v : S,
          (if v.1 = a then α else if v.1 = b then β else if v.1 = c then γ else 0) • v.1 =
          α • a + β • b + γ • c := by
        let fa : S := ⟨a, haS⟩
        let fb : S := ⟨b, hbS⟩
        let fc : S := ⟨c, hcS⟩
        rw [← Finset.sum_subset (subset_univ ({fa, fb, fc} : Finset S))]
        · rw [sum_insert (by simp [fa, fb, fc, hab, hac]),
            sum_insert (by simp [fb, fc, hbc]), sum_singleton]
          simp [fa, fb, fc, hab.symm, hac.symm, hbc.symm, add_assoc]
        · intro v _ hv
          simp only [mem_insert, mem_singleton, not_or] at hv
          have hva : v.1 ≠ a := fun h => hv.1 (Subtype.ext h)
          have hvb : v.1 ≠ b := fun h => hv.2.1 (Subtype.ext h)
          have hvc : v.1 ≠ c := fun h => hv.2.2 (Subtype.ext h)
          simp [hva, hvb, hvc]
      rw [hsum, hlin]
  choose rowOf hrow_supp hrow_zero using hall_dep
  let A : Matrix AllT S ℂ := fun t v => rowOf t.1 t.2 v
  let k : ℕ := ⌈δ * ((S.card : ℝ) - 1) / 2⌉₊
  have hk_ge1 : 1 ≤ k := by
    have h3 : (3 : ℝ) ≤ S.card := by exact_mod_cast hlarge
    have hsub_pos : (0 : ℝ) < (S.card : ℝ) - 1 := by linarith
    exact Nat.ceil_pos.mpr (by positivity)
  have hcol_ge : ∀ v : S, k ≤ (univ.filter fun t : AllT => A t v ≠ 0).card := by
    intro v
    let Nv : Finset V := (S.erase v.1).filter fun w =>
      ∃ z ∈ (S.erase v.1).erase w, z ∈ Submodule.span ℂ ({v.1, w} : Set V)
    have hNv_set : (Nv : Set V) = {w : V | w ∈ S ∧ w ≠ v.1 ∧ ∃ z ∈ S, z ≠ v.1 ∧ z ≠ w ∧
        z ∈ Submodule.span ℂ ({v.1, w} : Set V)} := by
      ext w
      simp only [Nv, Finset.mem_coe, mem_filter, mem_erase, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hwv, hwS⟩, z, ⟨hzw, hzv, hzS⟩, hzspan⟩
        exact ⟨hwS, hwv, z, hzS, hzv, hzw, hzspan⟩
      · rintro ⟨hwS, hwv, z, hzS, hzv, hzw, hzspan⟩
        exact ⟨⟨hwv, hwS⟩, z, ⟨hzw, hzv, hzS⟩, hzspan⟩
    have hNv_card : δ * ((S.card : ℝ) - 1) ≤ Nv.card := by
      have h1 := hS.2 v.1 v.2
      rwa [← hNv_set, Set.ncard_coe_finset] at h1
    let Lv : Finset {L // L ∈ specLines} := specLines.attach.filter fun L => v.1 ∈ L.1
    have hNv_sub : Nv ⊆ Lv.biUnion fun L => L.1.erase v.1 := by
      intro w hw
      rcases mem_filter.mp hw with ⟨hwS, z, hz, hzspan⟩
      have hvw : v.1 ≠ w := (ne_of_mem_erase hwS).symm
      have hLmem : lineOf v.1 w ∈ specLines := by
        refine mem_filter.mpr ⟨mem_image.mpr ⟨(v.1, w),
          mem_offDiag.mpr ⟨v.2, mem_of_mem_erase hwS, hvw⟩, rfl⟩, ?_⟩
        have hsub3 : ({v.1, w, z} : Finset V) ⊆ lineOf v.1 w := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨v.2, Submodule.subset_span (Set.mem_insert _ _)⟩
          · exact mem_filter.mpr ⟨mem_of_mem_erase hwS,
              Submodule.subset_span (Set.mem_insert_of_mem _ rfl)⟩
          · exact mem_filter.mpr ⟨mem_of_mem_erase (mem_of_mem_erase hz), hzspan⟩
        have h3 : ({v.1, w, z} : Finset V).card = 3 := by
          have hzw : z ≠ w := (mem_erase.mp hz).1
          have hzv : z ≠ v.1 := (mem_erase.mp (mem_erase.mp hz).2).1
          rw [card_insert_of_notMem (by simp [hvw, hzv.symm]),
            card_insert_of_notMem (by simp [hzw.symm]), card_singleton]
        exact h3 ▸ card_le_card hsub3
      refine mem_biUnion.mpr ⟨⟨lineOf v.1 w, hLmem⟩,
        mem_filter.mpr ⟨mem_attach _ _, mem_filter.mpr ⟨v.2,
          Submodule.subset_span (Set.mem_insert _ _)⟩⟩,
        mem_erase.mpr ⟨hvw.symm, mem_filter.mpr ⟨mem_of_mem_erase hwS,
          Submodule.subset_span (Set.mem_insert_of_mem _ rfl)⟩⟩⟩
    have hNv_le : (Nv.card : ℝ) ≤ ∑ L ∈ Lv, ((L.1.card : ℝ) - 1) := by
      have h1 : Nv.card ≤ ∑ L ∈ Lv, (L.1.erase v.1).card :=
        (card_le_card hNv_sub).trans Finset.card_biUnion_le
      have h2 : ∑ L ∈ Lv, (L.1.erase v.1).card = ∑ L ∈ Lv, (L.1.card - 1) :=
        sum_congr rfl fun L hL => Finset.card_erase_of_mem (mem_filter.mp hL).2
      have h3 : ((∑ L ∈ Lv, (L.1.card - 1) : ℕ) : ℝ) = ∑ L ∈ Lv, ((L.1.card : ℝ) - 1) := by
        rw [Nat.cast_sum]
        refine sum_congr rfl fun L _ => ?_
        have h3L : 1 ≤ L.1.card := by have := (mem_filter.mp L.2).2; omega
        rw [Nat.cast_sub h3L, Nat.cast_one]
      rw [← h3]; exact_mod_cast (h2 ▸ h1)
    have hdeg_sum : ∑ L ∈ Lv, ((L.1.card : ℝ) - 1) ≤
        2 * (((univ.filter fun t : AllT => A t v ≠ 0).card : ℝ)) := by
      have hbi : (AllT.filter fun t => v.1 ∈ t).card =
          ∑ L ∈ specLines.attach, ((Tof L.1 L.2).filter fun t => v.1 ∈ t).card := by
        rw [Finset.filter_biUnion, Finset.card_biUnion]
        intro L₁ _ L₂ _ hne
        exact (hTof_disj L₁ L₂ hne).mono (filter_subset _ _) (filter_subset _ _)
      have hcol_eq : (univ.filter fun t : AllT => A t v ≠ 0).card =
          (AllT.filter fun t => v.1 ∈ t).card := by
        let g : {t // t ∈ AllT.filter fun t => v.1 ∈ t} → AllT :=
          fun t => ⟨t.1, (mem_filter.mp t.2).1⟩
        have hg_inj : Function.Injective g :=
          fun _ _ h => Subtype.ext (congrArg (Subtype.val : AllT → Finset V) h)
        have hset : univ.filter (fun t : AllT => A t v ≠ 0) =
            (AllT.filter fun t => v.1 ∈ t).attach.image g := by
          ext ⟨t, ht⟩
          simp only [A, g, mem_filter, mem_univ, true_and, hrow_supp t ht v, mem_image, mem_attach,
            Subtype.mk.injEq, Subtype.exists, exists_prop, exists_eq_right]
          exact ⟨fun h => ⟨ht, h⟩, fun h => h.2⟩
        rw [hset, card_image_of_injective _ hg_inj, card_attach]
      rw [hcol_eq, hbi, Nat.cast_sum, mul_sum]
      calc ∑ L ∈ Lv, ((L.1.card : ℝ) - 1)
          ≤ ∑ L ∈ Lv, 2 * (((Tof L.1 L.2).filter fun t => v.1 ∈ t).card : ℝ) :=
            sum_le_sum fun L hL => hTof_deg L.1 L.2 v.1 (mem_filter.mp hL).2
        _ ≤ ∑ L ∈ specLines.attach, 2 * (((Tof L.1 L.2).filter fun t => v.1 ∈ t).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    exact Nat.ceil_le.mpr (by linarith)
  have hA_design : IsDesignMatrix A 3 k 2 :=
    { row_card_le := fun t => by
        have hcard_eq : (univ.filter fun v : S => A t v ≠ 0).card = t.1.card := by
          have hsub : t.1 ⊆ S := by
            rcases mem_biUnion.mp t.2 with ⟨L, _, htL⟩
            rcases mem_image.mp (mem_filter.mp L.2).1 with ⟨⟨u₀, v₀⟩, _, hLeq⟩
            intro x hx
            have hxL : x ∈ L.1 := (hTof_sub L.1 L.2 t.1 htL).1 hx
            rw [← hLeq] at hxL
            exact (mem_filter.mp hxL).1
          have heq : (univ.filter fun v : S => A t v ≠ 0).image Subtype.val = t.1 := by
            ext x
            simp only [A, mem_image, mem_filter, mem_univ, true_and, hrow_supp t.1 t.2,
              Subtype.exists, exists_and_right, exists_eq_right]
            exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨hsub hx, hx⟩⟩
          rw [← heq, card_image_of_injective _ Subtype.val_injective]
        rw [hcard_eq]
        rcases mem_biUnion.mp t.2 with ⟨L, _, htL⟩
        exact (hTof_sub L.1 L.2 t.1 htL).2.le
      col_card_ge := hcol_ge
      col_inter_le := fun v₁ v₂ hne => by
        have hne' : v₁.1 ≠ v₂.1 := fun h => hne (Subtype.ext h)
        have heq : (univ.filter fun t : AllT => A t v₁ ≠ 0 ∧ A t v₂ ≠ 0).card =
            (AllT.filter fun t => v₁.1 ∈ t ∧ v₂.1 ∈ t).card := by
          let g : {t // t ∈ AllT.filter fun t => v₁.1 ∈ t ∧ v₂.1 ∈ t} → AllT :=
            fun t => ⟨t.1, (mem_filter.mp t.2).1⟩
          have hg_inj : Function.Injective g :=
            fun _ _ h => Subtype.ext (congrArg (Subtype.val : AllT → Finset V) h)
          have hset : univ.filter (fun t : AllT => A t v₁ ≠ 0 ∧ A t v₂ ≠ 0) =
              (AllT.filter fun t => v₁.1 ∈ t ∧ v₂.1 ∈ t).attach.image g := by
            ext ⟨t, ht⟩
            simp only [A, g, mem_filter, mem_univ, true_and, hrow_supp t ht, mem_image, mem_attach,
              Subtype.mk.injEq, Subtype.exists, exists_prop, exists_eq_right]
            exact ⟨fun h => ⟨ht, h⟩, fun h => h.2⟩
          rw [hset, card_image_of_injective _ hg_inj, card_attach]
        rw [heq]
        by_cases hL : ∃ L : {L // L ∈ specLines}, v₁.1 ∈ L.1 ∧ v₂.1 ∈ L.1
        · obtain ⟨L, hv₁L, hv₂L⟩ := hL
          have hsub : AllT.filter (fun t => v₁.1 ∈ t ∧ v₂.1 ∈ t) ⊆
              (Tof L.1 L.2).filter (fun t => v₁.1 ∈ t ∧ v₂.1 ∈ t) := by
            intro t ht
            rcases mem_filter.mp ht with ⟨htAll, h1, h2⟩
            rcases mem_biUnion.mp htAll with ⟨L', _, htL'⟩
            have hsub' := (hTof_sub L'.1 L'.2 t htL').1
            have hLL' : L'.1 = L.1 := hline_unique L'.1 L'.2 L.1 L.2 v₁.1 (hsub' h1) v₂.1
              (hsub' h2) hv₁L hv₂L hne'
            have hL_eq : L' = L := Subtype.ext hLL'
            exact mem_filter.mpr ⟨hL_eq ▸ htL', h1, h2⟩
          exact (card_le_card hsub).trans (hTof_pair L.1 L.2 v₁.1 v₂.1 hne')
        · have hemp : AllT.filter (fun t => v₁.1 ∈ t ∧ v₂.1 ∈ t) = ∅ := by
            ext t
            simp only [mem_filter, notMem_empty, iff_false, not_and]
            intro htAll h1 h2
            rcases mem_biUnion.mp htAll with ⟨L', _, htL'⟩
            have hsub' := (hTof_sub L'.1 L'.2 t htL').1
            exact hL ⟨L', hsub' h1, hsub' h2⟩
          simp [hemp] }
  have hD_le_ker : D ≤ Module.finrank ℂ (LinearMap.ker A.mulVecLin) := by
    let W := Submodule.span ℂ (S : Set V)
    let ψ : Module.Dual ℂ W →ₗ[ℂ] LinearMap.ker A.mulVecLin :=
      { toFun := fun f => ⟨fun v => f ⟨v.1, Submodule.subset_span v.2⟩, by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
          ext t
          simp only [mulVec, dotProduct, A, Pi.zero_apply]
          have hlin : ∑ v : S, rowOf t.1 t.2 v • (⟨v.1, Submodule.subset_span v.2⟩ : W) = 0 :=
            Subtype.ext (by simpa [Submodule.coe_sum] using hrow_zero t.1 t.2)
          have := congrArg f hlin
          rw [map_sum, map_zero] at this
          simpa only [map_smul, smul_eq_mul] using this⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hψ_inj : Function.Injective ψ := by
      rw [injective_iff_map_eq_zero]
      intro f hf
      ext ⟨x, hx⟩
      refine Submodule.span_induction (p := fun y hy => f ⟨y, hy⟩ = 0)
        (fun y hy => congrFun (congrArg Subtype.val hf) ⟨y, hy⟩)
        (map_zero f)
        (fun y z hy hz hy0 hz0 => by
          change f (⟨y, hy⟩ + ⟨z, hz⟩) = 0; rw [map_add, hy0, hz0, add_zero])
        (fun c y hy hy0 => by
          change f (c • ⟨y, hy⟩) = 0; rw [map_smul, hy0, smul_zero]) hx
    have hdual : Module.finrank ℂ (Module.Dual ℂ W) = D := Subspace.dual_finrank_eq
    rw [← hdual]
    exact LinearMap.finrank_le_finrank_of_injective hψ_inj
  have hbound := designMatrix_nullity_le A hA_design (by norm_num) hk_ge1 (by norm_num)
  rw [Fintype.card_coe] at hbound
  have hk_ge : δ * ((S.card : ℝ) - 1) / 2 ≤ (k : ℝ) := Nat.le_ceil _
  have hα_ge : 1 + δ * ((S.card : ℝ) - 1) / 12 ≤
      1 + 2 * (k : ℝ) / ((3 : ℝ) * ((3 : ℝ) - 1) * (2 : ℝ)) := by
    have : (2 : ℝ) * (δ * ((S.card : ℝ) - 1) / 2) / ((3 : ℝ) * ((3 : ℝ) - 1) * (2 : ℝ)) ≤
        2 * (k : ℝ) / ((3 : ℝ) * ((3 : ℝ) - 1) * (2 : ℝ)) := by gcongr
    linarith
  have hD_bound : (D : ℝ) * (1 + δ * ((S.card : ℝ) - 1) / 12) ≤ S.card := by
    have h3 : (3 : ℝ) ≤ S.card := by exact_mod_cast hlarge
    have hsub_nn : (0 : ℝ) ≤ (S.card : ℝ) - 1 := by linarith
    have hpos : 0 ≤ 1 + δ * ((S.card : ℝ) - 1) / 12 := by positivity
    calc (D : ℝ) * (1 + δ * ((S.card : ℝ) - 1) / 12)
        ≤ (Module.finrank ℂ (LinearMap.ker A.mulVecLin) : ℝ) *
            (1 + δ * ((S.card : ℝ) - 1) / 12) := by gcongr
      _ ≤ (Module.finrank ℂ (LinearMap.ker A.mulVecLin) : ℝ) *
            (1 + 2 * (k : ℝ) / ((3 : ℝ) * ((3 : ℝ) - 1) * (2 : ℝ))) := by gcongr
      _ ≤ S.card := by simpa using hbound
  rw [le_div_iff₀ hδ0]
  have hcard_pos : (0 : ℝ) < S.card := by
    have : (3 : ℝ) ≤ S.card := by exact_mod_cast hlarge
    linarith
  nlinarith [hD_bound, hδ0, hδ1]

/-- **Dvir–Saraf–Wigderson robust Sylvester–Gallai theorem over `ℂ`** (`thm:DSW`, Theorem 1.9 of
[DSW12]): if `S ⊂ ℂⁿ` is a `δ`-SG configuration (`0 < δ ≤ 1`), then
`dim(span S) ≤ 12 / δ + 1`. -/
theorem dsw_robust_sg {n : ℕ} (S : Finset (Fin n → ℂ)) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hS : IsDeltaSGConfig S δ) :
    (Module.finrank ℂ (Submodule.span ℂ (S : Set (Fin n → ℂ))) : ℝ) ≤ 12 / δ + 1 := by
  classical
  let lift : (Fin n → ℂ) → (Fin n → ℂ) × ℂ := fun v => (v, 1)
  have hlift_inj : Function.Injective lift := fun a b h => (Prod.mk.inj h).1
  let S' : Finset ((Fin n → ℂ) × ℂ) := S.image lift
  have hS'_card : S'.card = S.card := card_image_of_injective S hlift_inj
  have hS'_pw : PairwiseLinIndep S' := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases mem_image.mp hx with ⟨v, _, rfl⟩
      intro h0
      exact one_ne_zero (congrArg Prod.snd h0)
    · intro x hx y hy hxy
      rcases mem_image.mp hx with ⟨u, _, rfl⟩
      rcases mem_image.mp hy with ⟨v, _, rfl⟩
      have huv : u ≠ v := fun h => hxy (congrArg lift h)
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h1 : c 0 • u + c 1 • v = 0 := by
        simpa [Fin.sum_univ_two, lift] using congrArg Prod.fst hc
      have h2 : c 0 + c 1 = 0 := by
        simpa [Fin.sum_univ_two, lift] using congrArg Prod.snd hc
      have hc1 : c 1 = -c 0 := eq_neg_of_add_eq_zero_right h2
      rw [hc1, neg_smul, ← sub_eq_add_neg, ← smul_sub] at h1
      have hc0 : c 0 = 0 := (smul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr huv)
      intro i
      fin_cases i
      · exact hc0
      · simp [hc1, hc0]
  have hS'_sg : IsDeltaSGVectors S' δ := by
    refine ⟨hS'_pw, fun x hx => ?_⟩
    rcases mem_image.mp hx with ⟨u, hu, rfl⟩
    rw [hS'_card]
    refine (hS u hu).trans ?_
    let A : Finset (Fin n → ℂ) := (S.erase u).filter fun v =>
      ∃ w ∈ (S.erase u).erase v, w ∈ affineSpan ℂ ({u, v} : Set (Fin n → ℂ))
    let B : Finset ((Fin n → ℂ) × ℂ) := (S'.erase (lift u)).filter fun y =>
      ∃ z ∈ (S'.erase (lift u)).erase y,
        z ∈ Submodule.span ℂ ({lift u, y} : Set ((Fin n → ℂ) × ℂ))
    have hA_eq : (A : Set (Fin n → ℂ)) = {v : Fin n → ℂ | v ∈ S ∧ v ≠ u ∧
        ∃ w ∈ S, w ≠ u ∧ w ≠ v ∧ w ∈ affineSpan ℂ ({u, v} : Set (Fin n → ℂ))} := by
      ext v; simp only [A, Finset.mem_coe, mem_filter, mem_erase, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hvu, hvS⟩, w, ⟨hwv, hwu, hwS⟩, hwaff⟩
        exact ⟨hvS, hvu, w, hwS, hwu, hwv, hwaff⟩
      · rintro ⟨hvS, hvu, w, hwS, hwu, hwv, hwaff⟩
        exact ⟨⟨hvu, hvS⟩, w, ⟨hwv, hwu, hwS⟩, hwaff⟩
    have hB_eq : (B : Set ((Fin n → ℂ) × ℂ)) = {y | y ∈ S' ∧ y ≠ lift u ∧
        ∃ z ∈ S', z ≠ lift u ∧ z ≠ y ∧
          z ∈ Submodule.span ℂ ({lift u, y} : Set ((Fin n → ℂ) × ℂ))} := by
      ext y; simp only [B, Finset.mem_coe, mem_filter, mem_erase, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hyu, hyS⟩, z, ⟨hzy, hzu, hzS⟩, hzspan⟩
        exact ⟨hyS, hyu, z, hzS, hzu, hzy, hzspan⟩
      · rintro ⟨hyS, hyu, z, hzS, hzu, hzy, hzspan⟩
        exact ⟨⟨hyu, hyS⟩, z, ⟨hzy, hzu, hzS⟩, hzspan⟩
    rw [← hA_eq, ← hB_eq, Set.ncard_coe_finset, Set.ncard_coe_finset]
    have himg : A.image lift ⊆ B := by
      intro y hy
      rcases mem_image.mp hy with ⟨v, hv, rfl⟩
      rcases mem_filter.mp hv with ⟨hvu, w, hw, hwaff⟩
      have hvS : v ∈ S := mem_of_mem_erase hvu
      have hvu_ne : v ≠ u := ne_of_mem_erase hvu
      have hwv_ne : w ≠ v := ne_of_mem_erase hw
      have hwu_ne : w ≠ u := ne_of_mem_erase (mem_of_mem_erase hw)
      have hwS : w ∈ S := mem_of_mem_erase (mem_of_mem_erase hw)
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => hvu_ne (hlift_inj h),
        mem_image_of_mem lift hvS⟩, lift w, mem_erase.mpr ⟨fun h => hwv_ne (hlift_inj h),
          mem_erase.mpr ⟨fun h => hwu_ne (hlift_inj h), mem_image_of_mem lift hwS⟩⟩, ?_⟩
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hwaff
      rcases hwaff with ⟨t, rfl⟩
      rw [Submodule.mem_span_pair]
      refine ⟨1 - t, t, ?_⟩
      ext
      · simp [lift, AffineMap.lineMap_apply_module, add_comm]
      · simp [lift]
    exact_mod_cast (card_image_of_injective A hlift_inj).symm.le.trans (card_le_card himg)
  have hbound := dsw_robust_sg_vectors S' hδ0 hδ1 hS'_sg
  have hproj : Submodule.span ℂ (S : Set (Fin n → ℂ)) =
      (Submodule.span ℂ (S' : Set ((Fin n → ℂ) × ℂ))).map (LinearMap.fst ℂ (Fin n → ℂ) ℂ) := by
    rw [Submodule.map_span]
    congr 1; ext x; simp [S', lift]
  have hle : Module.finrank ℂ (Submodule.span ℂ (S : Set (Fin n → ℂ))) ≤
      Module.finrank ℂ (Submodule.span ℂ (S' : Set ((Fin n → ℂ) × ℂ))) := by
    rw [hproj]
    have : Module.Finite ℂ (Submodule.span ℂ (S' : Set ((Fin n → ℂ) × ℂ))) :=
      Module.Finite.span_of_finite ℂ (Finset.finite_toSet S')
    exact Submodule.finrank_map_le _ _
  have hleR : (Module.finrank ℂ (Submodule.span ℂ (S : Set (Fin n → ℂ))) : ℝ) ≤
      (Module.finrank ℂ (Submodule.span ℂ (S' : Set ((Fin n → ℂ) × ℂ))) : ℝ) := by
    exact_mod_cast hle
  linarith

end Papers.arxiv_2202_04932

end
