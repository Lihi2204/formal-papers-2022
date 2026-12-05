module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Ehud Friedgut, Gil Kalai, Guy
   Kindler, "The Success Probability in Levine’s Hat Problem, and Independent Sets in Graphs",
   arXiv:2208.06858, https://arxiv.org/abs/2208.06858, DOI: https://doi.org/10.1137/22m1515975.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import Mathlib.Basic.Sign.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat

/-!
# Combinatorial Proof of Kneser's Chromatic Lower Bound via Octahedral Tucker's Lemma

Self-contained, purely combinatorial formalization of Lovász's chromatic lower bound for finite
Kneser graphs (`χ(KG(n, k)) ≥ n - 2k + 2` for `1 ≤ k` and `2k ≤ n`) via Matoušek's reduction to
the discrete Octahedral Tucker's Lemma, proved by the Prescott–Su / Freund–Todd parity-counting
argument over alternating chains in the signed cube.

All results use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2208_06858.not_colorable_kneserGraph_fin`: `KG(Fin n, k)` is not
  `(n - 2 * k + 1)`-colorable for `1 ≤ k` and `2 * k ≤ n`.
- `Papers.arxiv_2208_06858.le_chromaticNumber_kneserGraph_fin`:
  `n - 2 * k + 2 ≤ (SimpleGraph.kneserGraph (Fin n) k).chromaticNumber`.
-/

namespace Papers.arxiv_2208_06858

/-! ### 1. Alternating-Subset Parity Lemma on an Arbitrary Finite Set -/

section AltParity

private def IsPosAlt {V : Type*} (l : V → ℤ) (T : Finset V) : Prop :=
  (∀ x ∈ T, ∀ y ∈ T, x ≠ y → (l x).natAbs ≠ (l y).natAbs) ∧
    ∀ x ∈ T, 0 < l x ↔ (T.filter fun y ↦ (l y).natAbs < (l x).natAbs).card % 2 = 0

private def IsNegAlt {V : Type*} (l : V → ℤ) (T : Finset V) : Prop :=
  (∀ x ∈ T, ∀ y ∈ T, x ≠ y → (l x).natAbs ≠ (l y).natAbs) ∧
    ∀ x ∈ T, 0 < l x ↔ (T.filter fun y ↦ (l y).natAbs < (l x).natAbs).card % 2 = 1

private instance instDecidableIsPosAlt {V : Type*} [DecidableEq V] (l : V → ℤ) (T : Finset V) :
    Decidable (IsPosAlt l T) :=
  inferInstanceAs (Decidable
    ((∀ x ∈ T, ∀ y ∈ T, x ≠ y → (l x).natAbs ≠ (l y).natAbs) ∧
      ∀ x ∈ T, 0 < l x ↔ (T.filter fun y ↦ (l y).natAbs < (l x).natAbs).card % 2 = 0))

private instance instDecidableIsNegAlt {V : Type*} [DecidableEq V] (l : V → ℤ) (T : Finset V) :
    Decidable (IsNegAlt l T) :=
  inferInstanceAs (Decidable
    ((∀ x ∈ T, ∀ y ∈ T, x ≠ y → (l x).natAbs ≠ (l y).natAbs) ∧
      ∀ x ∈ T, 0 < l x ↔ (T.filter fun y ↦ (l y).natAbs < (l x).natAbs).card % 2 = 1))

private lemma isPosAlt_empty {V : Type*} (l : V → ℤ) : IsPosAlt l ∅ :=
  ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), fun _ h ↦ absurd h (Finset.notMem_empty _)⟩

private lemma not_isPosAlt_and_isNegAlt {V : Type*} {l : V → ℤ} {T : Finset V}
    (hT : T.Nonempty) : ¬ (IsPosAlt l T ∧ IsNegAlt l T) := by
  rintro ⟨⟨_, hp⟩, ⟨_, hn⟩⟩
  obtain ⟨x, hx⟩ := hT
  have hiff := (hp x hx).symm.trans (hn x hx)
  omega

private lemma isPosAlt_neg {V : Type*} {l : V → ℤ} {T : Finset V}
    (hl0 : ∀ x ∈ T, l x ≠ 0) : IsPosAlt (fun x ↦ -l x) T ↔ IsNegAlt l T := by
  refine and_congr (by simp [Int.natAbs_neg]) (forall₂_congr fun x hx ↦ ?_)
  have hne : l x ≠ 0 := hl0 x hx
  have hc : (T.filter fun y ↦ (-l y).natAbs < (-l x).natAbs).card =
      (T.filter fun y ↦ (l y).natAbs < (l x).natAbs).card := by simp only [Int.natAbs_neg]
  rw [hc]
  rcases Nat.mod_two_eq_zero_or_one (T.filter fun y ↦ (l y).natAbs < (l x).natAbs).card with
    hm | hm <;> by_cases hl : 0 < l x <;> simp [hm, hl] <;> omega

private lemma isPosAlt_image_of_injective {V W : Type*} [DecidableEq W] {l : W → ℤ}
    {T : Finset V} {f : V → W} (hf : Function.Injective f) :
    IsPosAlt l (T.image f) ↔ IsPosAlt (fun x ↦ l (f x)) T := by
  have hflt : ∀ x ∈ T, (T.image f).filter (fun y ↦ (l y).natAbs < (l (f x)).natAbs) =
      (T.filter fun y ↦ (l (f y)).natAbs < (l (f x)).natAbs).image f := fun x _ ↦ by
    ext y; simp only [Finset.mem_filter, Finset.mem_image]
    exact ⟨fun ⟨⟨z, hz, hy⟩, h⟩ ↦ ⟨z, ⟨hz, hy ▸ h⟩, hy⟩,
      fun ⟨z, ⟨hz, h⟩, hy⟩ ↦ ⟨⟨z, hz, hy⟩, hy ▸ h⟩⟩
  constructor
  · rintro ⟨hinj, halt⟩
    refine ⟨fun x hx y hy hxy ↦ hinj (f x) (Finset.mem_image_of_mem f hx)
      (f y) (Finset.mem_image_of_mem f hy) (fun h ↦ hxy (hf h)), fun x hx ↦ ?_⟩
    have hc := congrArg Finset.card (hflt x hx)
    rw [Finset.card_image_of_injective _ hf] at hc
    simpa [hc] using halt (f x) (Finset.mem_image_of_mem f hx)
  · rintro ⟨hinj, halt⟩
    refine ⟨fun x hx y hy hxy ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      exact hinj a ha b hb (fun h ↦ hxy (congrArg f h))
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      have hc := congrArg Finset.card (hflt a ha)
      rw [Finset.card_image_of_injective _ hf] at hc
      simpa [hc] using halt a ha

private def evenBool (n : ℕ) : Bool := decide (n % 2 = 0)

private lemma decide_eq_evenBool_iff (p : Prop) [Decidable p] (n : ℕ) :
    decide p = evenBool n ↔ (p ↔ n % 2 = 0) := by
  simp only [evenBool]; cases h : decide p <;> simp_all

private lemma decide_eq_not_evenBool_iff (p : Prop) [Decidable p] (n : ℕ) :
    decide p = !evenBool n ↔ (p ↔ n % 2 = 1) := by
  simp only [evenBool]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> cases hp : decide p <;> simp_all

private def GoodBool {d : ℕ} (s : Fin d → Bool) (i : Fin d) : Prop :=
  (∀ j : Fin d, j < i → s j = evenBool j.1) ∧ (∀ j : Fin d, i < j → s j = !evenBool j.1)

private instance instDecidableGoodBool {d : ℕ} (s : Fin d → Bool) (i : Fin d) :
    Decidable (GoodBool s i) :=
  inferInstanceAs (Decidable
    ((∀ j : Fin d, j < i → s j = evenBool j.1) ∧ (∀ j : Fin d, i < j → s j = !evenBool j.1)))

private lemma card_goodBool_zmod {d : ℕ} (hd : 0 < d) (s : Fin d → Bool) :
    (((Finset.univ.filter fun i ↦ GoodBool s i).card : ℕ) : ZMod 2) =
      if (∀ j, s j = evenBool j.1) ∨ (∀ j, s j = !evenBool j.1) then 1 else 0 := by
  let A : Finset (Fin d) := Finset.univ.filter fun i ↦ GoodBool s i
  have hstep : ∀ i₁ ∈ A, ∀ i₂ ∈ A, i₁ < i₂ → i₂.1 = i₁.1 + 1 := by
    intro i₁ hi₁ i₂ hi₂ hlt
    rw [Finset.mem_filter] at hi₁ hi₂
    by_contra hne
    let k : Fin d := ⟨i₁.1 + 1, lt_of_lt_of_le (by omega) i₂.isLt⟩
    have h1 := hi₁.2.2 k (Fin.mk_lt_mk.mpr (by omega))
    have h2 := hi₂.2.1 k (Fin.mk_lt_mk.mpr (by omega))
    rw [h1] at h2; cases evenBool k.1 <;> simp at h2
  have hle2 : A.card ≤ 2 := by
    by_cases hne : A.Nonempty
    · let a := A.min' hne
      let b := A.max' hne
      have hsub : A ⊆ {a, b} := fun x hx ↦ by
        rcases eq_or_lt_of_le (Finset.min'_le A x hx) with hax | hlt
        · exact Finset.mem_insert.mpr (Or.inl hax.symm)
        · have hab := hstep a (Finset.min'_mem A hne) b (Finset.max'_mem A hne)
            (lt_of_lt_of_le hlt (Finset.le_max' A x hx))
          have hxb : x.1 ≤ b.1 := Finset.le_max' A x hx
          have hax' : a.1 < x.1 := hlt
          exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext (by omega)))
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
  split_ifs with hP
  · rcases hP with hpos | hneg
    · let last : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩
      have hlast : last.1 = d - 1 := rfl
      have hA : A = {last} := by
        ext i; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun ⟨_, hi⟩ ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ ⟨fun j _ ↦ hpos j,
          fun j hj ↦ absurd (Fin.mk_lt_mk.mp hj) (by have := j.isLt; omega)⟩⟩
        have hv := Fin.val_ne_of_ne hne
        have hi_lt := i.isLt
        have h1 := hi last (Fin.mk_lt_mk.mpr (by omega))
        rw [hpos last] at h1; cases evenBool last.1 <;> simp at h1
      change (A.card : ZMod 2) = 1; rw [hA, Finset.card_singleton]; rfl
    · let first : Fin d := ⟨0, hd⟩
      have hfirst : first.1 = 0 := rfl
      have hA : A = {first} := by
        ext i; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun ⟨hi, _⟩ ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸
          ⟨fun j hj ↦ absurd (Fin.mk_lt_mk.mp hj) (by omega), fun j _ ↦ hneg j⟩⟩
        have hv := Fin.val_ne_of_ne hne
        have h1 := hi first (Fin.mk_lt_mk.mpr (by omega))
        rw [hneg first] at h1; cases evenBool first.1 <;> simp at h1
      change (A.card : ZMod 2) = 1; rw [hA, Finset.card_singleton]; rfl
  · by_cases hne : A.Nonempty
    · obtain ⟨i, hi⟩ := hne
      have hiG := (Finset.mem_filter.mp hi).2
      have hpair : ∀ i' : Fin d, i ≠ i' → i' ∈ A → A.card = 2 := fun i' hne' hi' ↦ by
        have hsub : ({i, i'} : Finset (Fin d)) ⊆ A := fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hi
          · rwa [Finset.mem_singleton.mp hx]
        have h2le : 2 ≤ A.card := by simpa [Finset.card_pair hne'] using Finset.card_le_card hsub
        omega
      have hcard2 : A.card = 2 := by
        by_cases hsi : s i = evenBool i.1
        · have hilast : i.1 + 1 < d := by_contra fun hge ↦ hP <| Or.inl fun j ↦ by
            have hji : j ≤ i := Fin.le_iff_val_le_val.mpr (by have := j.isLt; omega)
            rcases eq_or_lt_of_le hji with rfl | hlt
            · exact hsi
            · exact hiG.1 j hlt
          let i' : Fin d := ⟨i.1 + 1, hilast⟩
          have hi'v : i'.1 = i.1 + 1 := rfl
          refine hpair i' (fun h ↦ by have := congrArg Fin.val h; omega) ?_
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj ↦ ?_,
            fun j hj ↦ hiG.2 j (Fin.mk_lt_mk.mpr (by have : i'.1 < j.1 := hj; omega))⟩
          have hji : j ≤ i := Fin.le_iff_val_le_val.mpr (by have : j.1 < i'.1 := hj; omega)
          rcases eq_or_lt_of_le hji with rfl | hlt
          · exact hsi
          · exact hiG.1 j hlt
        · have hsi' : s i = !evenBool i.1 := by
            revert hsi; cases s i <;> cases evenBool i.1 <;> simp
          have hizero : 0 < i.1 := by_contra fun hle ↦ hP <| Or.inr fun j ↦ by
            have hij : i ≤ j := Fin.le_iff_val_le_val.mpr (by omega)
            rcases eq_or_lt_of_le hij with rfl | hlt
            · exact hsi'
            · exact hiG.2 j hlt
          let i' : Fin d := ⟨i.1 - 1, by have := i.isLt; omega⟩
          have hi'v : i'.1 = i.1 - 1 := rfl
          refine hpair i' (fun h ↦ by have := congrArg Fin.val h; omega) ?_
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj ↦ hiG.1 j
            (Fin.mk_lt_mk.mpr (by have : j.1 < i'.1 := hj; omega)), fun j hj ↦ ?_⟩
          have hij : i ≤ j := Fin.le_iff_val_le_val.mpr (by have : i'.1 < j.1 := hj; omega)
          rcases eq_or_lt_of_le hij with rfl | hlt
          · exact hsi'
          · exact hiG.2 j hlt
      change (A.card : ZMod 2) = 0; rw [hcard2]; decide
    · change (A.card : ZMod 2) = 0; rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

private lemma card_erase_isPosAlt_zmod {V : Type*} [DecidableEq V] {S : Finset V}
    {l : V → ℤ} (hS : S.Nonempty) (hno : ∀ x ∈ S, ∀ y ∈ S, l x ≠ -l y) :
    (((S.filter fun x ↦ IsPosAlt l (S.erase x)).card : ℕ) : ZMod 2) =
      if IsPosAlt l S ∨ IsNegAlt l S then 1 else 0 := by
  by_cases hdup : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ (l a).natAbs = (l b).natAbs
  · obtain ⟨a, ha, b, hb, hab, heq⟩ := hdup
    have hnot : ¬ (IsPosAlt l S ∨ IsNegAlt l S) := by
      rintro (⟨hinj, _⟩ | ⟨hinj, _⟩) <;> exact hinj a ha b hb hab heq
    simp only [hnot, ↓reduceIte]
    have hlab : l a = l b := by have := hno a ha b hb; omega
    let σ : V ≃ V := Equiv.swap a b
    have hσl : ∀ z, l (σ z) = l z := fun z ↦ by
      by_cases hza : z = a
      · subst hza; simp [σ, hlab]
      · by_cases hzb : z = b
        · subst hzb; simp [σ, hlab]
        · simp [σ, Equiv.swap_apply_of_ne_of_ne hza hzb]
    have hmap : (S.erase a).image σ = S.erase b := by
      ext z; simp only [Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨w, ⟨hwa, hwS⟩, rfl⟩
        by_cases hwb : w = b
        · subst hwb; exact ⟨by simpa [σ] using hab, by simpa [σ] using ha⟩
        · rw [Equiv.swap_apply_of_ne_of_ne hwa hwb]; exact ⟨hwb, hwS⟩
      · rintro ⟨hzb, hzS⟩
        refine ⟨σ z, ⟨fun h ↦ hzb (by
          have h' := congrArg σ h; simp only [σ, Equiv.swap_apply_self, Equiv.swap_apply_left] at h'
          exact h'), ?_⟩, σ.apply_symm_apply z⟩
        by_cases hza : z = a
        · subst hza; simpa [σ] using hb
        · rw [Equiv.swap_apply_of_ne_of_ne hza hzb]; exact hzS
    have hiff : IsPosAlt l (S.erase a) ↔ IsPosAlt l (S.erase b) := by
      rw [← hmap, isPosAlt_image_of_injective σ.injective]; simp [hσl]
    let A := S.filter fun x ↦ IsPosAlt l (S.erase x)
    have hsub : ∀ x ∈ A, x = a ∨ x = b := fun x hx ↦ by_contra fun hn ↦ by
      push Not at hn
      exact (Finset.mem_filter.mp hx).2.1 a (Finset.mem_erase.mpr ⟨hn.1.symm, ha⟩)
        b (Finset.mem_erase.mpr ⟨hn.2.symm, hb⟩) hab heq
    by_cases hpa : IsPosAlt l (S.erase a)
    · have hA : A = {a, b} := by
        ext x; rw [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨hsub x, by rintro (rfl | rfl); exacts [Finset.mem_filter.mpr ⟨ha, hpa⟩,
          Finset.mem_filter.mpr ⟨hb, hiff.mp hpa⟩]⟩
      change (A.card : ZMod 2) = 0; rw [hA, Finset.card_pair hab]; decide
    · have hA : A = ∅ := by
        ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
        rcases hsub x hx with rfl | rfl
        · exact hpa (Finset.mem_filter.mp hx).2
        · exact hpa (hiff.mpr (Finset.mem_filter.mp hx).2)
      change (A.card : ZMod 2) = 0; rw [hA]; simp
  · push Not at hdup
    let N : Finset ℕ := S.image fun x ↦ (l x).natAbs
    have hN : N.card = S.card := Finset.card_image_of_injOn fun x hx y hy hxy ↦
      by_contra fun hne ↦ hdup x hx y hy hne hxy
    let f : Fin S.card ↪o ℕ := N.orderEmbOfFin hN
    have hf_mem : ∀ i, ∃ x ∈ S, (l x).natAbs = f i := fun i ↦ by
      simpa only [f, N, Finset.mem_image] using Finset.orderEmbOfFin_mem N hN i
    let e : Fin S.card → V := fun i ↦ (hf_mem i).choose
    have he_mem : ∀ i, e i ∈ S := fun i ↦ (hf_mem i).choose_spec.1
    have he_abs : ∀ i, (l (e i)).natAbs = f i := fun i ↦ (hf_mem i).choose_spec.2
    have he_lt : ∀ i j, (l (e i)).natAbs < (l (e j)).natAbs ↔ i < j := fun i j ↦ by
      rw [he_abs, he_abs, f.lt_iff_lt]
    have he_inj : Function.Injective e := fun i j hij ↦
      f.injective (by rw [← he_abs i, ← he_abs j, hij])
    have he_univ : Finset.univ.image e = S := Finset.eq_of_subset_of_card_le
      (fun _ hx ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact he_mem i)
      (by rw [Finset.card_image_of_injective _ he_inj, Finset.card_fin])
    let s : Fin S.card → Bool := fun j ↦ decide (0 < l (e j))
    have hflt_S : ∀ j : Fin S.card,
        (S.filter fun y ↦ (l y).natAbs < (l (e j)).natAbs) = (Finset.Iio j).image e := fun j ↦ by
      ext y; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iio]
      refine ⟨fun ⟨hyS, hlt⟩ ↦ ?_, fun ⟨k, hkj, hy⟩ ↦ hy ▸ ⟨he_mem k, (he_lt k j).mpr hkj⟩⟩
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (he_univ.symm ▸ hyS)
      exact ⟨k, (he_lt k j).mp hlt, rfl⟩
    have hflt_erase : ∀ i j : Fin S.card,
        ((S.erase (e i)).filter fun y ↦ (l y).natAbs < (l (e j)).natAbs) =
          ((Finset.Iio j).erase i).image e := fun i j ↦ by
      ext y; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_image, Finset.mem_Iio]
      refine ⟨fun ⟨⟨hne, hyS⟩, hlt⟩ ↦ ?_, fun ⟨k, ⟨hki, hkj⟩, hy⟩ ↦
        hy ▸ ⟨⟨fun hk ↦ hki (he_inj hk), he_mem k⟩, (he_lt k j).mpr hkj⟩⟩
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (he_univ.symm ▸ hyS)
      exact ⟨k, ⟨fun hk ↦ hne (congrArg e hk), (he_lt k j).mp hlt⟩, rfl⟩
    have hpos_iff : IsPosAlt l S ↔ ∀ j, s j = evenBool j.1 :=
      ⟨fun ⟨_, halt⟩ j ↦ (decide_eq_evenBool_iff _ _).mpr (by
          simpa [hflt_S j, Finset.card_image_of_injective _ he_inj, Fin.card_Iio]
            using halt (e j) (he_mem j)),
        fun hs ↦ ⟨hdup, fun x hx ↦ by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (he_univ.symm ▸ hx)
          rw [hflt_S j, Finset.card_image_of_injective _ he_inj, Fin.card_Iio]
          exact (decide_eq_evenBool_iff _ _).mp (hs j)⟩⟩
    have hneg_iff : IsNegAlt l S ↔ ∀ j, s j = !evenBool j.1 :=
      ⟨fun ⟨_, halt⟩ j ↦ (decide_eq_not_evenBool_iff _ _).mpr (by
          simpa [hflt_S j, Finset.card_image_of_injective _ he_inj, Fin.card_Iio]
            using halt (e j) (he_mem j)),
        fun hs ↦ ⟨hdup, fun x hx ↦ by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (he_univ.symm ▸ hx)
          rw [hflt_S j, Finset.card_image_of_injective _ he_inj, Fin.card_Iio]
          exact (decide_eq_not_evenBool_iff _ _).mp (hs j)⟩⟩
    have hgood_iff : ∀ i : Fin S.card, IsPosAlt l (S.erase (e i)) ↔ GoodBool s i := fun i ↦ by
      constructor
      · rintro ⟨_, halt⟩
        refine ⟨fun j hji ↦ ?_, fun j hij ↦ ?_⟩
        · have h := halt (e j) (Finset.mem_erase.mpr
            ⟨fun hk ↦ absurd (he_inj hk) (ne_of_lt hji), he_mem j⟩)
          rw [hflt_erase i j, Finset.card_image_of_injective _ he_inj,
            Finset.erase_eq_of_notMem (by simp [Finset.mem_Iio, not_lt_of_gt hji]),
            Fin.card_Iio] at h
          exact (decide_eq_evenBool_iff _ _).mpr h
        · have h := halt (e j) (Finset.mem_erase.mpr
            ⟨fun hk ↦ absurd (he_inj hk) (ne_of_gt hij), he_mem j⟩)
          rw [hflt_erase i j, Finset.card_image_of_injective _ he_inj,
            Finset.card_erase_of_mem (Finset.mem_Iio.mpr hij), Fin.card_Iio] at h
          have hjpos : 1 ≤ j.1 := by have := Fin.mk_lt_mk.mp hij; omega
          exact (decide_eq_not_evenBool_iff _ _).mpr (by omega)
      · intro hgood
        refine ⟨fun x hx y hy hxy ↦
          hdup x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy, fun x hx ↦ ?_⟩
        obtain ⟨hne, hxS⟩ := Finset.mem_erase.mp hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (he_univ.symm ▸ hxS)
        rw [hflt_erase i j, Finset.card_image_of_injective _ he_inj]
        rcases lt_or_gt_of_ne (fun h ↦ hne (congrArg e h)) with hlt | hgt
        · rw [Finset.erase_eq_of_notMem (by simp [Finset.mem_Iio, not_lt_of_gt hlt]), Fin.card_Iio]
          exact (decide_eq_evenBool_iff _ _).mp (hgood.1 j hlt)
        · rw [Finset.card_erase_of_mem (Finset.mem_Iio.mpr hgt), Fin.card_Iio]
          have hjpos : 1 ≤ j.1 := by have := Fin.mk_lt_mk.mp hgt; omega
          have := (decide_eq_not_evenBool_iff _ _).mp (hgood.2 j hgt)
          omega
    have hcard_eq : (S.filter fun x ↦ IsPosAlt l (S.erase x)).card =
        (Finset.univ.filter fun i ↦ GoodBool s i).card := by
      have hflt : (S.filter fun x ↦ IsPosAlt l (S.erase x)) =
          (Finset.univ.filter fun i ↦ GoodBool s i).image e := by
        ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨fun ⟨hxS, hpx⟩ ↦ ?_, fun ⟨i, hi, hx⟩ ↦ hx ▸ ⟨he_mem i, (hgood_iff i).mpr hi⟩⟩
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (he_univ.symm ▸ hxS)
        exact ⟨i, (hgood_iff i).mp hpx, rfl⟩
      rw [hflt, Finset.card_image_of_injective _ he_inj]
    rw [hcard_eq]
    have hite : (if IsPosAlt l S ∨ IsNegAlt l S then (1 : ZMod 2) else 0) =
        if (∀ j, s j = evenBool j.1) ∨ (∀ j, s j = !evenBool j.1) then 1 else 0 := by
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; rcases h1 with h | h; exacts [h2 (Or.inl (hpos_iff.mp h)),
        h2 (Or.inr (hneg_iff.mp h))]
      · exfalso; rcases h2 with h | h; exacts [h1 (Or.inl (hpos_iff.mpr h)),
        h1 (Or.inr (hneg_iff.mpr h))]
      · rfl
    rw [hite]
    exact card_goodBool_zmod (Finset.card_pos.mpr hS) s

end AltParity

/-! ### 2. Discrete Octahedral Tucker's Lemma -/

section OctahedralTucker

private def signVecLe {n : ℕ} (u v : Fin n → SignType) : Prop :=
  ∀ i, u i ≠ 0 → v i = u i

private instance instDecidableSignVecLe {n : ℕ} (u v : Fin n → SignType) :
    Decidable (signVecLe u v) :=
  inferInstanceAs (Decidable (∀ i, u i ≠ 0 → v i = u i))

private def signVecSupp {n : ℕ} (u : Fin n → SignType) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ u i ≠ 0

private def inSubcube {n : ℕ} (m : ℕ) (u : Fin n → SignType) : Prop :=
  ∀ i : Fin n, m ≤ i.1 → u i = 0

private instance instDecidableInSubcube {n : ℕ} (m : ℕ) (u : Fin n → SignType) :
    Decidable (inSubcube m u) :=
  inferInstanceAs (Decidable (∀ i : Fin n, m ≤ i.1 → u i = 0))

private def inHemi {n : ℕ} (m : ℕ) (u : Fin n → SignType) : Prop :=
  inSubcube (m + 1) u ∧ u ≠ 0 ∧ ∀ i : Fin n, i.1 = m → u i ≠ -1

private instance instDecidableInHemi {n : ℕ} (m : ℕ) (u : Fin n → SignType) :
    Decidable (inHemi m u) :=
  inferInstanceAs (Decidable (inSubcube (m + 1) u ∧ u ≠ 0 ∧ ∀ i : Fin n, i.1 = m → u i ≠ -1))

private def IsChain {n : ℕ} (S : Finset (Fin n → SignType)) (k : ℕ)
    (C : Finset (Fin n → SignType)) : Prop :=
  C ⊆ S ∧ C.card = k ∧ ∀ u ∈ C, ∀ v ∈ C, signVecLe u v ∨ signVecLe v u

private instance instDecidableIsChain {n : ℕ} (S : Finset (Fin n → SignType)) (k : ℕ)
    (C : Finset (Fin n → SignType)) : Decidable (IsChain S k C) :=
  inferInstanceAs (Decidable
    ((∀ a ∈ C, a ∈ S) ∧ C.card = k ∧ ∀ u ∈ C, ∀ v ∈ C, signVecLe u v ∨ signVecLe v u))

private def B (n m : ℕ) : Finset (Fin n → SignType) :=
  Finset.univ.filter fun u ↦ inSubcube m u ∧ u ≠ 0

private def H (n m : ℕ) : Finset (Fin n → SignType) :=
  Finset.univ.filter fun u ↦ inHemi m u

private lemma signVecLe_trans {n : ℕ} {u v w : Fin n → SignType}
    (h1 : signVecLe u v) (h2 : signVecLe v w) : signVecLe u w := fun i hi ↦ by
  have hv := h1 i hi; rw [h2 i (hv.symm ▸ hi), hv]

private lemma signVecSupp_nonempty_iff {n : ℕ} {u : Fin n → SignType} :
    (signVecSupp u).Nonempty ↔ u ≠ 0 := by
  simp only [signVecSupp, Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  exact ⟨fun ⟨i, hi⟩ h ↦ hi (congrFun h i), fun h ↦ by_contra fun h0 ↦ by
    push Not at h0; exact h (funext h0)⟩

private lemma signVecSupp_subset_of_signVecLe {n : ℕ} {u v : Fin n → SignType}
    (h : signVecLe u v) : signVecSupp u ⊆ signVecSupp v := fun i hi ↦ by
  simp only [signVecSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  rw [h i hi]; exact hi

private lemma eq_of_signVecLe_of_card_eq {n : ℕ} {u v : Fin n → SignType}
    (h : signVecLe u v) (hc : (signVecSupp u).card = (signVecSupp v).card) : u = v := by
  have heq : signVecSupp u = signVecSupp v :=
    Finset.eq_of_subset_of_card_le (signVecSupp_subset_of_signVecLe h) hc.ge
  ext i
  by_cases hi : u i = 0
  · have hni : i ∉ signVecSupp u := by simp [signVecSupp, hi]
    rw [heq] at hni
    simp only [signVecSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hni
    rw [hi, hni]
  · exact (h i hi).symm

private lemma card_signVecSupp_lt_of_signVecLe_ne {n : ℕ} {u v : Fin n → SignType}
    (h : signVecLe u v) (hne : u ≠ v) : (signVecSupp u).card < (signVecSupp v).card :=
  lt_of_le_of_ne (Finset.card_le_card (signVecSupp_subset_of_signVecLe h))
    fun heq ↦ hne (eq_of_signVecLe_of_card_eq h heq)

private lemma card_filter_lt_fin {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 < m).card = m := by
  have hflt : (Finset.univ.filter fun i : Fin n ↦ i.1 < m) =
      Finset.univ.image (Fin.castLE hm) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff,
      Fin.val_castLE]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [hflt, Finset.card_image_of_injective _ (Fin.castLE_injective hm), Finset.card_fin]

private lemma inSubcube_iff_supp_subset {n m : ℕ} {u : Fin n → SignType} :
    inSubcube m u ↔ signVecSupp u ⊆ Finset.univ.filter fun i : Fin n ↦ i.1 < m := by
  simp only [inSubcube, signVecSupp, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ,
    true_and]
  exact ⟨fun h i hi ↦ by_contra fun hge ↦ hi (h i (by omega)),
    fun h i hi ↦ by_contra fun hnz ↦ by have := h hnz; omega⟩

private lemma card_signVecSupp_le_of_inSubcube {n m : ℕ} (hm : m ≤ n) {u : Fin n → SignType}
    (hu : inSubcube m u) : (signVecSupp u).card ≤ m :=
  (Finset.card_le_card (inSubcube_iff_supp_subset.mp hu)).trans (card_filter_lt_fin hm).le

private lemma mem_B_iff {n m : ℕ} {u : Fin n → SignType} :
    u ∈ B n m ↔ inSubcube m u ∧ u ≠ 0 := by
  simp [B]

private lemma mem_H_iff {n m : ℕ} {u : Fin n → SignType} :
    u ∈ H n m ↔ inSubcube (m + 1) u ∧ u ≠ 0 ∧ ∀ i : Fin n, i.1 = m → u i ≠ -1 := by
  rw [H, Finset.mem_filter]
  simp [inHemi]

private lemma B_subset_H {n m : ℕ} : B n m ⊆ H n m := fun u hu ↦ by
  rw [mem_B_iff] at hu; rw [mem_H_iff]
  exact ⟨fun i hi ↦ hu.1 i (by omega), hu.2, fun i hi ↦ by rw [hu.1 i (by omega)]; decide⟩

private lemma H_subset_B_succ {n m : ℕ} : H n m ⊆ B n (m + 1) := fun u hu ↦ by
  rw [mem_H_iff] at hu; rw [mem_B_iff]; exact ⟨hu.1, hu.2.1⟩

private lemma chain_supp_injOn {n : ℕ} {S : Finset (Fin n → SignType)} {k : ℕ}
    {C : Finset (Fin n → SignType)} (hC : IsChain S k C) :
    Set.InjOn (fun u ↦ (signVecSupp u).card) (C : Set (Fin n → SignType)) := by
  intro u hu v hv heq
  by_contra hne
  rcases hC.2.2 u hu v hv with huv | hvu
  · exact absurd heq (ne_of_lt (card_signVecSupp_lt_of_signVecLe_ne huv hne))
  · exact absurd heq.symm (ne_of_lt (card_signVecSupp_lt_of_signVecLe_ne hvu (Ne.symm hne)))

private lemma chain_supp_subset_Icc {n m k : ℕ} (hm : m ≤ n) {C : Finset (Fin n → SignType)}
    (hC : IsChain (B n m) k C) :
    C.image (fun u ↦ (signVecSupp u).card) ⊆ Finset.Icc 1 m := fun c hc ↦ by
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hc
  have huB := mem_B_iff.mp (hC.1 hu)
  exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (signVecSupp_nonempty_iff.mpr huB.2),
    card_signVecSupp_le_of_inSubcube hm huB.1⟩

private lemma chain_full_image {n m : ℕ} (hm : m ≤ n) {C : Finset (Fin n → SignType)}
    (hC : IsChain (B n m) m C) :
    C.image (fun u ↦ (signVecSupp u).card) = Finset.Icc 1 m := by
  apply Finset.eq_of_subset_of_card_le (chain_supp_subset_Icc hm hC)
  rw [Finset.card_image_of_injOn (chain_supp_injOn hC), hC.2.1, Nat.card_Icc]; omega

private lemma chain_le_of_card_le {n : ℕ} {S : Finset (Fin n → SignType)} {k : ℕ}
    {C : Finset (Fin n → SignType)} (hC : IsChain S k C) {u v : Fin n → SignType}
    (hu : u ∈ C) (hv : v ∈ C) (hc : (signVecSupp u).card ≤ (signVecSupp v).card) :
    signVecLe u v := by
  rcases hC.2.2 u hu v hv with huv | hvu
  · exact huv
  · by_cases heq : u = v
    · subst heq; exact fun _ _ ↦ rfl
    · exfalso; have := card_signVecSupp_lt_of_signVecLe_ne hvu (Ne.symm heq); omega

private lemma chain_full_max_coord {n m : ℕ} (hm : m < n) {C : Finset (Fin n → SignType)}
    (hC : IsChain (B n (m + 1)) (m + 1) C) :
    ∃ w ∈ C, (signVecSupp w).card = m + 1 ∧ w ⟨m, hm⟩ ≠ 0 ∧ ∀ u ∈ C, signVecLe u w := by
  have hmem : m + 1 ∈ C.image (fun u ↦ (signVecSupp u).card) := by
    rw [chain_full_image hm hC, Finset.mem_Icc]; omega
  obtain ⟨w, hwC, hwc⟩ := Finset.mem_image.mp hmem
  have hwB := mem_B_iff.mp (hC.1 hwC)
  have hsupp : signVecSupp w = Finset.univ.filter fun i : Fin n ↦ i.1 < m + 1 :=
    Finset.eq_of_subset_of_card_le (inSubcube_iff_supp_subset.mp hwB.1)
      (by rw [hwc, card_filter_lt_fin hm])
  have hwm : ⟨m, hm⟩ ∈ signVecSupp w := by rw [hsupp, Finset.mem_filter]; simp
  refine ⟨w, hwC, hwc, (Finset.mem_filter.mp hwm).2, fun u hu ↦ chain_le_of_card_le hC hu hwC ?_⟩
  have := card_signVecSupp_le_of_inSubcube hm (mem_B_iff.mp (hC.1 hu)).1; omega

private lemma isChain_image_neg {n m k : ℕ} {C : Finset (Fin n → SignType)}
    (hC : IsChain (B n m) k C) : IsChain (B n m) k (C.image (-·)) := by
  refine ⟨fun u hu ↦ ?_, ?_, fun u hu v hv ↦ ?_⟩
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    have hvB := mem_B_iff.mp (hC.1 hv)
    exact mem_B_iff.mpr ⟨fun i hi ↦ by simp [hvB.1 i hi],
      fun h ↦ hvB.2 (by simpa using congrArg Neg.neg h)⟩
  · rw [Finset.card_image_of_injective _ neg_injective, hC.2.1]
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    simpa [signVecLe] using hC.2.2 a ha b hb

private lemma isPosAlt_image_neg_iff {n : ℕ} {l : (Fin n → SignType) → ℤ}
    {C : Finset (Fin n → SignType)} (hl0 : ∀ u ≠ 0, l u ≠ 0)
    (hl_anti : ∀ u ≠ 0, l (-u) = -l u) (hC0 : ∀ u ∈ C, u ≠ 0) :
    IsPosAlt l (C.image (-·)) ↔ IsNegAlt l C := by
  rw [isPosAlt_image_of_injective neg_injective]
  have he2 : IsPosAlt (fun u ↦ l (-u)) C ↔ IsPosAlt (fun u ↦ -l u) C := by
    refine and_congr ?_ ?_
    · refine forall₂_congr fun x hx ↦ forall₂_congr fun y hy ↦ ?_
      simp [hl_anti x (hC0 x hx), hl_anti y (hC0 y hy)]
    · refine forall₂_congr fun x hx ↦ ?_
      have hflt : (C.filter fun y ↦ (l (-y)).natAbs < (l (-x)).natAbs) =
          (C.filter fun y ↦ (-l y).natAbs < (-l x).natAbs) := by
        ext y; simp only [Finset.mem_filter]
        exact and_congr_right fun hy ↦ by simp [hl_anti x (hC0 x hx), hl_anti y (hC0 y hy)]
      dsimp only; rw [hflt, hl_anti x (hC0 x hx)]
  exact he2.trans (isPosAlt_neg fun x hx ↦ hl0 x (hC0 x hx))

private lemma isNegAlt_image_neg_iff {n : ℕ} {l : (Fin n → SignType) → ℤ}
    {C : Finset (Fin n → SignType)} (hl0 : ∀ u ≠ 0, l u ≠ 0)
    (hl_anti : ∀ u ≠ 0, l (-u) = -l u) (hC0 : ∀ u ∈ C, u ≠ 0) :
    IsNegAlt l (C.image (-·)) ↔ IsPosAlt l C := by
  have himg0 : ∀ u ∈ C.image (-·), u ≠ 0 := fun u hu ↦ by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    exact fun h ↦ hC0 v hv (by simpa using congrArg Neg.neg h)
  have hiff := isPosAlt_image_neg_iff hl0 hl_anti himg0
  rw [show (C.image (-·)).image (-·) = C by simp [Finset.image_image]] at hiff
  exact hiff.symm

private lemma card_chain_B_succ_eq_card_chain_H {n m : ℕ} (hm : m < n)
    {l : (Fin n → SignType) → ℤ} (hl0 : ∀ u ≠ 0, l u ≠ 0)
    (hl_anti : ∀ u ≠ 0, l (-u) = -l u) :
    (Finset.univ.filter fun C : Finset (Fin n → SignType) ↦
      IsChain (B n (m + 1)) (m + 1) C ∧ IsPosAlt l C).card =
    (Finset.univ.filter fun C : Finset (Fin n → SignType) ↦
      IsChain (H n m) (m + 1) C ∧ (IsPosAlt l C ∨ IsNegAlt l C)).card := by
  refine Finset.card_bij (fun C _ ↦ if C ⊆ H n m then C else C.image (-·)) ?_ ?_ ?_
  · intro C hC
    rw [Finset.mem_filter] at hC ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hC.2 with ⟨hCB, hpC⟩
    by_cases hsub : C ⊆ H n m
    · simp only [hsub, ↓reduceIte]; exact ⟨⟨hsub, hCB.2⟩, Or.inl hpC⟩
    · simp only [hsub, ↓reduceIte]
      obtain ⟨w, _, _, hw0, hle⟩ := chain_full_max_coord hm hCB
      have hw_neg : w ⟨m, hm⟩ = -1 := by
        by_contra hne
        apply hsub; intro u hu
        have huB := mem_B_iff.mp (hCB.1 hu)
        refine mem_H_iff.mpr ⟨huB.1, huB.2, fun i hi huneg ↦ hne ?_⟩
        have hmk : i = ⟨m, hm⟩ := Fin.ext hi
        rw [hmk] at huneg
        have hle' := hle u hu ⟨m, hm⟩ (by simp [huneg]); rw [huneg] at hle'; exact hle'
      have himgH : C.image (-·) ⊆ H n m := by
        intro u hu; obtain ⟨v, hvC, rfl⟩ := Finset.mem_image.mp hu
        have hvB := mem_B_iff.mp (hCB.1 hvC)
        refine mem_H_iff.mpr ⟨fun i hi ↦ by simp [hvB.1 i hi],
          fun h ↦ hvB.2 (by simpa using congrArg Neg.neg h), fun i hi hvneg ↦ ?_⟩
        have hmk : i = ⟨m, hm⟩ := Fin.ext hi
        rw [hmk] at hvneg
        have hv1 : v ⟨m, hm⟩ = 1 := by
          have : -(v ⟨m, hm⟩) = -1 := hvneg
          have h1 := congrArg Neg.neg this
          simpa using h1
        have := hle v hvC ⟨m, hm⟩ (by simp [hv1])
        rw [hw_neg, hv1] at this; cases this
      have hC0 : ∀ u ∈ C, u ≠ 0 := fun u hu ↦ (mem_B_iff.mp (hCB.1 hu)).2
      exact ⟨⟨himgH, (isChain_image_neg hCB).2⟩,
        Or.inr ((isNegAlt_image_neg_iff hl0 hl_anti hC0).mpr hpC)⟩
  · intro C₁ hC₁ C₂ hC₂ heq
    rw [Finset.mem_filter] at hC₁ hC₂
    have hC10 : ∀ u ∈ C₁, u ≠ 0 := fun u hu ↦ (mem_B_iff.mp (hC₁.2.1.1 hu)).2
    have hC20 : ∀ u ∈ C₂, u ≠ 0 := fun u hu ↦ (mem_B_iff.mp (hC₂.2.1.1 hu)).2
    by_cases h1 : C₁ ⊆ H n m <;> by_cases h2 : C₂ ⊆ H n m
    · simpa [h1, h2] using heq
    · simp only [h1, ↓reduceIte, h2] at heq
      have hna : IsNegAlt l C₁ := by
        rw [heq]; exact (isNegAlt_image_neg_iff hl0 hl_anti hC20).mpr hC₂.2.2
      exact absurd ⟨hC₁.2.2, hna⟩
        (not_isPosAlt_and_isNegAlt (Finset.card_pos.mp (by rw [hC₁.2.1.2.1]; omega)))
    · simp only [h1, ↓reduceIte, h2] at heq
      have hna : IsNegAlt l C₂ := by
        rw [← heq]; exact (isNegAlt_image_neg_iff hl0 hl_anti hC10).mpr hC₁.2.2
      exact absurd ⟨hC₂.2.2, hna⟩
        (not_isPosAlt_and_isNegAlt (Finset.card_pos.mp (by rw [hC₂.2.1.2.1]; omega)))
    · simp only [h1, ↓reduceIte, h2] at heq
      simpa [Finset.image_image] using congrArg (Finset.image (-·)) heq
  · intro D hD
    rw [Finset.mem_filter] at hD
    rcases hD.2 with ⟨hDH, halt⟩
    have hDB : IsChain (B n (m + 1)) (m + 1) D := ⟨hDH.1.trans H_subset_B_succ, hDH.2⟩
    have hD0 : ∀ u ∈ D, u ≠ 0 := fun u hu ↦ (mem_H_iff.mp (hDH.1 hu)).2.1
    by_cases hp : IsPosAlt l D
    · exact ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDB, hp⟩, by simp [hDH.1]⟩
    · have hpimg : IsPosAlt l (D.image (-·)) :=
        (isPosAlt_image_neg_iff hl0 hl_anti hD0).mpr (halt.resolve_left hp)
      refine ⟨D.image (-·), Finset.mem_filter.mpr ⟨Finset.mem_univ _, isChain_image_neg hDB, hpimg⟩,
        ?_⟩
      obtain ⟨w, hwD, _, hw0, _⟩ := chain_full_max_coord hm hDB
      have hw1 : w ⟨m, hm⟩ = 1 := by
        have hwn := (mem_H_iff.mp (hDH.1 hwD)).2.2 ⟨m, hm⟩ rfl
        rcases SignType.trichotomy (w ⟨m, hm⟩) with h | h | h
        · exact absurd h hwn
        · exact absurd h hw0
        · exact h
      have hnsub : ¬ (D.image (-·) ⊆ H n m) := fun hsub ↦
        (mem_H_iff.mp (hsub (Finset.mem_image_of_mem _ hwD))).2.2 ⟨m, hm⟩ rfl (by simp [hw1])
      simp [hnsub, Finset.image_image]

private lemma card_chain_H_ext_zmod {n m : ℕ} (hm : m < n)
    {T : Finset (Fin n → SignType)} (hT : IsChain (H n m) m T) :
    (((Finset.univ.filter fun C : Finset (Fin n → SignType) ↦
      IsChain (H n m) (m + 1) C ∧ T ⊆ C).card : ℕ) : ZMod 2) =
      if T ⊆ B n m then 1 else 0 := by
  let Ext : Finset (Finset (Fin n → SignType)) :=
    Finset.univ.filter fun C ↦ IsChain (H n m) (m + 1) C ∧ T ⊆ C
  let E : Finset (Fin n → SignType) :=
    (H n m).filter fun x ↦ x ∉ T ∧ ∀ t ∈ T, signVecLe x t ∨ signVecLe t x
  have hmem_E : ∀ x, x ∈ E ↔ insert x T ∈ Ext := fun x ↦ by
    simp only [E, Ext, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxH, hxT, hcomp⟩
      refine ⟨⟨Finset.insert_subset hxH hT.1, by rw [Finset.card_insert_of_notMem hxT, hT.2.1],
        fun u hu v hv ↦ ?_⟩, Finset.subset_insert x T⟩
      rcases Finset.mem_insert.mp hu with rfl | huT <;>
        rcases Finset.mem_insert.mp hv with rfl | hvT
      · exact Or.inl (fun _ _ ↦ rfl)
      · exact hcomp v hvT
      · exact (hcomp u huT).symm
      · exact hT.2.2 u huT v hvT
    · rintro ⟨⟨hsub, hcard, hcomp⟩, _⟩
      have hxT : x ∉ T := fun hx ↦ by rw [Finset.insert_eq_of_mem hx, hT.2.1] at hcard; omega
      exact ⟨hsub (Finset.mem_insert_self x T), hxT,
        fun t ht ↦ hcomp x (Finset.mem_insert_self x T) t (Finset.mem_insert_of_mem ht)⟩
  have hbij : Ext.card = E.card := by
    symm
    refine Finset.card_bij (fun x _ ↦ insert x T) (fun x hx ↦ (hmem_E x).mp hx) ?_ ?_
    · intro x₁ hx₁ _ _ heq
      rw [Finset.mem_filter] at hx₁
      exact (Finset.mem_insert.mp (heq ▸ Finset.mem_insert_self x₁ T)).resolve_right hx₁.2.1
    · intro C hC
      rw [Finset.mem_filter] at hC
      rcases hC.2 with ⟨hCH, hTC⟩
      have hcard1 : (C \ T).card = 1 := by
        rw [Finset.card_sdiff_of_subset hTC, hCH.2.1, hT.2.1]; omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
      have hxm : x ∈ C \ T := hx ▸ Finset.mem_singleton_self x
      have hxC := (Finset.mem_sdiff.mp hxm).1
      have hxT := (Finset.mem_sdiff.mp hxm).2
      refine ⟨x, Finset.mem_filter.mpr ⟨hCH.1 hxC, hxT, fun t ht ↦ hCH.2.2 x hxC t (hTC ht)⟩, ?_⟩
      apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hxC hTC)
      rw [Finset.card_insert_of_notMem hxT, hT.2.1, hCH.2.1]
  change (Ext.card : ZMod 2) = _
  rw [hbij]
  have hTB : IsChain (B n (m + 1)) m T := ⟨hT.1.trans H_subset_B_succ, hT.2⟩
  by_cases hsubB : T ⊆ B n m
  · simp only [hsubB, ↓reduceIte]
    have hE1 : ∃ x₀, E = {x₀} := by
      have hw0 : ∃ w₀ : Fin n → SignType, inSubcube m w₀ ∧
          signVecSupp w₀ = (Finset.univ.filter fun i : Fin n ↦ i.1 < m) ∧
          (∀ t ∈ T, signVecLe t w₀) := by
        by_cases hm0 : m = 0
        · subst hm0
          have hT0 : T = ∅ := Finset.card_eq_zero.mp hT.2.1
          exact ⟨0, fun _ _ ↦ rfl, by ext i; simp [signVecSupp],
            fun t ht ↦ absurd (hT0 ▸ ht) (Finset.notMem_empty _)⟩
        · have hTBm : IsChain (B n m) m T := ⟨hsubB, hT.2⟩
          obtain ⟨w, hwT, hwc⟩ := Finset.mem_image.mp
            (chain_full_image hm.le hTBm ▸ Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hm0, le_rfl⟩)
          have hwB := mem_B_iff.mp (hsubB hwT)
          refine ⟨w, hwB.1, Finset.eq_of_subset_of_card_le (inSubcube_iff_supp_subset.mp hwB.1)
            (by rw [hwc, card_filter_lt_fin hm.le]), fun t ht ↦ ?_⟩
          refine chain_le_of_card_le hTBm ht hwT ?_
          rw [hwc]
          exact card_signVecSupp_le_of_inSubcube hm.le (mem_B_iff.mp (hsubB ht)).1
      obtain ⟨w₀, hw₀sub, hw₀supp, hw₀le⟩ := hw0
      let x₀ : Fin n → SignType := Function.update w₀ ⟨m, hm⟩ 1
      refine ⟨x₀, ?_⟩
      ext x; rw [Finset.mem_singleton]
      have hx₀E : x₀ ∈ E := by
        refine Finset.mem_filter.mpr ⟨mem_H_iff.mpr ⟨fun i hi ↦ ?_, fun h ↦ by
          have := congrFun h ⟨m, hm⟩; simp [x₀] at this, fun i hi ↦ ?_⟩, fun hxT ↦ ?_,
          fun t ht ↦ Or.inr fun i hit ↦ ?_⟩
        · dsimp only [x₀]
          rw [Function.update_of_ne (Fin.ne_of_val_ne (by
            have : (⟨m, hm⟩ : Fin n).1 = m := rfl; omega)), hw₀sub i (by omega)]
        · have hmk : i = ⟨m, hm⟩ := Fin.ext hi; subst hmk; simp [x₀]
        · have := (mem_B_iff.mp (hsubB hxT)).1 ⟨m, hm⟩ le_rfl; simp [x₀] at this
        · have him : i ≠ ⟨m, hm⟩ := fun h ↦ hit ((mem_B_iff.mp (hsubB ht)).1 i (by subst h; rfl))
          simp [x₀, Function.update_of_ne him, hw₀le t ht i hit]
      refine ⟨fun hxE ↦ ?_, fun h ↦ h ▸ hx₀E⟩
      have hC := (Finset.mem_filter.mp ((hmem_E x).mp hxE)).2.1
      obtain ⟨w', hw'C, hw'c, hw'0, hw'le⟩ :=
        chain_full_max_coord hm ⟨hC.1.trans H_subset_B_succ, hC.2⟩
      have hw'x : w' = x := by
        rcases Finset.mem_insert.mp hw'C with rfl | hw'T
        · rfl
        · exfalso; have :=
          card_signVecSupp_le_of_inSubcube hm.le (mem_B_iff.mp (hsubB hw'T)).1; omega
      subst hw'x
      have hxH := mem_H_iff.mp (Finset.mem_filter.mp hxE).1
      have hw'1 : w' ⟨m, hm⟩ = 1 := by
        rcases SignType.trichotomy (w' ⟨m, hm⟩) with h | h | h
        · exact absurd h (hxH.2.2 ⟨m, hm⟩ rfl)
        · exact absurd h hw'0
        · exact h
      ext i
      by_cases him : i = ⟨m, hm⟩
      · subst him; simp [x₀, hw'1]
      · rw [show x₀ i = w₀ i from Function.update_of_ne him 1 _]
        by_cases hilt : i.1 < m
        · by_cases hm0 : m = 0
          · omega
          · have hTBm : IsChain (B n m) m T := ⟨hsubB, hT.2⟩
            obtain ⟨t, htT, htc⟩ := Finset.mem_image.mp
              (chain_full_image hm.le hTBm ▸ Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hm0, le_rfl⟩)
            have htw' : signVecLe t w' := hw'le t (Finset.mem_insert_of_mem htT)
            have htw₀ : signVecLe t w₀ := hw₀le t htT
            have htsupp : signVecSupp t = Finset.univ.filter fun j : Fin n ↦ j.1 < m :=
              Finset.eq_of_subset_of_card_le
                (inSubcube_iff_supp_subset.mp (mem_B_iff.mp (hsubB htT)).1)
                (by rw [htc, card_filter_lt_fin hm.le])
            have hit_mem : i ∈ signVecSupp t :=
              htsupp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hilt⟩
            have hit : t i ≠ 0 := (Finset.mem_filter.mp hit_mem).2
            rw [htw' i hit, htw₀ i hit]
        · have himv := Fin.val_ne_of_ne him
          have hmv : (⟨m, hm⟩ : Fin n).1 = m := rfl
          rw [hxH.1 i (by omega), hw₀sub i (by omega)]
    obtain ⟨x₀, hE⟩ := hE1
    change (E.card : ZMod 2) = 1; rw [hE, Finset.card_singleton]; rfl
  · simp only [hsubB, ↓reduceIte]
    let M_img : Finset ℕ := T.image fun t ↦ (signVecSupp t).card
    have hM_card : M_img.card = m := by
      rw [Finset.card_image_of_injOn (chain_supp_injOn hTB), hT.2.1]
    have hdiff_card : (Finset.Icc 1 (m + 1) \ M_img).card = 1 := by
      rw [Finset.card_sdiff_of_subset (chain_supp_subset_Icc hm hTB), Nat.card_Icc, hM_card]; omega
    obtain ⟨s, hs_eq⟩ := Finset.card_eq_one.mp hdiff_card
    have hs_mem : s ∈ Finset.Icc 1 (m + 1) \ M_img := hs_eq ▸ Finset.mem_singleton_self s
    have hsI : 1 ≤ s ∧ s ≤ m + 1 := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hs_mem).1
    have hs_not : s ∉ M_img := (Finset.mem_sdiff.mp hs_mem).2
    have hmem_M : ∀ c ∈ Finset.Icc 1 (m + 1), c ≠ s → c ∈ M_img :=
      fun c hc hcs ↦ by_contra fun hnc ↦
      hcs (Finset.mem_singleton.mp (hs_eq ▸ Finset.mem_sdiff.mpr ⟨hc, hnc⟩))
    have hx_supp : ∀ x ∈ E, (signVecSupp x).card = s := fun x hx ↦ by
      rw [Finset.mem_filter] at hx
      have hxB := mem_B_iff.mp (H_subset_B_succ hx.1)
      have hxI : (signVecSupp x).card ∈ Finset.Icc 1 (m + 1) := Finset.mem_Icc.mpr
        ⟨Finset.card_pos.mpr (signVecSupp_nonempty_iff.mpr hxB.2),
          card_signVecSupp_le_of_inSubcube hm hxB.1⟩
      by_contra hne
      obtain ⟨t, htT, htc⟩ := Finset.mem_image.mp (hmem_M _ hxI hne)
      rcases hx.2.2 t htT with hxt | htx
      · exact hx.2.1 (eq_of_signVecLe_of_card_eq hxt htc.symm ▸ htT)
      · exact hx.2.1 (eq_of_signVecLe_of_card_eq htx htc ▸ htT)
    have hE2 : E.card = 2 := by
      rcases le_or_gt s m with hs_le | hs_gt
      · obtain ⟨u_hi, hu_hiT, hu_hic⟩ := Finset.mem_image.mp
          (hmem_M (s + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega))
        have hlo : ∃ u_lo : Fin n → SignType,
            (signVecSupp u_lo).card = s - 1 ∧ signVecLe u_lo u_hi ∧
              (∀ t ∈ T, (signVecSupp t).card < s → signVecLe t u_lo) ∧
              (∀ x ∈ E, signVecLe u_lo x) := by
          by_cases hs1 : s = 1
          · exact ⟨0, by simp [signVecSupp, hs1], fun _ hi ↦ absurd rfl hi,
              fun t ht hlt ↦ by exfalso; have := (Finset.mem_Icc.mp (chain_supp_subset_Icc hm hTB
                (Finset.mem_image_of_mem _ ht))).1; omega,
              fun _ _ _ hi ↦ absurd rfl hi⟩
          · obtain ⟨u_lo, hu_loT, hu_loc⟩ := Finset.mem_image.mp
              (hmem_M (s - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega))
            refine ⟨u_lo, hu_loc, chain_le_of_card_le hT hu_loT hu_hiT (by omega),
              fun t ht hlt ↦ chain_le_of_card_le hT ht hu_loT (by omega), fun x hx ↦ ?_⟩
            have hxc := hx_supp x hx
            rcases (Finset.mem_filter.mp hx).2.2 u_lo hu_loT with hxu | hux
            · exfalso; have := Finset.card_le_card (signVecSupp_subset_of_signVecLe hxu); omega
            · exact hux
        obtain ⟨u_lo, hu_loc, hle_lh, hlt_lo, hlo_E⟩ := hlo
        have hdiff2 : (signVecSupp u_hi \ signVecSupp u_lo).card = 2 := by
          rw [Finset.card_sdiff_of_subset (signVecSupp_subset_of_signVecLe hle_lh), hu_hic,
            hu_loc]; omega
        obtain ⟨i₁, i₂, hi12, hdiff_eq⟩ := Finset.card_eq_two.mp hdiff2
        have hmem_upd : ∀ i ∈ signVecSupp u_hi \ signVecSupp u_lo,
            Function.update u_hi i 0 ∈ E := fun i hi ↦ by
          have hi_hi := (Finset.mem_sdiff.mp hi).1
          have hi_nlo := (Finset.mem_sdiff.mp hi).2
          have hu_hiH := mem_H_iff.mp (hT.1 hu_hiT)
          let x := Function.update u_hi i 0
          have hxle : signVecLe x u_hi := fun j hj ↦ by
            by_cases hji : j = i
            · subst hji; simp [x] at hj
            · simp [x, Function.update_of_ne hji]
          have hsupp_x : signVecSupp x = (signVecSupp u_hi).erase i := by
            ext j; simp only [signVecSupp, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_erase, x]
            by_cases hji : j = i
            · subst hji; simp
            · simp [hji]
          have hx_card : (signVecSupp x).card = s := by
            rw [hsupp_x, Finset.card_erase_of_mem hi_hi, hu_hic]; omega
          refine Finset.mem_filter.mpr ⟨mem_H_iff.mpr ⟨fun j hj ↦ ?_,
            signVecSupp_nonempty_iff.mp (Finset.card_pos.mp (by rw [hx_card]; omega)),
              fun j hj ↦ ?_⟩,
            fun hxT ↦ hs_not (hx_card ▸ Finset.mem_image_of_mem _ hxT), fun t ht ↦ ?_⟩
          · by_cases hji : j = i
            · subst hji; simp
            · rw [Function.update_of_ne hji, hu_hiH.1 j hj]
          · by_cases hji : j = i
            · subst hji; simp
            · rw [Function.update_of_ne hji]; exact hu_hiH.2.2 j hj
          · by_cases htc : (signVecSupp t).card < s
            · refine Or.inr (signVecLe_trans (hlt_lo t ht htc) fun j hj ↦ ?_)
              have hjlo : j ∈ signVecSupp u_lo := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
              have hji : j ≠ i := fun h ↦ hi_nlo (h ▸ hjlo)
              rw [Function.update_of_ne hji, hle_lh j hj]
            · have hne : (signVecSupp t).card ≠ s :=
                fun h ↦ hs_not (h ▸ Finset.mem_image_of_mem _ ht)
              exact Or.inl (signVecLe_trans hxle (chain_le_of_card_le hT hu_hiT ht (by omega)))
        let x₁ := Function.update u_hi i₂ 0
        let x₂ := Function.update u_hi i₁ 0
        have hx₁E : x₁ ∈ E :=
          hmem_upd i₂ (hdiff_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self i₂))
        have hx₂E : x₂ ∈ E := hmem_upd i₁ (hdiff_eq ▸ Finset.mem_insert_self i₁ {i₂})
        have hx12 : x₁ ≠ x₂ := fun h ↦ by
          have hi1_in : i₁ ∈ signVecSupp u_hi \ signVecSupp u_lo := by rw [hdiff_eq]; simp
          have hi1_nz : u_hi i₁ ≠ 0 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi1_in).1).2
          have h1 : x₁ i₁ = u_hi i₁ := Function.update_of_ne hi12 0 u_hi
          have h2 : x₂ i₁ = 0 := Function.update_self i₁ 0 u_hi
          have he := congrFun h i₁
          rw [h1, h2] at he
          exact hi1_nz he
        have hE_eq : E = {x₁, x₂} := by
          ext x; rw [Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun hx ↦ ?_, by rintro (rfl | rfl); exacts [hx₁E, hx₂E]⟩
          have hxc := hx_supp x hx
          have hxle_hi : signVecLe x u_hi := by
            rcases (Finset.mem_filter.mp hx).2.2 u_hi hu_hiT with h1 | h2
            · exact h1
            · exfalso; have := Finset.card_le_card (signVecSupp_subset_of_signVecLe h2); omega
          have hsub_x := signVecSupp_subset_of_signVecLe hxle_hi
          have hlo_sub := signVecSupp_subset_of_signVecLe (hlo_E x hx)
          have hxdiff : (signVecSupp u_hi \ signVecSupp x).card = 1 := by
            rw [Finset.card_sdiff_of_subset hsub_x, hu_hic, hxc]; omega
          obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hxdiff
          have hi_in : i ∈ signVecSupp u_hi \ signVecSupp u_lo := by
            have := hi_eq ▸ Finset.mem_singleton_self i
            exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp this).1,
              fun hlo ↦ (Finset.mem_sdiff.mp this).2 (hlo_sub hlo)⟩
          have hx_upd : x = Function.update u_hi i 0 := by
            ext j
            by_cases hji : j = i
            · subst hji
              have hjnx : j ∉ signVecSupp x :=
                (Finset.mem_sdiff.mp (hi_eq ▸ Finset.mem_singleton_self j)).2
              simp only [signVecSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hjnx
              simp [hjnx]
            · rw [Function.update_of_ne hji]
              by_cases hjhi : j ∈ signVecSupp u_hi
              · have hjx : j ∈ signVecSupp x := by_contra fun hnjx ↦ hji (Finset.mem_singleton.mp
                  (hi_eq ▸ Finset.mem_sdiff.mpr ⟨hjhi, hnjx⟩))
                exact (hxle_hi j (Finset.mem_filter.mp hjx).2).symm
              · have hjnx : j ∉ signVecSupp x := fun h ↦ hjhi (hsub_x h)
                simp only [signVecSupp, Finset.mem_filter, Finset.mem_univ, true_and,
                  not_not] at hjhi hjnx
                rw [hjhi, hjnx]
          rw [hdiff_eq, Finset.mem_insert, Finset.mem_singleton] at hi_in
          rcases hi_in with rfl | rfl
          · exact Or.inr hx_upd
          · exact Or.inl hx_upd
        rw [hE_eq, Finset.card_pair hx12]
      · have hs_eq' : s = m + 1 := by omega
        have hmpos : 1 ≤ m := by_contra fun h0 ↦ by
          have hm0 : m = 0 := by omega
          subst hm0; exact hsubB (by simp [Finset.card_eq_zero.mp hT.2.1])
        obtain ⟨u_lo, hu_loT, hu_loc⟩ := Finset.mem_image.mp
          (hmem_M m (Finset.mem_Icc.mpr ⟨hmpos, by omega⟩) (by omega))
        have hT_le_lo : ∀ t ∈ T, signVecLe t u_lo := fun t ht ↦ by
          have htc := Finset.mem_Icc.mp
            (chain_supp_subset_Icc hm hTB (Finset.mem_image_of_mem _ ht))
          have hne : (signVecSupp t).card ≠ m + 1 :=
            fun h ↦ hs_not (hs_eq' ▸ h ▸ Finset.mem_image_of_mem _ ht)
          exact chain_le_of_card_le hT ht hu_loT (by omega)
        have hu_loH := mem_H_iff.mp (hT.1 hu_loT)
        have hu_lo_nB : u_lo ∉ B n m := fun huB ↦ hsubB fun t ht ↦ by
          refine mem_B_iff.mpr ⟨fun i hi ↦ by_contra fun hnz ↦ ?_, (mem_H_iff.mp (hT.1 ht)).2.1⟩
          have := hT_le_lo t ht i hnz; have := (mem_B_iff.mp huB).1 i hi; simp_all
        have hu_lo_m : u_lo ⟨m, hm⟩ = 1 := by
          have hnz : u_lo ⟨m, hm⟩ ≠ 0 := fun hz ↦ hu_lo_nB (mem_B_iff.mpr ⟨fun i hi ↦ by
            by_cases him : i.1 = m
            · exact (Fin.ext him : i = ⟨m, hm⟩) ▸ hz
            · exact hu_loH.1 i (by omega), hu_loH.2.1⟩)
          rcases SignType.trichotomy (u_lo ⟨m, hm⟩) with h | h | h
          · exact absurd h (hu_loH.2.2 ⟨m, hm⟩ rfl)
          · exact absurd h hnz
          · exact h
        let M_set : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < m + 1
        have hM_card' : M_set.card = m + 1 := card_filter_lt_fin hm
        have hlo_subM : signVecSupp u_lo ⊆ M_set := inSubcube_iff_supp_subset.mp hu_loH.1
        have hdiff1 : (M_set \ signVecSupp u_lo).card = 1 := by
          rw [Finset.card_sdiff_of_subset hlo_subM, hM_card', hu_loc]; omega
        obtain ⟨j₀, hj₀_eq⟩ := Finset.card_eq_one.mp hdiff1
        have hj₀M := (Finset.mem_sdiff.mp (hj₀_eq ▸ Finset.mem_singleton_self j₀)).1
        have hj₀_nlo := (Finset.mem_sdiff.mp (hj₀_eq ▸ Finset.mem_singleton_self j₀)).2
        have hj₀_ne : j₀ ≠ ⟨m, hm⟩ := fun h ↦ hj₀_nlo (by
          rw [h, signVecSupp, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by simp [hu_lo_m]⟩)
        have hmem_sgn : ∀ sgn : SignType, sgn ≠ 0 → Function.update u_lo j₀ sgn ∈ E :=
          fun sgn hsgn ↦ by
          let x := Function.update u_lo j₀ sgn
          have hle_lx : signVecLe u_lo x := fun i hi ↦ by
            have hij : i ≠ j₀ := fun h ↦
              hj₀_nlo (by subst h; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
            exact Function.update_of_ne hij _ _
          have hsupp_x : signVecSupp x = insert j₀ (signVecSupp u_lo) := by
            ext i; simp only [signVecSupp, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, x]
            by_cases hij : i = j₀
            · subst hij; simp [hsgn]
            · simp [hij]
          have hxc : (signVecSupp x).card = m + 1 := by
            rw [hsupp_x, Finset.card_insert_of_notMem hj₀_nlo, hu_loc]
          refine Finset.mem_filter.mpr ⟨mem_H_iff.mpr ⟨fun i hi ↦ ?_,
            signVecSupp_nonempty_iff.mp (Finset.card_pos.mp (by rw [hxc]; omega)), fun i hi ↦ ?_⟩,
            fun hxT ↦ hs_not (hs_eq' ▸ hxc ▸ Finset.mem_image_of_mem _ hxT),
            fun t ht ↦ Or.inr (signVecLe_trans (hT_le_lo t ht) hle_lx)⟩
          · have hij : i ≠ j₀ := Fin.ne_of_val_ne (by have := (Finset.mem_filter.mp hj₀M).2; omega)
            rw [Function.update_of_ne hij, hu_loH.1 i hi]
          · have hmk : i = ⟨m, hm⟩ := Fin.ext hi; subst hmk
            rw [Function.update_of_ne hj₀_ne.symm, hu_lo_m]; decide
        let x₁ := Function.update u_lo j₀ (1 : SignType)
        let x₂ := Function.update u_lo j₀ (-1 : SignType)
        have hx₁E : x₁ ∈ E := hmem_sgn 1 (by decide)
        have hx₂E : x₂ ∈ E := hmem_sgn (-1) (by decide)
        have hx12 : x₁ ≠ x₂ := fun h ↦ by have := congrFun h j₀; simp [x₁, x₂] at this
        have hE_eq : E = {x₁, x₂} := by
          ext x; rw [Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun hx ↦ ?_, by rintro (rfl | rfl); exacts [hx₁E, hx₂E]⟩
          have hxc := hx_supp x hx
          have hxH := mem_H_iff.mp (Finset.mem_filter.mp hx).1
          have hxsupp : signVecSupp x = M_set :=
            Finset.eq_of_subset_of_card_le (inSubcube_iff_supp_subset.mp hxH.1)
              (by rw [hxc, hs_eq', hM_card'])
          have hle_lx : signVecLe u_lo x := by
            rcases (Finset.mem_filter.mp hx).2.2 u_lo hu_loT with h1 | h2
            · exfalso; have h1c := Finset.card_le_card (signVecSupp_subset_of_signVecLe h1)
              rw [hxc, hs_eq', hu_loc] at h1c; omega
            · exact h2
          have hj₀_supp : j₀ ∈ signVecSupp x := hxsupp ▸ hj₀M
          have hj₀_nz : x j₀ ≠ 0 := (Finset.mem_filter.mp hj₀_supp).2
          have hupd : ∀ sgn : SignType, x j₀ = sgn → x = Function.update u_lo j₀ sgn :=
            fun sgn hsgn ↦ by
            ext i
            by_cases hij : i = j₀
            · subst hij; simp [hsgn]
            · rw [Function.update_of_ne hij]
              by_cases hiM : i ∈ M_set
              · have hilo : i ∈ signVecSupp u_lo := by_contra fun hnlo ↦ hij
                  (Finset.mem_singleton.mp (hj₀_eq ▸ Finset.mem_sdiff.mpr ⟨hiM, hnlo⟩))
                exact hle_lx i (Finset.mem_filter.mp hilo).2
              · have hinlo : i ∉ signVecSupp u_lo := fun h ↦ hiM (hlo_subM h)
                have hinx : i ∉ signVecSupp x := hxsupp ▸ hiM
                simp only [signVecSupp, Finset.mem_filter, Finset.mem_univ, true_and,
                  not_not] at hinlo hinx
                rw [hinx, hinlo]
          rcases SignType.trichotomy (x j₀) with h | h | h
          · exact Or.inr (hupd (-1) h)
          · exact absurd h hj₀_nz
          · exact Or.inl (hupd 1 h)
        rw [hE_eq, Finset.card_pair hx12]
    change (E.card : ZMod 2) = 0; rw [hE2]; decide

private lemma sum_ite_zmod {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    ∑ x ∈ s, (if p x then (1 : ZMod 2) else 0) = ((s.filter p).card : ZMod 2) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    by_cases hpa : p a <;> simp [Finset.filter_insert, ha, hpa, ih, add_comm]

private lemma card_chain_B_zmod_eq_one {n : ℕ} {l : (Fin n → SignType) → ℤ}
    (hl0 : ∀ u ≠ 0, l u ≠ 0) (hl_anti : ∀ u ≠ 0, l (-u) = -l u)
    (h_no_comp : ∀ u v : Fin n → SignType, u ≠ 0 → v ≠ 0 → signVecLe u v → l u ≠ -l v) :
    ∀ m ≤ n, (((Finset.univ.filter fun C : Finset (Fin n → SignType) ↦
      IsChain (B n m) m C ∧ IsPosAlt l C).card : ℕ) : ZMod 2) = 1
  | 0, _ => by
    have hflt : (Finset.univ.filter fun C : Finset (Fin n → SignType) ↦
        IsChain (B n 0) 0 C ∧ IsPosAlt l C) = {∅} := by
      ext C; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨hC, _⟩ ↦ Finset.card_eq_zero.mp hC.2.1, fun h ↦ h ▸
        ⟨⟨Finset.empty_subset _, Finset.card_empty, fun _ hx ↦ absurd hx (Finset.notMem_empty _)⟩,
          isPosAlt_empty l⟩⟩
    rw [hflt, Finset.card_singleton]; rfl
  | m + 1, hm => by
    have hmn : m < n := Nat.lt_of_succ_le hm
    have ih := card_chain_B_zmod_eq_one hl0 hl_anti h_no_comp m hmn.le
    let ChainsH1 : Finset (Finset (Fin n → SignType)) :=
      Finset.univ.filter fun C ↦ IsChain (H n m) (m + 1) C
    let ChainsH0 : Finset (Finset (Fin n → SignType)) :=
      Finset.univ.filter fun T ↦ IsChain (H n m) m T
    let f (C T : Finset (Fin n → SignType)) : ZMod 2 := if T ⊆ C ∧ IsPosAlt l T then 1 else 0
    have hlhs : ∑ C ∈ ChainsH1, ∑ T ∈ ChainsH0, f C T =
        (((Finset.univ.filter fun C : Finset (Fin n → SignType) ↦
          IsChain (B n (m + 1)) (m + 1) C ∧ IsPosAlt l C).card : ℕ) : ZMod 2) := by
      have hinner : ∀ C ∈ ChainsH1, ∑ T ∈ ChainsH0, f C T =
          if IsPosAlt l C ∨ IsNegAlt l C then 1 else 0 := fun C hC ↦ by
        have hCH := (Finset.mem_filter.mp hC).2
        have hsum : ∑ T ∈ ChainsH0, f C T = ((ChainsH0.filter fun T ↦ T ⊆ C ∧
          IsPosAlt l T).card : ZMod 2) :=
          sum_ite_zmod ChainsH0 (fun T ↦ T ⊆ C ∧ IsPosAlt l T)
        have hbij : (ChainsH0.filter fun T ↦ T ⊆ C ∧ IsPosAlt l T).card =
            (C.filter fun x ↦ IsPosAlt l (C.erase x)).card := by
          symm
          refine Finset.card_bij (fun x _ ↦ C.erase x) ?_ ?_ ?_
          · intro x hx; rw [Finset.mem_filter] at hx; rw [Finset.mem_filter, Finset.mem_filter]
            exact ⟨⟨Finset.mem_univ _, (Finset.erase_subset x C).trans hCH.1,
              by rw [Finset.card_erase_of_mem hx.1, hCH.2.1]; simp,
              fun u hu v hv ↦ hCH.2.2 u (Finset.mem_of_mem_erase hu)
                v (Finset.mem_of_mem_erase hv)⟩, Finset.erase_subset x C, hx.2⟩
          · intro x₁ hx₁ x₂ hx₂ heq
            rw [Finset.mem_filter] at hx₁ hx₂
            by_contra hne
            have : x₁ ∈ C.erase x₂ := Finset.mem_erase.mpr ⟨hne, hx₁.1⟩
            rw [← heq] at this; exact (Finset.mem_erase.mp this).1 rfl
          · intro T hT; rw [Finset.mem_filter, Finset.mem_filter] at hT
            have hcard1 : (C \ T).card = 1 := by
              rw [Finset.card_sdiff_of_subset hT.2.1, hCH.2.1, hT.1.2.2.1]; omega
            obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
            have hxC := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).1
            have hTeq : C.erase x = T :=
              Finset.eq_of_subset_of_card_le (fun y hy ↦ by_contra fun hnyT ↦
              (Finset.mem_erase.mp hy).1 (Finset.mem_singleton.mp
                (hx ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hy, hnyT⟩)))
              (by rw [Finset.card_erase_of_mem hxC, hCH.2.1, hT.1.2.2.1]; simp)
            exact ⟨x, Finset.mem_filter.mpr ⟨hxC, hTeq.symm ▸ hT.2.2⟩, hTeq⟩
        rw [hsum, hbij]
        refine card_erase_isPosAlt_zmod
          (Finset.card_pos.mp (by rw [hCH.2.1]; omega)) fun x hx y hy ↦ ?_
        have hx0 := (mem_H_iff.mp (hCH.1 hx)).2.1
        have hy0 := (mem_H_iff.mp (hCH.1 hy)).2.1
        rcases hCH.2.2 x hx y hy with hxy | hyx
        · exact h_no_comp x y hx0 hy0 hxy
        · have := h_no_comp y x hy0 hx0 hyx; omega
      rw [Finset.sum_congr rfl hinner, sum_ite_zmod]
      have hflt : (ChainsH1.filter fun C ↦ IsPosAlt l C ∨ IsNegAlt l C) =
          Finset.univ.filter fun C ↦ IsChain (H n m) (m + 1) C ∧ (IsPosAlt l C ∨ IsNegAlt l C) := by
        ext C; simp only [ChainsH1, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hflt, ← card_chain_B_succ_eq_card_chain_H hmn hl0 hl_anti]
    have hrhs : ∑ T ∈ ChainsH0, ∑ C ∈ ChainsH1, f C T = 1 := by
      have hinner : ∀ T ∈ ChainsH0, ∑ C ∈ ChainsH1, f C T =
          if T ⊆ B n m ∧ IsPosAlt l T then 1 else 0 := fun T hT ↦ by
        have hTH := (Finset.mem_filter.mp hT).2
        by_cases hpT : IsPosAlt l T
        · have heq : ∑ C ∈ ChainsH1, f C T = ∑ C ∈ ChainsH1, if T ⊆ C then (1 : ZMod 2) else 0 :=
            Finset.sum_congr rfl fun C _ ↦ by simp [f, hpT]
          have hflt : (ChainsH1.filter fun C ↦ T ⊆ C) =
              Finset.univ.filter fun C ↦ IsChain (H n m) (m + 1) C ∧ T ⊆ C := by
            ext C; simp only [ChainsH1, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [heq, sum_ite_zmod, hflt, card_chain_H_ext_zmod hmn hTH]
          simp [hpT]
        · rw [Finset.sum_eq_zero fun C _ ↦ by simp [f, hpT]]; simp [hpT]
      rw [Finset.sum_congr rfl hinner, sum_ite_zmod]
      have hflt : (ChainsH0.filter fun T ↦ T ⊆ B n m ∧ IsPosAlt l T) =
          Finset.univ.filter fun T ↦ IsChain (B n m) m T ∧ IsPosAlt l T := by
        ext T; simp only [ChainsH0, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hTH, hTB, hpT⟩ ↦ ⟨⟨hTB, hTH.2⟩, hpT⟩,
          fun ⟨hTB, hpT⟩ ↦ ⟨⟨hTB.1.trans B_subset_H, hTB.2⟩, hTB.1, hpT⟩⟩
      rw [hflt, ih]
    rw [← hlhs, Finset.sum_comm, hrhs]

private theorem octahedral_tucker {n : ℕ} (hn : 1 ≤ n) (l : (Fin n → SignType) → ℤ)
    (hl0 : ∀ u ≠ 0, l u ≠ 0) (hl_bdd : ∀ u ≠ 0, (l u).natAbs < n)
    (hl_anti : ∀ u ≠ 0, l (-u) = -l u) :
    ∃ u v : Fin n → SignType, u ≠ 0 ∧ v ≠ 0 ∧ signVecLe u v ∧ l u = -l v := by
  classical
  by_contra hnone; push Not at hnone
  have hcard := card_chain_B_zmod_eq_one hl0 hl_anti hnone n le_rfl
  have hne : (Finset.univ.filter fun C : Finset (Fin n → SignType) ↦
      IsChain (B n n) n C ∧ IsPosAlt l C).Nonempty := by_contra fun hemp ↦ by
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty] at hcard
    exact absurd hcard (by decide)
  obtain ⟨C, hC⟩ := hne
  rcases (Finset.mem_filter.mp hC).2 with ⟨hCB, hpC⟩
  have himg_sub : C.image (fun u ↦ (l u).natAbs) ⊆ Finset.Ico 1 n := fun k hk ↦ by
    obtain ⟨u, huC, rfl⟩ := Finset.mem_image.mp hk
    have hu0 := (mem_B_iff.mp (hCB.1 huC)).2
    exact Finset.mem_Ico.mpr ⟨Int.natAbs_pos.mpr (hl0 u hu0), hl_bdd u hu0⟩
  have hle := Finset.card_le_card himg_sub
  rw [Finset.card_image_of_injOn (fun x hx y hy heq ↦ by_contra fun hxy ↦ hpC.1 x hx y hy hxy heq),
    hCB.2.1, Nat.card_Ico] at hle
  omega

end OctahedralTucker

/-! ### 3. Kneser's Chromatic Lower Bound -/

public section

/-- For `1 ≤ k` and `2 * k ≤ n`, the Kneser graph `KG(Fin n, k)` is not
`(n - 2 * k + 1)`-colorable. -/
theorem not_colorable_kneserGraph_fin {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    ¬ (SimpleGraph.kneserGraph (Fin n) k).Colorable (n - 2 * k + 1) := by
  intro hc; obtain ⟨c⟩ := hc
  let posSupp (v : Fin n → SignType) : Finset (Fin n) := Finset.univ.filter fun i ↦ v i = 1
  let negSupp (v : Fin n → SignType) : Finset (Fin n) := Finset.univ.filter fun i ↦ v i = -1
  let maxColor (S : Finset (Fin n)) : ℕ :=
    (S.powersetCard k).sup fun A ↦ if hA : A.card = k then (c ⟨A, hA⟩).1 + 1 else 0
  let l (v : Fin n → SignType) : ℤ :=
    if hv : v = 0 then 0
    else if (signVecSupp v).card ≤ 2 * k - 2 then
      if v ((signVecSupp v).min' (signVecSupp_nonempty_iff.mpr hv)) = 1 then
        ((signVecSupp v).card : ℤ)
      else -((signVecSupp v).card : ℤ)
    else if maxColor (negSupp v) < maxColor (posSupp v) then
      ((2 * k - 2 + maxColor (posSupp v) : ℕ) : ℤ)
    else -((2 * k - 2 + maxColor (negSupp v) : ℕ) : ℤ)
  have hpos_neg_disj : ∀ v : Fin n → SignType, Disjoint (posSupp v) (negSupp v) := fun v ↦
    Finset.disjoint_left.mpr fun i hp hn' ↦ by
      have h1 := (Finset.mem_filter.mp hp).2
      have h2 := (Finset.mem_filter.mp hn').2
      rw [h1] at h2; exact absurd h2 (by decide)
  have hcard_split : ∀ v : Fin n → SignType,
      (posSupp v).card + (negSupp v).card = (signVecSupp v).card := fun v ↦ by
    rw [← Finset.card_union_of_disjoint (hpos_neg_disj v)]
    congr 1; ext i
    simp only [posSupp, negSupp, signVecSupp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    rcases SignType.trichotomy (v i) with h | h | h <;> simp [h]
  have hmax_le : ∀ S : Finset (Fin n), maxColor S ≤ n - 2 * k + 1 := fun S ↦
    Finset.sup_le fun A _ ↦ by
      split_ifs with hA
      · have := (c ⟨A, hA⟩).isLt; omega
      · omega
  have hmax_pos : ∀ {S : Finset (Fin n)}, k ≤ S.card → 0 < maxColor S := fun {S} hS ↦ by
    obtain ⟨A, hAS, hAc⟩ := Finset.exists_subset_card_eq hS
    have hle : (c ⟨A, hAc⟩).1 + 1 ≤ maxColor S := by
      calc (c ⟨A, hAc⟩).1 + 1 = if hB : A.card = k then (c ⟨A, hB⟩).1 + 1 else 0 := by simp [hAc]
        _ ≤ maxColor S :=
          Finset.le_sup (f := fun B ↦ if hB : B.card = k then (c ⟨B, hB⟩).1 + 1 else 0)
            (Finset.mem_powersetCard.mpr ⟨hAS, hAc⟩)
    omega
  have hmax_witness : ∀ {S : Finset (Fin n)}, 0 < maxColor S →
      ∃ A ⊆ S, ∃ hA : A.card = k, (c ⟨A, hA⟩).1 + 1 = maxColor S := fun {S} hpos ↦ by
    have hne : (S.powersetCard k).Nonempty := by_contra fun hemp ↦ by
      dsimp only [maxColor] at hpos
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at hpos
      simp at hpos
    obtain ⟨A, hAm, hAeq⟩ := Finset.exists_mem_eq_sup (S.powersetCard k) hne
      (fun B ↦ if hB : B.card = k then (c ⟨B, hB⟩).1 + 1 else 0)
    have hAS := (Finset.mem_powersetCard.mp hAm).1
    have hAc := (Finset.mem_powersetCard.mp hAm).2
    exact ⟨A, hAS, hAc, by simpa [hAc] using hAeq.symm⟩
  have hmax_disj_ne : ∀ {S T : Finset (Fin n)}, Disjoint S T → 0 < maxColor S →
      maxColor S ≠ maxColor T := fun hST hSpos heq ↦ by
    obtain ⟨A, hAS, hAc, hcA⟩ := hmax_witness hSpos
    obtain ⟨B, hBT, hBc, hcB⟩ := hmax_witness (heq ▸ hSpos)
    have hadj : (SimpleGraph.kneserGraph (Fin n) k).Adj ⟨A, hAc⟩ ⟨B, hBc⟩ :=
      (SimpleGraph.kneserGraph_adj_iff_disjoint hk ⟨A, hAc⟩ ⟨B, hBc⟩).mpr (hST.mono hAS hBT)
    exact c.valid hadj (Fin.ext (by omega))
  have hpos_neg_ne : ∀ v : Fin n → SignType, 2 * k - 1 ≤ (signVecSupp v).card →
      maxColor (posSupp v) ≠ maxColor (negSupp v) := fun v hv ↦ by
    have hsum := hcard_split v
    by_cases hp : k ≤ (posSupp v).card
    · exact hmax_disj_ne (hpos_neg_disj v) (hmax_pos hp)
    · exact (hmax_disj_ne (hpos_neg_disj v).symm (hmax_pos (by omega))).symm
  have hpos_neg_neg : ∀ v : Fin n → SignType, posSupp (-v) = negSupp v ∧ negSupp (-v) = posSupp v :=
    fun v ↦ ⟨by ext i; simp [posSupp, negSupp, neg_eq_iff_eq_neg],
      by ext i; simp [posSupp, negSupp, neg_eq_iff_eq_neg]⟩
  have hl_nz : ∀ {v : Fin n → SignType} (hv : v ≠ 0), l v =
      if (signVecSupp v).card ≤ 2 * k - 2 then
        if v ((signVecSupp v).min' (signVecSupp_nonempty_iff.mpr hv)) = 1 then
          ((signVecSupp v).card : ℤ)
        else -((signVecSupp v).card : ℤ)
      else if maxColor (negSupp v) < maxColor (posSupp v) then
        ((2 * k - 2 + maxColor (posSupp v) : ℕ) : ℤ)
      else -((2 * k - 2 + maxColor (negSupp v) : ℕ) : ℤ) := fun hv ↦ by
    dsimp only [l]; simp only [hv, ↓reduceDIte]
  have hl0 : ∀ v ≠ 0, l v ≠ 0 := fun v hv ↦ by
    rw [hl_nz hv]
    split_ifs with h1 h2
    · have := Finset.card_pos.mpr (signVecSupp_nonempty_iff.mpr hv); omega
    · have := Finset.card_pos.mpr (signVecSupp_nonempty_iff.mpr hv); omega
    · have hsum := hcard_split v
      have hp : 0 < maxColor (posSupp v) := by
        by_cases h : k ≤ (posSupp v).card
        · exact hmax_pos h
        · have := hmax_pos (by omega : k ≤ (negSupp v).card); omega
      omega
    · have hsum := hcard_split v
      have hn' : 0 < maxColor (negSupp v) := by
        by_cases h : k ≤ (negSupp v).card
        · exact hmax_pos h
        · have := hmax_pos (by omega : k ≤ (posSupp v).card); omega
      omega
  have hl_bdd : ∀ v ≠ 0, (l v).natAbs < n := fun v hv ↦ by
    rw [hl_nz hv]; split_ifs
    · omega
    · omega
    · have := hmax_le (posSupp v); omega
    · have := hmax_le (negSupp v); omega
  have hl_anti : ∀ v ≠ 0, l (-v) = -l v := fun v hv ↦ by
    have hnv : -v ≠ 0 := fun h ↦ hv (by simpa using congrArg Neg.neg h)
    have hsupp_neg : signVecSupp (-v) = signVecSupp v := by ext i; simp [signVecSupp]
    have hcard_neg : (signVecSupp (-v)).card = (signVecSupp v).card :=
      congrArg Finset.card hsupp_neg
    rw [hl_nz hnv, hl_nz hv, hcard_neg]
    by_cases hsmall : (signVecSupp v).card ≤ 2 * k - 2
    · simp only [hsmall, ↓reduceIte]
      have hmin : (signVecSupp (-v)).min' (signVecSupp_nonempty_iff.mpr hnv) =
          (signVecSupp v).min' (signVecSupp_nonempty_iff.mpr hv) := by congr 1
      rw [hmin]
      let i₀ := (signVecSupp v).min' (signVecSupp_nonempty_iff.mpr hv)
      have hi0_mem : i₀ ∈ signVecSupp v :=
        Finset.min'_mem (signVecSupp v) (signVecSupp_nonempty_iff.mpr hv)
      have hi0 : v i₀ ≠ 0 := (Finset.mem_filter.mp hi0_mem).2
      rcases SignType.trichotomy (v i₀) with h | h | h
      · have h1 : (-v) i₀ = 1 := by simp [i₀, h]
        have h2 : ¬ v i₀ = 1 := by simp [h]
        dsimp only [i₀] at h1 h2
        simp only [h1, h2, ↓reduceIte, neg_neg]
      · exact absurd h hi0
      · have h1 : ¬ (-v) i₀ = 1 := by simp [i₀, h]
        have h2 : v i₀ = 1 := h
        dsimp only [i₀] at h1 h2
        simp only [h1, h2, ↓reduceIte]
    · simp only [hsmall, ↓reduceIte, (hpos_neg_neg v).1, (hpos_neg_neg v).2]
      have hne := hpos_neg_ne v (by omega)
      rcases lt_trichotomy (maxColor (negSupp v)) (maxColor (posSupp v)) with hlt | heq | hgt
      · have hngt : ¬ maxColor (posSupp v) < maxColor (negSupp v) := not_lt_of_gt hlt
        simp [hlt, hngt]
      · exact absurd heq.symm hne
      · have hnlt : ¬ maxColor (negSupp v) < maxColor (posSupp v) := not_lt_of_gt hgt
        simp [hgt, hnlt]
  obtain ⟨u, v, hu0, hv0, huv, hl_eq⟩ := octahedral_tucker (by omega) l hl0 hl_bdd hl_anti
  have habs_eq : (l u).natAbs = (l v).natAbs := by rw [hl_eq, Int.natAbs_neg]
  have hpos_sub : posSupp u ⊆ posSupp v := fun i hi ↦ by
    simp only [posSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [huv i (by simp [hi]), hi]
  have hneg_sub : negSupp u ⊆ negSupp v := fun i hi ↦ by
    simp only [negSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [huv i (by simp [hi]), hi]
  by_cases hu_small : (signVecSupp u).card ≤ 2 * k - 2 <;>
    by_cases hv_small : (signVecSupp v).card ≤ 2 * k - 2
  · have huc : (l u).natAbs = (signVecSupp u).card := by
      rw [hl_nz hu0]; simp only [hu_small, ↓reduceIte]; split_ifs <;> simp
    have hvc : (l v).natAbs = (signVecSupp v).card := by
      rw [hl_nz hv0]; simp only [hv_small, ↓reduceIte]; split_ifs <;> simp
    have heq : u = v := eq_of_signVecLe_of_card_eq huv (by omega)
    rw [heq] at hl_eq; exact hl0 v hv0 (by omega)
  · have huc : (l u).natAbs ≤ 2 * k - 2 := by
      rw [hl_nz hu0]; simp only [hu_small, ↓reduceIte]; split_ifs <;> simp [hu_small]
    have hvc : 2 * k - 1 ≤ (l v).natAbs := by
      rw [hl_nz hv0]; simp only [hv_small, ↓reduceIte]; have hsum := hcard_split v
      split_ifs
      · have hp : 0 < maxColor (posSupp v) := by
          by_cases h : k ≤ (posSupp v).card
          · exact hmax_pos h
          · have := hmax_pos (by omega : k ≤ (negSupp v).card); omega
        omega
      · have hn' : 0 < maxColor (negSupp v) := by
          by_cases h : k ≤ (negSupp v).card
          · exact hmax_pos h
          · have := hmax_pos (by omega : k ≤ (posSupp v).card); omega
        omega
    omega
  · have hsub := Finset.card_le_card (signVecSupp_subset_of_signVecLe huv); omega
  · rcases lt_or_gt_of_ne (hl0 u hu0) with hlu | hlu
    · have hlv : 0 < l v := by omega
      have ha_neg : l u = -((2 * k - 2 + maxColor (negSupp u) : ℕ) : ℤ) := by
        rw [hl_nz hu0] at hlu ⊢; simp only [hu_small, ↓reduceIte] at hlu ⊢
        split_ifs at hlu ⊢ <;> [omega; rfl]
      have hb_pos : maxColor (negSupp v) < maxColor (posSupp v) ∧
          l v = ((2 * k - 2 + maxColor (posSupp v) : ℕ) : ℤ) := by
        rw [hl_nz hv0] at hlv ⊢; simp only [hv_small, ↓reduceIte] at hlv ⊢
        split_ifs at hlv ⊢ with hlt; exacts [⟨hlt, rfl⟩, by omega]
      have hmeq : maxColor (negSupp u) = maxColor (posSupp v) := by
        rw [ha_neg, hb_pos.2] at hl_eq; omega
      exact hmax_disj_ne ((hpos_neg_disj v).symm.mono_left hneg_sub) (by omega) hmeq
    · have hlv : l v < 0 := by omega
      have ha_pos : maxColor (negSupp u) < maxColor (posSupp u) ∧
          l u = ((2 * k - 2 + maxColor (posSupp u) : ℕ) : ℤ) := by
        rw [hl_nz hu0] at hlu ⊢; simp only [hu_small, ↓reduceIte] at hlu ⊢
        split_ifs at hlu ⊢ with hlt; exacts [⟨hlt, rfl⟩, by omega]
      have hb_neg : l v = -((2 * k - 2 + maxColor (negSupp v) : ℕ) : ℤ) := by
        rw [hl_nz hv0] at hlv ⊢; simp only [hv_small, ↓reduceIte] at hlv ⊢
        split_ifs at hlv ⊢ <;> [omega; rfl]
      have hmeq : maxColor (posSupp u) = maxColor (negSupp v) := by
        rw [ha_pos.2, hb_neg] at hl_eq; omega
      exact hmax_disj_ne ((hpos_neg_disj v).mono_left hpos_sub) (by omega) hmeq

/-- For `1 ≤ k` and `2 * k ≤ n`, the chromatic number of `KG(Fin n, k)` is at least
`n - 2 * k + 2`. -/
theorem le_chromaticNumber_kneserGraph_fin {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    ((n - 2 * k + 2 : ℕ) : ℕ∞) ≤ (SimpleGraph.kneserGraph (Fin n) k).chromaticNumber := by
  rw [SimpleGraph.le_chromaticNumber_iff_colorable]
  intro m hm
  by_contra! hlt
  have hle : m ≤ n - 2 * k + 1 := by omega
  exact not_colorable_kneserGraph_fin hk hn (hm.mono hle)

end

end Papers.arxiv_2208_06858
