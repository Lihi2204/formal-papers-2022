module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Ascoli, Justin Cheigh, Guilherme Zeus
   Dantas e Moura, Ryan Jeong, Andrew Keisling, Astrid Lilly, Steven J. Miller, Prakod
   Ngamlamai, Matthew Phang, "Sum and Difference Sets in Generalized Dihedral Groups",
   arXiv:2210.00669, https://arxiv.org/abs/2210.00669. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00669.Defs
public import Papers.arxiv_2210_00669.ExpectationReduction

import Mathlib.Tactic.Ring

/-!
# Cyclic Missing-Sum Probabilities and Two-Set Sum Binomial Identity

Formalization of the cyclic missing-sum lemma (`MSTDpaper.tex` lines 723–731, including a
counterexample to the line-726 typographical error and the sharp repaired statement), Lemma
`lem:cyclic_two_set_missing_sum`, and the binomial identity (Eq. 995) of `arXiv:2210.00669` on
canonical `Mathlib` and `TauCeti` carriers under standard Lean axioms.

## Main declarations

* `even_val_iff_exists_add_self`: characterization of doubles in `ZMod n` for even `n`.
* `prob_not_mem_add_self_cyclic`: repaired cyclic missing-sum formula.
* `missingSum_cyclic_L726_counterexample`: refutation of the literal line-726 formula.
* `prob_two_set_not_mem_add_cyclic` (`lem:cyclic_two_set_missing_sum`).
* `sum_choose_mul_choose_sub`: binomial identity `∑ k, n.choose k * (n - k).choose (m - k) =
  2 ^ m * n.choose m`.
-/

public section

namespace Papers.arxiv_2210_00669

open MeasureTheory ProbabilityTheory
open scoped Finset Pointwise

/-! ### 1. Cyclic Missing Sum and Counterexample to L726 Typo -/

section CyclicMissingSum

/-- When `n` is even and `n ≥ 1`, an element `i : ZMod n` is of the form `x + x` if and only
if `i.val` is even. -/
theorem even_val_iff_exists_add_self {n : ℕ} [NeZero n] (hn : Even n) (i : ZMod n) :
    Even i.val ↔ ∃ x : ZMod n, x + x = i := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨(c : ZMod n), ?_⟩
    rw [← Nat.cast_add, ← hc, ZMod.natCast_zmod_val]
  · rintro ⟨x, rfl⟩
    obtain ⟨m, rfl⟩ := hn
    rw [ZMod.val_add]
    have hmod := Nat.div_add_mod (x.val + x.val) (m + m)
    have hmul : (m + m) * ((x.val + x.val) / (m + m)) =
        m * ((x.val + x.val) / (m + m)) + m * ((x.val + x.val) / (m + m)) := by ring
    exact Nat.even_iff.mpr (by omega)

private lemma card_powersetCard_not_mem_add_self_half (n r : ℕ) [NeZero n] (i : ZMod n)
    (T F : Finset (ZMod n))
    (hF : F = Finset.univ.filter fun x : ZMod n ↦ x + x = i)
    (hT : T = Finset.univ.filter fun x : ZMod n ↦ x.val < (i - x).val) :
    2 * #T + #F = n ∧
      #((Finset.univ : Finset (ZMod n)).powersetCard r |>.filter fun S ↦ i ∉ S + S) =
        2 ^ r * (#T).choose r := by
  classical
  have hsub_inj : Function.Injective (fun x : ZMod n ↦ i - x) := sub_right_injective
  have hdisjTF : Disjoint T F := by
    rw [Finset.disjoint_left, hT, hF]
    intro x hxT hxF
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxT hxF
    have heq : (i - x).val = x.val := congrArg ZMod.val (sub_eq_of_eq_add hxF.symm)
    omega
  have hdisjTT : Disjoint T (T.image fun x ↦ i - x) := by
    rw [Finset.disjoint_left]
    intro x hxT hxIm
    obtain ⟨y, hyT, hy⟩ := Finset.mem_image.mp hxIm
    rw [hT] at hxT hyT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxT hyT
    have hx' : x.val = (i - y).val := congrArg ZMod.val hy.symm
    have hy' : (i - x).val = y.val := congrArg ZMod.val (by rw [← hy, sub_sub_cancel])
    omega
  have hdisjImF : Disjoint (T.image fun x ↦ i - x) F := by
    rw [Finset.disjoint_left]
    intro x hxIm hxF
    obtain ⟨y, hyT, rfl⟩ := Finset.mem_image.mp hxIm
    rw [hT] at hyT; rw [hF] at hxF
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hyT hxF
    have heq : y.val = (i - y).val := congrArg ZMod.val (by
      calc y = i - (i - y) := (sub_sub_cancel i y).symm
        _ = i - y := sub_eq_of_eq_add hxF.symm)
    omega
  have huniv : T ∪ (T.image fun x ↦ i - x) ∪ F = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
    rcases lt_trichotomy x.val (i - x).val with hlt | heq | hgt
    · exact Or.inl (Or.inl (hT ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
    · have hxeq : x = i - x := ZMod.val_injective (n := n) heq
      refine Or.inr (hF ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      conv_lhs => rhs; rw [hxeq]
      exact add_sub_cancel x i
    · refine Or.inl (Or.inr ⟨i - x, ?_, sub_sub_cancel i x⟩)
      rw [hT, Finset.mem_filter, sub_sub_cancel]
      exact ⟨Finset.mem_univ _, hgt⟩
  have hcard_part : 2 * #T + #F = n := by
    have hdisjU := Finset.disjoint_union_left.mpr ⟨hdisjTF, hdisjImF⟩
    have hcard := congrArg Finset.card huniv
    rw [Finset.card_union_of_disjoint hdisjU, Finset.card_union_of_disjoint hdisjTT,
      Finset.card_image_of_injective _ hsub_inj, Finset.card_univ, ZMod.card] at hcard
    omega
  refine ⟨hcard_part, ?_⟩
  have hsigma_card :
      #((T.powersetCard r).sigma (fun A ↦ A.powerset)) = 2 ^ r * (#T).choose r := by
    rw [Finset.card_sigma]
    have hconst : ∀ A ∈ T.powersetCard r, #(A.powerset) = 2 ^ r := fun A hA ↦ by
      rw [Finset.card_powerset, (Finset.mem_powersetCard.mp hA).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
    ring
  rw [← hsigma_card]
  refine (Finset.card_bij (fun p _ ↦ p.2 ∪ (p.1 \ p.2).image fun t ↦ i - t) ?_ ?_ ?_).symm
  · intro p hp
    rcases p with ⟨A, C⟩
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powerset] at hp
    rcases hp with ⟨⟨hAT, hAr⟩, hCA⟩
    have hdisj1 : Disjoint C ((A \ C).image fun t ↦ i - t) :=
      Finset.disjoint_left.mpr fun x hxC hxIm ↦ by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxIm
        exact Finset.disjoint_left.mp hdisjTT (hAT (hCA hxC))
          (Finset.mem_image_of_mem _ (hAT (Finset.mem_sdiff.mp hy).1))
    have hcardS : #(C ∪ (A \ C).image fun t ↦ i - t) = r := by
      rw [Finset.card_union_of_disjoint hdisj1, Finset.card_image_of_injective _ hsub_inj]
      have := Finset.card_sdiff_add_card_eq_card hCA; omega
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcardS⟩, ?_⟩
    rw [Finset.mem_add]; rintro ⟨a, ha, b, hb, hab⟩
    rcases Finset.mem_union.mp ha with haC | haIm <;>
      rcases Finset.mem_union.mp hb with hbC | hbIm
    · have haT := hAT (hCA haC); have hbT := hAT (hCA hbC)
      rw [show b = i - a from eq_sub_of_add_eq' hab] at hbT
      exact Finset.disjoint_left.mp hdisjTT hbT (Finset.mem_image_of_mem _ haT)
    · obtain ⟨y, hyAC, rfl⟩ := Finset.mem_image.mp hbIm
      have ha_eq : a = y := by calc a = i - (i - y) := eq_sub_of_add_eq hab
        _ = y := sub_sub_cancel i y
      exact (Finset.mem_sdiff.mp hyAC).2 (ha_eq ▸ haC)
    · obtain ⟨x, hxAC, rfl⟩ := Finset.mem_image.mp haIm
      have hb_eq : b = x := by calc b = i - (i - x) := eq_sub_of_add_eq' hab
        _ = x := sub_sub_cancel i x
      exact (Finset.mem_sdiff.mp hxAC).2 (hb_eq ▸ hbC)
    · obtain ⟨x, hxAC, rfl⟩ := Finset.mem_image.mp haIm
      obtain ⟨y, hyAC, rfl⟩ := Finset.mem_image.mp hbIm
      have hxy : x = i - y := by
        calc x = i - (i - x) := (sub_sub_cancel i x).symm
          _ = i - y := sub_eq_of_eq_add' hab.symm
      have hxT := hAT (Finset.mem_sdiff.mp hxAC).1
      rw [hxy] at hxT
      exact Finset.disjoint_left.mp hdisjTT hxT
        (Finset.mem_image_of_mem _ (hAT (Finset.mem_sdiff.mp hyAC).1))
  · rintro ⟨A₁, C₁⟩ hp₁ ⟨A₂, C₂⟩ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powerset] at hp₁ hp₂
    dsimp only at heq
    have hd1 : Disjoint T ((A₁ \ C₁).image fun t ↦ i - t) :=
      hdisjTT.mono_right (Finset.image_subset_image (Finset.sdiff_subset.trans hp₁.1.1))
    have hd2 : Disjoint T ((A₂ \ C₂).image fun t ↦ i - t) :=
      hdisjTT.mono_right (Finset.image_subset_image (Finset.sdiff_subset.trans hp₂.1.1))
    have hC : C₁ = C₂ := by
      have h1 : (C₁ ∪ (A₁ \ C₁).image fun t ↦ i - t) ∩ T = C₁ := by
        rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hd1.symm,
          Finset.union_empty, Finset.inter_eq_left.mpr (hp₁.2.trans hp₁.1.1)]
      have h2 : (C₂ ∪ (A₂ \ C₂).image fun t ↦ i - t) ∩ T = C₂ := by
        rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hd2.symm,
          Finset.union_empty, Finset.inter_eq_left.mpr (hp₂.2.trans hp₂.1.1)]
      rw [← h1, heq, h2]
    have hSD : A₁ \ C₁ = A₂ \ C₂ := by
      have h1 : (C₁ ∪ (A₁ \ C₁).image fun t ↦ i - t) \ T = (A₁ \ C₁).image fun t ↦ i - t := by
        rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr (hp₁.2.trans hp₁.1.1),
          Finset.empty_union, hd1.symm.sdiff_eq_left]
      have h2 : (C₂ ∪ (A₂ \ C₂).image fun t ↦ i - t) \ T = (A₂ \ C₂).image fun t ↦ i - t := by
        rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr (hp₂.2.trans hp₂.1.1),
          Finset.empty_union, hd2.symm.sdiff_eq_left]
      have him : ((A₁ \ C₁).image fun t ↦ i - t) = ((A₂ \ C₂).image fun t ↦ i - t) := by
        rw [← h1, heq, h2]
      ext x
      have hx : i - x ∈ (A₁ \ C₁).image (fun t ↦ i - t) ↔
          i - x ∈ (A₂ \ C₂).image (fun t ↦ i - t) := by rw [him]
      simpa [hsub_inj.eq_iff] using hx
    have hA : A₁ = A₂ := by
      rw [← Finset.sdiff_union_of_subset hp₁.2, ← Finset.sdiff_union_of_subset hp₂.2, hSD, hC]
    exact Sigma.ext hA (heq_of_eq hC)
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    rcases hS with ⟨⟨_, hSr⟩, hiS⟩
    let C := S ∩ T; let A := C ∪ (S \ T).image (fun x ↦ i - x)
    have hST_sub : (S \ T).image (fun x ↦ i - x) ⊆ T := by
      intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hxS, hxT⟩ := Finset.mem_sdiff.mp hx
      have hxU : x ∈ (T ∪ (T.image fun t ↦ i - t)) ∪ F := huniv ▸ Finset.mem_univ x
      rcases Finset.mem_union.mp hxU with hx12 | hxF
      · rcases Finset.mem_union.mp hx12 with hxT' | hxIm
        · exact absurd hxT' hxT
        · obtain ⟨t, htT, htx⟩ := Finset.mem_image.mp hxIm; rwa [← htx, sub_sub_cancel]
      · rw [hF, Finset.mem_filter] at hxF
        exact absurd (Finset.mem_add.mpr ⟨x, hxS, x, hxS, hxF.2⟩) hiS
    have hAT : A ⊆ T := Finset.union_subset Finset.inter_subset_right hST_sub
    have hdisjCA : Disjoint C ((S \ T).image fun x ↦ i - x) := by
      rw [Finset.disjoint_left]; intro t htC htIm
      obtain ⟨x, hxST, htx⟩ := Finset.mem_image.mp htIm
      exact hiS (Finset.mem_add.mpr ⟨t, (Finset.mem_inter.mp htC).1,
        x, (Finset.mem_sdiff.mp hxST).1, by rw [← htx, sub_add_cancel]⟩)
    have hAr : #A = r := by
      have hcard_S := Finset.card_inter_add_card_sdiff S T
      rw [Finset.card_union_of_disjoint hdisjCA, Finset.card_image_of_injective _ hsub_inj]
      dsimp only [C]; omega
    refine ⟨⟨A, C⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨hAT, hAr⟩,
      Finset.mem_powerset.mpr Finset.subset_union_left⟩, ?_⟩
    dsimp only
    rw [Finset.union_sdiff_cancel_left hdisjCA]
    have him : (((S \ T).image fun x ↦ i - x).image fun t ↦ i - t) = S \ T := by ext x; simp
    rw [him]; ext x; by_cases hx : x ∈ T <;> simp [C]

private lemma card_add_self_eq_filter {n : ℕ} [NeZero n] (i : ZMod n) :
    #(Finset.univ.filter fun x : ZMod n ↦ x + x = i) =
      if Even n then (if Even i.val then 2 else 0) else 1 := by
  have hn_pos : 0 < n := NeZero.pos n
  by_cases hn : Even n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h]
    by_cases hi : Even i.val
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
      rcases hn with ⟨h, hh⟩; rcases hi with ⟨c, hc⟩
      have hc_lt : c < h := by have := i.val_lt; omega
      have hne : (c : ZMod n) ≠ ((c + h : ℕ) : ZMod n) := by
        intro heq; have hval := congrArg ZMod.val heq
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at hval
        omega
      have hset : (Finset.univ.filter fun x : ZMod n ↦ x + x = i) =
          {(c : ZMod n), ((c + h : ℕ) : ZMod n)} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hx
          have hxv : (x.val + x.val) % n = i.val := by rw [← ZMod.val_add, hx]
          have hlt2n : x.val + x.val < 2 * n := by have := x.val_lt; omega
          by_cases hlt : x.val + x.val < n
          · rw [Nat.mod_eq_of_lt hlt] at hxv
            left; apply ZMod.val_injective; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
            omega
          · have hsub : (x.val + x.val) % n = x.val + x.val - n := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hsub] at hxv
            right; apply ZMod.val_injective; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
            omega
        · rintro (rfl | rfl)
          · rw [← Nat.cast_add, ← hc, ZMod.natCast_zmod_val]
          · rw [← Nat.cast_add, show c + h + (c + h) = i.val + n by omega,
              Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
      rw [hset, Finset.card_pair hne]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      exact fun x _ hx ↦ hi ((even_val_iff_exists_add_self hn i).mpr ⟨x, hx⟩)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    rcases Nat.not_even_iff_odd.mp hn with ⟨m, hm⟩
    let k : ℕ := m + 1
    have h2k : ((2 * k : ℕ) : ZMod n) = 1 := by
      rw [show 2 * k = n + 1 by omega, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
    have hset : (Finset.univ.filter fun x : ZMod n ↦ x + x = i) = {(k : ZMod n) * i} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hx
        have hmul : ((2 * k : ℕ) : ZMod n) * x = (k : ZMod n) * i := by
          calc ((2 * k : ℕ) : ZMod n) * x = (k : ZMod n) * (x + x) := by push_cast; ring
            _ = (k : ZMod n) * i := by rw [hx]
        rwa [h2k, one_mul] at hmul
      · rintro rfl
        calc (k : ZMod n) * i + (k : ZMod n) * i = ((2 * k : ℕ) : ZMod n) * i := by
              push_cast; ring
          _ = i := by rw [h2k, one_mul]
    rw [hset, Finset.card_singleton]

/-- Repaired **Cyclic Missing Sum Lemma** (L723–730, fixing the L726 `choose ... k` typo to
`choose ... r`): proportion of `r`-element subsets `S ⊆ ZMod n` with `i ∉ S + S`. -/
theorem prob_not_mem_add_self_cyclic (n r : ℕ) [NeZero n] (i : ZMod n) :
    (uniformOn (((Finset.univ : Finset (ZMod n)).powersetCard r :
        Finset (Finset (ZMod n))) : Set (Finset (ZMod n)))).real {S | i ∉ S + S} =
      if Even n then
        if Even i.val then (2 ^ r * (n / 2 - 1).choose r : ℝ) / (n.choose r : ℝ)
        else (2 ^ r * (n / 2).choose r : ℝ) / (n.choose r : ℝ)
      else (2 ^ r * ((n - 1) / 2).choose r : ℝ) / (n.choose r : ℝ) := by
  classical
  let F := Finset.univ.filter fun x : ZMod n ↦ x + x = i
  let T := Finset.univ.filter fun x : ZMod n ↦ x.val < (i - x).val
  obtain ⟨hsum, hcount⟩ := card_powersetCard_not_mem_add_self_half n r i T F rfl rfl
  have hF := card_add_self_eq_filter i
  rw [uniformOn_finset_real_eq]
  have hcard_u : #((Finset.univ : Finset (ZMod n)).powersetCard r) = n.choose r := by
    rw [Finset.card_powersetCard, Finset.card_univ, ZMod.card]
  have hfilt_eq :
      (@Finset.filter (Finset (ZMod n)) (fun S ↦ i ∉ S + S) (Classical.decPred _)
          ((Finset.univ : Finset (ZMod n)).powersetCard r)) =
        ((Finset.univ : Finset (ZMod n)).powersetCard r).filter (fun S ↦ i ∉ S + S) := by
    ext S; simp
  rw [hcard_u, hfilt_eq, hcount]
  have hT_eq : #T = if Even n then (if Even i.val then n / 2 - 1 else n / 2) else (n - 1) / 2 := by
    rw [hF] at hsum
    by_cases hn : Even n
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h] at hsum ⊢
      by_cases hi : Even i.val
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h] at hsum ⊢; omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi] at hsum ⊢; omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn] at hsum ⊢; omega
  rw [hT_eq]
  split_ifs <;> push_cast <;> rfl

/-- Counterexample refuting the literal L726 formula (`(n/2 - 1).choose k` instead of
`(n/2 - 1).choose (m - k)`): at `n = 4`, `i = 0`, `m = 3`, `k = 1` (`m - k = 2`), the actual
proportion is `0`, whereas the literal L726 expression evaluates to `2 / 3 ≠ 0`. -/
theorem missingSum_cyclic_L726_counterexample :
    (uniformOn (((Finset.univ : Finset (ZMod 4)).powersetCard (3 - 1) :
        Finset (Finset (ZMod 4))) : Set (Finset (ZMod 4)))).real
      {S : Finset (ZMod 4) | (0 : ZMod 4) ∉ S + S} = 0 ∧
      ((2 ^ (3 - 1) * ((4 / 2 - 1).choose 1) : ℝ) / ((4 : ℕ).choose (3 - 1) : ℝ) = 2 / 3) ∧
      (uniformOn (((Finset.univ : Finset (ZMod 4)).powersetCard (3 - 1) :
        Finset (Finset (ZMod 4))) : Set (Finset (ZMod 4)))).real
          {S : Finset (ZMod 4) | (0 : ZMod 4) ∉ S + S} ≠
        (2 ^ (3 - 1) * ((4 / 2 - 1).choose 1) : ℝ) / ((4 : ℕ).choose (3 - 1) : ℝ) := by
  have hact :
      (uniformOn (((Finset.univ : Finset (ZMod 4)).powersetCard (3 - 1) :
          Finset (Finset (ZMod 4))) : Set (Finset (ZMod 4)))).real
        {S : Finset (ZMod 4) | (0 : ZMod 4) ∉ S + S} = 0 := by
    rw [prob_not_mem_add_self_cyclic 4 (3 - 1) 0]
    have h4 : Even (4 : ℕ) := by decide
    simp [h4]
  have hlit :
      (2 ^ (3 - 1) * ((4 / 2 - 1).choose 1) : ℝ) / ((4 : ℕ).choose (3 - 1) : ℝ) = 2 / 3 := by
    rw [show (4 : ℕ).choose (3 - 1) = 6 by decide]
    norm_num
  exact ⟨hact, hlit, by rw [hact, hlit]; norm_num⟩

end CyclicMissingSum

/-! ### 2. Cyclic Two-Set Missing Sum (`lem:cyclic_two_set_missing_sum`) and Eq. 995 -/

section CyclicTwoSetMissingSum

/-- **Lemma `lem:cyclic_two_set_missing_sum`** (L761–770, fixing the L762 `Z_m` typo to
`ZMod n`): for `k ≤ m`, `m - k ≤ n`, `k ≤ n`, and `i : ZMod n`, the proportion of pairs
`(S₁, S₂)` of sizes `m - k` and `k` with `i ∉ S₁ + S₂` equals `(n - k).choose (m - k) /
n.choose (m - k)`. -/
theorem prob_two_set_not_mem_add_cyclic (n m k : ℕ) [NeZero n]
    (_hk : k ≤ m) (_hmk : m - k ≤ n) (hkn : k ≤ n) (i : ZMod n) :
    (uniformOn ((((Finset.univ : Finset (ZMod n)).powersetCard (m - k) ×ˢ
        (Finset.univ : Finset (ZMod n)).powersetCard k :
        Finset (Finset (ZMod n) × Finset (ZMod n))) :
        Set (Finset (ZMod n) × Finset (ZMod n))))).real {p | i ∉ p.1 + p.2} =
      ((n - k).choose (m - k) : ℝ) / (n.choose (m - k) : ℝ) := by
  classical
  rw [uniformOn_finset_real_eq, Finset.card_product, Finset.card_powersetCard,
    Finset.card_powersetCard, Finset.card_univ, ZMod.card]
  let P₁ := (Finset.univ : Finset (ZMod n)).powersetCard (m - k)
  let P₂ := (Finset.univ : Finset (ZMod n)).powersetCard k
  have hbij :
      #(@Finset.filter (Finset (ZMod n) × Finset (ZMod n)) (fun p ↦ i ∉ p.1 + p.2)
          (Classical.decPred _) (P₁ ×ˢ P₂)) =
        #(P₂.sigma fun S₂ ↦
          (Finset.univ \ (S₂.image fun b ↦ i - b)).powersetCard (m - k)) := by
    refine Finset.card_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_
    · rintro ⟨S₁, S₂⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, P₁, P₂, Finset.mem_powersetCard,
        Finset.mem_add] at hp
      rcases hp with ⟨⟨⟨_, h1⟩, ⟨_, h2⟩⟩, hnot⟩
      simp only [Finset.mem_sigma, P₂, Finset.mem_powersetCard, Finset.subset_sdiff,
        Finset.subset_univ, true_and, Finset.disjoint_right, Finset.mem_image]
      refine ⟨h2, ⟨?_, h1⟩⟩
      rintro a ⟨b, hb, rfl⟩ ha
      exact hnot ⟨i - b, ha, b, hb, sub_add_cancel i b⟩
    · rintro ⟨S₁, S₂⟩ _ ⟨T₁, T₂⟩ _ heq
      have hfst : S₂ = T₂ := congrArg Sigma.fst heq
      subst hfst
      have hsnd : S₁ = T₁ := eq_of_heq (Sigma.ext_iff.mp heq).2
      exact Prod.ext hsnd rfl
    · rintro ⟨S₂, S₁⟩ hp
      simp only [Finset.mem_sigma, P₂, Finset.mem_powersetCard, Finset.subset_sdiff,
        Finset.disjoint_right, Finset.mem_image] at hp
      rcases hp with ⟨⟨_, h2⟩, ⟨⟨_, hdisj⟩, h1⟩⟩
      refine ⟨(S₁, S₂), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, P₁, P₂, Finset.mem_powersetCard,
        Finset.mem_add]
      refine ⟨⟨⟨Finset.subset_univ _, h1⟩, ⟨Finset.subset_univ _, h2⟩⟩, ?_⟩
      rintro ⟨a, ha, b, hb, hab⟩
      have ha_eq : a = i - b := eq_sub_of_add_eq hab
      exact hdisj ⟨b, hb, rfl⟩ (ha_eq ▸ ha)
  have hsig :
      #(P₂.sigma fun S₂ ↦
          (Finset.univ \ (S₂.image fun b ↦ i - b)).powersetCard (m - k)) =
        n.choose k * (n - k).choose (m - k) := by
    rw [Finset.card_sigma]
    have hconst : ∀ S₂ ∈ P₂,
        #((Finset.univ \ (S₂.image fun b ↦ i - b)).powersetCard (m - k)) =
          (n - k).choose (m - k) := by
      intro S₂ hS₂
      rw [Finset.mem_powersetCard] at hS₂
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_image_of_injective _ sub_right_injective, Finset.card_univ, ZMod.card, hS₂.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    simp [P₂, Finset.card_powersetCard, ZMod.card]
  rw [hbij, hsig]
  have hk_ne : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  push_cast
  rw [mul_comm (n.choose (m - k) : ℝ) (n.choose k : ℝ), mul_div_mul_left _ _ hk_ne]

/-- Combinatorial identity (Eq. 995): `∑ k ∈ range (m + 1), n.choose k * (n - k).choose (m - k) =
2 ^ m * n.choose m`. -/
theorem sum_choose_mul_choose_sub (n m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), n.choose k * (n - k).choose (m - k) = 2 ^ m * n.choose m := by
  have hcongr :
      ∑ k ∈ Finset.range (m + 1), n.choose k * (n - k).choose (m - k) =
        ∑ k ∈ Finset.range (m + 1), n.choose m * m.choose k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact (Nat.choose_mul (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).symm
  rw [hcongr, ← Finset.mul_sum, Nat.sum_range_choose, mul_comm]

end CyclicTwoSetMissingSum

end Papers.arxiv_2210_00669

end
