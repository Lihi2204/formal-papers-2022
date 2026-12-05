module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Fox, Sammy Luo, Huy Tuan Pham, Yunkun
   Zhou, "Small subsets with large sumset: Beyond the Cauchy–Davenport bound", arXiv:2210.07196,
   https://arxiv.org/abs/2210.07196, DOI: https://doi.org/10.1017/s0963548324000014. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort

import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Order-Embedding Helpers for Integer Cut Selection (`arXiv:2210.07196`)

Order-embedding interval, span, and hole-counting helpers supporting `MediumIntCutSelection`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2210_07196

theorem exists_smallest_min_on_Fin {N : ℕ} (hN : 0 < N) (f : Fin N → ℤ) :
    ∃ j : Fin N, (∀ k : Fin N, f j ≤ f k) ∧ (∀ k : Fin N, k < j → f j < f k) := by
  have huniv : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  let M : ℤ := (Finset.univ.image f).min' (huniv.image f)
  let S : Finset (Fin N) := Finset.univ.filter fun k ↦ f k = M
  have hS : S.Nonempty := by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.min'_mem _ (huniv.image f))
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let j : Fin N := S.min' hS
  have hj_eq : f j = M := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  refine ⟨j, fun k ↦ ?_, fun k hkj ↦ ?_⟩
  · rw [hj_eq]; exact Finset.min'_le _ (f k) (Finset.mem_image_of_mem f (Finset.mem_univ k))
  · have hle : M ≤ f k := Finset.min'_le _ (f k) (Finset.mem_image_of_mem f (Finset.mem_univ k))
    have hne : f k ≠ M := fun heq ↦
      not_lt.mpr (Finset.min'_le S k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, heq⟩)) hkj
    rw [hj_eq]; exact lt_of_le_of_ne hle hne.symm

private lemma card_filter_lt_orderEmb {s : Finset ℤ} {k : ℕ} (h : #s = k) (j : Fin k) :
    #(s.filter (· < s.orderEmbOfFin h j)) = (j : ℕ) := by
  let emb := s.orderEmbOfFin h
  have hsub : s.filter (· < emb j) =
      (Finset.univ.filter fun i : Fin k ↦ (i : ℕ) < (j : ℕ)).image emb := by
    ext y; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hy, hlt⟩ ↦ ?_, fun ⟨i, hi, heq⟩ ↦ ?_⟩
    · have hy_rng : y ∈ Set.range emb :=
        (Finset.range_orderEmbOfFin s h).symm ▸ Finset.mem_coe.mpr hy
      obtain ⟨i, rfl⟩ := hy_rng
      exact ⟨i, Fin.lt_def.mp (emb.lt_iff_lt.mp hlt), rfl⟩
    · rw [← heq]
      exact ⟨Finset.orderEmbOfFin_mem s h i,
        emb.lt_iff_lt.mpr (Fin.lt_def.mpr hi)⟩
  rw [hsub, Finset.card_image_of_injective _ emb.injective]
  have heq : (Finset.univ.filter fun i : Fin k ↦ (i : ℕ) < (j : ℕ)) =
      (Finset.range (j : ℕ)).attach.image fun i ↦
        ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩ := by
    ext ⟨i, hi⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Finset.mem_range, Fin.mk.injEq, Subtype.exists]
    exact ⟨fun hij ↦ ⟨i, hij, rfl⟩, fun ⟨_, hik, h⟩ ↦ h ▸ hik⟩
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)),
    Finset.card_attach, Finset.card_range]

private lemma card_filter_Ico_Fin {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    #(Finset.univ.filter fun t : Fin n ↦ a ≤ (t : ℕ) ∧ (t : ℕ) < b) = b - a := by
  refine (Finset.card_bij (fun (t : Fin n) _ ↦ (t : ℕ) - a) ?_ ?_ ?_).trans
    (Finset.card_range (b - a))
  · intro t ht
    rw [Finset.mem_filter] at ht
    exact Finset.mem_range.mpr (by omega)
  · intro t₁ ht₁ t₂ ht₂ h
    rw [Finset.mem_filter] at ht₁ ht₂
    exact Fin.ext (by omega)
  · intro i hi
    rw [Finset.mem_range] at hi
    refine ⟨⟨a + i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
    dsimp only; omega

theorem card_filter_Icc_Fin {n a b : ℕ} (hab : a ≤ b) (hb : b < n) :
    #(Finset.univ.filter fun t : Fin n ↦ a ≤ (t : ℕ) ∧ (t : ℕ) ≤ b) = b - a + 1 := by
  have heq : (Finset.univ.filter fun t : Fin n ↦ a ≤ (t : ℕ) ∧ (t : ℕ) ≤ b) =
      Finset.univ.filter fun t : Fin n ↦ a ≤ (t : ℕ) ∧ (t : ℕ) < b + 1 := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩
  rw [heq, card_filter_Ico_Fin (by omega) (by omega)]
  omega

private lemma card_filter_Ioc_Fin {n a b : ℕ} (hab : a ≤ b) (hb : b < n) :
    #(Finset.univ.filter fun t : Fin n ↦ a < (t : ℕ) ∧ (t : ℕ) ≤ b) = b - a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hempty : (Finset.univ.filter fun t : Fin n ↦ a < (t : ℕ) ∧ (t : ℕ) ≤ a) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun _ _ ↦ by omega
    rw [hempty, Finset.card_empty, Nat.sub_self]
  have heq : (Finset.univ.filter fun t : Fin n ↦ a < (t : ℕ) ∧ (t : ℕ) ≤ b) =
      Finset.univ.filter fun t : Fin n ↦ a + 1 ≤ (t : ℕ) ∧ (t : ℕ) < b + 1 := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [heq, card_filter_Ico_Fin (by omega) (by omega)]
  omega

theorem orderEmb_nat_step_le {n : ℕ} (emb : Fin n ↪o ℤ) {a b : Fin n}
    (hab : (a : ℕ) ≤ (b : ℕ)) :
    (b : ℕ) - (a : ℕ) ≤ (emb b - emb a).toNat := by
  have hsub : (Finset.univ.filter fun t : Fin n ↦ (a : ℕ) < (t : ℕ) ∧ (t : ℕ) ≤ (b : ℕ)).image
      emb ⊆ Finset.Ioc (emb a) (emb b) := fun z hz ↦ by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_filter] at ht
    exact Finset.mem_Ioc.mpr ⟨emb.strictMono ht.2.1, emb.monotone ht.2.2⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ emb.injective, Int.card_Ioc,
    card_filter_Ioc_Fin hab b.2] at hc
  exact hc

theorem orderEmb_toNat_split {n : ℕ} (emb : Fin n ↪o ℤ) {a b c : Fin n}
    (hab : a ≤ b) (hbc : b ≤ c) :
    (emb c - emb a).toNat = (emb b - emb a).toNat + (emb c - emb b).toNat := by
  have h1 := emb.monotone hab
  have h2 := emb.monotone hbc
  omega

theorem orderEmb_prefix_bound {U U'' : Finset ℤ} {n i_test : ℕ} (hU : #U = n)
    (hU''_sub : U'' ⊆ U) (hU''_ne : U''.Nonempty) (hi : i_test < n) (hlt : n - #U'' < i_test) :
    U''.min' hU''_ne ≤ U.orderEmbOfFin hU ⟨i_test, hi⟩ := by
  by_contra hlt_not; push Not at hlt_not
  have hsub : U.filter (· < U.orderEmbOfFin hU ⟨i_test, hi⟩) ⊆ U \ U'' := fun x hx ↦ by
    rw [Finset.mem_filter] at hx
    exact Finset.mem_sdiff.mpr ⟨hx.1, fun hx'' ↦
      (lt_of_lt_of_le hx.2 hlt_not.le).not_ge (Finset.min'_le U'' x hx'')⟩
  have hc := Finset.card_le_card hsub
  rw [card_filter_lt_orderEmb hU ⟨i_test, hi⟩, Finset.card_sdiff_of_subset hU''_sub, hU] at hc
  dsimp only at hc
  have hU''_le : #U'' ≤ n := hU ▸ Finset.card_le_card hU''_sub
  omega

theorem orderEmb_suffix_bound {U U'' : Finset ℤ} {n i_test : ℕ} (hU : #U = n)
    (hU''_sub : U'' ⊆ U) (hU''_ne : U''.Nonempty) (hi : i_test < n) (hlt : n - #U'' < i_test) :
    U.orderEmbOfFin hU ⟨n - 1 - i_test, by omega⟩ ≤ U''.max' hU''_ne := by
  let emb := U.orderEmbOfFin hU
  by_contra hgt; push Not at hgt
  have hsub : (Finset.univ.filter fun t : Fin n ↦ n - 1 - i_test ≤ (t : ℕ)).image emb ⊆
      U \ U'' := fun x hx ↦ by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    have ht_ge := (Finset.mem_filter.mp ht).2
    have hle := emb.monotone (show (⟨n - 1 - i_test, by omega⟩ : Fin n) ≤ t from ht_ge)
    exact Finset.mem_sdiff.mpr ⟨Finset.orderEmbOfFin_mem U hU t, fun hx'' ↦
      (lt_of_lt_of_le hgt hle).not_ge (Finset.le_max' U'' _ hx'')⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ emb.injective] at hc
  have hI_ge : i_test + 1 ≤ #(Finset.univ.filter fun t : Fin n ↦ n - 1 - i_test ≤ (t : ℕ)) := by
    have hsub_rng : (Finset.range (i_test + 1)).attach.image
        (fun k ↦ (⟨n - 1 - i_test + k.1, by
          have := Finset.mem_range.mp k.2; omega⟩ : Fin n)) ⊆
        Finset.univ.filter fun t : Fin n ↦ n - 1 - i_test ≤ (t : ℕ) := by
      intro t ht
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
    have hc_le := Finset.card_le_card hsub_rng
    rw [Finset.card_image_of_injective _ (fun k₁ k₂ h ↦
        Subtype.ext (by have := congrArg Fin.val h; dsimp only at this; omega)),
      Finset.card_attach, Finset.card_range] at hc_le
    exact hc_le
  have hU_diff : #(U \ U'') = n - #U'' := by rw [Finset.card_sdiff_of_subset hU''_sub, hU]
  have hc' : i_test + 1 ≤ n - #U'' := hI_ge.trans (hc.trans_eq hU_diff)
  have hU''_le : #U'' ≤ n := hU ▸ Finset.card_le_card hU''_sub
  omega

theorem orderEmb_span_holes {U U'' : Finset ℤ} {n i_test a b : ℕ} (hU : #U = n)
    (hU''_sub : U'' ⊆ U) (hU''_ne : U''.Nonempty)
    (hLU : 10 ^ 6 * (U''.max' hU''_ne - U''.min' hU''_ne).toNat ≤ (10 ^ 6 + 1) * #U'')
    (hi : i_test < n)
    (hmin : U''.min' hU''_ne ≤ U.orderEmbOfFin hU ⟨i_test, hi⟩)
    (hmax : U.orderEmbOfFin hU ⟨n - 1 - i_test, by omega⟩ ≤ U''.max' hU''_ne)
    (ha : i_test ≤ a) (hab : a ≤ b) (hb : b ≤ n - 1 - i_test) :
    (U.orderEmbOfFin hU ⟨b, by omega⟩ - U.orderEmbOfFin hU ⟨a, by omega⟩).toNat - (b - a) ≤
      #U'' / 10 ^ 6 + 1 := by
  let emb := U.orderEmbOfFin hU
  have h1 : U''.min' hU''_ne ≤ emb ⟨a, by omega⟩ :=
    hmin.trans (emb.monotone (show (⟨i_test, hi⟩ : Fin n) ≤ ⟨a, by omega⟩ from ha))
  have h2 : emb ⟨b, by omega⟩ ≤ U''.max' hU''_ne :=
    (emb.monotone (show (⟨b, by omega⟩ : Fin n) ≤ ⟨n - 1 - i_test, by omega⟩ from hb)).trans hmax
  have hI_sub : (Finset.univ.filter fun t : Fin n ↦ a ≤ (t : ℕ) ∧ (t : ℕ) ≤ b).image emb ⊆
      Finset.Icc (emb ⟨a, by omega⟩) (emb ⟨b, by omega⟩) := fun z hz ↦ by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_filter] at ht
    exact Finset.mem_Icc.mpr ⟨emb.monotone ht.2.1, emb.monotone ht.2.2⟩
  have hI_card := card_filter_Icc_Fin (n := n) hab (by omega : b < n)
  have hU_sub : Finset.Icc (emb ⟨a, by omega⟩) (emb ⟨b, by omega⟩) \
        (Finset.univ.filter fun t : Fin n ↦ a ≤ (t : ℕ) ∧ (t : ℕ) ≤ b).image emb ⊆
      Finset.Icc (U''.min' hU''_ne) (U''.max' hU''_ne) \ U'' := by
    intro z hz; rw [Finset.mem_sdiff, Finset.mem_Icc] at hz
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨h1.trans hz.1.1, hz.1.2.trans h2⟩, ?_⟩
    intro hz''
    have hz_rng : z ∈ Set.range emb := (Finset.range_orderEmbOfFin U hU) ▸ (hU''_sub hz'')
    obtain ⟨t, rfl⟩ := hz_rng
    exact hz.2 (Finset.mem_image_of_mem emb (Finset.mem_filter.mpr ⟨Finset.mem_univ t,
      emb.le_iff_le.mp hz.1.1, emb.le_iff_le.mp hz.1.2⟩))
  have hc1 := Finset.card_le_card hU_sub
  have hU''_sub_Icc : U'' ⊆ Finset.Icc (U''.min' hU''_ne) (U''.max' hU''_ne) := fun z hz ↦
    Finset.mem_Icc.mpr ⟨Finset.min'_le U'' z hz, Finset.le_max' U'' z hz⟩
  have hc_diff1 : #(Finset.Icc (emb ⟨a, by omega⟩) (emb ⟨b, by omega⟩) \
      (Finset.univ.filter fun t : Fin n ↦ a ≤ (t : ℕ) ∧ (t : ℕ) ≤ b).image emb) =
      (emb ⟨b, by omega⟩ - emb ⟨a, by omega⟩).toNat + 1 - (b - a + 1) := by
    rw [Finset.card_sdiff_of_subset hI_sub,
      Finset.card_image_of_injective _ emb.injective, hI_card, Int.card_Icc]
    have hba : emb ⟨a, by omega⟩ ≤ emb ⟨b, by omega⟩ := emb.monotone hab
    omega
  have hc_diff2 : #(Finset.Icc (U''.min' hU''_ne) (U''.max' hU''_ne) \ U'') =
      (U''.max' hU''_ne - U''.min' hU''_ne).toNat + 1 - #U'' := by
    rw [Finset.card_sdiff_of_subset hU''_sub_Icc, Int.card_Icc]
    have hmn : U''.min' hU''_ne ≤ U''.max' hU''_ne :=
      Finset.min'_le U'' _ (Finset.max'_mem U'' hU''_ne)
    omega
  rw [hc_diff1, hc_diff2] at hc1
  dsimp only [emb] at hc1
  have hLU_div : (U''.max' hU''_ne - U''.min' hU''_ne).toNat - #U'' ≤ #U'' / 10 ^ 6 := by
    have h1 : 10 ^ 6 * ((U''.max' hU''_ne - U''.min' hU''_ne).toNat - #U'') ≤ #U'' := by
      rcases le_total #U'' (U''.max' hU''_ne - U''.min' hU''_ne).toNat with hle | hge
      · rw [Nat.mul_sub_left_distrib]; omega
      · rw [Nat.sub_eq_zero_of_le hge]; simp
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by rw [mul_comm]; exact h1)
  have hba_le : b - a ≤
      (U.orderEmbOfFin hU ⟨b, by omega⟩ - U.orderEmbOfFin hU ⟨a, by omega⟩).toNat := by
    have hstep := orderEmb_nat_step_le (U.orderEmbOfFin hU) (a := ⟨a, by omega⟩)
      (b := ⟨b, by omega⟩) hab
    exact hstep
  calc (U.orderEmbOfFin hU ⟨b, by omega⟩ - U.orderEmbOfFin hU ⟨a, by omega⟩).toNat - (b - a)
      = (U.orderEmbOfFin hU ⟨b, by omega⟩ - U.orderEmbOfFin hU ⟨a, by omega⟩).toNat + 1 -
          (b - a + 1) := by omega
    _ ≤ (U''.max' hU''_ne - U''.min' hU''_ne).toNat + 1 - #U'' := hc1
    _ ≤ #U'' / 10 ^ 6 + 1 := by omega

theorem orderEmb_filter_lt_shift {U : Finset ℤ} {n k_L k_R : ℕ} (hU : #U = n)
    (hkL : k_L < n) (i : Fin n)
    (hi : i ∈ Finset.univ.filter fun t : Fin n ↦ k_L ≤ (t : ℕ) ∧ (t : ℕ) ≤ n - 1 - k_R) :
    let emb := U.orderEmbOfFin hU
    let I_mid := Finset.univ.filter fun t : Fin n ↦ k_L ≤ (t : ℕ) ∧ (t : ℕ) ≤ n - 1 - k_R
    #((I_mid.image fun t ↦ emb t - emb ⟨k_L, hkL⟩).filter
      (· < emb i - emb ⟨k_L, hkL⟩)) = (i : ℕ) - k_L := by
  intro emb I_mid
  have hi_b := (Finset.mem_filter.mp hi).2
  have hsub_eq : (I_mid.image fun t ↦ emb t - emb ⟨k_L, hkL⟩).filter
      (· < emb i - emb ⟨k_L, hkL⟩) =
      (Finset.univ.filter fun t : Fin n ↦ k_L ≤ (t : ℕ) ∧ (t : ℕ) < (i : ℕ)).image
        fun t ↦ emb t - emb ⟨k_L, hkL⟩ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, I_mid]
    constructor
    · rintro ⟨⟨t, ⟨ht1, _⟩, rfl⟩, hlt⟩
      exact ⟨t, ⟨ht1, emb.lt_iff_lt.mp (by linarith only [hlt])⟩, rfl⟩
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      exact ⟨⟨t, ⟨ht1, by omega⟩, rfl⟩, by have := emb.strictMono ht2; linarith only [this]⟩
  rw [hsub_eq, Finset.card_image_of_injective _ fun _ _ h ↦ emb.injective (by linarith only [h])]
  exact card_filter_Ico_Fin hi_b.1 i.2.le

theorem orderEmb_filter_gt_shift {U : Finset ℤ} {n k_L k_R : ℕ} (hU : #U = n)
    (hkL : k_L < n) (hkR : n - 1 - k_R < n) (i : Fin n)
    (hi : i ∈ Finset.univ.filter fun t : Fin n ↦ k_L ≤ (t : ℕ) ∧ (t : ℕ) ≤ n - 1 - k_R) :
    let emb := U.orderEmbOfFin hU
    let I_mid := Finset.univ.filter fun t : Fin n ↦ k_L ≤ (t : ℕ) ∧ (t : ℕ) ≤ n - 1 - k_R
    #((I_mid.image fun t ↦ emb t - emb ⟨k_L, hkL⟩).filter
      (emb i - emb ⟨k_L, hkL⟩ < ·)) = n - 1 - k_R - (i : ℕ) := by
  intro emb I_mid
  have hi_b := (Finset.mem_filter.mp hi).2
  have hsub_eq : (I_mid.image fun t ↦ emb t - emb ⟨k_L, hkL⟩).filter
      (emb i - emb ⟨k_L, hkL⟩ < ·) =
      (Finset.univ.filter fun t : Fin n ↦ (i : ℕ) < (t : ℕ) ∧ (t : ℕ) ≤ n - 1 - k_R).image
        fun t ↦ emb t - emb ⟨k_L, hkL⟩ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, I_mid]
    constructor
    · rintro ⟨⟨t, ⟨_, ht2⟩, rfl⟩, hlt⟩
      exact ⟨t, ⟨emb.lt_iff_lt.mp (by linarith only [hlt]), ht2⟩, rfl⟩
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      exact ⟨⟨t, ⟨by omega, ht2⟩, rfl⟩, by have := emb.strictMono ht1; linarith only [this]⟩
  rw [hsub_eq, Finset.card_image_of_injective _ fun _ _ h ↦ emb.injective (by linarith only [h])]
  exact card_filter_Ioc_Fin hi_b.2 hkR

private lemma no_cuts_left_arith {d jl du1 du2 dv1 dv2 : ℕ}
    (hdL : d ≤ jl) (hdu1 : d ≤ du1) (hdu2 : jl - d ≤ du2)
    (hdv1 : d ≤ dv1) (hdv2 : jl - d ≤ dv2)
    (hmin : 40 * ((du1 + du2 - jl : ℕ) + (dv1 + dv2 - jl : ℕ) : ℤ) - (jl : ℤ) <
      40 * ((du2 - (jl - d) : ℕ) + (dv2 - (jl - d) : ℕ) : ℤ) - ((jl - d : ℕ) : ℤ)) :
    40 * ((du1 - d) + (dv1 - d)) < d := by omega

private lemma no_cuts_left_arith_gt {d jl jr du1 du2 dv1 dv2 : ℕ}
    (hdL : jl < d) (hdu1 : d ≤ du1) (hdu2 : jl + jr - d ≤ du2)
    (hdv1 : d ≤ dv1) (hdv2 : jl + jr - d ≤ dv2)
    (hH : 40 * ((du1 + du2 - (jl + jr)) + (dv1 + dv2 - (jl + jr))) < jl) :
    40 * ((du1 - d) + (dv1 - d)) < d := by omega

theorem no_cuts_left_of_min {n_c m m_R k_L d : ℕ} (u v : Fin n_c ↪o ℤ)
    (hkL : k_L < n_c) (hm : m < n_c) (j_L : Fin (m + 1)) (j_R : Fin (m_R + 1))
    (hmjR : m + j_R.1 < n_c) (hkL_eq : k_L = m - j_L.1) (hd_pos : 1 ≤ d)
    (hd_hi : k_L + d ≤ m + j_R.1)
    (h_L : Fin (m + 1) → ℕ)
    (hhL_def : ∀ j : Fin (m + 1), ∀ (hmj : m - j.1 < n_c), h_L j =
      ((u ⟨m, hm⟩ - u ⟨m - j.1, hmj⟩).toNat - j.1) +
      ((v ⟨m, hm⟩ - v ⟨m - j.1, hmj⟩).toNat - j.1))
    (hj_L_lt : ∀ k < j_L, 40 * (h_L j_L : ℤ) - (j_L.1 : ℤ) < 40 * (h_L k : ℤ) - (k.1 : ℤ))
    (hH_bound : 40 * (
      ((u ⟨m + j_R.1, hmjR⟩ - u ⟨k_L, hkL⟩).toNat - (j_L.1 + j_R.1)) +
      ((v ⟨m + j_R.1, hmjR⟩ - v ⟨k_L, hkL⟩).toNat - (j_L.1 + j_R.1))) < j_L.1) :
    40 * (((u ⟨k_L + d, by omega⟩ - u ⟨k_L, hkL⟩).toNat - d) +
      ((v ⟨k_L + d, by omega⟩ - v ⟨k_L, hkL⟩).toNat - d)) < d := by
  have hj_le : j_L.1 ≤ m := Nat.le_of_lt_succ j_L.2
  have hkd_lt : k_L + d < n_c := by clear hH_bound hj_L_lt hhL_def; omega
  have hkd_le_mjr : k_L + d ≤ m + j_R.1 := hd_hi
  by_cases hdL : d ≤ j_L.1
  · have hkd_le_m : k_L + d ≤ m := by clear hH_bound hj_L_lt hhL_def; omega
    have hj'_lt_m : j_L.1 - d < m + 1 := by clear hH_bound hj_L_lt hhL_def; omega
    have hj'_lt_val : j_L.1 - d < j_L.1 := by clear hH_bound hj_L_lt hhL_def; omega
    have hmj_lt : m - j_L.1 < n_c := by clear hH_bound hj_L_lt hhL_def; omega
    have hmjd_lt : m - (j_L.1 - d) < n_c := by clear hH_bound hj_L_lt hhL_def; omega
    have hk_sub : m - (j_L.1 - d) = k_L + d := by clear hH_bound hj_L_lt hhL_def; omega
    have hm_kd : m - (k_L + d) = j_L.1 - d := by clear hH_bound hj_L_lt hhL_def; omega
    have hk_le_kd : k_L ≤ k_L + d := by clear hH_bound hj_L_lt hhL_def; omega
    clear hH_bound
    have hj'_lt : (⟨j_L.1 - d, hj'_lt_m⟩ : Fin (m + 1)) < j_L := Fin.mk_lt_mk.mpr hj'_lt_val
    have hmin := hj_L_lt ⟨j_L.1 - d, hj'_lt_m⟩ hj'_lt
    rw [hhL_def j_L hmj_lt, hhL_def ⟨j_L.1 - d, hj'_lt_m⟩ hmjd_lt] at hmin
    have hfin1 : (⟨m - j_L.1, hmj_lt⟩ : Fin n_c) = ⟨k_L, hkL⟩ := Fin.ext hkL_eq.symm
    have hfin2 : (⟨m - (⟨j_L.1 - d, hj'_lt_m⟩ : Fin (m + 1)).1, hmjd_lt⟩ : Fin n_c) =
        ⟨k_L + d, hkd_lt⟩ := Fin.ext hk_sub
    rw [hfin1, hfin2] at hmin
    have hval' : (⟨j_L.1 - d, hj'_lt_m⟩ : Fin (m + 1)).1 = j_L.1 - d := rfl
    rw [hval'] at hmin
    have hu_sp := orderEmb_toNat_split u
      (show (⟨k_L, hkL⟩ : Fin n_c) ≤ ⟨k_L + d, hkd_lt⟩ from hk_le_kd)
      (show (⟨k_L + d, hkd_lt⟩ : Fin n_c) ≤ ⟨m, hm⟩ from hkd_le_m)
    have hv_sp := orderEmb_toNat_split v
      (show (⟨k_L, hkL⟩ : Fin n_c) ≤ ⟨k_L + d, hkd_lt⟩ from hk_le_kd)
      (show (⟨k_L + d, hkd_lt⟩ : Fin n_c) ≤ ⟨m, hm⟩ from hkd_le_m)
    have hdu1 := orderEmb_nat_step_le u (a := ⟨k_L, hkL⟩) (b := ⟨k_L + d, hkd_lt⟩) hk_le_kd
    have hdu2 := orderEmb_nat_step_le u (a := ⟨k_L + d, hkd_lt⟩) (b := ⟨m, hm⟩) hkd_le_m
    have hdv1 := orderEmb_nat_step_le v (a := ⟨k_L, hkL⟩) (b := ⟨k_L + d, hkd_lt⟩) hk_le_kd
    have hdv2 := orderEmb_nat_step_le v (a := ⟨k_L + d, hkd_lt⟩) (b := ⟨m, hm⟩) hkd_le_m
    dsimp only at hdu1 hdu2 hdv1 hdv2
    have hdu1' : d ≤ (u ⟨k_L + d, hkd_lt⟩ - u ⟨k_L, hkL⟩).toNat :=
      (Nat.add_sub_cancel_left k_L d).symm.trans_le hdu1
    have hdv1' : d ≤ (v ⟨k_L + d, hkd_lt⟩ - v ⟨k_L, hkL⟩).toNat :=
      (Nat.add_sub_cancel_left k_L d).symm.trans_le hdv1
    have hdu2' : j_L.1 - d ≤ (u ⟨m, hm⟩ - u ⟨k_L + d, hkd_lt⟩).toNat := hm_kd.symm.trans_le hdu2
    have hdv2' : j_L.1 - d ≤ (v ⟨m, hm⟩ - v ⟨k_L + d, hkd_lt⟩).toNat := hm_kd.symm.trans_le hdv2
    rw [hu_sp, hv_sp] at hmin
    exact no_cuts_left_arith hdL hdu1' hdu2' hdv1' hdv2' hmin
  · push Not at hdL
    clear hj_L_lt hhL_def
    have hk_le_kd : k_L ≤ k_L + d := by clear hH_bound; omega
    have hmjr_kd : m + j_R.1 - (k_L + d) = j_L.1 + j_R.1 - d := by clear hH_bound; omega
    have hu_sp := orderEmb_toNat_split u
      (show (⟨k_L, hkL⟩ : Fin n_c) ≤ ⟨k_L + d, hkd_lt⟩ from hk_le_kd)
      (show (⟨k_L + d, hkd_lt⟩ : Fin n_c) ≤ ⟨m + j_R.1, hmjR⟩ from hkd_le_mjr)
    have hv_sp := orderEmb_toNat_split v
      (show (⟨k_L, hkL⟩ : Fin n_c) ≤ ⟨k_L + d, hkd_lt⟩ from hk_le_kd)
      (show (⟨k_L + d, hkd_lt⟩ : Fin n_c) ≤ ⟨m + j_R.1, hmjR⟩ from hkd_le_mjr)
    have hdu1 := orderEmb_nat_step_le u (a := ⟨k_L, hkL⟩) (b := ⟨k_L + d, hkd_lt⟩) hk_le_kd
    have hdu2 := orderEmb_nat_step_le u (a := ⟨k_L + d, hkd_lt⟩) (b := ⟨m + j_R.1, hmjR⟩) hkd_le_mjr
    have hdv1 := orderEmb_nat_step_le v (a := ⟨k_L, hkL⟩) (b := ⟨k_L + d, hkd_lt⟩) hk_le_kd
    have hdv2 := orderEmb_nat_step_le v (a := ⟨k_L + d, hkd_lt⟩) (b := ⟨m + j_R.1, hmjR⟩) hkd_le_mjr
    dsimp only at hdu1 hdu2 hdv1 hdv2
    have hdu1' : d ≤ (u ⟨k_L + d, hkd_lt⟩ - u ⟨k_L, hkL⟩).toNat :=
      (Nat.add_sub_cancel_left k_L d).symm.trans_le hdu1
    have hdv1' : d ≤ (v ⟨k_L + d, hkd_lt⟩ - v ⟨k_L, hkL⟩).toNat :=
      (Nat.add_sub_cancel_left k_L d).symm.trans_le hdv1
    have hdu2' : j_L.1 + j_R.1 - d ≤ (u ⟨m + j_R.1, hmjR⟩ - u ⟨k_L + d, hkd_lt⟩).toNat :=
      hmjr_kd.symm.trans_le hdu2
    have hdv2' : j_L.1 + j_R.1 - d ≤ (v ⟨m + j_R.1, hmjR⟩ - v ⟨k_L + d, hkd_lt⟩).toNat :=
      hmjr_kd.symm.trans_le hdv2
    rw [hu_sp, hv_sp] at hH_bound
    exact no_cuts_left_arith_gt hdL hdu1' hdu2' hdv1' hdv2' hH_bound

theorem no_cuts_right_of_min {n_c m m_R k_L k_R d : ℕ} (u v : Fin n_c ↪o ℤ)
    (hkL : k_L < n_c) (hm : m < n_c) (hkR : n_c - 1 - k_R < n_c)
    (j_L : Fin (m + 1)) (j_R : Fin (m_R + 1))
    (hkL_eq : k_L = m - j_L.1) (hkR_eq : n_c - 1 - k_R = m + j_R.1)
    (hd_pos : 1 ≤ d) (hd_lo : k_L ≤ n_c - 1 - k_R - d) (hd_hi : d ≤ n_c - 1 - k_R)
    (h_R : Fin (m_R + 1) → ℕ)
    (hhR_def : ∀ j : Fin (m_R + 1), ∀ (hmj : m + j.1 < n_c), h_R j =
      ((u ⟨m + j.1, hmj⟩ - u ⟨m, hm⟩).toNat - j.1) +
      ((v ⟨m + j.1, hmj⟩ - v ⟨m, hm⟩).toNat - j.1))
    (hj_R_lt : ∀ k < j_R, 40 * (h_R j_R : ℤ) - (j_R.1 : ℤ) < 40 * (h_R k : ℤ) - (k.1 : ℤ))
    (hH_bound : 40 * (
      ((u ⟨n_c - 1 - k_R, hkR⟩ - u ⟨k_L, hkL⟩).toNat - (j_L.1 + j_R.1)) +
      ((v ⟨n_c - 1 - k_R, hkR⟩ - v ⟨k_L, hkL⟩).toNat - (j_L.1 + j_R.1))) < j_R.1) :
    40 * ((((u ⟨n_c - 1 - k_R, hkR⟩ - u ⟨k_L, hkL⟩).toNat -
      (u ⟨n_c - 1 - k_R - d, by omega⟩ - u ⟨k_L, hkL⟩).toNat - d) +
      ((v ⟨n_c - 1 - k_R, hkR⟩ - v ⟨k_L, hkL⟩).toNat -
      (v ⟨n_c - 1 - k_R - d, by omega⟩ - v ⟨k_L, hkL⟩).toNat - d))) < d := by
  have hkrd_lt : n_c - 1 - k_R - d < n_c := by clear hH_bound hj_R_lt hhR_def; omega
  have hkrd_le_kr : n_c - 1 - k_R - d ≤ n_c - 1 - k_R := by clear hH_bound hj_R_lt hhR_def; omega
  have hkr_sub_d : n_c - 1 - k_R - (n_c - 1 - k_R - d) = d := by
    clear hH_bound hj_R_lt hhR_def; omega
  have hu_all := orderEmb_toNat_split u
    (show (⟨k_L, hkL⟩ : Fin n_c) ≤ ⟨n_c - 1 - k_R - d, hkrd_lt⟩ from hd_lo)
    (show (⟨n_c - 1 - k_R - d, hkrd_lt⟩ : Fin n_c) ≤ ⟨n_c - 1 - k_R, hkR⟩ from hkrd_le_kr)
  have hv_all := orderEmb_toNat_split v
    (show (⟨k_L, hkL⟩ : Fin n_c) ≤ ⟨n_c - 1 - k_R - d, hkrd_lt⟩ from hd_lo)
    (show (⟨n_c - 1 - k_R - d, hkrd_lt⟩ : Fin n_c) ≤ ⟨n_c - 1 - k_R, hkR⟩ from hkrd_le_kr)
  rw [hu_all, hv_all]
  simp only [Nat.add_sub_cancel_left]
  by_cases hdR : d ≤ j_R.1
  · have hj'_lt_m : j_R.1 - d < m_R + 1 := by clear hH_bound hj_R_lt hhR_def hu_all hv_all; omega
    have hj'_lt_val : j_R.1 - d < j_R.1 := by clear hH_bound hj_R_lt hhR_def hu_all hv_all; omega
    have hmj_lt : m + j_R.1 < n_c := by clear hH_bound hj_R_lt hhR_def hu_all hv_all; omega
    have hmjd_lt : m + (j_R.1 - d) < n_c := by clear hH_bound hj_R_lt hhR_def hu_all hv_all; omega
    have hmjd_eq : m + (j_R.1 - d) = n_c - 1 - k_R - d := by
      clear hH_bound hj_R_lt hhR_def hu_all hv_all; omega
    have hm_le_krd : m ≤ n_c - 1 - k_R - d := by
      clear hH_bound hj_R_lt hhR_def hu_all hv_all; omega
    have hkrd_sub_m : n_c - 1 - k_R - d - m = j_R.1 - d := by
      clear hH_bound hj_R_lt hhR_def hu_all hv_all; omega
    clear hH_bound
    have hj'_lt : (⟨j_R.1 - d, hj'_lt_m⟩ : Fin (m_R + 1)) < j_R := Fin.mk_lt_mk.mpr hj'_lt_val
    have hmin := hj_R_lt ⟨j_R.1 - d, hj'_lt_m⟩ hj'_lt
    rw [hhR_def j_R hmj_lt, hhR_def ⟨j_R.1 - d, hj'_lt_m⟩ hmjd_lt] at hmin
    have hfin1 : (⟨m + j_R.1, hmj_lt⟩ : Fin n_c) = ⟨n_c - 1 - k_R, hkR⟩ := Fin.ext hkR_eq.symm
    have hfin2 : (⟨m + (⟨j_R.1 - d, hj'_lt_m⟩ : Fin (m_R + 1)).1, hmjd_lt⟩ : Fin n_c) =
        ⟨n_c - 1 - k_R - d, hkrd_lt⟩ := Fin.ext hmjd_eq
    rw [hfin1, hfin2] at hmin
    have hval' : (⟨j_R.1 - d, hj'_lt_m⟩ : Fin (m_R + 1)).1 = j_R.1 - d := rfl
    rw [hval'] at hmin
    have hu_sp := orderEmb_toNat_split u
      (show (⟨m, hm⟩ : Fin n_c) ≤ ⟨n_c - 1 - k_R - d, hkrd_lt⟩ from hm_le_krd)
      (show (⟨n_c - 1 - k_R - d, hkrd_lt⟩ : Fin n_c) ≤ ⟨n_c - 1 - k_R, hkR⟩ from hkrd_le_kr)
    have hv_sp := orderEmb_toNat_split v
      (show (⟨m, hm⟩ : Fin n_c) ≤ ⟨n_c - 1 - k_R - d, hkrd_lt⟩ from hm_le_krd)
      (show (⟨n_c - 1 - k_R - d, hkrd_lt⟩ : Fin n_c) ≤ ⟨n_c - 1 - k_R, hkR⟩ from hkrd_le_kr)
    have hdu1 := orderEmb_nat_step_le u (a := ⟨m, hm⟩) (b := ⟨n_c - 1 - k_R - d, hkrd_lt⟩)
      hm_le_krd
    have hdu2 := orderEmb_nat_step_le u (a := ⟨n_c - 1 - k_R - d, hkrd_lt⟩)
      (b := ⟨n_c - 1 - k_R, hkR⟩) hkrd_le_kr
    have hdv1 := orderEmb_nat_step_le v (a := ⟨m, hm⟩) (b := ⟨n_c - 1 - k_R - d, hkrd_lt⟩)
      hm_le_krd
    have hdv2 := orderEmb_nat_step_le v (a := ⟨n_c - 1 - k_R - d, hkrd_lt⟩)
      (b := ⟨n_c - 1 - k_R, hkR⟩) hkrd_le_kr
    dsimp only at hdu1 hdu2 hdv1 hdv2
    have hdu1' : j_R.1 - d ≤ (u ⟨n_c - 1 - k_R - d, hkrd_lt⟩ - u ⟨m, hm⟩).toNat :=
      hkrd_sub_m.symm.trans_le hdu1
    have hdv1' : j_R.1 - d ≤ (v ⟨n_c - 1 - k_R - d, hkrd_lt⟩ - v ⟨m, hm⟩).toNat :=
      hkrd_sub_m.symm.trans_le hdv1
    have hdu2' : d ≤ (u ⟨n_c - 1 - k_R, hkR⟩ - u ⟨n_c - 1 - k_R - d, hkrd_lt⟩).toNat :=
      hkr_sub_d.symm.trans_le hdu2
    have hdv2' : d ≤ (v ⟨n_c - 1 - k_R, hkR⟩ - v ⟨n_c - 1 - k_R - d, hkrd_lt⟩).toNat :=
      hkr_sub_d.symm.trans_le hdv2
    rw [hu_sp, hv_sp] at hmin
    rw [Nat.add_comm (u ⟨n_c - 1 - k_R - d, hkrd_lt⟩ - u ⟨m, hm⟩).toNat _,
      Nat.add_comm (v ⟨n_c - 1 - k_R - d, hkrd_lt⟩ - v ⟨m, hm⟩).toNat _] at hmin
    exact no_cuts_left_arith hdR hdu2' hdu1' hdv2' hdv1' hmin
  · push Not at hdR
    clear hj_R_lt hhR_def
    have hkrd_sub_kL : n_c - 1 - k_R - d - k_L = j_R.1 + j_L.1 - d := by
      have hj_le : j_L.1 ≤ m := Nat.le_of_lt_succ j_L.2
      clear hH_bound hu_all hv_all; omega
    have hdu1 := orderEmb_nat_step_le u (a := ⟨k_L, hkL⟩) (b := ⟨n_c - 1 - k_R - d, hkrd_lt⟩) hd_lo
    have hdu2 := orderEmb_nat_step_le u (a := ⟨n_c - 1 - k_R - d, hkrd_lt⟩)
      (b := ⟨n_c - 1 - k_R, hkR⟩) hkrd_le_kr
    have hdv1 := orderEmb_nat_step_le v (a := ⟨k_L, hkL⟩) (b := ⟨n_c - 1 - k_R - d, hkrd_lt⟩) hd_lo
    have hdv2 := orderEmb_nat_step_le v (a := ⟨n_c - 1 - k_R - d, hkrd_lt⟩)
      (b := ⟨n_c - 1 - k_R, hkR⟩) hkrd_le_kr
    dsimp only at hdu1 hdu2 hdv1 hdv2
    have hdu1' : j_R.1 + j_L.1 - d ≤ (u ⟨n_c - 1 - k_R - d, hkrd_lt⟩ - u ⟨k_L, hkL⟩).toNat :=
      hkrd_sub_kL.symm.trans_le hdu1
    have hdv1' : j_R.1 + j_L.1 - d ≤ (v ⟨n_c - 1 - k_R - d, hkrd_lt⟩ - v ⟨k_L, hkL⟩).toNat :=
      hkrd_sub_kL.symm.trans_le hdv1
    have hdu2' : d ≤ (u ⟨n_c - 1 - k_R, hkR⟩ - u ⟨n_c - 1 - k_R - d, hkrd_lt⟩).toNat :=
      hkr_sub_d.symm.trans_le hdu2
    have hdv2' : d ≤ (v ⟨n_c - 1 - k_R, hkR⟩ - v ⟨n_c - 1 - k_R - d, hkrd_lt⟩).toNat :=
      hkr_sub_d.symm.trans_le hdv2
    rw [hu_all, hv_all, Nat.add_comm j_L.1 j_R.1] at hH_bound
    rw [Nat.add_comm (u ⟨n_c - 1 - k_R - d, hkrd_lt⟩ - u ⟨k_L, hkL⟩).toNat _,
      Nat.add_comm (v ⟨n_c - 1 - k_R - d, hkrd_lt⟩ - v ⟨k_L, hkL⟩).toNat _] at hH_bound
    exact no_cuts_left_arith_gt hdR hdu2' hdu1' hdv2' hdv1' hH_bound

theorem orderEmb_image_max' {n_c k_L hi : ℕ} (emb : Fin n_c ↪o ℤ)
    (hkL : k_L < n_c) (hkLR : k_L ≤ hi) (hhi : hi < n_c) :
    let I_mid : Finset (Fin n_c) :=
      Finset.univ.filter fun i : Fin n_c ↦ k_L ≤ (i : ℕ) ∧ (i : ℕ) ≤ hi
    let S_mid : Finset ℤ := I_mid.image fun i ↦ emb i - emb ⟨k_L, hkL⟩
    S_mid.max' ⟨(0 : ℤ), Finset.mem_image.mpr ⟨⟨k_L, hkL⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hkLR⟩, Int.sub_self (emb ⟨k_L, hkL⟩)⟩⟩ =
      emb ⟨hi, hhi⟩ - emb ⟨k_L, hkL⟩ := by
  intro I_mid S_mid
  have hmem : emb ⟨hi, hhi⟩ - emb ⟨k_L, hkL⟩ ∈ S_mid :=
    Finset.mem_image.mpr ⟨⟨hi, hhi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkLR, le_rfl⟩, rfl⟩
  refine le_antisymm (Finset.max'_le S_mid _ _ fun x hx ↦ ?_) (Finset.le_max' S_mid _ hmem)
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
  have ht_hi := (Finset.mem_filter.mp ht).2.2
  have hle := emb.monotone (show t ≤ (⟨hi, hhi⟩ : Fin n_c) from ht_hi)
  linarith only [hle]

end Papers.arxiv_2210_07196
