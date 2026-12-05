module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Levin, "The near exact bin covering
   problem", arXiv:2202.10904, https://arxiv.org/abs/2202.10904, DOI:
   https://doi.org/10.1007/s00453-024-01224-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10904.NiceClassGrid

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.1 Huge-Class Ordering Erratum (`arXiv:2202.10904v1`, line 158)

Formalizes an explicit 24-item counterexample (`counterexampleL158Sizes`) refuting Lemma 1 under
the literal non-decreasing huge-class ordering stated at line 158 of `GRBC_arxiv.tex`.

## Main declarations

- `counterexampleL158Sizes`: 24-item size vector (`6` items of `0.897`, `12` of `0.902`, `6` of
  `0.099`).
- `lemma1_nondecreasing_order_counterexample`: with `Δ = 4/5` and `ε = 1/12`, `12 ≤ nebcOpt Δ s`
  yet every `IsNiceSolutionAsc Δ ε s cert soln` achieves reward `≤ 9 < 10 = (1 - 2ε) * 12`.

## Source correspondence

- `GRBC_arxiv.tex` (`arXiv:2202.10904v1`):
  Section 3.1 (line 158) and Section 3.2 Lemma 1 (lines 178–198).
-/

public section

namespace Papers.arxiv_2202_10904

section Lemma1AscCounterexample

/-- Explicit 24-item size vector (`6` items of `0.897`, `12` of `0.902`, `6` of `0.099`) refuting
Lemma 1 under literal line-158 non-decreasing huge-class ordering (`Δ = 4/5`, `ε = 1/12`). -/
noncomputable def counterexampleL158Sizes (j : Fin 24) : ℝ :=
  if j.1 < 6 then 897 / 1000 else if j.1 < 18 then 902 / 1000 else 99 / 1000

theorem counterexampleL158Sizes_def (j : Fin 24) :
    counterexampleL158Sizes j =
      if j.1 < 6 then 897 / 1000 else if j.1 < 18 then 902 / 1000 else 99 / 1000 := by
  rfl

@[simp]
theorem counterexampleL158Sizes_apply_lt6 {j : Fin 24} (hj : j.1 < 6) :
    counterexampleL158Sizes j = 897 / 1000 := by
  rw [counterexampleL158Sizes_def, ite_eq_left hj]

@[simp]
theorem counterexampleL158Sizes_apply_mid {j : Fin 24} (hj1 : 6 ≤ j.1) (hj2 : j.1 < 18) :
    counterexampleL158Sizes j = 902 / 1000 := by
  rw [counterexampleL158Sizes_def, ite_eq_right (by omega : ¬ j.1 < 6), ite_eq_left hj2]

@[simp]
theorem counterexampleL158Sizes_apply_ge18 {j : Fin 24} (hj : 18 ≤ j.1) :
    counterexampleL158Sizes j = 99 / 1000 := by
  rw [counterexampleL158Sizes_def, ite_eq_right (by omega : ¬ j.1 < 6),
    ite_eq_right (by omega : ¬ j.1 < 18)]

/-- **Erratum counterexample to `GRBC_arxiv.tex` line 158**: under literal non-decreasing
huge-class sorting (`IsNiceSolutionAsc`), Lemma 1 fails for `Δ = 4/5`, `ε = 1/12`, and
`counterexampleL158Sizes` (`nebcOpt ≥ 12`, yet every `IsNiceSolutionAsc` has reward `≤ 9`). -/
theorem lemma1_nondecreasing_order_counterexample :
    let Δ : ℝ := 4 / 5
    let ε : ℝ := 1 / 12
    let s := counterexampleL158Sizes
    IsValidSizes s ∧ 12 ≤ nebcOpt Δ s ∧
      ∀ (cert : CertificateVec (invDeltaNat Δ))
        (soln : Finpartition (Finset.univ : Finset (Fin 24))),
        IsNiceSolutionAsc Δ ε s cert soln →
          nebcReward Δ s soln ≤ 9 ∧
          (nebcReward Δ s soln : ℝ) < (1 - 2 * ε) * (nebcOpt Δ s : ℝ) := by
  classical
  intro Δ ε s
  have hk_eq : invDeltaNat Δ = 5 := by
    rw [invDeltaNat_def, show (4 / Δ : ℝ) = ((5 : ℕ) : ℝ) by norm_num [Δ], Nat.ceil_natCast]
  have hkR : (invDeltaNat Δ : ℝ) = 5 := by rw [hk_eq]; norm_num
  have hδ : afptasDelta Δ = 1 / 5 := by rw [afptasDelta_def, hkR]
  have hs_lt6 : ∀ {j : Fin 24}, j.1 < 6 → s j = 897 / 1000 :=
    counterexampleL158Sizes_apply_lt6
  have hs_mid : ∀ {j : Fin 24}, 6 ≤ j.1 → j.1 < 18 → s j = 902 / 1000 :=
    counterexampleL158Sizes_apply_mid
  have hs_ge18 : ∀ {j : Fin 24}, 18 ≤ j.1 → s j = 99 / 1000 :=
    counterexampleL158Sizes_apply_ge18
  have hs_valid : IsValidSizes s := isValidSizes_iff.mpr fun j ↦ by
    rcases Nat.lt_or_ge j.1 6 with h1 | h1
    · rw [hs_lt6 h1]; norm_num
    · rcases Nat.lt_or_ge j.1 18 with h2 | h2
      · rw [hs_mid h1 h2]; norm_num
      · rw [hs_ge18 h2]; norm_num
  have hopt_ge12 : 12 ≤ nebcOpt Δ s := by
    let col : Fin 24 → Fin 12 := fun j ↦
      have hj24 := j.isLt
      if h1 : j.1 < 6 then ⟨j.1, by omega⟩
      else if h2 : j.1 < 12 then ⟨j.1 - 6, by omega⟩
      else if h3 : j.1 < 18 then ⟨j.1 - 6, by omega⟩
      else ⟨j.1 - 12, by omega⟩
    let sol := partitionOfColoring col
    let fiber : Fin 12 → Finset (Fin 24) := fun b ↦ Finset.univ.filter (fun j ↦ col j = b)
    have hfib_eq : ∀ b : Fin 12, fiber b = if b.1 < 6 then
        {⟨b.1, by omega⟩, ⟨b.1 + 6, by omega⟩}
        else {⟨b.1 + 6, by omega⟩, ⟨b.1 + 12, by omega⟩} := fun b ↦ by
      have hb12 := b.isLt
      ext j
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hb : b.1 < 6
      · rw [ite_eq_left hb, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff]
        dsimp only [col]
        rcases Nat.lt_or_ge j.1 6 with h1 | h1
        · rw [dite_eq_left h1, Fin.ext_iff]; dsimp only; omega
        · rw [dite_eq_right (by omega : ¬ j.1 < 6)]
          rcases Nat.lt_or_ge j.1 12 with h2 | h2
          · rw [dite_eq_left h2, Fin.ext_iff]; dsimp only; omega
          · rw [dite_eq_right (by omega : ¬ j.1 < 12)]
            split_ifs <;> simp only [Fin.ext_iff] <;> omega
      · rw [ite_eq_right hb, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff]
        dsimp only [col]
        rcases Nat.lt_or_ge j.1 6 with h1 | h1
        · rw [dite_eq_left h1, Fin.ext_iff]; dsimp only; omega
        · rw [dite_eq_right (by omega : ¬ j.1 < 6)]
          rcases Nat.lt_or_ge j.1 12 with h2 | h2
          · rw [dite_eq_left h2, Fin.ext_iff]; dsimp only; omega
          · rw [dite_eq_right (by omega : ¬ j.1 < 12)]
            rcases Nat.lt_or_ge j.1 18 with h3 | h3
            · rw [dite_eq_left h3, Fin.ext_iff]; dsimp only; omega
            · rw [dite_eq_right (by omega : ¬ j.1 < 18), Fin.ext_iff]; dsimp only; omega
    have hfib_good : ∀ b : Fin 12,
        fiber b ∈ sol.parts.filter (IsNearExactBin Δ s) := fun b ↦ by
      have hb12 := b.isLt
      rw [Finset.mem_filter]
      have hne : (fiber b).Nonempty := by
        rw [hfib_eq b]; split_ifs <;> exact Finset.insert_nonempty _ _
      refine ⟨filter_fiber_mem_partitionOfColoring col b hne, ?_⟩
      rw [isNearExactBin_iff, hfib_eq b]
      by_cases hb : b.1 < 6
      · rw [ite_eq_left hb]
        have hneq : (⟨b.1, by omega⟩ : Fin 24) ≠ ⟨b.1 + 6, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        rw [binSize_insert _ (Finset.notMem_singleton.mpr hneq), binSize_singleton,
          hs_lt6 (j := ⟨b.1, by omega⟩) (by dsimp only; exact hb),
          hs_mid (j := ⟨b.1 + 6, by omega⟩) (by dsimp only; omega) (by dsimp only; omega)]
        norm_num [Δ]
      · rw [ite_eq_right hb]
        have hneq : (⟨b.1 + 6, by omega⟩ : Fin 24) ≠ ⟨b.1 + 12, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        rw [binSize_insert _ (Finset.notMem_singleton.mpr hneq), binSize_singleton,
          hs_mid (j := ⟨b.1 + 6, by omega⟩) (by dsimp only; omega) (by dsimp only; omega),
          hs_ge18 (j := ⟨b.1 + 12, by omega⟩) (by dsimp only; omega)]
        norm_num [Δ]
    have hfib_inj : Function.Injective fiber := fun b₁ b₂ heq ↦ by
      have hb12 := b₁.isLt
      by_cases hb1 : b₁.1 < 6
      · have hm : (⟨b₁.1, by omega⟩ : Fin 24) ∈ fiber b₁ := by
          rw [hfib_eq b₁, ite_eq_left hb1]; exact Finset.mem_insert_self _ _
        rw [heq] at hm
        have hcol := (Finset.mem_filter.mp hm).2
        dsimp only [col] at hcol
        rw [dite_eq_left hb1] at hcol
        exact Fin.ext (by simpa using congrArg Fin.val hcol)
      · have hm : (⟨b₁.1 + 12, by omega⟩ : Fin 24) ∈ fiber b₁ := by
          rw [hfib_eq b₁, ite_eq_right hb1]; simp
        rw [heq] at hm
        have hcol := (Finset.mem_filter.mp hm).2
        dsimp only [col] at hcol
        rw [dite_eq_right (by omega : ¬ (b₁.1 + 12 < 6)),
          dite_eq_right (by omega : ¬ (b₁.1 + 12 < 12)),
          dite_eq_right (by omega : ¬ (b₁.1 + 12 < 18))] at hcol
        exact Fin.ext (by have := congrArg Fin.val hcol; dsimp at this; omega)
    have hcard : 12 ≤ nebcReward Δ s sol := by
      rw [nebcReward_def, partitionReward_def]
      have hfilt : @Finset.filter (Finset (Fin 24)) (IsNearExactBin Δ s) (Classical.decPred _)
          sol.parts = sol.parts.filter (IsNearExactBin Δ s) := by ext; simp
      rw [hfilt]
      calc 12 = (Finset.univ : Finset (Fin 12)).card := by simp
        _ = ((Finset.univ : Finset (Fin 12)).image fiber).card :=
            (Finset.card_image_of_injective _ hfib_inj).symm
        _ ≤ (sol.parts.filter (IsNearExactBin Δ s)).card :=
            Finset.card_le_card (Finset.image_subset_iff.mpr fun b _ ↦ hfib_good b)
    exact hcard.trans (nebcReward_le_nebcOpt Δ s sol)
  refine ⟨hs_valid, hopt_ge12, fun cert soln hnice ↦ ?_⟩
  let k := invDeltaNat Δ
  have hk_real : (k : ℝ) = 5 := hkR
  let A : Finset (Fin 24) := Finset.univ.filter fun j ↦ j.1 < 6
  let B : Finset (Fin 24) := Finset.univ.filter fun j ↦ 6 ≤ j.1 ∧ j.1 < 18
  let N : Finset (Fin 24) := Finset.univ.filter fun j ↦ 18 ≤ j.1
  have hA_card : A.card = 6 := by decide
  have hB_card : B.card = 12 := by decide
  have hN_card : N.card = 6 := by decide
  let ψ₀ : Fin (hugeClassCount k) := hugeClassIdx k (897 / 1000)
  have hidx_897 : hugeClassIdx k (897 / 1000) = ψ₀ := rfl
  have hidx_902 : hugeClassIdx k (902 / 1000) = ψ₀ := by
    have hk2 : 2 ≤ k := by dsimp only [k]; rw [hk_eq]; omega
    have hb1 := hugeClassIdx_bounds (k := k) (x := 897 / 1000) hk2
      (by rw [hk_real]; norm_num) (by norm_num)
    have hb2 := hugeClassIdx_bounds (k := k) (x := 902 / 1000) hk2
      (by rw [hk_real]; norm_num) (by norm_num)
    rw [hk_real] at hb1 hb2
    have hψ0_87 : ψ₀.1 = 87 := by
      have hlo : (86 : ℝ) < (ψ₀.1 : ℝ) := by linarith [hb1.2]
      have hhi : (ψ₀.1 : ℝ) < 88 := by linarith [hb1.1]
      have h1 : 86 < ψ₀.1 := by exact_mod_cast hlo
      have h2 : ψ₀.1 < 88 := by exact_mod_cast hhi
      omega
    have hψ1_87 : (hugeClassIdx k (902 / 1000)).1 = 87 := by
      have hlo : (86 : ℝ) < ((hugeClassIdx k (902 / 1000)).1 : ℝ) := by linarith [hb2.2]
      have hhi : ((hugeClassIdx k (902 / 1000)).1 : ℝ) < 88 := by linarith [hb2.1]
      have h1 : 86 < (hugeClassIdx k (902 / 1000)).1 := by exact_mod_cast hlo
      have h2 : (hugeClassIdx k (902 / 1000)).1 < 88 := by exact_mod_cast hhi
      omega
    exact Fin.ext (hψ1_87.trans hψ0_87.symm)
  have hH_eq : hugeClassFinset k s ψ₀ = A ∪ B := by
    ext j
    simp only [mem_hugeClassFinset_iff, isHuge_iff, hk_real, A, B, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Nat.lt_or_ge j.1 6 with h1 | h1
    · rw [hs_lt6 h1]
      have hid : hugeClassIdx k (897 / 1000) = ψ₀ := hidx_897
      constructor
      · intro _; exact Or.inl h1
      · intro _; refine ⟨by norm_num, hid⟩
    · rcases Nat.lt_or_ge j.1 18 with h2 | h2
      · rw [hs_mid h1 h2]
        have hid : hugeClassIdx k (902 / 1000) = ψ₀ := hidx_902
        constructor
        · intro _; exact Or.inr ⟨h1, h2⟩
        · intro _; refine ⟨by norm_num, hid⟩
      · rw [hs_ge18 h2]
        constructor
        · intro ⟨hle, _⟩; norm_num at hle
        · intro h; omega
  have hH_card : (hugeClassFinset k s ψ₀).card = 18 := by
    rw [hH_eq, Finset.card_union_of_disjoint]
    · omega
    · rw [Finset.disjoint_left]; intro j hA hB
      simp only [A, B, Finset.mem_filter] at hA hB; omega
  have hhuge_iff : ∀ j : Fin 24, isHuge (afptasDelta Δ) s j ↔ j ∈ A ∪ B := fun j ↦ by
    rw [isHuge_iff, hδ]
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Nat.lt_or_ge j.1 6 with h1 | h1
    · rw [hs_lt6 h1]
      constructor <;> intro <;> [exact Or.inl h1; norm_num]
    · rcases Nat.lt_or_ge j.1 18 with h2 | h2
      · rw [hs_mid h1 h2]
        constructor <;> intro <;> [exact Or.inr ⟨h1, h2⟩; norm_num]
      · rw [hs_ge18 h2]
        constructor
        · intro h; norm_num at h
        · intro h; omega
  let L := hugeClassListAsc k s ψ₀
  have hL_len : L.length = 18 := by rw [length_hugeClassListAsc, hH_card]
  have hL_A : ∀ (i : ℕ) (_ : i < 6), L[i]'(by rw [hL_len]; omega) ∈ A := by
    intro i hi
    by_contra hiA
    have hi_mem : L[i]'(by rw [hL_len]; omega) ∈ hugeClassFinset k s ψ₀ :=
      mem_hugeClassListAsc_iff.mp (List.getElem_mem _)
    rw [hH_eq, Finset.mem_union] at hi_mem
    have hiB : L[i]'(by rw [hL_len]; omega) ∈ B := hi_mem.resolve_left hiA
    have hsi : s (L[i]'(by rw [hL_len]; omega)) = 902 / 1000 := by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hiB
      exact hs_mid hiB.1 hiB.2
    have hA_sub : A ⊆ (L.take i).toFinset := fun a ha ↦ by
      have haH : a ∈ hugeClassFinset k s ψ₀ := hH_eq ▸ Finset.mem_union_left _ ha
      obtain ⟨ia, hia, hget⟩ := List.mem_iff_getElem.mp (mem_hugeClassListAsc_iff.mpr haH)
      have hia_lt : ia < i := by
        by_contra hge
        have hmono := monotone_hugeClassListAsc_size (not_lt.mp hge) hia
        rw [hget, hsi, hs_lt6 (Finset.mem_filter.mp ha).2] at hmono
        norm_num at hmono
      rw [List.mem_toFinset, List.mem_iff_getElem]
      exact ⟨ia, by rw [List.length_take]; omega, by rw [List.getElem_take]; exact hget⟩
    have hle := (Finset.card_le_card hA_sub).trans ((List.toFinset_card_le _).trans
      (List.length_take_le i L))
    omega
  have hL_B : ∀ (i : ℕ) (_ : 6 ≤ i) (_ : i < 18), L[i]'(by rw [hL_len]; omega) ∈ B := by
    intro i hi1 hi2
    have hi_mem : L[i]'(by rw [hL_len]; omega) ∈ hugeClassFinset k s ψ₀ :=
      mem_hugeClassListAsc_iff.mp (List.getElem_mem _)
    rw [hH_eq, Finset.mem_union] at hi_mem
    refine hi_mem.resolve_left fun hiA ↦ ?_
    have htake_eq : ((Finset.range 6).attach.image
        fun idx ↦ L[idx.1]'(by rw [hL_len]; have := Finset.mem_range.mp idx.2; omega)) = A := by
      refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun idx _ ↦
        hL_A idx.1 (Finset.mem_range.mp idx.2)) ?_
      rw [Finset.card_image_of_injOn, Finset.card_attach, Finset.card_range, hA_card]
      intro x _ y _ heq
      exact Subtype.ext ((List.Nodup.getElem_inj_iff nodup_hugeClassListAsc).mp heq)
    rw [← htake_eq, Finset.mem_image] at hiA
    rcases hiA with ⟨idx, _, heq⟩
    have hidx6 : idx.1 < 6 := Finset.mem_range.mp idx.2
    have := (List.Nodup.getElem_inj_iff nodup_hugeClassListAsc).mp heq
    omega
  have hfirst_le : ∀ u : ℕ, (firstItemsAsc k s ψ₀ u ∩ B).card ≤ u - 6 := fun u ↦ by
    have hsub : firstItemsAsc k s ψ₀ u ∩ B ⊆
        (Finset.Ico 6 (min u 18)).image
          fun i ↦ if h : i < L.length then L[i] else ⟨0, by omega⟩ := by
      intro x hx
      rw [Finset.mem_inter, mem_firstItemsAsc_iff, List.mem_iff_getElem] at hx
      rcases hx.1 with ⟨i, hi, hget⟩
      rw [List.length_take, hL_len] at hi
      rw [List.getElem_take] at hget
      have hi6 : 6 ≤ i := by
        by_contra hlt
        have hA := hL_A i (not_le.mp hlt)
        rw [hget] at hA
        have hxA := (Finset.mem_filter.mp hA).2
        have hxB := (Finset.mem_filter.mp hx.2).2
        omega
      rw [Finset.mem_image]
      exact ⟨i, Finset.mem_Ico.mpr ⟨hi6, hi⟩,
        by rw [dite_eq_left (by rw [hL_len]; omega)]; exact hget⟩
    calc (firstItemsAsc k s ψ₀ u ∩ B).card
        ≤ ((Finset.Ico 6 (min u 18)).image _).card := Finset.card_le_card hsub
      _ ≤ (Finset.Ico 6 (min u 18)).card := Finset.card_image_le
      _ = min u 18 - 6 := Nat.card_Ico 6 (min u 18)
      _ ≤ u - 6 := by omega
  have hlast_le : ∀ v : ℕ, v ≤ 18 → (lastItemsAsc k s ψ₀ v ∩ A).card ≤ v - 12 := fun v hv ↦ by
    have hsub : lastItemsAsc k s ψ₀ v ∩ A ⊆
        (Finset.Ico (18 - v) 6).image
          fun i ↦ if h : i < L.length then L[i] else ⟨0, by omega⟩ := by
      intro x hx
      rw [Finset.mem_inter, mem_lastItemsAsc_iff, hH_card, List.mem_iff_getElem] at hx
      rcases hx.1 with ⟨i, hi, hget⟩
      rw [List.length_drop, length_hugeClassListAsc, hH_card] at hi
      rw [List.getElem_drop] at hget
      have hi6 : 18 - v + i < 6 := by
        by_contra hge
        have hB := hL_B (18 - v + i) (not_lt.mp hge) (by omega)
        rw [hget] at hB
        have hxB := (Finset.mem_filter.mp hB).2
        have hxA := (Finset.mem_filter.mp hx.2).2
        omega
      rw [Finset.mem_image]
      exact ⟨18 - v + i, Finset.mem_Ico.mpr ⟨by omega, hi6⟩,
        by rw [dite_eq_left (by rw [hL_len]; omega)]; exact hget⟩
    calc (lastItemsAsc k s ψ₀ v ∩ A).card
        ≤ ((Finset.Ico (18 - v) 6).image _).card := Finset.card_le_card hsub
      _ ≤ (Finset.Ico (18 - v) 6).card := Finset.card_image_le
      _ = 6 - (18 - v) := Nat.card_Ico (18 - v) 6
      _ ≤ v - 12 := by omega
  rcases isNiceSolutionAsc_iff.mp hnice with
    ⟨T₁, T₂, hTdisj, hTunion, hT1_good, hT2_good, hT1_huge, hT1_last, hT2_first, hvalid, _, _⟩
  obtain ⟨huv_le, _, _⟩ := isValidCert_iff.mp hvalid ψ₀
  rw [hH_card] at huv_le
  let v := (cert ψ₀).1
  let u := (cert ψ₀).2
  have huv18 : u + v ≤ 18 := huv_le
  have hT1_mem_parts : ∀ C ∈ T₁, C ∈ soln.parts := fun C hC ↦
    (Finset.mem_filter.mp (hTunion ▸ Finset.mem_union_left _ hC)).1
  have hT2_mem_parts : ∀ C ∈ T₂, C ∈ soln.parts := fun C hC ↦
    (Finset.mem_filter.mp (hTunion ▸ Finset.mem_union_right _ hC)).1
  have hT1_has_A : ∀ C ∈ T₁, (C ∩ A).Nonempty := fun C hC ↦ by
    have hCsub : C ⊆ A ∪ B := fun j hj ↦ (hhuge_iff j).mp (hT1_huge C hC j hj)
    have hCgood := isGoodBinI1_iff.mp (hT1_good C hC)
    rw [hδ] at hCgood
    have hC_ge_val : ∀ j ∈ C, 897 / 1000 ≤ s j := fun j hj ↦ by
      rcases Finset.mem_union.mp (hCsub hj) with hA | hB
      · rw [hs_lt6 (Finset.mem_filter.mp hA).2]
      · have hBj := (Finset.mem_filter.mp hB).2
        rw [hs_mid hBj.1 hBj.2]; norm_num
    have hC_le_val : ∀ j ∈ C, s j ≤ 902 / 1000 := fun j hj ↦ by
      rcases Finset.mem_union.mp (hCsub hj) with hA | hB
      · rw [hs_lt6 (Finset.mem_filter.mp hA).2]; norm_num
      · have hBj := (Finset.mem_filter.mp hB).2
        rw [hs_mid hBj.1 hBj.2]
    have hsum_lo : (C.card : ℝ) * (897 / 1000) ≤ binSize s C := by
      calc (C.card : ℝ) * (897 / 1000) = ∑ _j ∈ C, (897 / 1000 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ C, s j := Finset.sum_le_sum hC_ge_val
        _ = binSize s C := by rw [binSize_def]
    have hsum_hi : binSize s C ≤ (C.card : ℝ) * (902 / 1000) := by
      calc binSize s C = ∑ j ∈ C, s j := by rw [binSize_def]
        _ ≤ ∑ _j ∈ C, (902 / 1000 : ℝ) := Finset.sum_le_sum hC_le_val
        _ = (C.card : ℝ) * (902 / 1000) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_eq : C.card = 2 := by
      dsimp only [Δ] at hCgood
      have hgt1 : (1 : ℝ) < C.card := by nlinarith
      have hlt3 : (C.card : ℝ) < 3 := by nlinarith [hCgood.2]
      have h1 : 1 < C.card := by exact_mod_cast hgt1
      have h2 : C.card < 3 := by exact_mod_cast hlt3
      omega
    by_contra hnoA
    rw [Finset.not_nonempty_iff_eq_empty] at hnoA
    have hCB : C ⊆ B := fun j hj ↦ (Finset.mem_union.mp (hCsub hj)).resolve_left fun hjA ↦ by
      have : j ∈ C ∩ A := Finset.mem_inter.mpr ⟨hj, hjA⟩
      rw [hnoA] at this; exact Finset.notMem_empty _ this
    have hsumB : binSize s C = (C.card : ℝ) * (902 / 1000) := by
      rw [binSize_def, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun j hj ↦
        hs_mid (Finset.mem_filter.mp (hCB hj)).2.1
          (Finset.mem_filter.mp (hCB hj)).2.2
    rw [hcard_eq] at hsumB
    dsimp only [Δ] at hCgood
    linarith [hCgood.2]
  have hT1_le : T₁.card ≤ v - 12 := by
    by_cases hT1_ne : T₁.Nonempty
    · have hex : ∀ C : Finset (Fin 24), C ∈ T₁ →
          ∃ j : Fin 24, j ∈ C ∧ j ∈ lastItemsAsc k s ψ₀ v ∩ A := fun C hC ↦ by
        obtain ⟨j, hj⟩ := hT1_has_A C hC
        rw [Finset.mem_inter] at hj
        have hjH : j ∈ hugeClassFinset k s ψ₀ := hH_eq ▸ Finset.mem_union_left _ hj.2
        exact ⟨j, hj.1, Finset.mem_inter.mpr ⟨hT1_last ψ₀ C hC j hj.1 hjH, hj.2⟩⟩
      let pick : Finset (Fin 24) → Fin 24 := fun C ↦
        if h : C ∈ T₁ then (hex C h).choose else ⟨0, by omega⟩
      have hpick_le : T₁.card ≤ (lastItemsAsc k s ψ₀ v ∩ A).card := by
        refine Finset.card_le_card_of_injOn pick ?_ ?_
        · intro C hC
          rw [Finset.mem_coe] at hC
          dsimp only [pick]; rw [dite_eq_left hC]
          exact (hex C hC).choose_spec.2
        · intro C₁ hC₁ C₂ hC₂ heq
          rw [Finset.mem_coe] at hC₁ hC₂
          dsimp only [pick] at heq
          rw [dite_eq_left hC₁, dite_eq_left hC₂] at heq
          have h1 := (hex C₁ hC₁).choose_spec.1
          have h2 := heq ▸ (hex C₂ hC₂).choose_spec.1
          exact (soln.part_eq_of_mem (hT1_mem_parts C₁ hC₁) h1).symm.trans
            (soln.part_eq_of_mem (hT1_mem_parts C₂ hC₂) h2)
      exact hpick_le.trans (hlast_le v (by dsimp only [v]; omega))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT1_ne, Finset.card_empty]; exact Nat.zero_le _
  have hT2_huge_card : ∀ C ∈ T₂, (C ∩ (A ∪ B)).card = 1 := fun C hC ↦ by
    have hCgood := isGoodBinI2_iff.mp (hT2_good C hC)
    rw [hδ] at hCgood
    have hle1 : (C ∩ (A ∪ B)).card ≤ 1 := by
      by_contra hgt
      have hge2 : (2 : ℝ) ≤ (C ∩ (A ∪ B)).card :=
        by exact_mod_cast (by omega : 2 ≤ (C ∩ (A ∪ B)).card)
      have hsum_ab : (C ∩ (A ∪ B)).card * (897 / 1000 : ℝ) ≤ binSize s (C ∩ (A ∪ B)) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const, binSize_def]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rcases Finset.mem_union.mp (Finset.mem_inter.mp hj).2 with hA | hB
        · rw [hs_lt6 (Finset.mem_filter.mp hA).2]
        · have hBj := (Finset.mem_filter.mp hB).2
          rw [hs_mid hBj.1 hBj.2]; norm_num
      have hmono := binSize_mono (fun j ↦ (isValidSizes_iff.mp hs_valid j).1.le)
        (Finset.inter_subset_left (s₁ := C) (s₂ := A ∪ B))
      linarith [hCgood.2]
    have hge1 : 1 ≤ (C ∩ (A ∪ B)).card := by
      by_contra hlt
      have hem : C ∩ (A ∪ B) = ∅ := Finset.card_eq_zero.mp (by omega)
      have hCN : C ⊆ N := fun j hj ↦ by
        have hj_not : j ∉ A ∪ B := fun hjAB ↦ by
          have : j ∈ C ∩ (A ∪ B) := Finset.mem_inter.mpr ⟨hj, hjAB⟩
          rw [hem] at this; exact Finset.notMem_empty _ this
        simp only [A, B, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and] at hj_not ⊢
        omega
      have hsumN : binSize s C = (C.card : ℝ) * (99 / 1000) := by
        rw [binSize_def, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun j hj ↦
          hs_ge18 (Finset.mem_filter.mp (hCN hj)).2
      have hcardN : (C.card : ℝ) ≤ 6 := by
        exact_mod_cast (Finset.card_le_card hCN).trans hN_card.le
      linarith [hCgood.1]
    omega
  let T₂A := T₂.filter fun C ↦ (C ∩ A).Nonempty
  let T₂B := T₂ \ T₂A
  have hT2_split : T₂.card = T₂A.card + T₂B.card := by
    have h := Finset.card_sdiff_add_card_eq_card
      (Finset.filter_subset (fun C ↦ (C ∩ A).Nonempty) T₂)
    change T₂B.card + T₂A.card = T₂.card at h
    omega
  have hT2A_N : ∀ C ∈ T₂A, 2 ≤ (C ∩ N).card := fun C hC ↦ by
    have hCT2 : C ∈ T₂ := (Finset.mem_filter.mp hC).1
    have hCgood := isGoodBinI2_iff.mp (hT2_good C hCT2)
    have hAB1 := hT2_huge_card C hCT2
    have hCA_ge : 1 ≤ (C ∩ A).card := Finset.card_pos.mpr (Finset.mem_filter.mp hC).2
    have hdjAB : Disjoint (C ∩ A) (C ∩ B) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have hA := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
      have hB := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
      omega
    have hunionAB : C ∩ (A ∪ B) = (C ∩ A) ∪ (C ∩ B) := Finset.inter_union_distrib_left C A B
    have hsum_ab : (C ∩ (A ∪ B)).card = (C ∩ A).card + (C ∩ B).card := by
      rw [hunionAB, Finset.card_union_of_disjoint hdjAB]
    have hCA1 : (C ∩ A).card = 1 := by omega
    have hCB0 : C ∩ B = ∅ := Finset.card_eq_zero.mp (by omega)
    have hC_split : C = (C ∩ A) ∪ (C ∩ N) := by
      ext j; simp only [Finset.mem_union, Finset.mem_inter, A, N, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro hj
        rcases Nat.lt_or_ge j.1 6 with h1 | h1
        · exact Or.inl ⟨hj, h1⟩
        · rcases Nat.lt_or_ge j.1 18 with h2 | h2
          · exfalso
            have : j ∈ C ∩ B := Finset.mem_inter.mpr
              ⟨hj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩
            rw [hCB0] at this; exact Finset.notMem_empty _ this
          · exact Or.inr ⟨hj, h2⟩
      · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
    have hdjAN : Disjoint (C ∩ A) (C ∩ N) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
      have := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
      omega
    have hsumC : binSize s C = (897 / 1000 : ℝ) + ((C ∩ N).card : ℝ) * (99 / 1000) := by
      conv_lhs => rw [hC_split, binSize_union_disjoint _ hdjAN]
      have h1 : binSize s (C ∩ A) = 897 / 1000 := by
        obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hCA1
        rw [hj, binSize_singleton]
        have hjA : j ∈ A := (Finset.mem_inter.mp (hj ▸ Finset.mem_singleton_self j)).2
        exact hs_lt6 (Finset.mem_filter.mp hjA).2
      have h2 : binSize s (C ∩ N) = ((C ∩ N).card : ℝ) * (99 / 1000) := by
        rw [binSize_def, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun j hj ↦
          hs_ge18 (Finset.mem_filter.mp (Finset.mem_inter.mp hj).2).2
      rw [h1, h2]
    have hCN_lt : ¬ (C ∩ N).card < 2 := fun hlt ↦ by
      have hCN_r : ((C ∩ N).card : ℝ) ≤ 1 := by exact_mod_cast (by omega : (C ∩ N).card ≤ 1)
      linarith [hCgood.1]
    omega
  have hT2B_N : ∀ C ∈ T₂B, 1 ≤ (C ∩ N).card ∧ (C ∩ B).Nonempty := fun C hC ↦ by
    have hCT2 : C ∈ T₂ := (Finset.mem_sdiff.mp hC).1
    have hnotA : ¬ (C ∩ A).Nonempty := fun hA ↦
      (Finset.mem_sdiff.mp hC).2 (Finset.mem_filter.mpr ⟨hCT2, hA⟩)
    have hCA0 : C ∩ A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnotA
    have hAB1 := hT2_huge_card C hCT2
    have hunionAB : C ∩ (A ∪ B) = (C ∩ A) ∪ (C ∩ B) := Finset.inter_union_distrib_left C A B
    have hCB1 : (C ∩ B).card = 1 := by
      rw [hunionAB, hCA0, Finset.empty_union] at hAB1; exact hAB1
    have hCB_ne : (C ∩ B).Nonempty := Finset.card_pos.mp (by omega)
    have hC_split : C = (C ∩ B) ∪ (C ∩ N) := by
      ext j; simp only [Finset.mem_union, Finset.mem_inter, B, N, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro hj
        rcases Nat.lt_or_ge j.1 6 with h1 | h1
        · exfalso
          have : j ∈ C ∩ A := Finset.mem_inter.mpr
            ⟨hj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
          rw [hCA0] at this; exact Finset.notMem_empty _ this
        · rcases Nat.lt_or_ge j.1 18 with h2 | h2
          · exact Or.inl ⟨hj, h1, h2⟩
          · exact Or.inr ⟨hj, h2⟩
      · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
    have hdjBN : Disjoint (C ∩ B) (C ∩ N) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
      have := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
      omega
    have hCgood := isGoodBinI2_iff.mp (hT2_good C hCT2)
    have hsumC : binSize s C = (902 / 1000 : ℝ) + ((C ∩ N).card : ℝ) * (99 / 1000) := by
      conv_lhs => rw [hC_split, binSize_union_disjoint _ hdjBN]
      have h1 : binSize s (C ∩ B) = 902 / 1000 := by
        obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hCB1
        rw [hj, binSize_singleton]
        have hjB := (Finset.mem_filter.mp (Finset.mem_inter.mp
          (hj ▸ Finset.mem_singleton_self j)).2).2
        exact hs_mid hjB.1 hjB.2
      have h2 : binSize s (C ∩ N) = ((C ∩ N).card : ℝ) * (99 / 1000) := by
        rw [binSize_def, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun j hj ↦
          hs_ge18 (Finset.mem_filter.mp (Finset.mem_inter.mp hj).2).2
      rw [h1, h2]
    have hCN_ne0 : (C ∩ N).card ≠ 0 := fun h0 ↦ by
      rw [h0, Nat.cast_zero, zero_mul, add_zero] at hsumC
      linarith [hCgood.1]
    exact ⟨Nat.pos_of_ne_zero hCN_ne0, hCB_ne⟩
  have hT2B_le : T₂B.card ≤ u - 6 := by
    have hex : ∀ C ∈ T₂B, ∃ j : Fin 24, j ∈ C ∧ j ∈ firstItemsAsc k s ψ₀ u ∩ B := fun C hC ↦ by
      obtain ⟨j, hj⟩ := (hT2B_N C hC).2
      rw [Finset.mem_inter] at hj
      have hjH : j ∈ hugeClassFinset k s ψ₀ := hH_eq ▸ Finset.mem_union_right _ hj.2
      exact ⟨j, hj.1, Finset.mem_inter.mpr
        ⟨hT2_first ψ₀ C (Finset.mem_sdiff.mp hC).1 j hj.1 hjH, hj.2⟩⟩
    let pick : Finset (Fin 24) → Fin 24 := fun C ↦
      if h : C ∈ T₂B then (hex C h).choose else ⟨0, by omega⟩
    have hpick_le : T₂B.card ≤ (firstItemsAsc k s ψ₀ u ∩ B).card := by
      refine Finset.card_le_card_of_injOn pick ?_ ?_
      · intro C hC
        rw [Finset.mem_coe] at hC
        dsimp only [pick]; rw [dite_eq_left hC]
        exact (hex C hC).choose_spec.2
      · intro C₁ hC₁ C₂ hC₂ heq
        rw [Finset.mem_coe] at hC₁ hC₂
        dsimp only [pick] at heq
        rw [dite_eq_left hC₁, dite_eq_left hC₂] at heq
        have h1 := (hex C₁ hC₁).choose_spec.1
        have h2 := heq ▸ (hex C₂ hC₂).choose_spec.1
        exact (soln.part_eq_of_mem (hT2_mem_parts C₁ (Finset.mem_sdiff.mp hC₁).1) h1).symm.trans
          (soln.part_eq_of_mem (hT2_mem_parts C₂ (Finset.mem_sdiff.mp hC₂).1) h2)
    exact hpick_le.trans (hfirst_le u)
  have hN_sum_le : 2 * T₂A.card + T₂B.card ≤ 6 := by
    have h1 : 2 * T₂A.card ≤ ∑ C ∈ T₂A, (C ∩ N).card := by
      calc 2 * T₂A.card = ∑ _C ∈ T₂A, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ C ∈ T₂A, (C ∩ N).card := Finset.sum_le_sum fun C hC ↦ hT2A_N C hC
    have h2 : T₂B.card ≤ ∑ C ∈ T₂B, (C ∩ N).card := by
      calc T₂B.card = ∑ _C ∈ T₂B, 1 := by simp
        _ ≤ ∑ C ∈ T₂B, (C ∩ N).card := Finset.sum_le_sum fun C hC ↦ (hT2B_N C hC).1
    have hdj_AB : Disjoint T₂A T₂B := disjoint_sdiff_self_right
    have hpd : Set.PairwiseDisjoint (T₂ : Set (Finset (Fin 24))) (fun C ↦ C ∩ N) :=
      fun A₁ hA₁ A₂ hA₂ hne ↦ Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
        (soln.disjoint (hT2_mem_parts A₁ hA₁) (hT2_mem_parts A₂ hA₂) hne)
    have hunion : T₂A ∪ T₂B = T₂ := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    have hsum_eq : ∑ C ∈ T₂A, (C ∩ N).card + ∑ C ∈ T₂B, (C ∩ N).card =
        (T₂.biUnion (fun C ↦ C ∩ N)).card := by
      rw [← Finset.sum_union hdj_AB, hunion, Finset.card_biUnion (fun A₁ hA₁ A₂ hA₂ hne ↦
        hpd hA₁ hA₂ hne)]
    have hsubN : T₂.biUnion (fun C ↦ C ∩ N) ⊆ N :=
      Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right
    have hle6 := (Finset.card_le_card hsubN).trans hN_card.le
    omega
  have hrew_eq : nebcReward Δ s soln = T₁.card + T₂.card := by
    rw [nebcReward_def, partitionReward_def]
    have hfilt : @Finset.filter (Finset (Fin 24)) (IsNearExactBin Δ s) (Classical.decPred _)
        soln.parts = soln.parts.filter (IsNearExactBin Δ s) := by ext; simp
    rw [hfilt, ← hTunion, Finset.card_union_of_disjoint hTdisj]
  have hrew_le9 : nebcReward Δ s soln ≤ 9 := by omega
  refine ⟨hrew_le9, ?_⟩
  have h1 : (nebcReward Δ s soln : ℝ) ≤ 9 := by exact_mod_cast hrew_le9
  have h2 : (12 : ℝ) ≤ (nebcOpt Δ s : ℝ) := by exact_mod_cast hopt_ge12
  dsimp only [ε]
  nlinarith

end Lemma1AscCounterexample

end Papers.arxiv_2202_10904
