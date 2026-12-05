module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. M. Vershik, "One-dimensional central measures on numberings of ordered sets",
arXiv:2210.08543 (v1), https://arxiv.org/abs/2210.08543. Original paper copyright (c) 2022
A. M. Vershik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2210_08543.IdealTailBijection
public import Papers.arxiv_2210_08543.HypergeometricExchangeability

import PaperLib.Order.UpperLower.Covering

/-!
# Tail Prefix Encoding and Centrality / Ergodicity Transfer (`arXiv:2210.08543`)

Lean 4 formalization of finite tail-prefix encoding `encodePrefix` on top of a First-Hit code `p`,
order-preserving prefix extensions onto finite lower sets `K ≥ firstHitIdeal p`, and transfer of
centrality (`isOffsetLatticeCentral_map_decodeTail`) and tail ergodicity
(`isTailErgodic_map_decodeTail`), under standard Lean axioms.

## Main declarations
- **Prefix encoding**: `encodePrefix`, `encodePrefix_lt`, `encodePrefix_add`, `encodePrefix_mem`,
  `encodePrefix_valid`, `exists_encodePrefix_eq_finLowerSet`.
- **Transfer theorems**: `isOffsetLatticeCentral_map_decodeTail`,
  `isTailErgodic_map_decodeTail`.

## Formalization notes
Uses the non-strict `offsetLatticeSequences` repair documented in `LatticeSequences.lean`
(`main.tex`, line 137).
-/

public section

noncomputable section

namespace Papers.arxiv_2210_08543

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal Topology

/-! ### 1. Finite tail-prefix encoding -/

section TailPrefixEncoding

/-- Encode a finite ray word `u : Fin m → (RayIndex I)ᵒᵈ` immediately after a First-Hit prefix
`p : FirstHitCode I`, producing a length-`(p.1.1 + m)` prefix in `Fin d → ℕ`. -/
def encodePrefix {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) (p : FirstHitCode I)
    {m : ℕ} (u : Fin m → (RayIndex I)ᵒᵈ) : Fin (p.1.1 + m) → Fin d → ℕ :=
  fun i ↦
    if hi : (i : ℕ) < p.1.1 then p.1.2 ⟨i, hi⟩
    else
      let j : Fin m := ⟨i - p.1.1, by omega⟩
      let c := OrderDual.ofDual (u j)
      let cnt := (let _ := Classical.decEq (RayIndex I)ᵒᵈ
        (Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < j.1 ∧ u k = u j).card)
      insertCoord c.1.1 (firstHitOffset I p (u j) + cnt) c.2.1

/-- `encodePrefix` agrees with `p.1.2` on indices strictly below `p.1.1`. -/
@[simp]
theorem encodePrefix_lt {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) (p : FirstHitCode I)
    {m : ℕ} (u : Fin m → (RayIndex I)ᵒᵈ) {i : Fin (p.1.1 + m)} (hi : (i : ℕ) < p.1.1) :
    encodePrefix I p u i = p.1.2 ⟨i, hi⟩ := by
  rw [encodePrefix]
  split_ifs
  rfl

/-- `encodePrefix` evaluation at shifted index `p.1.1 + j.1`. -/
theorem encodePrefix_add {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) (p : FirstHitCode I)
    {m : ℕ} (u : Fin m → (RayIndex I)ᵒᵈ) (j : Fin m) :
    encodePrefix I p u ⟨p.1.1 + j.1, by omega⟩ =
      let c := OrderDual.ofDual (u j)
      let cnt := (let _ := Classical.decEq (RayIndex I)ᵒᵈ
        (Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < j.1 ∧ u k = u j).card)
      insertCoord c.1.1 (firstHitOffset I p (u j) + cnt) c.2.1 := by
  rw [encodePrefix]
  split_ifs with h
  · dsimp only at h; omega
  · exact congrArg (fun j' : Fin m ↦
      let c := OrderDual.ofDual (u j')
      let cnt := (let _ := Classical.decEq (RayIndex I)ᵒᵈ
        (Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < j'.1 ∧ u k = u j').card)
      insertCoord c.1.1 (firstHitOffset I p (u j') + cnt) c.2.1)
      (Fin.ext (Nat.add_sub_cancel_left p.1.1 j.1))

/-- Every entry of `encodePrefix I p u` lies in `I.1`. -/
theorem encodePrefix_mem {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) (p : FirstHitCode I)
    {m : ℕ} (u : Fin m → (RayIndex I)ᵒᵈ) (i : Fin (p.1.1 + m)) :
    encodePrefix I p u i ∈ I.1 := by
  rcases lt_or_ge (i : ℕ) p.1.1 with hi | hi
  · rw [encodePrefix_lt I p u hi]; exact ((isFirstHitPrefix_iff I p.1.2).mp p.2).1 ⟨i, hi⟩
  · have hi_eq : i = ⟨p.1.1 + (i.1 - p.1.1), by omega⟩ :=
      Fin.ext (show i.1 = p.1.1 + (i.1 - p.1.1) by omega)
    rw [hi_eq, encodePrefix_add I p u ⟨i.1 - p.1.1, by omega⟩]
    exact rayChain_subset_ideal I _ (insertCoord_mem_rayChain _ _ _)

/-- For any `firstHitOffset I p`-offset lattice word `u`, `encodePrefix I p u` is an injective
order-preserving enumeration of a finite lower set extending `firstHitIdeal p`. -/
theorem encodePrefix_valid {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ)) (p : FirstHitCode I)
    {m : ℕ} {u : Fin m → (RayIndex I)ᵒᵈ}
    (hu : IsOffsetLatticePrefix (firstHitOffset I p) u) :
    let W := encodePrefix I p u
    let H : Set (Fin d → ℕ) :=
      (firstHitIdeal p : Set (Fin d → ℕ)) ∪
        { z | ∃ (d' : (RayIndex I)ᵒᵈ) (j : ℕ), j < wordCount u d' ∧
          z = insertCoord (OrderDual.ofDual d').1.1
            (firstHitOffset I p d' + j) (OrderDual.ofDual d').2.1 }
    Function.Injective W ∧ Set.range W = H ∧ IsLowerSet H ∧
      ∀ ⦃i₁ i₂ : Fin (p.1.1 + m)⦄, W i₁ < W i₂ → i₁ < i₂ := by
  classical
  let W := encodePrefix I p u
  let H : Set (Fin d → ℕ) :=
    (firstHitIdeal p : Set (Fin d → ℕ)) ∪
      { z | ∃ (d' : (RayIndex I)ᵒᵈ) (j : ℕ), j < wordCount u d' ∧
        z = insertCoord (OrderDual.ofDual d').1.1
          (firstHitOffset I p d' + j) (OrderDual.ofDual d').2.1 }
  have hW_notG : ∀ j : Fin m, W ⟨p.1.1 + j.1, by omega⟩ ∉ firstHitIdeal p := fun j hmem ↦ by
    dsimp only [W] at hmem; rw [encodePrefix_add] at hmem
    have hlt := (insertCoord_mem_iff_lt_rayPrefixLen I (firstHitIdeal p)
      (OrderDual.ofDual (u j)) _).mp hmem
    rw [← firstHitOffset_def I p (u j)] at hlt; omega
  have hW_notO : ∀ j : Fin m, W ⟨p.1.1 + j.1, by omega⟩ ∉ overlapLowerSet I := fun j hO ↦
    hW_notG j (overlapLowerSet_le_firstHitIdeal p hO)
  have hW_ray : ∀ j : Fin m,
      rayProj I (W ⟨p.1.1 + j.1, by omega⟩) = some (OrderDual.ofDual (u j)) := fun j ↦ by
    have hnotO := hW_notO j
    dsimp only [W] at hnotO ⊢; rw [encodePrefix_add] at hnotO ⊢
    exact rayProj_insertCoord_of_notMem_overlap I _ hnotO
  have hW_inj : Function.Injective W := fun i₁ i₂ heq ↦ by
    rcases lt_or_ge (i₁ : ℕ) p.1.1 with h1 | h1 <;>
      rcases lt_or_ge (i₂ : ℕ) p.1.1 with h2 | h2
    · dsimp only [W] at heq; rw [encodePrefix_lt I p u h1, encodePrefix_lt I p u h2] at heq
      exact Fin.ext (show i₁.1 = i₂.1 from congrArg (Fin.val : Fin p.1.1 → ℕ)
        (((isFirstHitPrefix_iff I p.1.2).mp p.2).2.1 heq))
    · let j₂ : Fin m := ⟨i₂.1 - p.1.1, by omega⟩
      have hij : (⟨p.1.1 + j₂.1, by omega⟩ : Fin (p.1.1 + m)) = i₂ :=
        Fin.ext (show p.1.1 + j₂.1 = i₂.1 by dsimp [j₂]; omega)
      have hmem : W ⟨p.1.1 + j₂.1, by omega⟩ ∈ firstHitIdeal p := by
        rw [hij, ← heq]; dsimp only [W]; rw [encodePrefix_lt I p u h1]
        exact mem_firstHitIdeal.mpr ⟨⟨i₁, h1⟩, rfl⟩
      exact absurd hmem (hW_notG j₂)
    · let j₁ : Fin m := ⟨i₁.1 - p.1.1, by omega⟩
      have hij : (⟨p.1.1 + j₁.1, by omega⟩ : Fin (p.1.1 + m)) = i₁ :=
        Fin.ext (show p.1.1 + j₁.1 = i₁.1 by dsimp [j₁]; omega)
      have hmem : W ⟨p.1.1 + j₁.1, by omega⟩ ∈ firstHitIdeal p := by
        rw [hij, heq]; dsimp only [W]; rw [encodePrefix_lt I p u h2]
        exact mem_firstHitIdeal.mpr ⟨⟨i₂, h2⟩, rfl⟩
      exact absurd hmem (hW_notG j₁)
    · let j₁ : Fin m := ⟨i₁.1 - p.1.1, by omega⟩
      let j₂ : Fin m := ⟨i₂.1 - p.1.1, by omega⟩
      have hij₁ : (⟨p.1.1 + j₁.1, by omega⟩ : Fin (p.1.1 + m)) = i₁ :=
        Fin.ext (show p.1.1 + j₁.1 = i₁.1 by dsimp [j₁]; omega)
      have hij₂ : (⟨p.1.1 + j₂.1, by omega⟩ : Fin (p.1.1 + m)) = i₂ :=
        Fin.ext (show p.1.1 + j₂.1 = i₂.1 by dsimp [j₂]; omega)
      rw [← hij₁, ← hij₂] at heq
      have hray := (hW_ray j₁).symm.trans (heq ▸ hW_ray j₂)
      have hu_eq : u j₁ = u j₂ := OrderDual.ofDual.injective (Option.some.inj hray)
      dsimp only [W] at heq; rw [encodePrefix_add, encodePrefix_add, hu_eq] at heq
      have hcnt_eq0 := Nat.add_left_cancel ((insertCoord_eq_iff _).mp heq).1
      have hcnt_eq : (Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < j₁.1 ∧ u k = u j₂).card =
          (Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < j₂.1 ∧ u k = u j₂).card := by
        convert hcnt_eq0
      have hlt : j₁.1 < j₂.1 ∨ j₂.1 < j₁.1 ∨ j₁.1 = j₂.1 := by omega
      rcases hlt with h | h | h
      · have hle : (Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < j₁.1 ∧ u k = u j₂).card + 1 ≤
            (Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < j₂.1 ∧ u k = u j₂).card := by
          have hs : insert j₁ (Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < j₁.1 ∧ u k = u j₂) ⊆
              Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < j₂.1 ∧ u k = u j₂ := by
            intro k hk; rcases Finset.mem_insert.mp hk with rfl | hk'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hu_eq⟩
            · have hk'' := (Finset.mem_filter.mp hk').2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk''.1.trans h, hk''.2⟩
          have hnin : j₁ ∉ Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < j₁.1 ∧ u k = u j₂ := by
            simp
          simpa [Finset.card_insert_of_notMem hnin] using Finset.card_le_card hs
        omega
      · have hle : (Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < j₂.1 ∧ u k = u j₂).card + 1 ≤
            (Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < j₁.1 ∧ u k = u j₂).card := by
          have hs : insert j₂ (Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < j₂.1 ∧ u k = u j₂) ⊆
              Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < j₁.1 ∧ u k = u j₂ := by
            intro k hk; rcases Finset.mem_insert.mp hk with rfl | hk'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, rfl⟩
            · have hk'' := (Finset.mem_filter.mp hk').2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk''.1.trans h, hk''.2⟩
          have hnin : j₂ ∉ Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < j₂.1 ∧ u k = u j₂ := by
            simp
          simpa [Finset.card_insert_of_notMem hnin] using Finset.card_le_card hs
        omega
      · dsimp only [j₁, j₂] at h; exact Fin.ext (show i₁.1 = i₂.1 by omega)
  have hrange : Set.range W = H := by
    ext z; simp only [Set.mem_range, H, Set.mem_union, SetLike.mem_coe, mem_firstHitIdeal,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, rfl⟩
      rcases lt_or_ge (i : ℕ) p.1.1 with hi | hi
      · exact Or.inl ⟨⟨i, hi⟩, by dsimp only [W]; rw [encodePrefix_lt I p u hi]⟩
      · right; let j : Fin m := ⟨i.1 - p.1.1, by omega⟩
        have hij : i = ⟨p.1.1 + j.1, by omega⟩ :=
          Fin.ext (show i.1 = p.1.1 + j.1 by dsimp [j]; omega)
        refine ⟨u j, (Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < j.1 ∧ u k = u j).card,
          ?_, ?_⟩
        · rw [wordCount_def, count_prefixMultiset]
          refine Finset.card_lt_card ⟨fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hk).2.2⟩, fun hsub ↦ ?_⟩
          have hj_mem := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
          exact lt_irrefl j.1 (Finset.mem_filter.mp hj_mem).2.1
        · dsimp only [W]; rw [hij, encodePrefix_add]; convert rfl
    · rintro (⟨i, rfl⟩ | ⟨d', l, hl, rfl⟩)
      · exact ⟨⟨i.1, Nat.lt_add_right m i.isLt⟩,
          by dsimp only [W]; rw [encodePrefix_lt I p u i.isLt]⟩
      · have htot : (Finset.univ.filter fun k : Fin m ↦ u k = d').card = wordCount u d' := by
          rw [wordCount_def, count_prefixMultiset]
        have hfind : ∃ j : Fin m, u j = d' ∧
            (Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < j.1 ∧ u k = d').card = l := by
          let S := (Finset.univ.filter fun k : Fin m ↦ u k = d').sort (· ≤ ·)
          have hlS : l < S.length := by
            simpa [S, Finset.length_sort, htot] using hl
          let j : Fin m := S[l]
          have hj_mem : u j = d' := by
            have := (Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem hlS)
            exact (Finset.mem_filter.mp this).2
          have hcard_j :
              (Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < j.1 ∧ u k = d').card = l := by
            have hnodup : S.Nodup := Finset.sort_nodup _ _
            have hsorted : S.SortedLT := Finset.sortedLT_sort _
            have hlt_get := List.pairwise_iff_getElem.mp hsorted.pairwise
            rw [← Finset.card_fin l]
            refine (Finset.card_bij (fun (q : Fin l) _ ↦ S[q.1])
              (fun q _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Fin.lt_def.mp (hlt_get q.1 l (q.isLt.trans hlS) hlS q.isLt), by
                  have hqS := List.getElem_mem (q.isLt.trans hlS)
                  have := (Finset.mem_sort (r := (· ≤ ·))).mp hqS
                  exact (Finset.mem_filter.mp this).2⟩)
              (fun q₁ _ q₂ _ heq ↦ Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp heq))
              fun x hx ↦ ?_).symm
            obtain ⟨hxj, hux⟩ := (Finset.mem_filter.mp hx).2
            have hxS : x ∈ S := (Finset.mem_sort (r := (· ≤ ·))).mpr
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux⟩)
            obtain ⟨q, hq, hxq⟩ := List.mem_iff_getElem.mp hxS
            have hql : q < l := by
              by_contra! hlq
              rcases hlq.eq_or_lt with rfl | hlt
              · exact hxj.ne (congrArg Fin.val hxq.symm)
              · have h_lt := hlt_get l q hlS hq hlt
                rw [hxq] at h_lt
                exact h_lt.not_gt hxj
            exact ⟨⟨q, hql⟩, Finset.mem_univ _, hxq⟩
          exact ⟨j, hj_mem, hcard_j⟩
        obtain ⟨j, rfl, hj_cnt⟩ := hfind
        exact ⟨⟨p.1.1 + j.1, by omega⟩, by
          dsimp only [W]; rw [encodePrefix_add]
          exact congrArg (fun t ↦ insertCoord (OrderDual.ofDual (u j)).1.1
            (firstHitOffset I p (u j) + t) (OrderDual.ofDual (u j)).2.1) (by convert hj_cnt)⟩
  have hH_low : IsLowerSet H := fun z y hyz hz ↦ by
    rcases hz with hzG | ⟨d', l, hl, rfl⟩
    · exact Or.inl ((firstHitIdeal p).mem_of_le hyz hzG)
    · let c := OrderDual.ofDual d'
      have hyI : y ∈ I.1 :=
        I.1.lower hyz (rayChain_subset_ideal I c (insertCoord_mem_rayChain I c _))
      by_cases hyG : y ∈ firstHitIdeal p
      · exact Or.inl hyG
      · right
        have hyO : y ∉ overlapLowerSet I := fun hO ↦ hyG (overlapLowerSet_le_firstHitIdeal p hO)
        obtain ⟨c', hc'_ray, _⟩ := existsUnique_rayChain_of_mem_sdiff_overlap I hyI hyO
        have hrc' : rayProj I y = some c' := (rayProj_eq_some_iff I y c').mpr ⟨hyI, hyO, hc'_ray⟩
        have hrc : rayProj I (insertCoord c.1.1 (firstHitOffset I p d' + l) c.2.1) = some c :=
          rayProj_insertCoord_of_notMem_overlap I c fun hO ↦ by
            have hlt := (insertCoord_mem_iff_lt_rayPrefixLen I (firstHitIdeal p) c _).mp
              (overlapLowerSet_le_firstHitIdeal p hO)
            rw [← firstHitOffset_def I p d'] at hlt; omega
        have hc_le : c' ≤ c := rayProj_le_of_le hrc' hrc hyz
        obtain ⟨k', rfl⟩ := mem_rayChain.mp hc'_ray
        have hL'_le : firstHitOffset I p (OrderDual.toDual c') ≤ k' := by
          by_contra! hlt
          rw [firstHitOffset_def, OrderDual.ofDual_toDual] at hlt
          exact hyG ((insertCoord_mem_iff_lt_rayPrefixLen I (firstHitIdeal p) c' k').mpr hlt)
        have hfst : c'.1 = c.1 := rayIndex_fst_eq_of_le hc_le
        have hk'_le : k' ≤ firstHitOffset I p d' + l := by
          have hyz_coord := hyz c'.1.1
          have ins_eq : ∀ {i₁ i₂ : Fin d} (_ : i₁ = i₂) (k : ℕ) (y : { j : Fin d // j ≠ i₁ } → ℕ),
              (insertCoord i₁ k y) i₂ = k := by
            rintro _ _ rfl _ _; exact insertCoord_apply_self _ _ _
          have hr_val : (insertCoord c.1.1 (firstHitOffset I p d' + l) c.2.1) c'.1.1 =
              firstHitOffset I p d' + l := ins_eq (congrArg Subtype.val hfst.symm) _ _
          rw [insertCoord_apply_self, hr_val] at hyz_coord; exact hyz_coord
        refine ⟨OrderDual.toDual c', k' - firstHitOffset I p (OrderDual.toDual c'), ?_, ?_⟩
        · rcases eq_or_lt_of_le hc_le with hc_eq | hc_lt
          · have hc_eq' : OrderDual.toDual c' = d' := by
              rw [hc_eq]; exact OrderDual.toDual_ofDual d'
            rw [hc_eq']; omega
          · have hdual_lt : d' < OrderDual.toDual c' := hc_lt
            have hlat := (isOffsetLatticePrefix_iff (firstHitOffset I p) u).mp hu hdual_lt m le_rfl
            have hwc : ∀ q : (RayIndex I)ᵒᵈ,
                (Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < m ∧ u k = q).card = wordCount u q :=
              fun q ↦ by
                rw [wordCount_def, count_prefixMultiset]; congr 1; ext k; simp
            rw [hwc d', hwc (OrderDual.toDual c')] at hlat
            omega
        · simp [Nat.add_sub_of_le hL'_le]
  have hW_mono : ∀ ⦃i₁ i₂ : Fin (p.1.1 + m)⦄, W i₁ < W i₂ → i₁ < i₂ := fun i₁ i₂ hlt ↦ by
    rcases lt_or_ge (i₁ : ℕ) p.1.1 with h1 | h1 <;>
      rcases lt_or_ge (i₂ : ℕ) p.1.1 with h2 | h2
    · dsimp only [W] at hlt; rw [encodePrefix_lt I p u h1, encodePrefix_lt I p u h2] at hlt
      exact ((isFirstHitPrefix_iff I p.1.2).mp p.2).2.2.1 hlt
    · exact Fin.lt_def.mpr (by omega)
    · let j₁ : Fin m := ⟨i₁.1 - p.1.1, by omega⟩
      have hij₁ : (⟨p.1.1 + j₁.1, by omega⟩ : Fin (p.1.1 + m)) = i₁ :=
        Fin.ext (show p.1.1 + j₁.1 = i₁.1 by dsimp [j₁]; omega)
      have hmem : W i₂ ∈ firstHitIdeal p := by
        dsimp only [W]; rw [encodePrefix_lt I p u h2]; exact mem_firstHitIdeal.mpr ⟨⟨i₂, h2⟩, rfl⟩
      exact absurd (hij₁ ▸ ((firstHitIdeal p).mem_of_le hlt.le hmem)) (hW_notG j₁)
    · let j₁ : Fin m := ⟨i₁.1 - p.1.1, by omega⟩
      let j₂ : Fin m := ⟨i₂.1 - p.1.1, by omega⟩
      have hij₁ : (⟨p.1.1 + j₁.1, by omega⟩ : Fin (p.1.1 + m)) = i₁ :=
        Fin.ext (show p.1.1 + j₁.1 = i₁.1 by dsimp [j₁]; omega)
      have hij₂ : (⟨p.1.1 + j₂.1, by omega⟩ : Fin (p.1.1 + m)) = i₂ :=
        Fin.ext (show p.1.1 + j₂.1 = i₂.1 by dsimp [j₂]; omega)
      rw [← hij₁, ← hij₂] at hlt
      have hc_le : OrderDual.ofDual (u j₁) ≤ OrderDual.ofDual (u j₂) :=
        rayProj_le_of_le (hW_ray j₁) (hW_ray j₂) hlt.le
      have hfst : (OrderDual.ofDual (u j₁)).1 = (OrderDual.ofDual (u j₂)).1 :=
        rayIndex_fst_eq_of_le hc_le
      have hk_le : firstHitOffset I p (u j₁) +
            (Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < j₁.1 ∧ u k = u j₁).card ≤
          firstHitOffset I p (u j₂) +
            (Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < j₂.1 ∧ u k = u j₂).card := by
        have hcoord := hlt.le (OrderDual.ofDual (u j₁)).1.1
        have h1' : (W ⟨p.1.1 + j₁.1, by omega⟩) (OrderDual.ofDual (u j₁)).1.1 =
            firstHitOffset I p (u j₁) +
              (Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < j₁.1 ∧ u k = u j₁).card := by
          dsimp only [W]; rw [encodePrefix_add, insertCoord_apply_self]; convert rfl
        have ins_eq : ∀ {i₁ i₂ : Fin d} (_ : i₁ = i₂) (k : ℕ) (y : { j : Fin d // j ≠ i₁ } → ℕ),
            (insertCoord i₁ k y) i₂ = k := by
          rintro _ _ rfl _ _; exact insertCoord_apply_self _ _ _
        have h2' : (W ⟨p.1.1 + j₂.1, by omega⟩) (OrderDual.ofDual (u j₁)).1.1 =
            firstHitOffset I p (u j₂) +
              (Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < j₂.1 ∧ u k = u j₂).card := by
          dsimp only [W]; rw [encodePrefix_add]; dsimp only
          have h0 : (let _ := Classical.decEq (RayIndex I)ᵒᵈ
              (Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < j₂.1 ∧ u k = u j₂).card) =
              (Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < j₂.1 ∧ u k = u j₂).card := by
            convert rfl
          rw [h0]
          exact ins_eq (congrArg Subtype.val hfst.symm) _ _
        rw [h1', h2'] at hcoord; exact hcoord
      rcases eq_or_lt_of_le hc_le with heq | hc_lt
      · have hu_eq : u j₁ = u j₂ := OrderDual.ofDual.injective heq
        have hcnt_lt : (Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < j₁.1 ∧ u k = u j₁).card <
            (Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < j₂.1 ∧ u k = u j₂).card := by
          rw [hu_eq] at hk_le
          rcases lt_or_eq_of_le hk_le with h | heq_k
          · rw [hu_eq]; omega
          · exfalso; apply hlt.ne
            dsimp only [W]; rw [encodePrefix_add, encodePrefix_add, hu_eq]
            exact congrArg (fun t ↦ insertCoord (OrderDual.ofDual (u j₂)).1.1 t
              (OrderDual.ofDual (u j₂)).2.1) (by convert heq_k)
        by_contra! hj_ge
        have hj_le : j₂ ≤ j₁ := Fin.le_def.mpr (by
          have := Fin.le_def.mp hj_ge; dsimp [j₁, j₂]; omega)
        have hmono : (Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < j₂.1 ∧ u k = u j₂).card ≤
            (Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < j₁.1 ∧ u k = u j₁).card := by
          rw [hu_eq]
          exact Finset.card_le_card fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hk).2.1.trans_le (Fin.le_def.mp hj_le),
            (Finset.mem_filter.mp hk).2.2⟩
        omega
      · have hdual_lt : u j₂ < u j₁ := hc_lt
        by_contra! hj_ge
        have hle_j : j₂ ≤ j₁ := Fin.le_def.mpr (by
          have := Fin.le_def.mp hj_ge; dsimp [j₁, j₂]; omega)
        rcases hle_j.eq_or_lt with hjeq | hj_lt
        · rw [hjeq] at hdual_lt; exact absurd rfl hdual_lt.ne
        · have hlat := (isOffsetLatticePrefix_iff (firstHitOffset I p) u).mp hu hdual_lt j₁.1
            j₁.isLt.le
          have hlt_cnt : (Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < j₂.1 ∧ u k = u j₂).card + 1 ≤
              (Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < j₁.1 ∧ u k = u j₂).card := by
            have hs : insert j₂
                (Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < j₂.1 ∧ u k = u j₂) ⊆
                Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < j₁.1 ∧ u k = u j₂ := by
              intro k hk; rcases Finset.mem_insert.mp hk with rfl | hk'
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_lt, rfl⟩
              · have hk'' := (Finset.mem_filter.mp hk').2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk''.1.trans hj_lt, hk''.2⟩
            have hnin : j₂ ∉ Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < j₂.1 ∧ u k = u j₂ := by
              simp
            simpa [Finset.card_insert_of_notMem hnin] using Finset.card_le_card hs
          omega
  exact ⟨hW_inj, hrange, hH_low, hW_mono⟩

/-- Given a First-Hit code `p` and any finite lower set `K` with `firstHitIdeal p ≤ K` and
`K.toLowerSet ≤ I.1`, there exists an `firstHitOffset I p`-offset lattice word `u` of length
`K.card - p.1.1` whose encoded prefix `encodePrefix I p u` enumerates `K`. -/
theorem exists_encodePrefix_eq_finLowerSet {d : ℕ} (I : MinOneIdealPoset (Fin d → ℕ))
    (p : FirstHitCode I) {K : FinLowerSet (Fin d → ℕ)} (hpK : firstHitIdeal p ≤ K)
    (hKI : K.toLowerSet ≤ I.1) :
    ∃ u : Fin (K.card - p.1.1) → (RayIndex I)ᵒᵈ,
      IsOffsetLatticePrefix (firstHitOffset I p) u ∧
      (∀ d' : (RayIndex I)ᵒᵈ,
        wordCount u d' = rayPrefixLen I K (OrderDual.ofDual d') - firstHitOffset I p d') ∧
      Set.range (encodePrefix I p u) = (K : Set (Fin d → ℕ)) := by
  classical
  let D : Finset (Fin d → ℕ) := K.toFinset \ (firstHitIdeal p).toFinset
  have hD_card : D.card = K.card - p.1.1 := by
    rw [Finset.card_sdiff_of_subset (FinLowerSet.toFinset_subset_iff.mpr hpK),
      ← FinLowerSet.card_def, ← FinLowerSet.card_def, card_firstHitIdeal]
  obtain ⟨e, he⟩ := Order.exists_linearExtension ↥D
  let m := K.card - p.1.1
  have hm_eq : m = Fintype.card ↥D := by rw [Fintype.card_coe, hD_card]
  let v : Fin m → Fin d → ℕ := fun j ↦ (e (Fin.cast hm_eq j)).1
  have hv_memD : ∀ j : Fin m, v j ∈ D := fun j ↦ (e (Fin.cast hm_eq j)).2
  have hv_memK : ∀ j : Fin m, v j ∈ K := fun j ↦
    FinLowerSet.mem_toFinset.mp (Finset.mem_sdiff.mp (hv_memD j)).1
  have hv_notG : ∀ j : Fin m, v j ∉ firstHitIdeal p := fun j hmem ↦
    (Finset.mem_sdiff.mp (hv_memD j)).2 (FinLowerSet.mem_toFinset.mpr hmem)
  have hv_inj : Function.Injective v := fun j₁ j₂ h ↦
    Fin.cast_injective hm_eq (e.injective (Subtype.ext h))
  have hv_surj : ∀ z ∈ D, ∃ j : Fin m, v j = z := fun z hz ↦
    ⟨Fin.cast hm_eq.symm (e.symm ⟨z, hz⟩), by simp [v]⟩
  have hv_ord : ∀ ⦃j₁ j₂ : Fin m⦄, v j₁ < v j₂ → j₁ < j₂ := fun j₁ j₂ hlt ↦ by
    have hle : e (Fin.cast hm_eq j₁) ≤ e (Fin.cast hm_eq j₂) := hlt.le
    have hsymm := he hle
    rw [e.symm_apply_apply, e.symm_apply_apply] at hsymm
    exact lt_of_le_of_ne (by simpa using hsymm) fun heq ↦ hlt.ne (congrArg v heq)
  let u : Fin m → (RayIndex I)ᵒᵈ := fun j ↦ tailRayProj I (v j)
  have hu_ray : ∀ (j : Fin m) (c : RayIndex I), u j = OrderDual.toDual c ↔ v j ∈ rayChain I c := by
    intro j c
    have hvI : v j ∈ I.1 := hKI (hv_memK j)
    have hvO : v j ∉ overlapLowerSet I := fun hO ↦
      hv_notG j (overlapLowerSet_le_firstHitIdeal p hO)
    obtain ⟨c', hc', _⟩ := existsUnique_rayChain_of_mem_sdiff_overlap I hvI hvO
    have hrp : rayProj I (v j) = some c' := (rayProj_eq_some_iff I (v j) c').mpr ⟨hvI, hvO, hc'⟩
    rw [show u j = OrderDual.toDual c' from tailRayProj_eq_of_rayProj hrp, OrderDual.toDual_inj]
    exact ⟨fun h ↦ h ▸ hc', fun hc ↦
      (existsUnique_rayChain_of_mem_sdiff_overlap I hvI hvO).unique hc' hc⟩
  have hprefix_sub : ∀ {k : ℕ} (hk : k ≤ m) (d' : (RayIndex I)ᵒᵈ),
      (Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < k ∧ u j = d').card +
        firstHitOffset I p d' =
        let Gk : Set (Fin d → ℕ) :=
          (firstHitIdeal p : Set (Fin d → ℕ)) ∪ { z | ∃ j : Fin m, (j : ℕ) < k ∧ v j = z }
        (K.toFinset.filter fun z ↦
          z ∈ Gk ∩ rayChain I (OrderDual.ofDual d')).card := by
    intro k hk d'
    let c := OrderDual.ofDual d'
    let Gk : Set (Fin d → ℕ) :=
      (firstHitIdeal p : Set (Fin d → ℕ)) ∪ { z | ∃ j : Fin m, (j : ℕ) < k ∧ v j = z }
    have hdisj : Disjoint
        (K.toFinset.filter fun z ↦ z ∈ (firstHitIdeal p : Set _) ∩ rayChain I c)
        (K.toFinset.filter fun z ↦ z ∈ { z | ∃ j : Fin m, (j : ℕ) < k ∧ v j = z } ∩
          rayChain I c) := by
      rw [Finset.disjoint_filter]
      intro z _ h1 h2
      obtain ⟨j, _, rfl⟩ := h2.1
      exact hv_notG j h1.1
    have hunion : (K.toFinset.filter fun z ↦ z ∈ Gk ∩ rayChain I c) =
        (K.toFinset.filter fun z ↦ z ∈ (firstHitIdeal p : Set _) ∩ rayChain I c) ∪
          (K.toFinset.filter fun z ↦ z ∈ { z | ∃ j : Fin m, (j : ℕ) < k ∧ v j = z } ∩
            rayChain I c) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_union, Gk, Set.mem_inter_iff,
        Set.mem_union, Set.mem_ofPred_eq]; tauto
    have hc1 : (K.toFinset.filter fun z ↦ z ∈ (firstHitIdeal p : Set _) ∩ rayChain I c).card =
        firstHitOffset I p d' := by
      rw [firstHitOffset_def, rayPrefixLen_def]
      refine (Finset.card_bij (fun z _ ↦ z c.1.1)
        (fun z hz ↦ ?_) (fun z₁ hz₁ z₂ hz₂ heq ↦ ?_) (fun t ht ↦ ?_))
      · obtain ⟨_, hzG, hzc⟩ := Finset.mem_filter.mp hz
        obtain ⟨t, rfl⟩ := mem_rayChain.mp hzc
        rw [insertCoord_apply_self, Set.Finite.mem_toFinset]
        exact hzG
      · obtain ⟨_, _, hzc₁⟩ := Finset.mem_filter.mp hz₁
        obtain ⟨_, _, hzc₂⟩ := Finset.mem_filter.mp hz₂
        obtain ⟨t₁, rfl⟩ := mem_rayChain.mp hzc₁
        obtain ⟨t₂, rfl⟩ := mem_rayChain.mp hzc₂
        simp only [insertCoord_apply_self] at heq; subst heq; rfl
      · rw [Set.Finite.mem_toFinset] at ht
        refine ⟨insertCoord c.1.1 t c.2.1, Finset.mem_filter.mpr
          ⟨FinLowerSet.mem_toFinset.mpr (hpK ht), ht, insertCoord_mem_rayChain I c t⟩, by simp⟩
    have hc2 : (K.toFinset.filter fun z ↦
          z ∈ { z | ∃ j : Fin m, (j : ℕ) < k ∧ v j = z } ∩ rayChain I c).card =
        (Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < k ∧ u j = d').card := by
      refine (Finset.card_bij (fun j _ ↦ v j)
        (fun j hj ↦ ?_) (fun _ _ _ _ heq ↦ hv_inj heq) (fun z hz ↦ ?_)).symm
      · obtain ⟨_, hjk, huj⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨FinLowerSet.mem_toFinset.mpr (hv_memK j),
          ⟨j, hjk, rfl⟩, (hu_ray j c).mp (huj.trans (OrderDual.toDual_ofDual d').symm)⟩
      · obtain ⟨_, ⟨j, hjk, rfl⟩, hzc⟩ := Finset.mem_filter.mp hz
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk,
          ((hu_ray j c).mpr hzc).trans (OrderDual.toDual_ofDual d')⟩, rfl⟩
    dsimp only [Gk]
    rw [hunion, Finset.card_union_of_disjoint hdisj, hc1, hc2, Nat.add_comm]
  have hlat : IsOffsetLatticePrefix (firstHitOffset I p) u := by
    rw [isOffsetLatticePrefix_iff]
    intro a b hba k hk
    have hlt_ray : OrderDual.ofDual a < OrderDual.ofDual b := hba
    let Gk : Set (Fin d → ℕ) :=
      (firstHitIdeal p : Set (Fin d → ℕ)) ∪ { z | ∃ j : Fin m, (j : ℕ) < k ∧ v j = z }
    have hGk_low : IsLowerSet Gk := fun z y hyz hz ↦ by
      rcases hz with hzG | ⟨j, hj, rfl⟩
      · exact Or.inl ((firstHitIdeal p).mem_of_le hyz hzG)
      · by_cases hyG : y ∈ firstHitIdeal p
        · exact Or.inl hyG
        · have hyD : y ∈ D := Finset.mem_sdiff.mpr
            ⟨FinLowerSet.mem_toFinset.mpr (K.mem_of_le hyz (hv_memK j)),
              fun hmem ↦ hyG (FinLowerSet.mem_toFinset.mp hmem)⟩
          obtain ⟨j', hj'⟩ := hv_surj y hyD
          rcases eq_or_lt_of_le hyz with rfl | hlt
          · exact Or.inr ⟨j, hj, rfl⟩
          · exact Or.inr ⟨j', (Fin.lt_def.mp (hv_ord (hj'.symm ▸ hlt))).trans hj, hj'⟩
    have hGk_fin : Gk.Finite := (firstHitIdeal p).finite.union
      ((Set.finite_range v).subset fun _ ⟨j, _, hj⟩ ↦ ⟨j, hj⟩)
    let GkFin : FinLowerSet (Fin d → ℕ) := ⟨⟨Gk, hGk_low⟩, hGk_fin⟩
    have hGk_len : ∀ d' : (RayIndex I)ᵒᵈ,
        (Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < k ∧ u j = d').card +
          firstHitOffset I p d' = rayPrefixLen I GkFin (OrderDual.ofDual d') := fun d' ↦ by
      rw [hprefix_sub hk d', rayPrefixLen_def]
      refine Finset.card_bij (fun z _ ↦ z (OrderDual.ofDual d').1.1)
        (fun z hz ↦ by
          obtain ⟨_, hzG, hzc⟩ := Finset.mem_filter.mp hz
          obtain ⟨t, rfl⟩ := mem_rayChain.mp hzc
          rw [insertCoord_apply_self, Set.Finite.mem_toFinset]; exact hzG)
        (fun z₁ hz₁ z₂ hz₂ heq ↦ by
          obtain ⟨_, _, hzc₁⟩ := Finset.mem_filter.mp hz₁
          obtain ⟨_, _, hzc₂⟩ := Finset.mem_filter.mp hz₂
          obtain ⟨t₁, rfl⟩ := mem_rayChain.mp hzc₁
          obtain ⟨t₂, rfl⟩ := mem_rayChain.mp hzc₂
          simp only [insertCoord_apply_self] at heq; subst heq; rfl)
        (fun t ht ↦ by
          rw [Set.Finite.mem_toFinset] at ht
          have hmemK : insertCoord (OrderDual.ofDual d').1.1 t (OrderDual.ofDual d').2.1 ∈ K := by
            rcases ht with h1 | ⟨j, _, hj⟩
            · exact hpK h1
            · exact hj ▸ hv_memK j
          exact ⟨insertCoord (OrderDual.ofDual d').1.1 t (OrderDual.ofDual d').2.1,
            Finset.mem_filter.mpr ⟨FinLowerSet.mem_toFinset.mpr hmemK, ht,
              insertCoord_mem_rayChain I _ t⟩, by simp⟩)
    rw [hGk_len b, hGk_len a]
    exact rayPrefixLen_antitone I GkFin hlt_ray.le
  have hwc : ∀ d' : (RayIndex I)ᵒᵈ,
      wordCount u d' = rayPrefixLen I K (OrderDual.ofDual d') - firstHitOffset I p d' := by
    intro d'
    have hpre := hprefix_sub le_rfl d'
    have hwc_eq : (Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < m ∧ u j = d').card =
        wordCount u d' := by
      rw [wordCount_def, count_prefixMultiset]; congr 1; ext j; simp
    have hK_eq : (K.toFinset.filter fun z ↦
          z ∈ ((firstHitIdeal p : Set _) ∪ { z | ∃ j : Fin m, (j : ℕ) < m ∧ v j = z }) ∩
            rayChain I (OrderDual.ofDual d')).card =
        rayPrefixLen I K (OrderDual.ofDual d') := by
      rw [rayPrefixLen_def]
      refine Finset.card_bij (fun z _ ↦ z (OrderDual.ofDual d').1.1)
        (fun z hz ↦ by
          obtain ⟨hzK, _, hzc⟩ := Finset.mem_filter.mp hz
          obtain ⟨t, rfl⟩ := mem_rayChain.mp hzc
          rw [insertCoord_apply_self, Set.Finite.mem_toFinset]
          exact FinLowerSet.mem_toFinset.mp hzK)
        (fun z₁ hz₁ z₂ hz₂ heq ↦ by
          obtain ⟨_, _, hzc₁⟩ := Finset.mem_filter.mp hz₁
          obtain ⟨_, _, hzc₂⟩ := Finset.mem_filter.mp hz₂
          obtain ⟨t₁, rfl⟩ := mem_rayChain.mp hzc₁
          obtain ⟨t₂, rfl⟩ := mem_rayChain.mp hzc₂
          simp only [insertCoord_apply_self] at heq; subst heq; rfl)
        (fun t ht ↦ by
          rw [Set.Finite.mem_toFinset] at ht
          let z := insertCoord (OrderDual.ofDual d').1.1 t (OrderDual.ofDual d').2.1
          have hz_un : z ∈ (firstHitIdeal p : Set _) ∪
              { z | ∃ j : Fin m, (j : ℕ) < m ∧ v j = z } := by
            by_cases hzG : z ∈ firstHitIdeal p
            · exact Or.inl hzG
            · obtain ⟨j, hj⟩ := hv_surj z (Finset.mem_sdiff.mpr ⟨FinLowerSet.mem_toFinset.mpr ht,
                fun hm ↦ hzG (FinLowerSet.mem_toFinset.mp hm)⟩)
              exact Or.inr ⟨j, j.isLt, hj⟩
          exact ⟨z, Finset.mem_filter.mpr ⟨FinLowerSet.mem_toFinset.mpr ht, hz_un,
            insertCoord_mem_rayChain I _ t⟩, by simp [z]⟩)
    rw [hwc_eq, hK_eq] at hpre
    omega
  refine ⟨u, hlat, hwc, ?_⟩
  rw [(encodePrefix_valid I p hlat).2.1]
  ext z
  simp only [Set.mem_union, SetLike.mem_coe, Set.mem_ofPred_eq, hwc]
  constructor
  · rintro (hzG | ⟨d', j, hj, rfl⟩)
    · exact hpK hzG
    · have hk : firstHitOffset I p d' + j < rayPrefixLen I K (OrderDual.ofDual d') := by
        have hle : firstHitOffset I p d' ≤ rayPrefixLen I K (OrderDual.ofDual d') := by
          rw [firstHitOffset_def]; exact rayPrefixLen_mono I hpK _
        omega
      exact (insertCoord_mem_iff_lt_rayPrefixLen I K (OrderDual.ofDual d') _).mpr hk
  · intro hzK
    by_cases hzG : z ∈ firstHitIdeal p
    · exact Or.inl hzG
    · have hzO : z ∉ overlapLowerSet I := fun hO ↦ hzG (overlapLowerSet_le_firstHitIdeal p hO)
      obtain ⟨c, hc_ray, _⟩ := existsUnique_rayChain_of_mem_sdiff_overlap I (hKI hzK) hzO
      obtain ⟨k, rfl⟩ := mem_rayChain.mp hc_ray
      have hk_K : k < rayPrefixLen I K c :=
        (insertCoord_mem_iff_lt_rayPrefixLen I K c k).mp hzK
      have hk_G : firstHitOffset I p (OrderDual.toDual c) ≤ k := by
        by_contra! hlt
        rw [firstHitOffset_def, OrderDual.ofDual_toDual] at hlt
        exact hzG ((insertCoord_mem_iff_lt_rayPrefixLen I (firstHitIdeal p) c k).mpr hlt)
      refine Or.inr ⟨OrderDual.toDual c, k - firstHitOffset I p (OrderDual.toDual c),
        ?_, by simp [Nat.add_sub_of_le hk_G]⟩
      rw [firstHitOffset_def, OrderDual.ofDual_toDual] at hk_G ⊢
      have hle : rayPrefixLen I (firstHitIdeal p) c ≤ rayPrefixLen I K c :=
        rayPrefixLen_mono I hpK c
      omega

end TailPrefixEncoding

/-! ### 2. Transfer of centrality and tail ergodicity -/

section TailTransfer

/-- Transfer of `IsIdealCentral I μ` to `IsOffsetLatticeCentral (RayIndex I)ᵒᵈ (firstHitOffset I p)`
on the pushforward `(μ.restrict (prefixCyl p.1.2)).map (decodeTail I p.1.1)`. -/
theorem isOffsetLatticeCentral_map_decodeTail {d : ℕ} {I : MinOneIdealPoset (Fin d → ℕ)}
    {μ : Measure (ℕ → Fin d → ℕ)} (hcent : IsIdealCentral I μ) (p : FirstHitCode I)
    [MeasurableSpace (RayIndex I)ᵒᵈ] [DiscreteMeasurableSpace (RayIndex I)ᵒᵈ] :
    IsOffsetLatticeCentral (RayIndex I)ᵒᵈ (firstHitOffset I p)
      ((μ.restrict (prefixCyl p.1.2)).map (decodeTail I p.1.1)) := by
  classical
  let N := p.1.1
  let ν := (μ.restrict (prefixCyl p.1.2)).map (decodeTail I N)
  have hcompl_ideal : μ (IdealNumberingSeq I)ᶜ = 0 :=
    ((isSetCentral_iff _ μ).mp ((isIdealCentral_iff _ _).mp hcent)).1
  rw [isOffsetLatticeCentral_iff]
  refine ⟨?_, ?_⟩
  · rw [Measure.map_apply (measurable_decodeTail I N)
        (measurableSet_offsetLatticeSequences _).compl,
      Measure.restrict_apply ((measurable_decodeTail I N)
        (measurableSet_offsetLatticeSequences _).compl)]
    refine measure_mono_null (fun x hx ↦ ?_) hcompl_ideal
    intro hxI
    exact hx.1 (decodeTail_mem_of_mem_idealNumberingSeq hx.2 hxI).1
  · intro m u₁ u₂ hu₁ hu₂ hm B hB
    let W₁ := encodePrefix I p u₁
    let W₂ := encodePrefix I p u₂
    have hV₁ := encodePrefix_valid I p hu₁
    have hV₂ := encodePrefix_valid I p hu₂
    have hwc_eq : ∀ d' : (RayIndex I)ᵒᵈ, wordCount u₁ d' = wordCount u₂ d' := fun d' ↦ by
      simp [wordCount_def, hm]
    have hH_eq : Set.range W₁ = Set.range W₂ := by
      rw [hV₁.2.1, hV₂.2.1]; simp_rw [hwc_eq]
    have hmult_W : prefixMultiset W₁ = prefixMultiset W₂ := by
      rw [Multiset.ext]
      intro z
      rw [count_prefixMultiset, count_prefixMultiset]
      by_cases hz : z ∈ Set.range W₁
      · have hz2 : z ∈ Set.range W₂ := hH_eq ▸ hz
        obtain ⟨i₁, hi₁⟩ := hz
        obtain ⟨i₂, hi₂⟩ := hz2
        rw [Finset.card_eq_one.mpr ⟨i₁, by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h ↦ hV₁.1 (h.trans hi₁.symm), fun h ↦ h ▸ hi₁⟩⟩,
          Finset.card_eq_one.mpr ⟨i₂, by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h ↦ hV₂.1 (h.trans hi₂.symm), fun h ↦ h ▸ hi₂⟩⟩]
      · have hz2 : z ∉ Set.range W₂ := hH_eq ▸ hz
        rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ h ↦ hz ⟨i, h⟩),
          Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ h ↦ hz2 ⟨i, h⟩)]
    have htail_iff : ∀ t : ℕ → Fin d → ℕ,
        prependPrefix W₁ t ∈ IdealNumberingSeq I ↔ prependPrefix W₂ t ∈ IdealNumberingSeq I := by
      intro t
      rw [prependPrefix_mem_idealNumberingSeq_iff (encodePrefix_mem I p u₁) hV₁.1 hV₁.2.1
          hV₁.2.2.1 hV₁.2.2.2 t,
        prependPrefix_mem_idealNumberingSeq_iff (encodePrefix_mem I p u₂) hV₂.1 hV₂.2.1
          hV₂.2.2.1 hV₂.2.2.2 t,
        ← hV₁.2.1, ← hV₂.2.1, hH_eq]
    have hpre_eq : ∀ {u : Fin m → (RayIndex I)ᵒᵈ} (W : Fin (N + m) → Fin d → ℕ),
        W = encodePrefix I p u → (W = W₁ ∨ W = W₂) →
        ((decodeTail I N ⁻¹' (prefixCyl u ∩ shiftTail m ⁻¹' B)) ∩ prefixCyl p.1.2) ∩
          IdealNumberingSeq I =
        (prefixCyl W ∩ (shiftTail (N + m)) ⁻¹' ((decodeTail I 0 ⁻¹' B) ∩
          { t | prependPrefix W₁ t ∈ IdealNumberingSeq I ∧
            prependPrefix W₂ t ∈ IdealNumberingSeq I })) := by
      intro u W hW_eq hW_or; subst hW_eq; ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨⟨hu, hB⟩, hcyl⟩, hxI⟩
        have hu' : ∀ i : Fin m, decodeTail I N x i = u i := mem_prefixCyl.mp hu
        have hx_enc : encodeSeq I p (decodeTail I N x) = x := encodeSeq_decodeTail_eq hcyl hxI
        have hW_cyl : x ∈ prefixCyl (encodePrefix I p u) := mem_prefixCyl.mpr fun i ↦ by
          rcases lt_or_ge (i : ℕ) N with hi | hi
          · rw [encodePrefix_lt I p u hi]; exact mem_prefixCyl.mp hcyl ⟨i, hi⟩
          · let j : Fin m := ⟨i.1 - N, by omega⟩
            have hadd : N + j.1 = i.1 := Nat.add_sub_of_le hi
            have hij : i = ⟨p.1.1 + j.1, by omega⟩ :=
              Fin.ext (show i.1 = p.1.1 + j.1 from hadd.symm)
            rw [← hx_enc]; conv_lhs => rw [show (i : ℕ) = p.1.1 + j.1 from hadd.symm]
            rw [encodeSeq_add, hij, encodePrefix_add]
            have hcnt_eq : prefixCount (decodeTail I N x) j.1 (decodeTail I N x j.1) =
                (Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < j.1 ∧ u k = u j).card := by
              rw [prefixCount_def]
              refine Finset.card_bij
                (fun k hk ↦ ⟨k, (Finset.mem_range.mp (Finset.mem_filter.mp hk).1).trans j.isLt⟩)
                (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  Finset.mem_range.mp (Finset.mem_filter.mp hk).1, by
                  have hk_lt := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
                  have heq_r := (Finset.mem_filter.mp hk).2
                  rw [← hu' ⟨k, hk_lt.trans j.isLt⟩, ← hu' j]; exact heq_r⟩)
                (fun _ _ _ _ h ↦ congrArg Fin.val h)
                (fun k hk ↦ ⟨k.1, Finset.mem_filter.mpr
                  ⟨Finset.mem_range.mpr (Finset.mem_filter.mp hk).2.1,
                    by rw [hu' k, hu' j]; exact (Finset.mem_filter.mp hk).2.2⟩, Fin.eta _ _⟩)
            dsimp only [N] at hu' hcnt_eq ⊢
            rw [hcnt_eq, hu' j]; convert rfl
        have htail_dec : shiftTail m (decodeTail I N x) = decodeTail I 0 (shiftTail (N + m) x) :=
          decodeTail_shiftTail I N m x
        have hx_pre : prependPrefix (encodePrefix I p u) (shiftTail (N + m) x) = x :=
          prependPrefix_shiftTail_eq hW_cyl
        have hx_tail12 : prependPrefix W₁ (shiftTail (N + m) x) ∈ IdealNumberingSeq I ∧
            prependPrefix W₂ (shiftTail (N + m) x) ∈ IdealNumberingSeq I := by
          have hmem : prependPrefix (encodePrefix I p u) (shiftTail (N + m) x) ∈
              IdealNumberingSeq I := hx_pre.symm ▸ hxI
          rcases hW_or with hu_eq | hu_eq
          · rw [hu_eq] at hmem; exact ⟨hmem, (htail_iff _).mp hmem⟩
          · rw [hu_eq] at hmem; exact ⟨(htail_iff _).mpr hmem, hmem⟩
        exact ⟨hW_cyl, by rwa [← htail_dec], hx_tail12⟩
      · rintro ⟨hW_cyl, hB, ht1, ht2⟩
        have hcyl_p : x ∈ prefixCyl p.1.2 := mem_prefixCyl.mpr fun i ↦ by
          have := mem_prefixCyl.mp hW_cyl ⟨i.1, Nat.lt_add_right m i.isLt⟩
          rwa [encodePrefix_lt I p u i.isLt] at this
        have hxI : x ∈ IdealNumberingSeq I := by
          rw [← prependPrefix_shiftTail_eq hW_cyl]
          rcases hW_or with hu_eq | hu_eq <;> rwa [hu_eq]
        have htail_dec : shiftTail m (decodeTail I N x) = decodeTail I 0 (shiftTail (N + m) x) :=
          decodeTail_shiftTail I N m x
        refine ⟨⟨⟨mem_prefixCyl.mpr fun j ↦ ?_, by rwa [htail_dec]⟩, hcyl_p⟩, hxI⟩
        have hmemW : x (N + j.1) = insertCoord (OrderDual.ofDual (u j)).1.1
            (firstHitOffset I p (u j) + (let _ := Classical.decEq (RayIndex I)ᵒᵈ
              (Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < j.1 ∧ u k = u j).card))
            (OrderDual.ofDual (u j)).2.1 := by
          have h0 := mem_prefixCyl.mp hW_cyl ⟨p.1.1 + j.1, by omega⟩
          rw [encodePrefix_add] at h0
          exact h0
        have hnotO : x (N + j.1) ∉ overlapLowerSet I := fun hO ↦ by
          rw [hmemW] at hO
          have hlt := (insertCoord_mem_iff_lt_rayPrefixLen I (firstHitIdeal p)
            (OrderDual.ofDual (u j)) _).mp (overlapLowerSet_le_firstHitIdeal p hO)
          rw [← firstHitOffset_def I p (u j)] at hlt; omega
        have hray : rayProj I (x (N + j.1)) = some (OrderDual.ofDual (u j)) := by
          rw [hmemW]
          exact rayProj_insertCoord_of_notMem_overlap I (OrderDual.ofDual (u j))
            fun hO ↦ hnotO (hmemW ▸ hO)
        rw [decodeTail_apply]
        exact tailRayProj_eq_of_rayProj hray
    have hmeas1 : MeasurableSet (prefixCyl u₁ ∩ shiftTail m ⁻¹' B) :=
      (measurableSet_prefixCyl u₁).inter ((measurable_shiftTail m) hB)
    have hmeas2 : MeasurableSet (prefixCyl u₂ ∩ shiftTail m ⁻¹' B) :=
      (measurableSet_prefixCyl u₂).inter ((measurable_shiftTail m) hB)
    rw [Measure.map_apply (measurable_decodeTail I N) hmeas1,
      Measure.map_apply (measurable_decodeTail I N) hmeas2,
      Measure.restrict_apply ((measurable_decodeTail I N) hmeas1),
      Measure.restrict_apply ((measurable_decodeTail I N) hmeas2),
      ← measure_inter_conull (s := (decodeTail I N ⁻¹' (prefixCyl u₁ ∩ shiftTail m ⁻¹' B)) ∩
        prefixCyl p.1.2) hcompl_ideal,
      ← measure_inter_conull (s := (decodeTail I N ⁻¹' (prefixCyl u₂ ∩ shiftTail m ⁻¹' B)) ∩
        prefixCyl p.1.2) hcompl_ideal]
    have hp1 := hpre_eq W₁ rfl (Or.inl rfl)
    have hp2 := hpre_eq W₂ rfl (Or.inr rfl)
    rw [hp1, hp2]
    exact ((isSetCentral_iff _ μ).mp ((isIdealCentral_iff _ _).mp hcent)).2 (N + m) W₁ W₂
      hmult_W ((measurable_decodeTail I 0) hB)

/-- Transfer of `IsTailErgodic μ` to `(μ[|prefixCyl p.1.2]).map (decodeTail I p.1.1)`. -/
theorem isTailErgodic_map_decodeTail {d : ℕ} {I : MinOneIdealPoset (Fin d → ℕ)}
    {μ : Measure (ℕ → Fin d → ℕ)} (hμ : IsTailErgodic μ) (p : FirstHitCode I)
    (hpos : 0 < μ (prefixCyl p.1.2)) (htop : μ (prefixCyl p.1.2) ≠ ⊤)
    [MeasurableSpace (RayIndex I)ᵒᵈ] :
    IsTailErgodic ((μ[|prefixCyl p.1.2]).map (decodeTail I p.1.1)) := by
  rw [isTailErgodic_iff]
  intro s hs
  rw [tailSigma_def] at hs
  have hcond_erg := isTailErgodic_cond hμ (measurableSet_prefixCyl p.1.2) hpos htop
  have hs_meas : MeasurableSet s :=
    (iInf_le (fun n ↦ MeasurableSpace.comap (shiftTail n) inferInstance) 0).trans
      (measurable_shiftTail 0).comap_le s hs
  rw [Measure.map_apply (measurable_decodeTail I p.1.1) hs_meas]
  refine (isTailErgodic_iff _).mp hcond_erg _ ?_
  rw [MeasurableSpace.measurableSet_iInf] at hs
  rw [tailSigma_def, MeasurableSpace.measurableSet_iInf]
  intro n
  rcases hs n with ⟨t, ht, hst⟩
  refine ⟨shiftTail p.1.1 ⁻¹' (decodeTail I 0 ⁻¹' t),
    (measurable_shiftTail p.1.1) ((measurable_decodeTail I 0) ht), ?_⟩
  rw [← hst]; ext x; simp only [Set.mem_preimage]
  rw [decodeTail_shiftTail I p.1.1 n x, show shiftTail p.1.1 (shiftTail n x) =
    shiftTail (p.1.1 + n) x from funext fun k ↦ by simp only [shiftTail_apply]; congr 1; omega]

end TailTransfer

end Papers.arxiv_2210_08543
