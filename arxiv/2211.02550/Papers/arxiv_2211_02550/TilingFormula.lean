module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Spahn, Doron Zeilberger, "Counting
   Permutations Where The Difference Between Entries Located $r$ Places Apart Can never be $s$
   (For any given positive integers $r$ and $s$)", arXiv:2211.02550,
   https://arxiv.org/abs/2211.02550. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02550.Defs
public import Papers.arxiv_2211_02550.TilingArcs
public import Papers.arxiv_2211_02550.TilingDP
public import Papers.arxiv_2211_02550.TilingFibers

import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Fintype.Lattice

/-!
# Inclusion-Exclusion Tiling Formulas for `a_{r,s}(n)` and `b_{r,s}(n)`

This module proves the general tiling-coefficient formulas for `a_{r,s}(n)` and `b_{r,s}(n)`
(`main.tex:286, 314`) via `Finset.inclusion_exclusion_card_inf_compl`, together with the `r = 1`
step-`s` specialization `countAvoidAbsDiff_one_eq_sum_stepS` and the first five terms
`a_{4,4}(1..5)`.

All results in this module use only standard Lean axioms.

## Source correspondence

- `main.tex:286`: directed tiling formula (`countAvoidDiff_eq_sum_tilings`).
- `main.tex:314`: undirected tiling formula (`countAvoidAbsDiff_eq_sum_tilings`).
- `main.tex:335-336`: concrete values `a_{4,4}(1..5)` (`countAvoidDiff_4_4_1..5`).
-/

public section

namespace Papers.arxiv_2211_02550

/-! ### Inclusion-exclusion bad events and fiber bijections -/

private def diffBadEvent (r s n : ℕ) (i : Fin (n - r)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun π ↦
    (π ⟨i.1 + r, by omega⟩ : ℤ) - (π ⟨i.1, by omega⟩ : ℤ) = (s : ℤ)

private def absBadEvent (r s n : ℕ) (i : Fin (n - r)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun π ↦
    |(π ⟨i.1 + r, by omega⟩ : ℤ) - (π ⟨i.1, by omega⟩ : ℤ)| = (s : ℤ)

private theorem avoidDiffPerms_eq_inf_compl (r s n : ℕ) :
    avoidDiffPerms r s n = Finset.univ.inf fun i ↦ (diffBadEvent r s n i)ᶜ := by
  ext π
  simp only [mem_avoidDiffPerms, avoidsDiff_iff, Finset.mem_inf, Finset.mem_univ, true_implies,
    Finset.mem_compl, diffBadEvent, Finset.mem_filter, true_and]
  exact ⟨fun h i ↦ h i.1 (by omega), fun h i hi ↦ h ⟨i, by omega⟩⟩

private theorem avoidAbsDiffPerms_eq_inf_compl (r s n : ℕ) :
    avoidAbsDiffPerms r s n = Finset.univ.inf fun i ↦ (absBadEvent r s n i)ᶜ := by
  ext π
  simp only [mem_avoidAbsDiffPerms, avoidsAbsDiff_iff, Finset.mem_inf, Finset.mem_univ,
    true_implies, Finset.mem_compl, absBadEvent, Finset.mem_filter, true_and]
  exact ⟨fun h i ↦ h i.1 (by omega), fun h i hi ↦ h ⟨i, by omega⟩⟩

private theorem mem_inf_abs_of_mem_inf_diff {r s n : ℕ} {t : Finset (Fin (n - r))}
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ t.inf (diffBadEvent r s n)) :
    π ∈ t.inf (absBadEvent r s n) := by
  rw [Finset.mem_inf] at hπ ⊢
  intro i hi
  have h := hπ i hi
  simp only [diffBadEvent, absBadEvent, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
  rw [h, abs_of_nonneg (Int.natCast_nonneg s)]

private theorem permCongr_symm_permCongr {n : ℕ} (σ : Equiv.Perm (Finset.Icc 1 n)) :
    Equiv.permCongr (iccEquivFin n).symm (Equiv.permCongr (iccEquivFin n) σ) = σ := by
  ext x
  simp

private theorem mem_inf_event_iff {r n : ℕ} (hr : 1 ≤ r) (t : Finset (Fin (n - r)))
    (π : Equiv.Perm (Fin n)) (P : ℕ → ℕ → Prop) :
    (∀ i ∈ t, P ((π ⟨i.1 + r, by omega⟩).1 + 1) ((π ⟨i.1, by omega⟩).1 + 1)) ↔
      let T := (stepRTilingEquivArcSubset r n hr).symm t
      let σ := Equiv.permCongr (iccEquivFin n).symm π
      ∀ I ∈ T.1.parts, ∀ (hI_tile : IsStepRTile r I) (j : ℕ), j + 1 < I.card →
        P (permNat n σ (Finset.min' I (isStepRTile_nonempty hI_tile) + (j + 1) * r))
          (permNat n σ (Finset.min' I (isStepRTile_nonempty hI_tile) + j * r)) := by
  set T := (stepRTilingEquivArcSubset r n hr).symm t
  set σ := Equiv.permCongr (iccEquivFin n).symm π
  have ht : stepRTilingEquivArcSubset r n hr T = t := Equiv.apply_symm_apply _ t
  constructor
  · intro hπ _ _ I hI hI_tile j hj
    have hI_ne := isStepRTile_nonempty hI_tile
    have hxI : Finset.min' I hI_ne + j * r ∈ I :=
      (mem_isStepRTile_iff hr hI_tile).mpr ⟨j, by omega, rfl⟩
    have hxrI : Finset.min' I hI_ne + (j + 1) * r ∈ I :=
      (mem_isStepRTile_iff hr hI_tile).mpr ⟨j + 1, hj, rfl⟩
    have hx_mem := Finset.mem_Icc.mp (T.1.subset hI hxI)
    have hxr_mem := Finset.mem_Icc.mp (T.1.subset hI hxrI)
    have hmul : (j + 1) * r = j * r + r := by ring
    let i : Fin (n - r) := ⟨Finset.min' I hI_ne + j * r - 1, by omega⟩
    have h1 : i.1 + 1 = Finset.min' I hI_ne + j * r := by dsimp [i]; omega
    have h2 : i.1 + 1 + r = Finset.min' I hI_ne + (j + 1) * r := by dsimp [i]; omega
    have hi_t : i ∈ t := by
      rw [← ht, mem_stepRTilingEquivArcSubset_iff]
      exact ⟨I, hI, h1.symm ▸ hxI, h2.symm ▸ hxrI⟩
    have hp1 := permNat_permCongr π (i := i.1) (by omega)
    have hp2 := permNat_permCongr π (i := i.1 + r) (by omega)
    have h2' : i.1 + r + 1 = Finset.min' I hI_ne + (j + 1) * r := by omega
    rw [h1] at hp1
    rw [h2'] at hp2
    rw [hp1, hp2]
    exact hπ i hi_t
  · intro hstep i hi
    have hi' : i ∈ stepRTilingEquivArcSubset r n hr T := ht.symm ▸ hi
    rw [mem_stepRTilingEquivArcSubset_iff] at hi'
    rcases hi' with ⟨I, hI, hi1, hi2⟩
    have hI_tile := isStepRTiling_mem T.2 hI
    have hI_ne := isStepRTile_nonempty hI_tile
    obtain ⟨hj, hi1_eq⟩ := tile_index_of_mem hr hI_tile hi1
    set j := (i.1 + 1 - Finset.min' I hI_ne) / r
    rcases (mem_isStepRTile_iff hr hI_tile).mp hi2 with ⟨j', hj', hj'_eq⟩
    have hj'_s : j' = j + 1 := stepMap_injective hr (by linear_combination hj'_eq.symm + hi1_eq)
    have hstepj := hstep I hI hI_tile j (by omega)
    have hp1 := permNat_permCongr π (i := i.1) (by omega)
    have hp2 := permNat_permCongr π (i := i.1 + r) (by omega)
    have h1 : Finset.min' I hI_ne + j * r = i.1 + 1 := hi1_eq.symm
    have h2 : Finset.min' I hI_ne + (j + 1) * r = i.1 + r + 1 := by
      rw [show (j + 1) * r = j * r + r by ring, ← add_assoc, h1]; omega
    rwa [h1, h2, hp1, hp2] at hstepj

private theorem mem_inf_diffBadEvent_iff {r s n : ℕ} (hr : 1 ≤ r) (t : Finset (Fin (n - r)))
    (π : Equiv.Perm (Fin n)) :
    π ∈ t.inf (diffBadEvent r s n) ↔
      let T := (stepRTilingEquivArcSubset r n hr).symm t
      let σ := Equiv.permCongr (iccEquivFin n).symm π
      ∀ I ∈ T.1.parts, ∀ (hI_tile : IsStepRTile r I) (j : ℕ), j + 1 < I.card →
        permNat n σ (Finset.min' I (isStepRTile_nonempty hI_tile) + (j + 1) * r) =
          permNat n σ (Finset.min' I (isStepRTile_nonempty hI_tile) + j * r) + s := by
  have h := mem_inf_event_iff hr t π (fun a b ↦ a = b + s)
  simp only [Finset.mem_inf, diffBadEvent, Finset.mem_filter, Finset.mem_univ, true_and]
  refine (forall₂_congr fun i _ ↦ ?_).trans h
  omega

private theorem mem_inf_absBadEvent_iff {r s n : ℕ} (hr : 1 ≤ r) (t : Finset (Fin (n - r)))
    (π : Equiv.Perm (Fin n)) :
    π ∈ t.inf (absBadEvent r s n) ↔
      let T := (stepRTilingEquivArcSubset r n hr).symm t
      let σ := Equiv.permCongr (iccEquivFin n).symm π
      ∀ I ∈ T.1.parts, ∀ (hI_tile : IsStepRTile r I) (j : ℕ), j + 1 < I.card →
        |(permNat n σ (Finset.min' I (isStepRTile_nonempty hI_tile) + (j + 1) * r) : ℤ) -
          (permNat n σ (Finset.min' I (isStepRTile_nonempty hI_tile) + j * r) : ℤ)| =
          (s : ℤ) := by
  have h := mem_inf_event_iff hr t π (fun a b ↦ |(a : ℤ) - (b : ℤ)| = (s : ℤ))
  simp only [Finset.mem_inf, absBadEvent, Finset.mem_filter, Finset.mem_univ, true_and]
  refine (forall₂_congr fun i _ ↦ ?_).trans h
  simp

private theorem part_abs_prog_char {r s n : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    {t : Finset (Fin (n - r))} {π : Equiv.Perm (Fin n)} (hπ : π ∈ t.inf (absBadEvent r s n))
    {I : Finset ℕ} (hI : I ∈ ((stepRTilingEquivArcSubset r n hr).symm t).1.parts) :
    let T := (stepRTilingEquivArcSubset r n hr).symm t
    let σ := Equiv.permCongr (iccEquivFin n).symm π
    let hI_tile := isStepRTiling_mem T.2 hI
    let hI_ne := isStepRTile_nonempty hI_tile
    let a := Finset.min' I hI_ne
    let J := I.image (permNat n σ)
    let up : Bool :=
      if 1 < I.card then decide ((permNat n σ (a + r) : ℤ) - (permNat n σ a : ℤ) = (s : ℤ))
      else true
    IsStepRTile s J ∧
      ∀ (hJ_ne : J.Nonempty) (j : ℕ), j < I.card →
        permNat n σ (a + j * r) =
          Finset.min' J hJ_ne + (if up then j else J.card - 1 - j) * s := by
  intro T σ hI_tile hI_ne a J up
  let f : ℕ → ℕ := fun j ↦ permNat n σ (a + j * r)
  have hinj : Set.InjOn f {j | j < I.card} := fun j₁ hj₁ j₂ hj₂ heq ↦
    stepMap_injective hr (permNat_injOn σ
      (T.1.subset hI ((mem_isStepRTile_iff hr hI_tile).mpr ⟨j₁, hj₁, rfl⟩))
      (T.1.subset hI ((mem_isStepRTile_iff hr hI_tile).mpr ⟨j₂, hj₂, rfl⟩)) heq)
  have hstep : ∀ j, j + 1 < I.card → |(f (j + 1) : ℤ) - (f j : ℤ)| = (s : ℤ) :=
    (mem_inf_absBadEvent_iff hr t π).mp hπ I hI hI_tile
  have hJ_card : J.card = I.card :=
    Finset.card_image_of_injOn ((permNat_injOn σ).mono (T.1.subset hI))
  have hprog := abs_step_prog hI_ne.card_pos hs hinj hstep
  by_cases hup : up = true
  · have hf : ∀ j < I.card, f j = f 0 + j * s := by
      by_cases hgt : 1 < I.card
      · have hdec :
            decide ((permNat n σ (a + r) : ℤ) - (permNat n σ a : ℤ) = (s : ℤ)) = true := by
          simpa [up, hgt] using hup
        exact hprog.1 (Or.inr (by simpa [f] using of_decide_eq_true hdec))
      · exact hprog.1 (Or.inl (by have := hI_ne.card_pos; omega))
    have hJ_img : J = (Finset.range I.card).image (fun j ↦ f 0 + j * s) := by
      ext y; simp only [J, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨hj, hxeq⟩ := tile_index_of_mem hr hI_tile hx
        exact ⟨_, hj, by dsimp [f]; rw [← hf _ hj]; exact congrArg (permNat n σ) hxeq.symm⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨a + j * r, (mem_isStepRTile_iff hr hI_tile).mpr ⟨j, hj, rfl⟩, hf j hj⟩
    have hf0 : 1 ≤ f 0 := by
      simpa [f, a] using
        (Finset.mem_Icc.mp (permNat_mem σ (T.1.subset hI (Finset.min'_mem I hI_ne)))).1
    refine ⟨isStepRTile_iff.mpr ⟨f 0, I.card, hf0, hI_ne.card_pos, hJ_img⟩, fun hJ_ne j hj ↦ ?_⟩
    have hmin : Finset.min' J hJ_ne = f 0 := by
      rw [Finset.min'_eq_iff]
      refine ⟨Finset.mem_image.mpr ⟨a, Finset.min'_mem I hI_ne, by simp [f]⟩, fun y hy ↦ ?_⟩
      rw [hJ_img, Finset.mem_image] at hy; rcases hy with ⟨j', _, rfl⟩; omega
    simp only [hup, ↓reduceIte, hmin]; exact hf j hj
  · have hgt : 1 < I.card := by by_contra hle; simp [up, hle] at hup
    have hneq : (f 1 : ℤ) - (f 0 : ℤ) ≠ (s : ℤ) := fun heq ↦
      hup (by simp only [up, hgt, ↓reduceIte, decide_eq_true_eq]; simpa [f] using heq)
    have hbase := hstep 0 (by omega)
    simp only [Nat.zero_add] at hbase
    have hdn : (f 1 : ℤ) - (f 0 : ℤ) = -(s : ℤ) := by
      rcases abs_eq (by positivity : (0 : ℤ) ≤ s) |>.mp hbase with h | h
      · exact (hneq h).elim
      · exact h
    have hf : ∀ j < I.card, f j = f (I.card - 1) + (I.card - 1 - j) * s := hprog.2 hgt hdn
    have hJ_img : J = (Finset.range I.card).image (fun j' ↦ f (I.card - 1) + j' * s) := by
      ext y; simp only [J, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨hj, hxeq⟩ := tile_index_of_mem hr hI_tile hx
        refine ⟨I.card - 1 - (x - a) / r,
          Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hI_ne.card_pos Nat.one_pos), ?_⟩
        dsimp [f]; rw [← hf ((x - a) / r) hj]; exact congrArg (permNat n σ) hxeq.symm
      · rintro ⟨j', hj', rfl⟩
        refine ⟨a + (I.card - 1 - j') * r,
          (mem_isStepRTile_iff hr hI_tile).mpr ⟨I.card - 1 - j', by omega, rfl⟩, ?_⟩
        change f (I.card - 1 - j') = f (I.card - 1) + j' * s
        rw [hf (I.card - 1 - j') (by omega), show I.card - 1 - (I.card - 1 - j') = j' by omega]
    have hlast_mem : a + (I.card - 1) * r ∈ I :=
      (mem_isStepRTile_iff hr hI_tile).mpr ⟨I.card - 1, by omega, rfl⟩
    have hfl : 1 ≤ f (I.card - 1) :=
      (Finset.mem_Icc.mp (permNat_mem σ (T.1.subset hI hlast_mem))).1
    refine ⟨isStepRTile_iff.mpr ⟨f (I.card - 1), I.card, hfl, hI_ne.card_pos, hJ_img⟩,
      fun hJ_ne j hj ↦ ?_⟩
    have hmin : Finset.min' J hJ_ne = f (I.card - 1) := by
      rw [Finset.min'_eq_iff]
      refine ⟨Finset.mem_image.mpr ⟨a + (I.card - 1) * r, hlast_mem, rfl⟩, fun y hy ↦ ?_⟩
      rw [hJ_img, Finset.mem_image] at hy; rcases hy with ⟨j', _, rfl⟩; omega
    simp only [hup, hmin, hJ_card]; exact hf j hj

private theorem imagePartition_isStepRTiling_of_abs {r s n : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    {t : Finset (Fin (n - r))} {π : Equiv.Perm (Fin n)} (hπ : π ∈ t.inf (absBadEvent r s n)) :
    IsStepRTiling s n
      (imagePartition ((stepRTilingEquivArcSubset r n hr).symm t).1
        (Equiv.permCongr (iccEquivFin n).symm π)) := by
  rw [isStepRTiling_iff]
  intro J hJ
  rw [imagePartition_parts, Finset.mem_image] at hJ
  rcases hJ with ⟨I, hI, rfl⟩
  exact (part_abs_prog_char hr hs hπ hI).1

private theorem image_permNat_symm_cancel {n : ℕ} (σ : Equiv.Perm (Finset.Icc 1 n))
    {I : Finset ℕ} (hI : I ⊆ Finset.Icc 1 n) :
    (I.image (permNat n σ)).image (permNat n σ.symm) = I := by
  ext y
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rwa [permNat_symm_self σ (hI hx)]
  · intro hy
    exact ⟨permNat n σ y, ⟨y, hy, rfl⟩, permNat_symm_self σ (hI hy)⟩

private noncomputable def sizeMatchingOfPerm {n : ℕ} (T : Finpartition (Finset.Icc 1 n))
    (σ : Equiv.Perm (Finset.Icc 1 n)) : SizeMatching T (imagePartition T σ) := fun _ ↦
  { toFun := fun ⟨I, hI⟩ ↦
      ⟨I.image (permNat n σ), by
        rw [Finset.mem_filter] at hI ⊢
        refine ⟨?_, ?_⟩
        · rw [imagePartition_parts]; exact Finset.mem_image_of_mem _ hI.1
        · rw [Finset.card_image_of_injOn ((permNat_injOn σ).mono (T.subset hI.1)), hI.2]⟩
    invFun := fun ⟨J, hJ⟩ ↦
      ⟨J.image (permNat n σ.symm), by
        rw [Finset.mem_filter] at hJ ⊢
        rw [imagePartition_parts, Finset.mem_image] at hJ
        rcases hJ.1 with ⟨I, hI, rfl⟩
        rw [image_permNat_symm_cancel σ (T.subset hI)]
        refine ⟨hI, ?_⟩
        have hcard : (I.image (permNat n σ)).card = I.card :=
          Finset.card_image_of_injOn ((permNat_injOn σ).mono (T.subset hI))
        omega⟩
    left_inv := fun ⟨I, hI⟩ ↦ Subtype.ext
      (image_permNat_symm_cancel σ (T.subset (Finset.mem_filter.mp hI).1))
    right_inv := fun ⟨J, hJ⟩ ↦ Subtype.ext (by
      have := image_permNat_symm_cancel σ.symm
        ((imagePartition T σ).subset (Finset.mem_filter.mp hJ).1)
      simpa using this) }

private theorem sizeMatching_apply_val {n : ℕ} {T U : Finpartition (Finset.Icc 1 n)}
    (m : SizeMatching T U) {k : Finset.Icc 1 n} (I : {I ∈ T.parts | I.card = k.1}) :
    (m ⟨I.1.card, partCardMem T (Finset.mem_filter.mp I.2).1⟩
      ⟨I.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp I.2).1, rfl⟩⟩).1 = (m k I).1 := by
  have hk : (⟨I.1.card, partCardMem T (Finset.mem_filter.mp I.2).1⟩ : Finset.Icc 1 n) = k :=
    Subtype.ext (Finset.mem_filter.mp I.2).2
  rcases I with ⟨I, hI⟩
  rcases k with ⟨k, hk_mem⟩
  simp only at hk hI
  cases hk
  rfl

private theorem directedFiber_sigma_ext {s n : ℕ} {T : Finpartition (Finset.Icc 1 n)}
    {U₁ U₂ : {U : Finpartition (Finset.Icc 1 n) //
      IsStepRTiling s n U ∧ tilingPartition U = tilingPartition T}}
    (hU : U₁.1 = U₂.1) {m₁ : SizeMatching T U₁.1} {m₂ : SizeMatching T U₂.1}
    (hm : ∀ k I, (m₁ k I).1 = (m₂ k I).1) :
    (⟨U₁, m₁⟩ : Σ U : {U : Finpartition (Finset.Icc 1 n) //
      IsStepRTiling s n U ∧ tilingPartition U = tilingPartition T}, SizeMatching T U.1) =
      ⟨U₂, m₂⟩ := by
  have hUsub : U₁ = U₂ := Subtype.ext hU
  subst hUsub
  refine Sigma.ext rfl (heq_of_eq (funext fun k ↦ Equiv.ext fun I ↦ Subtype.ext (hm k I)))

private theorem absFiber_sigma_ext {s n : ℕ} {T : Finpartition (Finset.Icc 1 n)}
    {U₁ U₂ : {U : Finpartition (Finset.Icc 1 n) //
      IsStepRTiling s n U ∧ tilingPartition U = tilingPartition T}}
    (hU : U₁.1 = U₂.1) {m₁ : SizeMatching T U₁.1} {m₂ : SizeMatching T U₂.1}
    (hm : ∀ k I, (m₁ k I).1 = (m₂ k I).1)
    {o₁ o₂ : {I : Finset ℕ // I ∈ T.parts ∧ 1 < I.card} → Bool}
    (ho : ∀ I, o₁ I = o₂ I) :
    (⟨U₁, m₁, o₁⟩ : Σ U : {U : Finpartition (Finset.Icc 1 n) //
      IsStepRTiling s n U ∧ tilingPartition U = tilingPartition T},
      SizeMatching T U.1 × ({I : Finset ℕ // I ∈ T.parts ∧ 1 < I.card} → Bool)) =
      ⟨U₂, m₂, o₂⟩ := by
  have hUsub : U₁ = U₂ := Subtype.ext hU
  subst hUsub
  refine Sigma.ext rfl (heq_of_eq (Prod.ext (funext fun k ↦ Equiv.ext fun I ↦
    Subtype.ext (hm k I)) (funext ho)))

private noncomputable def directedFiberToFun {r s n : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (t : Finset (Fin (n - r)))
    (p : {π : Equiv.Perm (Fin n) // π ∈ t.inf (diffBadEvent r s n)}) :
    let T := (stepRTilingEquivArcSubset r n hr).symm t
    Σ U : {U : Finpartition (Finset.Icc 1 n) //
      IsStepRTiling s n U ∧ tilingPartition U = tilingPartition T.1}, SizeMatching T.1 U.1 :=
  let T := (stepRTilingEquivArcSubset r n hr).symm t
  let σ := Equiv.permCongr (iccEquivFin n).symm p.1
  let hπ_abs := mem_inf_abs_of_mem_inf_diff p.2
  let hU_tile := imagePartition_isStepRTiling_of_abs hr hs hπ_abs
  ⟨⟨imagePartition T.1 σ, hU_tile, imagePartition_tilingPartition T.1 σ⟩,
    sizeMatchingOfPerm T.1 σ⟩

private noncomputable def directedFiberInvFun {r s n : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (t : Finset (Fin (n - r)))
    (y : let T := (stepRTilingEquivArcSubset r n hr).symm t
      Σ U : {U : Finpartition (Finset.Icc 1 n) //
        IsStepRTiling s n U ∧ tilingPartition U = tilingPartition T.1}, SizeMatching T.1 U.1) :
    {π : Equiv.Perm (Fin n) // π ∈ t.inf (diffBadEvent r s n)} :=
  let T := (stepRTilingEquivArcSubset r n hr).symm t
  let σ := permFromDataEquiv hr hs T y.1 y.2 (fun _ ↦ true)
  ⟨Equiv.permCongr (iccEquivFin n) σ, by
    rw [mem_inf_diffBadEvent_iff hr t]
    dsimp only
    intro I hI hI_tile j hj
    rw [permCongr_symm_permCongr, permNat_permFromDataEquiv hr hs T y.1 y.2 _ hI hj,
      permNat_permFromDataEquiv hr hs T y.1 y.2 _ hI (by omega)]
    simp only [dite_eq_ite, ite_self, ↓reduceIte, add_mul, one_mul]
    omega⟩

private theorem permFromDataEquiv_imagePartition_eq {r s n : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (t : Finset (Fin (n - r))) {π : Equiv.Perm (Fin n)} (hπ : π ∈ t.inf (absBadEvent r s n))
    (orient : {I : Finset ℕ // I ∈ ((stepRTilingEquivArcSubset r n hr).symm t).1.parts ∧
      1 < I.card} → Bool)
    (horient : ∀ I (hI : I ∈ ((stepRTilingEquivArcSubset r n hr).symm t).1.parts)
      (hgt : 1 < I.card), orient ⟨I, hI, hgt⟩ = decide ((permNat n
        (Equiv.permCongr (iccEquivFin n).symm π) (Finset.min' I (isStepRTile_nonempty
          (isStepRTiling_mem ((stepRTilingEquivArcSubset r n hr).symm t).2 hI)) + r) : ℤ) -
        (permNat n (Equiv.permCongr (iccEquivFin n).symm π) (Finset.min' I (isStepRTile_nonempty
          (isStepRTiling_mem ((stepRTilingEquivArcSubset r n hr).symm t).2 hI))) : ℤ) =
        (s : ℤ))) :
    let T := (stepRTilingEquivArcSubset r n hr).symm t
    let σ := Equiv.permCongr (iccEquivFin n).symm π
    let U₀ : {U : Finpartition (Finset.Icc 1 n) //
        IsStepRTiling s n U ∧ tilingPartition U = tilingPartition T.1} :=
      ⟨imagePartition T.1 σ, imagePartition_isStepRTiling_of_abs hr hs hπ,
        imagePartition_tilingPartition T.1 σ⟩
    permFromDataEquiv hr hs T U₀ (sizeMatchingOfPerm T.1 σ) orient = σ := by
  intro T σ U₀
  ext x
  have hx : x.1 ∈ Finset.Icc 1 n := x.2
  set I := T.1.part x.1
  have hI : I ∈ T.1.parts := T.1.part_mem.mpr hx
  have hI_tile := isStepRTiling_mem T.2 hI
  have hI_ne := isStepRTile_nonempty hI_tile
  obtain ⟨hj, hx_eq⟩ := tile_index_of_mem hr hI_tile (T.1.mem_part hx)
  set j := (x.1 - Finset.min' I hI_ne) / r
  have hchar := part_abs_prog_char hr hs hπ hI
  have hperm1 := permNat_permFromDataEquiv hr hs T U₀ (sizeMatchingOfPerm T.1 σ) orient hI hj
  have hperm2 := hchar.2 (isStepRTile_nonempty hchar.1) j hj
  have hl : (permFromDataEquiv hr hs T U₀ (sizeMatchingOfPerm T.1 σ) orient x).1 =
      permNat n (permFromDataEquiv hr hs T U₀ (sizeMatchingOfPerm T.1 σ) orient)
        (Finset.min' I hI_ne + j * r) := by
    rw [← hx_eq, permNat_of_mem _ hx]
  have hr_eq : (σ x).1 = permNat n σ (Finset.min' I hI_ne + j * r) := by
    rw [← hx_eq, permNat_of_mem _ hx]
  rw [hl, hr_eq, hperm1, hperm2]
  dsimp only [T, σ, sizeMatchingOfPerm]
  congr 2
  by_cases hgt : 1 < I.card
  · simp only [hgt, ↓reduceDIte, ↓reduceIte, horient I hI hgt, Equiv.coe_fn_mk]
  · simp only [hgt, ↓reduceDIte, ↓reduceIte]

private theorem directedFiber_left_inv {r s n : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (t : Finset (Fin (n - r)))
    (p : {π : Equiv.Perm (Fin n) // π ∈ t.inf (diffBadEvent r s n)}) :
    directedFiberInvFun hr hs t (directedFiberToFun hr hs t p) = p := by
  rcases p with ⟨π, hπ⟩
  apply Subtype.ext
  dsimp only [directedFiberInvFun, directedFiberToFun]
  have hperm := permFromDataEquiv_imagePartition_eq hr hs t (mem_inf_abs_of_mem_inf_diff hπ)
    (fun _ ↦ true) fun I hI hgt ↦ by
      have hdiff := (mem_inf_diffBadEvent_iff hr t π).mp hπ I hI
        (isStepRTiling_mem ((stepRTilingEquivArcSubset r n hr).symm t).2 hI) 0 hgt
      simp only [zero_mul, add_zero, zero_add, one_mul] at hdiff
      exact (decide_eq_true (by omega)).symm
  dsimp only at hperm
  rw [hperm]
  ext x; simp

private theorem directedFiber_right_inv {r s n : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (t : Finset (Fin (n - r)))
    (y : let T := (stepRTilingEquivArcSubset r n hr).symm t
      Σ U : {U : Finpartition (Finset.Icc 1 n) //
        IsStepRTiling s n U ∧ tilingPartition U = tilingPartition T.1}, SizeMatching T.1 U.1) :
    directedFiberToFun hr hs t (directedFiberInvFun hr hs t y) = y := by
  let T := (stepRTilingEquivArcSubset r n hr).symm t
  rcases y with ⟨U, m⟩
  dsimp only [directedFiberToFun, directedFiberInvFun]
  refine directedFiber_sigma_ext ?_ fun k I ↦ ?_
  · dsimp only
    rw [permCongr_symm_permCongr]
    exact permFromDataEquiv_imagePartition hr hs T U m _
  · dsimp only [sizeMatchingOfPerm]
    change I.1.image (permNat n _) = (m k I).1
    rw [permCongr_symm_permCongr,
      permFromDataEquiv_image_part hr hs T U m _ (Finset.mem_filter.mp I.2).1]
    exact sizeMatching_apply_val m I

private noncomputable def directedFiberEquiv {r s n : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (t : Finset (Fin (n - r))) :
    let T := (stepRTilingEquivArcSubset r n hr).symm t
    {π : Equiv.Perm (Fin n) // π ∈ t.inf (diffBadEvent r s n)} ≃
      Σ U : {U : Finpartition (Finset.Icc 1 n) //
        IsStepRTiling s n U ∧ tilingPartition U = tilingPartition T.1},
        SizeMatching T.1 U.1 where
  toFun := directedFiberToFun hr hs t
  invFun := directedFiberInvFun hr hs t
  left_inv := directedFiber_left_inv hr hs t
  right_inv := directedFiber_right_inv hr hs t

private noncomputable def absFiberToFun {r s n : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (t : Finset (Fin (n - r)))
    (p : {π : Equiv.Perm (Fin n) // π ∈ t.inf (absBadEvent r s n)}) :
    let T := (stepRTilingEquivArcSubset r n hr).symm t
    Σ U : {U : Finpartition (Finset.Icc 1 n) //
      IsStepRTiling s n U ∧ tilingPartition U = tilingPartition T.1},
      SizeMatching T.1 U.1 × ({I : Finset ℕ // I ∈ T.1.parts ∧ 1 < I.card} → Bool) :=
  let T := (stepRTilingEquivArcSubset r n hr).symm t
  let σ := Equiv.permCongr (iccEquivFin n).symm p.1
  let hU_tile := imagePartition_isStepRTiling_of_abs hr hs p.2
  let orient : {I : Finset ℕ // I ∈ T.1.parts ∧ 1 < I.card} → Bool := fun I ↦
    let hI_ne := isStepRTile_nonempty (isStepRTiling_mem T.2 I.2.1)
    decide ((permNat n σ (Finset.min' I.1 hI_ne + r) : ℤ) -
      (permNat n σ (Finset.min' I.1 hI_ne) : ℤ) = (s : ℤ))
  ⟨⟨imagePartition T.1 σ, hU_tile, imagePartition_tilingPartition T.1 σ⟩,
    sizeMatchingOfPerm T.1 σ, orient⟩

private noncomputable def absFiberInvFun {r s n : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (t : Finset (Fin (n - r)))
    (y : let T := (stepRTilingEquivArcSubset r n hr).symm t
      Σ U : {U : Finpartition (Finset.Icc 1 n) //
        IsStepRTiling s n U ∧ tilingPartition U = tilingPartition T.1},
        SizeMatching T.1 U.1 × ({I : Finset ℕ // I ∈ T.1.parts ∧ 1 < I.card} → Bool)) :
    {π : Equiv.Perm (Fin n) // π ∈ t.inf (absBadEvent r s n)} :=
  let T := (stepRTilingEquivArcSubset r n hr).symm t
  let σ := permFromDataEquiv hr hs T y.1 y.2.1 y.2.2
  ⟨Equiv.permCongr (iccEquivFin n) σ, by
    rw [mem_inf_absBadEvent_iff hr t]; dsimp only
    intro I hI hI_tile j hj
    rw [permCongr_symm_permCongr, permNat_permFromDataEquiv hr hs T y.1 y.2.1 y.2.2 hI hj,
      permNat_permFromDataEquiv hr hs T y.1 y.2.1 y.2.2 hI (by omega)]
    set Jp := y.2.1 ⟨I.card, partCardMem T.1 hI⟩ ⟨I, Finset.mem_filter.mpr ⟨hI, rfl⟩⟩
    have hJp_ne : Jp.1.Nonempty :=
      isStepRTile_nonempty (isStepRTiling_mem y.1.2.1 (Finset.mem_filter.mp Jp.2).1)
    have hJ_card : Jp.1.card = I.card := (Finset.mem_filter.mp Jp.2).2
    by_cases hup : (if hgt : 1 < I.card then y.2.2 ⟨I, hI, hgt⟩ else true) = true
    · simp only [hup, ↓reduceIte, add_mul, one_mul]
      rw [show (((Finset.min' Jp.1 hJp_ne + (j * s + s)) : ℕ) : ℤ) -
          ((Finset.min' Jp.1 hJp_ne + j * s : ℕ) : ℤ) = (s : ℤ) by omega,
        abs_of_nonneg (Int.natCast_nonneg s)]
    · simp only [hup, Bool.false_eq_true, ↓reduceIte]
      rw [show Jp.1.card - 1 - j = (Jp.1.card - 1 - (j + 1)) + 1 by omega, add_mul, one_mul]
      rw [show (((Finset.min' Jp.1 hJp_ne + ((Jp.1.card - 1 - (j + 1)) * s)) : ℕ) : ℤ) -
          ((Finset.min' Jp.1 hJp_ne + ((Jp.1.card - 1 - (j + 1)) * s + s) : ℕ) : ℤ) =
          -(s : ℤ) by omega, abs_neg, abs_of_nonneg (Int.natCast_nonneg s)]⟩

private theorem absFiber_left_inv {r s n : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (t : Finset (Fin (n - r)))
    (p : {π : Equiv.Perm (Fin n) // π ∈ t.inf (absBadEvent r s n)}) :
    absFiberInvFun hr hs t (absFiberToFun hr hs t p) = p := by
  rcases p with ⟨π, hπ⟩
  apply Subtype.ext
  dsimp only [absFiberInvFun, absFiberToFun]
  have hperm := permFromDataEquiv_imagePartition_eq hr hs t hπ (fun I ↦
    let T := (stepRTilingEquivArcSubset r n hr).symm t
    let hI_ne := isStepRTile_nonempty (isStepRTiling_mem T.2 I.2.1)
    let σ := Equiv.permCongr (iccEquivFin n).symm π
    decide ((permNat n σ (Finset.min' I.1 hI_ne + r) : ℤ) -
      (permNat n σ (Finset.min' I.1 hI_ne) : ℤ) = (s : ℤ))) fun _ _ _ ↦ rfl
  dsimp only at hperm
  rw [hperm]
  ext x; simp

private theorem absFiber_right_inv {r s n : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (t : Finset (Fin (n - r)))
    (y : let T := (stepRTilingEquivArcSubset r n hr).symm t
      Σ U : {U : Finpartition (Finset.Icc 1 n) //
        IsStepRTiling s n U ∧ tilingPartition U = tilingPartition T.1},
        SizeMatching T.1 U.1 × ({I : Finset ℕ // I ∈ T.1.parts ∧ 1 < I.card} → Bool)) :
    absFiberToFun hr hs t (absFiberInvFun hr hs t y) = y := by
  let T := (stepRTilingEquivArcSubset r n hr).symm t
  rcases y with ⟨U, m, orient⟩
  dsimp only [absFiberToFun, absFiberInvFun]
  refine absFiber_sigma_ext ?_ (fun k I ↦ ?_) (fun I ↦ ?_)
  · dsimp only
    rw [permCongr_symm_permCongr]
    exact permFromDataEquiv_imagePartition hr hs T U m orient
  · dsimp only [sizeMatchingOfPerm]
    change I.1.image (permNat n _) = (m k I).1
    rw [permCongr_symm_permCongr,
      permFromDataEquiv_image_part hr hs T U m orient (Finset.mem_filter.mp I.2).1]
    exact sizeMatching_apply_val m I
  · have hI := I.2.1
    have hgt := I.2.2
    rw [permCongr_symm_permCongr]
    have h0 := permNat_permFromDataEquiv hr hs T U m orient hI (j := 0) (by omega)
    have h1 := permNat_permFromDataEquiv hr hs T U m orient hI (j := 1) hgt
    simp only [zero_mul, add_zero, one_mul, hgt, ↓reduceDIte] at h0 h1
    rw [h0, h1]
    set Jp := m ⟨I.1.card, partCardMem T.1 hI⟩ ⟨I.1, Finset.mem_filter.mpr ⟨hI, rfl⟩⟩
    have hJ_card : Jp.1.card = I.1.card := (Finset.mem_filter.mp Jp.2).2
    rw [show (⟨I.1, hI, hgt⟩ : {I : Finset ℕ // I ∈ T.1.parts ∧ 1 < I.card}) = I from rfl]
    cases h : orient I
    · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
      have hsub : Jp.1.card - 1 - 0 = (Jp.1.card - 1 - 1) + 1 := by omega
      rw [hsub, add_mul, one_mul]
      omega
    · simp only [↓reduceIte, decide_eq_true_eq]
      omega

private noncomputable def absFiberEquiv {r s n : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (t : Finset (Fin (n - r))) :
    let T := (stepRTilingEquivArcSubset r n hr).symm t
    {π : Equiv.Perm (Fin n) // π ∈ t.inf (absBadEvent r s n)} ≃
      Σ U : {U : Finpartition (Finset.Icc 1 n) //
        IsStepRTiling s n U ∧ tilingPartition U = tilingPartition T.1},
        SizeMatching T.1 U.1 × ({I : Finset ℕ // I ∈ T.1.parts ∧ 1 < I.card} → Bool) where
  toFun := absFiberToFun hr hs t
  invFun := absFiberInvFun hr hs t
  left_inv := absFiber_left_inv hr hs t
  right_inv := absFiber_right_inv hr hs t

/-! ### Main inclusion-exclusion tiling theorems and `a_{4,4}(1..5)` -/

private theorem card_filter_tilingPartition_eq (s n : ℕ) (α : Nat.Partition n)
    [Fintype {U : Finpartition (Finset.Icc 1 n) //
      IsStepRTiling s n U ∧ tilingPartition U = α}] :
    Fintype.card {U : Finpartition (Finset.Icc 1 n) //
      IsStepRTiling s n U ∧ tilingPartition U = α} = tilingCoeff s n α := by
  classical
  rw [tilingCoeff_def, Fintype.card_subtype]
  congr 1; ext U; simp [mem_stepRTilings]

private theorem card_parts_eq_tilingPartition_card {n : ℕ} (T : Finpartition (Finset.Icc 1 n)) :
    T.parts.card = (tilingPartition T).parts.card := by
  rw [tilingPartition_parts, Multiset.card_map, Finset.card_def]

private theorem card_parts_gt_one_eq {n : ℕ} (T : Finpartition (Finset.Icc 1 n)) :
    (T.parts.filter (1 < Finset.card ·)).card =
      ((tilingPartition T).parts.filter (1 < ·)).card := by
  rw [tilingPartition_parts, Multiset.filter_map, Multiset.card_map]; rfl

private theorem sum_stepRTilings_fiberwise (r n : ℕ) (f : Nat.Partition n → ℤ) :
    (∑ T ∈ stepRTilings r n, f (tilingPartition T)) =
      ∑ α : Nat.Partition n, (tilingCoeff r n α : ℤ) * f α := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := stepRTilings r n)
    (t := (Finset.univ : Finset (Nat.Partition n))) (g := tilingPartition)
    (fun _ _ ↦ Finset.mem_univ _) (fun T ↦ f (tilingPartition T))]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_congr rfl fun T hT ↦ by rw [(Finset.mem_filter.mp hT).2],
    Finset.sum_const, ← tilingCoeff_def, nsmul_eq_mul]

/-- Directed inclusion-exclusion tiling formula for `a_{r,s}(n)` (`main.tex:286`). -/
theorem countAvoidDiff_eq_sum_tilings (r s n : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (countAvoidDiff r s n : ℤ) =
      ∑ α : Nat.Partition n,
        (tilingCoeff r n α : ℤ) * (tilingCoeff s n α : ℤ) *
          (-1 : ℤ) ^ (n - α.parts.card) *
          (∏ k ∈ Finset.Icc 1 n, ((α.parts.count k).factorial : ℤ)) := by
  classical
  rw [countAvoidDiff_def, avoidDiffPerms_eq_inf_compl,
    Finset.inclusion_exclusion_card_inf_compl (Finset.univ : Finset (Fin (n - r)))
      (diffBadEvent r s n), Finset.powerset_univ]
  rw [Fintype.sum_equiv (stepRTilingEquivArcSubset r n hr).symm _
    (fun T ↦ (-1 : ℤ) ^ (n - T.1.parts.card) *
      ((tilingCoeff s n (tilingPartition T.1) : ℤ) *
        ∏ k ∈ Finset.Icc 1 n, (((tilingPartition T.1).parts.count k).factorial : ℤ)))]
  · have hsub :
        (∑ T : {T : Finpartition (Finset.Icc 1 n) // IsStepRTiling r n T},
          (-1 : ℤ) ^ (n - T.1.parts.card) *
            ((tilingCoeff s n (tilingPartition T.1) : ℤ) *
              ∏ k ∈ Finset.Icc 1 n, (((tilingPartition T.1).parts.count k).factorial : ℤ))) =
          ∑ T ∈ stepRTilings r n,
            (-1 : ℤ) ^ (n - (tilingPartition T).parts.card) *
              ((tilingCoeff s n (tilingPartition T) : ℤ) *
                ∏ k ∈ Finset.Icc 1 n, (((tilingPartition T).parts.count k).factorial : ℤ)) := by
      rw [← Finset.sum_coe_sort (stepRTilings r n)]
      refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ mem_stepRTilings.symm) _ _
        fun T ↦ ?_
      simp only [Equiv.subtypeEquivRight_apply_coe, card_parts_eq_tilingPartition_card]
    rw [hsub, sum_stepRTilings_fiberwise r n (fun α ↦
      (-1 : ℤ) ^ (n - α.parts.card) *
        ((tilingCoeff s n α : ℤ) * ∏ k ∈ Finset.Icc 1 n, ((α.parts.count k).factorial : ℤ)))]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  · intro t
    rw [← card_parts_stepRTilingEquivArcSubset_symm r n hr t]
    congr 1
    rw [← Fintype.card_coe, Fintype.card_congr (directedFiberEquiv hr hs t), Fintype.card_sigma,
      Finset.sum_congr rfl fun U _ ↦ by convert card_sizeMatching rfl U.2.2,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.cast_mul,
      card_filter_tilingPartition_eq, Nat.cast_prod]

/-- Undirected inclusion-exclusion tiling formula for `b_{r,s}(n)` (`main.tex:314`). -/
theorem countAvoidAbsDiff_eq_sum_tilings (r s n : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (countAvoidAbsDiff r s n : ℤ) =
      ∑ α : Nat.Partition n,
        (tilingCoeff r n α : ℤ) * (tilingCoeff s n α : ℤ) *
          (-1 : ℤ) ^ (n - α.parts.card) *
          (∏ k ∈ Finset.Icc 1 n, ((α.parts.count k).factorial : ℤ)) *
          (2 : ℤ) ^ (α.parts.filter (1 < ·)).card := by
  classical
  rw [countAvoidAbsDiff_def, avoidAbsDiffPerms_eq_inf_compl,
    Finset.inclusion_exclusion_card_inf_compl (Finset.univ : Finset (Fin (n - r)))
      (absBadEvent r s n), Finset.powerset_univ]
  rw [Fintype.sum_equiv (stepRTilingEquivArcSubset r n hr).symm _
    (fun T ↦ (-1 : ℤ) ^ (n - T.1.parts.card) *
      ((tilingCoeff s n (tilingPartition T.1) : ℤ) *
        ((∏ k ∈ Finset.Icc 1 n, (((tilingPartition T.1).parts.count k).factorial : ℤ)) *
          (2 : ℤ) ^ (T.1.parts.filter (1 < Finset.card ·)).card)))]
  · have hsub :
        (∑ T : {T : Finpartition (Finset.Icc 1 n) // IsStepRTiling r n T},
          (-1 : ℤ) ^ (n - T.1.parts.card) *
            ((tilingCoeff s n (tilingPartition T.1) : ℤ) *
              ((∏ k ∈ Finset.Icc 1 n, (((tilingPartition T.1).parts.count k).factorial : ℤ)) *
                (2 : ℤ) ^ (T.1.parts.filter (1 < Finset.card ·)).card))) =
          ∑ T ∈ stepRTilings r n,
            (-1 : ℤ) ^ (n - (tilingPartition T).parts.card) *
              ((tilingCoeff s n (tilingPartition T) : ℤ) *
                ((∏ k ∈ Finset.Icc 1 n, (((tilingPartition T).parts.count k).factorial : ℤ)) *
                  (2 : ℤ) ^ ((tilingPartition T).parts.filter (1 < ·)).card)) := by
      rw [← Finset.sum_coe_sort (stepRTilings r n)]
      refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ mem_stepRTilings.symm) _ _
        fun T ↦ ?_
      simp only [Equiv.subtypeEquivRight_apply_coe, card_parts_eq_tilingPartition_card,
        card_parts_gt_one_eq]
    rw [hsub, sum_stepRTilings_fiberwise r n (fun α ↦
      (-1 : ℤ) ^ (n - α.parts.card) *
        ((tilingCoeff s n α : ℤ) *
          ((∏ k ∈ Finset.Icc 1 n, ((α.parts.count k).factorial : ℤ)) *
            (2 : ℤ) ^ (α.parts.filter (1 < ·)).card)))]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  · intro t
    set T := (stepRTilingEquivArcSubset r n hr).symm t
    let e : {I : Finset ℕ // I ∈ T.1.parts ∧ 1 < I.card} ≃
        ↥(T.1.parts.filter (1 < Finset.card ·)) :=
      Equiv.subtypeEquivRight fun _ ↦ by simp [Finset.mem_filter]
    let : Fintype {I : Finset ℕ // I ∈ T.1.parts ∧ 1 < I.card} :=
      Fintype.ofEquiv (T.1.parts.filter (1 < Finset.card ·)) e.symm
    rw [← card_parts_stepRTilingEquivArcSubset_symm r n hr t]
    congr 1
    rw [← Fintype.card_coe, Fintype.card_congr (absFiberEquiv hr hs t), Fintype.card_sigma]
    have hU : ∀ U : {U : Finpartition (Finset.Icc 1 n) //
          IsStepRTiling s n U ∧ tilingPartition U = tilingPartition T.1},
        Fintype.card (SizeMatching T.1 U.1 ×
            ({I : Finset ℕ // I ∈ T.1.parts ∧ 1 < I.card} → Bool)) =
          (∏ k ∈ Finset.Icc 1 n, ((tilingPartition T.1).parts.count k).factorial) *
            2 ^ (T.1.parts.filter (1 < Finset.card ·)).card := fun U ↦ by
      rw [Fintype.card_prod]
      have h1 : Fintype.card (SizeMatching T.1 U.1) =
          ∏ k ∈ Finset.Icc 1 n, ((tilingPartition T.1).parts.count k).factorial := by
        convert card_sizeMatching rfl U.2.2
      have h2 : Fintype.card ({I : Finset ℕ // I ∈ T.1.parts ∧ 1 < I.card} → Bool) =
          2 ^ (T.1.parts.filter (1 < Finset.card ·)).card := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_congr e, Fintype.card_coe]
      rw [h1, h2]
    rw [Finset.sum_congr rfl fun U _ ↦ hU U, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, card_filter_tilingPartition_eq, Nat.cast_prod]
    norm_num [mul_assoc]

/-- Specialization of `countAvoidAbsDiff_eq_sum_tilings` to `r = 1` as a sum over step-`s`
tilings (`b_{1,s}(n)`). -/
theorem countAvoidAbsDiff_one_eq_sum_stepS (s n : ℕ) (hs : 1 ≤ s) :
    (countAvoidAbsDiff 1 s n : ℤ) =
      ∑ T ∈ stepRTilings s n,
        (-1 : ℤ) ^ (n - T.parts.card) *
          (2 : ℤ) ^ (T.parts.filter (1 < Finset.card ·)).card *
          (T.parts.card.factorial : ℤ) := by
  classical
  rw [countAvoidAbsDiff_eq_sum_tilings 1 s n le_rfl hs]
  have hterm : ∀ α : Nat.Partition n,
      (tilingCoeff 1 n α : ℤ) * (tilingCoeff s n α : ℤ) *
        (-1 : ℤ) ^ (n - α.parts.card) *
        (∏ k ∈ Finset.Icc 1 n, ((α.parts.count k).factorial : ℤ)) *
        (2 : ℤ) ^ (α.parts.filter (1 < ·)).card =
        (tilingCoeff s n α : ℤ) *
          ((-1 : ℤ) ^ (n - α.parts.card) * (2 : ℤ) ^ (α.parts.filter (1 < ·)).card *
            (α.parts.card.factorial : ℤ)) := fun α ↦ by
    have hmul : (tilingCoeff 1 n α : ℤ) *
        (∏ k ∈ Finset.Icc 1 n, ((α.parts.count k).factorial : ℤ)) =
        (α.parts.card.factorial : ℤ) := by
      exact_mod_cast tilingCoeff_one_mul_factorial n α
    rw [← hmul]
    ring
  rw [Finset.sum_congr rfl fun α _ ↦ hterm α]
  have hcongr : ∑ T ∈ stepRTilings s n,
        (-1 : ℤ) ^ (n - T.parts.card) *
          (2 : ℤ) ^ (T.parts.filter (1 < Finset.card ·)).card *
          (T.parts.card.factorial : ℤ) =
      ∑ T ∈ stepRTilings s n,
        (-1 : ℤ) ^ (n - (tilingPartition T).parts.card) *
          (2 : ℤ) ^ ((tilingPartition T).parts.filter (1 < ·)).card *
          ((tilingPartition T).parts.card.factorial : ℤ) :=
    Finset.sum_congr rfl fun T _ ↦ by
      rw [card_parts_eq_tilingPartition_card, card_parts_gt_one_eq]
  rw [hcongr, sum_stepRTilings_fiberwise s n (fun α ↦
    (-1 : ℤ) ^ (n - α.parts.card) * (2 : ℤ) ^ (α.parts.filter (1 < ·)).card *
      (α.parts.card.factorial : ℤ))]

/-- Concrete paper value `a_{4,4}(1) = 1` (`main.tex:336`). -/
theorem countAvoidDiff_4_4_1 : countAvoidDiff 4 4 1 = 1 := by
  rw [countAvoidDiff_of_le 4 4 1 (by omega)]; decide

/-- Concrete paper value `a_{4,4}(2) = 2` (`main.tex:336`). -/
theorem countAvoidDiff_4_4_2 : countAvoidDiff 4 4 2 = 2 := by
  rw [countAvoidDiff_of_le 4 4 2 (by omega)]; decide

/-- Concrete paper value `a_{4,4}(3) = 6` (`main.tex:336`). -/
theorem countAvoidDiff_4_4_3 : countAvoidDiff 4 4 3 = 6 := by
  rw [countAvoidDiff_of_le 4 4 3 (by omega)]; decide

/-- Concrete paper value `a_{4,4}(4) = 24` (`main.tex:336`). -/
theorem countAvoidDiff_4_4_4 : countAvoidDiff 4 4 4 = 24 := by
  rw [countAvoidDiff_of_le 4 4 4 (by omega)]; decide

private def fin5Shift (q : Equiv.Perm (Fin 5)) (h0 : q 0 = 0) (h4 : q 4 = 4)
    (i : Fin 3) : Fin 3 :=
  ⟨(q ⟨i.1 + 1, by omega⟩).1 - 1, by
    have hi := i.isLt
    have ha : q ⟨i.1 + 1, by omega⟩ ≠ 0 :=
      fun h ↦ absurd (congrArg Fin.val (q.injective (h.trans h0.symm))) (by simp)
    have hb : q ⟨i.1 + 1, by omega⟩ ≠ 4 :=
      fun h ↦ absurd (congrArg Fin.val (q.injective (h.trans h4.symm))) (by dsimp; omega)
    omega⟩

private def fin5Mk (ρ : Equiv.Perm (Fin 3)) (i : Fin 5) : Fin 5 :=
  if h0 : i = 0 then 0 else if h4 : i = 4 then 4 else
    ⟨(ρ ⟨i.1 - 1, by
      have := i.isLt; have := Fin.val_ne_of_ne h0; have := Fin.val_ne_of_ne h4; omega⟩).1 + 1,
      by omega⟩

private theorem fin5Shift_cancel (q : Equiv.Perm (Fin 5)) (h0 : q 0 = 0) (h4 : q 4 = 4)
    (i : Fin 3) :
    fin5Shift q.symm (q.symm_apply_eq.mpr h0.symm) (q.symm_apply_eq.mpr h4.symm)
      (fin5Shift q h0 h4 i) = i := Fin.ext (by
  have hne0 : q ⟨i.1 + 1, by omega⟩ ≠ 0 :=
    fun h ↦ absurd (congrArg Fin.val (q.injective (h.trans h0.symm))) (by simp)
  have h1 : (⟨(q ⟨i.1 + 1, by omega⟩).1 - 1 + 1, by omega⟩ : Fin 5) =
      q ⟨i.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
  dsimp [fin5Shift]; simp [h1])

private theorem fin5Mk_cancel (ρ : Equiv.Perm (Fin 3)) (i : Fin 5) :
    fin5Mk ρ.symm (fin5Mk ρ i) = i := by
  have hne : ∀ k : Fin 3, (⟨k.1 + 1, by omega⟩ : Fin 5) ≠ 0 ∧
      (⟨k.1 + 1, by omega⟩ : Fin 5) ≠ 4 := fun k ↦
    ⟨Fin.ne_of_val_ne (by simp), Fin.ne_of_val_ne (by dsimp; have := k.isLt; omega)⟩
  fin_cases i <;> simp [fin5Mk, hne]

private def fin5FixEndsEquivPermFin3 :
    {π : Equiv.Perm (Fin 5) // π 0 = 0 ∧ π 4 = 4} ≃ Equiv.Perm (Fin 3) where
  toFun p :=
    { toFun := fin5Shift p.1 p.2.1 p.2.2
      invFun := fin5Shift p.1.symm (p.1.symm_apply_eq.mpr p.2.1.symm)
        (p.1.symm_apply_eq.mpr p.2.2.symm)
      left_inv := fin5Shift_cancel p.1 p.2.1 p.2.2
      right_inv := fin5Shift_cancel p.1.symm _ _ }
  invFun τ :=
    ⟨{ toFun := fin5Mk τ, invFun := fin5Mk τ.symm
       left_inv := fin5Mk_cancel τ, right_inv := fin5Mk_cancel τ.symm },
     by simp [fin5Mk], by simp [fin5Mk]⟩
  left_inv p := Subtype.ext (Equiv.Perm.ext fun i ↦ by
    have hne : ∀ k : Fin 5, k = 1 ∨ k = 2 ∨ k = 3 → p.1 k ≠ 0 := fun k hk h ↦ by
      have := congrArg Fin.val (p.1.injective (h.trans p.2.1.symm))
      rcases hk with rfl | rfl | rfl <;> simp at this
    fin_cases i
    · simp [fin5Mk, p.2.1]
    · exact Fin.ext (by simp [fin5Mk, fin5Shift]; have := hne 1 (by decide); omega)
    · exact Fin.ext (by simp [fin5Mk, fin5Shift]; have := hne 2 (by decide); omega)
    · exact Fin.ext (by simp [fin5Mk, fin5Shift]; have := hne 3 (by decide); omega)
    · simp [fin5Mk, p.2.2])
  right_inv τ := Equiv.Perm.ext fun i ↦ by fin_cases i <;> simp [fin5Shift, fin5Mk]

/-- Concrete paper value `a_{4,4}(5) = 114` (`main.tex:336`). -/
theorem countAvoidDiff_4_4_5 : countAvoidDiff 4 4 5 = 114 := by
  have hz : (countAvoidDiff 4 4 5 : ℤ) = 114 := by
    rw [countAvoidDiff_def, avoidDiffPerms_eq_inf_compl,
      Finset.inclusion_exclusion_card_inf_compl (Finset.univ : Finset (Fin (5 - 4)))
        (diffBadEvent 4 4 5)]
    have hpow : (Finset.univ : Finset (Fin (5 - 4))).powerset = {∅, {0}} := by decide
    rw [hpow, Finset.sum_pair (by decide)]
    have h0 : ((∅ : Finset (Fin 1)).inf (diffBadEvent 4 4 5)).card = 120 := by
      simp only [Finset.inf_empty, Finset.top_eq_univ, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin]
      decide
    have h1 : (({0} : Finset (Fin 1)).inf (diffBadEvent 4 4 5)).card = 6 := by
      rw [Finset.inf_singleton, ← Fintype.card_coe]
      have hset : {π : Equiv.Perm (Fin 5) // π ∈ diffBadEvent 4 4 5 0} ≃
          {π : Equiv.Perm (Fin 5) // π 0 = 0 ∧ π 4 = 4} :=
        Equiv.subtypeEquivRight fun π ↦ by
          simp only [diffBadEvent, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun h ↦ ?_,
            fun ⟨h0, h4⟩ ↦ by change (π 4 : ℤ) - (π 0 : ℤ) = 4; rw [h0, h4]; rfl⟩
          change (π 4 : ℤ) - (π 0 : ℤ) = 4 at h
          have := (π 4).isLt; have := (π 0).isLt
          exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
      rw [Fintype.card_congr (hset.trans fin5FixEndsEquivPermFin3), Fintype.card_perm,
        Fintype.card_fin]; decide
    simp only [Finset.card_empty, pow_zero, one_mul, Finset.card_singleton, pow_one, h0, h1]
    norm_num
  exact Nat.cast_injective hz

end Papers.arxiv_2211_02550
