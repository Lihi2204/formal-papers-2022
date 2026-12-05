module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Manuel, Sandi Klavzar, R. Prabha,
   Andrew Arokiaraj, "The geodesic cover problem for butterfly networks", arXiv:2210.12675v3,
   https://arxiv.org/abs/2210.12675, DOI: https://doi.org/10.46298/fi.10201. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_12675.Preliminaries
public import Papers.arxiv_2210_12675.Defs

/-!
# Boundary Sets and Maximal Boundary Geodesics

Formalization of the boundary vertex sets and  from Section 3.1.1 of Paul Manuel, Sandi Klavžar,
R. Prabha, and Andrew
Arokiaraj, *The geodesic cover problem for butterfly networks*
(`geodesic_cover_problem.tex`, arXiv:2210.12675v3, CC0 1.0):

1. **Boundary sets**: `levelZeroSet` ($U$), `levelLastSet`
   ($W$), `uBlueSet` ($U^b$), `uRedSet` ($U^r$), `wBlueSet` ($W^b$), `wRedSet` ($W^r$),
   disjointness, partitions, and `Set.ncard` computations.
2. **Maximal boundary geodesics**: same-color geodesics avoid
   the opposite boundary; opposite-color pairs admit unique geodesics through any opposite-boundary
   vertex (`Set.ncard = 2 ^ r`).

## Main declarations

* `levelZeroSet`, `levelLastSet`, `uBlueSet`, `uRedSet`, `wBlueSet`, `wRedSet`,
  `ncard_levelZeroSet`, `ncard_levelLastSet`, `ncard_uBlueSet`, `ncard_uRedSet`, `ncard_wBlueSet`,
  `ncard_wRedSet`.
* `disjoint_support_levelLastSet_of_same_levelZeroColor`,
  `disjoint_support_levelZeroSet_of_same_levelLastColor`,
  `disjoint_support_levelLastSet_of_isGeodesic_uBlue`,
  `disjoint_support_levelLastSet_of_isGeodesic_uRed`,
  `disjoint_support_levelZeroSet_of_isGeodesic_wBlue`,
  `disjoint_support_levelZeroSet_of_isGeodesic_wRed`,
  `existsUnique_geodesic_uBlue_uRed_through_levelLast`,
  `maximalGeodesicsUBlueURedEquivLevelLastSet`, `ncard_maximalGeodesics_uBlue_uRed`,
  `existsUnique_geodesic_wBlue_wRed_through_levelZero`,
  `maximalGeodesicsWBlueWRedEquivLevelZeroSet`, `ncard_maximalGeodesics_wBlue_wRed`.

## Source correspondence

* : `levelZeroSet`, `levelLastSet`, `uBlueSet`, `uRedSet`,
  `wBlueSet`, `wRedSet`, and their cardinality lemmas.
* : `disjoint_support_levelLastSet_of_isGeodesic_uBlue`,
  `disjoint_support_levelLastSet_of_isGeodesic_uRed`,
  `disjoint_support_levelZeroSet_of_isGeodesic_wBlue`,
  `disjoint_support_levelZeroSet_of_isGeodesic_wRed`,
  `existsUnique_geodesic_uBlue_uRed_through_levelLast`, `ncard_maximalGeodesics_uBlue_uRed`,
  `existsUnique_geodesic_wBlue_wRed_through_levelZero`, `ncard_maximalGeodesics_wBlue_wRed`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2210_12675

open SimpleGraph

/-! ### 1. Diamond-Representation Boundary Sets -/

section BoundarySets

/-- The set `U` of all level-`0` vertices of `butterflyGraph r`. -/
def levelZeroSet (r : ℕ) : Set (Fin (r + 1) × (Fin r → Bool)) := {v | v.1 = 0}

/-- The set `W` of all level-`r` vertices of `butterflyGraph r`. -/
def levelLastSet (r : ℕ) : Set (Fin (r + 1) × (Fin r → Bool)) := {v | v.1 = Fin.last r}

/-- The blue half `U^b` of level `0` (`levelZeroColor hr v.2 = .blue`). -/
def uBlueSet (r : ℕ) (hr : 1 ≤ r) : Set (Fin (r + 1) × (Fin r → Bool)) :=
  {v | v.1 = 0 ∧ levelZeroColor hr v.2 = .blue}

/-- The red half `U^r` of level `0` (`levelZeroColor hr v.2 = .red`). -/
def uRedSet (r : ℕ) (hr : 1 ≤ r) : Set (Fin (r + 1) × (Fin r → Bool)) :=
  {v | v.1 = 0 ∧ levelZeroColor hr v.2 = .red}

/-- The blue half `W^b` of level `r` (`levelLastColor hr v.2 = .blue`). -/
def wBlueSet (r : ℕ) (hr : 1 ≤ r) : Set (Fin (r + 1) × (Fin r → Bool)) :=
  {v | v.1 = Fin.last r ∧ levelLastColor hr v.2 = .blue}

/-- The red half `W^r` of level `r` (`levelLastColor hr v.2 = .red`). -/
def wRedSet (r : ℕ) (hr : 1 ≤ r) : Set (Fin (r + 1) × (Fin r → Bool)) :=
  {v | v.1 = Fin.last r ∧ levelLastColor hr v.2 = .red}

/-- Definitional expansion of `levelZeroSet`. -/
theorem levelZeroSet_def (r : ℕ) : levelZeroSet r = {v | v.1 = 0} := by rfl

/-- Definitional expansion of `levelLastSet`. -/
theorem levelLastSet_def (r : ℕ) : levelLastSet r = {v | v.1 = Fin.last r} := by rfl

/-- Definitional expansion of `uBlueSet`. -/
theorem uBlueSet_def (r : ℕ) (hr : 1 ≤ r) :
    uBlueSet r hr = {v | v.1 = 0 ∧ levelZeroColor hr v.2 = .blue} := by rfl

/-- Definitional expansion of `uRedSet`. -/
theorem uRedSet_def (r : ℕ) (hr : 1 ≤ r) :
    uRedSet r hr = {v | v.1 = 0 ∧ levelZeroColor hr v.2 = .red} := by rfl

/-- Definitional expansion of `wBlueSet`. -/
theorem wBlueSet_def (r : ℕ) (hr : 1 ≤ r) :
    wBlueSet r hr = {v | v.1 = Fin.last r ∧ levelLastColor hr v.2 = .blue} := by rfl

/-- Definitional expansion of `wRedSet`. -/
theorem wRedSet_def (r : ℕ) (hr : 1 ≤ r) :
    wRedSet r hr = {v | v.1 = Fin.last r ∧ levelLastColor hr v.2 = .red} := by rfl

@[simp, grind =] theorem mem_levelZeroSet_iff {r : ℕ} {v} : v ∈ levelZeroSet r ↔ v.1 = 0 := Iff.rfl

@[simp, grind =] theorem mem_levelLastSet_iff {r : ℕ} {v} :
    v ∈ levelLastSet r ↔ v.1 = Fin.last r := Iff.rfl

@[simp, grind =] theorem mem_uBlueSet_iff {r : ℕ} {hr : 1 ≤ r} {v} :
    v ∈ uBlueSet r hr ↔ v.1 = 0 ∧ levelZeroColor hr v.2 = .blue := Iff.rfl

@[simp, grind =] theorem mem_uRedSet_iff {r : ℕ} {hr : 1 ≤ r} {v} :
    v ∈ uRedSet r hr ↔ v.1 = 0 ∧ levelZeroColor hr v.2 = .red := Iff.rfl

@[simp, grind =] theorem mem_wBlueSet_iff {r : ℕ} {hr : 1 ≤ r} {v} :
    v ∈ wBlueSet r hr ↔ v.1 = Fin.last r ∧ levelLastColor hr v.2 = .blue := Iff.rfl

@[simp, grind =] theorem mem_wRedSet_iff {r : ℕ} {hr : 1 ≤ r} {v} :
    v ∈ wRedSet r hr ↔ v.1 = Fin.last r ∧ levelLastColor hr v.2 = .red := Iff.rfl

/-- For `1 ≤ r`, `levelZeroSet r` and `levelLastSet r` are disjoint. -/
theorem disjoint_levelZeroSet_levelLastSet (r : ℕ) (hr : 1 ≤ r) :
    Disjoint (levelZeroSet r) (levelLastSet r) := Set.disjoint_left.mpr fun v h0 hr' ↦ by
  have h1 := congrArg Fin.val ((mem_levelZeroSet_iff).mp h0)
  have h2 := congrArg Fin.val ((mem_levelLastSet_iff).mp hr')
  simp only [Fin.val_zero, Fin.val_last] at h1 h2; omega

/-- `uBlueSet r hr` and `uRedSet r hr` are disjoint. -/
theorem disjoint_uBlueSet_uRedSet (r : ℕ) (hr : 1 ≤ r) :
    Disjoint (uBlueSet r hr) (uRedSet r hr) :=
  Set.disjoint_left.mpr fun _ hb hr' ↦ by
    have h1 := (mem_uBlueSet_iff.mp hb).2
    have h2 := (mem_uRedSet_iff.mp hr').2
    rw [h1] at h2; cases h2

/-- `wBlueSet r hr` and `wRedSet r hr` are disjoint. -/
theorem disjoint_wBlueSet_wRedSet (r : ℕ) (hr : 1 ≤ r) :
    Disjoint (wBlueSet r hr) (wRedSet r hr) :=
  Set.disjoint_left.mpr fun _ hb hr' ↦ by
    have h1 := (mem_wBlueSet_iff.mp hb).2
    have h2 := (mem_wRedSet_iff.mp hr').2
    rw [h1] at h2; cases h2

/-- `uBlueSet r hr` and `uRedSet r hr` partition `levelZeroSet r`. -/
theorem uBlueSet_union_uRedSet (r : ℕ) (hr : 1 ≤ r) :
    uBlueSet r hr ∪ uRedSet r hr = levelZeroSet r := by
  ext v; simp only [Set.mem_union, mem_uBlueSet_iff, mem_uRedSet_iff, mem_levelZeroSet_iff]
  refine ⟨by rintro (⟨h0, _⟩ | ⟨h0, _⟩) <;> exact h0, fun h0 ↦ ?_⟩
  cases levelZeroColor hr v.2 <;> [exact Or.inr ⟨h0, rfl⟩; exact Or.inl ⟨h0, rfl⟩]

/-- `wBlueSet r hr` and `wRedSet r hr` partition `levelLastSet r`. -/
theorem wBlueSet_union_wRedSet (r : ℕ) (hr : 1 ≤ r) :
    wBlueSet r hr ∪ wRedSet r hr = levelLastSet r := by
  ext v; simp only [Set.mem_union, mem_wBlueSet_iff, mem_wRedSet_iff, mem_levelLastSet_iff]
  refine ⟨by rintro (⟨hr', _⟩ | ⟨hr', _⟩) <;> exact hr', fun hr' ↦ ?_⟩
  cases levelLastColor hr v.2 <;> [exact Or.inr ⟨hr', rfl⟩; exact Or.inl ⟨hr', rfl⟩]

/-- Every `normalU r k` belongs to `levelZeroSet r`. -/
theorem normalU_mem_levelZeroSet (r : ℕ) (k : Fin (2 ^ r)) : normalU r k ∈ levelZeroSet r :=
  normalU_fst r k

/-- Every `normalW r k` belongs to `levelLastSet r`. -/
theorem normalW_mem_levelLastSet (r : ℕ) (k : Fin (2 ^ r)) : normalW r k ∈ levelLastSet r :=
  normalW_fst r k

/-- Membership of `normalU r k` in `uBlueSet r hr` iff `uColor r k = .blue`. -/
theorem normalU_mem_uBlueSet_iff {r : ℕ} (hr : 1 ≤ r) (k : Fin (2 ^ r)) :
    normalU r k ∈ uBlueSet r hr ↔ uColor r k = .blue := by
  simp [normalU_fst, normalU_snd, levelZeroColor_butterflyFinEquiv hr]

/-- Membership of `normalU r k` in `uRedSet r hr` iff `uColor r k = .red`. -/
theorem normalU_mem_uRedSet_iff {r : ℕ} (hr : 1 ≤ r) (k : Fin (2 ^ r)) :
    normalU r k ∈ uRedSet r hr ↔ uColor r k = .red := by
  simp [normalU_fst, normalU_snd, levelZeroColor_butterflyFinEquiv hr]

/-- Membership of `normalW r k` in `wBlueSet r hr` iff `wColor r k = .blue`. -/
theorem normalW_mem_wBlueSet_iff {r : ℕ} (hr : 1 ≤ r) (k : Fin (2 ^ r)) :
    normalW r k ∈ wBlueSet r hr ↔ wColor r k = .blue := by
  simp [normalW_fst, normalW_snd, levelLastColor_butterflyFinEquiv hr]

/-- Membership of `normalW r k` in `wRedSet r hr` iff `wColor r k = .red`. -/
theorem normalW_mem_wRedSet_iff {r : ℕ} (hr : 1 ≤ r) (k : Fin (2 ^ r)) :
    normalW r k ∈ wRedSet r hr ↔ wColor r k = .red := by
  simp [normalW_fst, normalW_snd, levelLastColor_butterflyFinEquiv hr]

/-- `levelZeroSet r` has cardinality `2 ^ r`. -/
theorem ncard_levelZeroSet (r : ℕ) : (levelZeroSet r).ncard = 2 ^ r := by
  have hr : levelZeroSet r = Set.range (fun s : Fin r → Bool ↦ ((0 : Fin (r + 1)), s)) := by
    ext v; simp only [mem_levelZeroSet_iff, Set.mem_range]
    exact ⟨fun h0 ↦ ⟨v.2, Prod.ext h0.symm rfl⟩, fun ⟨s, hs⟩ ↦ hs ▸ rfl⟩
  rw [hr, Set.ncard_range_of_injective (fun _ _ h ↦ congrArg Prod.snd h),
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- `levelLastSet r` has cardinality `2 ^ r`. -/
theorem ncard_levelLastSet (r : ℕ) : (levelLastSet r).ncard = 2 ^ r := by
  have himg : (butterflyRevIso r) '' levelZeroSet r = levelLastSet r := by
    ext v; simp only [Set.mem_image, mem_levelZeroSet_iff, mem_levelLastSet_iff]
    exact ⟨by rintro ⟨w, hw0, rfl⟩; rw [butterflyRevIso_apply, hw0, Fin.rev_zero], fun hvr ↦
      ⟨butterflyRevIso r v, by rw [butterflyRevIso_apply, hvr, Fin.rev_last],
        butterflyRevIso_apply_apply r v⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ (butterflyRevIso r).injective, ncard_levelZeroSet]

private lemma image_butterflyLevelLastSwap_uBlueSet {r : ℕ} (hr : 1 ≤ r) :
    (butterflyLevelLastSwap r hr) '' uBlueSet r hr = uRedSet r hr := by
  have h0 : (0 : Fin (r + 1)).1 < r := hr
  ext v; simp only [Set.mem_image, mem_uBlueSet_iff, mem_uRedSet_iff]
  refine ⟨?_, fun ⟨hv0, hvr⟩ ↦ ⟨butterflyLevelLastSwap r hr v, ?_,
      butterflyLevelLastSwap_apply_apply r hr v⟩⟩
  · rintro ⟨w, ⟨hw0, hwb⟩, rfl⟩
    rw [show w = (0, w.2) from Prod.ext hw0 rfl, butterflyLevelLastSwap_of_lt hr h0 w.2]
    exact ⟨rfl, (levelZeroColor_eq_red_iff hr _).mpr
      (by simp [(levelZeroColor_eq_blue_iff hr w.2).mp hwb])⟩
  · rw [show v = (0, v.2) from Prod.ext hv0 rfl, butterflyLevelLastSwap_of_lt hr h0 v.2]
    exact ⟨rfl, (levelZeroColor_eq_blue_iff hr _).mpr
      (by simp [(levelZeroColor_eq_red_iff hr v.2).mp hvr])⟩

private lemma image_butterflyRevIso_uColors {r : ℕ} (hr : 1 ≤ r) :
    ((butterflyRevIso r) '' uBlueSet r hr = wRedSet r hr) ∧
      ((butterflyRevIso r) '' uRedSet r hr = wBlueSet r hr) := by
  have hrev : Fin.rev (⟨0, hr⟩ : Fin r) = ⟨r - 1, Nat.sub_lt hr one_pos⟩ := by
    ext; simp [Fin.val_rev]
  constructor <;> ext v <;> simp only [Set.mem_image, mem_uBlueSet_iff, mem_uRedSet_iff,
      mem_wRedSet_iff, mem_wBlueSet_iff] <;>
    refine ⟨?_, fun ⟨hvr, hwc⟩ ↦ ⟨butterflyRevIso r v, ?_, butterflyRevIso_apply_apply r v⟩⟩
  · rintro ⟨w, ⟨hw0, hwb⟩, rfl⟩; rw [butterflyRevIso_apply, hw0, Fin.rev_zero]
    exact ⟨rfl, (levelLastColor_eq_red_iff hr _).mpr
      (by simpa [hrev] using (levelZeroColor_eq_blue_iff hr w.2).mp hwb)⟩
  · rw [butterflyRevIso_apply, hvr, Fin.rev_last]; exact ⟨rfl, (levelZeroColor_eq_blue_iff hr _).mpr
      (by simpa [Fin.rev_rev, ← hrev] using (levelLastColor_eq_red_iff hr v.2).mp hwc)⟩
  · rintro ⟨w, ⟨hw0, hwr⟩, rfl⟩; rw [butterflyRevIso_apply, hw0, Fin.rev_zero]
    exact ⟨rfl, (levelLastColor_eq_blue_iff hr _).mpr
      (by simpa [hrev] using (levelZeroColor_eq_red_iff hr w.2).mp hwr)⟩
  · rw [butterflyRevIso_apply, hvr, Fin.rev_last]; exact ⟨rfl, (levelZeroColor_eq_red_iff hr _).mpr
      (by simpa [Fin.rev_rev, ← hrev] using (levelLastColor_eq_blue_iff hr v.2).mp hwc)⟩

/-- `uBlueSet r hr` has cardinality `2 ^ (r - 1)`. -/
theorem ncard_uBlueSet (r : ℕ) (hr : 1 ≤ r) : (uBlueSet r hr).ncard = 2 ^ (r - 1) := by
  have hsum : (uBlueSet r hr).ncard + (uRedSet r hr).ncard = (levelZeroSet r).ncard := by
    rw [← Set.ncard_union_eq (disjoint_uBlueSet_uRedSet r hr), uBlueSet_union_uRedSet]
  have heq : (uRedSet r hr).ncard = (uBlueSet r hr).ncard := by
    rw [← image_butterflyLevelLastSwap_uBlueSet hr,
      Set.ncard_image_of_injective _ (butterflyLevelLastSwap r hr).injective]
  have h2 : 2 ^ r = 2 * 2 ^ (r - 1) := by
    cases r with | zero => omega | succ m => simp [Nat.pow_succ, Nat.mul_comm]
  rw [heq, ncard_levelZeroSet, h2] at hsum; omega

/-- `uRedSet r hr` has cardinality `2 ^ (r - 1)`. -/
theorem ncard_uRedSet (r : ℕ) (hr : 1 ≤ r) : (uRedSet r hr).ncard = 2 ^ (r - 1) := by
  rw [← image_butterflyLevelLastSwap_uBlueSet hr,
    Set.ncard_image_of_injective _ (butterflyLevelLastSwap r hr).injective, ncard_uBlueSet]

/-- `wBlueSet r hr` has cardinality `2 ^ (r - 1)`. -/
theorem ncard_wBlueSet (r : ℕ) (hr : 1 ≤ r) : (wBlueSet r hr).ncard = 2 ^ (r - 1) := by
  rw [← (image_butterflyRevIso_uColors hr).2,
    Set.ncard_image_of_injective _ (butterflyRevIso r).injective, ncard_uRedSet]

/-- `wRedSet r hr` has cardinality `2 ^ (r - 1)`. -/
theorem ncard_wRedSet (r : ℕ) (hr : 1 ≤ r) : (wRedSet r hr).ncard = 2 ^ (r - 1) := by
  rw [← (image_butterflyRevIso_uColors hr).1,
    Set.ncard_image_of_injective _ (butterflyRevIso r).injective, ncard_uBlueSet]

end BoundarySets

/-! ### 2. Characterization of Maximal Boundary Geodesics -/

section MaximalBoundaryGeodesics

/-- Any geodesic between two level-`0` vertices of the same color avoids `levelLastSet r`. -/
theorem disjoint_support_levelLastSet_of_same_levelZeroColor {r : ℕ} (hr : 1 ≤ r)
    {u₁ u₂ : Fin (r + 1) × (Fin r → Bool)} (hu₁ : u₁ ∈ levelZeroSet r)
    (hu₂ : u₂ ∈ levelZeroSet r) (hcol : levelZeroColor hr u₁.2 = levelZeroColor hr u₂.2)
    {p : (butterflyGraph r).Walk u₁ u₂} (hp : p.IsGeodesic) :
    Disjoint {w | w ∈ p.support} (levelLastSet r) := by
  rw [Set.disjoint_left]; intro w hw_sup hw_last
  obtain ⟨q₁, q₂, hp_app⟩ := Walk.mem_support_iff_exists_append.mp hw_sup
  have h1 := natAbs_level_sub_le_length_walk q₁; have h2 := natAbs_level_sub_le_length_walk q₂
  have h10' : u₁.1 = 0 := mem_levelZeroSet_iff.mp hu₁
  have h20' : u₂.1 = 0 := mem_levelZeroSet_iff.mp hu₂
  have hwl : w.1 = Fin.last r := mem_levelLastSet_iff.mp hw_last
  have hl : 2 * r ≤ p.length := by
    have hlen := congrArg Walk.length hp_app; rw [Walk.length_append] at hlen
    have h10 : u₁.1.1 = 0 := congrArg Fin.val h10'
    have h20 : u₂.1.1 = 0 := congrArg Fin.val h20'
    have hwr : w.1.1 = r := by simpa [Fin.val_last] using congrArg Fin.val hwl
    omega
  have hd : (butterflyGraph r).dist u₁ u₂ ≤ 2 * (r - 1) := by
    rw [show u₁ = (0, u₁.2) from Prod.ext h10' rfl, show u₂ = (0, u₂.2) from Prod.ext h20' rfl]
    exact dist_butterflyGraph_zero_le_of_last_bit_eq hr
      (not_ne_iff.mp fun hne ↦ (levelZeroColor_ne_iff hr).mpr hne hcol)
  rw [Walk.isGeodesic_iff] at hp; omega

/-- Any geodesic between two level-`r` vertices of the same color avoids `levelZeroSet r`. -/
theorem disjoint_support_levelZeroSet_of_same_levelLastColor {r : ℕ} (hr : 1 ≤ r)
    {w₁ w₂ : Fin (r + 1) × (Fin r → Bool)} (hw₁ : w₁ ∈ levelLastSet r)
    (hw₂ : w₂ ∈ levelLastSet r) (hcol : levelLastColor hr w₁.2 = levelLastColor hr w₂.2)
    {p : (butterflyGraph r).Walk w₁ w₂} (hp : p.IsGeodesic) :
    Disjoint {u | u ∈ p.support} (levelZeroSet r) := by
  rw [Set.disjoint_left]; intro u hu_sup hu_zero
  obtain ⟨q₁, q₂, hp_app⟩ := Walk.mem_support_iff_exists_append.mp hu_sup
  have h1 := natAbs_level_sub_le_length_walk q₁; have h2 := natAbs_level_sub_le_length_walk q₂
  have h1r' : w₁.1 = Fin.last r := mem_levelLastSet_iff.mp hw₁
  have h2r' : w₂.1 = Fin.last r := mem_levelLastSet_iff.mp hw₂
  have hu0' : u.1 = 0 := mem_levelZeroSet_iff.mp hu_zero
  have hl : 2 * r ≤ p.length := by
    have hlen := congrArg Walk.length hp_app; rw [Walk.length_append] at hlen
    have h1r : w₁.1.1 = r := by simpa [Fin.val_last] using congrArg Fin.val h1r'
    have h2r : w₂.1.1 = r := by simpa [Fin.val_last] using congrArg Fin.val h2r'
    have hu0 : u.1.1 = 0 := congrArg Fin.val hu0'
    omega
  have hd : (butterflyGraph r).dist w₁ w₂ ≤ 2 * (r - 1) := by
    rw [show w₁ = (Fin.last r, w₁.2) from Prod.ext h1r' rfl,
      show w₂ = (Fin.last r, w₂.2) from Prod.ext h2r' rfl]
    exact dist_butterflyGraph_last_le_of_zero_bit_eq hr
      (not_ne_iff.mp fun hne ↦ (levelLastColor_ne_iff hr).mpr hne hcol)
  rw [Walk.isGeodesic_iff] at hp; omega

/-- Any geodesic between two vertices in `uBlueSet r hr` does not intersect `levelLastSet r`. -/
theorem disjoint_support_levelLastSet_of_isGeodesic_uBlue {r : ℕ} (hr : 1 ≤ r)
    {u₁ u₂ : Fin (r + 1) × (Fin r → Bool)} (hu₁ : u₁ ∈ uBlueSet r hr)
    (hu₂ : u₂ ∈ uBlueSet r hr) {p : (butterflyGraph r).Walk u₁ u₂} (hp : p.IsGeodesic) :
    Disjoint {w | w ∈ p.support} (levelLastSet r) :=
  disjoint_support_levelLastSet_of_same_levelZeroColor hr (mem_uBlueSet_iff.mp hu₁).1
    (mem_uBlueSet_iff.mp hu₂).1
    ((mem_uBlueSet_iff.mp hu₁).2.trans (mem_uBlueSet_iff.mp hu₂).2.symm) hp

/-- Any geodesic between two vertices in `uRedSet r hr` does not intersect `levelLastSet r`. -/
theorem disjoint_support_levelLastSet_of_isGeodesic_uRed {r : ℕ} (hr : 1 ≤ r)
    {u₁ u₂ : Fin (r + 1) × (Fin r → Bool)} (hu₁ : u₁ ∈ uRedSet r hr)
    (hu₂ : u₂ ∈ uRedSet r hr) {p : (butterflyGraph r).Walk u₁ u₂} (hp : p.IsGeodesic) :
    Disjoint {w | w ∈ p.support} (levelLastSet r) :=
  disjoint_support_levelLastSet_of_same_levelZeroColor hr (mem_uRedSet_iff.mp hu₁).1
    (mem_uRedSet_iff.mp hu₂).1
    ((mem_uRedSet_iff.mp hu₁).2.trans (mem_uRedSet_iff.mp hu₂).2.symm) hp

/-- Any geodesic between two vertices in `wBlueSet r hr` does not intersect `levelZeroSet r`. -/
theorem disjoint_support_levelZeroSet_of_isGeodesic_wBlue {r : ℕ} (hr : 1 ≤ r)
    {w₁ w₂ : Fin (r + 1) × (Fin r → Bool)} (hw₁ : w₁ ∈ wBlueSet r hr)
    (hw₂ : w₂ ∈ wBlueSet r hr) {p : (butterflyGraph r).Walk w₁ w₂} (hp : p.IsGeodesic) :
    Disjoint {u | u ∈ p.support} (levelZeroSet r) :=
  disjoint_support_levelZeroSet_of_same_levelLastColor hr (mem_wBlueSet_iff.mp hw₁).1
    (mem_wBlueSet_iff.mp hw₂).1
    ((mem_wBlueSet_iff.mp hw₁).2.trans (mem_wBlueSet_iff.mp hw₂).2.symm) hp

/-- Any geodesic between two vertices in `wRedSet r hr` does not intersect `levelZeroSet r`. -/
theorem disjoint_support_levelZeroSet_of_isGeodesic_wRed {r : ℕ} (hr : 1 ≤ r)
    {w₁ w₂ : Fin (r + 1) × (Fin r → Bool)} (hw₁ : w₁ ∈ wRedSet r hr)
    (hw₂ : w₂ ∈ wRedSet r hr) {p : (butterflyGraph r).Walk w₁ w₂} (hp : p.IsGeodesic) :
    Disjoint {u | u ∈ p.support} (levelZeroSet r) :=
  disjoint_support_levelZeroSet_of_same_levelLastColor hr (mem_wRedSet_iff.mp hw₁).1
    (mem_wRedSet_iff.mp hw₂).1
    ((mem_wRedSet_iff.mp hw₁).2.trans (mem_wRedSet_iff.mp hw₂).2.symm) hp

private lemma diametralWalkThroughW_mid_inj {r : ℕ}
    {w₁ w₂ u₁ u₂ : Fin (r + 1) × (Fin r → Bool)}
    (hw₁ : w₁.1 = Fin.last r) (hw₂ : w₂.1 = Fin.last r) (hu₁ : u₁.1 = 0) (hu₂ : u₂.1 = 0)
    (heq : diametralWalkThroughW r w₁ u₁ u₂ hw₁ hu₁ hu₂ =
      diametralWalkThroughW r w₂ u₁ u₂ hw₂ hu₁ hu₂) : w₁ = w₂ := by
  have hm := heq ▸ mem_support_diametralWalkThroughW_mid r w₁ u₁ u₂ hw₁ hu₁ hu₂
  rw [mem_support_diametralWalkThroughW_iff] at hm
  refine hm.elim (fun h ↦ ?_) (fun h ↦ ?_) <;>
    exact ((support_inter_level_last_butterflyCrossWalk _ w₂.2 ▸ Set.mem_inter h hw₁ :) :
      w₁ = (Fin.last r, w₂.2)).trans (Prod.ext hw₂.symm rfl)

private lemma diametralWalkThroughU_mid_inj {r : ℕ}
    {u₁ u₂ w₁ w₂ : Fin (r + 1) × (Fin r → Bool)}
    (hu₁ : u₁.1 = 0) (hu₂ : u₂.1 = 0) (hw₁ : w₁.1 = Fin.last r) (hw₂ : w₂.1 = Fin.last r)
    (heq : diametralWalkThroughU r u₁ w₁ w₂ hu₁ hw₁ hw₂ =
      diametralWalkThroughU r u₂ w₁ w₂ hu₂ hw₁ hw₂) : u₁ = u₂ := by
  have hm := heq ▸ mem_support_diametralWalkThroughU_mid r u₁ w₁ w₂ hu₁ hw₁ hw₂
  rw [mem_support_diametralWalkThroughU_iff] at hm
  refine hm.elim (fun h ↦ ?_) (fun h ↦ ?_) <;>
    exact ((support_inter_level_zero_butterflyCrossWalk u₂.2 _ ▸ Set.mem_inter h hu₁ :) :
      u₁ = (0, u₂.2)).trans (Prod.ext hu₂.symm rfl)

/-- For `u₁ ∈ uBlueSet r hr`, `u₂ ∈ uRedSet r hr`, and `w ∈ levelLastSet r`, there is a unique
geodesic from `u₁` to `u₂` passing through `w`, namely `diametralWalkThroughW`, and it is
maximal. -/
theorem existsUnique_geodesic_uBlue_uRed_through_levelLast {r : ℕ} (hr : 1 ≤ r)
    {u₁ u₂ w : Fin (r + 1) × (Fin r → Bool)} (hu₁ : u₁ ∈ uBlueSet r hr)
    (hu₂ : u₂ ∈ uRedSet r hr) (hw : w ∈ levelLastSet r) :
    (∃! p : (butterflyGraph r).Walk u₁ u₂, p.IsGeodesic ∧ w ∈ p.support) ∧
      (diametralWalkThroughW r w u₁ u₂ (mem_levelLastSet_iff.mp hw)
        (mem_uBlueSet_iff.mp hu₁).1 (mem_uRedSet_iff.mp hu₂).1).IsMaximalGeodesic := by
  have hc : levelZeroColor hr u₁.2 ≠ levelZeroColor hr u₂.2 := by
    rw [(mem_uBlueSet_iff.mp hu₁).2, (mem_uRedSet_iff.mp hu₂).2]; decide
  exact ⟨existsUnique_diametralWalkThroughW hr (mem_levelLastSet_iff.mp hw)
      (mem_uBlueSet_iff.mp hu₁).1 (mem_uRedSet_iff.mp hu₂).1 hc,
    isMaximalGeodesic_diametralWalkThroughW hr (mem_levelLastSet_iff.mp hw)
      (mem_uBlueSet_iff.mp hu₁).1 (mem_uRedSet_iff.mp hu₂).1 hc⟩

/-- Bijection between `levelLastSet r` and maximal geodesics from `u₁ ∈ uBlueSet r hr` to
`u₂ ∈ uRedSet r hr`. -/
noncomputable def maximalGeodesicsUBlueURedEquivLevelLastSet {r : ℕ} (hr : 1 ≤ r)
    {u₁ u₂ : Fin (r + 1) × (Fin r → Bool)} (hu₁ : u₁ ∈ uBlueSet r hr)
    (hu₂ : u₂ ∈ uRedSet r hr) :
    levelLastSet r ≃ {p : (butterflyGraph r).Walk u₁ u₂ | p.IsMaximalGeodesic} where
  toFun w := ⟨diametralWalkThroughW r w.1 u₁ u₂ (mem_levelLastSet_iff.mp w.2)
      (mem_uBlueSet_iff.mp hu₁).1 (mem_uRedSet_iff.mp hu₂).1,
    isMaximalGeodesic_diametralWalkThroughW hr (mem_levelLastSet_iff.mp w.2)
      (mem_uBlueSet_iff.mp hu₁).1 (mem_uRedSet_iff.mp hu₂).1
      (by rw [(mem_uBlueSet_iff.mp hu₁).2, (mem_uRedSet_iff.mp hu₂).2]; decide)⟩
  invFun p :=
    let hc : levelZeroColor hr u₁.2 ≠ levelZeroColor hr u₂.2 := by
      rw [(mem_uBlueSet_iff.mp hu₁).2, (mem_uRedSet_iff.mp hu₂).2]; decide
    let h := exists_level_last_of_bit_last_ne hr ((levelZeroColor_ne_iff hr).mp hc) p.1
    ⟨Classical.choose h, mem_levelLastSet_iff.mpr
      (Fin.ext (by simpa [Fin.val_last] using (Classical.choose_spec h).2))⟩
  left_inv w := Subtype.ext (by
    have hc : levelZeroColor hr u₁.2 ≠ levelZeroColor hr u₂.2 := by
      rw [(mem_uBlueSet_iff.mp hu₁).2, (mem_uRedSet_iff.mp hu₂).2]; decide
    let h := exists_level_last_of_bit_last_ne hr ((levelZeroColor_ne_iff hr).mp hc)
      (diametralWalkThroughW r w.1 u₁ u₂ (mem_levelLastSet_iff.mp w.2)
        (mem_uBlueSet_iff.mp hu₁).1 (mem_uRedSet_iff.mp hu₂).1)
    exact (diametralWalkThroughW_mid_inj (mem_levelLastSet_iff.mp w.2)
      (Fin.ext (by simpa [Fin.val_last] using (Classical.choose_spec h).2))
      (mem_uBlueSet_iff.mp hu₁).1 (mem_uRedSet_iff.mp hu₂).1
      (eq_diametralWalkThroughW_of_isGeodesic
        (Fin.ext (by simpa [Fin.val_last] using (Classical.choose_spec h).2))
        (mem_uBlueSet_iff.mp hu₁).1 (mem_uRedSet_iff.mp hu₂).1
        (isGeodesic_diametralWalkThroughW hr (mem_levelLastSet_iff.mp w.2)
          (mem_uBlueSet_iff.mp hu₁).1 (mem_uRedSet_iff.mp hu₂).1 hc)
        (Classical.choose_spec h).1)).symm)
  right_inv p := Subtype.ext (by
    have hc : levelZeroColor hr u₁.2 ≠ levelZeroColor hr u₂.2 := by
      rw [(mem_uBlueSet_iff.mp hu₁).2, (mem_uRedSet_iff.mp hu₂).2]; decide
    let h := exists_level_last_of_bit_last_ne hr ((levelZeroColor_ne_iff hr).mp hc) p.1
    exact (eq_diametralWalkThroughW_of_isGeodesic
      (Fin.ext (by simpa [Fin.val_last] using (Classical.choose_spec h).2))
      (mem_uBlueSet_iff.mp hu₁).1 (mem_uRedSet_iff.mp hu₂).1 p.2.isGeodesic
      (Classical.choose_spec h).1).symm)

/-- There are exactly `2 ^ r` maximal geodesics from `u₁ ∈ uBlueSet r hr` to
`u₂ ∈ uRedSet r hr`. -/
theorem ncard_maximalGeodesics_uBlue_uRed {r : ℕ} (hr : 1 ≤ r)
    {u₁ u₂ : Fin (r + 1) × (Fin r → Bool)} (hu₁ : u₁ ∈ uBlueSet r hr)
    (hu₂ : u₂ ∈ uRedSet r hr) :
    ({p : (butterflyGraph r).Walk u₁ u₂ | p.IsMaximalGeodesic}).ncard = 2 ^ r := by
  rw [← Nat.card_coe_set_eq,
    Nat.card_congr (maximalGeodesicsUBlueURedEquivLevelLastSet hr hu₁ hu₂).symm,
    Nat.card_coe_set_eq, ncard_levelLastSet]

/-- For `w₁ ∈ wBlueSet r hr`, `w₂ ∈ wRedSet r hr`, and `u ∈ levelZeroSet r`, there is a unique
geodesic from `w₁` to `w₂` passing through `u`, namely `diametralWalkThroughU`, and it is
maximal. -/
theorem existsUnique_geodesic_wBlue_wRed_through_levelZero {r : ℕ} (hr : 1 ≤ r)
    {w₁ w₂ u : Fin (r + 1) × (Fin r → Bool)} (hw₁ : w₁ ∈ wBlueSet r hr)
    (hw₂ : w₂ ∈ wRedSet r hr) (hu : u ∈ levelZeroSet r) :
    (∃! p : (butterflyGraph r).Walk w₁ w₂, p.IsGeodesic ∧ u ∈ p.support) ∧
      (diametralWalkThroughU r u w₁ w₂ (mem_levelZeroSet_iff.mp hu)
        (mem_wBlueSet_iff.mp hw₁).1 (mem_wRedSet_iff.mp hw₂).1).IsMaximalGeodesic := by
  have hc : levelLastColor hr w₁.2 ≠ levelLastColor hr w₂.2 := by
    rw [(mem_wBlueSet_iff.mp hw₁).2, (mem_wRedSet_iff.mp hw₂).2]; decide
  exact ⟨existsUnique_diametralWalkThroughU hr (mem_levelZeroSet_iff.mp hu)
      (mem_wBlueSet_iff.mp hw₁).1 (mem_wRedSet_iff.mp hw₂).1 hc,
    isMaximalGeodesic_diametralWalkThroughU hr (mem_levelZeroSet_iff.mp hu)
      (mem_wBlueSet_iff.mp hw₁).1 (mem_wRedSet_iff.mp hw₂).1 hc⟩

/-- Bijection between `levelZeroSet r` and maximal geodesics from `w₁ ∈ wBlueSet r hr` to
`w₂ ∈ wRedSet r hr`. -/
noncomputable def maximalGeodesicsWBlueWRedEquivLevelZeroSet {r : ℕ} (hr : 1 ≤ r)
    {w₁ w₂ : Fin (r + 1) × (Fin r → Bool)} (hw₁ : w₁ ∈ wBlueSet r hr)
    (hw₂ : w₂ ∈ wRedSet r hr) :
    levelZeroSet r ≃ {p : (butterflyGraph r).Walk w₁ w₂ | p.IsMaximalGeodesic} where
  toFun u := ⟨diametralWalkThroughU r u.1 w₁ w₂ (mem_levelZeroSet_iff.mp u.2)
      (mem_wBlueSet_iff.mp hw₁).1 (mem_wRedSet_iff.mp hw₂).1,
    isMaximalGeodesic_diametralWalkThroughU hr (mem_levelZeroSet_iff.mp u.2)
      (mem_wBlueSet_iff.mp hw₁).1 (mem_wRedSet_iff.mp hw₂).1
      (by rw [(mem_wBlueSet_iff.mp hw₁).2, (mem_wRedSet_iff.mp hw₂).2]; decide)⟩
  invFun p :=
    let hc : levelLastColor hr w₁.2 ≠ levelLastColor hr w₂.2 := by
      rw [(mem_wBlueSet_iff.mp hw₁).2, (mem_wRedSet_iff.mp hw₂).2]; decide
    let h := exists_level_zero_of_bit_zero_ne hr ((levelLastColor_ne_iff hr).mp hc) p.1
    ⟨Classical.choose h, mem_levelZeroSet_iff.mpr
      (Fin.ext (by simpa [Fin.val_zero] using (Classical.choose_spec h).2))⟩
  left_inv u := Subtype.ext (by
    have hc : levelLastColor hr w₁.2 ≠ levelLastColor hr w₂.2 := by
      rw [(mem_wBlueSet_iff.mp hw₁).2, (mem_wRedSet_iff.mp hw₂).2]; decide
    let h := exists_level_zero_of_bit_zero_ne hr ((levelLastColor_ne_iff hr).mp hc)
      (diametralWalkThroughU r u.1 w₁ w₂ (mem_levelZeroSet_iff.mp u.2)
        (mem_wBlueSet_iff.mp hw₁).1 (mem_wRedSet_iff.mp hw₂).1)
    exact (diametralWalkThroughU_mid_inj (mem_levelZeroSet_iff.mp u.2)
      (Fin.ext (by simpa [Fin.val_zero] using (Classical.choose_spec h).2))
      (mem_wBlueSet_iff.mp hw₁).1 (mem_wRedSet_iff.mp hw₂).1
      (eq_diametralWalkThroughU_of_isGeodesic
        (Fin.ext (by simpa [Fin.val_zero] using (Classical.choose_spec h).2))
        (mem_wBlueSet_iff.mp hw₁).1 (mem_wRedSet_iff.mp hw₂).1
        (isGeodesic_diametralWalkThroughU hr (mem_levelZeroSet_iff.mp u.2)
          (mem_wBlueSet_iff.mp hw₁).1 (mem_wRedSet_iff.mp hw₂).1 hc)
        (Classical.choose_spec h).1)).symm)
  right_inv p := Subtype.ext (by
    have hc : levelLastColor hr w₁.2 ≠ levelLastColor hr w₂.2 := by
      rw [(mem_wBlueSet_iff.mp hw₁).2, (mem_wRedSet_iff.mp hw₂).2]; decide
    let h := exists_level_zero_of_bit_zero_ne hr ((levelLastColor_ne_iff hr).mp hc) p.1
    exact (eq_diametralWalkThroughU_of_isGeodesic
      (Fin.ext (by simpa [Fin.val_zero] using (Classical.choose_spec h).2))
      (mem_wBlueSet_iff.mp hw₁).1 (mem_wRedSet_iff.mp hw₂).1 p.2.isGeodesic
      (Classical.choose_spec h).1).symm)

/-- There are exactly `2 ^ r` maximal geodesics from `w₁ ∈ wBlueSet r hr` to
`w₂ ∈ wRedSet r hr`. -/
theorem ncard_maximalGeodesics_wBlue_wRed {r : ℕ} (hr : 1 ≤ r)
    {w₁ w₂ : Fin (r + 1) × (Fin r → Bool)} (hw₁ : w₁ ∈ wBlueSet r hr)
    (hw₂ : w₂ ∈ wRedSet r hr) :
    ({p : (butterflyGraph r).Walk w₁ w₂ | p.IsMaximalGeodesic}).ncard = 2 ^ r := by
  rw [← Nat.card_coe_set_eq,
    Nat.card_congr (maximalGeodesicsWBlueWRedEquivLevelZeroSet hr hw₁ hw₂).symm,
    Nat.card_coe_set_eq, ncard_levelZeroSet]

end MaximalBoundaryGeodesics

end Papers.arxiv_2210_12675
