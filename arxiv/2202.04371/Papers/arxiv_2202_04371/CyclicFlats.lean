module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kristóf Bérczi, Tamás Király, Tamás Schwarcz, Yutaro Yamaguchi, and Yu Yokoi,
"Hypergraph characterization of split matroids", arXiv:2202.04371,
https://arxiv.org/abs/2202.04371 (DOI: 10.1016/j.jcta.2022.105697).
Original paper copyright (c) 2022–2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.Connectivity
public import PaperLib.Combinatorics.Matroid.Flat
public import PaperLib.Combinatorics.Matroid.Intersection

import Mathlib.Tactic.TautoSet

/-!
# Proper Flats, Cyclic-Flat Axioms, and Structural Minor Lemmas

This module formalizes the cyclic-flat preliminaries from Section 2 of Bérczi, Király, Schwarcz,
Yamaguchi, and Yokoi, *"Hypergraph characterization of split matroids"* (`arXiv:2202.04371`),
together with cyclic-flat minor and separator lemmas used for the excluded-minor characterization
of elementary split matroids.

## Main declarations

- `IsProperFlat`, `IsProperCyclicFlat`: proper flats and proper cyclic flats (nonzero
  natural-number rank and not equal to the ground set `M.E`), with isomorphism invariance
  (`iso_isProperFlat_image_iff`, `iso_isProperCyclicFlat_image_iff`) and loopless characterization
  (`isProperCyclicFlat_iff_ne_empty_ne_ground`).
- `IsCyclicFlatSystem`: the Sims / Bonin–de Mier cyclic-flat axiom scheme (Z0)–(Z3).
- `isCyclicFlatSystem_cyclicFlats`, `indep_iff_forall_isCyclicFlat`,
  `cyclicFlat_rk_sup_add_rk_inf_add_ncard_le`: forward direction showing that the cyclic flats and
  ranks of any finite matroid satisfy (Z0)–(Z3) and determine its independent sets.
- `ofCyclicFlats`, `ofCyclicFlats_rk_of_mem`, `ofCyclicFlats_isCyclicFlat_iff`,
  `ofCyclicFlats_indep_iff`, `exists_matroid_cyclicFlats_iff`, `eq_of_cyclicFlats_eq`: construction
  of a finite matroid from a cyclic-flat system via submodular rank, full characterization, and
  uniqueness.
- `isCyclic_rk_lt_ncard_of_nonempty`, `isSeparator_isCyclicFlat_of_loopless_coloopless`,
  `isSeparator_isProperCyclicFlat_of_loopless_coloopless`, `eq_unifOn_of_no_isProperCyclicFlat`,
  `isCyclic_isLoop_contract_sdiff_singleton`, `isFlat_isColoop_restrict_insert`,
  `restrict_contract_loopless_coloopless_of_ssubset`: structural lemmas connecting cyclic flats,
  separators, uniform matroids, and loop/coloop minors.

## Source correspondence

In `split.tex`:

- Section 2 (, proper flats): `IsProperFlat`, `isProperFlat_def`,
  `IsProperCyclicFlat`, `isProperCyclicFlat_def`, `isProperCyclicFlat_iff_ne_empty_ne_ground`.
-  (–): `IsCyclicFlatSystem`,
  `isCyclicFlatSystem_def`, `isCyclicFlat_rk_lt_of_ssubset`,
  `isCyclicFlat_rk_lt_add_ncard_sdiff_of_ssubset`, `isCyclicFlat_rk_inter_eq_rk_cyclicCore_add`,
  `cyclicFlat_rk_sup_add_rk_inf_add_ncard_le`, `isCyclicFlatSystem_cyclicFlats`,
  `indep_iff_forall_isCyclicFlat`, `ofCyclicFlats`, `ofCyclicFlats_ground`,
  `instFiniteOfCyclicFlats`, `ofCyclicFlats_rk_of_mem`, `ofCyclicFlats_isCyclicFlat_iff`,
  `ofCyclicFlats_indep_iff`, `exists_matroid_cyclicFlats_iff`, `eq_of_cyclicFlats_eq`.
- Section 4 (, structural cyclic-flat claims in the proof):
  `isCyclic_rk_lt_ncard_of_nonempty`, `isSeparator_isCyclicFlat_of_loopless_coloopless`,
  `isSeparator_isProperCyclicFlat_of_loopless_coloopless`, `eq_unifOn_of_no_isProperCyclicFlat`,
  `isCyclic_isLoop_contract_sdiff_singleton`, `isFlat_isColoop_restrict_insert`,
  `restrict_contract_loopless_coloopless_of_ssubset`.

## Formalization Notes

None.
-/

@[expose] public section

open Set

namespace Papers.arxiv_2202_04371

open Matroid

/-! ### 1. Proper Flats and Proper Cyclic Flats -/

section ProperFlats

variable {α β : Type*} {M : Matroid α} {N : Matroid β} {F Z : Set α}

/-- A flat `F` of `M` is proper if it has positive natural-number rank and is not the full ground
set `M.E`. -/
def IsProperFlat (M : Matroid α) (F : Set α) : Prop :=
  M.IsFlat F ∧ 0 < M.rk F ∧ F ≠ M.E

/-- Unfolded definition of `IsProperFlat`. -/
theorem isProperFlat_def (M : Matroid α) (F : Set α) :
    IsProperFlat M F ↔ M.IsFlat F ∧ 0 < M.rk F ∧ F ≠ M.E := Iff.rfl

@[simp, grind =]
lemma isProperFlat_iff : IsProperFlat M F ↔ M.IsFlat F ∧ 0 < M.rk F ∧ F ≠ M.E := Iff.rfl

/-- Every proper flat of `M` is a flat of `M`. -/
lemma IsProperFlat.isFlat (hF : IsProperFlat M F) : M.IsFlat F := hF.1
/-- Every proper flat of `M` has strictly positive rank. -/
lemma IsProperFlat.rk_pos (hF : IsProperFlat M F) : 0 < M.rk F := hF.2.1
/-- Every proper flat of `M` differs from the ground set `M.E`. -/
lemma IsProperFlat.ne_ground (hF : IsProperFlat M F) : F ≠ M.E := hF.2.2
/-- Every proper flat of `M` is a subset of `M.E`. -/
lemma IsProperFlat.subset_ground (hF : IsProperFlat M F) : F ⊆ M.E := hF.isFlat.subset_ground

/-- Every proper flat of `M` is nonempty. -/
lemma IsProperFlat.ne_empty (hF : IsProperFlat M F) : F ≠ ∅ := by
  rintro rfl; exact hF.rk_pos.ne' M.rk_empty

private lemma iso_image_ne_ground_iff (e : M.Iso N) {X : Set α} (hX : X ⊆ M.E) :
    e.image X ≠ N.E ↔ X ≠ M.E :=
  not_congr ⟨fun h ↦ by rw [← e.symm_image_image hX, h, e.symm.image_ground],
    fun h ↦ by rw [h, e.image_ground]⟩

/-- A matroid isomorphism preserves proper flats contained in the ground set. -/
lemma iso_isProperFlat_image_iff (e : M.Iso N) {F : Set α} (hF : F ⊆ M.E) :
    IsProperFlat N (e.image F) ↔ IsProperFlat M F := by
  rw [isProperFlat_iff, isProperFlat_iff, e.isFlat_image_iff hF, e.rk_image hF,
    iso_image_ne_ground_iff e hF]

/-- A matroid isomorphism preserves cyclic sets contained in the ground set. -/
lemma iso_isCyclic_image_iff (e : M.Iso N) {X : Set α} (hX : X ⊆ M.E) :
    N.IsCyclic (e.image X) ↔ M.IsCyclic X := by
  rw [isCyclic_iff_compl_isFlat_dual, isCyclic_iff_compl_isFlat_dual,
    and_iff_right (e.image_subset_ground X), and_iff_right hX,
    ← e.image_ground, ← e.image_sdiff, ← e.dual_image,
    e.dual.isFlat_image_iff (show M.E \ X ⊆ M✶.E from sdiff_subset)]

/-- A matroid isomorphism preserves cyclic flats contained in the ground set. -/
lemma iso_isCyclicFlat_image_iff (e : M.Iso N) {Z : Set α} (hZ : Z ⊆ M.E) :
    N.IsCyclicFlat (e.image Z) ↔ M.IsCyclicFlat Z := by
  rw [isCyclicFlat_def, isCyclicFlat_def, e.isFlat_image_iff hZ, iso_isCyclic_image_iff e hZ]

/-- A cyclic flat `Z` of `M` is proper if it has positive natural-number rank and is not the full
ground set `M.E`. -/
def IsProperCyclicFlat (M : Matroid α) (Z : Set α) : Prop :=
  M.IsCyclicFlat Z ∧ 0 < M.rk Z ∧ Z ≠ M.E

/-- Unfolded definition of `IsProperCyclicFlat`. -/
theorem isProperCyclicFlat_def (M : Matroid α) (Z : Set α) :
    IsProperCyclicFlat M Z ↔ M.IsCyclicFlat Z ∧ 0 < M.rk Z ∧ Z ≠ M.E := Iff.rfl

@[simp, grind =]
lemma isProperCyclicFlat_iff :
    IsProperCyclicFlat M Z ↔ M.IsCyclicFlat Z ∧ 0 < M.rk Z ∧ Z ≠ M.E := Iff.rfl

/-- Every proper cyclic flat of `M` is a cyclic flat of `M`. -/
lemma IsProperCyclicFlat.isCyclicFlat (hZ : IsProperCyclicFlat M Z) : M.IsCyclicFlat Z := hZ.1
/-- Every proper cyclic flat of `M` is a proper flat of `M`. -/
lemma IsProperCyclicFlat.isProperFlat (hZ : IsProperCyclicFlat M Z) : IsProperFlat M Z :=
  ⟨hZ.1.isFlat, hZ.2.1, hZ.2.2⟩
/-- Every proper cyclic flat of `M` is a flat of `M`. -/
lemma IsProperCyclicFlat.isFlat (hZ : IsProperCyclicFlat M Z) : M.IsFlat Z := hZ.1.isFlat
/-- Every proper cyclic flat of `M` is a cyclic set of `M`. -/
lemma IsProperCyclicFlat.isCyclic (hZ : IsProperCyclicFlat M Z) : M.IsCyclic Z := hZ.1.isCyclic
/-- Every proper cyclic flat of `M` has strictly positive rank. -/
lemma IsProperCyclicFlat.rk_pos (hZ : IsProperCyclicFlat M Z) : 0 < M.rk Z := hZ.2.1
/-- Every proper cyclic flat of `M` differs from the ground set `M.E`. -/
lemma IsProperCyclicFlat.ne_ground (hZ : IsProperCyclicFlat M Z) : Z ≠ M.E := hZ.2.2
/-- Every proper cyclic flat of `M` is a subset of `M.E`. -/
lemma IsProperCyclicFlat.subset_ground (hZ : IsProperCyclicFlat M Z) : Z ⊆ M.E :=
  hZ.1.subset_ground
/-- Every proper cyclic flat of `M` is nonempty. -/
lemma IsProperCyclicFlat.ne_empty (hZ : IsProperCyclicFlat M Z) : Z ≠ ∅ :=
  hZ.isProperFlat.ne_empty

/-- A matroid isomorphism preserves proper cyclic flats contained in the ground set. -/
lemma iso_isProperCyclicFlat_image_iff (e : M.Iso N) {Z : Set α} (hZ : Z ⊆ M.E) :
    IsProperCyclicFlat N (e.image Z) ↔ IsProperCyclicFlat M Z := by
  rw [isProperCyclicFlat_iff, isProperCyclicFlat_iff, iso_isCyclicFlat_image_iff e hZ,
    e.rk_image hZ, iso_image_ne_ground_iff e hZ]

private lemma rk_pos_of_nonempty_of_loopless [RankFinite M] [M.Loopless] {X : Set α}
    (hXE : X ⊆ M.E) (hne : X.Nonempty) : 0 < M.rk X := by
  obtain ⟨e, heX⟩ := hne
  have h1 : M.rk {e} = 1 := by
    rw [(M.isNonloop_of_loopless (hXE heX)).indep.rk_eq_ncard, ncard_singleton]
  have hle : M.rk {e} ≤ M.rk X := M.rk_mono (singleton_subset_iff.mpr heX)
  omega

/-- In a finite-rank loopless matroid, a cyclic flat is proper if and only if it is neither `∅`
nor `M.E`. -/
theorem isProperCyclicFlat_iff_ne_empty_ne_ground [RankFinite M] [M.Loopless] :
    IsProperCyclicFlat M Z ↔ M.IsCyclicFlat Z ∧ Z ≠ ∅ ∧ Z ≠ M.E := by
  rw [isProperCyclicFlat_iff]
  refine and_congr_right fun hZ ↦ and_congr_left fun _ ↦ ⟨fun hpos ↦ ?_, fun hne ↦ ?_⟩
  · rintro rfl
    exact hpos.ne' M.rk_empty
  · exact rk_pos_of_nonempty_of_loopless hZ.subset_ground (nonempty_iff_ne_empty.mpr hne)

end ProperFlats

/-! ### 2. Cyclic-Flat Axioms and Matroid Construction -/

section CyclicFlatSystem

variable {α : Type*}

/-- The Sims / Bonin–de Mier cyclic-flat axiom system on a ground set `S`: a nonempty family `Z`
of subsets of `S` equipped with `r : Set α → ℕ` forming a lattice under inclusion with a rank-`0`
minimum element, satisfying strict monotonicity and strict subadditivity on proper inclusions,
and the cyclic-flat submodular inequality. -/
def IsCyclicFlatSystem (S : Set α) (Z : Set (Set α)) (r : Set α → ℕ) : Prop :=
  (∀ X ∈ Z, X ⊆ S) ∧
  Z.Nonempty ∧
  (∃ Z₀ ∈ Z, (∀ X ∈ Z, Z₀ ⊆ X) ∧ r Z₀ = 0) ∧
  (∀ X ∈ Z, ∀ Y ∈ Z,
    (∃ U ∈ Z, X ⊆ U ∧ Y ⊆ U ∧ ∀ W ∈ Z, X ⊆ W → Y ⊆ W → U ⊆ W) ∧
    (∃ L ∈ Z, L ⊆ X ∧ L ⊆ Y ∧ ∀ W ∈ Z, W ⊆ X → W ⊆ Y → W ⊆ L)) ∧
  (∀ X ∈ Z, ∀ Y ∈ Z, X ⊂ Y → r X < r Y ∧ r Y < r X + (Y \ X).ncard) ∧
  (∀ X ∈ Z, ∀ Y ∈ Z, ∀ U ∈ Z, ∀ L ∈ Z,
    (X ⊆ U ∧ Y ⊆ U ∧ ∀ W ∈ Z, X ⊆ W → Y ⊆ W → U ⊆ W) →
    (L ⊆ X ∧ L ⊆ Y ∧ ∀ W ∈ Z, W ⊆ X → W ⊆ Y → W ⊆ L) →
    r U + r L + ((X ∩ Y) \ L).ncard ≤ r X + r Y)

/-- Unfolded definition of `IsCyclicFlatSystem`. -/
theorem isCyclicFlatSystem_def (S : Set α) (Z : Set (Set α)) (r : Set α → ℕ) :
    IsCyclicFlatSystem S Z r ↔
      (∀ X ∈ Z, X ⊆ S) ∧
      Z.Nonempty ∧
      (∃ Z₀ ∈ Z, (∀ X ∈ Z, Z₀ ⊆ X) ∧ r Z₀ = 0) ∧
      (∀ X ∈ Z, ∀ Y ∈ Z,
        (∃ U ∈ Z, X ⊆ U ∧ Y ⊆ U ∧ ∀ W ∈ Z, X ⊆ W → Y ⊆ W → U ⊆ W) ∧
        (∃ L ∈ Z, L ⊆ X ∧ L ⊆ Y ∧ ∀ W ∈ Z, W ⊆ X → W ⊆ Y → W ⊆ L)) ∧
      (∀ X ∈ Z, ∀ Y ∈ Z, X ⊂ Y → r X < r Y ∧ r Y < r X + (Y \ X).ncard) ∧
      (∀ X ∈ Z, ∀ Y ∈ Z, ∀ U ∈ Z, ∀ L ∈ Z,
        (X ⊆ U ∧ Y ⊆ U ∧ ∀ W ∈ Z, X ⊆ W → Y ⊆ W → U ⊆ W) →
        (L ⊆ X ∧ L ⊆ Y ∧ ∀ W ∈ Z, W ⊆ X → W ⊆ Y → W ⊆ L) →
        r U + r L + ((X ∩ Y) \ L).ncard ≤ r X + r Y) := Iff.rfl

section SystemProjections

variable {S : Set α} {Z : Set (Set α)} {r r₁ r₂ : Set α → ℕ}

/-- Every member of a cyclic-flat system on `S` is contained in `S`. -/
lemma IsCyclicFlatSystem.subset_ground (hZ : IsCyclicFlatSystem S Z r) {X : Set α} (hX : X ∈ Z) :
    X ⊆ S := hZ.1 X hX

/-- The family `Z` of a cyclic-flat system is nonempty. -/
lemma IsCyclicFlatSystem.nonempty (hZ : IsCyclicFlatSystem S Z r) : Z.Nonempty := hZ.2.1

/-- A cyclic-flat system has a minimum element `Z₀ ∈ Z` of rank `0`. -/
lemma IsCyclicFlatSystem.exists_bot (hZ : IsCyclicFlatSystem S Z r) :
    ∃ Z₀ ∈ Z, (∀ X ∈ Z, Z₀ ⊆ X) ∧ r Z₀ = 0 := hZ.2.2.1
/-- Any two members of a cyclic-flat system admit a least upper bound in `Z`. -/
lemma IsCyclicFlatSystem.exists_join (hZ : IsCyclicFlatSystem S Z r) {X Y : Set α}
    (hX : X ∈ Z) (hY : Y ∈ Z) :
    ∃ U ∈ Z, X ⊆ U ∧ Y ⊆ U ∧ ∀ W ∈ Z, X ⊆ W → Y ⊆ W → U ⊆ W := (hZ.2.2.2.1 X hX Y hY).1
/-- Any two members of a cyclic-flat system admit a greatest lower bound in `Z`. -/
lemma IsCyclicFlatSystem.exists_meet (hZ : IsCyclicFlatSystem S Z r) {X Y : Set α}
    (hX : X ∈ Z) (hY : Y ∈ Z) :
    ∃ L ∈ Z, L ⊆ X ∧ L ⊆ Y ∧ ∀ W ∈ Z, W ⊆ X → W ⊆ Y → W ⊆ L := (hZ.2.2.2.1 X hX Y hY).2
/-- Strict rank monotonicity on strict inclusions in a cyclic-flat system. -/
lemma IsCyclicFlatSystem.r_lt_of_ssubset (hZ : IsCyclicFlatSystem S Z r) {X Y : Set α}
    (hX : X ∈ Z) (hY : Y ∈ Z) (hXY : X ⊂ Y) : r X < r Y :=
  (hZ.2.2.2.2.1 X hX Y hY hXY).1
/-- Strict subadditivity on strict inclusions in a cyclic-flat system. -/
lemma IsCyclicFlatSystem.r_lt_add_ncard_sdiff_of_ssubset (hZ : IsCyclicFlatSystem S Z r)
    {X Y : Set α} (hX : X ∈ Z) (hY : Y ∈ Z) (hXY : X ⊂ Y) :
    r Y < r X + (Y \ X).ncard :=
  (hZ.2.2.2.2.1 X hX Y hY hXY).2
/-- Weak rank monotonicity on inclusions in a cyclic-flat system. -/
lemma IsCyclicFlatSystem.r_le_of_subset (hZ : IsCyclicFlatSystem S Z r) {X Y : Set α}
    (hX : X ∈ Z) (hY : Y ∈ Z) (hXY : X ⊆ Y) : r X ≤ r Y :=
  hXY.eq_or_ssubset.elim (fun h ↦ h ▸ le_rfl) fun hss ↦ (hZ.r_lt_of_ssubset hX hY hss).le
/-- Weak subadditivity on inclusions in a cyclic-flat system. -/
lemma IsCyclicFlatSystem.r_le_add_ncard_sdiff_of_subset (hZ : IsCyclicFlatSystem S Z r)
    {X Y : Set α} (hX : X ∈ Z) (hY : Y ∈ Z) (hXY : X ⊆ Y) :
    r Y ≤ r X + (Y \ X).ncard :=
  hXY.eq_or_ssubset.elim (fun h ↦ by simp [h]) fun hss ↦
    (hZ.r_lt_add_ncard_sdiff_of_ssubset hX hY hss).le
/-- Cyclic-flat submodular inequality for joins and meets in a cyclic-flat system. -/
lemma IsCyclicFlatSystem.submod (hZ : IsCyclicFlatSystem S Z r) {X Y U L : Set α}
    (hX : X ∈ Z) (hY : Y ∈ Z) (hU : U ∈ Z) (hL : L ∈ Z)
    (hU_lub : X ⊆ U ∧ Y ⊆ U ∧ ∀ W ∈ Z, X ⊆ W → Y ⊆ W → U ⊆ W)
    (hL_glb : L ⊆ X ∧ L ⊆ Y ∧ ∀ W ∈ Z, W ⊆ X → W ⊆ Y → W ⊆ L) :
    r U + r L + ((X ∩ Y) \ L).ncard ≤ r X + r Y :=
  hZ.2.2.2.2.2 X hX Y hY U hU L hL hU_lub hL_glb

/-- `IsCyclicFlatSystem` depends on `r` only through its values on `Z`. -/
lemma IsCyclicFlatSystem.congr_r (hZ : IsCyclicFlatSystem S Z r₁)
    (h : ∀ X ∈ Z, r₁ X = r₂ X) : IsCyclicFlatSystem S Z r₂ := by
  refine ⟨fun _ hX ↦ hZ.subset_ground hX, hZ.nonempty, ?_, fun X hX Y hY ↦
      ⟨hZ.exists_join hX hY, hZ.exists_meet hX hY⟩, ?_, ?_⟩
  · obtain ⟨Z₀, hZ₀, hmin, hr0⟩ := hZ.exists_bot
    exact ⟨Z₀, hZ₀, hmin, by rw [← h Z₀ hZ₀, hr0]⟩
  · intro X hX Y hY hXY
    rw [← h X hX, ← h Y hY]
    exact ⟨hZ.r_lt_of_ssubset hX hY hXY, hZ.r_lt_add_ncard_sdiff_of_ssubset hX hY hXY⟩
  · intro X hX Y hY U hU L hL hU_lub hL_glb
    rw [← h X hX, ← h Y hY, ← h U hU, ← h L hL]
    exact hZ.submod hX hY hU hL hU_lub hL_glb

end SystemProjections

section Forward

variable {M : Matroid α} {X Y : Set α}

private lemma isFlat_rk_lt_of_ssubset [RankFinite M] (hX : M.IsFlat X) (hYE : Y ⊆ M.E)
    (hXY : X ⊂ Y) : M.rk X < M.rk Y := by
  obtain ⟨e, heY, heX⟩ := exists_of_ssubset hXY
  have hecl : e ∉ M.closure X := by rwa [hX.closure]
  have hne : M.rk (insert e X) ≠ M.rk X :=
    (mem_closure_iff_rk_insert_eq (M.isRkFinite_set X) (hYE heY)).not.mp hecl
  have hle1 : M.rk X ≤ M.rk (insert e X) := M.rk_mono (subset_insert e X)
  have hle2 : M.rk (insert e X) ≤ M.rk Y := M.rk_mono (insert_subset heY hXY.subset)
  omega

private lemma ncard_sdiff_add_ncard_sdiff_eq {A B C : Set α} (hAB : A ⊆ B) (hBC : B ⊆ C)
    (hC : C.Finite) : (C \ B).ncard + (B \ A).ncard = (C \ A).ncard := by
  have hunion : (C \ B) ∪ (B \ A) = C \ A := by
    ext z; simp only [mem_union, mem_sdiff]
    exact ⟨fun h ↦ h.elim (fun hz ↦ ⟨hz.1, fun hzA ↦ hz.2 (hAB hzA)⟩) (fun hz ↦ ⟨hBC hz.1, hz.2⟩),
      fun ⟨hzC, hzA⟩ ↦ (em (z ∈ B)).elim (fun hzB ↦ Or.inr ⟨hzB, hzA⟩)
        (fun hzB ↦ Or.inl ⟨hzC, hzB⟩)⟩
  have hdisj : Disjoint (C \ B) (B \ A) := disjoint_left.mpr fun _ h₁ h₂ ↦ h₁.2 h₂.1
  rw [← ncard_union_eq hdisj hC.sdiff (hC.subset hBC).sdiff, hunion]

private lemma isCyclic_rk_lt_add_ncard_sdiff_of_ssubset [M.Finite] (hXE : X ⊆ M.E)
    (hY : M.IsCyclic Y) (hXY : X ⊂ Y) : M.rk Y < M.rk X + (Y \ X).ncard := by
  have hYd : M✶.IsFlat (M.E \ Y) := (isCyclic_iff_compl_isFlat_dual.mp hY).2
  have hss : M.E \ Y ⊂ M.E \ X := by
    refine ssubset_of_subset_not_subset (sdiff_subset_sdiff_right hXY.subset) fun hsub ↦ ?_
    obtain ⟨e, heY, heX⟩ := exists_of_ssubset hXY
    exact (hsub ⟨hY.subset_ground heY, heX⟩).2 heY
  have hlt : M✶.rk (M.E \ Y) < M✶.rk (M.E \ X) := isFlat_rk_lt_of_ssubset hYd sdiff_subset hss
  have h1 := M.dual_rk_add_rank (X := M.E \ Y) sdiff_subset
  rw [sdiff_sdiff_cancel_left hY.subset_ground] at h1
  have h2 := M.dual_rk_add_rank (X := M.E \ X) sdiff_subset
  rw [sdiff_sdiff_cancel_left hXE] at h2
  have hcard := ncard_sdiff_add_ncard_sdiff_eq hXY.subset hY.subset_ground M.ground_finite
  omega

/-- Strict rank monotonicity on strict inclusions of cyclic flats in a finite-rank matroid. -/
lemma isCyclicFlat_rk_lt_of_ssubset [RankFinite M] (hX : M.IsCyclicFlat X) (hY : M.IsCyclicFlat Y)
    (hXY : X ⊂ Y) : M.rk X < M.rk Y :=
  isFlat_rk_lt_of_ssubset hX.isFlat hY.subset_ground hXY

/-- Strict rank subadditivity on strict inclusions of cyclic flats in a finite matroid. -/
lemma isCyclicFlat_rk_lt_add_ncard_sdiff_of_ssubset [M.Finite] (hX : M.IsCyclicFlat X)
    (hY : M.IsCyclicFlat Y) (hXY : X ⊂ Y) : M.rk Y < M.rk X + (Y \ X).ncard :=
  isCyclic_rk_lt_add_ncard_sdiff_of_ssubset hX.subset_ground hY.isCyclic hXY

private lemma rk_eq_rk_cyclicCore_add_ncard_sdiff [M.Finite] {A : Set α} (hA : A ⊆ M.E) :
    M.rk A = M.rk (M.cyclicCore A) + (A \ M.cyclicCore A).ncard := by
  have hcompl : M.E \ M.cyclicCore A = M✶.closure (M.E \ A) := by
    rw [cyclicCore_eq_compl_dual_closure, inter_eq_self_of_subset_left hA]
    ext e; simp only [mem_sdiff]
    refine ⟨fun ⟨heE, hnot⟩ ↦ (em (e ∈ A)).elim
        (fun heA ↦ by_contra fun hecl ↦ hnot ⟨heA, hecl⟩)
        (fun heA ↦ M✶.subset_closure (M.E \ A) sdiff_subset ⟨heE, heA⟩),
      fun hecl ↦ ⟨M✶.closure_subset_ground _ hecl, fun ⟨_, hne⟩ ↦ hne hecl⟩⟩
  have hrk_eq : M✶.rk (M.E \ M.cyclicCore A) = M✶.rk (M.E \ A) := by rw [hcompl, rk_closure_eq]
  have h1 := M.dual_rk_add_rank (X := M.E \ M.cyclicCore A) sdiff_subset
  rw [sdiff_sdiff_cancel_left (M.cyclicCore_subset_ground A)] at h1
  have h2 := M.dual_rk_add_rank (X := M.E \ A) sdiff_subset
  rw [sdiff_sdiff_cancel_left hA] at h2
  have hcard := ncard_sdiff_add_ncard_sdiff_eq (M.cyclicCore_subset A) hA M.ground_finite
  omega

/-- For any two cyclic flats `X` and `Y` of a finite matroid `M`, every element of
`(X ∩ Y) \ M.cyclicCore (X ∩ Y)` contributes `1` to `M.rk (X ∩ Y)` above the cyclic core. -/
lemma isCyclicFlat_rk_inter_eq_rk_cyclicCore_add [M.Finite] (hX : M.IsCyclicFlat X)
    (hY : M.IsCyclicFlat Y) :
    M.rk (X ∩ Y) = M.rk (M.cyclicCore (X ∩ Y)) + ((X ∩ Y) \ M.cyclicCore (X ∩ Y)).ncard :=
  rk_eq_rk_cyclicCore_add_ncard_sdiff (hX.isFlat.inter hY.isFlat).subset_ground

/-- Cyclic-flat submodular inequality in the bundled cyclic-flat lattice `M.CyclicFlat` of a
finite matroid `M`. -/
theorem cyclicFlat_rk_sup_add_rk_inf_add_ncard_le [M.Finite] (X Y : M.CyclicFlat) :
    M.rk (X ⊔ Y : M.CyclicFlat) + M.rk (X ⊓ Y : M.CyclicFlat) +
      (((X : Set α) ∩ (Y : Set α)) \ (X ⊓ Y : M.CyclicFlat)).ncard ≤ M.rk X + M.rk Y := by
  have hsub := M.rk_submod (X : Set α) (Y : Set α)
  have hsup : M.rk (X ⊔ Y : M.CyclicFlat) = M.rk ((X : Set α) ∪ Y) := by
    rw [CyclicFlat.coe_sup, rk_closure_eq]
  have hinf := isCyclicFlat_rk_inter_eq_rk_cyclicCore_add
    (show M.IsCyclicFlat (X : Set α) from X.isCyclicFlat)
    (show M.IsCyclicFlat (Y : Set α) from Y.isCyclicFlat)
  rw [← CyclicFlat.coe_inf] at hinf
  omega

/-- The family of cyclic flats and subset rank function of any finite matroid `M` satisfy the
cyclic-flat axioms `IsCyclicFlatSystem`. -/
theorem isCyclicFlatSystem_cyclicFlats (M : Matroid α) [M.Finite] :
    IsCyclicFlatSystem M.E {Z | M.IsCyclicFlat Z} M.rk := by
  refine ⟨fun _ hX ↦ hX.subset_ground, ⟨M.loops, M.isCyclicFlat_loops⟩, ?_, ?_, ?_, ?_⟩
  · exact ⟨M.loops, M.isCyclicFlat_loops, fun _ hX ↦ hX.isFlat.loops_subset, by
      rw [loops, rk_closure_eq, rk_empty]⟩
  · intro X hX Y hY
    let X' : M.CyclicFlat := ⟨X, hX⟩
    let Y' : M.CyclicFlat := ⟨Y, hY⟩
    refine ⟨⟨(X' ⊔ Y' : M.CyclicFlat), (X' ⊔ Y' : M.CyclicFlat).isCyclicFlat,
        le_sup_left (a := X') (b := Y'), le_sup_right (a := X') (b := Y'),
        fun W hW hXW hYW ↦ sup_le (a := X') (b := Y') (c := ⟨W, hW⟩) hXW hYW⟩,
      ⟨(X' ⊓ Y' : M.CyclicFlat), (X' ⊓ Y' : M.CyclicFlat).isCyclicFlat,
        inf_le_left (a := X') (b := Y'), inf_le_right (a := X') (b := Y'),
        fun W hW hWX hWY ↦
          show ((⟨W, hW⟩ : M.CyclicFlat) : Set α) ⊆ (X' ⊓ Y' : M.CyclicFlat) from
            le_inf (show (⟨W, hW⟩ : M.CyclicFlat) ≤ X' from hWX)
              (show (⟨W, hW⟩ : M.CyclicFlat) ≤ Y' from hWY)⟩⟩
  · intro X hX Y hY hXY
    exact ⟨isCyclicFlat_rk_lt_of_ssubset hX hY hXY,
      isCyclicFlat_rk_lt_add_ncard_sdiff_of_ssubset hX hY hXY⟩
  · intro X hX Y hY U hU L hL ⟨hXU, hYU, hU_min⟩ ⟨hLX, hLY, hL_max⟩
    let X' : M.CyclicFlat := ⟨X, hX⟩
    let Y' : M.CyclicFlat := ⟨Y, hY⟩
    have hU_eq : U = ((X' ⊔ Y' : M.CyclicFlat) : Set α) := Subset.antisymm
      (hU_min _ (X' ⊔ Y' : M.CyclicFlat).isCyclicFlat
        (le_sup_left (a := X') (b := Y')) (le_sup_right (a := X') (b := Y')))
      (sup_le (a := X') (b := Y') (c := ⟨U, hU⟩) hXU hYU)
    have hL_eq : L = ((X' ⊓ Y' : M.CyclicFlat) : Set α) := Subset.antisymm
      (show ((⟨L, hL⟩ : M.CyclicFlat) : Set α) ⊆ (X' ⊓ Y' : M.CyclicFlat) from
        le_inf (show (⟨L, hL⟩ : M.CyclicFlat) ≤ X' from hLX)
          (show (⟨L, hL⟩ : M.CyclicFlat) ≤ Y' from hLY))
      (hL_max _ (X' ⊓ Y' : M.CyclicFlat).isCyclicFlat
        (inf_le_left (a := X') (b := Y')) (inf_le_right (a := X') (b := Y')))
    rw [hU_eq, hL_eq]
    exact cyclicFlat_rk_sup_add_rk_inf_add_ncard_le X' Y'

/-- A subset `X ⊆ M.E` of a finite-rank matroid is cyclic if and only if removing any single
element from `X` preserves its rank. -/
private lemma isCyclic_iff_forall_rk_sdiff_singleton [RankFinite M] (hXE : X ⊆ M.E) :
    M.IsCyclic X ↔ ∀ e ∈ X, M.rk (X \ {e}) = M.rk X := by
  refine ⟨fun hX e heX ↦ ?_, fun hrk ↦ isCyclic_iff_subset_cyclicCore.mpr ⟨hXE, fun e heX ↦ ?_⟩⟩
  · obtain ⟨C, hC, hCX, heC⟩ := mem_cyclicCore_iff.mp (hX.cyclicCore_eq.symm ▸ heX)
    have hecl : e ∈ M.closure (X \ {e}) :=
      M.closure_mono (sdiff_subset_sdiff_left hCX) (hC.mem_closure_sdiff_singleton_of_mem heC)
    have hEq := (mem_closure_iff_rk_insert_eq (M.isRkFinite_set _) (hXE heX)).mp hecl
    rw [insert_sdiff_singleton, insert_eq_of_mem heX] at hEq
    exact hEq.symm
  · have hEq : M.rk (insert e (X \ {e})) = M.rk (X \ {e}) := by
      rw [insert_sdiff_singleton, insert_eq_of_mem heX, hrk e heX]
    have hecl : e ∈ M.closure (X \ {e}) :=
      (mem_closure_iff_rk_insert_eq (M.isRkFinite_set _) (hXE heX)).mpr hEq
    obtain ⟨C, hCss, hC, heC⟩ := exists_isCircuit_of_mem_closure hecl (fun h ↦ h.2 rfl)
    rw [insert_sdiff_singleton, insert_eq_of_mem heX] at hCss
    exact mem_cyclicCore_iff.mpr ⟨C, hC, hCss, heC⟩

/-- A nonempty cyclic set in a finite matroid has rank strictly smaller than its cardinality. -/
lemma isCyclic_rk_lt_ncard_of_nonempty [M.Finite] {Z : Set α} (hZ : M.IsCyclic Z)
    (hne : Z.Nonempty) : M.rk Z < Z.ncard := by
  have h := isCyclic_rk_lt_add_ncard_sdiff_of_ssubset (empty_subset M.E) hZ (empty_ssubset.mpr hne)
  simpa using h

/-- Independence characterization via cyclic flats in a finite matroid `M`: a set `I` is
independent in `M` if and only if `I ⊆ M.E` and `(I ∩ Z).ncard ≤ M.rk Z` for every cyclic flat
`Z` of `M`. -/
theorem indep_iff_forall_isCyclicFlat [M.Finite] {I : Set α} :
    M.Indep I ↔ I ⊆ M.E ∧ ∀ Z, M.IsCyclicFlat Z → (I ∩ Z).ncard ≤ M.rk Z := by
  refine ⟨fun hI ↦ ⟨hI.subset_ground, fun Z _ ↦ ?_⟩, fun ⟨hIE, hbd⟩ ↦ ?_⟩
  · rw [← (hI.inter_right Z).rk_eq_ncard]
    exact M.rk_mono inter_subset_right
  · by_contra hnot
    obtain ⟨C, hCI, hC⟩ := ((not_indep_iff hIE).mp hnot).exists_isCircuit_subset
    have hCF : M.IsCyclicFlat (M.closure C) := ⟨M.isFlat_closure C, hC.isCyclic.closure⟩
    have hCsub : C ⊆ I ∩ M.closure C :=
      subset_inter hCI (M.subset_closure C hC.subset_ground)
    have hcard : C.ncard ≤ M.rk C := by
      calc C.ncard ≤ (I ∩ M.closure C).ncard :=
            ncard_le_ncard hCsub (M.set_finite _ (inter_subset_left.trans hIE))
        _ ≤ M.rk (M.closure C) := hbd _ hCF
        _ = M.rk C := M.rk_closure_eq C
    have hlt : M.rk C < C.ncard := isCyclic_rk_lt_ncard_of_nonempty hC.isCyclic hC.nonempty
    omega

end Forward

section Backward

variable {S : Set α} {Z : Set (Set α)} {r : Set α → ℕ}

private noncomputable def cyclicFlatRankFun (Z : Set (Set α)) (r : Set α → ℕ) (X : Set α) : ℕ :=
  sInf ((fun W ↦ r W + (X \ W).ncard) '' Z)

private lemma cyclicFlatRankFun_le (r : Set α → ℕ) {W : Set α} (hW : W ∈ Z) (X : Set α) :
    cyclicFlatRankFun Z r X ≤ r W + (X \ W).ncard :=
  Nat.sInf_le ⟨W, hW, rfl⟩

private lemma exists_cyclicFlatRankFun_eq (r : Set α → ℕ) (hZ : Z.Nonempty) (X : Set α) :
    ∃ W ∈ Z, cyclicFlatRankFun Z r X = r W + (X \ W).ncard := by
  obtain ⟨W, hW, hEq⟩ := Nat.sInf_mem (hZ.image (fun W ↦ r W + (X \ W).ncard))
  exact ⟨W, hW, hEq.symm⟩

private lemma ncard_sdiff_inter_add_union_le {X Y W₁ W₂ : Set α}
    (hX : X.Finite) (hY : Y.Finite) :
    ((X ∩ Y) \ (W₁ ∩ W₂)).ncard + ((X ∪ Y) \ (W₁ ∪ W₂)).ncard ≤
      (X \ W₁).ncard + (Y \ W₂).ncard := by
  have hD₁ : (X \ W₁).Finite := hX.sdiff
  have hD₂ : (Y \ W₂).Finite := hY.sdiff
  have hU_sub : (X ∩ Y) \ (W₁ ∩ W₂) ⊆ (X \ W₁) ∪ (Y \ W₂) := by tauto_set
  have hV_sub : (X ∪ Y) \ (W₁ ∪ W₂) ⊆ (X \ W₁) ∪ (Y \ W₂) := by tauto_set
  have hUV_inter : ((X ∩ Y) \ (W₁ ∩ W₂)) ∩ ((X ∪ Y) \ (W₁ ∪ W₂)) ⊆ (X \ W₁) ∩ (Y \ W₂) := by
    tauto_set
  rw [← ncard_inter_add_ncard_union _ _
        ((hD₁.union hD₂).subset hU_sub) ((hD₁.union hD₂).subset hV_sub),
      ← ncard_inter_add_ncard_union (X \ W₁) (Y \ W₂) hD₁ hD₂]
  exact add_le_add (ncard_le_ncard hUV_inter (hD₁.inter_of_left _))
    (ncard_le_ncard (union_subset hU_sub hV_sub) (hD₁.union hD₂))

private lemma isMatroidRankOn_cyclicFlatRankFun (hS : S.Finite)
    (hZ : IsCyclicFlatSystem S Z r) : IsMatroidRankOn S (cyclicFlatRankFun Z r) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨Z₀, hZ₀, _, hr0⟩ := hZ.exists_bot
    exact Nat.eq_zero_of_le_zero <|
      (cyclicFlatRankFun_le r hZ₀ ∅).trans_eq (by rw [hr0, empty_sdiff, ncard_empty])
  · intro X hXS e _
    have hXfin : X.Finite := hS.subset hXS
    constructor
    · obtain ⟨W, hW, hWeq⟩ := exists_cyclicFlatRankFun_eq r hZ.nonempty (insert e X)
      have hle := cyclicFlatRankFun_le r hW X
      have hcard : (X \ W).ncard ≤ (insert e X \ W).ncard :=
        ncard_le_ncard (sdiff_subset_sdiff_left (subset_insert e X)) (hXfin.insert e).sdiff
      omega
    · obtain ⟨W, hW, hWeq⟩ := exists_cyclicFlatRankFun_eq r hZ.nonempty X
      have hle := cyclicFlatRankFun_le r hW (insert e X)
      have hsdiff_sub : insert e X \ W ⊆ insert e (X \ W) := fun _ hz ↦
        hz.1.elim (fun h ↦ mem_insert_iff.mpr (Or.inl h))
          (fun hzX ↦ mem_insert_of_mem e ⟨hzX, hz.2⟩)
      have hcard := (ncard_le_ncard hsdiff_sub (hXfin.sdiff.insert e)).trans
        (ncard_insert_le e (X \ W))
      omega
  · intro X hXS Y hYS
    obtain ⟨W₁, hW₁, hW₁eq⟩ := exists_cyclicFlatRankFun_eq r hZ.nonempty X
    obtain ⟨W₂, hW₂, hW₂eq⟩ := exists_cyclicFlatRankFun_eq r hZ.nonempty Y
    obtain ⟨U, hU, hU_lub⟩ := hZ.exists_join hW₁ hW₂
    obtain ⟨L, hL, hL_glb⟩ := hZ.exists_meet hW₁ hW₂
    have hsub := hZ.submod hW₁ hW₂ hU hL hU_lub hL_glb
    have hle_inter := cyclicFlatRankFun_le r hL (X ∩ Y)
    have hle_union := cyclicFlatRankFun_le r hU (X ∪ Y)
    have hXfin : X.Finite := hS.subset hXS
    have hYfin : Y.Finite := hS.subset hYS
    have hW₁fin : W₁.Finite := hS.subset (hZ.subset_ground hW₁)
    have hLsub : L ⊆ W₁ ∩ W₂ := subset_inter hL_glb.1 hL_glb.2.1
    have hsplit_eq : ((X ∩ Y) \ L) \ (W₁ ∩ W₂) = (X ∩ Y) \ (W₁ ∩ W₂) := by
      ext z
      simp only [mem_sdiff, mem_inter_iff]
      exact ⟨fun ⟨⟨hz, _⟩, hW⟩ ↦ ⟨hz, hW⟩,
        fun ⟨hz, hW⟩ ↦ ⟨⟨hz, fun hzL ↦ hW (hLsub hzL)⟩, hW⟩⟩
    have hsplit : ((X ∩ Y) \ L).ncard ≤
        ((W₁ ∩ W₂) \ L).ncard + ((X ∩ Y) \ (W₁ ∩ W₂)).ncard := by
      rw [← ncard_inter_add_ncard_sdiff_eq_ncard ((X ∩ Y) \ L) (W₁ ∩ W₂)
          (hXfin.inter_of_left Y).sdiff, hsplit_eq]
      exact add_le_add
        (ncard_le_ncard (show ((X ∩ Y) \ L) ∩ (W₁ ∩ W₂) ⊆ (W₁ ∩ W₂) \ L from
          fun _ hz ↦ ⟨hz.2, hz.1.2⟩) (hW₁fin.inter_of_left W₂).sdiff) le_rfl
    have hUcard : ((X ∪ Y) \ U).ncard ≤ ((X ∪ Y) \ (W₁ ∪ W₂)).ncard :=
      ncard_le_ncard (sdiff_subset_sdiff_right (union_subset hU_lub.1 hU_lub.2.1))
        (hXfin.union hYfin).sdiff
    have hmain := ncard_sdiff_inter_add_union_le (W₁ := W₁) (W₂ := W₂) hXfin hYfin
    omega

private lemma r_le_and_lt_of_ne (hS : S.Finite) (hZ : IsCyclicFlatSystem S Z r)
    {F W : Set α} (hF : F ∈ Z) (hW : W ∈ Z) :
    r F ≤ r W + (F \ W).ncard ∧ (W ≠ F → r F < r W + (F \ W).ncard) := by
  obtain ⟨U, hU, hU_lub⟩ := hZ.exists_join hF hW
  obtain ⟨L, hL, hL_glb⟩ := hZ.exists_meet hF hW
  have hsub := hZ.submod hF hW hU hL hU_lub hL_glb
  have h1 : r F ≤ r U := hZ.r_le_of_subset hF hU hU_lub.1
  have h2 : r F ≤ r L + (F \ L).ncard := hZ.r_le_add_ncard_sdiff_of_subset hL hF hL_glb.1
  have hFfin : F.Finite := hS.subset (hZ.subset_ground hF)
  have hcard : (F \ W).ncard + ((F ∩ W) \ L).ncard = (F \ L).ncard := by
    rw [show F \ W = F \ (F ∩ W) by tauto_set]
    exact ncard_sdiff_add_ncard_sdiff_eq (subset_inter hL_glb.1 hL_glb.2.1) inter_subset_left hFfin
  refine ⟨by omega, fun hne ↦ ?_⟩
  by_cases hWF : W ⊆ F
  · have hFW : ¬ F ⊆ W := fun h ↦ hne (Subset.antisymm hWF h)
    have hLF : L ⊂ F := ssubset_of_subset_of_ne hL_glb.1 fun hEq ↦ hFW (hEq ▸ hL_glb.2.1)
    have h2' := hZ.r_lt_add_ncard_sdiff_of_ssubset hL hF hLF
    omega
  · have hFU : F ⊂ U := ssubset_of_subset_of_ne hU_lub.1 fun hEq ↦ hWF (hEq ▸ hU_lub.2.1)
    have h1' := hZ.r_lt_of_ssubset hF hU hFU
    omega

/-- Construct the finite matroid on `S` determined by a cyclic-flat system `(S, Z, r)` via the
Bonin–de Mier submodular rank function `X ↦ min_{W ∈ Z} (r W + |X \ W|)`. -/
noncomputable def ofCyclicFlats {S : Set α} (hS : S.Finite) {Z : Set (Set α)} {r : Set α → ℕ}
    (hZ : IsCyclicFlatSystem S Z r) : Matroid α :=
  ofSubmodularRank hS (fun X ↦ sInf ((fun W ↦ r W + (X \ W).ncard) '' Z))
    (by exact isMatroidRankOn_cyclicFlatRankFun hS hZ)

/-- The ground set of `ofCyclicFlats hS hZ` is `S`. -/
@[simp, grind =]
theorem ofCyclicFlats_ground {S : Set α} (hS : S.Finite) {Z : Set (Set α)} {r : Set α → ℕ}
    (hZ : IsCyclicFlatSystem S Z r) : (ofCyclicFlats hS hZ).E = S :=
  ofSubmodularRank_ground hS _ _

/-- The matroid constructed from a cyclic-flat system on a finite ground set `S` is finite. -/
instance instFiniteOfCyclicFlats {S : Set α} (hS : S.Finite) {Z : Set (Set α)} {r : Set α → ℕ}
    (hZ : IsCyclicFlatSystem S Z r) : (ofCyclicFlats hS hZ).Finite :=
  instFiniteOfSubmodularRank hS _ _

private lemma ofCyclicFlats_rk_eq {S : Set α} (hS : S.Finite) {Z : Set (Set α)} {r : Set α → ℕ}
    (hZ : IsCyclicFlatSystem S Z r) {X : Set α} (hX : X ⊆ S) :
    (ofCyclicFlats hS hZ).rk X = cyclicFlatRankFun Z r X :=
  ofSubmodularRank_rk_eq hX

/-- The subset rank of `ofCyclicFlats hS hZ` agrees with `r` on every member `F ∈ Z`. -/
@[simp]
theorem ofCyclicFlats_rk_of_mem {S : Set α} {hS : S.Finite} {Z : Set (Set α)} {r : Set α → ℕ}
    {hZ : IsCyclicFlatSystem S Z r} {F : Set α} (hF : F ∈ Z) :
    (ofCyclicFlats hS hZ).rk F = r F := by
  rw [ofCyclicFlats_rk_eq hS hZ (hZ.subset_ground hF)]
  obtain ⟨W, hW, hWeq⟩ := exists_cyclicFlatRankFun_eq r hZ.nonempty F
  have hle : cyclicFlatRankFun Z r F ≤ r F :=
    (cyclicFlatRankFun_le r hF F).trans_eq (by rw [sdiff_self, ncard_empty, add_zero])
  have hge := (r_le_and_lt_of_ne hS hZ hF hW).1
  omega

/-- The cyclic flats of `ofCyclicFlats hS hZ` are precisely the members of `Z`. -/
@[simp, grind =]
theorem ofCyclicFlats_isCyclicFlat_iff {S : Set α} {hS : S.Finite} {Z : Set (Set α)}
    {r : Set α → ℕ} {hZ : IsCyclicFlatSystem S Z r} {F : Set α} :
    (ofCyclicFlats hS hZ).IsCyclicFlat F ↔ F ∈ Z := by
  set M := ofCyclicFlats hS hZ
  have hME : M.E = S := ofCyclicFlats_ground hS hZ
  constructor
  · intro hF
    have hFS : F ⊆ S := hME ▸ hF.subset_ground
    have hFfin : F.Finite := hS.subset hFS
    obtain ⟨W, hW, hWeq⟩ := exists_cyclicFlatRankFun_eq r hZ.nonempty F
    have hFW : F ⊆ W := by
      intro e heF
      by_contra heW
      have hrk_sdiff : M.rk (F \ {e}) = M.rk F :=
        (isCyclic_iff_forall_rk_sdiff_singleton hF.subset_ground).mp hF.isCyclic e heF
      have hrkF : M.rk F = r W + (F \ W).ncard := by
        rw [ofCyclicFlats_rk_eq hS hZ hFS, hWeq]
      have hle : M.rk (F \ {e}) ≤ r W + ((F \ {e}) \ W).ncard := by
        rw [ofCyclicFlats_rk_eq hS hZ (sdiff_subset.trans hFS)]
        exact cyclicFlatRankFun_le r hW (F \ {e})
      have hlt : ((F \ {e}) \ W).ncard < (F \ W).ncard := by
        rw [sdiff_right_comm]
        exact ncard_sdiff_singleton_lt_of_mem ⟨heF, heW⟩ hFfin.sdiff
      omega
    have hrk_eq : M.rk F = M.rk W := by
      rw [ofCyclicFlats_rk_of_mem hW, ofCyclicFlats_rk_eq hS hZ hFS, hWeq,
        sdiff_eq_empty.mpr hFW, ncard_empty, add_zero]
    have hEq : F = W := by
      by_contra hne
      have hlt := isFlat_rk_lt_of_ssubset hF.isFlat (hME.symm ▸ hZ.subset_ground hW)
        (ssubset_of_subset_of_ne hFW hne)
      omega
    exact hEq ▸ hW
  · intro hF
    have hFS : F ⊆ S := hZ.subset_ground hF
    have hFfin : F.Finite := hS.subset hFS
    have hFlat : M.IsFlat F := by
      rw [isFlat_iff_closure_eq]
      refine Subset.antisymm (fun e hecl ↦ ?_) (M.subset_closure F (hME.symm ▸ hFS))
      by_contra heF
      have heS : e ∈ S := hME ▸ M.mem_ground_of_mem_closure hecl
      have hrk_eq : M.rk (insert e F) = M.rk F :=
        (mem_closure_iff_rk_insert_eq (M.isRkFinite_set F) (hME.symm ▸ heS)).mp hecl
      rw [ofCyclicFlats_rk_of_mem hF, ofCyclicFlats_rk_eq hS hZ (insert_subset heS hFS)] at hrk_eq
      obtain ⟨W, hW, hWeq⟩ := exists_cyclicFlatRankFun_eq r hZ.nonempty (insert e F)
      by_cases hWF : W = F
      · rw [hWF, show insert e F \ F = {e} by ext z; simp [heF], ncard_singleton] at hWeq
        omega
      · have hlt := (r_le_and_lt_of_ne hS hZ hF hW).2 hWF
        have hle : (F \ W).ncard ≤ (insert e F \ W).ncard :=
          ncard_le_ncard (sdiff_subset_sdiff_left (subset_insert e F)) (hFfin.insert e).sdiff
        omega
    have hCyc : M.IsCyclic F := by
      rw [isCyclic_iff_forall_rk_sdiff_singleton (hME.symm ▸ hFS)]
      intro e heF
      have hle1 : M.rk (F \ {e}) ≤ M.rk F := M.rk_mono sdiff_subset
      rw [ofCyclicFlats_rk_of_mem hF] at hle1 ⊢
      rw [ofCyclicFlats_rk_eq hS hZ (sdiff_subset.trans hFS)] at hle1 ⊢
      obtain ⟨W, hW, hWeq⟩ := exists_cyclicFlatRankFun_eq r hZ.nonempty (F \ {e})
      by_cases hWF : W = F
      · rw [hWF] at hWeq
        have hsdiff : (F \ {e}) \ F = ∅ := by tauto_set
        rw [hsdiff, ncard_empty, add_zero] at hWeq
        omega
      · have hlt := (r_le_and_lt_of_ne hS hZ hF hW).2 hWF
        have hsub : F \ W ⊆ insert e ((F \ {e}) \ W) := fun z hz ↦
          (eq_or_ne z e).elim (fun h ↦ mem_insert_iff.mpr (Or.inl h))
            (fun hne ↦ mem_insert_of_mem e ⟨⟨hz.1, hne⟩, hz.2⟩)
        have hcard : (F \ W).ncard ≤ ((F \ {e}) \ W).ncard + 1 :=
          (ncard_le_ncard hsub (hFfin.sdiff.sdiff.insert e)).trans
            (ncard_insert_le e ((F \ {e}) \ W))
        omega
    exact ⟨hFlat, hCyc⟩

/-- Independence characterization of `ofCyclicFlats hS hZ`: `I` is independent if and only if
`I ⊆ S` and `(I ∩ F).ncard ≤ r F` for every `F ∈ Z`. -/
@[simp]
theorem ofCyclicFlats_indep_iff {S : Set α} {hS : S.Finite} {Z : Set (Set α)} {r : Set α → ℕ}
    {hZ : IsCyclicFlatSystem S Z r} {I : Set α} :
    (ofCyclicFlats hS hZ).Indep I ↔ I ⊆ S ∧ ∀ F ∈ Z, (I ∩ F).ncard ≤ r F := by
  rw [indep_iff_forall_isCyclicFlat, ofCyclicFlats_ground]
  refine and_congr_right fun _ ↦ forall_congr' fun F ↦ ?_
  rw [ofCyclicFlats_isCyclicFlat_iff]
  exact imp_congr_right fun hF ↦ by rw [ofCyclicFlats_rk_of_mem hF]

/-- **Cyclic-flat axiomatization of finite matroids** (Sims / Bonin–de Mier): on a finite ground
set `S`, a collection `Z` of subsets and a function `r : Set α → ℕ` arise as the cyclic flats and
their ranks of a matroid on `S` if and only if `IsCyclicFlatSystem S Z r`. -/
theorem exists_matroid_cyclicFlats_iff {S : Set α} (hS : S.Finite)
    (Z : Set (Set α)) (r : Set α → ℕ) :
    (∃ M : Matroid α, M.E = S ∧ {F | M.IsCyclicFlat F} = Z ∧ ∀ F ∈ Z, M.rk F = r F) ↔
      IsCyclicFlatSystem S Z r := by
  constructor
  · rintro ⟨M, hE, hZF, hr⟩
    have : M.Finite := ⟨hE.symm ▸ hS⟩
    have hsys := isCyclicFlatSystem_cyclicFlats M
    rw [hE, hZF] at hsys
    exact hsys.congr_r hr
  · intro hZ
    exact ⟨ofCyclicFlats hS hZ, ofCyclicFlats_ground hS hZ,
      Set.ext fun _ ↦ ofCyclicFlats_isCyclicFlat_iff, fun _ hF ↦ ofCyclicFlats_rk_of_mem hF⟩

/-- Uniqueness of a finite matroid determined by its ground set, cyclic flats, and their ranks. -/
theorem eq_of_cyclicFlats_eq {M₁ M₂ : Matroid α} [M₁.Finite] [M₂.Finite]
    (hE : M₁.E = M₂.E) (hZ : ∀ Z, M₁.IsCyclicFlat Z ↔ M₂.IsCyclicFlat Z)
    (hr : ∀ Z, M₁.IsCyclicFlat Z → M₁.rk Z = M₂.rk Z) : M₁ = M₂ := by
  refine ext_indep hE fun I _ ↦ ?_
  rw [indep_iff_forall_isCyclicFlat, indep_iff_forall_isCyclicFlat, hE]
  refine and_congr_right fun _ ↦ forall_congr' fun Z ↦ ?_
  exact ⟨fun h hZ₂ ↦ hr Z ((hZ Z).mpr hZ₂) ▸ h ((hZ Z).mpr hZ₂),
    fun h hZ₁ ↦ hr Z hZ₁ ▸ h ((hZ Z).mp hZ₁)⟩

end Backward

end CyclicFlatSystem

/-! ### 3. Structural Cyclic-Flat, Separator, and Minor Lemmas -/

section StructuralLemmas

variable {α : Type*} {M : Matroid α}

private lemma isSeparator_isFlat_of_loopless [M.Loopless] {X : Set α} (hX : M.IsSeparator X) :
    M.IsFlat X := by
  rw [isFlat_iff_closure_eq]
  refine Subset.antisymm (fun e hecl ↦ ?_) (M.subset_closure X hX.subset_ground)
  by_contra heX
  obtain ⟨C, hCss, hC, heC⟩ := exists_isCircuit_of_mem_closure hecl heX
  rcases hX.subset_or_disjoint_of_isCircuit hC with hCX | hdisj
  · exact heX (hCX heC)
  · have hCeq : C = {e} := Subset.antisymm (fun x hxC ↦
        (hCss hxC).elim id fun hxX ↦ False.elim (hdisj.notMem_of_mem_left hxC hxX))
      (singleton_subset_iff.mpr heC)
    exact M.not_isLoop e (singleton_isCircuit.mp (hCeq ▸ hC))

/-- In a loopless and coloopless matroid, every separator is a cyclic flat. -/
lemma isSeparator_isCyclicFlat_of_loopless_coloopless (M : Matroid α) [M.Loopless] [M✶.Loopless]
    {X : Set α} (hX : M.IsSeparator X) : M.IsCyclicFlat X :=
  ⟨isSeparator_isFlat_of_loopless hX,
    isCyclic_iff_compl_isFlat_dual.mpr
      ⟨hX.subset_ground, isSeparator_isFlat_of_loopless hX.compl.dual⟩⟩

/-- In a finite-rank loopless and coloopless matroid, every nonempty proper separator is a proper
cyclic flat. -/
lemma isSeparator_isProperCyclicFlat_of_loopless_coloopless (M : Matroid α) [RankFinite M]
    [M.Loopless] [M✶.Loopless] {X : Set α} (hX : M.IsSeparator X) (hne : X.Nonempty)
    (hneE : X ≠ M.E) : IsProperCyclicFlat M X :=
  isProperCyclicFlat_iff_ne_empty_ne_ground.mpr
    ⟨isSeparator_isCyclicFlat_of_loopless_coloopless M hX, hne.ne_empty, hneE⟩

/-- A finite loopless matroid with no proper cyclic flats is uniform on its ground set. -/
theorem eq_unifOn_of_no_isProperCyclicFlat [M.Finite] [M.Loopless]
    (h : ∀ Z, ¬ IsProperCyclicFlat M Z) : M = unifOn M.E M.rank := by
  refine ext_indep (by simp) fun I (hIE : I ⊆ M.E) ↦ ?_
  have hIfin : I.Finite := M.set_finite I hIE
  rw [unifOn_indep_iff, and_iff_right hIE, ← hIfin.cast_ncard_eq, Nat.cast_le]
  refine ⟨fun hI ↦ ?_, fun hle ↦ ?_⟩
  · rw [← hI.rk_eq_ncard]
    exact M.rk_le_rank I
  · rw [indep_iff_forall_isCyclicFlat]
    refine ⟨hIE, fun Z hZ ↦ ?_⟩
    have hnot := h Z
    rw [isProperCyclicFlat_iff_ne_empty_ne_ground] at hnot
    by_cases hZ0 : Z = ∅
    · subst hZ0; simp
    · have hZE : Z = M.E := by_contra fun hne ↦ hnot ⟨hZ, hZ0, hne⟩
      subst hZE
      rw [inter_eq_self_of_subset_left hIE, rk_ground]
      exact hle

/-- If `X` is cyclic in `M` and `x ∈ X`, then `x` is a loop in `M ／ (X \ {x})`. -/
lemma isCyclic_isLoop_contract_sdiff_singleton {X : Set α} {x : α} (hX : M.IsCyclic X)
    (hx : x ∈ X) : (M ／ (X \ {x})).IsLoop x := by
  obtain ⟨C, hC, hCX, hxC⟩ := mem_cyclicCore_iff.mp (hX.cyclicCore_eq.symm ▸ hx)
  rw [contract_isLoop_iff_mem_closure]
  exact ⟨M.closure_mono (sdiff_subset_sdiff_left hCX) (hC.mem_closure_sdiff_singleton_of_mem hxC),
    fun h ↦ h.2 rfl⟩

/-- If `Y` is a flat of `M` and `z ∈ M.E \ Y`, then `z` is a coloop in `M ↾ insert z Y`. -/
lemma isFlat_isColoop_restrict_insert {Y : Set α} {z : α} (hY : M.IsFlat Y)
    (hz : z ∈ M.E \ Y) : (M ↾ insert z Y).IsColoop z := by
  rw [isColoop_iff_forall_notMem_isCircuit (mem_insert z Y)]
  intro C hC hzC
  obtain ⟨hCM, hCsub⟩ := (restrict_isCircuit_iff (insert_subset hz.1 hY.subset_ground)).mp hC
  have hzcl : z ∈ M.closure (C \ {z}) := hCM.mem_closure_sdiff_singleton_of_mem hzC
  exact hz.2 (hY.closure ▸ M.closure_mono (sdiff_singleton_subset_iff.mpr hCsub) hzcl)

/-- If `X` is a flat, `Y` is cyclic, and `X ⊂ Y`, then `(M ↾ Y) ／ X` is loopless, coloopless, and
nonempty. -/
theorem restrict_contract_loopless_coloopless_of_ssubset {X Y : Set α}
    (hX : M.IsFlat X) (hY : M.IsCyclic Y) (hXY : X ⊂ Y) :
    ((M ↾ Y) ／ X).Loopless ∧ ((M ↾ Y) ／ X)✶.Loopless ∧ ((M ↾ Y) ／ X).Nonempty := by
  refine ⟨?_, ?_, ?_⟩
  · rw [loopless_iff_forall_not_isLoop]
    intro e _ hloop
    obtain ⟨hecl, heX⟩ := contract_isLoop_iff_mem_closure.mp hloop
    rw [M.restrict_closure_eq hXY.subset hY.subset_ground, hX.closure] at hecl
    exact heX hecl.1
  · have hrest : M ↾ Y = M ＼ (M.E \ Y) := by
      rw [delete_eq_restrict, sdiff_sdiff_cancel_left hY.subset_ground]
    rw [hrest, dual_delete_contract, loopless_iff_forall_not_isLoop]
    intro e _ hloop
    obtain ⟨hloop', _⟩ := delete_isLoop_iff.mp hloop
    obtain ⟨hecl, heCompl⟩ := contract_isLoop_iff_mem_closure.mp hloop'
    rw [(isCyclic_iff_compl_isFlat_dual.mp hY).2.closure] at hecl
    exact heCompl hecl
  · exact ⟨by rw [contract_ground, restrict_ground_eq]; exact exists_of_ssubset hXY⟩

end StructuralLemmas

end Papers.arxiv_2202_04371
