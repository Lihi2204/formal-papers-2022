module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Alberto Ravagnani, "Rook
   Theory of the Etzion-Silberstein Conjecture", arXiv:2209.05114,
   https://arxiv.org/abs/2209.05114, DOI: https://doi.org/10.5802/alco.337. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SingletonBound
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Papers.arxiv_2209_05114.DiagonalConstruction

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount

/-!
# Enumeration Bound for MDS-Constructed Ferrers Rank-Metric Spaces

This module formalizes the set $\mathrm{MC}(\mathcal{F}, d)$ of Ferrers rank-metric matrix spaces
constructed from diagonal linear MDS codes, its optimality and field-isomorphism invariance, and
its Gaussian binomial product upper bound from Gruica and Ravagnani's study on the rook theory of
the Etzion–Silberstein conjecture. All results are proved under standard Lean axioms:

1. **MDS-constructed matrix subspaces (`mdsConstructedSpaces`)**:
   - The family `mdsConstructedSpaces F B d` of matrix subspaces `diagCodeSpace F B d C` obtained
     from tuples `C` of linear MDS codes of minimum Hamming distance `d` on the active diagonals
     `activeDiags B d`.
   - Membership in `[B, d]`-spaces (`isFerrersRankSpace_of_mem_mdsConstructedSpaces`), dimension
     `∑ i ∈ Finset.Icc 1 m, (diagCard B i - (d - 1))` (`finrank_of_mem_mdsConstructedSpaces`),
     Etzion–Silberstein optimality when `(B, d)` is MDS-constructible (`n ≤ m`, `2 ≤ d`), and
     nonemptiness over finite fields satisfying `diagCard B i ≤ |F| + 1`.
2. **Field-isomorphism invariance and Gaussian binomial bound (`mdsConstructedSpacesEquiv`,
   `natCard_mdsConstructedSpaces_le`)**:
   - Canonical bijection `mdsConstructedSpaces F₁ B d ≃ mdsConstructedSpaces F₂ B d` along any
     field isomorphism `F₁ ≃+* F₂`.
   - Gaussian binomial product upper bound
     `Nat.card (mdsConstructedSpaces F B d) ≤ ∏ i ∈ activeDiags B d,
       qBinom (Fintype.card F) (diagCard B i) (diagCard B i - (d - 1))`, together with concrete
     intended-domain evaluation on `staircaseThreeBoard` over `ZMod 2`.

## Main declarations

- `Papers.«arxiv-2209.05114».mdsConstructedSpaces`,
  `Papers.«arxiv-2209.05114».mdsConstructedSpaces_def`,
  `Papers.«arxiv-2209.05114».mem_mdsConstructedSpaces`,
  `Papers.«arxiv-2209.05114».isFerrersRankSpace_of_mem_mdsConstructedSpaces`,
  `Papers.«arxiv-2209.05114».finrank_of_mem_mdsConstructedSpaces`,
  `Papers.«arxiv-2209.05114».isOptimalFerrersRankSpace_of_mem_mdsConstructedSpaces_of_orig`,
  `Papers.«arxiv-2209.05114».isOptimalFerrersRankSpace_of_mem_mdsConstructedSpaces`,
  `Papers.«arxiv-2209.05114».exists_mem_mdsConstructedSpaces`.
- `Papers.«arxiv-2209.05114».mapMatrixSubmodule_mem_mdsConstructedSpaces`,
  `Papers.«arxiv-2209.05114».mdsConstructedSpacesEquiv`,
  `Papers.«arxiv-2209.05114».natCard_mdsConstructedSpaces_congr_ringEquiv`,
  `Papers.«arxiv-2209.05114».natCard_mdsConstructedSpaces_le`.
- `Papers.«arxiv-2209.05114».nonempty_mdsConstructedSpaces_zmod_two_staircaseThreeBoard_two`,
  `Papers.«arxiv-2209.05114».natCard_mdsConstructedSpaces_zmod_two_staircaseThreeBoard_two_le`.

## Source correspondence

Corresponds to `main.tex` (`\label{sec:4}`):

- `\label{not:mdsconstr}` (`main.tex:1391–1395`): `mdsConstructedSpaces`,
  `isOptimalFerrersRankSpace_of_mem_mdsConstructedSpaces`, `mdsConstructedSpacesEquiv`,
  `natCard_mdsConstructedSpaces_congr_ringEquiv`.
- `\label{thm:lbmdscon}` (`main.tex:1399–1408`): `natCard_mdsConstructedSpaces_le`.
-/

public section

namespace Papers.arxiv_2209_05114

open Combinatorics RankMetric

/-! ### The set $\mathrm{MC}(\mathcal{F}, d)$ of MDS-constructed spaces and its bound -/

section MDSConstructedSpaces

/-- The set `MC(B, d)` of matrix subspaces `W ≤ M_{n × m}(F)` constructed via
`diagCodeSpace F B d C` from families `C` of linear MDS codes of minimum Hamming distance `d` on
the active diagonals `activeDiags B d`. -/
def mdsConstructedSpaces (F : Type*) [Field F] [DecidableEq F] {n m : ℕ}
    (B : FerrersBoard n m) (d : ℕ) :
    Set (Submodule F (Matrix (Fin n) (Fin m) F)) :=
  {W | ∃ C : ∀ i : activeDiags B d, TauCeti.LinearCode F (diagCells B i.1),
    (∀ i, TauCeti.IsMDS (C i) ∧ (C i : Set (diagCells B i.1 → F)).hammingMinDist = d) ∧
      W = diagCodeSpace F B d C}

/-- Definitional unfolding of `mdsConstructedSpaces`. -/
theorem mdsConstructedSpaces_def (F : Type*) [Field F] [DecidableEq F] {n m : ℕ}
    (B : FerrersBoard n m) (d : ℕ) :
    mdsConstructedSpaces F B d =
      {W | ∃ C : ∀ i : activeDiags B d, TauCeti.LinearCode F (diagCells B i.1),
        (∀ i, TauCeti.IsMDS (C i) ∧ (C i : Set (diagCells B i.1 → F)).hammingMinDist = d) ∧
          W = diagCodeSpace F B d C} := by rfl

variable {n m : ℕ}

@[simp, grind =]
theorem mem_mdsConstructedSpaces {F : Type*} [Field F] [DecidableEq F]
    {B : FerrersBoard n m} {d : ℕ}
    {W : Submodule F (Matrix (Fin n) (Fin m) F)} :
    W ∈ mdsConstructedSpaces F B d ↔
      ∃ C : ∀ i : activeDiags B d, TauCeti.LinearCode F (diagCells B i.1),
        (∀ i, TauCeti.IsMDS (C i) ∧ (C i : Set (diagCells B i.1 → F)).hammingMinDist = d) ∧
          W = diagCodeSpace F B d C := by
  simp [mdsConstructedSpaces_def]

/-- Every subspace `W ∈ mdsConstructedSpaces F B d` is a `[B, d]`-space over `F`. -/
theorem isFerrersRankSpace_of_mem_mdsConstructedSpaces {F : Type*} [Field F] [DecidableEq F]
    {B : FerrersBoard n m} {d : ℕ}
    {W : Submodule F (Matrix (Fin n) (Fin m) F)} (hW : W ∈ mdsConstructedSpaces F B d) :
    IsFerrersRankSpace F B d W := by
  obtain ⟨C, hC, rfl⟩ := mem_mdsConstructedSpaces.mp hW
  refine isFerrersRankSpace_diagCodeSpace B d C fun i v hv hv0 ↦ ?_
  exact (hC i).2.symm.trans_le (Set.hammingMinDist_le_hammingNorm (C i).zero_mem hv hv0)

private theorem finrank_eq_diagCard_sub_of_isMDS {F : Type*} [Field F] [DecidableEq F]
    {B : FerrersBoard n m} {d : ℕ} (hd1 : 1 ≤ d) (i : activeDiags B d)
    {U : TauCeti.LinearCode F (diagCells B i.1)} (hmds : TauCeti.IsMDS U)
    (hdist : (U : Set (diagCells B i.1 → F)).hammingMinDist = d) :
    Module.finrank F U = diagCard B i.1 - (d - 1) := by
  have hd_le : d ≤ diagCard B i.1 := (mem_activeDiags.mp i.2).2
  have hsum := hmds.finrank_add_hammingMinDist
  rw [hdist, Fintype.card_coe, ← diagCard_def] at hsum
  omega

/-- For `1 ≤ d`, every subspace `W ∈ mdsConstructedSpaces F B d` has `F`-dimension
`∑ i ∈ Finset.Icc 1 m, (diagCard B i - (d - 1))`. -/
theorem finrank_of_mem_mdsConstructedSpaces {F : Type*} [Field F] [DecidableEq F]
    {B : FerrersBoard n m} {d : ℕ} (hd1 : 1 ≤ d)
    {W : Submodule F (Matrix (Fin n) (Fin m) F)} (hW : W ∈ mdsConstructedSpaces F B d) :
    Module.finrank F W = ∑ i ∈ Finset.Icc 1 m, (diagCard B i - (d - 1)) := by
  obtain ⟨C, hC, rfl⟩ := mem_mdsConstructedSpaces.mp hW
  rw [finrank_diagCodeSpace,
    Finset.sum_congr rfl fun i _ ↦ finrank_eq_diagCard_sub_of_isMDS hd1 i (hC i).1 (hC i).2,
    sum_coe_activeDiags_diagCard_sub B d]

/-- When `IsMDSConstructibleOrig B d` holds, every `W ∈ mdsConstructedSpaces F B d` is an optimal
`[B, d]`-space over `F`. -/
theorem isOptimalFerrersRankSpace_of_mem_mdsConstructedSpaces_of_orig {F : Type*} [Field F]
    [DecidableEq F] {B : FerrersBoard n m} {d : ℕ}
    (horig : IsMDSConstructibleOrig B d)
    {W : Submodule F (Matrix (Fin n) (Fin m) F)} (hW : W ∈ mdsConstructedSpaces F B d) :
    IsOptimalFerrersRankSpace F B d W := by
  rcases isMDSConstructibleOrig_iff.mp horig with ⟨_, hd1, _, hbound⟩
  exact ⟨isFerrersRankSpace_of_mem_mdsConstructedSpaces hW,
    (finrank_of_mem_mdsConstructedSpaces hd1 hW).trans hbound.symm⟩

/-- When `n ≤ m`, `2 ≤ d`, and `IsMDSConstructible B d` holds, every
`W ∈ mdsConstructedSpaces F B d` is an optimal `[B, d]`-space over `F`. -/
theorem isOptimalFerrersRankSpace_of_mem_mdsConstructedSpaces {F : Type*} [Field F]
    [DecidableEq F] {B : FerrersBoard n m} {d : ℕ} (hmn : n ≤ m) (hd2 : 2 ≤ d)
    (hmds : IsMDSConstructible B d)
    {W : Submodule F (Matrix (Fin n) (Fin m) F)} (hW : W ∈ mdsConstructedSpaces F B d) :
    IsOptimalFerrersRankSpace F B d W := by
  rcases isMDSConstructible_iff.mp hmds with ⟨_, hdmin, _⟩
  have hdn : d ≤ n := hdmin.trans (min_le_left n m)
  exact isOptimalFerrersRankSpace_of_mem_mdsConstructedSpaces_of_orig
    ((isMDSConstructibleOrig_iff_isMDSConstructible B hmn hd2 hdn).mpr hmds) hW

/-- Over a finite field `F`, `mdsConstructedSpaces F B d` is nonempty whenever `1 ≤ d` and
`diagCard B i ≤ Fintype.card F + 1` for all `1 ≤ i ≤ m`. -/
theorem exists_mem_mdsConstructedSpaces {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (B : FerrersBoard n m) {d : ℕ} (hd1 : 1 ≤ d)
    (hq : ∀ i ∈ Finset.Icc 1 m, diagCard B i ≤ Fintype.card F + 1) :
    (mdsConstructedSpaces F B d).Nonempty := by
  have hex : ∀ i : activeDiags B d,
      ∃ U : TauCeti.LinearCode F (diagCells B i.1),
        TauCeti.IsMDS U ∧ (U : Set (diagCells B i.1 → F)).hammingMinDist = d := by
    intro i
    have hi_mem := mem_activeDiags.mp i.2
    have hd_le : d ≤ diagCard B i.1 := hi_mem.2
    have hcard_eq : Fintype.card (diagCells B i.1) = diagCard B i.1 := by
      rw [Fintype.card_coe, diagCard_def]
    have hk1 : 1 ≤ diagCard B i.1 - (d - 1) := by omega
    have hk_le : diagCard B i.1 - (d - 1) ≤ Fintype.card (diagCells B i.1) := by
      rw [hcard_eq]; omega
    have hn_le : Fintype.card (diagCells B i.1) ≤ Fintype.card F + 1 := by
      rw [hcard_eq]
      exact hq i.1 (Finset.mem_Icc.mpr hi_mem.1)
    obtain ⟨U, _, hdist, hmds⟩ := exists_isMDS_of_card_le_add_one hk1 hk_le hn_le
    refine ⟨U, hmds, ?_⟩
    rw [hdist, hcard_eq]
    omega
  choose C hC using hex
  exact ⟨diagCodeSpace F B d C, mem_mdsConstructedSpaces.mpr ⟨C, hC, rfl⟩⟩

private def mapWordSubmodule {R₁ R₂ ι : Type*} [Semiring R₁] [Semiring R₂] (e : R₁ ≃+* R₂)
    (U : Submodule R₁ (ι → R₁)) : Submodule R₂ (ι → R₂) where
  carrier := {y | (e.symm ∘ y) ∈ U}
  zero_mem' := by
    have h0 : e.symm ∘ (0 : ι → R₂) = 0 := funext fun _ ↦ map_zero e.symm
    simpa only [Set.mem_ofPred_eq, h0] using U.zero_mem
  add_mem' {y₁ y₂} hy₁ hy₂ := by
    have h : e.symm ∘ (y₁ + y₂) = (e.symm ∘ y₁) + (e.symm ∘ y₂) :=
      funext fun _ ↦ map_add e.symm _ _
    simpa only [Set.mem_ofPred_eq, h] using U.add_mem hy₁ hy₂
  smul_mem' r y hy := by
    have h : e.symm ∘ (r • y) = e.symm r • (e.symm ∘ y) :=
      funext fun _ ↦ map_mul e.symm _ _
    simpa only [Set.mem_ofPred_eq, h] using U.smul_mem (e.symm r) hy

private theorem mem_mapWordSubmodule {R₁ R₂ ι : Type*} [Semiring R₁] [Semiring R₂] (e : R₁ ≃+* R₂)
    {U : Submodule R₁ (ι → R₁)} {y : ι → R₂} :
    y ∈ mapWordSubmodule e U ↔ (e.symm ∘ y) ∈ U := Iff.rfl

private theorem finrank_mapWordSubmodule {R₁ R₂ ι : Type*} [Semiring R₁] [Semiring R₂]
    (e : R₁ ≃+* R₂) (U : Submodule R₁ (ι → R₁)) :
    Module.finrank R₂ (mapWordSubmodule e U) = Module.finrank R₁ U := by
  let ψ : U ≃+ mapWordSubmodule e U :=
    { toFun := fun x ↦ ⟨e ∘ x.1, by
        have h : e.symm ∘ (e ∘ x.1) = x.1 := funext fun j ↦ e.symm_apply_apply (x.1 j)
        simpa only [mem_mapWordSubmodule, h] using x.2⟩
      invFun := fun y ↦ ⟨e.symm ∘ y.1, y.2⟩
      left_inv := fun x ↦ Subtype.ext <| funext fun j ↦ e.symm_apply_apply (x.1 j)
      right_inv := fun y ↦ Subtype.ext <| funext fun j ↦ e.apply_symm_apply (y.1 j)
      map_add' := fun x₁ x₂ ↦ Subtype.ext <| funext fun j ↦ map_add e (x₁.1 j) (x₂.1 j) }
  have hcard := lift_rank_eq_of_equiv_equiv e ψ e.bijective
    (fun r x ↦ Subtype.ext <| funext fun j ↦ map_mul e r (x.1 j))
  simpa only [Cardinal.toNat_lift, Module.finrank] using (congrArg Cardinal.toNat hcard).symm

private theorem mapWordSubmodule_eq_bot_iff {R₁ R₂ ι : Type*} [Semiring R₁] [Semiring R₂]
    (e : R₁ ≃+* R₂) (U : Submodule R₁ (ι → R₁)) :
    mapWordSubmodule e U = ⊥ ↔ U = ⊥ := by
  simp only [Submodule.eq_bot_iff, mem_mapWordSubmodule]
  constructor
  · intro h x hx
    have hy : e ∘ x = 0 := h (e ∘ x) (by
      have hcomp : e.symm ∘ (e ∘ x) = x := funext fun j ↦ e.symm_apply_apply (x j)
      rwa [hcomp])
    funext j
    exact e.injective (by simpa using congrFun hy j)
  · intro h y hy
    have hx : e.symm ∘ y = 0 := h (e.symm ∘ y) hy
    funext j
    exact e.symm.injective (by simpa using congrFun hx j)

private theorem hammingMinDist_mapWordSubmodule {F₁ F₂ ι : Type*} [Field F₁] [DecidableEq F₁]
    [Field F₂] [DecidableEq F₂] [Fintype ι] (e : F₁ ≃+* F₂) (U : TauCeti.LinearCode F₁ ι) :
    (mapWordSubmodule e U : Set (ι → F₂)).hammingMinDist = (U : Set (ι → F₁)).hammingMinDist := by
  have himg : (mapWordSubmodule e U : Set (ι → F₂)) = (fun x : ι → F₁ ↦ e ∘ x) '' (U : Set _) := by
    ext y
    simp only [SetLike.mem_coe, mem_mapWordSubmodule, Set.mem_image]
    refine ⟨fun hy ↦ ⟨e.symm ∘ y, hy, funext fun j ↦ e.apply_symm_apply (y j)⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩
    have hcomp : e.symm ∘ (e ∘ x) = x := funext fun j ↦ e.symm_apply_apply (x j)
    rwa [hcomp]
  rw [himg]
  refine Set.hammingMinDist_image (fun x ↦ e ∘ x) fun x _ y _ _ ↦ ?_
  simp only [hammingDist, Function.comp_apply, e.injective.ne_iff]

private theorem isMDS_mapWordSubmodule_iff {F₁ F₂ ι : Type*} [Field F₁] [DecidableEq F₁]
    [Field F₂] [DecidableEq F₂] [Fintype ι] (e : F₁ ≃+* F₂) (U : TauCeti.LinearCode F₁ ι) :
    TauCeti.IsMDS (mapWordSubmodule e U) ↔ TauCeti.IsMDS U := by
  rw [TauCeti.isMDS_def, TauCeti.isMDS_def, ne_eq, ne_eq, mapWordSubmodule_eq_bot_iff e U,
    finrank_mapWordSubmodule e U, hammingMinDist_mapWordSubmodule e U]

private theorem map_diagEmbedLinearMap {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂]
    (e : R₁ ≃+* R₂) (B : FerrersBoard n m) (d : ℕ)
    (x : ∀ i : activeDiags B d, diagCells B i.1 → R₁) :
    (diagEmbedLinearMap R₁ B d x).map e =
      diagEmbedLinearMap R₂ B d (fun i c ↦ e (x i c)) := by
  ext a b
  simp only [Matrix.map_apply, diagEmbedLinearMap_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

private theorem mapMatrixSubmodule_diagCodeSpace {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂]
    (e : R₁ ≃+* R₂) (B : FerrersBoard n m) (d : ℕ)
    (C : ∀ i : activeDiags B d, Submodule R₁ (diagCells B i.1 → R₁)) :
    mapMatrixSubmodule e (diagCodeSpace R₁ B d C) =
      diagCodeSpace R₂ B d (fun i ↦ mapWordSubmodule e (C i)) := by
  ext M
  simp only [mem_mapMatrixSubmodule, mem_diagCodeSpace, mem_mapWordSubmodule]
  constructor
  · rintro ⟨x, hx, hxM⟩
    refine ⟨fun i c ↦ e (x i c), fun i ↦ ?_, ?_⟩
    · have hcomp : e.symm ∘ (fun c ↦ e (x i c)) = x i := funext fun c ↦ e.symm_apply_apply (x i c)
      rw [hcomp]
      exact hx i
    · rw [← map_diagEmbedLinearMap e B d x, hxM]
      ext a b
      simp
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun i c ↦ e.symm (y i c), hy, ?_⟩
    rw [map_diagEmbedLinearMap e.symm B d y]

/-- Pushing forward a matrix subspace along a field isomorphism `e : F₁ ≃+* F₂` preserves
membership in `mdsConstructedSpaces`. -/
theorem mapMatrixSubmodule_mem_mdsConstructedSpaces {F₁ F₂ : Type*} [Field F₁] [DecidableEq F₁]
    [Field F₂] [DecidableEq F₂] (e : F₁ ≃+* F₂) {B : FerrersBoard n m} {d : ℕ}
    {W : Submodule F₁ (Matrix (Fin n) (Fin m) F₁)} (hW : W ∈ mdsConstructedSpaces F₁ B d) :
    mapMatrixSubmodule e W ∈ mdsConstructedSpaces F₂ B d := by
  obtain ⟨C, hC, rfl⟩ := mem_mdsConstructedSpaces.mp hW
  exact mem_mdsConstructedSpaces.mpr ⟨fun i ↦ mapWordSubmodule e (C i), fun i ↦
    ⟨(isMDS_mapWordSubmodule_iff e (C i)).mpr (hC i).1,
      (hammingMinDist_mapWordSubmodule e (C i)).trans (hC i).2⟩,
    mapMatrixSubmodule_diagCodeSpace e B d C⟩

/-- Canonical bijection `mdsConstructedSpaces F₁ B d ≃ mdsConstructedSpaces F₂ B d` induced by a
field isomorphism `e : F₁ ≃+* F₂`. -/
def mdsConstructedSpacesEquiv {F₁ F₂ : Type*} [Field F₁] [DecidableEq F₁] [Field F₂]
    [DecidableEq F₂] (e : F₁ ≃+* F₂) (B : FerrersBoard n m) (d : ℕ) :
    mdsConstructedSpaces F₁ B d ≃ mdsConstructedSpaces F₂ B d where
  toFun W := ⟨mapMatrixSubmodule e W.1, mapMatrixSubmodule_mem_mdsConstructedSpaces e W.2⟩
  invFun W := ⟨mapMatrixSubmodule e.symm W.1,
    mapMatrixSubmodule_mem_mdsConstructedSpaces e.symm W.2⟩
  left_inv W := Subtype.ext <| by
    ext M
    simp only [mem_mapMatrixSubmodule, RingEquiv.symm_symm]
    have h : (M.map e).map e.symm = M := by ext a b; simp
    rw [h]
  right_inv W := Subtype.ext <| by
    ext M
    simp only [mem_mapMatrixSubmodule, RingEquiv.symm_symm]
    have h : (M.map e.symm).map e = M := by ext a b; simp
    rw [h]

@[simp]
theorem mdsConstructedSpacesEquiv_apply {F₁ F₂ : Type*} [Field F₁] [DecidableEq F₁] [Field F₂]
    [DecidableEq F₂] (e : F₁ ≃+* F₂) (B : FerrersBoard n m) (d : ℕ)
    (W : mdsConstructedSpaces F₁ B d) :
    (mdsConstructedSpacesEquiv e B d W).1 = mapMatrixSubmodule e W.1 := by rfl

@[simp]
theorem mdsConstructedSpacesEquiv_symm_apply {F₁ F₂ : Type*} [Field F₁] [DecidableEq F₁] [Field F₂]
    [DecidableEq F₂] (e : F₁ ≃+* F₂) (B : FerrersBoard n m) (d : ℕ)
    (W : mdsConstructedSpaces F₂ B d) :
    ((mdsConstructedSpacesEquiv e B d).symm W).1 = mapMatrixSubmodule e.symm W.1 := by rfl

/-- Field-isomorphism invariance of the cardinality of `mdsConstructedSpaces`. -/
theorem natCard_mdsConstructedSpaces_congr_ringEquiv {F₁ F₂ : Type*} [Field F₁] [DecidableEq F₁]
    [Field F₂] [DecidableEq F₂] (e : F₁ ≃+* F₂) (B : FerrersBoard n m) (d : ℕ) :
    Nat.card (mdsConstructedSpaces F₁ B d) = Nat.card (mdsConstructedSpaces F₂ B d) :=
  Nat.card_congr (mdsConstructedSpacesEquiv e B d)

/-- **Gaussian Binomial Upper Bound on MDS-Constructed Spaces**: over any finite field `F`, for
every Ferrers board `B` and integer `1 ≤ d`, the number of subspaces in `mdsConstructedSpaces F B d`
is bounded above by the product of Gaussian binomial coefficients
`∏ i ∈ activeDiags B d, qBinom (Fintype.card F) (diagCard B i) (diagCard B i - (d - 1))`. -/
theorem natCard_mdsConstructedSpaces_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (B : FerrersBoard n m) {d : ℕ} (hd : 1 ≤ d) :
    Nat.card (mdsConstructedSpaces F B d) ≤
      ∏ i ∈ activeDiags B d,
        qBinom (Fintype.card F) (diagCard B i) (diagCard B i - (d - 1)) := by
  let Dom := ∀ i : activeDiags B d,
    {U : Submodule F (diagCells B i.1 → F) // Module.finrank F U = diagCard B i.1 - (d - 1)}
  let f : Dom → Submodule F (Matrix (Fin n) (Fin m) F) :=
    fun C ↦ diagCodeSpace F B d (fun i ↦ (C i).1)
  have hsub : mdsConstructedSpaces F B d ⊆ Set.range f := by
    intro W hW
    obtain ⟨C, hC, rfl⟩ := mem_mdsConstructedSpaces.mp hW
    exact ⟨fun i ↦ ⟨C i, finrank_eq_diagCard_sub_of_isMDS hd i (hC i).1 (hC i).2⟩, rfl⟩
  calc Nat.card (mdsConstructedSpaces F B d)
      ≤ Nat.card (Set.range f) := Nat.card_mono (Set.toFinite (Set.range f)) hsub
    _ ≤ Nat.card Dom :=
        Nat.card_le_card_of_surjective (Set.rangeFactorization f) Set.rangeFactorization_surjective
    _ = ∏ i : activeDiags B d,
          Nat.card {U : Submodule F (diagCells B i.1 → F) //
            Module.finrank F U = diagCard B i.1 - (d - 1)} := Nat.card_pi
    _ = ∏ i : activeDiags B d,
          qBinom (Fintype.card F) (diagCard B i.1) (diagCard B i.1 - (d - 1)) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Submodule.natCard_finrank_eq, Nat.card_eq_fintype_card,
          Module.finrank_fintype_fun_eq_card, Fintype.card_coe, ← diagCard_def]
    _ = ∏ i ∈ activeDiags B d,
          qBinom (Fintype.card F) (diagCard B i) (diagCard B i - (d - 1)) :=
        Finset.prod_coe_sort (activeDiags B d)
          (fun i ↦ qBinom (Fintype.card F) (diagCard B i) (diagCard B i - (d - 1)))

end MDSConstructedSpaces

/-! ### Concrete intended-domain witnesses on `staircaseThreeBoard` over `ZMod 2` -/

section ConcreteWitnesses

/-- Concrete witness: `mdsConstructedSpaces (ZMod 2) staircaseThreeBoard 2` is nonempty, and every
member is an optimal `[staircaseThreeBoard, 2]`-space of dimension `3`. -/
theorem nonempty_mdsConstructedSpaces_zmod_two_staircaseThreeBoard_two :
    (mdsConstructedSpaces (ZMod 2) staircaseThreeBoard 2).Nonempty ∧
      ∀ W ∈ mdsConstructedSpaces (ZMod 2) staircaseThreeBoard 2,
        IsOptimalFerrersRankSpace (ZMod 2) staircaseThreeBoard 2 W := by
  refine ⟨exists_mem_mdsConstructedSpaces staircaseThreeBoard (by omega) ?_,
    fun W hW ↦ isOptimalFerrersRankSpace_of_mem_mdsConstructedSpaces (le_rfl : 3 ≤ 3)
      (by omega : 2 ≤ 2) isMDSConstructible_staircaseThreeBoard_two.1 hW⟩
  intro i _
  have hle := diagCard_le_min staircaseThreeBoard i
  rw [ZMod.card 2]
  omega

/-- Concrete evaluation of the Gaussian binomial bound `natCard_mdsConstructedSpaces_le` on
`(staircaseThreeBoard, 2)` over `ZMod 2`:
`Nat.card (mdsConstructedSpaces (ZMod 2) staircaseThreeBoard 2) ≤ 3 * 7 = 21`. -/
theorem natCard_mdsConstructedSpaces_zmod_two_staircaseThreeBoard_two_le :
    Nat.card (mdsConstructedSpaces (ZMod 2) staircaseThreeBoard 2) ≤ 21 := by
  have hle := natCard_mdsConstructedSpaces_le (F := ZMod 2) staircaseThreeBoard (by omega : 1 ≤ 2)
  have hrhs :
      (∏ i ∈ activeDiags staircaseThreeBoard 2,
        qBinom (Fintype.card (ZMod 2)) (diagCard staircaseThreeBoard i)
          (diagCard staircaseThreeBoard i - (2 - 1))) = 21 := by
    rw [activeDiags_def, ZMod.card 2]
    decide
  exact hle.trans_eq hrhs

end ConcreteWitnesses

end Papers.arxiv_2209_05114
