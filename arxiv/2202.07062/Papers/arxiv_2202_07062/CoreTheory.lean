module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter G. Casazza, Ian Campbell, Tin T.
   Tran, "The core of a Grassmannian frame", arXiv:2202.07062v1, https://arxiv.org/abs/2202.07062,
   DOI: https://doi.org/10.1007/s00041-023-09998-y. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.GrassmannianFrame.LinePacking
public import Papers.arxiv_2202_07062.CoreLemmas

/-!
# The Core of a Grassmannian Frame

Formalization of Section 3 (Problem on isolated vs. isolable Grassmannian frames and from
 onward) of Casazza, Campbell, and Tran, *The core of a Grassmannian frame*
(`main.tex`, `arXiv:2202.07062v1`, lines 200–202 and 249–296):
bridges between finite unit-norm subsets `X : Finset E` and `FiniteFrame.IsGrassmannian`,
the equivalence between existence of Grassmannian frames with isolated vs. isolable vectors,
the simultaneous isolated-replacement theorem and `(finrank ℝ E + 1)` non-isolable lower bound,
the descending core iteration `coreIter`, nonemptiness of the core `frameCore`, the structural
properties of `frameCore` (vanishing coherence, absence of isolable vectors, spanning of
`alphaNeighbors`, cardinality at least `finrank ℝ E + 1`, and maximality among zero-isolable
subsets of full coherence), and preservation of equiangular tight frames under core extraction.

## Main declarations

* Finite-set Grassmannian bridges (`Papers.arxiv_2202_07062`):
  `isGrassmannian_subtype_of_card_eq_of_setCoherence_le`, `setCoherence_eq_grassmannianAngle`,
  `setCoherence_lt_one_of_isGrassmannian`, `setCoherence_pos_iff_not_orthonormal`.
* Isolated replacement, equivalence problem, and non-isolable lower bound
  (`Papers.arxiv_2202_07062`):
  `exists_isolated_replacement_isGrassmannian`,
  `exists_isGrassmannian_isolatedVectors_nonempty_iff`,
  `exists_isGrassmannian_isolated_iff_isolable`,
  `finrank_add_one_le_card_sdiff_isolableVectors`.
* Core iteration and `frameCore` (`Papers.arxiv_2202_07062`):
  `coreIter`, `coreIter_def`, `coreIter_zero`, `coreIter_succ`, `mem_coreIter_succ_iff`,
  `coreIter_succ_subset`, `coreIter_antitone`, `coreIter_subset`, `coreIter_eq_of_eq_succ`,
  `coreIter_stabilizes_at_card`, `coreIter_preserves_grassmannian_of_pos`,
  `iInter_coreIter_nonempty`, `iInter_ge_one_coreIter_nonempty`, `frameCore`, `frameCore_def`,
  `coe_frameCore`, `mem_frameCore_iff`, `frameCore_subset`, `frameCore_eq_coreIter_of_le`,
  `isolableVectors_frameCore_eq_empty`, `frameCore_nonempty_of_isGrassmannian`.
* Core characterization and ETF core theorem (`Papers.arxiv_2202_07062`):
  `frameCore_eq_self_of_setCoherence_eq_zero`, `span_alphaNeighbors_frameCore_eq_top`,
  `finrank_add_one_le_card_frameCore`, `isIsolable_mono_of_setCoherence_eq`,
  `subset_frameCore_of_isolableVectors_eq_empty`, `frameCore_eq_self_of_isETF`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.07062v1`, Section 3,
lines 200–202 and 249–296):
* Section 3 Problem (lines 200–202):
  `exists_isGrassmannian_isolatedVectors_nonempty_iff`,
  `exists_isGrassmannian_isolated_iff_isolable`.
*  (line 251): `exists_isolated_replacement_isGrassmannian`,
  `finrank_add_one_le_card_sdiff_isolableVectors`.
*  (line 260) and core definition (lines 267–269):
  `coreIter`, `coreIter_preserves_grassmannian_of_pos`, `iInter_coreIter_nonempty`,
  `iInter_ge_one_coreIter_nonempty`, `frameCore`, `frameCore_nonempty_of_isGrassmannian`.
*  (line 272): `frameCore_eq_self_of_setCoherence_eq_zero`,
  `isolableVectors_frameCore_eq_empty`, `span_alphaNeighbors_frameCore_eq_top`,
  `finrank_add_one_le_card_frameCore`,
  `subset_frameCore_of_isolableVectors_eq_empty`.
* ETF core theorem (lines 291–295): `frameCore_eq_self_of_isETF`.

## Formalization Notes

* In `main.tex` (`arXiv:2202.07062v1`),
  (line 260),  part (1) (line 275), and the ETF core theorem (line 291) omit the
  side condition `2 ≤ X.card` (equivalently excluding the `1`-dimensional singleton Grassmannian
  ETF `X = {x}` in `ℝ¹`, for which `setCoherence X = 0` yet every element of `X` is vacuously
  isolated and isolable, so `Y₁ = X \ isolableVectors X = ∅` and `frameCore X = ∅ ≠ X`). We
  include `2 ≤ X.card` as the sharp hypothesis.
* Note on  (line 255) and  part (2) (line 277): in
  , `finrank_add_one_le_card_sdiff_isolableVectors` separates `finrank ℝ E = 1`
  (via `setCoherence (X \ isolableVectors X) = setCoherence X > 0`) from `2 ≤ finrank ℝ E`; in
   part (2), line 277 retains an editorial draft sentence preceding the intended
  statement ("Moreover, if $Y$ is a subset of $X$ which has no isolable vectors and
  $\mathrm{coh}(Y) = \alpha$, then $Y \subset C(X)$", proved on line 286), formalized for general
  finite sets in `subset_frameCore_of_isolableVectors_eq_empty`.
-/

@[expose] public section
noncomputable section

open Module (finrank)
open scoped InnerProductSpace

namespace Papers.arxiv_2202_07062

open FiniteFrame PaperLib.FiniteFrame

/-! ### Bridges Between Finite Sets and `IsGrassmannian` -/

section Bridges

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Any unit-norm finite set `X'` with the same cardinality as a Grassmannian finite set `X` and
coherence at most `setCoherence X` is itself Grassmannian with the same coherence. -/
theorem isGrassmannian_subtype_of_card_eq_of_setCoherence_le [FiniteDimensional ℝ E]
    {X X' : Finset E} (hX : IsGrassmannian ℝ (Subtype.val : X → E))
    (hX' : ∀ y ∈ X', ‖y‖ = 1) (hcard : X'.card = X.card)
    (hcoh : setCoherence X' ≤ setCoherence X) :
    IsGrassmannian ℝ (Subtype.val : X' → E) ∧ setCoherence X' = setCoherence X := by
  by_cases hd0 : finrank ℝ E = 0
  · have hsub : Subsingleton E := Module.finrank_zero_iff.mp hd0
    have hX_emp : X = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ by
      have hnorm : ‖x‖ = 1 := hX.isUnitNormFrame.isUnitNorm.norm_eq ⟨x, hx⟩
      rw [Subsingleton.elim x 0, norm_zero] at hnorm
      exact zero_ne_one hnorm
    have hX'_emp : X' = ∅ := Finset.card_eq_zero.mp (by rw [hcard, hX_emp, Finset.card_empty])
    subst hX_emp hX'_emp
    exact ⟨hX, rfl⟩
  · have hd : 1 ≤ finrank ℝ E := Nat.pos_of_ne_zero hd0
    have hdm : finrank ℝ E ≤ Fintype.card X := IsFrame.finrank_le_card hX.isUnitNormFrame.isFrame
    have hdm' : finrank ℝ E ≤ Fintype.card X' := by
      rw [Fintype.card_coe, hcard, ← Fintype.card_coe]
      exact hdm
    have hX_min := (isGrassmannian_iff_isUnitNorm_min hd hdm _).mp hX
    have hX'_unit : IsUnitNorm (Subtype.val : X' → E) := isUnitNorm_iff.mpr fun y ↦ hX' y.1 y.2
    have hcard_coe : Fintype.card X' = Fintype.card X := by
      simp only [Fintype.card_coe]
      exact hcard
    let e : X' ≃ X := Fintype.equivOfCardEq hcard_coe
    have hle_min : ∀ Ψ : X' → E, IsUnitNorm Ψ →
        coherence ℝ (Subtype.val : X → E) ≤ coherence ℝ Ψ := fun Ψ hΨ ↦ by
      have hΨe : IsUnitNorm (Ψ ∘ e.symm) := (isUnitNorm_comp_equiv_iff e.symm Ψ).mpr hΨ
      have hmin := hX_min.2 (Ψ ∘ e.symm) hΨe
      rwa [coherence_comp_equiv e.symm Ψ] at hmin
    have hX_le_X' : setCoherence X ≤ setCoherence X' := by
      rw [setCoherence_def, setCoherence_def]
      exact hle_min (Subtype.val : X' → E) hX'_unit
    have hcoh_eq : setCoherence X' = setCoherence X := le_antisymm hcoh hX_le_X'
    refine ⟨(isGrassmannian_iff_isUnitNorm_min hd hdm' _).mpr ⟨hX'_unit, fun Ψ hΨ ↦ ?_⟩, hcoh_eq⟩
    calc coherence ℝ (Subtype.val : X' → E)
        = setCoherence X' := (setCoherence_def X').symm
      _ = setCoherence X := hcoh_eq
      _ = coherence ℝ (Subtype.val : X → E) := setCoherence_def X
      _ ≤ coherence ℝ Ψ := hle_min Ψ hΨ

/-- For a Grassmannian finite set `X` in a positive-dimensional finite-dimensional real inner
product space `E`, `setCoherence X` equals `grassmannianAngle ℝ X.card (finrank ℝ E)`. -/
theorem setCoherence_eq_grassmannianAngle [FiniteDimensional ℝ E] (hd : 0 < finrank ℝ E)
    {X : Finset E} (hX : IsGrassmannian ℝ (Subtype.val : X → E)) :
    setCoherence X = grassmannianAngle ℝ X.card (finrank ℝ E) := by
  have hdm : finrank ℝ E ≤ Fintype.card X := IsFrame.finrank_le_card hX.isUnitNormFrame.isFrame
  have hiff := (isGrassmannian_iff_coherence_eq_grassmannianAngle hd hdm _).mp hX
  rw [setCoherence_def, hiff.2, Fintype.card_coe]

/-- When `2 ≤ finrank ℝ E`, every Grassmannian finite set `X` satisfies `setCoherence X < 1`. -/
theorem setCoherence_lt_one_of_isGrassmannian [FiniteDimensional ℝ E] (hd : 2 ≤ finrank ℝ E)
    {X : Finset E} (hX : IsGrassmannian ℝ (Subtype.val : X → E)) :
    setCoherence X < 1 := by
  have hdm : finrank ℝ E ≤ X.card := by
    rw [← Fintype.card_coe]
    exact IsFrame.finrank_le_card hX.isUnitNormFrame.isFrame
  rw [setCoherence_eq_grassmannianAngle (by omega) hX]
  exact grassmannianAngle_lt_one ℝ hd hdm

/-- A finite unit-norm set `X` has strictly positive set coherence if and only if its subtype
embedding is not orthonormal. -/
theorem setCoherence_pos_iff_not_orthonormal {X : Finset E} (hX : ∀ y ∈ X, ‖y‖ = 1) :
    0 < setCoherence X ↔ ¬ Orthonormal ℝ (Subtype.val : X → E) := by
  constructor
  · intro hpos horth
    have hle : setCoherence X ≤ 0 := (setCoherence_le_iff le_rfl).mpr fun x hx y hy hxy ↦ by
      have hij : (⟨x, hx⟩ : X) ≠ ⟨y, hy⟩ := fun h ↦ hxy (congrArg Subtype.val h)
      rw [horth.2 hij, norm_zero]
    linarith
  · intro hnorth
    refine lt_of_le_of_ne (setCoherence_nonneg X) fun h0 ↦ hnorth ?_
    refine ⟨fun i ↦ hX i.1 i.2, fun {i j} hij ↦ ?_⟩
    have hle : ‖⟪(i : E), (j : E)⟫_ℝ‖ ≤ 0 :=
      h0 ▸ norm_inner_le_setCoherence i.2 j.2 (Subtype.coe_ne_coe.mpr hij)
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

end Bridges

/-! ### Simultaneous Isolated Replacement and Non-Isolable Lower Bound -/

section ReplacementAndLowerBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E]

/-- Simultaneous isolated replacement for a Grassmannian finite set `X`: there exists a unit-norm
set `Z` of cardinality `(isolableVectors X).card`, disjoint from `X \ isolableVectors X`, such that
`X' := (X \ isolableVectors X) ∪ Z` is Grassmannian with `setCoherence X' = setCoherence X` and
`Z ⊆ isolatedVectors X'`. -/
theorem exists_isolated_replacement_isGrassmannian {X : Finset E}
    (hX : IsGrassmannian ℝ (Subtype.val : X → E)) :
    ∃ Z : Finset E, (∀ z ∈ Z, ‖z‖ = 1) ∧ Z.card = (isolableVectors X).card ∧
      Disjoint (X \ isolableVectors X) Z ∧
      IsGrassmannian ℝ (Subtype.val : ((X \ isolableVectors X) ∪ Z : Finset E) → E) ∧
      setCoherence ((X \ isolableVectors X) ∪ Z) = setCoherence X ∧
      Z ⊆ isolatedVectors ((X \ isolableVectors X) ∪ Z) := by
  have hX_unit : ∀ y ∈ X, ‖y‖ = 1 := fun y hy ↦ hX.isUnitNormFrame.isUnitNorm.norm_eq ⟨y, hy⟩
  obtain ⟨Z, hZ_unit, hZ_card, hZ_disj, hZ_lt⟩ :=
    exists_isolated_replacement_of_isolableVectors hX_unit
  let X' : Finset E := (X \ isolableVectors X) ∪ Z
  have hX'_unit : ∀ y ∈ X', ‖y‖ = 1 := fun y hy ↦ by
    rcases Finset.mem_union.mp hy with hy_sd | hy_Z
    · exact hX_unit y (Finset.sdiff_subset hy_sd)
    · exact hZ_unit y hy_Z
  have hX'_card : X'.card = X.card := by
    rw [Finset.card_union_of_disjoint hZ_disj, hZ_card]
    exact Finset.card_sdiff_add_card_eq_card isolableVectors_subset
  have hX'_coh_le : setCoherence X' ≤ setCoherence X := by
    refine (setCoherence_le_iff (setCoherence_nonneg X)).mpr fun a ha b hb hab ↦ ?_
    by_cases haZ : a ∈ Z
    · exact (hZ_lt a haZ b (Finset.mem_erase.mpr ⟨hab.symm, hb⟩)).le
    · by_cases hbZ : b ∈ Z
      · rw [norm_inner_symm]
        exact (hZ_lt b hbZ a (Finset.mem_erase.mpr ⟨hab, ha⟩)).le
      · have haX : a ∈ X :=
          Finset.sdiff_subset ((Finset.mem_union.mp ha).resolve_right haZ)
        have hbX : b ∈ X :=
          Finset.sdiff_subset ((Finset.mem_union.mp hb).resolve_right hbZ)
        exact norm_inner_le_setCoherence haX hbX hab
  obtain ⟨hX'_grass, hX'_coh⟩ :=
    isGrassmannian_subtype_of_card_eq_of_setCoherence_le hX hX'_unit hX'_card hX'_coh_le
  have hZ_iso : Z ⊆ isolatedVectors X' := fun z hz ↦ by
    refine mem_isolatedVectors_iff.mpr ⟨Finset.mem_union_right _ hz, isIsolated_iff.mpr ?_⟩
    intro y hy hyz
    rw [hX'_coh]
    exact hZ_lt z hz y (Finset.mem_erase.mpr ⟨hyz, hy⟩)
  exact ⟨Z, hZ_unit, hZ_card, hZ_disj, hX'_grass, hX'_coh, hZ_iso⟩

/-- Equivalence of the isolated-vector and isolable-vector Grassmannian existence problems for a
fixed ambient space `E` and cardinality `m`: there exists an `m`-element Grassmannian frame in `E`
containing an isolated vector if and only if there exists one containing an isolable vector. -/
theorem exists_isGrassmannian_isolatedVectors_nonempty_iff {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] (m : ℕ) :
    (∃ X : Finset E', X.card = m ∧ IsGrassmannian ℝ (Subtype.val : X → E') ∧
        (isolatedVectors X).Nonempty) ↔
      (∃ X : Finset E', X.card = m ∧ IsGrassmannian ℝ (Subtype.val : X → E') ∧
        (isolableVectors X).Nonempty) := by
  classical
  constructor
  · rintro ⟨X, hcard, hX, hx⟩
    have hX_unit : ∀ y ∈ X, ‖y‖ = 1 := fun y hy ↦ hX.isUnitNormFrame.isUnitNorm.norm_eq ⟨y, hy⟩
    exact ⟨X, hcard, hX, hx.mono (isolatedVectors_subset_isolableVectors hX_unit)⟩
  · rintro ⟨X, hcard, hX, ⟨x, hx⟩⟩
    obtain ⟨Z, _, hZ_card, hZ_disj, hX'_grass, _, hZ_iso⟩ :=
      exists_isolated_replacement_isGrassmannian hX
    have hZ_pos : 0 < Z.card := by
      rw [hZ_card]
      exact Finset.card_pos.mpr ⟨x, hx⟩
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hZ_pos
    have hX'_card : ((X \ isolableVectors X) ∪ Z).card = m := by
      rw [Finset.card_union_of_disjoint hZ_disj, hZ_card,
        Finset.card_sdiff_add_card_eq_card isolableVectors_subset, hcard]
    exact ⟨(X \ isolableVectors X) ∪ Z, hX'_card, hX'_grass, ⟨z, hZ_iso hz⟩⟩

/-- Existence of a Grassmannian frame in `E` containing an isolated vector is equivalent to
existence of a Grassmannian frame in `E` containing an isolable vector. -/
theorem exists_isGrassmannian_isolated_iff_isolable {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] :
    (∃ X : Finset E', IsGrassmannian ℝ (Subtype.val : X → E') ∧ (isolatedVectors X).Nonempty) ↔
      (∃ X : Finset E', IsGrassmannian ℝ (Subtype.val : X → E') ∧
        (isolableVectors X).Nonempty) := by
  constructor
  · rintro ⟨X, hX, hx⟩
    obtain ⟨Y, _, hY, hy⟩ :=
      (exists_isGrassmannian_isolatedVectors_nonempty_iff X.card).mp ⟨X, rfl, hX, hx⟩
    exact ⟨Y, hY, hy⟩
  · rintro ⟨X, hX, hx⟩
    obtain ⟨Y, _, hY, hy⟩ :=
      (exists_isGrassmannian_isolatedVectors_nonempty_iff X.card).mpr ⟨X, rfl, hX, hx⟩
    exact ⟨Y, hY, hy⟩

/-- Every Grassmannian finite set `X` with strictly positive coherence has at least
`finrank ℝ E + 1` non-isolable vectors. -/
theorem finrank_add_one_le_card_sdiff_isolableVectors {X : Finset E}
    (hX : IsGrassmannian ℝ (Subtype.val : X → E)) (hcoh : 0 < setCoherence X) :
    finrank ℝ E + 1 ≤ (X \ isolableVectors X).card := by
  have hX_card2 : 2 ≤ X.card := by
    by_contra hlt
    have hc0 := setCoherence_eq_zero_of_card_le_one (X := X) (by omega)
    linarith
  have hd_pos : 0 < finrank ℝ E := by
    by_contra hd0
    have hfin0 : finrank ℝ E = 0 := by omega
    have hsub : Subsingleton E := Module.finrank_zero_iff.mp hfin0
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
    have hnorm : ‖x‖ = 1 := hX.isUnitNormFrame.isUnitNorm.norm_eq ⟨x, hx⟩
    rw [Subsingleton.elim x 0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  obtain ⟨Z, _, hZ_card, hZ_disj, hX'_grass, hX'_coh, hZ_iso⟩ :=
    exists_isolated_replacement_isGrassmannian hX
  let X' : Finset E := (X \ isolableVectors X) ∪ Z
  have hX'_sdiff : X' \ Z = X \ isolableVectors X := Finset.union_sdiff_cancel_right hZ_disj
  have hX'_card : X'.card = X.card := by
    rw [Finset.card_union_of_disjoint hZ_disj, hZ_card]
    exact Finset.card_sdiff_add_card_eq_card isolableVectors_subset
  by_cases hd2 : 2 ≤ finrank ℝ E
  · by_contra hlt
    have hle : (X \ isolableVectors X).card ≤ finrank ℝ E := by omega
    let S : Finset E := isolatedVectors X'
    let Y' : Finset E := X' \ S
    have hX'_unit : ∀ y ∈ X', ‖y‖ = 1 := fun y hy ↦
      hX'_grass.isUnitNormFrame.isUnitNorm.norm_eq ⟨y, hy⟩
    have hY'_sub : Y' ⊆ X \ isolableVectors X := by
      rw [← hX'_sdiff]
      exact Finset.sdiff_subset_sdiff Finset.Subset.rfl hZ_iso
    have hY'_card : Y'.card ≤ finrank ℝ E := (Finset.card_le_card hY'_sub).trans hle
    have hY'_coh : setCoherence Y' = setCoherence X :=
      (setCoherence_sdiff_eq_of_subset_isolatedVectors (X := X') Finset.Subset.rfl).trans hX'_coh
    have hY'_coh_pos : 0 < setCoherence Y' := hY'_coh.symm ▸ hcoh
    have hX'_coh_lt : setCoherence X' < 1 := setCoherence_lt_one_of_isGrassmannian hd2 hX'_grass
    have hY'_coh_lt : setCoherence Y' < 1 := by rwa [hY'_coh, ← hX'_coh]
    have hY'_unit : ∀ y ∈ Y', ‖y‖ = 1 := fun y hy ↦ hX'_unit y (Finset.sdiff_subset hy)
    have hY'_def : ∀ y ∈ Y', IsDeficient Y' y := fun y hy ↦ by
      rw [isDeficient_iff]
      intro htop
      have hfin_le : finrank ℝ E ≤ (alphaNeighbors Y' (setCoherence Y') y).card := by
        calc finrank ℝ E = finrank ℝ (⊤ : Submodule ℝ E) := (finrank_top ℝ E).symm
          _ = finrank ℝ (Submodule.span ℝ (alphaNeighbors Y' (setCoherence Y') y : Set E)) := by
              rw [htop]
          _ ≤ (alphaNeighbors Y' (setCoherence Y') y).card := finrank_span_finset_le_card _
      have hcard_le := card_alphaNeighbors_le_card_erase (Y := Y') (hY'_unit y hy) hY'_coh_lt
      have herase : (Y'.erase y).card = Y'.card - 1 := Finset.card_erase_of_mem hy
      have hY'_pos : 0 < Y'.card := Finset.card_pos.mpr ⟨y, hy⟩
      omega
    have hY'_iso : isolableVectors Y' = Y' := Finset.Subset.antisymm isolableVectors_subset
      fun y hy ↦ mem_isolableVectors_iff.mpr
        ⟨hy, isIsolable_of_isDeficient hY'_unit hY'_coh_pos hy (hY'_def y hy)⟩
    have hX'_all_iso : isolableVectors X' = X' := by
      rw [← isolableVectors_sdiff_union_isolatedVectors hX'_unit]
      change isolableVectors Y' ∪ S = X'
      rw [hY'_iso]
      exact Finset.sdiff_union_of_subset isolatedVectors_subset
    obtain ⟨W, hW_unit, hW_card, _, hW_lt⟩ :=
      exists_isolated_replacement_of_isolableVectors hX'_unit
    have hX'_empty : X' \ isolableVectors X' = ∅ := by
      rw [hX'_all_iso, Finset.sdiff_self]
    have hW_card' : W.card = X.card := by rw [hW_card, hX'_all_iso, hX'_card]
    have hW_card2 : 2 ≤ W.card := by rw [hW_card']; exact hX_card2
    obtain ⟨u, hu, v, hv, huv, hmax⟩ := exists_norm_inner_eq_setCoherence hW_card2
    have hv_mem : v ∈ ((X' \ isolableVectors X') ∪ W).erase u := by
      rw [hX'_empty, Finset.empty_union]
      exact Finset.mem_erase.mpr ⟨huv.symm, hv⟩
    have hW_coh_lt : setCoherence W < setCoherence X := by
      rw [← hmax, ← hX'_coh]
      exact hW_lt u hu v hv_mem
    have hW_coh_eq := (isGrassmannian_subtype_of_card_eq_of_setCoherence_le hX hW_unit hW_card'
      hW_coh_lt.le).2
    linarith
  · have hcoh_sdiff : setCoherence (X \ isolableVectors X) = setCoherence X := by
      rw [← hX'_sdiff, setCoherence_sdiff_eq_of_subset_isolatedVectors hZ_iso, hX'_coh]
    have hcard_sdiff : 2 ≤ (X \ isolableVectors X).card := by
      by_contra hlt
      have hc0 := setCoherence_eq_zero_of_card_le_one (X := X \ isolableVectors X) (by omega)
      linarith
    omega

end ReplacementAndLowerBound

/-! ### Core Iteration and `frameCore` -/

section CoreIteration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Descending core iteration: `coreIter X 0 = X` and
`coreIter X (k + 1) = coreIter X k \ isolableVectors (coreIter X k)`. -/
def coreIter (X : Finset E) : ℕ → Finset E
  | 0 => X
  | k + 1 => by classical exact coreIter X k \ isolableVectors (coreIter X k)

/-- Definitional equation for `coreIter`. -/
theorem coreIter_def (X : Finset E) (k : ℕ) :
    coreIter X k = match k with
      | 0 => X
      | m + 1 => by classical exact coreIter X m \ isolableVectors (coreIter X m) := by
  cases k <;> rfl

/-- Base case `coreIter X 0 = X`. -/
@[simp, grind =]
theorem coreIter_zero (X : Finset E) : coreIter X 0 = X := rfl

/-- Membership characterization for `coreIter X (k + 1)`. -/
@[simp, grind =]
theorem mem_coreIter_succ_iff {X : Finset E} {k : ℕ} {x : E} :
    x ∈ coreIter X (k + 1) ↔ x ∈ coreIter X k ∧ x ∉ isolableVectors (coreIter X k) := by
  classical
  rw [coreIter_def]
  exact Finset.mem_sdiff

/-- Successor step `coreIter X (k + 1) = coreIter X k \ isolableVectors (coreIter X k)`. -/
theorem coreIter_succ [DecidableEq E] (X : Finset E) (k : ℕ) :
    coreIter X (k + 1) = coreIter X k \ isolableVectors (coreIter X k) := by
  ext x
  rw [mem_coreIter_succ_iff, Finset.mem_sdiff]

/-- Each step of `coreIter` is a subset of the previous step. -/
theorem coreIter_succ_subset (X : Finset E) (k : ℕ) : coreIter X (k + 1) ⊆ coreIter X k :=
  fun _ hx ↦ (mem_coreIter_succ_iff.mp hx).1

/-- `coreIter X` is antitone with respect to inclusion. -/
theorem coreIter_antitone (X : Finset E) : Antitone (coreIter X) :=
  antitone_nat_of_succ_le fun k ↦ coreIter_succ_subset X k

/-- Every iterate `coreIter X k` is a subset of `X`. -/
theorem coreIter_subset (X : Finset E) (k : ℕ) : coreIter X k ⊆ X :=
  (coreIter_antitone X (Nat.zero_le k)).trans_eq (coreIter_zero X)

/-- Once `coreIter X (m + 1) = coreIter X m`, every later iterate equals `coreIter X m`. -/
theorem coreIter_eq_of_eq_succ {X : Finset E} {m : ℕ}
    (hm : coreIter X (m + 1) = coreIter X m) {k : ℕ} (hmk : m ≤ k) :
    coreIter X k = coreIter X m := by
  classical
  induction k, hmk using Nat.le_induction with
  | base => rfl
  | succ k _ ih => rw [coreIter_succ, ih, ← coreIter_succ, hm]

/-- `coreIter X` stabilizes by step `X.card`: `coreIter X k = coreIter X X.card` for all
`X.card ≤ k`. -/
theorem coreIter_stabilizes_at_card (X : Finset E) (k : ℕ) (hk : X.card ≤ k) :
    coreIter X k = coreIter X X.card := by
  classical
  have hex : ∃ m ≤ X.card, coreIter X (m + 1) = coreIter X m := by
    by_contra hne
    push Not at hne
    have hdrop : ∀ j ≤ X.card + 1, (coreIter X j).card + j ≤ X.card := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
          have hj_le : j ≤ X.card := by omega
          have hsub : coreIter X (j + 1) ⊂ coreIter X j :=
            ssubset_iff_subset_ne.mpr ⟨coreIter_succ_subset X j, hne j hj_le⟩
          have hlt : (coreIter X (j + 1)).card < (coreIter X j).card := Finset.card_lt_card hsub
          have ihj := ih (by omega)
          omega
    have hcontra := hdrop (X.card + 1) le_rfl
    omega
  obtain ⟨m, hm_le, hm_eq⟩ := hex
  rw [coreIter_eq_of_eq_succ hm_eq (hm_le.trans hk), coreIter_eq_of_eq_succ hm_eq hm_le]

/-- Inductive invariant for `coreIter` on a Grassmannian finite set `X` with `0 < setCoherence X`:
at every step `k`, `coreIter X k` can be complemented by a disjoint unit-norm set `Z` of isolated
vectors of `coreIter X k ∪ Z` to form a Grassmannian set of cardinality `X.card` and coherence
`setCoherence X`, while preserving `setCoherence (coreIter X k) = setCoherence X` and
`finrank ℝ E + 1 ≤ (coreIter X k).card`. -/
theorem coreIter_preserves_grassmannian_of_pos [FiniteDimensional ℝ E] [DecidableEq E]
    {X : Finset E} (hX : IsGrassmannian ℝ (Subtype.val : X → E)) (hcoh : 0 < setCoherence X)
    (k : ℕ) :
    ∃ Z : Finset E, (∀ z ∈ Z, ‖z‖ = 1) ∧ Disjoint (coreIter X k) Z ∧
      (coreIter X k ∪ Z).card = X.card ∧
      IsGrassmannian ℝ (Subtype.val : (coreIter X k ∪ Z : Finset E) → E) ∧
      setCoherence (coreIter X k ∪ Z) = setCoherence X ∧
      Z ⊆ isolatedVectors (coreIter X k ∪ Z) ∧
      setCoherence (coreIter X k) = setCoherence X ∧
      finrank ℝ E + 1 ≤ (coreIter X k).card := by
  induction k with
  | zero =>
      let e : (coreIter X 0 ∪ ∅ : Finset E) ≃ X :=
        Equiv.subtypeEquivRight fun x ↦ by simp only [coreIter_zero, Finset.union_empty]
      refine ⟨∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h), Finset.disjoint_empty_right _,
        by simp only [coreIter_zero, Finset.union_empty],
        (isGrassmannian_comp_equiv_iff e (Subtype.val : X → E)).mpr hX,
        by simp only [coreIter_zero, Finset.union_empty],
        Finset.empty_subset _,
        by simp only [coreIter_zero],
        ?_⟩
      rw [coreIter_zero]
      exact (finrank_add_one_le_card_sdiff_isolableVectors hX hcoh).trans
        (Finset.card_le_card Finset.sdiff_subset)
  | succ k ih =>
      obtain ⟨Z, hZ_unit, hZ_disj, hXk_card, hXk_grass, hXk_coh, hZ_iso, _, _⟩ := ih
      let Xk : Finset E := coreIter X k ∪ Z
      have hXk_unit : ∀ y ∈ Xk, ‖y‖ = 1 := fun y hy ↦
        hXk_grass.isUnitNormFrame.isUnitNorm.norm_eq ⟨y, hy⟩
      obtain ⟨W, hW_unit, hW_card, hW_disj, hX'_grass, hX'_coh, hW_iso⟩ :=
        exists_isolated_replacement_isGrassmannian hXk_grass
      have hXk_sdiff_Z : Xk \ Z = coreIter X k := Finset.union_sdiff_cancel_right hZ_disj
      have hcore_eq : coreIter X (k + 1) = Xk \ isolableVectors Xk := by
        rw [coreIter_succ, ← hXk_sdiff_Z]
        exact sdiff_isolableVectors_sdiff_eq_of_subset_isolatedVectors hXk_unit hZ_iso
      rw [← hcore_eq] at hW_disj hX'_grass hX'_coh hW_iso
      have hX'_card : (coreIter X (k + 1) ∪ W).card = X.card := by
        rw [Finset.card_union_of_disjoint hW_disj, hcore_eq, hW_card,
          Finset.card_sdiff_add_card_eq_card isolableVectors_subset, hXk_card]
      have hcoh_succ : setCoherence (coreIter X (k + 1)) = setCoherence X := by
        have hsd : (coreIter X (k + 1) ∪ W) \ W = coreIter X (k + 1) :=
          Finset.union_sdiff_cancel_right hW_disj
        rw [← hsd, setCoherence_sdiff_eq_of_subset_isolatedVectors hW_iso, hX'_coh, hXk_coh]
      have hcard_succ : finrank ℝ E + 1 ≤ (coreIter X (k + 1)).card := by
        rw [hcore_eq]
        exact finrank_add_one_le_card_sdiff_isolableVectors hXk_grass (hXk_coh.symm ▸ hcoh)
      exact ⟨W, hW_unit, hW_disj, hX'_card, hX'_grass, hX'_coh.trans hXk_coh, hW_iso, hcoh_succ,
        hcard_succ⟩

/-- The core `frameCore X` of a finite set `X`, defined as the stabilized iterate
`coreIter X X.card`. -/
def frameCore (X : Finset E) : Finset E :=
  coreIter X X.card

/-- Definitional equation for `frameCore`. -/
theorem frameCore_def (X : Finset E) : frameCore X = coreIter X X.card := rfl

/-- Set coercion characterization of `frameCore X` as `⋂ k : ℕ, (coreIter X k : Set E)`. -/
@[simp, grind =]
theorem coe_frameCore (X : Finset E) :
    (frameCore X : Set E) = ⋂ k : ℕ, (coreIter X k : Set E) := by
  ext x
  simp only [Finset.mem_coe, Set.mem_iInter, frameCore_def]
  refine ⟨fun hx k ↦ ?_, fun hx ↦ hx X.card⟩
  rcases le_or_gt k X.card with hk | hk
  · exact coreIter_antitone X hk hx
  · rw [coreIter_stabilizes_at_card X k hk.le]
    exact hx

/-- Membership characterization for `frameCore`. -/
@[simp, grind =]
theorem mem_frameCore_iff {X : Finset E} {x : E} :
    x ∈ frameCore X ↔ ∀ k : ℕ, x ∈ coreIter X k := by
  rw [← Finset.mem_coe, coe_frameCore, Set.mem_iInter]
  simp only [Finset.mem_coe]

/-- `frameCore X` is a subset of `X`. -/
theorem frameCore_subset (X : Finset E) : frameCore X ⊆ X :=
  coreIter_subset X X.card

/-- For every `k ≥ X.card`, `frameCore X = coreIter X k`. -/
theorem frameCore_eq_coreIter_of_le {X : Finset E} {k : ℕ} (hk : X.card ≤ k) :
    frameCore X = coreIter X k :=
  (coreIter_stabilizes_at_card X k hk).symm

/-- The core `frameCore X` contains no isolable vectors. -/
theorem isolableVectors_frameCore_eq_empty (X : Finset E) :
    isolableVectors (frameCore X) = ∅ := by
  classical
  have hstab : coreIter X (X.card + 1) = frameCore X :=
    (frameCore_eq_coreIter_of_le (Nat.le_succ X.card)).symm
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have hx_core : x ∈ frameCore X := isolableVectors_subset hx
  rw [← hstab] at hx_core
  exact (mem_coreIter_succ_iff.mp hx_core).2 hx

private lemma coreIter_eq_self_of_two_le_card_of_setCoherence_eq_zero {X : Finset E}
    (hcard : 2 ≤ X.card) (hcoh : setCoherence X = 0) (k : ℕ) :
    coreIter X k = X := by
  have hiso_emp : isolableVectors X = ∅ := by
    classical
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hxX, hx_iso⟩ := mem_isolableVectors_iff.mp hx
    have herase_ne : (X.erase x).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hxX]
      omega
    obtain ⟨y, hy⟩ := herase_ne
    obtain ⟨_, _, _, hlt⟩ := isIsolable_iff_forall_mem_erase.mp hx_iso 1 zero_lt_one
    have hy_lt := hlt y hy
    rw [hcoh] at hy_lt
    exact absurd hy_lt (not_lt_of_ge (norm_nonneg _))
  induction k with
  | zero => exact coreIter_zero X
  | succ k ih =>
      classical
      rw [coreIter_succ, ih, hiso_emp, Finset.sdiff_empty]

/-- For any Grassmannian finite set `X` with `2 ≤ X.card`, `frameCore X` is nonempty. -/
theorem frameCore_nonempty_of_isGrassmannian [FiniteDimensional ℝ E] {X : Finset E}
    (hX : IsGrassmannian ℝ (Subtype.val : X → E)) (hcard : 2 ≤ X.card) :
    (frameCore X).Nonempty := by
  classical
  rcases eq_or_lt_of_le (setCoherence_nonneg X) with hc0 | hcoh
  · rw [frameCore_def, coreIter_eq_self_of_two_le_card_of_setCoherence_eq_zero hcard hc0.symm]
    exact Finset.card_pos.mp (by omega)
  · obtain ⟨_, _, _, _, _, _, _, _, hcard_le⟩ :=
      coreIter_preserves_grassmannian_of_pos hX hcoh X.card
    rw [frameCore_def, ← Finset.card_pos]
    omega

/-- For any Grassmannian finite set `X` with `2 ≤ X.card`, the intersection of all `coreIter X k`
is nonempty. -/
theorem iInter_coreIter_nonempty [FiniteDimensional ℝ E] {X : Finset E}
    (hX : IsGrassmannian ℝ (Subtype.val : X → E)) (hcard : 2 ≤ X.card) :
    (⋂ k : ℕ, (coreIter X k : Set E)).Nonempty := by
  rw [← coe_frameCore]
  exact frameCore_nonempty_of_isGrassmannian hX hcard

/-- For any Grassmannian finite set `X` with `2 ≤ X.card`, the intersection of `coreIter X k` over
`k ≥ 1` is nonempty. -/
theorem iInter_ge_one_coreIter_nonempty [FiniteDimensional ℝ E] {X : Finset E}
    (hX : IsGrassmannian ℝ (Subtype.val : X → E)) (hcard : 2 ≤ X.card) :
    (⋂ k ≥ 1, (coreIter X k : Set E)).Nonempty := by
  obtain ⟨x, hx⟩ := frameCore_nonempty_of_isGrassmannian hX hcard
  refine ⟨x, Set.mem_iInter₂.mpr fun k _ ↦ ?_⟩
  exact Finset.mem_coe.mpr (mem_frameCore_iff.mp hx k)

end CoreIteration

/-! ### Core Properties and the ETF Core Theorem -/

section CoreProperties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Any finite set `X` of cardinality at least `2` and coherence `0` equals its own core
`frameCore X`. -/
theorem frameCore_eq_self_of_setCoherence_eq_zero {X : Finset E} (hcard : 2 ≤ X.card)
    (hcoh : setCoherence X = 0) :
    frameCore X = X :=
  coreIter_eq_self_of_two_le_card_of_setCoherence_eq_zero hcard hcoh X.card

/-- For a non-orthonormal Grassmannian finite set `X`, `frameCore X` has coherence `setCoherence X`,
and the `(setCoherence X)`-neighbors in `frameCore X` of any `x ∈ frameCore X` span `E`. -/
theorem span_alphaNeighbors_frameCore_eq_top [FiniteDimensional ℝ E] {X : Finset E}
    (hX : IsGrassmannian ℝ (Subtype.val : X → E))
    (hnorth : ¬ Orthonormal ℝ (Subtype.val : X → E)) :
    setCoherence (frameCore X) = setCoherence X ∧
      ∀ x ∈ frameCore X,
        Submodule.span ℝ (alphaNeighbors (frameCore X) (setCoherence X) x : Set E) = ⊤ := by
  classical
  have hX_unit : ∀ y ∈ X, ‖y‖ = 1 := fun y hy ↦ hX.isUnitNormFrame.isUnitNorm.norm_eq ⟨y, hy⟩
  have hcoh_pos : 0 < setCoherence X := (setCoherence_pos_iff_not_orthonormal hX_unit).mpr hnorth
  obtain ⟨_, _, _, _, _, _, _, hcoh_core, _⟩ :=
    coreIter_preserves_grassmannian_of_pos hX hcoh_pos X.card
  rw [← frameCore_def] at hcoh_core
  refine ⟨hcoh_core, fun x hx ↦ ?_⟩
  by_contra hne
  have hdef : IsDeficient (frameCore X) x := by
    rw [isDeficient_iff, hcoh_core]
    exact hne
  have hcore_unit : ∀ y ∈ frameCore X, ‖y‖ = 1 := fun y hy ↦ hX_unit y (frameCore_subset X hy)
  have hiso : IsIsolable (frameCore X) x :=
    isIsolable_of_isDeficient hcore_unit (hcoh_core.symm ▸ hcoh_pos) hx hdef
  have hx_mem : x ∈ isolableVectors (frameCore X) := mem_isolableVectors_iff.mpr ⟨hx, hiso⟩
  rw [isolableVectors_frameCore_eq_empty] at hx_mem
  exact Finset.notMem_empty x hx_mem

/-- For a non-orthonormal Grassmannian finite set `X`, `frameCore X` contains at least
`finrank ℝ E + 1` vectors. -/
theorem finrank_add_one_le_card_frameCore [FiniteDimensional ℝ E] {X : Finset E}
    (hX : IsGrassmannian ℝ (Subtype.val : X → E))
    (hnorth : ¬ Orthonormal ℝ (Subtype.val : X → E)) :
    finrank ℝ E + 1 ≤ (frameCore X).card := by
  classical
  have hX_unit : ∀ y ∈ X, ‖y‖ = 1 := fun y hy ↦ hX.isUnitNormFrame.isUnitNorm.norm_eq ⟨y, hy⟩
  have hcoh_pos : 0 < setCoherence X := (setCoherence_pos_iff_not_orthonormal hX_unit).mpr hnorth
  obtain ⟨_, _, _, _, _, _, _, _, hcard_le⟩ :=
    coreIter_preserves_grassmannian_of_pos hX hcoh_pos X.card
  exact hcard_le

/-- Isolability is monotone downward under subset inclusion `Y ⊆ A` whenever
`setCoherence Y = setCoherence A`. -/
theorem isIsolable_mono_of_setCoherence_eq {Y A : Finset E} (hYA : Y ⊆ A)
    (hcoh : setCoherence Y = setCoherence A) {y : E} (hiso : IsIsolable A y) :
    IsIsolable Y y := by
  rw [isIsolable_iff] at hiso ⊢
  intro ε hε
  obtain ⟨y', hy'_norm, hy'_dist, hy'_lt⟩ := hiso ε hε
  refine ⟨y', hy'_norm, hy'_dist, fun z hz hzy ↦ ?_⟩
  rw [hcoh]
  exact hy'_lt z (hYA hz) hzy

/-- Every subset `Y ⊆ X` with `isolableVectors Y = ∅` and `setCoherence Y = setCoherence X` is
contained in `frameCore X`. -/
theorem subset_frameCore_of_isolableVectors_eq_empty {X Y : Finset E} (hYX : Y ⊆ X)
    (hiso : isolableVectors Y = ∅) (hcoh : setCoherence Y = setCoherence X) :
    Y ⊆ frameCore X := by
  have hk : ∀ k : ℕ, Y ⊆ coreIter X k := by
    intro k
    induction k with
    | zero => simpa only [coreIter_zero] using hYX
    | succ k ih =>
        intro y hy
        refine mem_coreIter_succ_iff.mpr ⟨ih hy, fun hy_iso ↦ ?_⟩
        have hcoh_k : setCoherence Y = setCoherence (coreIter X k) :=
          le_antisymm (setCoherence_subset_le ih)
            ((setCoherence_subset_le (coreIter_subset X k)).trans_eq hcoh.symm)
        have hiso_Y : IsIsolable Y y :=
          isIsolable_mono_of_setCoherence_eq ih hcoh_k (mem_isolableVectors_iff.mp hy_iso).2
        have hy_mem : y ∈ isolableVectors Y := mem_isolableVectors_iff.mpr ⟨hy, hiso_Y⟩
        rw [hiso] at hy_mem
        exact Finset.notMem_empty y hy_mem
  exact hk X.card

/-- Every equiangular tight frame `X` of cardinality at least `2` equals its own core
`frameCore X`. -/
theorem frameCore_eq_self_of_isETF [FiniteDimensional ℝ E] {X : Finset E}
    (hX : IsETF ℝ (Subtype.val : X → E)) (hcard : 2 ≤ X.card) :
    frameCore X = X := by
  classical
  have hXg : IsGrassmannian ℝ (Subtype.val : X → E) := hX.isGrassmannian
  rcases eq_or_lt_of_le (setCoherence_nonneg X) with hc0 | hcoh_pos
  · exact frameCore_eq_self_of_setCoherence_eq_zero hcard hc0.symm
  · by_contra hne
    have hiso_ne : (isolableVectors X).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have h1 : coreIter X 1 = coreIter X 0 := by
        rw [coreIter_succ, coreIter_zero, hemp, Finset.sdiff_empty]
      have hcore : frameCore X = X :=
        (coreIter_eq_of_eq_succ h1 (Nat.zero_le X.card)).trans (coreIter_zero X)
      exact hne hcore
    obtain ⟨x, hx⟩ := hiso_ne
    obtain ⟨hxX, hx_iso⟩ := mem_isolableVectors_iff.mp hx
    have hX_unit : ∀ y ∈ X, ‖y‖ = 1 := fun y hy ↦ hX.isUnitNorm.norm_eq ⟨y, hy⟩
    have hcoh_le : setCoherence X ≤ 1 := setCoherence_le_one hX_unit
    obtain ⟨x', hx'_norm, _, hx'_lt⟩ := isIsolable_iff_forall_mem_erase.mp hx_iso 1 zero_lt_one
    let X' : Finset E := insert x' (X.erase x)
    have hX'_unit : ∀ y ∈ X', ‖y‖ = 1 := fun y hy ↦ by
      rcases Finset.mem_insert.mp hy with rfl | hy_er
      · exact hx'_norm
      · exact hX_unit y (Finset.erase_subset x X hy_er)
    have hX'_card : X'.card = X.card :=
      insert_erase_card_eq_of_forall_norm_inner_lt hcoh_le hxX hx'_norm hx'_lt
    have hX'_coh_le : setCoherence X' ≤ setCoherence X := by
      refine (setCoherence_le_iff (setCoherence_nonneg X)).mpr fun a ha b hb hab ↦ ?_
      rcases Finset.mem_insert.mp ha with rfl | ha_er
      · have hb_er : b ∈ X.erase x := (Finset.mem_insert.mp hb).resolve_left hab.symm
        exact (hx'_lt b hb_er).le
      · rcases Finset.mem_insert.mp hb with rfl | hb_er
        · rw [norm_inner_symm]
          exact (hx'_lt a ha_er).le
        · exact norm_inner_le_setCoherence (Finset.erase_subset x X ha_er)
            (Finset.erase_subset x X hb_er) hab
    obtain ⟨hX'_grass, hX'_coh⟩ :=
      isGrassmannian_subtype_of_card_eq_of_setCoherence_le hXg hX'_unit hX'_card hX'_coh_le
    have hwelch_X : coherence ℝ (Subtype.val : X → E) = welchBound (Fintype.card X) (finrank ℝ E) :=
      (coherence_eq_welchBound_iff_isETF hX.isUnitNormFrame).mpr hX
    have hwelch_X' :
        coherence ℝ (Subtype.val : X' → E) = welchBound (Fintype.card X') (finrank ℝ E) := by
      rw [← setCoherence_def, hX'_coh, setCoherence_def, hwelch_X, Fintype.card_coe,
        Fintype.card_coe, hX'_card]
    have hX'_etf : IsETF ℝ (Subtype.val : X' → E) :=
      (coherence_eq_welchBound_iff_isETF hX'_grass.isUnitNormFrame).mp hwelch_X'
    have herase_ne : (X.erase x).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hxX]
      omega
    obtain ⟨y, hy⟩ := herase_ne
    have hx'_not : x' ∉ X.erase x :=
      not_mem_erase_of_forall_norm_inner_lt hcoh_le hx'_norm hx'_lt
    have hx'y : x' ≠ y := fun h ↦ hx'_not (h ▸ hy)
    have hx'_mem : x' ∈ X' := Finset.mem_insert_self x' _
    have hy_mem : y ∈ X' := Finset.mem_insert_of_mem hy
    have heq := hX'_etf.isEquiangular.forall_norm_inner_eq_coherence
      (i := ⟨x', hx'_mem⟩) (j := ⟨y, hy_mem⟩) (fun h ↦ hx'y (congrArg Subtype.val h))
    rw [← setCoherence_def, hX'_coh] at heq
    exact (hx'_lt y hy).ne heq

end CoreProperties

end Papers.arxiv_2202_07062
