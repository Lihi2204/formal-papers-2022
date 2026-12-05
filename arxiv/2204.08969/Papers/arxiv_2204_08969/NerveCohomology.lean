/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Voigt, "Couplings and primitives on
   topological spaces", arXiv:2204.08969 (v3), https://arxiv.org/abs/2204.08969. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.Cohomology
public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex
public import PaperLib.AlgebraicTopology.PersistentHomology.SimplicialFiltration
public import Papers.arxiv_2204_08969.Coupling

/-!
# Nerve Complex, Simplicial Cohomology, and Couplings

Formalizes Section 5 of Jürgen Voigt, *Couplings and primitives on topological
spaces* (`arXiv:2204.08969v3`), interpreting compatible couplings and primitives on an open cover
`𝒰` of a topological space `Ω` as `1`-cocycles and `0`-cochains of the nerve `N(𝒰)` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2204_08969.preNerveComplex` and `Papers.arxiv_2204_08969.nerveComplex`
* `Papers.arxiv_2204_08969.zeroCochainEquivPrimitive`,
  `Papers.arxiv_2204_08969.orderedCoboundary_zero_const`,
  `Papers.arxiv_2204_08969.const_mem_ker_orderedCoboundary_zero`
* `Papers.arxiv_2204_08969.nerveComplex_edgeCell`,
  `Papers.arxiv_2204_08969.nerveComplex_triangleCell`,
  `Papers.arxiv_2204_08969.couplingToOneCochain`,
  `Papers.arxiv_2204_08969.oneCochainToCoupling`,
  `Papers.arxiv_2204_08969.compatibleCouplingSubmodule`,
  `Papers.arxiv_2204_08969.compatibleCouplingEquivOneCocycle`
* `Papers.arxiv_2204_08969.isPrimitive_iff_orderedCoboundary_zero_eq`,
  `Papers.arxiv_2204_08969.isPrimitive_oneCochainToCoupling_iff`
* `Papers.arxiv_2204_08969.exists_primitive_iff_range_orderedCoboundary_eq_ker`,
  `Papers.arxiv_2204_08969.exists_primitive_iff_subsingleton_simplicialCohomology_one`,
  `Papers.arxiv_2204_08969.range_orderedCoboundary_eq_ker_of_simplyConnected`,
  `Papers.arxiv_2204_08969.subsingleton_simplicialCohomology_one_of_simplyConnected`, and in
  `Papers.arxiv_2204_08969`:
  `exists_linearOrder_subsingleton_simplicialCohomology_one_of_simplyConnected`,
  `subsingleton_orderedSimplicialCochainComplex_homology_one_of_simplyConnected`
* `Papers.arxiv_2204_08969.exists_nontrivial_simplicialCohomology_one_nerve_addCircle`,
  `Papers.arxiv_2204_08969.exists_nonzero_oneCocycle_nerve_euclideanSpace_fin_two`

## Source correspondence

*  (Section 5, nerve `N(\mathcal{U})`, cochain complex
  `\mathcal{C}^*(\mathcal{S}, \mathbb{K})`, triviality of `H^1`, and `1`-cocycle / `0`-cochain
  interpretation of compatible couplings and primitives): all declarations in this module.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_08969

noncomputable section

open AbstractSimplicialComplex

private lemma lo_ne {α : Type*} (inst : LinearOrder α) {a b : α} (h : inst.lt a b) : a ≠ b :=
  ne_of_lt h
private lemma lo_asymm {α : Type*} (inst : LinearOrder α) {a b : α}
    (h : inst.lt a b) (h' : inst.lt b a) : False := lt_asymm h h'
private lemma lo_trans {α : Type*} (inst : LinearOrder α) {a b c : α}
    (h₁ : inst.lt a b) (h₂ : inst.lt b c) : inst.lt a c := lt_trans h₁ h₂
private lemma lo_trichotomy {α : Type*} (inst : LinearOrder α) (a b : α) :
    inst.lt a b ∨ a = b ∨ inst.lt b a := lt_trichotomy a b
private lemma lo_lt_or_gt {α : Type*} (inst : LinearOrder α) {a b : α} (h : a ≠ b) :
    inst.lt a b ∨ inst.lt b a := lt_or_gt_of_ne h

/-! ### Nerve complex of an open cover -/

section Nerve

variable {Ω : Type*}

/-- The nerve precomplex `N(𝒰)` of an arbitrary family `𝒰 : Set (Set Ω)`. -/
abbrev preNerveComplex (𝒰 : Set (Set Ω)) : PreAbstractSimplicialComplex 𝒰 :=
  PreAbstractSimplicialComplex.nerve Set.univ (fun U : 𝒰 ↦ U.1)

/-- Characterization of simplices in `preNerveComplex 𝒰`. -/
@[grind =]
theorem mem_preNerveComplex_iff {𝒰 : Set (Set Ω)} {σ : Finset 𝒰} :
    σ ∈ preNerveComplex 𝒰 ↔ σ.Nonempty ∧ (⋂ U ∈ σ, U.1).Nonempty := by
  simp [preNerveComplex]

/-- The nerve `N(𝒰)` of a family `𝒰 : Set (Set Ω)` of nonempty sets. -/
abbrev nerveComplex (𝒰 : Set (Set Ω)) (h𝒰 : ∀ U ∈ 𝒰, U.Nonempty) :
    AbstractSimplicialComplex 𝒰 :=
  AbstractSimplicialComplex.nerve (fun U : 𝒰 ↦ U.1) (fun U ↦ h𝒰 U.1 U.2)

/-- Characterization of simplices in `nerveComplex 𝒰 h𝒰`. -/
@[grind =]
theorem mem_nerveComplex_iff {𝒰 : Set (Set Ω)} {h𝒰 : ∀ U ∈ 𝒰, U.Nonempty} {σ : Finset 𝒰} :
    σ ∈ nerveComplex 𝒰 h𝒰 ↔ σ.Nonempty ∧ (⋂ U ∈ σ, U.1).Nonempty :=
  Iff.rfl

/-- Underlying precomplex of `nerveComplex 𝒰 h𝒰` coincides with `preNerveComplex 𝒰`. -/
@[simp]
theorem toPreAbstractSimplicialComplex_nerveComplex (𝒰 : Set (Set Ω))
    (h𝒰 : ∀ U ∈ 𝒰, U.Nonempty) :
    (nerveComplex 𝒰 h𝒰).toPreAbstractSimplicialComplex = preNerveComplex 𝒰 := by
  ext σ; change σ ∈ nerveComplex 𝒰 h𝒰 ↔ σ ∈ preNerveComplex 𝒰
  rw [mem_nerveComplex_iff, mem_preNerveComplex_iff]

end Nerve

/-! ### Zero-cochains, nerve cells, and augmentation compatibility -/

section CellsAndZeroCochains

variable {Ω : Type*} {𝒰 : Set (Set Ω)} (h𝒰 : ∀ U ∈ 𝒰, U.Nonempty)

/-- Linear isomorphism identifying `0`-cochains on `nerveComplex 𝒰 h𝒰` with maps `𝒰 → K`. -/
def zeroCochainEquivPrimitive {K : Type*} [Ring K] [LinearOrder 𝒰] :
    (nerveComplex 𝒰 h𝒰).OrderedSimplicialCochain K 0 ≃ₗ[K] (𝒰 → K) where
  toFun f U := f (RealizationCell.vertex (nerveComplex 𝒰 h𝒰) U)
  invFun C c := C (c.vertexEmbedding 0)
  left_inv f := by
    ext c; change f (RealizationCell.vertex (nerveComplex 𝒰 h𝒰) (c.vertexEmbedding 0)) = f c
    rw [← c.eq_vertex]
  right_inv C := by
    ext U; change C ((RealizationCell.vertex (nerveComplex 𝒰 h𝒰) U).vertexEmbedding 0) = C U
    simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `zeroCochainEquivPrimitive`. -/
@[simp]
theorem zeroCochainEquivPrimitive_apply {K : Type*} [Ring K] [LinearOrder 𝒰]
    (f : (nerveComplex 𝒰 h𝒰).OrderedSimplicialCochain K 0) (U : 𝒰) :
    zeroCochainEquivPrimitive h𝒰 f U = f (RealizationCell.vertex (nerveComplex 𝒰 h𝒰) U) := by
  rfl

/-- Evaluation of `(zeroCochainEquivPrimitive).symm`. -/
@[simp]
theorem zeroCochainEquivPrimitive_symm_apply {K : Type*} [Ring K] [LinearOrder 𝒰] (C : 𝒰 → K)
    (c : (nerveComplex 𝒰 h𝒰).RealizationCell 0) :
    (zeroCochainEquivPrimitive h𝒰).symm C c = C (c.vertexEmbedding 0) := by
  rfl

/-- Constant `0`-cochains vanish under `δ⁰` (degree `-1` augmentation compatibility). -/
theorem orderedCoboundary_zero_const {K : Type*} [Ring K] [LinearOrder 𝒰] (c : K) :
    (nerveComplex 𝒰 h𝒰).orderedCoboundary K 0 (fun _ ↦ c) = 0 := by
  ext e; simp [orderedCoboundary_apply, Fin.sum_univ_two]

/-- Every constant `0`-cochain belongs to `ker δ⁰`. -/
theorem const_mem_ker_orderedCoboundary_zero {K : Type*} [Ring K] [LinearOrder 𝒰] (c : K) :
    (fun _ ↦ c) ∈ LinearMap.ker ((nerveComplex 𝒰 h𝒰).orderedCoboundary K 0) := by
  rw [LinearMap.mem_ker]; exact orderedCoboundary_zero_const h𝒰 c

/-- Ordered vertices of any `1`-cell in `nerveComplex 𝒰 h𝒰` have nonempty intersection. -/
theorem nerveComplex_edgeCell_inter_nonempty [LinearOrder 𝒰]
    (e : (nerveComplex 𝒰 h𝒰).RealizationCell 1) :
    ((e.vertexEmbedding 0).1 ∩ (e.vertexEmbedding 1).1).Nonempty := by
  obtain ⟨x, hx⟩ := (mem_nerveComplex_iff.mp e.1.2).2
  rw [Set.mem_iInter₂] at hx
  exact ⟨x, hx _ (e.vertexEmbedding_mem 0), hx _ (e.vertexEmbedding_mem 1)⟩

/-- Canonical `1`-cell of `nerveComplex 𝒰 h𝒰` spanned by distinct intersecting sets `U ≠ V`. -/
def nerveComplex_edgeCell {U V : 𝒰} (hUV_ne : U ≠ V) (hUV : (U.1 ∩ V.1).Nonempty) :
    (nerveComplex 𝒰 h𝒰).RealizationCell 1 :=
  ⟨⟨{U, V}, by
    refine mem_nerveComplex_iff.mpr ⟨Finset.insert_nonempty U {V}, ?_⟩
    rcases hUV with ⟨x, hxU, hxV⟩
    refine ⟨x, Set.mem_iInter₂.mpr fun W hW ↦ ?_⟩
    rcases Finset.mem_insert.mp hW with rfl | hW
    · exact hxU
    · rwa [Finset.mem_singleton.mp hW]⟩, Finset.card_pair hUV_ne⟩

/-- Underlying vertex finset of `nerveComplex_edgeCell`. -/
@[simp]
theorem nerveComplex_edgeCell_val {U V : 𝒰} (hUV_ne : U ≠ V) (hUV : (U.1 ∩ V.1).Nonempty) :
    (nerveComplex_edgeCell h𝒰 hUV_ne hUV).1.1 = {U, V} := by
  rfl

/-- Strict order of the two enumerated vertices of a `1`-cell in `nerveComplex 𝒰 h𝒰`. -/
theorem nerveComplex_edgeCell_vertexEmbedding_lt [inst : LinearOrder 𝒰]
    (e : (nerveComplex 𝒰 h𝒰).RealizationCell 1) :
    inst.lt (e.vertexEmbedding 0) (e.vertexEmbedding 1) :=
  e.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1)

private lemma edgeCell_vertexEmbedding_pair [inst : LinearOrder 𝒰] {U V : 𝒰}
    (hUV_lt : inst.lt U V) (hUV : (U.1 ∩ V.1).Nonempty) :
    let e := nerveComplex_edgeCell h𝒰 (lo_ne inst hUV_lt) hUV
    e.vertexEmbedding 0 = U ∧ e.vertexEmbedding 1 = V := by
  intro e
  have hlt := nerveComplex_edgeCell_vertexEmbedding_lt h𝒰 e
  have hv0 : e.vertexEmbedding 0 = U := by
    rcases Finset.mem_insert.mp (e.vertexEmbedding_mem 0) with h0 | h0
    · exact h0
    · rw [Finset.mem_singleton.mp h0] at hlt
      rcases Finset.mem_insert.mp (e.vertexEmbedding_mem 1) with h1 | h1
      · rw [h1] at hlt; exact (lo_asymm inst hUV_lt hlt).elim
      · rw [Finset.mem_singleton.mp h1] at hlt; exact (lo_asymm inst hlt hlt).elim
  have hv1 : e.vertexEmbedding 1 = V := by
    rw [hv0] at hlt
    rcases Finset.mem_insert.mp (e.vertexEmbedding_mem 1) with h1 | h1
    · rw [h1] at hlt; exact (lo_asymm inst hlt hlt).elim
    · exact Finset.mem_singleton.mp h1
  exact ⟨hv0, hv1⟩

/-- Zeroth vertex of `nerveComplex_edgeCell` when `U < V` in `inst`. -/
theorem nerveComplex_edgeCell_vertexEmbedding_zero [inst : LinearOrder 𝒰] {U V : 𝒰}
    (hUV_lt : inst.lt U V) (hUV : (U.1 ∩ V.1).Nonempty) :
    (nerveComplex_edgeCell h𝒰 (@ne_of_lt _ inst.toPreorder _ _ hUV_lt) hUV).vertexEmbedding 0 =
      U :=
  (edgeCell_vertexEmbedding_pair h𝒰 hUV_lt hUV).1

/-- First vertex of `nerveComplex_edgeCell` when `U < V` in `inst`. -/
theorem nerveComplex_edgeCell_vertexEmbedding_one [inst : LinearOrder 𝒰] {U V : 𝒰}
    (hUV_lt : inst.lt U V) (hUV : (U.1 ∩ V.1).Nonempty) :
    (nerveComplex_edgeCell h𝒰 (@ne_of_lt _ inst.toPreorder _ _ hUV_lt) hUV).vertexEmbedding 1 =
      V :=
  (edgeCell_vertexEmbedding_pair h𝒰 hUV_lt hUV).2

/-- Every `1`-cell of `nerveComplex 𝒰 h𝒰` equals `nerveComplex_edgeCell` on its ordered
vertices. -/
theorem nerveComplex_edgeCell_eq [inst : LinearOrder 𝒰]
    (e : (nerveComplex 𝒰 h𝒰).RealizationCell 1) :
    e = nerveComplex_edgeCell h𝒰
      (@ne_of_lt _ inst.toPreorder _ _ (nerveComplex_edgeCell_vertexEmbedding_lt h𝒰 e))
      (nerveComplex_edgeCell_inter_nonempty h𝒰 e) := by
  apply RealizationCell.ext
  rw [nerveComplex_edgeCell_val, ← e.image_vertexEmbedding]
  ext W; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> [exact Or.inl hi.symm; exact Or.inr hi.symm],
    fun h ↦ h.elim (fun h0 ↦ ⟨0, h0.symm⟩) (fun h1 ↦ ⟨1, h1.symm⟩)⟩

/-- Canonical `2`-cell of `nerveComplex 𝒰 h𝒰` spanned by three pairwise distinct sets with
nonempty triple intersection. -/
def nerveComplex_triangleCell {U V W : 𝒰} (hUV : U ≠ V) (hVW : V ≠ W) (hUW : U ≠ W)
    (hUVW : (U.1 ∩ V.1 ∩ W.1).Nonempty) : (nerveComplex 𝒰 h𝒰).RealizationCell 2 :=
  ⟨⟨{U, V, W}, by
    refine mem_nerveComplex_iff.mpr ⟨Finset.insert_nonempty U {V, W}, ?_⟩
    rcases hUVW with ⟨x, ⟨hxU, hxV⟩, hxW⟩
    refine ⟨x, Set.mem_iInter₂.mpr fun Z hZ ↦ ?_⟩
    rcases Finset.mem_insert.mp hZ with rfl | hZ
    · exact hxU
    · rcases Finset.mem_insert.mp hZ with rfl | hZ
      · exact hxV
      · rwa [Finset.mem_singleton.mp hZ]⟩, by
    rw [Finset.card_insert_of_notMem (by simp [hUV, hUW]), Finset.card_pair hVW]⟩

/-- Underlying vertex finset of `nerveComplex_triangleCell`. -/
@[simp]
theorem nerveComplex_triangleCell_val {U V W : 𝒰} (hUV : U ≠ V) (hVW : V ≠ W) (hUW : U ≠ W)
    (hUVW : (U.1 ∩ V.1 ∩ W.1).Nonempty) :
    (nerveComplex_triangleCell h𝒰 hUV hVW hUW hUVW).1.1 = {U, V, W} := by
  rfl

private lemma triangleCell_vertexEmbedding [inst : LinearOrder 𝒰] {U V W : 𝒰}
    (hUV : inst.lt U V) (hVW : inst.lt V W) (hUVW : (U.1 ∩ V.1 ∩ W.1).Nonempty) :
    let t := nerveComplex_triangleCell h𝒰 (lo_ne inst hUV) (lo_ne inst hVW)
      (lo_ne inst (lo_trans inst hUV hVW)) hUVW
    t.vertexEmbedding 0 = U ∧ t.vertexEmbedding 1 = V ∧ t.vertexEmbedding 2 = W := by
  intro t
  have h01 : inst.lt (t.vertexEmbedding 0) (t.vertexEmbedding 1) :=
    t.strictMono_vertexEmbedding (by decide : (0 : Fin 3) < 1)
  have h12 : inst.lt (t.vertexEmbedding 1) (t.vertexEmbedding 2) :=
    t.strictMono_vertexEmbedding (by decide : (1 : Fin 3) < 2)
  have hUW := lo_trans inst hUV hVW
  have hnotW : ∀ Z ∈ ({U, V, W} : Finset 𝒰), ¬ inst.lt W Z := by
    rintro Z hZ hWZ
    rcases Finset.mem_insert.mp hZ with rfl | hZ
    · exact lo_asymm inst hUW hWZ
    · rcases Finset.mem_insert.mp hZ with rfl | hZ
      · exact lo_asymm inst hVW hWZ
      · rw [Finset.mem_singleton.mp hZ] at hWZ; exact lo_asymm inst hWZ hWZ
  have hnotU : ∀ Z ∈ ({U, V, W} : Finset 𝒰), ¬ inst.lt Z U := by
    rintro Z hZ hZU
    rcases Finset.mem_insert.mp hZ with rfl | hZ
    · exact lo_asymm inst hZU hZU
    · rcases Finset.mem_insert.mp hZ with rfl | hZ
      · exact lo_asymm inst hUV hZU
      · rw [Finset.mem_singleton.mp hZ] at hZU; exact lo_asymm inst hUW hZU
  have hv1 : t.vertexEmbedding 1 = V := by
    rcases Finset.mem_insert.mp (t.vertexEmbedding_mem 1) with h1 | h1
    · exact (hnotU _ (t.vertexEmbedding_mem 0) (h1 ▸ h01)).elim
    · rcases Finset.mem_insert.mp h1 with h1 | h1
      · exact h1
      · exact (hnotW _ (t.vertexEmbedding_mem 2) (Finset.mem_singleton.mp h1 ▸ h12)).elim
  have hv0 : t.vertexEmbedding 0 = U := by
    rcases Finset.mem_insert.mp (t.vertexEmbedding_mem 0) with h0 | h0
    · exact h0
    · rcases Finset.mem_insert.mp h0 with h0 | h0
      · rw [h0, hv1] at h01; exact (lo_asymm inst h01 h01).elim
      · rw [Finset.mem_singleton.mp h0, hv1] at h01; exact (lo_asymm inst hVW h01).elim
  have hv2 : t.vertexEmbedding 2 = W := by
    rcases Finset.mem_insert.mp (t.vertexEmbedding_mem 2) with h2 | h2
    · rw [hv1, h2] at h12; exact (lo_asymm inst hUV h12).elim
    · rcases Finset.mem_insert.mp h2 with h2 | h2
      · rw [hv1, h2] at h12; exact (lo_asymm inst h12 h12).elim
      · exact Finset.mem_singleton.mp h2
  exact ⟨hv0, hv1, hv2⟩

end CellsAndZeroCochains

/-! ### Bridges between couplings and simplicial `1`-cochains -/

section CouplingCochainBridge

variable {Ω : Type*} {𝒰 : Set (Set Ω)} (h𝒰 : ∀ U ∈ 𝒰, U.Nonempty)

/-- `K`-linear map restricting a coupling `d` to a `1`-cochain via `e ↦ d(e₀, e₁)`. -/
def couplingToOneCochain {K : Type*} [Ring K] [LinearOrder 𝒰] :
    Coupling 𝒰 K →ₗ[K] (nerveComplex 𝒰 h𝒰).OrderedSimplicialCochain K 1 where
  toFun d e := d.eval (e.vertexEmbedding 0).2 (e.vertexEmbedding 1).2
    (nerveComplex_edgeCell_inter_nonempty h𝒰 e)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pointwise evaluation of `couplingToOneCochain`. -/
@[simp]
theorem couplingToOneCochain_apply {K : Type*} [Ring K] [LinearOrder 𝒰] (d : Coupling 𝒰 K)
    (e : (nerveComplex 𝒰 h𝒰).RealizationCell 1) :
    couplingToOneCochain h𝒰 d e =
      d.eval (e.vertexEmbedding 0).2 (e.vertexEmbedding 1).2
        (nerveComplex_edgeCell_inter_nonempty h𝒰 e) := by
  rfl

/-- Evaluation of `couplingToOneCochain` on `nerveComplex_edgeCell` for `U < V` in `inst`. -/
theorem couplingToOneCochain_edgeCell {K : Type*} [Ring K] [inst : LinearOrder 𝒰]
    (d : Coupling 𝒰 K) {U V : 𝒰} (hUV_lt : inst.lt U V) (hUV : (U.1 ∩ V.1).Nonempty) :
    couplingToOneCochain h𝒰 d
        (nerveComplex_edgeCell h𝒰 (@ne_of_lt _ inst.toPreorder _ _ hUV_lt) hUV) =
      d.eval U.2 V.2 hUV := by
  simp [couplingToOneCochain_apply, Coupling.eval_mk,
    nerveComplex_edgeCell_vertexEmbedding_zero h𝒰 hUV_lt hUV,
    nerveComplex_edgeCell_vertexEmbedding_one h𝒰 hUV_lt hUV]

/-- `K`-linear map extending an ordered `1`-cochain `g` antisymmetrically to a coupling. -/
def oneCochainToCoupling {K : Type*} [Ring K] [inst : LinearOrder 𝒰] :
    (nerveComplex 𝒰 h𝒰).OrderedSimplicialCochain K 1 →ₗ[K] Coupling 𝒰 K where
  toFun g p := by
    classical
    let U : 𝒰 := ⟨p.1.1, p.2.1⟩; let V : 𝒰 := ⟨p.1.2, p.2.2.1⟩
    exact if hUV : inst.lt U V then g (nerveComplex_edgeCell h𝒰 (lo_ne inst hUV) p.2.2.2)
      else if hVU : inst.lt V U then
        -g (nerveComplex_edgeCell h𝒰 (lo_ne inst hVU) (Set.inter_comm p.1.1 p.1.2 ▸ p.2.2.2))
      else 0
  map_add' g₁ g₂ := by ext p; dsimp only [Pi.add_apply]; split_ifs <;> [rfl; abel; simp]
  map_smul' r g := by
    ext p; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp [mul_neg]

/-- Evaluation of `oneCochainToCoupling` on an increasing pair `U < V` in `inst`. -/
theorem oneCochainToCoupling_apply_lt {K : Type*} [Ring K] [inst : LinearOrder 𝒰]
    (g : (nerveComplex 𝒰 h𝒰).OrderedSimplicialCochain K 1)
    {U V : 𝒰} (hUV_lt : inst.lt U V) (hUV : (U.1 ∩ V.1).Nonempty) :
    (oneCochainToCoupling h𝒰 g).eval U.2 V.2 hUV =
      g (nerveComplex_edgeCell h𝒰 (@ne_of_lt _ inst.toPreorder _ _ hUV_lt) hUV) := by
  rw [Coupling.eval_mk]; dsimp only [oneCochainToCoupling, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h1
  · rfl
  · exact (h1 hUV_lt).elim

/-- Evaluation of `oneCochainToCoupling` on a decreasing pair `V < U` in `inst`. -/
theorem oneCochainToCoupling_apply_gt {K : Type*} [Ring K] [inst : LinearOrder 𝒰]
    (g : (nerveComplex 𝒰 h𝒰).OrderedSimplicialCochain K 1)
    {U V : 𝒰} (hVU_lt : inst.lt V U) (hUV : (U.1 ∩ V.1).Nonempty) :
    (oneCochainToCoupling h𝒰 g).eval U.2 V.2 hUV =
      -g (nerveComplex_edgeCell h𝒰 (@ne_of_lt _ inst.toPreorder _ _ hVU_lt)
        (Set.inter_comm U.1 V.1 ▸ hUV)) := by
  rw [Coupling.eval_mk]; dsimp only [oneCochainToCoupling, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h1
  · exact (lo_asymm inst h1 hVU_lt).elim
  · rfl

/-- Diagonal vanishing of `oneCochainToCoupling`. -/
theorem oneCochainToCoupling_apply_self {K : Type*} [Ring K] [inst : LinearOrder 𝒰]
    (g : (nerveComplex 𝒰 h𝒰).OrderedSimplicialCochain K 1)
    (U : 𝒰) (hUU : (U.1 ∩ U.1).Nonempty) :
    (oneCochainToCoupling h𝒰 g).eval U.2 U.2 hUU = 0 := by
  classical
  rw [Coupling.eval_mk]; dsimp only [oneCochainToCoupling, LinearMap.coe_mk, AddHom.coe_mk]
  have hnot : ¬inst.lt ⟨U.1, U.2⟩ ⟨U.1, U.2⟩ := fun h ↦ lo_asymm inst h h
  rw [dite_eq_right_iff.mpr fun h ↦ (hnot h).elim, dite_eq_right_iff.mpr fun h ↦ (hnot h).elim]

private theorem oneCochainToCoupling_symm_eq_neg {K : Type*} [Ring K] [inst : LinearOrder 𝒰]
    (g : (nerveComplex 𝒰 h𝒰).OrderedSimplicialCochain K 1)
    {U V : 𝒰} (hUV : (U.1 ∩ V.1).Nonempty) (hVU : (V.1 ∩ U.1).Nonempty) :
    (oneCochainToCoupling h𝒰 g).eval U.2 V.2 hUV =
      -(oneCochainToCoupling h𝒰 g).eval V.2 U.2 hVU := by
  rcases lo_trichotomy inst U V with hlt | heq | hgt
  · rw [oneCochainToCoupling_apply_lt h𝒰 g hlt hUV, oneCochainToCoupling_apply_gt h𝒰 g hlt hVU,
      neg_neg]
  · subst heq; rw [oneCochainToCoupling_apply_self, neg_zero]
  · rw [oneCochainToCoupling_apply_gt h𝒰 g hgt hUV, oneCochainToCoupling_apply_lt h𝒰 g hgt hVU]

/-- `couplingToOneCochain` is a left inverse to `oneCochainToCoupling` on all `1`-cochains. -/
@[simp]
theorem couplingToOneCochain_oneCochainToCoupling {K : Type*} [Ring K] [inst : LinearOrder 𝒰]
    (g : (nerveComplex 𝒰 h𝒰).OrderedSimplicialCochain K 1) :
    couplingToOneCochain h𝒰 (oneCochainToCoupling h𝒰 g) = g := by
  ext e
  have hlt := nerveComplex_edgeCell_vertexEmbedding_lt h𝒰 e
  rw [couplingToOneCochain_apply, oneCochainToCoupling_apply_lt h𝒰 g hlt,
    ← nerveComplex_edgeCell_eq h𝒰 e]

/-- `oneCochainToCoupling` is a left inverse to `couplingToOneCochain` on compatible couplings. -/
theorem oneCochainToCoupling_couplingToOneCochain {K : Type*} [Ring K] [inst : LinearOrder 𝒰]
    {d : Coupling 𝒰 K} (hd : IsCompatibleCoupling 𝒰 d) :
    oneCochainToCoupling h𝒰 (couplingToOneCochain h𝒰 d) = d := by
  ext ⟨⟨A, B⟩, hA, hB, hAB⟩
  let U : 𝒰 := ⟨A, hA⟩; let V : 𝒰 := ⟨B, hB⟩
  change (oneCochainToCoupling h𝒰 (couplingToOneCochain h𝒰 d)).eval U.2 V.2 hAB = d.eval hA hB hAB
  rcases lo_trichotomy inst U V with hlt | heq | hgt
  · rw [oneCochainToCoupling_apply_lt h𝒰 _ hlt hAB, couplingToOneCochain_edgeCell h𝒰 d hlt hAB]
  · have hAB_eq : A = B := congrArg Subtype.val heq; subst hAB_eq
    exact (oneCochainToCoupling_apply_self h𝒰 _ U hAB).trans (hd.eval_diag_eq_zero hA hAB).symm
  · rw [oneCochainToCoupling_apply_gt h𝒰 _ hgt hAB, couplingToOneCochain_edgeCell h𝒰 d hgt,
      ← hd.eval_symm_eq_neg hA hB hAB]

/-- The `K`-submodule of compatible couplings in `Coupling 𝒰 K`. -/
def compatibleCouplingSubmodule (𝒰 : Set (Set Ω)) (K : Type*) [Ring K] :
    Submodule K (Coupling 𝒰 K) where
  carrier := {d | IsCompatibleCoupling 𝒰 d}
  zero_mem' := ⟨fun _ _ _ _ _ ↦ by simp, fun _ _ _ _ _ _ _ ↦ by simp⟩
  add_mem' hd₁ hd₂ := by
    refine ⟨fun U V hU hV hUV ↦ ?_, fun U V W hU hV hW hUVW ↦ ?_⟩
    · simp only [Pi.add_apply]
      rw [hd₁.symm_eq_neg hU hV hUV, hd₂.symm_eq_neg hU hV hUV, neg_add_rev, add_comm]
    · simp only [Pi.add_apply]; rw [hd₁.cocycle hU hV hW hUVW, hd₂.cocycle hU hV hW hUVW]; abel
  smul_mem' r d hd := by
    refine ⟨fun U V hU hV hUV ↦ ?_, fun U V W hU hV hW hUVW ↦ ?_⟩
    · simp [hd.symm_eq_neg hU hV hUV, mul_neg]
    · simp only [Pi.smul_apply, smul_eq_mul]; rw [hd.cocycle hU hV hW hUVW, mul_add]

/-- Membership characterization for `compatibleCouplingSubmodule`. -/
@[simp, grind =]
theorem mem_compatibleCouplingSubmodule_iff {K : Type*} [Ring K] {d : Coupling 𝒰 K} :
    d ∈ compatibleCouplingSubmodule 𝒰 K ↔ IsCompatibleCoupling 𝒰 d :=
  Iff.rfl

/-- `δ⁰ f` equals `couplingToOneCochain` applied to
`diffCoupling 𝒰 (zeroCochainEquivPrimitive h𝒰 f)`. -/
theorem orderedCoboundary_zero_eq_couplingToOneCochain_diffCoupling {K : Type*} [Ring K]
    [LinearOrder 𝒰] (f : (nerveComplex 𝒰 h𝒰).OrderedSimplicialCochain K 0) :
    (nerveComplex 𝒰 h𝒰).orderedCoboundary K 0 f =
      couplingToOneCochain h𝒰 (diffCoupling 𝒰 (zeroCochainEquivPrimitive h𝒰 f)) := by
  ext e
  rw [orderedCoboundary_apply, Fin.sum_univ_two, couplingToOneCochain_apply, Coupling.eval_mk,
    diffCoupling_apply]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul,
    zeroCochainEquivPrimitive_apply]
  have hf0 : e.face 0 = RealizationCell.vertex (nerveComplex 𝒰 h𝒰) (e.vertexEmbedding 1) := by
    rw [(e.face 0).eq_vertex, congrFun (RealizationCell.vertexEmbedding_face e 0) 0]; rfl
  have hf1 : e.face 1 = RealizationCell.vertex (nerveComplex 𝒰 h𝒰) (e.vertexEmbedding 0) := by
    rw [(e.face 1).eq_vertex, congrFun (RealizationCell.vertexEmbedding_face e 1) 0]; rfl
  rw [hf0, hf1, sub_eq_add_neg, add_comm]

private lemma coupling_eval_congr {Ω K : Type*} {𝒰 : Set (Set Ω)} (d : Coupling 𝒰 K)
    {U U' V V' : 𝒰} (hU : U = U') (hV : V = V')
    (hUV : (U.1 ∩ V.1).Nonempty) (hUV' : (U'.1 ∩ V'.1).Nonempty) :
    d.eval U.2 V.2 hUV = d.eval U'.2 V'.2 hUV' := by
  subst hU hV; rfl

/-- Every compatible coupling maps to a `1`-cocycle in `ker δ¹`. -/
theorem orderedCoboundary_one_couplingToOneCochain_eq_zero {K : Type*} [Ring K]
    [LinearOrder 𝒰] {d : Coupling 𝒰 K} (hd : IsCompatibleCoupling 𝒰 d) :
    (nerveComplex 𝒰 h𝒰).orderedCoboundary K 1 (couplingToOneCochain h𝒰 d) = 0 := by
  ext t
  rw [orderedCoboundary_apply, Fin.sum_univ_three]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul,
    Fin.val_two, Pi.zero_apply]
  have hneg1sq : (-1 : K) ^ 2 = 1 := by simp
  rw [hneg1sq, one_mul]
  obtain ⟨x, hx⟩ := (mem_nerveComplex_iff.mp t.1.2).2
  rw [Set.mem_iInter₂] at hx
  have h012 : ((t.vertexEmbedding 0).1 ∩ (t.vertexEmbedding 1).1 ∩
      (t.vertexEmbedding 2).1).Nonempty :=
    ⟨x, ⟨hx _ (t.vertexEmbedding_mem 0), hx _ (t.vertexEmbedding_mem 1)⟩,
      hx _ (t.vertexEmbedding_mem 2)⟩
  have hf0 : couplingToOneCochain h𝒰 d (t.face 0) =
      d.eval (t.vertexEmbedding 1).2 (t.vertexEmbedding 2).2
        (h012.mono (Set.inter_subset_inter_left _ Set.inter_subset_right)) := by
    rw [couplingToOneCochain_apply]
    exact coupling_eval_congr d
      (by rw [congrFun (RealizationCell.vertexEmbedding_face t 0) 0]; rfl)
      (by rw [congrFun (RealizationCell.vertexEmbedding_face t 0) 1]; rfl) _ _
  have hf1 : couplingToOneCochain h𝒰 d (t.face 1) =
      d.eval (t.vertexEmbedding 0).2 (t.vertexEmbedding 2).2
        (h012.mono (Set.inter_subset_inter_left _ Set.inter_subset_left)) := by
    rw [couplingToOneCochain_apply]
    exact coupling_eval_congr d
      (by rw [congrFun (RealizationCell.vertexEmbedding_face t 1) 0]; rfl)
      (by rw [congrFun (RealizationCell.vertexEmbedding_face t 1) 1]; rfl) _ _
  have hf2 : couplingToOneCochain h𝒰 d (t.face 2) =
      d.eval (t.vertexEmbedding 0).2 (t.vertexEmbedding 1).2
        (h012.mono Set.inter_subset_left) := by
    rw [couplingToOneCochain_apply]
    exact coupling_eval_congr d
      (by rw [congrFun (RealizationCell.vertexEmbedding_face t 2) 0]; rfl)
      (by rw [congrFun (RealizationCell.vertexEmbedding_face t 2) 1]; rfl) _ _
  rw [hf0, hf1, hf2, hd.eval_cocycle (t.vertexEmbedding 0).2 (t.vertexEmbedding 1).2
    (t.vertexEmbedding 2).2 h012]
  abel

private theorem oneCochainToCoupling_cocycle_of_lt {K : Type*} [Ring K] [inst : LinearOrder 𝒰]
    {g : (nerveComplex 𝒰 h𝒰).OrderedSimplicialCochain K 1}
    (hg : g ∈ LinearMap.ker ((nerveComplex 𝒰 h𝒰).orderedCoboundary K 1))
    {A B C : 𝒰} (hAB : inst.lt A B) (hBC : inst.lt B C) (hABC : (A.1 ∩ B.1 ∩ C.1).Nonempty) :
    (oneCochainToCoupling h𝒰 g).eval A.2 C.2
        (hABC.mono (Set.inter_subset_inter_left C.1 Set.inter_subset_left)) =
      (oneCochainToCoupling h𝒰 g).eval A.2 B.2 (hABC.mono Set.inter_subset_left) +
        (oneCochainToCoupling h𝒰 g).eval B.2 C.2
          (hABC.mono (Set.inter_subset_inter_left C.1 Set.inter_subset_right)) := by
  have hAC : inst.lt A C := lo_trans inst hAB hBC
  have hAB_int : (A.1 ∩ B.1).Nonempty := hABC.mono Set.inter_subset_left
  have hBC_int : (B.1 ∩ C.1).Nonempty :=
    hABC.mono (Set.inter_subset_inter_left C.1 Set.inter_subset_right)
  have hAC_int : (A.1 ∩ C.1).Nonempty :=
    hABC.mono (Set.inter_subset_inter_left C.1 Set.inter_subset_left)
  let t := nerveComplex_triangleCell h𝒰 (lo_ne inst hAB) (lo_ne inst hBC) (lo_ne inst hAC) hABC
  obtain ⟨ht0, ht1, ht2⟩ := triangleCell_vertexEmbedding h𝒰 hAB hBC hABC
  have face_eq : ∀ (j : Fin 3) {X Y : 𝒰} (hXY : inst.lt X Y)
      (hXY_int : (X.1 ∩ Y.1).Nonempty),
      (t.face j).vertexEmbedding 0 = X → (t.face j).vertexEmbedding 1 = Y →
      t.face j = nerveComplex_edgeCell h𝒰 (lo_ne inst hXY) hXY_int := by
    intro j X Y hXY hXY_int h0 h1
    apply RealizationCell.ext
    rw [← (t.face j).image_vertexEmbedding, nerveComplex_edgeCell_val]
    ext Z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨i, hi⟩ ↦ by
        fin_cases i
        · exact Or.inl (h0 ▸ hi.symm)
        · exact Or.inr (h1 ▸ hi.symm),
      fun h ↦ h.elim (fun hZ ↦ ⟨0, h0.trans hZ.symm⟩) (fun hZ ↦ ⟨1, h1.trans hZ.symm⟩)⟩
  have hf0 : t.face 0 = nerveComplex_edgeCell h𝒰 (lo_ne inst hBC) hBC_int :=
    face_eq 0 hBC hBC_int
      (by rw [congrFun (RealizationCell.vertexEmbedding_face t 0) 0]; exact ht1)
      (by rw [congrFun (RealizationCell.vertexEmbedding_face t 0) 1]; exact ht2)
  have hf1 : t.face 1 = nerveComplex_edgeCell h𝒰 (lo_ne inst hAC) hAC_int :=
    face_eq 1 hAC hAC_int
      (by rw [congrFun (RealizationCell.vertexEmbedding_face t 1) 0]; exact ht0)
      (by rw [congrFun (RealizationCell.vertexEmbedding_face t 1) 1]; exact ht2)
  have hf2 : t.face 2 = nerveComplex_edgeCell h𝒰 (lo_ne inst hAB) hAB_int :=
    face_eq 2 hAB hAB_int
      (by rw [congrFun (RealizationCell.vertexEmbedding_face t 2) 0]; exact ht0)
      (by rw [congrFun (RealizationCell.vertexEmbedding_face t 2) 1]; exact ht1)
  have hcob := congrFun (LinearMap.mem_ker.mp hg) t
  rw [orderedCoboundary_apply, Fin.sum_univ_three] at hcob
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul,
    Fin.val_two, Pi.zero_apply] at hcob
  have hneg1sq : (-1 : K) ^ 2 = 1 := by simp
  rw [hneg1sq, one_mul, hf0, hf1, hf2] at hcob
  rw [oneCochainToCoupling_apply_lt h𝒰 g hAC, oneCochainToCoupling_apply_lt h𝒰 g hAB,
    oneCochainToCoupling_apply_lt h𝒰 g hBC]
  calc
    g (nerveComplex_edgeCell h𝒰 (@ne_of_lt _ inst.toPreorder _ _ hAC) hAC_int)
        = g (nerveComplex_edgeCell h𝒰 (@ne_of_lt _ inst.toPreorder _ _ hAC) hAC_int) +
            (g (nerveComplex_edgeCell h𝒰 (lo_ne inst hBC) hBC_int) +
              -g (nerveComplex_edgeCell h𝒰 (lo_ne inst hAC) hAC_int) +
              g (nerveComplex_edgeCell h𝒰 (lo_ne inst hAB) hAB_int)) := by
          rw [hcob, add_zero]
    _ = _ := by abel

private theorem cocycle_swap_left {K : Type*} [Ring K] [inst : LinearOrder 𝒰]
    (g : (nerveComplex 𝒰 h𝒰).OrderedSimplicialCochain K 1) {A B C : 𝒰}
    {hAB : (A.1 ∩ B.1).Nonempty} {hBC : (B.1 ∩ C.1).Nonempty} {hAC : (A.1 ∩ C.1).Nonempty}
    (h : (oneCochainToCoupling h𝒰 g).eval A.2 C.2 hAC =
      (oneCochainToCoupling h𝒰 g).eval A.2 B.2 hAB +
        (oneCochainToCoupling h𝒰 g).eval B.2 C.2 hBC)
    (hBA : (B.1 ∩ A.1).Nonempty) :
    (oneCochainToCoupling h𝒰 g).eval B.2 C.2 hBC =
      (oneCochainToCoupling h𝒰 g).eval B.2 A.2 hBA +
        (oneCochainToCoupling h𝒰 g).eval A.2 C.2 hAC := by
  rw [oneCochainToCoupling_symm_eq_neg h𝒰 g hBA hAB, h]; abel

private theorem cocycle_swap_right {K : Type*} [Ring K] [inst : LinearOrder 𝒰]
    (g : (nerveComplex 𝒰 h𝒰).OrderedSimplicialCochain K 1) {A B C : 𝒰}
    {hAB : (A.1 ∩ B.1).Nonempty} {hBC : (B.1 ∩ C.1).Nonempty} {hAC : (A.1 ∩ C.1).Nonempty}
    (h : (oneCochainToCoupling h𝒰 g).eval A.2 C.2 hAC =
      (oneCochainToCoupling h𝒰 g).eval A.2 B.2 hAB +
        (oneCochainToCoupling h𝒰 g).eval B.2 C.2 hBC)
    (hCB : (C.1 ∩ B.1).Nonempty) :
    (oneCochainToCoupling h𝒰 g).eval A.2 B.2 hAB =
      (oneCochainToCoupling h𝒰 g).eval A.2 C.2 hAC +
        (oneCochainToCoupling h𝒰 g).eval C.2 B.2 hCB := by
  rw [oneCochainToCoupling_symm_eq_neg h𝒰 g hCB hBC, h]; abel

/-- Every `1`-cocycle `g ∈ ker δ¹` induces a compatible coupling via `oneCochainToCoupling`. -/
theorem isCompatibleCoupling_oneCochainToCoupling {K : Type*} [Ring K] [inst : LinearOrder 𝒰]
    {g : (nerveComplex 𝒰 h𝒰).OrderedSimplicialCochain K 1}
    (hg : g ∈ LinearMap.ker ((nerveComplex 𝒰 h𝒰).orderedCoboundary K 1)) :
    IsCompatibleCoupling 𝒰 (oneCochainToCoupling h𝒰 g) := by
  refine ⟨fun U V hU hV hUV ↦ oneCochainToCoupling_symm_eq_neg h𝒰 g (U := ⟨U, hU⟩)
    (V := ⟨V, hV⟩) hUV (Set.inter_comm U V ▸ hUV), fun U V W hU hV hW hUVW ↦ ?_⟩
  let A : 𝒰 := ⟨U, hU⟩; let B : 𝒰 := ⟨V, hV⟩; let C : 𝒰 := ⟨W, hW⟩
  let w := hUVW.choose; have hw := hUVW.choose_spec
  have hAC' : (A.1 ∩ C.1).Nonempty := ⟨w, hw.1.1, hw.2⟩
  have hAB' : (A.1 ∩ B.1).Nonempty := ⟨w, hw.1.1, hw.1.2⟩
  have hBC' : (B.1 ∩ C.1).Nonempty := ⟨w, hw.1.2, hw.2⟩
  have hBA' : (B.1 ∩ A.1).Nonempty := ⟨w, hw.1.2, hw.1.1⟩
  change (oneCochainToCoupling h𝒰 g).eval A.2 C.2 hAC' =
    (oneCochainToCoupling h𝒰 g).eval A.2 B.2 hAB' +
      (oneCochainToCoupling h𝒰 g).eval B.2 C.2 hBC'
  by_cases hAB_eq : A = B
  · have hUV_eq : U = V := congrArg Subtype.val hAB_eq
    subst hUV_eq; rw [oneCochainToCoupling_apply_self, zero_add]
  by_cases hBC_eq : B = C
  · have hVW_eq : V = W := congrArg Subtype.val hBC_eq
    subst hVW_eq; rw [oneCochainToCoupling_apply_self, add_zero]
  by_cases hAC_eq : A = C
  · have hUW_eq : U = W := congrArg Subtype.val hAC_eq
    subst hUW_eq
    rw [oneCochainToCoupling_apply_self, oneCochainToCoupling_symm_eq_neg h𝒰 g hAB' hBA',
      neg_add_cancel]
  rcases lo_lt_or_gt inst hAB_eq with hAB | hBA <;>
    rcases lo_lt_or_gt inst hBC_eq with hBC | hCB
  · exact oneCochainToCoupling_cocycle_of_lt h𝒰 hg hAB hBC hUVW
  · rcases lo_lt_or_gt inst hAC_eq with hAC | hCA
    · exact cocycle_swap_right h𝒰 g
        (oneCochainToCoupling_cocycle_of_lt h𝒰 hg hAC hCB ⟨w, ⟨hw.1.1, hw.2⟩, hw.1.2⟩) hBC'
    · exact cocycle_swap_right h𝒰 g
        (cocycle_swap_left h𝒰 g
          (oneCochainToCoupling_cocycle_of_lt h𝒰 hg hCA hAB ⟨w, ⟨hw.2, hw.1.1⟩, hw.1.2⟩) hAC')
        hBC'
  · rcases lo_lt_or_gt inst hAC_eq with hAC | hCA
    · exact cocycle_swap_left h𝒰 g
        (oneCochainToCoupling_cocycle_of_lt h𝒰 hg hBA hAC ⟨w, ⟨hw.1.2, hw.1.1⟩, hw.2⟩) hAB'
    · exact cocycle_swap_left h𝒰 g
        (cocycle_swap_right h𝒰 g
          (oneCochainToCoupling_cocycle_of_lt h𝒰 hg hBC hCA ⟨w, ⟨hw.1.2, hw.2⟩, hw.1.1⟩) hAC')
        hAB'
  · exact cocycle_swap_left h𝒰 g
      (cocycle_swap_right h𝒰 g
        (cocycle_swap_left h𝒰 g
          (oneCochainToCoupling_cocycle_of_lt h𝒰 hg hCB hBA ⟨w, ⟨hw.2, hw.1.2⟩, hw.1.1⟩) hBC')
        hAC')
      hAB'

/-- Canonical `K`-linear isomorphism between compatible couplings and `1`-cocycles in `ker δ¹`. -/
def compatibleCouplingEquivOneCocycle {K : Type*} [Ring K] [LinearOrder 𝒰] :
    compatibleCouplingSubmodule 𝒰 K ≃ₗ[K]
      LinearMap.ker ((nerveComplex 𝒰 h𝒰).orderedCoboundary K 1) where
  toFun d := ⟨couplingToOneCochain h𝒰 d.1,
    LinearMap.mem_ker.mpr (orderedCoboundary_one_couplingToOneCochain_eq_zero h𝒰 d.2)⟩
  invFun g := ⟨oneCochainToCoupling h𝒰 g.1, isCompatibleCoupling_oneCochainToCoupling h𝒰 g.2⟩
  left_inv d := Subtype.ext (oneCochainToCoupling_couplingToOneCochain h𝒰 d.2)
  right_inv g := Subtype.ext (couplingToOneCochain_oneCochainToCoupling h𝒰 g.1)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- Evaluation of `compatibleCouplingEquivOneCocycle`. -/
@[simp]
theorem compatibleCouplingEquivOneCocycle_apply {K : Type*} [Ring K] [LinearOrder 𝒰]
    (d : compatibleCouplingSubmodule 𝒰 K) :
    (compatibleCouplingEquivOneCocycle h𝒰 d).1 = couplingToOneCochain h𝒰 d.1 := by rfl

/-- Evaluation of `(compatibleCouplingEquivOneCocycle).symm`. -/
@[simp]
theorem compatibleCouplingEquivOneCocycle_symm_apply {K : Type*} [Ring K] [LinearOrder 𝒰]
    (g : LinearMap.ker ((nerveComplex 𝒰 h𝒰).orderedCoboundary K 1)) :
    ((compatibleCouplingEquivOneCocycle h𝒰).symm g).1 = oneCochainToCoupling h𝒰 g.1 := by rfl

/-- A map `C : 𝒰 → K` is a primitive of a compatible coupling `d` iff
`δ⁰ ((zeroCochainEquivPrimitive h𝒰).symm C) = couplingToOneCochain h𝒰 d`. -/
theorem isPrimitive_iff_orderedCoboundary_zero_eq {K : Type*} [Ring K] [LinearOrder 𝒰]
    {d : Coupling 𝒰 K} (hd : IsCompatibleCoupling 𝒰 d) (C : 𝒰 → K) :
    IsPrimitive 𝒰 d C ↔
      (nerveComplex 𝒰 h𝒰).orderedCoboundary K 0 ((zeroCochainEquivPrimitive h𝒰).symm C) =
        couplingToOneCochain h𝒰 d := by
  rw [orderedCoboundary_zero_eq_couplingToOneCochain_diffCoupling, LinearEquiv.apply_symm_apply]
  refine ⟨fun hC ↦ by rw [hC.eq_diffCoupling], fun heq ↦ ?_⟩
  have hdiff := congrArg (oneCochainToCoupling h𝒰) heq
  rw [oneCochainToCoupling_couplingToOneCochain h𝒰 (isCompatibleCoupling_diffCoupling 𝒰 C),
    oneCochainToCoupling_couplingToOneCochain h𝒰 hd] at hdiff
  rw [← hdiff]; exact isPrimitive_diffCoupling 𝒰 C

/-- `f` solves `δ⁰ f = g` for a `1`-cocycle `g` iff `zeroCochainEquivPrimitive h𝒰 f` is a
primitive of `oneCochainToCoupling h𝒰 g`. -/
theorem isPrimitive_oneCochainToCoupling_iff {K : Type*} [Ring K] [LinearOrder 𝒰]
    {g : (nerveComplex 𝒰 h𝒰).OrderedSimplicialCochain K 1}
    (hg : g ∈ LinearMap.ker ((nerveComplex 𝒰 h𝒰).orderedCoboundary K 1))
    (f : (nerveComplex 𝒰 h𝒰).OrderedSimplicialCochain K 0) :
    IsPrimitive 𝒰 (oneCochainToCoupling h𝒰 g) (zeroCochainEquivPrimitive h𝒰 f) ↔
      (nerveComplex 𝒰 h𝒰).orderedCoboundary K 0 f = g := by
  simpa using isPrimitive_iff_orderedCoboundary_zero_eq h𝒰
    (isCompatibleCoupling_oneCochainToCoupling h𝒰 hg) (zeroCochainEquivPrimitive h𝒰 f)

end CouplingCochainBridge

/-! ### Cohomology triviality and equivalence with Theorem 1.1 -/

section CohomologyEquivalence

section

variable {Ω : Type*} {𝒰 : Set (Set Ω)} (h𝒰 : ∀ U ∈ 𝒰, U.Nonempty) [LinearOrder 𝒰]

/-- `H^1(N(𝒰); K)` is trivial if and only if `im δ⁰ = ker δ¹`. -/
theorem subsingleton_simplicialCohomology_one_iff_range_eq_ker {K : Type*} [Ring K] :
    Subsingleton ((nerveComplex 𝒰 h𝒰).SimplicialCohomology K 1) ↔
      LinearMap.range ((nerveComplex 𝒰 h𝒰).orderedCoboundary K 0) =
        LinearMap.ker ((nerveComplex 𝒰 h𝒰).orderedCoboundary K 1) := by
  have hle := (nerveComplex 𝒰 h𝒰).range_orderedInCoboundary_le_ker_orderedCoboundary K 1
  rw [Submodule.Quotient.subsingleton_iff]
  constructor
  · intro htop
    refine le_antisymm hle fun g hg ↦ ?_
    have hmem : (⟨g, hg⟩ : LinearMap.ker ((nerveComplex 𝒰 h𝒰).orderedCoboundary K 1)) ∈
        (LinearMap.range ((nerveComplex 𝒰 h𝒰).orderedInCoboundary K 1)).comap
          (LinearMap.ker ((nerveComplex 𝒰 h𝒰).orderedCoboundary K 1)).subtype := by
      rw [htop]; exact Submodule.mem_top
    rw [Submodule.mem_comap, Submodule.coe_subtype, orderedInCoboundary_succ] at hmem; exact hmem
  · intro heq; rw [eq_top_iff]; rintro ⟨g, hg⟩ _
    rw [Submodule.mem_comap, Submodule.coe_subtype, orderedInCoboundary_succ]
    change g ∈ LinearMap.range ((nerveComplex 𝒰 h𝒰).orderedCoboundary K 0); rw [heq]; exact hg

/-- Every compatible coupling on `𝒰` admits a primitive if and only if `im δ⁰ = ker δ¹`. -/
theorem exists_primitive_iff_range_orderedCoboundary_eq_ker {K : Type*} [Ring K] :
    (∀ d : Coupling 𝒰 K, IsCompatibleCoupling 𝒰 d → ∃ C : 𝒰 → K, IsPrimitive 𝒰 d C) ↔
      LinearMap.range ((nerveComplex 𝒰 h𝒰).orderedCoboundary K 0) =
        LinearMap.ker ((nerveComplex 𝒰 h𝒰).orderedCoboundary K 1) := by
  constructor
  · intro hprim
    refine le_antisymm
      ((nerveComplex 𝒰 h𝒰).range_orderedInCoboundary_le_ker_orderedCoboundary K 1)
      fun g hg ↦ ?_
    obtain ⟨C, hC⟩ := hprim (oneCochainToCoupling h𝒰 g)
      (isCompatibleCoupling_oneCochainToCoupling h𝒰 hg)
    refine ⟨(zeroCochainEquivPrimitive h𝒰).symm C, ?_⟩
    rw [← isPrimitive_oneCochainToCoupling_iff h𝒰 hg]; simpa using hC
  · intro heq d hd
    have hg : couplingToOneCochain h𝒰 d ∈
        LinearMap.ker ((nerveComplex 𝒰 h𝒰).orderedCoboundary K 1) :=
      LinearMap.mem_ker.mpr (orderedCoboundary_one_couplingToOneCochain_eq_zero h𝒰 hd)
    rw [← heq, LinearMap.mem_range] at hg
    obtain ⟨f, hf⟩ := hg
    refine ⟨zeroCochainEquivPrimitive h𝒰 f, ?_⟩
    rw [isPrimitive_iff_orderedCoboundary_zero_eq h𝒰 hd]; simpa using hf

/-- Every compatible coupling on `𝒰` admits a primitive iff `H^1(N(𝒰); K)` is trivial. -/
theorem exists_primitive_iff_subsingleton_simplicialCohomology_one {K : Type*} [Ring K] :
    (∀ d : Coupling 𝒰 K, IsCompatibleCoupling 𝒰 d → ∃ C : 𝒰 → K, IsPrimitive 𝒰 d C) ↔
      Subsingleton ((nerveComplex 𝒰 h𝒰).SimplicialCohomology K 1) :=
  (exists_primitive_iff_range_orderedCoboundary_eq_ker h𝒰).trans
    (subsingleton_simplicialCohomology_one_iff_range_eq_ker h𝒰).symm

end

/-- For every path-connected open cover `𝒰` of a simply connected space `Ω` and every total order
on `𝒰`, `im δ⁰ = ker δ¹` on `nerveComplex 𝒰`. -/
theorem range_orderedCoboundary_eq_ker_of_simplyConnected {Ω : Type*} [TopologicalSpace Ω]
    [SimplyConnectedSpace Ω] {K : Type*} [Ring K] {𝒰 : Set (Set Ω)}
    (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_pc : ∀ U ∈ 𝒰, IsPathConnected U)
    (h𝒰_cov : ⋃₀ 𝒰 = Set.univ) [LinearOrder 𝒰] :
    LinearMap.range
        ((nerveComplex 𝒰 fun U hU ↦ (h𝒰_pc U hU).nonempty).orderedCoboundary K 0) =
      LinearMap.ker
        ((nerveComplex 𝒰 fun U hU ↦ (h𝒰_pc U hU).nonempty).orderedCoboundary K 1) :=
  (exists_primitive_iff_range_orderedCoboundary_eq_ker
      (fun U hU ↦ (h𝒰_pc U hU).nonempty)).mp fun _ hd ↦
    exists_primitive_of_simplyConnected h𝒰_open h𝒰_pc h𝒰_cov hd

/-- For every path-connected open cover `𝒰` of a simply connected space `Ω` and every total order
on `𝒰`, `H^1(N(𝒰); K)` is trivial. -/
theorem subsingleton_simplicialCohomology_one_of_simplyConnected {Ω : Type*} [TopologicalSpace Ω]
    [SimplyConnectedSpace Ω] {K : Type*} [Ring K] {𝒰 : Set (Set Ω)}
    (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_pc : ∀ U ∈ 𝒰, IsPathConnected U)
    (h𝒰_cov : ⋃₀ 𝒰 = Set.univ) [LinearOrder 𝒰] :
    Subsingleton
      ((nerveComplex 𝒰 fun U hU ↦ (h𝒰_pc U hU).nonempty).SimplicialCohomology K 1) :=
  (subsingleton_simplicialCohomology_one_iff_range_eq_ker
      (fun U hU ↦ (h𝒰_pc U hU).nonempty)).mpr
    (range_orderedCoboundary_eq_ker_of_simplyConnected h𝒰_open h𝒰_pc h𝒰_cov)

/-- Order-free formulation via well-ordering; all linear orders yield isomorphic `H^1` by
`AbstractSimplicialComplex.cohomologyEquivOfLinearOrder`. -/
theorem exists_linearOrder_subsingleton_simplicialCohomology_one_of_simplyConnected
    {Ω : Type*} [TopologicalSpace Ω] [SimplyConnectedSpace Ω] {K : Type*} [Ring K]
    {𝒰 : Set (Set Ω)} (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_pc : ∀ U ∈ 𝒰, IsPathConnected U)
    (h𝒰_cov : ⋃₀ 𝒰 = Set.univ) :
    ∃ _ : LinearOrder 𝒰,
      Subsingleton
        ((nerveComplex 𝒰 fun U hU ↦ (h𝒰_pc U hU).nonempty).SimplicialCohomology K 1) := by
  classical
  let inst : LinearOrder 𝒰 := linearOrderOfSTO WellOrderingRel
  exact ⟨inst, @subsingleton_simplicialCohomology_one_of_simplyConnected _ _ _ K _ _
    h𝒰_open h𝒰_pc h𝒰_cov inst⟩

/-- Categorical cochain-complex formulation: for every path-connected open cover `𝒰` of a simply
connected space `Ω` and every total order on `𝒰`, the degree-`1` homology of
`(nerveComplex 𝒰 _).orderedSimplicialCochainComplex K` is trivial. -/
theorem subsingleton_orderedSimplicialCochainComplex_homology_one_of_simplyConnected
    {Ω : Type*} [TopologicalSpace Ω] [SimplyConnectedSpace Ω] {K : Type*} [Ring K]
    {𝒰 : Set (Set Ω)} (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_pc : ∀ U ∈ 𝒰, IsPathConnected U)
    (h𝒰_cov : ⋃₀ 𝒰 = Set.univ) [LinearOrder 𝒰] :
    Subsingleton
      (((nerveComplex 𝒰 fun U hU ↦
        (h𝒰_pc U hU).nonempty).orderedSimplicialCochainComplex K).homology 1) := by
  have hsub := subsingleton_simplicialCohomology_one_of_simplyConnected
    (K := K) h𝒰_open h𝒰_pc h𝒰_cov
  exact @Equiv.subsingleton _ _
    ((nerveComplex 𝒰 fun U hU ↦ (h𝒰_pc U hU).nonempty).simplicialCohomologyIsoHomology
      K 1).toLinearEquiv.symm.toEquiv hsub

end CohomologyEquivalence

/-! ### Sharpness on the circle and two-dimensional Euclidean witness -/

section SharpnessAndWitnesses

/-- **Sharpness of simple connectedness in cohomology.** On `AddCircle (1 : ℝ)`, there exist a
path-connected open cover `𝒰`, a linear order on `𝒰`, and a `1`-cocycle not in `im δ⁰`, giving
`Nontrivial (H^1(N(𝒰); ℝ))`. -/
theorem exists_nontrivial_simplicialCohomology_one_nerve_addCircle :
    ∃ (𝒰 : Set (Set (AddCircle (1 : ℝ))))
      (_ : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_pc : ∀ U ∈ 𝒰, IsPathConnected U)
      (_ : ⋃₀ 𝒰 = Set.univ) (inst : LinearOrder 𝒰),
      let _ := inst
      let h𝒰_ne : ∀ U ∈ 𝒰, U.Nonempty := fun U hU ↦ (h𝒰_pc U hU).nonempty
      (∃ g : (nerveComplex 𝒰 h𝒰_ne).OrderedSimplicialCochain ℝ 1,
        g ∈ LinearMap.ker ((nerveComplex 𝒰 h𝒰_ne).orderedCoboundary ℝ 1) ∧
          g ∉ LinearMap.range ((nerveComplex 𝒰 h𝒰_ne).orderedCoboundary ℝ 0)) ∧
        Nontrivial ((nerveComplex 𝒰 h𝒰_ne).SimplicialCohomology ℝ 1) := by
  classical
  obtain ⟨𝒰, d, h𝒰_open, h𝒰_pc, h𝒰_cov, hd, hno_prim⟩ :=
    exists_compatibleCoupling_not_exists_primitive_addCircle
  let inst : LinearOrder 𝒰 := linearOrderOfSTO WellOrderingRel
  let h𝒰_ne : ∀ U ∈ 𝒰, U.Nonempty := fun U hU ↦ (h𝒰_pc U hU).nonempty
  refine ⟨𝒰, h𝒰_open, h𝒰_pc, h𝒰_cov, inst, ?_, ?_⟩
  · refine ⟨couplingToOneCochain h𝒰_ne d,
      LinearMap.mem_ker.mpr (orderedCoboundary_one_couplingToOneCochain_eq_zero h𝒰_ne hd), ?_⟩
    rintro ⟨f, hf⟩
    exact hno_prim ⟨zeroCochainEquivPrimitive h𝒰_ne f,
      (isPrimitive_iff_orderedCoboundary_zero_eq h𝒰_ne hd _).mpr (by simpa using hf)⟩
  · refine not_subsingleton_iff_nontrivial.mp fun hsub ↦ ?_
    exact hno_prim
      (((exists_primitive_iff_subsingleton_simplicialCohomology_one h𝒰_ne).mpr hsub) d hd)

/-- **Two-dimensional Euclidean nerve witness.** Explicit 3-set path-connected open cover of
`EuclideanSpace ℝ (Fin 2)` with nonempty triple intersection and nonzero `1`-cocycle `δ⁰ f`. -/
theorem exists_nonzero_oneCocycle_nerve_euclideanSpace_fin_two :
    ∃ (U₁ U₂ U₃ : Set (EuclideanSpace ℝ (Fin 2)))
      (_ : U₁ ≠ U₂) (_ : U₁ ≠ U₃) (_ : U₂ ≠ U₃)
      (_ : ∀ U ∈ ({U₁, U₂, U₃} : Set (Set (EuclideanSpace ℝ (Fin 2)))), IsOpen U)
      (h𝒰_pc : ∀ U ∈ ({U₁, U₂, U₃} : Set (Set (EuclideanSpace ℝ (Fin 2)))), IsPathConnected U)
      (_ : ⋃₀ ({U₁, U₂, U₃} : Set (Set (EuclideanSpace ℝ (Fin 2)))) = Set.univ)
      (_ : (U₁ ∩ U₂ ∩ U₃).Nonempty)
      (inst : LinearOrder ({U₁, U₂, U₃} : Set (Set (EuclideanSpace ℝ (Fin 2))))),
      let _ := inst
      let h𝒰_ne : ∀ U ∈ ({U₁, U₂, U₃} : Set (Set (EuclideanSpace ℝ (Fin 2)))), U.Nonempty :=
        fun U hU ↦ (h𝒰_pc U hU).nonempty
      Nonempty ((nerveComplex {U₁, U₂, U₃} h𝒰_ne).RealizationCell 2) ∧
      ∃ (f : (nerveComplex {U₁, U₂, U₃} h𝒰_ne).OrderedSimplicialCochain ℝ 0)
        (g : (nerveComplex {U₁, U₂, U₃} h𝒰_ne).OrderedSimplicialCochain ℝ 1),
        g ≠ 0 ∧
        g ∈ LinearMap.ker ((nerveComplex {U₁, U₂, U₃} h𝒰_ne).orderedCoboundary ℝ 1) ∧
        (nerveComplex {U₁, U₂, U₃} h𝒰_ne).orderedCoboundary ℝ 0 f = g := by
  classical
  let proj0 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let proj1 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  let U₁ : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 < 2}
  let U₂ : Set (EuclideanSpace ℝ (Fin 2)) := {x | -2 < x 0}
  let U₃ : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 < 1}
  let 𝒰 : Set (Set (EuclideanSpace ℝ (Fin 2))) := {U₁, U₂, U₃}
  have h12 : U₁ ≠ U₂ := by
    intro h
    let p : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (3 : ℝ)
    have hp0 : p 0 = 3 := by simp [p]
    have hp2 : p ∈ U₂ := by change -2 < p 0; linarith
    have hp1 : p ∉ U₁ := by change ¬p 0 < 2; linarith
    exact hp1 (h.symm ▸ hp2)
  have h13 : U₁ ≠ U₃ := by
    intro h
    let p : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (3 : ℝ)
    have hp0 : p 0 = 3 := by simp [p]
    have hp1' : p 1 = 0 := by simp [p]
    have hp3 : p ∈ U₃ := by change p 1 < 1; linarith
    have hp1 : p ∉ U₁ := by change ¬p 0 < 2; linarith
    exact hp1 (h.symm ▸ hp3)
  have h23 : U₂ ≠ U₃ := by
    intro h
    let p : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (-3 : ℝ)
    have hp0 : p 0 = -3 := by simp [p]
    have hp1' : p 1 = 0 := by simp [p]
    have hp3 : p ∈ U₃ := by change p 1 < 1; linarith
    have hp2 : p ∉ U₂ := by change ¬(-2 < p 0); linarith
    exact hp2 (h.symm ▸ hp3)
  have h𝒰_open : ∀ U ∈ 𝒰, IsOpen U := by
    rintro U (rfl | rfl | rfl)
    exacts [isOpen_lt proj0.continuous continuous_const,
      isOpen_lt continuous_const proj0.continuous,
      isOpen_lt proj1.continuous continuous_const]
  have h0_1 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ U₁ := by simp [U₁]
  have h0_2 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ U₂ := by simp [U₂]
  have h0_3 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ U₃ := by simp [U₃]
  have h𝒰_pc : ∀ U ∈ 𝒰, IsPathConnected U := by
    rintro U (rfl | rfl | rfl)
    · exact ((convex_Iio (2 : ℝ)).linear_preimage
        (EuclideanSpace.projₗ (𝕜 := ℝ) (ι := Fin 2) 0)).isPathConnected ⟨0, h0_1⟩
    · exact ((convex_Ioi (-2 : ℝ)).linear_preimage
        (EuclideanSpace.projₗ (𝕜 := ℝ) (ι := Fin 2) 0)).isPathConnected ⟨0, h0_2⟩
    · exact ((convex_Iio (1 : ℝ)).linear_preimage
        (EuclideanSpace.projₗ (𝕜 := ℝ) (ι := Fin 2) 1)).isPathConnected ⟨0, h0_3⟩
  have h𝒰_cov : ⋃₀ 𝒰 = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ Set.mem_sUnion.mpr ?_
    rcases lt_or_ge (x 0) 2 with hx | hx
    · exact ⟨U₁, Or.inl rfl, hx⟩
    · exact ⟨U₂, Or.inr (Or.inl rfl), by change -2 < x 0; linarith⟩
  have h123 : (U₁ ∩ U₂ ∩ U₃).Nonempty := ⟨0, ⟨h0_1, h0_2⟩, h0_3⟩
  let inst : LinearOrder 𝒰 := linearOrderOfSTO WellOrderingRel
  let h𝒰_ne : ∀ U ∈ 𝒰, U.Nonempty := fun U hU ↦ (h𝒰_pc U hU).nonempty
  refine ⟨U₁, U₂, U₃, h12, h13, h23, h𝒰_open, h𝒰_pc, h𝒰_cov, h123, inst, ?_, ?_⟩
  · exact ⟨nerveComplex_triangleCell h𝒰_ne (U := ⟨U₁, Or.inl rfl⟩)
      (V := ⟨U₂, Or.inr (Or.inl rfl)⟩) (W := ⟨U₃, Or.inr (Or.inr rfl)⟩)
      (fun h ↦ h12 (congrArg Subtype.val h)) (fun h ↦ h23 (congrArg Subtype.val h))
      (fun h ↦ h13 (congrArg Subtype.val h)) h123⟩
  · let f : (nerveComplex 𝒰 h𝒰_ne).OrderedSimplicialCochain ℝ 0 :=
      (zeroCochainEquivPrimitive h𝒰_ne).symm (fun U ↦ if U.1 = U₁ then (1 : ℝ) else 0)
    let g : (nerveComplex 𝒰 h𝒰_ne).OrderedSimplicialCochain ℝ 1 :=
      (nerveComplex 𝒰 h𝒰_ne).orderedCoboundary ℝ 0 f
    refine ⟨f, g, ?_, ?_, rfl⟩
    · intro hg0
      let u₁ : 𝒰 := ⟨U₁, Or.inl rfl⟩
      let u₂ : 𝒰 := ⟨U₂, Or.inr (Or.inl rfl)⟩
      have hu12 : u₁ ≠ u₂ := fun h ↦ h12 (congrArg Subtype.val h)
      have h12_int : (u₁.1 ∩ u₂.1).Nonempty := ⟨0, h0_1, h0_2⟩
      have h21_int : (u₂.1 ∩ u₁.1).Nonempty := ⟨0, h0_2, h0_1⟩
      have hg_eq : g = couplingToOneCochain h𝒰_ne
          (diffCoupling 𝒰 (fun U ↦ if U.1 = U₁ then (1 : ℝ) else 0)) := by
        dsimp only [g, f]
        rw [orderedCoboundary_zero_eq_couplingToOneCochain_diffCoupling,
          LinearEquiv.apply_symm_apply]
      rcases lo_lt_or_gt inst hu12 with hlt | hgt
      · have heval := congrFun hg0
          (nerveComplex_edgeCell h𝒰_ne (@ne_of_lt _ inst.toPreorder _ _ hlt) h12_int)
        rw [hg_eq, couplingToOneCochain_edgeCell h𝒰_ne _ hlt h12_int, Coupling.eval_mk,
          diffCoupling_apply] at heval
        simp [u₁, u₂, h12.symm] at heval
      · have heval := congrFun hg0
          (nerveComplex_edgeCell h𝒰_ne (@ne_of_lt _ inst.toPreorder _ _ hgt) h21_int)
        rw [hg_eq, couplingToOneCochain_edgeCell h𝒰_ne _ hgt h21_int, Coupling.eval_mk,
          diffCoupling_apply] at heval
        simp [u₁, u₂, h12.symm] at heval
    · rw [LinearMap.mem_ker]
      exact LinearMap.congr_fun
        ((nerveComplex 𝒰 h𝒰_ne).orderedCoboundary_comp_orderedCoboundary ℝ 0) f

end SharpnessAndWitnesses

end

end Papers.arxiv_2204_08969
