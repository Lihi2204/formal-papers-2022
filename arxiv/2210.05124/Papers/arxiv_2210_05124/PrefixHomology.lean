module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abigail Hickok, "Persistence Diagram Bundles: A
Multidimensional Generalization of Vineyards", arXiv:2210.05124 (v2),
https://arxiv.org/abs/2210.05124. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2210_05124.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.LinearMap

/-!
# Single-Simplex Prefix Homology Bounds and Pairing Multiplicities over `ZMod 2`

Formalization of the prefix-complex homology step bounds and index-level birth/death pairing
multiplicities underlying Sections 2.3 and 2.4 of Hickok (`arXiv:2210.05124v2`), proved under
standard Lean axioms.

## Main declarations
- `Papers.arxiv_2210_05124.inclusionBetti_congr`,
  `Papers.arxiv_2210_05124.finite_faces_of_equiv_fin`,
  `Papers.arxiv_2210_05124.inclusionBetti_mono_left`,
  `Papers.arxiv_2210_05124.inclusionBetti_mono_right`.
- `Papers.arxiv_2210_05124.prefixBetti`, `Papers.arxiv_2210_05124.prefixBetti_of_le`,
  `Papers.arxiv_2210_05124.prefixBetti_of_not_le`,
  `Papers.arxiv_2210_05124.prefixBetti_zero_left`,
  `Papers.arxiv_2210_05124.prefixBetti_mono_left`,
  `Papers.arxiv_2210_05124.prefixBetti_mono_right`,
  `Papers.arxiv_2210_05124.prefixBetti_step_left_eq_of_card_ne`,
  `Papers.arxiv_2210_05124.prefixBetti_step_left_sub_le_one`,
  `Papers.arxiv_2210_05124.prefixBetti_step_left_antitone`,
  `Papers.arxiv_2210_05124.prefixBetti_step_right_sub_le_one`,
  `Papers.arxiv_2210_05124.prefixBetti_step_right_eq_of_card_ne`.
- `Papers.arxiv_2210_05124.indexPairMult`, `Papers.arxiv_2210_05124.indexUnpairedMult`,
  `Papers.arxiv_2210_05124.indexPairMult_le_one`,
  `Papers.arxiv_2210_05124.indexUnpairedMult_le_one`,
  `Papers.arxiv_2210_05124.indexPairMult_rect_sum`,
  `Papers.arxiv_2210_05124.sum_indexPairMult_add_unpaired`,
  `Papers.arxiv_2210_05124.sum_indexPairMult_col`,
  `Papers.arxiv_2210_05124.indexPairMult_eq_zero_of_succ_not_subset`.

## Source correspondence
- Source file: `theory.tex` (`arXiv:2210.05124v2`)
- `\label{sec:ph}`, `\label{def:spx_indexing}`: `prefixBetti`, `inclusionBetti_mono_left`,
  `inclusionBetti_mono_right`, `prefixBetti_step_left_eq_of_card_ne`,
  `prefixBetti_step_left_sub_le_one`, `prefixBetti_step_left_antitone`,
  `prefixBetti_step_right_sub_le_one`, `prefixBetti_step_right_eq_of_card_ne`, `indexPairMult`,
  `indexUnpairedMult`, `indexPairMult_rect_sum`, `sum_indexPairMult_add_unpaired`,
  `sum_indexPairMult_col`.
- `\label{sec:updates}` (non-pairing of adjacent independent simplices):
  `indexPairMult_eq_zero_of_succ_not_subset`.

## Formalization notes
None.
-/

public section
namespace Papers.arxiv_2210_05124
open CategoryTheory Set
universe u

/-! ### 1. Single-Simplex Prefix Homology Bounds over `ZMod 2` -/

section PrefixHomologyBounds
variable {V : Type u} {N : ℕ} {K : PreAbstractSimplicialComplex V}

private noncomputable abbrev homMap {L M : PreAbstractSimplicialComplex V} (hLM : L ≤ M)
    (q : ℕ) : ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V q).obj L) →ₗ[ZMod 2]
      ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V q).obj M) :=
  ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V q).map (homOfLE hLM)).hom

private lemma homMap_id (L : PreAbstractSimplicialComplex V) (q : ℕ) :
    homMap (le_refl L) q = LinearMap.id := by
  change ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V q).map (𝟙 L)).hom = _
  rw [CategoryTheory.Functor.map_id]; rfl

private lemma homMap_comp {L₁ L₂ L₃ : PreAbstractSimplicialComplex V}
    (h₁₂ : L₁ ≤ L₂) (h₂₃ : L₂ ≤ L₃) (q : ℕ) :
    (homMap h₂₃ q).comp (homMap h₁₂ q) = homMap (h₁₂.trans h₂₃) q := by
  rw [← ModuleCat.hom_comp, ← CategoryTheory.Functor.map_comp]; rfl

private lemma inclusionBetti_eq {L M : PreAbstractSimplicialComplex V} (hLM : L ≤ M) (q : ℕ) :
    inclusionBetti hLM q = Module.finrank (ZMod 2) (LinearMap.range (homMap hLM q)) := rfl

/-- Congruence of `inclusionBetti` along equalities of domain and codomain precomplexes. -/
theorem inclusionBetti_congr {L₁ L₂ M₁ M₂ : PreAbstractSimplicialComplex V}
    (hL : L₁ = L₂) (hM : M₁ = M₂) (h₁ : L₁ ≤ M₁) (h₂ : L₂ ≤ M₂) (q : ℕ) :
    inclusionBetti h₁ q = inclusionBetti h₂ q := by subst hL hM; rfl

/-- An indexing `Face K ≃ Fin N` witnesses finiteness of `K.faces`. -/
theorem finite_faces_of_equiv_fin (idx : TauCeti.SetLike.Face K ≃ Fin N) : K.faces.Finite := by
  have : Finite (TauCeti.SetLike.Face K) := Finite.of_equiv (Fin N) idx.symm
  exact Set.toFinite K.faces

private lemma finiteDimensional_prefixHomology {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx) (m q : ℕ) : FiniteDimensional (ZMod 2)
      ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V q).obj (prefixComplex hidx m)) :=
  PreAbstractSimplicialComplex.finiteDimensional_zmodTwoHomology_of_finite
    ((finite_faces_of_equiv_fin idx).subset (prefixComplex_le_self hidx m)) q

/-- Left monotonicity of `inclusionBetti`: `L₁ ≤ L₂ ≤ M` gives
`inclusionBetti h₁M q ≤ inclusionBetti h₂M q` when `M.faces.Finite`. -/
theorem inclusionBetti_mono_left {L₁ L₂ M : PreAbstractSimplicialComplex V}
    (h₁₂ : L₁ ≤ L₂) (h₂M : L₂ ≤ M) (hM : M.faces.Finite) (q : ℕ) :
    inclusionBetti (h₁₂.trans h₂M) q ≤ inclusionBetti h₂M q := by
  have := PreAbstractSimplicialComplex.finiteDimensional_zmodTwoHomology_of_finite hM q
  rw [inclusionBetti_eq, inclusionBetti_eq, ← homMap_comp h₁₂ h₂M q]
  exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)

/-- Right antitonicity of `inclusionBetti`: `L ≤ M₁ ≤ M₂` gives
`inclusionBetti hLM₂ q ≤ inclusionBetti hLM₁ q` when `M₁.faces.Finite`. -/
theorem inclusionBetti_mono_right {L M₁ M₂ : PreAbstractSimplicialComplex V}
    (hLM₁ : L ≤ M₁) (h₁₂ : M₁ ≤ M₂) (hM₁ : M₁.faces.Finite) (q : ℕ) :
    inclusionBetti (hLM₁.trans h₁₂) q ≤ inclusionBetti hLM₁ q := by
  have := PreAbstractSimplicialComplex.finiteDimensional_zmodTwoHomology_of_finite hM₁ q
  rw [inclusionBetti_eq, inclusionBetti_eq, ← homMap_comp hLM₁ h₁₂ q, LinearMap.range_comp]
  exact Submodule.finrank_map_le (homMap h₁₂ q) (LinearMap.range (homMap hLM₁ q))

/-- Persistent Betti number `β_q^{a, b}` along `prefixComplex hidx a ≤ prefixComplex hidx b`. -/
noncomputable def prefixBetti {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx) (q a b : ℕ) : ℕ :=
  if hab : a ≤ b then inclusionBetti (prefixComplex_mono hidx hab) q else 0

theorem prefixBetti_of_le {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx) (q : ℕ) {a b : ℕ} (hab : a ≤ b) :
    prefixBetti hidx q a b = inclusionBetti (prefixComplex_mono hidx hab) q := dite_eq_left hab

theorem prefixBetti_of_not_le {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx) (q : ℕ) {a b : ℕ} (hab : ¬ a ≤ b) :
    prefixBetti hidx q a b = 0 := dite_eq_right hab

/-- At left index `0`, `prefixBetti hidx q 0 b = 0` since `prefixComplex hidx 0 = ⊥`. -/
@[simp] theorem prefixBetti_zero_left {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx) (q b : ℕ) : prefixBetti hidx q 0 b = 0 := by
  rw [prefixBetti_of_le hidx q (Nat.zero_le b),
    inclusionBetti_congr (prefixComplex_zero hidx) rfl _ bot_le q, inclusionBetti_eq]
  have := PreAbstractSimplicialComplex.subsingleton_zmodTwoHomology_bot V q
  have hle : (⊥ : PreAbstractSimplicialComplex V) ≤ prefixComplex hidx b := bot_le
  have hbot : LinearMap.range (homMap hle q) = ⊥ :=
    eq_bot_iff.mpr fun _ ⟨x, hx⟩ ↦ by
      rw [← hx, Subsingleton.elim x 0, map_zero]; rfl
  rw [hbot, finrank_bot]

/-- Left monotonicity of `prefixBetti` for `a₁ ≤ a₂ ≤ b`. -/
theorem prefixBetti_mono_left {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx) (q : ℕ) {a₁ a₂ b : ℕ} (ha : a₁ ≤ a₂) (hab : a₂ ≤ b) :
    prefixBetti hidx q a₁ b ≤ prefixBetti hidx q a₂ b := by
  rw [prefixBetti_of_le hidx q (ha.trans hab), prefixBetti_of_le hidx q hab]
  exact inclusionBetti_mono_left (prefixComplex_mono hidx ha) (prefixComplex_mono hidx hab)
    ((finite_faces_of_equiv_fin idx).subset (prefixComplex_le_self hidx b)) q

/-- Right antitonicity of `prefixBetti` for `a ≤ b₁ ≤ b₂`. -/
theorem prefixBetti_mono_right {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx) (q : ℕ) {a b₁ b₂ : ℕ} (hab : a ≤ b₁) (hb : b₁ ≤ b₂) :
    prefixBetti hidx q a b₂ ≤ prefixBetti hidx q a b₁ := by
  rw [prefixBetti_of_le hidx q (hab.trans hb), prefixBetti_of_le hidx q hab]
  exact inclusionBetti_mono_right (prefixComplex_mono hidx hab) (prefixComplex_mono hidx hb)
    ((finite_faces_of_equiv_fin idx).subset (prefixComplex_le_self hidx b₁)) q

private noncomputable def boundaryOut (L : PreAbstractSimplicialComplex V) :
    (q : ℕ) → L.ZModTwoChain q →ₗ[ZMod 2] L.ZModTwoChain (q - 1)
  | 0 => 0
  | r + 1 => L.zmodTwoBoundary r

private lemma boundaryOut_comp_boundary (L : PreAbstractSimplicialComplex V) :
    ∀ q : ℕ, (boundaryOut L q).comp (L.zmodTwoBoundary q) = 0
  | 0 => LinearMap.zero_comp _
  | r + 1 => L.zmodTwoBoundary_comp_zmodTwoBoundary r

private lemma boundaryOut_comp_chainMap {L M : PreAbstractSimplicialComplex V} (hLM : L ≤ M) :
    ∀ q : ℕ, (boundaryOut M q).comp (PreAbstractSimplicialComplex.zmodTwoChainMap hLM q) =
      (PreAbstractSimplicialComplex.zmodTwoChainMap hLM (q - 1)).comp (boundaryOut L q)
  | 0 => by simp [boundaryOut]
  | r + 1 => PreAbstractSimplicialComplex.zmodTwoBoundary_comp_zmodTwoChainMap hLM r

private noncomputable abbrev CyclesSub (L : PreAbstractSimplicialComplex V) (q : ℕ) :
    Submodule (ZMod 2) (L.ZModTwoChain q) := LinearMap.ker (boundaryOut L q)

private noncomputable def toCyclesConcrete (L : PreAbstractSimplicialComplex V) (q : ℕ) :
    L.ZModTwoChain (q + 1) →ₗ[ZMod 2] CyclesSub L q :=
  (L.zmodTwoBoundary q).codRestrict (CyclesSub L q) fun c ↦
    LinearMap.congr_fun (boundaryOut_comp_boundary L q) c

private noncomputable abbrev HomQuot (L : PreAbstractSimplicialComplex V) (q : ℕ) :=
  CyclesSub L q ⧸ LinearMap.range (toCyclesConcrete L q)

private lemma zmodTwoChainMap_injective {L M : PreAbstractSimplicialComplex V} (hLM : L ≤ M)
    (k : ℕ) : Function.Injective (PreAbstractSimplicialComplex.zmodTwoChainMap hLM k) :=
  Finsupp.mapDomain_injective (PreAbstractSimplicialComplex.Simplex.mapOfLE_injective hLM)

private lemma mem_cyclesSub_chainMap_iff {L M : PreAbstractSimplicialComplex V}
    (hLM : L ≤ M) (q : ℕ) (x : L.ZModTwoChain q) :
    PreAbstractSimplicialComplex.zmodTwoChainMap hLM q x ∈ CyclesSub M q ↔ x ∈ CyclesSub L q := by
  have hcomm := LinearMap.congr_fun (boundaryOut_comp_chainMap hLM q) x
  simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply] at hcomm ⊢; rw [hcomm]
  exact ⟨fun h ↦ zmodTwoChainMap_injective hLM (q - 1) (h.trans (map_zero _).symm),
    fun h ↦ by rw [h, map_zero]⟩

private noncomputable def cyclesMapExplicit {L M : PreAbstractSimplicialComplex V} (hLM : L ≤ M)
    (q : ℕ) : CyclesSub L q →ₗ[ZMod 2] CyclesSub M q :=
  ((PreAbstractSimplicialComplex.zmodTwoChainMap hLM q).comp (CyclesSub L q).subtype).codRestrict
    _ fun x ↦ (mem_cyclesSub_chainMap_iff hLM q x.1).mpr x.2

private noncomputable def homMapExplicit {L M : PreAbstractSimplicialComplex V} (hLM : L ≤ M)
    (q : ℕ) : HomQuot L q →ₗ[ZMod 2] HomQuot M q :=
  Submodule.mapQ _ _ (cyclesMapExplicit hLM q) (Submodule.map_le_iff_le_comap.mp <| by
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨PreAbstractSimplicialComplex.zmodTwoChainMap hLM (q + 1) c, Subtype.ext <|
      LinearMap.congr_fun (PreAbstractSimplicialComplex.zmodTwoBoundary_comp_zmodTwoChainMap hLM q)
        c⟩)

private noncomputable abbrev scConcrete (L : PreAbstractSimplicialComplex V) (q : ℕ) :
    ShortComplex (ModuleCat.{u} (ZMod 2)) :=
  ShortComplex.moduleCatMk (L.zmodTwoBoundary q) (boundaryOut L q) (boundaryOut_comp_boundary L q)

private lemma down_next_eq : ∀ q : ℕ, (ComplexShape.down ℕ).next q = q - 1
  | 0 => (ComplexShape.down ℕ).next_eq_self' 0 fun k ↦ Nat.succ_ne_zero k
  | r + 1 => (ComplexShape.down ℕ).next_eq' (ComplexShape.down_mk (r + 1) r rfl)

private noncomputable def isoScConcrete (L : PreAbstractSimplicialComplex V) (q : ℕ) :
    L.zmodTwoChainComplex.sc q ≅ scConcrete L q :=
  (L.zmodTwoChainComplex.isoSc' (q + 1) q (q - 1)
    ((ComplexShape.down ℕ).prev_eq' (ComplexShape.down_mk (q + 1) q rfl)) (down_next_eq q)) ≪≫
    ShortComplex.isoMk (eqToIso rfl) (eqToIso rfl) (eqToIso rfl)
      (by dsimp [scConcrete]; rw [L.zmodTwoChainComplex_d q]; exact ModuleCat.hom_ext rfl)
      (by cases q with
        | zero =>
          dsimp [scConcrete, boundaryOut]
          rw [L.zmodTwoChainComplex.shape 0 (0 - 1) (by simp)]
          exact ModuleCat.hom_ext rfl
        | succ r =>
          refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
          change boundaryOut L (r + 1) x = (L.zmodTwoChainComplex.d (r + 1) r) x
          rw [L.zmodTwoChainComplex_d r]; rfl)

private noncomputable def isoHomologyExplicit (L : PreAbstractSimplicialComplex V) (q : ℕ) :
    ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V q).obj L) ≃ₗ[ZMod 2] HomQuot L q :=
  (ShortComplex.homologyMapIso (isoScConcrete L q) ≪≫
    (scConcrete L q).moduleCatHomologyIso).toLinearEquiv

private lemma isoHomologyExplicit_homMap {L M : PreAbstractSimplicialComplex V}
    (hLM : L ≤ M) (q : ℕ)
    (v : (PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V q).obj L) :
    isoHomologyExplicit M q (homMap hLM q v) =
      homMapExplicit hLM q (isoHomologyExplicit L q v) := by
  let ψ := PreAbstractSimplicialComplex.zmodTwoChainComplexMap hLM
  let φ := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} (ZMod 2))
    (ComplexShape.down ℕ) q).map ψ
  let φc : scConcrete L q ⟶ scConcrete M q :=
    { τ₁ := ModuleCat.ofHom (PreAbstractSimplicialComplex.zmodTwoChainMap hLM (q + 1))
      τ₂ := ModuleCat.ofHom (PreAbstractSimplicialComplex.zmodTwoChainMap hLM q)
      τ₃ := ModuleCat.ofHom (PreAbstractSimplicialComplex.zmodTwoChainMap hLM (q - 1))
      comm₁₂ := ModuleCat.hom_ext
        (PreAbstractSimplicialComplex.zmodTwoBoundary_comp_zmodTwoChainMap hLM q)
      comm₂₃ := ModuleCat.hom_ext (boundaryOut_comp_chainMap hLM q) }
  let αIso := HomologicalComplex.natIsoSc' (ModuleCat.{u} (ZMod 2)) (ComplexShape.down ℕ)
    (q + 1) q (q - 1) ((ComplexShape.down ℕ).prev_eq' (ComplexShape.down_mk (q + 1) q rfl))
    (down_next_eq q)
  let isoId (C : PreAbstractSimplicialComplex V) :
      C.zmodTwoChainComplex.sc' (q + 1) q (q - 1) ≅ scConcrete C q :=
    ShortComplex.isoMk (eqToIso rfl) (eqToIso rfl) (eqToIso rfl)
      (by dsimp [scConcrete]; rw [C.zmodTwoChainComplex_d q]; exact ModuleCat.hom_ext rfl)
      (by cases q with
        | zero =>
          dsimp [scConcrete, boundaryOut]
          rw [C.zmodTwoChainComplex.shape 0 (0 - 1) (by simp)]
          exact ModuleCat.hom_ext rfl
        | succ r =>
          refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
          change boundaryOut C (r + 1) x = (C.zmodTwoChainComplex.d (r + 1) r) x
          rw [C.zmodTwoChainComplex_d r]; rfl)
  have hiso : ∀ C, (isoScConcrete C q).hom = (αIso.app C.zmodTwoChainComplex).hom ≫
      (isoId C).hom := fun _ ↦ rfl
  have h1 := αIso.hom.naturality ψ
  have h2 : (HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} (ZMod 2))
        (ComplexShape.down ℕ) (q + 1) q (q - 1)).map ψ ≫ (isoId M).hom =
      (isoId L).hom ≫ φc :=
    ShortComplex.hom_ext _ _
      (by
        rw [ShortComplex.comp_τ₁, ShortComplex.comp_τ₁,
          HomologicalComplex.shortComplexFunctor'_map_τ₁]; rfl)
      (by
        rw [ShortComplex.comp_τ₂, ShortComplex.comp_τ₂,
          HomologicalComplex.shortComplexFunctor'_map_τ₂]; rfl)
      (by
        rw [ShortComplex.comp_τ₃, ShortComplex.comp_τ₃,
          HomologicalComplex.shortComplexFunctor'_map_τ₃]; rfl)
  have hsq : φ ≫ (isoScConcrete M q).hom = (isoScConcrete L q).hom ≫ φc := by
    rw [hiso M, hiso L, ← Category.assoc]
    change (φ ≫ αIso.hom.app M.zmodTwoChainComplex) ≫ (isoId M).hom = _
    rw [h1, Category.assoc, h2, ← Category.assoc]; rfl
  let γ : ShortComplex.LeftHomologyMapData φc (scConcrete L q).moduleCatLeftHomologyData
      (scConcrete M q).moduleCatLeftHomologyData :=
    { φK := ModuleCat.ofHom (cyclesMapExplicit hLM q)
      φH := ModuleCat.ofHom (homMapExplicit hLM q)
      commi := ModuleCat.hom_ext rfl
      commf' := ModuleCat.hom_ext (LinearMap.ext fun c ↦ Subtype.ext
        (LinearMap.congr_fun
          (PreAbstractSimplicialComplex.zmodTwoBoundary_comp_zmodTwoChainMap hLM q) c).symm)
      commπ := ModuleCat.hom_ext rfl }
  have htot : (ShortComplex.homologyMap φ ≫ ShortComplex.homologyMap (isoScConcrete M q).hom) ≫
      (scConcrete M q).moduleCatHomologyIso.hom = ShortComplex.homologyMap (isoScConcrete L q).hom ≫
        (scConcrete L q).moduleCatHomologyIso.hom ≫ ModuleCat.ofHom (homMapExplicit hLM q) := by
    rw [← ShortComplex.homologyMap_comp, hsq, ShortComplex.homologyMap_comp, Category.assoc]
    exact congrArg (ShortComplex.homologyMap (isoScConcrete L q).hom ≫ ·) γ.homologyMap_comm
  exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp htot) v

private lemma ker_homMap_iff {L M : PreAbstractSimplicialComplex V} (hLM : L ≤ M) (q : ℕ)
    (v : (PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V q).obj L) :
    v ∈ LinearMap.ker (homMap hLM q) ↔
      isoHomologyExplicit L q v ∈ LinearMap.ker (homMapExplicit hLM q) := by
  rw [LinearMap.mem_ker, LinearMap.mem_ker, ← isoHomologyExplicit_homMap,
    LinearEquiv.map_eq_zero_iff]

private lemma zmodTwo_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma finrank_span_singleton_le_one {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (v : M) : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {v}) ≤ 1 := by
  by_cases hv : v = 0
  · rw [hv, Submodule.span_zero_singleton, finrank_bot]; omega
  · rw [finrank_span_singleton hv]

private lemma mem_prefixComplex_succ_iff {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx) (i : Fin N) (τ : Finset V) :
    τ ∈ prefixComplex hidx (i.1 + 1) ↔ τ ∈ prefixComplex hidx i.1 ∨ τ = (idx.symm i).1 := by
  rw [mem_prefixComplex_iff, mem_prefixComplex_iff]
  refine ⟨fun ⟨hτ, hlt⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hlt).imp (⟨hτ, ·⟩) fun heq ↦
    congrArg Subtype.val (idx.injective ((Fin.ext heq).trans (idx.apply_symm_apply i).symm)), ?_⟩
  rintro (⟨hτ, hlt⟩ | rfl)
  exacts [⟨hτ, Nat.lt_succ_of_lt hlt⟩, ⟨(idx.symm i).2, by simp⟩]

private lemma chain_mem_range_of_support {L M : PreAbstractSimplicialComplex V} (hLM : L ≤ M)
    {k : ℕ} {c : M.ZModTwoChain k} (hc : ∀ τ ∈ c.support, τ.1 ∈ L) :
    c ∈ LinearMap.range (PreAbstractSimplicialComplex.zmodTwoChainMap hLM k) := by
  classical
  refine ⟨∑ τ ∈ c.support.attach,
    Finsupp.single (⟨τ.1.1, hc τ.1 τ.2, τ.1.2.2⟩ : L.Simplex k) (c τ.1), ?_⟩
  rw [map_sum]; ext ρ; rw [Finsupp.finsetSum_apply]
  by_cases hρ : ρ ∈ c.support
  · rw [Finset.sum_eq_single ⟨ρ, hρ⟩, PreAbstractSimplicialComplex.zmodTwoChainMap_single]
    · rw [show PreAbstractSimplicialComplex.Simplex.mapOfLE hLM ⟨ρ.1, hc ρ hρ, ρ.2.2⟩ = ρ from
        Subtype.ext rfl, Finsupp.single_eq_same]
    · rintro ⟨τ, _⟩ _ hne
      rw [PreAbstractSimplicialComplex.zmodTwoChainMap_single, Finsupp.single_eq_of_ne]
      exact fun h_eq ↦ hne (Subtype.ext (Subtype.ext (congrArg Subtype.val h_eq)).symm)
    · exact fun h ↦ (h (Finset.mem_attach _ _)).elim
  · rw [Finsupp.notMem_support_iff.mp hρ]
    refine Finset.sum_eq_zero fun ⟨τ, hτ⟩ _ ↦ ?_
    rw [PreAbstractSimplicialComplex.zmodTwoChainMap_single, Finsupp.single_eq_of_ne]
    exact fun h_eq ↦ hρ ((Subtype.ext (congrArg Subtype.val h_eq) : ρ = τ) ▸ hτ)

private lemma chain_decomp_step {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx) (i : Fin N) {k : ℕ}
    (hcard : (idx.symm i).1.card = k + 1) (c : (prefixComplex hidx (i.1 + 1)).ZModTwoChain k) :
    let s0 : (prefixComplex hidx (i.1 + 1)).Simplex k :=
      ⟨(idx.symm i).1, (mem_prefixComplex_succ_iff hidx i _).mpr (Or.inr rfl), hcard⟩
    ∃ c₀ : (prefixComplex hidx i.1).ZModTwoChain k,
      c = PreAbstractSimplicialComplex.zmodTwoChainMap
        (prefixComplex_mono hidx (Nat.le_add_right i.1 1)) k c₀ + c s0 • Finsupp.single s0 1 := by
  classical
  intro s0
  obtain ⟨c₀, hc₀⟩ : c - c s0 • Finsupp.single s0 1 ∈ LinearMap.range
      (PreAbstractSimplicialComplex.zmodTwoChainMap
        (prefixComplex_mono hidx (Nat.le_add_right i.1 1)) k) :=
    chain_mem_range_of_support _ fun τ hτ ↦
      ((mem_prefixComplex_succ_iff hidx i τ.1).mp τ.2.1).resolve_right fun heq ↦ by
        have hτeq : τ = s0 := Subtype.ext heq; subst hτeq
        exact (Finsupp.mem_support_iff.mp hτ) (by simp)
  exact ⟨c₀, eq_add_of_sub_eq hc₀.symm⟩

private lemma cycle_mem_range_of_coeff_zero {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx) (i : Fin N) {q : ℕ}
    (hcard : (idx.symm i).1.card = q + 1) (z : CyclesSub (prefixComplex hidx (i.1 + 1)) q)
    (hz0 : z.1 ⟨(idx.symm i).1, (mem_prefixComplex_succ_iff hidx i _).mpr (Or.inr rfl), hcard⟩ =
      0) : Submodule.Quotient.mk z ∈
      LinearMap.range (homMapExplicit (prefixComplex_mono hidx (Nat.le_add_right i.1 1)) q) := by
  obtain ⟨c₀, hc₀⟩ := chain_decomp_step hidx i hcard z.1
  have hc₀_eq : PreAbstractSimplicialComplex.zmodTwoChainMap
      (prefixComplex_mono hidx (Nat.le_add_right i.1 1)) q c₀ = z.1 := by
    simpa [hz0] using hc₀.symm
  exact ⟨Submodule.Quotient.mk ⟨c₀, (mem_cyclesSub_chainMap_iff _ q c₀).mp (hc₀_eq ▸ z.2)⟩,
    congrArg Submodule.Quotient.mk (Subtype.ext hc₀_eq)⟩

private lemma surjective_homMap_step_of_card_ne {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx) (i : Fin N) {q : ℕ}
    (hcard : (idx.symm i).1.card ≠ q + 1) :
    Function.Surjective (homMap (prefixComplex_mono hidx (Nat.le_add_right i.1 1)) q) := by
  let hLM := prefixComplex_mono hidx (Nat.le_add_right i.1 1)
  suffices hsurj : Function.Surjective (homMapExplicit hLM q) from fun y ↦ by
    obtain ⟨x, hx⟩ := hsurj (isoHomologyExplicit _ q y)
    exact ⟨(isoHomologyExplicit _ q).symm x, (isoHomologyExplicit _ q).injective
      (by rw [isoHomologyExplicit_homMap, LinearEquiv.apply_symm_apply, hx])⟩
  intro y; obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨x, hx⟩ : z.1 ∈ LinearMap.range (PreAbstractSimplicialComplex.zmodTwoChainMap hLM q) :=
    chain_mem_range_of_support hLM fun τ _ ↦
      ((mem_prefixComplex_succ_iff hidx i τ.1).mp τ.2.1).resolve_right fun heq ↦
        hcard (heq ▸ τ.2.2)
  exact ⟨Submodule.Quotient.mk ⟨x, (mem_cyclesSub_chainMap_iff hLM q x).mp (hx.symm ▸ z.2)⟩,
    congrArg Submodule.Quotient.mk (Subtype.ext hx)⟩

private lemma exists_span_step_homMap {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx) (i : Fin N) (q : ℕ) :
    ∃ v₀ : (PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V q).obj
        (prefixComplex hidx (i.1 + 1)),
      ⊤ ≤ LinearMap.range (homMap (prefixComplex_mono hidx (Nat.le_add_right i.1 1)) q) ⊔
        Submodule.span (ZMod 2) {v₀} := by
  let hLM := prefixComplex_mono hidx (Nat.le_add_right i.1 1)
  by_cases hcard : (idx.symm i).1.card = q + 1
  · let s0 : (prefixComplex hidx (i.1 + 1)).Simplex q :=
      ⟨(idx.symm i).1, (mem_prefixComplex_succ_iff hidx i _).mpr (Or.inr rfl), hcard⟩
    by_cases hex : ∃ z₀ : CyclesSub (prefixComplex hidx (i.1 + 1)) q, z₀.1 s0 = 1
    · rcases hex with ⟨z₀, hz₀⟩
      refine ⟨(isoHomologyExplicit _ q).symm (Submodule.Quotient.mk z₀), fun v _ ↦ ?_⟩
      obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (isoHomologyExplicit _ q v)
      have hd0 : (z - z.1 s0 • z₀).1 s0 = 0 := by simp [hz₀]
      obtain ⟨w, hw⟩ := cycle_mem_range_of_coeff_zero hidx i hcard (z - z.1 s0 • z₀) hd0
      have hv_eq : v = homMap hLM q ((isoHomologyExplicit _ q).symm w) +
          z.1 s0 • (isoHomologyExplicit _ q).symm (Submodule.Quotient.mk z₀) := by
        apply (isoHomologyExplicit _ q).injective
        rw [map_add, map_smul, isoHomologyExplicit_homMap, LinearEquiv.apply_symm_apply,
          LinearEquiv.apply_symm_apply, hw, ← hz, Submodule.Quotient.mk_sub,
          Submodule.Quotient.mk_smul, sub_add_cancel]
      exact hv_eq ▸ Submodule.add_mem_sup ⟨_, rfl⟩
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    · refine ⟨0, fun v _ ↦ ?_⟩
      obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (isoHomologyExplicit _ q v)
      have hz0 : z.1 s0 = 0 := (zmodTwo_eq_zero_or_one (z.1 s0)).resolve_right fun h1 ↦ hex ⟨z, h1⟩
      obtain ⟨w, hw⟩ := cycle_mem_range_of_coeff_zero hidx i hcard z hz0
      refine Submodule.mem_sup_left ⟨(isoHomologyExplicit _ q).symm w,
        (isoHomologyExplicit _ q).injective ?_⟩
      rw [isoHomologyExplicit_homMap, LinearEquiv.apply_symm_apply, hw, hz]
  · refine ⟨0, fun v _ ↦ ?_⟩
    obtain ⟨u, rfl⟩ := surjective_homMap_step_of_card_ne hidx i hcard v
    exact Submodule.mem_sup_left ⟨u, rfl⟩

/-- Creator step equality: if `(idx.symm i).1.card ≠ q + 1`, adding `idx.symm i` leaves
`prefixBetti` unchanged at every `b ≥ i.1 + 1`. -/
theorem prefixBetti_step_left_eq_of_card_ne {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx) (i : Fin N) {q b : ℕ} (hb : i.1 + 1 ≤ b)
    (hcard : (idx.symm i).1.card ≠ q + 1) :
    prefixBetti hidx q (i.1 + 1) b = prefixBetti hidx q i.1 b := by
  let hle := Nat.le_add_right i.1 1
  rw [prefixBetti_of_le hidx q hb, prefixBetti_of_le hidx q (hle.trans hb),
    inclusionBetti_eq, inclusionBetti_eq,
    ← homMap_comp (prefixComplex_mono hidx hle) (prefixComplex_mono hidx hb) q,
    LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr (surjective_homMap_step_of_card_ne hidx i hcard))]

/-- Creator step bound: adding a single simplex increases `prefixBetti` by at most `1`. -/
theorem prefixBetti_step_left_sub_le_one {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx) (i : Fin N) (q : ℕ) {b : ℕ} (hb : i.1 + 1 ≤ b) :
    prefixBetti hidx q (i.1 + 1) b - prefixBetti hidx q i.1 b ≤ 1 := by
  let h₁ := prefixComplex_mono hidx (Nat.le_add_right i.1 1)
  let h₂ := prefixComplex_mono hidx hb
  have := finiteDimensional_prefixHomology hidx b q
  obtain ⟨v₀, hv₀⟩ := exists_span_step_homMap hidx i q
  rw [prefixBetti_of_le hidx q hb, prefixBetti_of_le hidx q ((Nat.le_add_right i.1 1).trans hb),
    inclusionBetti_eq, inclusionBetti_eq, ← homMap_comp h₁ h₂ q, LinearMap.range_comp]
  have hsub : LinearMap.range (homMap h₂ q) ≤ (LinearMap.range (homMap h₁ q)).map (homMap h₂ q) ⊔
      Submodule.span (ZMod 2) {homMap h₂ q v₀} := by
    rintro _ ⟨x, rfl⟩
    rcases Submodule.mem_sup.mp (hv₀ (Submodule.mem_top : x ∈ ⊤)) with ⟨a, ha, y, hy, rfl⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨r, rfl⟩
    rw [map_add, map_smul]
    exact Submodule.add_mem_sup (Submodule.mem_map_of_mem ha)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have hfr := Submodule.finrank_mono hsub
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    ((LinearMap.range (homMap h₁ q)).map (homMap h₂ q)) (Submodule.span (ZMod 2) {homMap h₂ q v₀})
  have hspan := finrank_span_singleton_le_one (homMap h₂ q v₀); omega

/-- Creator step antitonicity: `b ↦ prefixBetti hidx q (i.1 + 1) b - prefixBetti hidx q i.1 b`
is antitone on `{b | i.1 + 1 ≤ b}`. -/
theorem prefixBetti_step_left_antitone {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx) (i : Fin N) (q : ℕ) {b₁ b₂ : ℕ}
    (hb₁ : i.1 + 1 ≤ b₁) (hb : b₁ ≤ b₂) :
    prefixBetti hidx q (i.1 + 1) b₂ - prefixBetti hidx q i.1 b₂ ≤
      prefixBetti hidx q (i.1 + 1) b₁ - prefixBetti hidx q i.1 b₁ := by
  let hle := Nat.le_add_right i.1 1
  have hle2 := prefixBetti_step_left_sub_le_one hidx i q (hb₁.trans hb)
  by_cases h0 : prefixBetti hidx q (i.1 + 1) b₁ - prefixBetti hidx q i.1 b₁ = 0
  · have := finiteDimensional_prefixHomology hidx b₁ q
    have hm1 := prefixBetti_mono_left hidx q hle hb₁
    have hfr_eq : prefixBetti hidx q i.1 b₁ = prefixBetti hidx q (i.1 + 1) b₁ := by omega
    rw [prefixBetti_of_le hidx q (hle.trans hb₁), prefixBetti_of_le hidx q hb₁,
      inclusionBetti_eq, inclusionBetti_eq] at hfr_eq
    have hsub_le : LinearMap.range (homMap (prefixComplex_mono hidx (hle.trans hb₁)) q) ≤
        LinearMap.range (homMap (prefixComplex_mono hidx hb₁) q) := by
      rw [← homMap_comp (prefixComplex_mono hidx hle) (prefixComplex_mono hidx hb₁) q]
      exact LinearMap.range_comp_le_range _ _
    have hrange_eq2 : LinearMap.range
        (homMap (prefixComplex_mono hidx ((hle.trans hb₁).trans hb)) q) =
        LinearMap.range (homMap (prefixComplex_mono hidx (hb₁.trans hb)) q) := by
      rw [← homMap_comp (prefixComplex_mono hidx (hle.trans hb₁)) (prefixComplex_mono hidx hb) q,
        ← homMap_comp (prefixComplex_mono hidx hb₁) (prefixComplex_mono hidx hb) q,
        LinearMap.range_comp, LinearMap.range_comp, Submodule.eq_of_le_of_finrank_eq hsub_le hfr_eq]
    have hfr_eq2 : prefixBetti hidx q i.1 b₂ = prefixBetti hidx q (i.1 + 1) b₂ := by
      rw [prefixBetti_of_le hidx q ((hle.trans hb₁).trans hb),
        prefixBetti_of_le hidx q (hb₁.trans hb), inclusionBetti_eq, inclusionBetti_eq, hrange_eq2]
    omega
  · omega

private lemma mk_cycle_eq_zero_of_chain_range {L M : PreAbstractSimplicialComplex V}
    (hLM : L ≤ M) {q : ℕ} {z : CyclesSub L q} {c₁ : L.ZModTwoChain (q + 1)}
    (hbd : M.zmodTwoBoundary q (PreAbstractSimplicialComplex.zmodTwoChainMap hLM (q + 1) c₁) =
      PreAbstractSimplicialComplex.zmodTwoChainMap hLM q z.1) :
    (Submodule.Quotient.mk z : HomQuot L q) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr ⟨c₁, Subtype.ext <| zmodTwoChainMap_injective hLM q <|
    (LinearMap.congr_fun (PreAbstractSimplicialComplex.zmodTwoBoundary_comp_zmodTwoChainMap hLM q)
      c₁).symm.trans hbd⟩

private lemma ker_homMap_step_sub_span {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx) (j : Fin N) (q : ℕ) :
    (∃ w₀ : HomQuot (prefixComplex hidx j.1) q,
      LinearMap.ker (homMapExplicit (prefixComplex_mono hidx (Nat.le_add_right j.1 1)) q) ≤
        Submodule.span (ZMod 2) {w₀}) ∧
      ((idx.symm j).1.card ≠ q + 2 →
        LinearMap.ker (homMapExplicit (prefixComplex_mono hidx
          (Nat.le_add_right j.1 1)) q) = ⊥) := by
  let hLM := prefixComplex_mono hidx (Nat.le_add_right j.1 1)
  have h_not_q2 : (idx.symm j).1.card ≠ q + 2 → LinearMap.ker (homMapExplicit hLM q) = ⊥ := by
    intro hcard; rw [eq_bot_iff]; intro w hw
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    obtain ⟨c₂, hc₂⟩ := (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hw)
    obtain ⟨c₁, rfl⟩ : c₂ ∈
        LinearMap.range (PreAbstractSimplicialComplex.zmodTwoChainMap hLM (q + 1)) :=
      chain_mem_range_of_support hLM fun τ _ ↦
        ((mem_prefixComplex_succ_iff hidx j τ.1).mp τ.2.1).resolve_right fun heq ↦
          hcard (heq ▸ τ.2.2)
    exact mk_cycle_eq_zero_of_chain_range hLM (congrArg Subtype.val hc₂)
  refine ⟨?_, h_not_q2⟩
  by_cases hcard : (idx.symm j).1.card = q + 2
  · let t0 : (prefixComplex hidx (j.1 + 1)).Simplex (q + 1) :=
      ⟨(idx.symm j).1, (mem_prefixComplex_succ_iff hidx j _).mpr (Or.inr rfl), hcard⟩
    by_cases hex : ∃ w₀ ∈ LinearMap.ker (homMapExplicit hLM q), w₀ ≠ 0
    · rcases hex with ⟨w₀, hw₀_ker, hw₀_ne⟩
      refine ⟨w₀, fun w hw_ker ↦ ?_⟩
      obtain ⟨z₀, rfl⟩ := Submodule.Quotient.mk_surjective _ w₀
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      obtain ⟨c₂₀, hc₂₀⟩ := (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hw₀_ker)
      obtain ⟨c₂, hc₂⟩ := (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hw_ker)
      obtain ⟨c₁₀, hc₁₀⟩ := chain_decomp_step hidx j hcard c₂₀
      obtain ⟨c₁, hc₁⟩ := chain_decomp_step hidx j hcard c₂
      have hα₀ : c₂₀ t0 = 1 := (zmodTwo_eq_zero_or_one (c₂₀ t0)).resolve_left fun h0 ↦ hw₀_ne <| by
        have hc₂₀_eq : c₂₀ = PreAbstractSimplicialComplex.zmodTwoChainMap hLM (q + 1) c₁₀ := by
          have h0' : c₂₀ t0 = 0 := h0
          rw [hc₁₀, h0', zero_smul, add_zero]
        exact mk_cycle_eq_zero_of_chain_range hLM (hc₂₀_eq ▸ congrArg Subtype.val hc₂₀)
      let α : ZMod 2 := c₂ t0
      have hdiff : Submodule.Quotient.mk z - α • Submodule.Quotient.mk z₀ =
          (0 : HomQuot (prefixComplex hidx j.1) q) := by
        rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub]
        have hc_eq : c₂ - α • c₂₀ =
            PreAbstractSimplicialComplex.zmodTwoChainMap hLM (q + 1) (c₁ - α • c₁₀) := by
          have h2 : c₂₀ = PreAbstractSimplicialComplex.zmodTwoChainMap hLM (q + 1) c₁₀ +
              Finsupp.single t0 (1 : ZMod 2) := by
            have hα₀' : c₂₀ t0 = 1 := hα₀
            rw [hc₁₀, hα₀', one_smul]
          have h1 : c₂ = PreAbstractSimplicialComplex.zmodTwoChainMap hLM (q + 1) c₁ +
              α • Finsupp.single t0 (1 : ZMod 2) := hc₁
          rw [map_sub, map_smul, h1, h2, smul_add, add_sub_add_right_eq_sub]
        refine mk_cycle_eq_zero_of_chain_range hLM (c₁ := c₁ - α • c₁₀) ?_
        rw [← hc_eq, map_sub, map_smul]
        change (prefixComplex hidx (j.1 + 1)).zmodTwoBoundary q c₂ -
            α • (prefixComplex hidx (j.1 + 1)).zmodTwoBoundary q c₂₀ =
          (PreAbstractSimplicialComplex.zmodTwoChainMap hLM q) (z.1 - α • z₀.1)
        rw [map_sub, map_smul]
        exact congrArg₂ (· - ·) (congrArg Subtype.val hc₂)
          (congrArg (α • ·) (congrArg Subtype.val hc₂₀))
      rw [sub_eq_zero.mp hdiff]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · push Not at hex; exact ⟨0, fun w hw ↦ by rw [hex w hw]; exact zero_mem _⟩
  · exact ⟨0, by rw [h_not_q2 hcard]; exact bot_le⟩

/-- Destroyer step bound: adding `idx.symm j` decreases `prefixBetti hidx q j.1` by at most `1`. -/
theorem prefixBetti_step_right_sub_le_one {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx) (j : Fin N) (q : ℕ) :
    prefixBetti hidx q j.1 j.1 - prefixBetti hidx q j.1 (j.1 + 1) ≤ 1 := by
  let hLM := prefixComplex_mono hidx (Nat.le_add_right j.1 1)
  have := finiteDimensional_prefixHomology hidx j.1 q
  rw [prefixBetti_of_le hidx q le_rfl, prefixBetti_of_le hidx q (Nat.le_add_right j.1 1),
    inclusionBetti_eq, inclusionBetti_eq, homMap_id, LinearMap.range_id, finrank_top]
  have hrn := LinearMap.finrank_range_add_finrank_ker (homMap hLM q)
  obtain ⟨⟨w₀, hw₀⟩, _⟩ := ker_homMap_step_sub_span hidx j q
  have hker_le : LinearMap.ker (homMap hLM q) ≤
      Submodule.span (ZMod 2) {(isoHomologyExplicit _ q).symm w₀} := fun v hv ↦ by
    rcases Submodule.mem_span_singleton.mp (hw₀ ((ker_homMap_iff hLM q v).mp hv)) with ⟨a, ha⟩
    exact Submodule.mem_span_singleton.mpr ⟨a, (isoHomologyExplicit _ q).injective
      (by rw [map_smul, LinearEquiv.apply_symm_apply, ha])⟩
  have hfr_ker := (Submodule.finrank_mono hker_le).trans (finrank_span_singleton_le_one _)
  omega

/-- Destroyer step equality: if `(idx.symm j).1.card ≠ q + 2`, `prefixBetti` is unchanged from
`j.1` to `j.1 + 1`. -/
theorem prefixBetti_step_right_eq_of_card_ne {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx) (j : Fin N) {q : ℕ}
    (hcard : (idx.symm j).1.card ≠ q + 2) :
    prefixBetti hidx q j.1 (j.1 + 1) = prefixBetti hidx q j.1 j.1 := by
  let hLM := prefixComplex_mono hidx (Nat.le_add_right j.1 1)
  have := finiteDimensional_prefixHomology hidx j.1 q
  rw [prefixBetti_of_le hidx q le_rfl, prefixBetti_of_le hidx q (Nat.le_add_right j.1 1),
    inclusionBetti_eq, inclusionBetti_eq, homMap_id, LinearMap.range_id, finrank_top]
  have hrn := LinearMap.finrank_range_add_finrank_ker (homMap hLM q)
  have hker_bot : LinearMap.ker (homMap hLM q) = ⊥ := eq_bot_iff.mpr fun v hv ↦ by
    have hv' := (ker_homMap_iff hLM q v).mp hv
    rw [(ker_homMap_step_sub_span hidx j q).2 hcard, Submodule.mem_bot] at hv'
    exact (isoHomologyExplicit _ q).injective (hv'.trans (map_zero _).symm)
  rw [hker_bot, finrank_bot, add_zero] at hrn; exact hrn

end PrefixHomologyBounds

/-! ### 2. Index-Level Pairing Multiplicities, Sum Identities, and Non-Pairing -/

section IndexPairingMultiplicities
variable {V : Type u} {N : ℕ} {K : PreAbstractSimplicialComplex V}

/-- Index-level finite birth/death pairing multiplicity between `i < j` in `Fin N`. -/
noncomputable def indexPairMult {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx) (q : ℕ) (i j : Fin N) : ℕ :=
  if i < j then
    (prefixBetti hidx q (i.1 + 1) j.1 - prefixBetti hidx q i.1 j.1) -
      (prefixBetti hidx q (i.1 + 1) (j.1 + 1) - prefixBetti hidx q i.1 (j.1 + 1))
  else 0

theorem indexPairMult_of_lt {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx) (q : ℕ) {i j : Fin N} (hij : i < j) :
    indexPairMult hidx q i j =
      (prefixBetti hidx q (i.1 + 1) j.1 - prefixBetti hidx q i.1 j.1) -
        (prefixBetti hidx q (i.1 + 1) (j.1 + 1) - prefixBetti hidx q i.1 (j.1 + 1)) :=
  ite_eq_left hij

@[simp] theorem indexPairMult_of_not_lt {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx) (q : ℕ) {i j : Fin N} (hij : ¬ i < j) :
    indexPairMult hidx q i j = 0 :=
  ite_eq_right hij

/-- Index-level unpaired (essential) birth multiplicity at `i : Fin N`. -/
@[expose] noncomputable def indexUnpairedMult {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx) (q : ℕ) (i : Fin N) : ℕ :=
  prefixBetti hidx q (i.1 + 1) N - prefixBetti hidx q i.1 N

theorem indexUnpairedMult_def {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx) (q : ℕ) (i : Fin N) :
    indexUnpairedMult hidx q i = prefixBetti hidx q (i.1 + 1) N - prefixBetti hidx q i.1 N := rfl

/-- Every `indexPairMult` is at most `1`. -/
theorem indexPairMult_le_one {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx) (q : ℕ) (i j : Fin N) :
    indexPairMult hidx q i j ≤ 1 := by
  by_cases hij : i < j
  · rw [indexPairMult_of_lt hidx q hij]
    have := prefixBetti_step_left_sub_le_one hidx i q (Nat.succ_le_of_lt hij); omega
  · rw [indexPairMult_of_not_lt hidx q hij]; omega

/-- Every `indexUnpairedMult` is at most `1`. -/
theorem indexUnpairedMult_le_one {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx) (q : ℕ) (i : Fin N) :
    indexUnpairedMult hidx q i ≤ 1 :=
  prefixBetti_step_left_sub_le_one hidx i q (Nat.succ_le_of_lt i.2)

private lemma sum_Ico_fin_eq {M : Type*} [AddCommMonoid M] (a b : ℕ) (hb : b ≤ N) (g : ℕ → M) :
    (∑ i : Fin N with a ≤ i.1 ∧ i.1 < b, g i.1) = ∑ k ∈ Finset.Ico a b, g k :=
  Finset.sum_bij (fun i _ ↦ i.1)
    (fun _ hi ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2.trans_le hb⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hk⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma sum_Ico_sub_int {a b : ℕ} (hab : a ≤ b) (g : ℕ → ℤ) :
    (∑ k ∈ Finset.Ico a b, (g (k + 1) - g k)) = g b - g a := by
  rw [Finset.sum_sub_distrib, Finset.sum_Ico_add' g a b 1, Finset.sum_Ico_eq_sub _ hab,
    Finset.sum_Ico_eq_sub _ (Nat.add_le_add_right hab 1),
    Finset.sum_range_succ g b, Finset.sum_range_succ g a]
  linarith

/-- Rectangular telescoping sum of `indexPairMult` over `[a₁, a₂) × [b₁, b₂)`. -/
theorem indexPairMult_rect_sum {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx) (q : ℕ) {a₁ a₂ b₁ b₂ : ℕ}
    (ha : a₁ ≤ a₂) (hab : a₂ ≤ b₁) (hb : b₁ ≤ b₂) (hbN : b₂ ≤ N) :
    (∑ i : Fin N with a₁ ≤ i.1 ∧ i.1 < a₂,
      ∑ j : Fin N with b₁ ≤ j.1 ∧ j.1 < b₂, indexPairMult hidx q i j) =
      (prefixBetti hidx q a₂ b₁ - prefixBetti hidx q a₁ b₁) -
        (prefixBetti hidx q a₂ b₂ - prefixBetti hidx q a₁ b₂) := by
  have hcast : ((∑ i : Fin N with a₁ ≤ i.1 ∧ i.1 < a₂,
      ∑ j : Fin N with b₁ ≤ j.1 ∧ j.1 < b₂, indexPairMult hidx q i j : ℕ) : ℤ) =
      ((prefixBetti hidx q a₂ b₁ : ℤ) - prefixBetti hidx q a₁ b₁) -
        ((prefixBetti hidx q a₂ b₂ : ℤ) - prefixBetti hidx q a₁ b₂) := by
    push_cast
    have hinner : ∀ i : Fin N, a₁ ≤ i.1 ∧ i.1 < a₂ →
        (∑ j : Fin N with b₁ ≤ j.1 ∧ j.1 < b₂, (indexPairMult hidx q i j : ℤ)) =
          ((prefixBetti hidx q (i.1 + 1) b₁ : ℤ) - prefixBetti hidx q i.1 b₁) -
            ((prefixBetti hidx q (i.1 + 1) b₂ : ℤ) - prefixBetti hidx q i.1 b₂) := by
      intro i hi
      have hcongr : (∑ j : Fin N with b₁ ≤ j.1 ∧ j.1 < b₂, (indexPairMult hidx q i j : ℤ)) =
          ∑ j : Fin N with b₁ ≤ j.1 ∧ j.1 < b₂,
            (- (((prefixBetti hidx q (i.1 + 1) (j.1 + 1) : ℤ) - prefixBetti hidx q i.1 (j.1 + 1)) -
              ((prefixBetti hidx q (i.1 + 1) j.1 : ℤ) - prefixBetti hidx q i.1 j.1))) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rcases (Finset.mem_filter.mp hj).2 with ⟨hjb₁, _⟩
        have hij : i < j := Fin.lt_def.mpr (by omega)
        have hm₁ := prefixBetti_mono_left hidx q (Nat.le_add_right i.1 1) (by omega : i.1 + 1 ≤ j.1)
        have hm₂ :=
          prefixBetti_mono_left hidx q (Nat.le_add_right i.1 1) (by omega : i.1 + 1 ≤ j.1 + 1)
        have hsub : prefixBetti hidx q (i.1 + 1) (j.1 + 1) - prefixBetti hidx q i.1 (j.1 + 1) ≤
            prefixBetti hidx q (i.1 + 1) j.1 - prefixBetti hidx q i.1 j.1 :=
          prefixBetti_step_left_antitone hidx i q (by omega : i.1 + 1 ≤ j.1)
            (Nat.le_add_right j.1 1)
        rw [indexPairMult_of_lt hidx q hij]
        omega
      rw [hcongr, Finset.sum_neg_distrib, sum_Ico_fin_eq b₁ b₂ hbN (fun k ↦
        ((prefixBetti hidx q (i.1 + 1) (k + 1) : ℤ) - prefixBetti hidx q i.1 (k + 1)) -
          ((prefixBetti hidx q (i.1 + 1) k : ℤ) - prefixBetti hidx q i.1 k)),
        sum_Ico_sub_int hb
          (fun k ↦ (prefixBetti hidx q (i.1 + 1) k : ℤ) - prefixBetti hidx q i.1 k)]
      ring
    rw [Finset.sum_congr rfl fun i hi ↦ hinner i (Finset.mem_filter.mp hi).2,
      sum_Ico_fin_eq a₁ a₂ (hab.trans (hb.trans hbN)) (fun k ↦
        ((prefixBetti hidx q (k + 1) b₁ : ℤ) - prefixBetti hidx q k b₁) -
          ((prefixBetti hidx q (k + 1) b₂ : ℤ) - prefixBetti hidx q k b₂))]
    have hrew : (∑ k ∈ Finset.Ico a₁ a₂,
        (((prefixBetti hidx q (k + 1) b₁ : ℤ) - prefixBetti hidx q k b₁) -
          ((prefixBetti hidx q (k + 1) b₂ : ℤ) - prefixBetti hidx q k b₂))) =
        ∑ k ∈ Finset.Ico a₁ a₂,
          (((prefixBetti hidx q (k + 1) b₁ : ℤ) - prefixBetti hidx q (k + 1) b₂) -
            ((prefixBetti hidx q k b₁ : ℤ) - prefixBetti hidx q k b₂)) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hrew, sum_Ico_sub_int ha (fun k ↦ (prefixBetti hidx q k b₁ : ℤ) - prefixBetti hidx q k b₂)]
    ring
  have hm₁ := prefixBetti_mono_left hidx q ha hab
  have hm₂ := prefixBetti_mono_left hidx q ha (hab.trans hb); omega

/-- Row sum identity: for fixed `i : Fin N`, paired plus unpaired multiplicities equal the creator
jump `prefixBetti hidx q (i.1 + 1) (i.1 + 1) - prefixBetti hidx q i.1 (i.1 + 1) ≤ 1`. -/
theorem sum_indexPairMult_add_unpaired {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx) (q : ℕ) (i : Fin N) :
    (∑ j : Fin N, indexPairMult hidx q i j) + indexUnpairedMult hidx q i =
      prefixBetti hidx q (i.1 + 1) (i.1 + 1) - prefixBetti hidx q i.1 (i.1 + 1) := by
  have hiN : i.1 + 1 ≤ N := by omega
  have hrect := indexPairMult_rect_sum hidx q (Nat.le_add_right i.1 1) le_rfl hiN le_rfl
  have hflt : Finset.univ.filter (fun x : Fin N ↦ i.1 ≤ x.1 ∧ x.1 < i.1 + 1) = {i} := by
    ext x; simp [Fin.ext_iff]; omega
  have hlhs : (∑ x : Fin N with i.1 ≤ x.1 ∧ x.1 < i.1 + 1,
      ∑ j : Fin N with i.1 + 1 ≤ j.1 ∧ j.1 < N, indexPairMult hidx q x j) =
      ∑ j : Fin N, indexPairMult hidx q i j := by
    rw [hflt, Finset.sum_singleton]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, j.2, and_true, not_le] at hj
    exact indexPairMult_of_not_lt hidx q fun hlt ↦ by omega
  have hant := prefixBetti_step_left_antitone hidx i q le_rfl hiN
  have hm₁ := prefixBetti_mono_left hidx q (Nat.le_add_right i.1 1) le_rfl
  have hm₂ := prefixBetti_mono_left hidx q (Nat.le_add_right i.1 1) hiN
  rw [hlhs] at hrect; rw [indexUnpairedMult_def]; omega

/-- Column sum identity: for fixed `j : Fin N`, the sum of `indexPairMult hidx q i j` over `i`
equals the destroyer drop `prefixBetti hidx q j.1 j.1 - prefixBetti hidx q j.1 (j.1 + 1) ≤ 1`. -/
theorem sum_indexPairMult_col {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx) (q : ℕ) (j : Fin N) :
    (∑ i : Fin N, indexPairMult hidx q i j) =
      prefixBetti hidx q j.1 j.1 - prefixBetti hidx q j.1 (j.1 + 1) := by
  have hjN : j.1 + 1 ≤ N := by omega
  have hrect := indexPairMult_rect_sum hidx q (Nat.zero_le j.1) le_rfl
    (Nat.le_add_right j.1 1) hjN
  have hflt : Finset.univ.filter (fun y : Fin N ↦ j.1 ≤ y.1 ∧ y.1 < j.1 + 1) = {j} := by
    ext y; simp [Fin.ext_iff]; omega
  have hlhs : (∑ i : Fin N with 0 ≤ i.1 ∧ i.1 < j.1,
      ∑ y : Fin N with j.1 ≤ y.1 ∧ y.1 < j.1 + 1, indexPairMult hidx q i y) =
      ∑ i : Fin N, indexPairMult hidx q i j := by
    simp only [hflt, Finset.sum_singleton]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le, not_lt] at hi
    exact indexPairMult_of_not_lt hidx q (not_lt_of_ge hi)
  rw [hlhs, prefixBetti_zero_left, prefixBetti_zero_left] at hrect; omega

private lemma ker_homMap_le_range_of_not_subset
    {idx₀ : TauCeti.SetLike.Face K ≃ Fin N} (hidx₀ : IsFaceCompatibleOrder K idx₀)
    {σ τ : TauCeti.SetLike.Face K} (hadj_idx : (idx₀ σ : ℕ) + 1 = idx₀ τ)
    (hnsub : ¬ (σ.1 ⊆ τ.1)) (q : ℕ) (hcσ : σ.1.card = q + 1) (hcτ : τ.1.card = q + 2) :
    LinearMap.ker (homMap (prefixComplex_mono hidx₀ (Nat.le_add_right ((idx₀ σ : ℕ) + 1) 1)) q) ≤
      LinearMap.range (homMap (prefixComplex_mono hidx₀ (Nat.le_add_right (idx₀ σ : ℕ) 1)) q) := by
  let k := (idx₀ σ : ℕ)
  let h₁ := prefixComplex_mono hidx₀ (Nat.le_add_right k 1)
  let h₂ := prefixComplex_mono hidx₀ (Nat.le_add_right (k + 1) 1)
  intro v hv
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (isoHomologyExplicit _ q v)
  obtain ⟨c₂, hc₂⟩ := (Submodule.Quotient.mk_eq_zero _).mp (hz ▸ (ker_homMap_iff h₂ q v).mp hv)
  let s0 : (prefixComplex hidx₀ (k + 1)).Simplex q :=
    ⟨σ.1, mem_prefixComplex_iff.mpr ⟨σ.2, by simp [k]⟩, hcσ⟩
  let s0_2 : (prefixComplex hidx₀ (k + 2)).Simplex q :=
    PreAbstractSimplicialComplex.Simplex.mapOfLE h₂ s0
  let t0 : (prefixComplex hidx₀ (k + 2)).Simplex (q + 1) :=
    ⟨τ.1, (face_mem_prefixComplex_iff hidx₀ (k + 2) τ).mpr (by omega), hcτ⟩
  have hz_s0 : z.1 s0 = 0 := by
    obtain ⟨c₁, hc₁⟩ : c₂ - c₂ t0 • Finsupp.single t0 1 ∈
        LinearMap.range (PreAbstractSimplicialComplex.zmodTwoChainMap h₂ (q + 1)) := by
      refine chain_mem_range_of_support h₂ fun ρ hρ ↦ ?_
      obtain ⟨hρK, hlt⟩ := mem_prefixComplex_iff.mp ρ.2.1
      refine mem_prefixComplex_iff.mpr
        ⟨hρK, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) fun heq ↦ ?_⟩
      have hρK' : (⟨ρ.1, hρK⟩ : TauCeti.SetLike.Face K) = τ :=
        idx₀.injective (Fin.ext (heq.trans hadj_idx))
      have hρeq : ρ = t0 := Subtype.ext (congrArg (Subtype.val : TauCeti.SetLike.Face K → _) hρK')
      subst hρeq; exact (Finsupp.mem_support_iff.mp hρ) (by simp)
    obtain ⟨c₀, rfl⟩ : c₁ ∈
        LinearMap.range (PreAbstractSimplicialComplex.zmodTwoChainMap h₁ (q + 1)) := by
      refine chain_mem_range_of_support h₁ fun ρ _ ↦ ?_
      obtain ⟨hρK, hlt⟩ := mem_prefixComplex_iff.mp ρ.2.1
      have hne_σ : (⟨ρ.1, hρK⟩ : TauCeti.SetLike.Face K) ≠ σ := fun heq ↦ by
        have hc := ρ.2.2; rw [congrArg (fun x ↦ x.1.card) heq, hcσ] at hc; omega
      exact mem_prefixComplex_iff.mpr ⟨hρK, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt)
        (Fin.val_ne_iff.mpr (idx₀.injective.ne hne_σ))⟩
    have hcomm1 := LinearMap.congr_fun
      (PreAbstractSimplicialComplex.zmodTwoBoundary_comp_zmodTwoChainMap h₁ q) c₀
    have hcomm2 := LinearMap.congr_fun
      (PreAbstractSimplicialComplex.zmodTwoBoundary_comp_zmodTwoChainMap h₂ q)
      (PreAbstractSimplicialComplex.zmodTwoChainMap h₁ (q + 1) c₀)
    simp only [LinearMap.coe_comp, Function.comp_apply] at hcomm1 hcomm2
    have hbd1 : (PreAbstractSimplicialComplex.zmodTwoChainMap h₂ q
        ((prefixComplex hidx₀ (k + 1)).zmodTwoBoundary q
          (PreAbstractSimplicialComplex.zmodTwoChainMap h₁ (q + 1) c₀))) s0_2 = 0 := by
      rw [hcomm1, ← LinearMap.comp_apply, PreAbstractSimplicialComplex.zmodTwoChainMap_comp,
        PreAbstractSimplicialComplex.zmodTwoChainMap_def, Finsupp.lmapDomain_apply]
      refine Finsupp.mapDomain_of_notMem_range _ _ fun ⟨ρ₀, hρ₀⟩ ↦ ?_
      have hρ₀_val : ρ₀.1 = σ.1 :=
        congrArg (Subtype.val : (prefixComplex hidx₀ (k + 2)).Simplex q → _) hρ₀
      have hsub : (⟨ρ₀.1, (mem_prefixComplex_iff.mp ρ₀.2.1).1⟩ : TauCeti.SetLike.Face K) = σ :=
        Subtype.ext hρ₀_val
      have hval_k : (idx₀ ⟨ρ₀.1, (mem_prefixComplex_iff.mp ρ₀.2.1).1⟩ : ℕ) = k := by
        rw [hsub]
      exact absurd (mem_prefixComplex_iff.mp ρ₀.2.1).2 (by omega)
    have hcoeff : ((prefixComplex hidx₀ (k + 2)).zmodTwoBoundary q c₂) s0_2 = z.1 s0 := by
      rw [show (prefixComplex hidx₀ (k + 2)).zmodTwoBoundary q c₂ =
          PreAbstractSimplicialComplex.zmodTwoChainMap h₂ q z.1 from congrArg Subtype.val hc₂,
        PreAbstractSimplicialComplex.zmodTwoChainMap_def, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_apply_of_injective
          (PreAbstractSimplicialComplex.Simplex.mapOfLE_injective h₂)]
    rw [← hcoeff, eq_add_of_sub_eq hc₁.symm, map_add, map_smul, Finsupp.add_apply,
      Finsupp.smul_apply, PreAbstractSimplicialComplex.zmodTwoBoundary_single, one_smul,
      PreAbstractSimplicialComplex.zmodTwoBoundaryCell_apply_of_not_subset hnsub,
      smul_zero, add_zero, hcomm2, hbd1]
  have hc_symm : (idx₀.symm (idx₀ σ)).1.card = q + 1 := by simpa using hcσ
  have hs0_eq : (⟨(idx₀.symm (idx₀ σ)).1,
      (mem_prefixComplex_succ_iff hidx₀ (idx₀ σ) _).mpr (Or.inr rfl), hc_symm⟩ :
      (prefixComplex hidx₀ (k + 1)).Simplex q) = s0 :=
    Subtype.ext (congrArg (Subtype.val : TauCeti.SetLike.Face K → _) (idx₀.symm_apply_apply σ))
  obtain ⟨w, hw⟩ := cycle_mem_range_of_coeff_zero hidx₀ (idx₀ σ) hc_symm z (hs0_eq ▸ hz_s0)
  refine ⟨(isoHomologyExplicit _ q).symm w, (isoHomologyExplicit _ q).injective ?_⟩
  rw [isoHomologyExplicit_homMap, LinearEquiv.apply_symm_apply, hw, hz]

/-- Non-pairing of adjacent independent simplices: whenever
`(idx σ : ℕ) + 1 = idx τ` and `¬ (σ.1 ⊆ τ.1)`, `indexPairMult hidx q (idx σ) (idx τ) = 0`. -/
theorem indexPairMult_eq_zero_of_succ_not_subset
    {idx : TauCeti.SetLike.Face K ≃ Fin N} (hidx : IsFaceCompatibleOrder K idx)
    {σ τ : TauCeti.SetLike.Face K} (hadj : (idx σ : ℕ) + 1 = idx τ)
    (hnsub : ¬ (σ.1 ⊆ τ.1)) (q : ℕ) :
    indexPairMult hidx q (idx σ) (idx τ) = 0 := by
  let k := (idx σ : ℕ)
  have hlt : idx σ < idx τ := Fin.lt_def.mpr (by omega)
  by_cases hcσ : σ.1.card = q + 1
  · by_cases hcτ : τ.1.card = q + 2
    · have hker := ker_homMap_le_range_of_not_subset hidx hadj hnsub q hcσ hcτ
      let h₁ := prefixComplex_mono hidx (Nat.le_add_right k 1)
      let h₂ := prefixComplex_mono hidx (Nat.le_add_right (k + 1) 1)
      let T := homMap h₂ q; let W := LinearMap.range (homMap h₁ q)
      have := finiteDimensional_prefixHomology hidx (k + 1) q
      have hrn_all := LinearMap.finrank_range_add_finrank_ker T
      have hrn_res := LinearMap.finrank_range_add_finrank_ker (T.domRestrict W)
      have hker_eq : Module.finrank (ZMod 2) (LinearMap.ker (T.domRestrict W)) =
          Module.finrank (ZMod 2) (LinearMap.ker T) :=
        LinearEquiv.finrank_eq
          { toFun := fun x ↦ ⟨x.1.1, x.2⟩, invFun := fun y ↦ ⟨⟨y.1, hker y.2⟩, y.2⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
            map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      rw [hker_eq] at hrn_res
      have hrange_res : LinearMap.range (T.domRestrict W) =
          LinearMap.range (homMap (h₁.trans h₂) q) := by
        rw [← homMap_comp h₁ h₂ q, LinearMap.range_comp]
        ext y; simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Submodule.mem_map,
          Subtype.exists]
        exact ⟨fun ⟨x, hx, hy⟩ ↦ ⟨x, hx, hy⟩, fun ⟨x, hx, hy⟩ ↦ ⟨x, hx, hy⟩⟩
      have hfr_W : Module.finrank (ZMod 2) W = prefixBetti hidx q k (k + 1) :=
        (prefixBetti_of_le hidx q (Nat.le_add_right k 1)).symm
      have hfr_top : Module.finrank (ZMod 2)
          ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V q).obj
            (prefixComplex hidx (k + 1))) = prefixBetti hidx q (k + 1) (k + 1) := by
        rw [prefixBetti_of_le hidx q le_rfl, inclusionBetti_eq, homMap_id,
          LinearMap.range_id, finrank_top]
      rw [hrange_res, show Module.finrank (ZMod 2) (LinearMap.range (homMap (h₁.trans h₂) q)) =
          prefixBetti hidx q k (k + 2) from (prefixBetti_of_le hidx q (by omega)).symm] at hrn_res
      rw [show Module.finrank (ZMod 2) (LinearMap.range T) = prefixBetti hidx q (k + 1) (k + 2)
          from (prefixBetti_of_le hidx q (Nat.le_add_right (k + 1) 1)).symm] at hrn_all
      have hm1 := prefixBetti_mono_left hidx q (Nat.le_add_right k 1) le_rfl
      have hm2 := prefixBetti_mono_left hidx q (Nat.le_add_right k 1) (Nat.le_add_right (k + 1) 1)
      have hm3 := prefixBetti_mono_right hidx q le_rfl (Nat.le_add_right (k + 1) 1)
      have hm4 := prefixBetti_mono_right hidx q (Nat.le_add_right k 1) (Nat.le_add_right (k + 1) 1)
      rw [indexPairMult_of_lt hidx q hlt, ← hadj]
      change (prefixBetti hidx q (k + 1) (k + 1) - prefixBetti hidx q k (k + 1)) -
        (prefixBetti hidx q (k + 1) (k + 2) - prefixBetti hidx q k (k + 2)) = 0
      omega
    · have hcol := sum_indexPairMult_col hidx q (idx τ)
      rw [prefixBetti_step_right_eq_of_card_ne hidx (idx τ) (by simpa using hcτ),
        Nat.sub_self] at hcol
      exact (Finset.sum_eq_zero_iff.mp hcol) (idx σ) (Finset.mem_univ _)
  · rw [indexPairMult_of_lt hidx q hlt,
      prefixBetti_step_left_eq_of_card_ne hidx (idx σ) (Nat.succ_le_of_lt hlt)
        (by simpa using hcσ),
      prefixBetti_step_left_eq_of_card_ne hidx (idx σ) (by omega) (by simpa using hcσ)]
    omega

end IndexPairingMultiplicities

end Papers.arxiv_2210_05124

end
