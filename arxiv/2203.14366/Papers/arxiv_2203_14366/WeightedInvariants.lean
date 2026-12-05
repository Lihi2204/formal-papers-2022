module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himadri Shekhar Chakraborty, Tsuyoshi
   Miezaki, Chong Zheng, "Weighted Tutte-Grothendieck polynomials of graphs", arXiv:2203.14366,
   https://arxiv.org/abs/2203.14366, DOI: https://doi.org/10.1007/s00373-023-02702-3. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14366.TutteGrothendieck
public import Papers.arxiv_2203_14366.WeightedChromatic
public import Papers.arxiv_2203_14366.WeightedTutte
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism

/-!
# Weighted Invariants for Graphs and Matroids, Generalized Recipe, and Log-Concavity

Weighted Tutte-Grothendieck invariants `weightedTGInv`, weighted Tutte invariants
`weightedTutteInv`, and weighted chromatic invariants `weightedChromaticInv` obtained by summing
over all bijective ground-set labelings, Reynolds-averaging invariance theorems, harmonic
vanishing, the negative resolution of Problem 6.1, sharp repairs and single-bridge counterexamples
for the generalized harmonic recipe theorem and its chromatic specialization, and the equivalence
between weighted chromatic and deletion-chromatic log-concavity conjectures under standard Lean
axioms (`arXiv:2203.14366`).

## Main declarations
- `cycleMatroidIsoOfGraphIso`: cycle-matroid isomorphism induced by a multigraph isomorphism.
- `weightedTGPoly_congr_iso`, `weightedTGInv_constOne`, `weightedTGInv_congr_iso`,
  `weightedTGPoly_reynoldsSum_indep`, `weightedTGInv_eq_weightedTGPoly_reynoldsSum`,
  `weightedTGPoly_of_isPermInvariant_indep`, `weightedTGInv_of_isPermInvariant`,
  `weightedTGInv_eq_zero_of_mem_harmonicSpace`: weighted Tutte-Grothendieck invariants.
- `weightedTuttePoly_congr_iso`, `weightedTutteInv_constOne`, `weightedTutteInv_congr_iso`,
  `weightedTutteInv_cycleMatroid_congr_iso`, `weightedTuttePoly_reynoldsSum_indep`,
  `weightedTutteInv_eq_weightedTuttePoly_reynoldsSum`,
  `weightedTuttePoly_of_isPermInvariant_indep`, `weightedTutteInv_of_isPermInvariant`,
  `weightedTutteInv_eq_zero_of_mem_harmonicSpace`: weighted Tutte invariants.
- `tuttePoly_eq_implies_weightedTutteInv_eq`, `no_pair_same_tuttePoly_ne_weightedTutteInv`:
  negative resolution of Problem 6.1 showing `weightedTutteInv` is determined by `tuttePoly`.
- `weightedChromaticInv_constOne`, `weightedChromaticInv_congr_iso`,
  `weightedChromaticPoly_reynoldsSum_indep`,
  `weightedChromaticInv_eq_weightedChromaticPoly_reynoldsSum`,
  `weightedChromaticPoly_of_isPermInvariant_indep`, `weightedChromaticInv_of_isPermInvariant`,
  `weightedChromaticInv_eq_zero_of_mem_harmonicSpace`: weighted chromatic invariants.
- `weightedHarmDualInv`, `weightedHarmDualInv_eq_weightedTutteInv_eval`,
  `weightedTGInv_eq_harmonic_recipe`, `weightedChromaticInv_eq_weightedTutteInv_aeval`,
  `weightedTGInv_zero_deg_eq_recipe`, `weightedChromaticInv_zero_deg_eq_weightedTutteInv_aeval`,
  `genHarmRecipe_counterexample`, `weightedChromaticInv_recipe_counterexample`: generalized recipe
  repairs and concrete counterexamples.
- `weightedChromaticAltSeq`, `SymmetricWeightedChromaticLogConcaveFor`,
  `SymmetricWeightedChromaticLogConcaveConjecture`,
  `symmetricWeightedChromaticLogConcaveConjecture_iff_deletionChromaticSumLogConcaveConjecture`:
  weighted chromatic log-concavity conjecture and its equivalence to deletion-chromatic
  log-concavity.

## Source correspondence (`main.tex`)
- `\label{Equ:PhiHat}`, `\label{Thm:PhiInv}`: `weightedTGInv_constOne`,
  `weightedTGInv_congr_iso`, `weightedTGPoly_reynoldsSum_indep`,
  `weightedTGInv_eq_weightedTGPoly_reynoldsSum`, `weightedTGPoly_of_isPermInvariant_indep`,
  `weightedTGInv_of_isPermInvariant`, `weightedTGInv_eq_zero_of_mem_harmonicSpace`.
- `\label{Thm:WeightedTutteInv}`: `weightedTutteInv_constOne`, `weightedTutteInv_congr_iso`,
  `weightedTutteInv_cycleMatroid_congr_iso`, `weightedTuttePoly_reynoldsSum_indep`,
  `weightedTutteInv_eq_weightedTuttePoly_reynoldsSum`,
  `weightedTuttePoly_of_isPermInvariant_indep`, `weightedTutteInv_of_isPermInvariant`,
  `weightedTutteInv_eq_zero_of_mem_harmonicSpace`.
- Problem 6.1: `tuttePoly_eq_implies_weightedTutteInv_eq`,
  `no_pair_same_tuttePoly_ne_weightedTutteInv`.
- `\label{Thm:GenHarmRecipe}`, Corollary 6.1, and weighted chromatic invariant:
  `weightedChromaticInv_congr_iso`, `weightedChromaticInv_eq_weightedChromaticPoly_reynoldsSum`,
  `weightedChromaticInv_of_isPermInvariant`, `weightedChromaticInv_eq_zero_of_mem_harmonicSpace`,
  `weightedHarmDualInv`, `weightedHarmDualInv_eq_weightedTutteInv_eval`,
  `weightedTGInv_eq_harmonic_recipe`, `weightedChromaticInv_eq_weightedTutteInv_aeval`,
  `genHarmRecipe_counterexample`, `weightedChromaticInv_recipe_counterexample`.
- Conjecture 6.1: `weightedChromaticAltSeq`, `SymmetricWeightedChromaticLogConcaveFor`,
  `SymmetricWeightedChromaticLogConcaveConjecture`,
  `symmetricWeightedChromaticLogConcaveConjecture_iff_deletionChromaticSumLogConcaveConjecture`.

## Formalization notes
- In `\label{Thm:GenHarmRecipe}` and its chromatic specialization Corollary 6.1, `arXiv:2203.14366`
  omits the harmonic hypothesis $f \in \mathrm{Harm}_d(\Omega)$ (or the $d = 0$ restriction, or
  the replacement of $\widehat{\Phi}_f$ by the dual invariant $\widehat{P}_f$) as well as
  nonzero parameter conditions $\alpha \neq 0, \beta \neq 0$; `genHarmRecipe_counterexample` and
  `weightedChromaticInv_recipe_counterexample` refute both literal statements on
  `singleBridgeGraph` for $d = 1$.
-/

public section

namespace Papers.arxiv_2203_14366

open Finset Johnson
open scoped Graph Matroid Set.Notation

/-! ### Cycle-matroid isomorphism and graph/matroid transport helpers -/

section IsomorphismTransport

private def isoRestrictGraph {α β α' β' : Type*} {G : Graph α β} {H : Graph α' β'}
    (φ : G.Iso H) (A : Set β) : (G.restrict A).Iso (H.restrict (φ.mapEdgeSet A)) where
  vertexEquiv :=
    { toFun x := ⟨_, (H.vertexSet_restrict _).symm.subset
        (φ.vertexEquiv ⟨x.1, (G.vertexSet_restrict A).subset x.2⟩).2⟩
      invFun y := ⟨_, (G.vertexSet_restrict A).symm.subset
        (φ.vertexEquiv.symm ⟨y.1, (H.vertexSet_restrict _).subset y.2⟩).2⟩
      left_inv _ := by ext; simp
      right_inv _ := by ext; simp }
  edgeEquiv :=
    { toFun e := ⟨_, (H.edgeSet_restrict _).symm.subset ⟨(φ.edgeEquiv ⟨e.1,
        ((G.edgeSet_restrict A).subset e.2).1⟩).2, (φ.mem_mapEdgeSet_iff A _).mpr
          (by simpa using ((G.edgeSet_restrict A).subset e.2).2)⟩⟩
      invFun d := ⟨_, (G.edgeSet_restrict A).symm.subset ⟨(φ.edgeEquiv.symm ⟨d.1,
        ((H.edgeSet_restrict _).subset d.2).1⟩).2,
        (φ.mem_mapEdgeSet_iff A ⟨d.1, ((H.edgeSet_restrict _).subset d.2).1⟩).mp
          ((H.edgeSet_restrict _).subset d.2).2⟩⟩
      left_inv _ := by ext; simp
      right_inv _ := by ext; simp }
  map_isLink_iff e x y := by
    simp only [Graph.restrict_isLink]
    have he := (G.edgeSet_restrict A).subset e.2
    have hmem := (φ.mem_mapEdgeSet_iff A (φ.edgeEquiv ⟨e.1, he.1⟩)).mpr (by simpa using he.2)
    have hlink := φ.map_isLink_iff ⟨e.1, he.1⟩ ⟨x.1, (G.vertexSet_restrict A).subset x.2⟩
      ⟨y.1, (G.vertexSet_restrict A).subset y.2⟩
    exact ⟨fun ⟨_, hl⟩ ↦ ⟨he.2, hlink.mp hl⟩, fun ⟨_, hl⟩ ↦ ⟨hmem, hlink.mpr hl⟩⟩

private theorem ncard_mapEdgeSet_eq {α β α' β' : Type*} {G : Graph α β} {H : Graph α' β'}
    (φ : G.Iso H) {A : Set β} (hA : A ⊆ E(G)) : (φ.mapEdgeSet A).ncard = A.ncard := by
  have heqG : E(G.restrict A) = A := by rw [Graph.edgeSet_restrict, Set.inter_eq_right.mpr hA]
  have heqH : E(H.restrict (φ.mapEdgeSet A)) = φ.mapEdgeSet A := by
    rw [Graph.edgeSet_restrict, Set.inter_eq_right.mpr (φ.mapEdgeSet_subset_edgeSet A)]
  calc (φ.mapEdgeSet A).ncard
      = E(H.restrict (φ.mapEdgeSet A)).ncard := congrArg Set.ncard heqH.symm
    _ = E(G.restrict A).ncard := (Nat.card_congr (isoRestrictGraph φ A).edgeEquiv).symm
    _ = A.ncard := congrArg Set.ncard heqG

private theorem mapEdgeSet_sdiff_eq {α β α' β' : Type*} {G : Graph α β} {H : Graph α' β'}
    (φ : G.Iso H) (A : Set β) : φ.mapEdgeSet (E(G) \ A) = E(H) \ φ.mapEdgeSet A := by
  ext y
  by_cases hy : y ∈ E(H)
  · rw [Set.mem_sdiff, and_iff_right hy]
    calc y ∈ φ.mapEdgeSet (E(G) \ A)
        ↔ ((⟨y, hy⟩ : ↥E(H)) : β') ∈ φ.mapEdgeSet (E(G) \ A) := Iff.rfl
      _ ↔ (φ.edgeEquiv.symm ⟨y, hy⟩).1 ∈ E(G) \ A := φ.mem_mapEdgeSet_iff _ _
      _ ↔ (φ.edgeEquiv.symm ⟨y, hy⟩).1 ∉ A := by simp [(φ.edgeEquiv.symm ⟨y, hy⟩).2]
      _ ↔ y ∉ φ.mapEdgeSet A := not_congr (φ.mem_mapEdgeSet_iff A ⟨y, hy⟩).symm
  · exact iff_of_false (fun h ↦ hy (φ.mapEdgeSet_subset_edgeSet _ h)) (fun h ↦ hy h.1)

/-- Matroid isomorphism `G.cycleMatroid.Iso H.cycleMatroid` induced by a multigraph
isomorphism `φ : G.Iso H`. -/
noncomputable def cycleMatroidIsoOfGraphIso {α β α' β' : Type*} {G : Graph α β}
    {H : Graph α' β'} (φ : G.Iso H) : G.cycleMatroid.Iso H.cycleMatroid :=
  let e : ↥G.cycleMatroid.E ≃ ↥H.cycleMatroid.E :=
    { toFun x := ⟨(φ.edgeEquiv ⟨x.1, G.cycleMatroid_ground ▸ x.2⟩).1,
        H.cycleMatroid_ground.symm ▸ (φ.edgeEquiv _).2⟩
      invFun y := ⟨(φ.edgeEquiv.symm ⟨y.1, H.cycleMatroid_ground ▸ y.2⟩).1,
        G.cycleMatroid_ground.symm ▸ (φ.edgeEquiv.symm _).2⟩
      left_inv x := Subtype.ext <| by
        simp
      right_inv y := Subtype.ext <| by
        simp }
  Matroid.Iso.ofForallIndep e fun I ↦ by
    have himg : ((↑) '' (e '' I) : Set β') = φ.mapEdgeSet ((↑) '' I) := by
      ext y
      constructor
      · rintro ⟨_, ⟨x, hxI, rfl⟩, rfl⟩
        change ((φ.edgeEquiv ⟨x.1, G.cycleMatroid_ground ▸ x.2⟩ : ↥E(H)) : β') ∈
          φ.mapEdgeSet ((↑) '' I)
        rw [φ.mem_mapEdgeSet_iff]
        simpa using Set.mem_image_of_mem Subtype.val hxI
      · intro hy
        have hyH : y ∈ E(H) := φ.mapEdgeSet_subset_edgeSet _ hy
        have hxmem := (φ.mem_mapEdgeSet_iff ((↑) '' I) ⟨y, hyH⟩).mp hy
        rcases hxmem with ⟨x, hxI, hxval⟩
        refine ⟨e x, ⟨x, hxI, rfl⟩, ?_⟩
        have hsub : (⟨x.1, G.cycleMatroid_ground ▸ x.2⟩ : ↥E(G)) = φ.edgeEquiv.symm ⟨y, hyH⟩ :=
          Subtype.ext hxval
        simpa [e] using congrArg Subtype.val (Equiv.apply_symm_apply φ.edgeEquiv ⟨y, hyH⟩ ▸
          congrArg φ.edgeEquiv hsub)
    have hsubG : ((↑) '' I : Set β) ⊆ E(G) := by
      rintro x ⟨w, _, rfl⟩; exact G.cycleMatroid_ground ▸ w.2
    rw [himg, G.cycleMatroid_indep_iff, H.cycleMatroid_indep_iff, and_iff_right hsubG,
      and_iff_right (φ.mapEdgeSet_subset_edgeSet _), (isoRestrictGraph φ ((↑) '' I)).isForest_iff]

@[simp] theorem cycleMatroidIsoOfGraphIso_toEquiv_coe {α β α' β' : Type*} {G : Graph α β}
    {H : Graph α' β'} (φ : G.Iso H) (x : ↥G.cycleMatroid.E) :
    ((cycleMatroidIsoOfGraphIso φ).toEquiv x : β') =
      (φ.edgeEquiv ⟨x.1, G.cycleMatroid_ground ▸ x.2⟩ : β') := by
  simp [cycleMatroidIsoOfGraphIso]

@[simp] theorem cycleMatroidIsoOfGraphIso_image {α β α' β' : Type*} {G : Graph α β}
    {H : Graph α' β'} (φ : G.Iso H) {A : Set β} (_hA : A ⊆ E(G)) :
    (cycleMatroidIsoOfGraphIso φ).image A = φ.mapEdgeSet A := by
  ext y
  by_cases hy : y ∈ E(H)
  · have hyM : y ∈ H.cycleMatroid.E := H.cycleMatroid_ground.symm ▸ hy
    have hsub : (⟨y, hyM⟩ : ↥H.cycleMatroid.E) =
        (cycleMatroidIsoOfGraphIso φ).toEquiv
          ⟨(φ.edgeEquiv.symm ⟨y, hy⟩).1, G.cycleMatroid_ground.symm ▸
            (φ.edgeEquiv.symm ⟨y, hy⟩).2⟩ := by
      ext; simp
    rw [Matroid.Iso.image_def, ← show ((⟨y, hy⟩ : ↥E(H)) : β') = y from rfl,
      φ.mem_mapEdgeSet_iff A ⟨y, hy⟩]
    constructor
    · rintro ⟨_, ⟨x, hxA, rfl⟩, hxy⟩
      have hxe : φ.edgeEquiv ⟨x.1, G.cycleMatroid_ground ▸ x.2⟩ = ⟨y, hy⟩ :=
        Subtype.ext (by simpa using hxy)
      simpa [← hxe] using hxA
    · intro hxA
      refine ⟨(cycleMatroidIsoOfGraphIso φ).toEquiv
          ⟨(φ.edgeEquiv.symm ⟨y, hy⟩).1, G.cycleMatroid_ground.symm ▸
            (φ.edgeEquiv.symm ⟨y, hy⟩).2⟩,
        ⟨⟨(φ.edgeEquiv.symm ⟨y, hy⟩).1, G.cycleMatroid_ground.symm ▸
            (φ.edgeEquiv.symm ⟨y, hy⟩).2⟩, hxA, rfl⟩, by simp⟩
  · refine iff_of_false ?_ (fun h ↦ hy (φ.mapEdgeSet_subset_edgeSet _ h))
    intro h
    exact hy (H.cycleMatroid_ground ▸ (cycleMatroidIsoOfGraphIso φ).image_subset_ground A h)

private lemma labelImage_matroidIso_image {β₁ β₂ Ω : Type*} [Fintype Ω] {M₁ : Matroid β₁}
    {M₂ : Matroid β₂} (e : M₁.Iso M₂) (s : ↥M₂.E → Ω) (A : Set β₁) :
    labelImage s (e.image A) = labelImage (s ∘ ⇑e.toEquiv) A := by
  refine labelImage_congr_equiv e.toEquiv s fun y ↦ ?_
  simp only [Matroid.Iso.image_def, Set.mem_image, Set.mem_preimage, Subtype.coe_inj]
  constructor
  · rintro ⟨_, ⟨x, hxA, rfl⟩, hxy⟩
    simpa [← hxy] using hxA
  · intro hy
    exact ⟨y, ⟨e.toEquiv.symm y, hy, by simp⟩, rfl⟩

/-- Transport of `univTGPoly` along a multigraph isomorphism `φ : G.Iso H`. -/
theorem univTGPoly_congr_iso {α α' β β' Ω : Type*} [Fintype Ω]
    {G : Graph α β} {H : Graph α' β'} [Finite V(G)] [Finite E(G)] [Finite V(H)] [Finite E(H)]
    (φ : G.Iso H) (s : ↥E(H) → Ω) (X Y a b : ℝ) :
    univTGPoly G (s ∘ ⇑φ.edgeEquiv) X Y a b = univTGPoly H s X Y a b := by
  classical
  let eSub : {A : Set β // A ⊆ E(G)} ≃ {B : Set β' // B ⊆ E(H)} :=
    { toFun A := ⟨φ.mapEdgeSet A.1, φ.mapEdgeSet_subset_edgeSet A.1⟩
      invFun B := ⟨φ.symm.mapEdgeSet B.1, φ.symm.mapEdgeSet_subset_edgeSet B.1⟩
      left_inv A := Subtype.ext (φ.symm_mapEdgeSet_mapEdgeSet A.2)
      right_inv B := Subtype.ext (by
        have h := φ.symm.symm_mapEdgeSet_mapEdgeSet B.2; rwa [φ.symm_symm] at h) }
  let eM := cycleMatroidIsoOfGraphIso φ
  rw [univTGPoly_eq_finsum_rk, univTGPoly_eq_finsum_rk, ← finsum_comp_equiv eSub]
  refine finsum_congr fun A ↦ ?_
  have hAG : A.1 ⊆ G.cycleMatroid.E := G.cycleMatroid_ground.symm ▸ A.2
  have himg : eM.image A.1 = φ.mapEdgeSet A.1 := cycleMatroidIsoOfGraphIso_image φ A.2
  have hlab : labelImage s (E(H) \ φ.mapEdgeSet A.1) =
      labelImage (s ∘ ⇑φ.edgeEquiv) (E(G) \ A.1) :=
    labelImage_congr_equiv φ.edgeEquiv s fun y ↦ by
      simp only [Set.mem_sdiff, y.2, (φ.edgeEquiv.symm y).2, true_and]
      exact not_congr (φ.mem_mapEdgeSet_iff A.1 y)
  simp only [eSub, Equiv.coe_fn_mk]
  rw [← himg, eM.corank_image hAG, eM.rk_image hAG, eM.nullity_image hAG, himg, hlab,
    ← mapEdgeSet_sdiff_eq, ncard_mapEdgeSet_eq φ Set.sdiff_subset]

/-- Transport of `weightedTGPolyWith` along a multigraph isomorphism `φ : G.Iso H`. -/
theorem weightedTGPolyWith_congr_iso {α α' β β' Ω : Type*} [Fintype Ω] (w : Finset Ω → ℝ)
    {G : Graph α β} {H : Graph α' β'} [Finite V(G)] [Finite E(G)] [Finite V(H)] [Finite E(H)]
    (φ : G.Iso H) (s : ↥E(H) → Ω) (X Y a b : ℝ) :
    weightedTGPolyWith w G (s ∘ ⇑φ.edgeEquiv) X Y a b = weightedTGPolyWith w H s X Y a b := by
  classical
  rw [weightedTGPolyWith_def, weightedTGPolyWith_def, univTGPoly_congr_iso φ s X Y a b]

/-- Transport of `weightedTGPoly` along a multigraph isomorphism `φ : G.Iso H`. -/
theorem weightedTGPoly_congr_iso {α α' β β' Ω : Type*} [Fintype Ω] {d : ℕ} (f : Space Ω d)
    {G : Graph α β} {H : Graph α' β'} [Finite V(G)] [Finite E(G)] [Finite V(H)] [Finite E(H)]
    (φ : G.Iso H) (s : ↥E(H) → Ω) (X Y a b : ℝ) :
    weightedTGPoly f G (s ∘ ⇑φ.edgeEquiv) X Y a b = weightedTGPoly f H s X Y a b := by
  rw [weightedTGPoly_def, weightedTGPoly_def,
    weightedTGPolyWith_congr_iso (upwardExt f) φ s X Y a b]

/-- Transport of `univHarmDualPoly` along a multigraph isomorphism `φ : G.Iso H`. -/
theorem univHarmDualPoly_congr_iso {α α' β β' Ω : Type*} [Fintype Ω]
    {G : Graph α β} {H : Graph α' β'} [Finite V(G)] [Finite E(G)] [Finite V(H)] [Finite E(H)]
    (φ : G.Iso H) (s : ↥E(H) → Ω) (X Y a b : ℝ) :
    univHarmDualPoly G (s ∘ ⇑φ.edgeEquiv) X Y a b = univHarmDualPoly H s X Y a b := by
  classical
  let eSub : {A : Set β // A ⊆ E(G)} ≃ {B : Set β' // B ⊆ E(H)} :=
    { toFun A := ⟨φ.mapEdgeSet A.1, φ.mapEdgeSet_subset_edgeSet A.1⟩
      invFun B := ⟨φ.symm.mapEdgeSet B.1, φ.symm.mapEdgeSet_subset_edgeSet B.1⟩
      left_inv A := Subtype.ext (φ.symm_mapEdgeSet_mapEdgeSet A.2)
      right_inv B := Subtype.ext (by
        have h := φ.symm.symm_mapEdgeSet_mapEdgeSet B.2; rwa [φ.symm_symm] at h) }
  let eM := cycleMatroidIsoOfGraphIso φ
  rw [univHarmDualPoly_eq_finsum_rk, univHarmDualPoly_eq_finsum_rk, ← finsum_comp_equiv eSub]
  refine finsum_congr fun A ↦ ?_
  have hAG : A.1 ⊆ G.cycleMatroid.E := G.cycleMatroid_ground.symm ▸ A.2
  have himg : eM.image A.1 = φ.mapEdgeSet A.1 := cycleMatroidIsoOfGraphIso_image φ A.2
  have hlab : labelImage s (φ.mapEdgeSet A.1) = labelImage (s ∘ ⇑φ.edgeEquiv) A.1 :=
    labelImage_congr_equiv φ.edgeEquiv s fun y ↦ φ.mem_mapEdgeSet_iff A.1 y
  simp only [eSub, Equiv.coe_fn_mk]
  rw [← himg, eM.corank_image hAG, eM.rk_image hAG, eM.nullity_image hAG, himg,
    ← mapEdgeSet_sdiff_eq, ncard_mapEdgeSet_eq φ Set.sdiff_subset, hlab]

/-- Transport of `weightedHarmDualPolyWith` along a multigraph isomorphism `φ : G.Iso H`. -/
theorem weightedHarmDualPolyWith_congr_iso {α α' β β' Ω : Type*} [Fintype Ω]
    (w : Finset Ω → ℝ) {G : Graph α β} {H : Graph α' β'} [Finite V(G)] [Finite E(G)]
    [Finite V(H)] [Finite E(H)] (φ : G.Iso H) (s : ↥E(H) → Ω) (X Y a b : ℝ) :
    weightedHarmDualPolyWith w G (s ∘ ⇑φ.edgeEquiv) X Y a b =
      weightedHarmDualPolyWith w H s X Y a b := by
  classical
  rw [weightedHarmDualPolyWith_def, weightedHarmDualPolyWith_def,
    univHarmDualPoly_congr_iso φ s X Y a b]

/-- Transport of `weightedHarmDualPoly` along a multigraph isomorphism `φ : G.Iso H`. -/
theorem weightedHarmDualPoly_congr_iso {α α' β β' Ω : Type*} [Fintype Ω] {d : ℕ}
    (f : Space Ω d) {G : Graph α β} {H : Graph α' β'} [Finite V(G)] [Finite E(G)]
    [Finite V(H)] [Finite E(H)] (φ : G.Iso H) (s : ↥E(H) → Ω) (X Y a b : ℝ) :
    weightedHarmDualPoly f G (s ∘ ⇑φ.edgeEquiv) X Y a b = weightedHarmDualPoly f H s X Y a b := by
  rw [weightedHarmDualPoly_def, weightedHarmDualPoly_def,
    weightedHarmDualPolyWith_congr_iso (upwardExt f) φ s X Y a b]

/-- Transport of `univTuttePoly` along a matroid isomorphism `e : M₁.Iso M₂`. -/
theorem univTuttePoly_congr_iso {β₁ β₂ Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {M₁ : Matroid β₁} {M₂ : Matroid β₂} (e : M₁.Iso M₂) (s : ↥M₂.E → Ω) :
    univTuttePoly M₁ (s ∘ ⇑e.toEquiv) = univTuttePoly M₂ s := by
  let eSub : {A : Set β₁ // A ⊆ M₁.E} ≃ {B : Set β₂ // B ⊆ M₂.E} :=
    { toFun A := ⟨e.image A.1, e.image_subset_ground A.1⟩
      invFun B := ⟨e.symm.image B.1, e.symm.image_subset_ground B.1⟩
      left_inv A := Subtype.ext (e.symm_image_image A.2)
      right_inv B := Subtype.ext (e.image_symm_image B.2) }
  rw [univTuttePoly_def, univTuttePoly_def, ← finsum_comp_equiv eSub]
  refine finsum_congr fun A ↦ ?_
  simp only [eSub, Equiv.coe_fn_mk]
  rw [labelImage_matroidIso_image e s A.1, e.corank_image A.2, e.nullity_image A.2]

/-- Transport of `weightedTuttePolyWith` along a matroid isomorphism `e : M₁.Iso M₂`. -/
theorem weightedTuttePolyWith_congr_iso {β₁ β₂ Ω : Type*} [Fintype Ω] (w : Finset Ω → ℝ)
    {M₁ : Matroid β₁} {M₂ : Matroid β₂} (e : M₁.Iso M₂) (s : ↥M₂.E → Ω) :
    weightedTuttePolyWith w M₁ (s ∘ ⇑e.toEquiv) = weightedTuttePolyWith w M₂ s := by
  classical
  rw [weightedTuttePolyWith_def, weightedTuttePolyWith_def, univTuttePoly_congr_iso e s]

/-- Transport of `weightedTuttePoly` along a matroid isomorphism `e : M₁.Iso M₂`. -/
theorem weightedTuttePoly_congr_iso {β₁ β₂ Ω : Type*} [Fintype Ω] {d : ℕ} (f : Space Ω d)
    {M₁ : Matroid β₁} {M₂ : Matroid β₂} (e : M₁.Iso M₂) (s : ↥M₂.E → Ω) :
    weightedTuttePoly f M₁ (s ∘ ⇑e.toEquiv) = weightedTuttePoly f M₂ s := by
  rw [weightedTuttePoly_def, weightedTuttePoly_def,
    weightedTuttePolyWith_congr_iso (upwardExt f) e s]

end IsomorphismTransport

/-! ### Scalar linearity and zero lemmas for weighted TG and Tutte polynomials -/

section PolynomialLinearity
variable {α β Ω : Type*} [Fintype Ω]

@[simp] theorem weightedTGPoly_zero {d : ℕ} (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (s : ↥E(G) → Ω) (X Y a b : ℝ) : weightedTGPoly (0 : Space Ω d) G s X Y a b = 0 := by
  have : Finite {A : Set β // A ⊆ E(G)} := (Set.toFinite E(G)).powerset.to_subtype
  let _ : Fintype {A : Set β // A ⊆ E(G)} := Fintype.ofFinite _
  rw [weightedTGPoly_eq_finsum_rk, finsum_eq_sum_of_fintype]
  exact sum_eq_zero fun _ _ ↦ by simp

/-- Scalar homogeneity of `weightedTGPoly` in the slice weight `f : Space Ω d`. -/
theorem weightedTGPoly_smul {d : ℕ} (c : ℝ) (f : Space Ω d) (G : Graph α β) [Finite V(G)]
    [Finite E(G)] (s : ↥E(G) → Ω) (X Y a b : ℝ) :
    weightedTGPoly (c • f) G s X Y a b = c * weightedTGPoly f G s X Y a b := by
  have : Finite {A : Set β // A ⊆ E(G)} := (Set.toFinite E(G)).powerset.to_subtype
  let _ : Fintype {A : Set β // A ⊆ E(G)} := Fintype.ofFinite _
  rw [weightedTGPoly_eq_finsum_rk, weightedTGPoly_eq_finsum_rk, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Finset.mul_sum]
  exact sum_congr rfl fun A _ ↦ by rw [upwardExt_smul]; ring

@[simp] theorem weightedTuttePoly_zero {d : ℕ} (M : Matroid β) [M.Finite] (s : ↥M.E → Ω) :
    weightedTuttePoly (0 : Space Ω d) M s = 0 := by
  have : Finite {A : Set β // A ⊆ M.E} := M.ground_finite.powerset.to_subtype
  let _ : Fintype {A : Set β // A ⊆ M.E} := Fintype.ofFinite _
  rw [weightedTuttePoly_eq_finsum, finsum_eq_sum_of_fintype]
  exact sum_eq_zero fun _ _ ↦ by simp

/-- Scalar homogeneity of `weightedTuttePoly` in the slice weight `f : Space Ω d`. -/
theorem weightedTuttePoly_smul {d : ℕ} (c : ℝ) (f : Space Ω d) (M : Matroid β) [M.Finite]
    (s : ↥M.E → Ω) :
    weightedTuttePoly (c • f) M s = MvPolynomial.C c * weightedTuttePoly f M s := by
  have : Finite {A : Set β // A ⊆ M.E} := M.ground_finite.powerset.to_subtype
  let _ : Fintype {A : Set β // A ⊆ M.E} := Fintype.ofFinite _
  rw [weightedTuttePoly_eq_finsum, weightedTuttePoly_eq_finsum, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Finset.mul_sum]
  exact sum_congr rfl fun A _ ↦ by rw [upwardExt_smul, map_mul]; ring

end PolynomialLinearity

/-! ### Weighted T--G invariants (`Thm:PhiInv`) -/

section WeightedTGInvariant
variable {α α' β β' Ω : Type*} [Fintype Ω] {d : ℕ}

/-- At the degree-`0` unit weight `constOne Ω`, `weightedTGPoly` is independent of the edge
labeling `s` and invariant under multigraph isomorphism `φ : G.Iso H`. -/
theorem weightedTGPoly_constOne_congr_iso {G : Graph α β} {H : Graph α' β'} [Finite V(G)]
    [Finite E(G)] [Finite V(H)] [Finite E(H)] (φ : G.Iso H) (s₁ : ↥E(G) → Ω) (s₂ : ↥E(H) → Ω)
    (X Y a b : ℝ) :
    weightedTGPoly (constOne Ω) G s₁ X Y a b = weightedTGPoly (constOne Ω) H s₂ X Y a b := by
  have h1 : weightedTGPoly (constOne Ω) G s₁ X Y a b =
      weightedTGPoly (constOne Ω) G (s₂ ∘ ⇑φ.edgeEquiv) X Y a b := by
    rw [weightedTGPoly_eq_finsum_rk, weightedTGPoly_eq_finsum_rk]
    exact finsum_congr fun A ↦ by rw [upwardExt_constOne, upwardExt_constOne]
  exact h1.trans (weightedTGPoly_congr_iso (constOne Ω) φ s₂ X Y a b)

/-- `weightedTGInv` is invariant under multigraph isomorphism `φ : G.Iso H`. -/
theorem weightedTGInv_congr_iso (f : Space Ω d) {G : Graph α β} {H : Graph α' β'} [Finite V(G)]
    [Finite E(G)] [Finite V(H)] [Finite E(H)] (φ : G.Iso H) (X Y a b : ℝ) :
    weightedTGInv f G X Y a b = weightedTGInv f H X Y a b := by
  let e : (↥E(H) ≃ Ω) ≃ (↥E(G) ≃ Ω) :=
    { toFun s := φ.edgeEquiv.trans s
      invFun t := φ.edgeEquiv.symm.trans t
      left_inv _ := by ext; simp
      right_inv _ := by ext; simp }
  rw [weightedTGInv_def, weightedTGInv_def, ← finsum_comp_equiv e]
  exact finsum_congr fun s ↦ weightedTGPoly_congr_iso f φ (⇑s) X Y a b

/-- Evaluating `weightedTGPoly (reynoldsSum f)` at a bijective labeling `s : ↥E(G) ≃ Ω` equals
`weightedTGInv f G`. -/
theorem weightedTGInv_eq_weightedTGPoly_reynoldsSum [DecidableEq Ω] (f : Space Ω d)
    (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : ↥E(G) ≃ Ω) (X Y a b : ℝ) :
    weightedTGInv f G X Y a b = weightedTGPoly (reynoldsSum f) G (⇑s) X Y a b := by
  have : Finite {A : Set β // A ⊆ E(G)} := (Set.toFinite E(G)).powerset.to_subtype
  let _ : Fintype {A : Set β // A ⊆ E(G)} := Fintype.ofFinite _
  let ePerm : Equiv.Perm Ω ≃ (↥E(G) ≃ Ω) :=
    { toFun σ := s.trans σ, invFun t := s.symm.trans t,
      left_inv _ := by ext; simp, right_inv _ := by ext; simp }
  let _ : Fintype (↥E(G) ≃ Ω) := Fintype.ofEquiv (Equiv.Perm Ω) ePerm
  rw [weightedTGInv_def, finsum_eq_sum_of_fintype, ← Equiv.sum_comp ePerm]
  simp_rw [ePerm, Equiv.coe_fn_mk, weightedTGPoly_eq_finsum_rk, finsum_eq_sum_of_fintype]
  rw [sum_comm]
  refine sum_congr rfl fun A _ ↦ ?_
  simp_rw [← mul_sum, labelImage_trans_perm, sum_perm_upwardExt_map]

/-- Across isomorphic finite graphs and arbitrary bijective edge labelings `s₁ : ↥E(G) ≃ Ω` and
`s₂ : ↥E(H) ≃ Ω`, `weightedTGPoly (reynoldsSum f)` is independent of the choice of labeling and
isomorphism class. -/
theorem weightedTGPoly_reynoldsSum_indep [DecidableEq Ω] (f : Space Ω d) {G : Graph α β}
    {H : Graph α' β'} [Finite V(G)] [Finite E(G)] [Finite V(H)] [Finite E(H)] (φ : G.Iso H)
    (s₁ : ↥E(G) ≃ Ω) (s₂ : ↥E(H) ≃ Ω) (X Y a b : ℝ) :
    weightedTGPoly (reynoldsSum f) G (⇑s₁) X Y a b =
      weightedTGPoly (reynoldsSum f) H (⇑s₂) X Y a b := by
  rw [← weightedTGInv_eq_weightedTGPoly_reynoldsSum f G s₁,
    ← weightedTGInv_eq_weightedTGPoly_reynoldsSum f H s₂, weightedTGInv_congr_iso f φ]

/-- For a permutation-invariant slice function `f`, `weightedTGPoly f` is independent of the
bijective labeling and invariant under multigraph isomorphism `φ : G.Iso H`. -/
theorem weightedTGPoly_of_isPermInvariant_indep {f : Space Ω d} (hf : IsPermInvariant f)
    {G : Graph α β} {H : Graph α' β'} [Finite V(G)] [Finite E(G)] [Finite V(H)] [Finite E(H)]
    (φ : G.Iso H) (s₁ : ↥E(G) ≃ Ω) (s₂ : ↥E(H) ≃ Ω) (X Y a b : ℝ) :
    weightedTGPoly f G (⇑s₁) X Y a b = weightedTGPoly f H (⇑s₂) X Y a b := by
  classical
  have hfac : ((Fintype.card Ω).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hrey := weightedTGPoly_reynoldsSum_indep f φ s₁ s₂ X Y a b
  rw [reynoldsSum_of_isPermInvariant hf, weightedTGPoly_smul, weightedTGPoly_smul] at hrey
  exact mul_left_cancel₀ hfac hrey

/-- For a permutation-invariant slice function `f` and any bijective labeling `s : ↥E(G) ≃ Ω`,
`weightedTGInv f G` equals `(Fintype.card Ω)! * weightedTGPoly f G (⇑s)`. -/
theorem weightedTGInv_of_isPermInvariant {f : Space Ω d} (hf : IsPermInvariant f)
    (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : ↥E(G) ≃ Ω) (X Y a b : ℝ) :
    weightedTGInv f G X Y a b =
      ((Fintype.card Ω).factorial : ℝ) * weightedTGPoly f G (⇑s) X Y a b := by
  classical
  rw [weightedTGInv_eq_weightedTGPoly_reynoldsSum f G s, reynoldsSum_of_isPermInvariant hf,
    weightedTGPoly_smul]

/-- At the degree-`0` unit weight `constOne Ω`, for any bijective labeling `s₀ : ↥E(G) ≃ Ω`,
`weightedTGInv (constOne Ω) G` equals `(Fintype.card Ω)! * weightedTGPoly (constOne Ω) G (⇑s₀)`. -/
theorem weightedTGInv_constOne (G : Graph α β) [Finite V(G)] [Finite E(G)] (s₀ : ↥E(G) ≃ Ω)
    (X Y a b : ℝ) :
    weightedTGInv (constOne Ω) G X Y a b =
      ((Fintype.card Ω).factorial : ℝ) * weightedTGPoly (constOne Ω) G (⇑s₀) X Y a b :=
  weightedTGInv_of_isPermInvariant (constSlice_zero Ω ▸ isPermInvariant_constSlice Ω 0) G s₀ X Y a b

/-- Harmonic vanishing for `weightedTGInv`: if `d ≠ 0` and `f ∈ harmonicSpace Ω d`, then
`weightedTGInv f G = 0`. -/
theorem weightedTGInv_eq_zero_of_mem_harmonicSpace [DecidableEq Ω] (hd : d ≠ 0) {f : Space Ω d}
    (hf : f ∈ harmonicSpace Ω d) (G : Graph α β) [Finite V(G)] [Finite E(G)] (X Y a b : ℝ) :
    weightedTGInv f G X Y a b = 0 := by
  by_cases hne : Nonempty (↥E(G) ≃ Ω)
  · obtain ⟨s⟩ := hne
    rw [weightedTGInv_eq_weightedTGPoly_reynoldsSum f G s,
      reynoldsSum_eq_zero_of_mem_harmonicSpace hd hf, weightedTGPoly_zero]
  · rw [weightedTGInv_def, @finsum_of_isEmpty _ _ _ (not_nonempty_iff.mp hne)]

end WeightedTGInvariant

/-! ### Weighted Tutte invariants (`Thm:WeightedTutteInv`) -/

section WeightedTutteInvariant
variable {β β₁ β₂ α α' Ω : Type*} [Fintype Ω] {d : ℕ}

/-- `weightedTutteInv` is invariant under matroid isomorphism `e : M₁.Iso M₂`. -/
theorem weightedTutteInv_congr_iso (f : Space Ω d) {M₁ : Matroid β₁} {M₂ : Matroid β₂}
    (e : M₁.Iso M₂) : weightedTutteInv f M₁ = weightedTutteInv f M₂ := by
  let eqv : (↥M₂.E ≃ Ω) ≃ (↥M₁.E ≃ Ω) :=
    { toFun s := e.toEquiv.trans s, invFun t := e.toEquiv.symm.trans t,
      left_inv _ := by ext; simp, right_inv _ := by ext; simp }
  rw [weightedTutteInv_def, weightedTutteInv_def, ← finsum_comp_equiv eqv]
  exact finsum_congr fun s ↦ weightedTuttePoly_congr_iso f e (⇑s)

/-- `weightedTutteInv f G.cycleMatroid` is invariant under multigraph isomorphism `φ : G.Iso H`. -/
theorem weightedTutteInv_cycleMatroid_congr_iso {β' : Type*} (f : Space Ω d) {G : Graph α β}
    {H : Graph α' β'} (φ : G.Iso H) :
    weightedTutteInv f G.cycleMatroid = weightedTutteInv f H.cycleMatroid :=
  weightedTutteInv_congr_iso f (cycleMatroidIsoOfGraphIso φ)

/-- Evaluating `weightedTuttePoly (reynoldsSum f)` at a bijective labeling `s : ↥M.E ≃ Ω` equals
`weightedTutteInv f M`. -/
theorem weightedTutteInv_eq_weightedTuttePoly_reynoldsSum [DecidableEq Ω] (f : Space Ω d)
    (M : Matroid β) [M.Finite] (s : ↥M.E ≃ Ω) :
    weightedTutteInv f M = weightedTuttePoly (reynoldsSum f) M (⇑s) := by
  have : Finite {A : Set β // A ⊆ M.E} := M.ground_finite.powerset.to_subtype
  let _ : Fintype {A : Set β // A ⊆ M.E} := Fintype.ofFinite _
  let ePerm : Equiv.Perm Ω ≃ (↥M.E ≃ Ω) :=
    { toFun σ := s.trans σ, invFun t := s.symm.trans t,
      left_inv _ := by ext; simp, right_inv _ := by ext; simp }
  let _ : Fintype (↥M.E ≃ Ω) := Fintype.ofEquiv (Equiv.Perm Ω) ePerm
  rw [weightedTutteInv_def, finsum_eq_sum_of_fintype, ← Equiv.sum_comp ePerm]
  simp_rw [ePerm, Equiv.coe_fn_mk, weightedTuttePoly_eq_finsum, finsum_eq_sum_of_fintype]
  rw [sum_comm]
  refine sum_congr rfl fun A _ ↦ ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← map_sum]
  simp_rw [labelImage_trans_perm, sum_perm_upwardExt_map]

/-- Across isomorphic finite matroids and arbitrary bijective labelings `s₁ : ↥M₁.E ≃ Ω` and
`s₂ : ↥M₂.E ≃ Ω`, `weightedTuttePoly (reynoldsSum f)` is independent of the choice of labeling and
isomorphism class. -/
theorem weightedTuttePoly_reynoldsSum_indep [DecidableEq Ω] (f : Space Ω d) {M₁ : Matroid β₁}
    {M₂ : Matroid β₂} [M₁.Finite] [M₂.Finite] (e : M₁.Iso M₂) (s₁ : ↥M₁.E ≃ Ω)
    (s₂ : ↥M₂.E ≃ Ω) :
    weightedTuttePoly (reynoldsSum f) M₁ (⇑s₁) = weightedTuttePoly (reynoldsSum f) M₂ (⇑s₂) := by
  rw [← weightedTutteInv_eq_weightedTuttePoly_reynoldsSum f M₁ s₁,
    ← weightedTutteInv_eq_weightedTuttePoly_reynoldsSum f M₂ s₂, weightedTutteInv_congr_iso f e]

/-- For a permutation-invariant slice function `f`, `weightedTuttePoly f` is independent of the
bijective labeling and invariant under matroid isomorphism `e : M₁.Iso M₂`. -/
theorem weightedTuttePoly_of_isPermInvariant_indep {f : Space Ω d} (hf : IsPermInvariant f)
    {M₁ : Matroid β₁} {M₂ : Matroid β₂} [M₁.Finite] [M₂.Finite] (e : M₁.Iso M₂)
    (s₁ : ↥M₁.E ≃ Ω) (s₂ : ↥M₂.E ≃ Ω) :
    weightedTuttePoly f M₁ (⇑s₁) = weightedTuttePoly f M₂ (⇑s₂) := by
  classical
  have hfac : ((Fintype.card Ω).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hrey := weightedTuttePoly_reynoldsSum_indep f e s₁ s₂
  rw [reynoldsSum_of_isPermInvariant hf, weightedTuttePoly_smul, weightedTuttePoly_smul] at hrey
  have h1 : MvPolynomial.C ((Fintype.card Ω).factorial : ℝ) * weightedTuttePoly f M₁ (⇑s₁) =
      MvPolynomial.C ((Fintype.card Ω).factorial : ℝ) * weightedTuttePoly f M₂ (⇑s₂) := hrey
  have hC : MvPolynomial.C ((Fintype.card Ω).factorial : ℝ) ≠ (0 : MvPolynomial (Fin 2) ℝ) :=
    fun h ↦ hfac (by simpa using congrArg (MvPolynomial.eval ![0, 0]) h)
  exact mul_left_cancel₀ hC h1

/-- For a permutation-invariant slice function `f` and any bijective labeling `s : ↥M.E ≃ Ω`,
`weightedTutteInv f M` equals `(Fintype.card Ω)! • weightedTuttePoly f M (⇑s)`. -/
theorem weightedTutteInv_of_isPermInvariant {f : Space Ω d} (hf : IsPermInvariant f)
    (M : Matroid β) [M.Finite] (s : ↥M.E ≃ Ω) :
    weightedTutteInv f M = ((Fintype.card Ω).factorial : ℝ) • weightedTuttePoly f M (⇑s) := by
  classical
  rw [weightedTutteInv_eq_weightedTuttePoly_reynoldsSum f M s, reynoldsSum_of_isPermInvariant hf,
    weightedTuttePoly_smul, MvPolynomial.smul_eq_C_mul]

/-- At the degree-`0` unit weight `constOne Ω`, for any bijective labeling `s₀ : ↥M.E ≃ Ω`,
`weightedTutteInv (constOne Ω) M` equals `(Fintype.card Ω)! • M.tuttePoly` (cast to `ℝ`). -/
theorem weightedTutteInv_constOne (M : Matroid β) [M.Finite] (s₀ : ↥M.E ≃ Ω) :
    weightedTutteInv (constOne Ω) M =
      ((Fintype.card Ω).factorial : ℝ) • MvPolynomial.map (Int.castRingHom ℝ) M.tuttePoly := by
  rw [weightedTutteInv_of_isPermInvariant (constSlice_zero Ω ▸ isPermInvariant_constSlice Ω 0) M
    s₀, weightedTuttePoly_constOne]

/-- Harmonic vanishing for `weightedTutteInv`: if `d ≠ 0` and `f ∈ harmonicSpace Ω d`, then
`weightedTutteInv f M = 0`. -/
theorem weightedTutteInv_eq_zero_of_mem_harmonicSpace [DecidableEq Ω] (hd : d ≠ 0) {f : Space Ω d}
    (hf : f ∈ harmonicSpace Ω d) (M : Matroid β) (s_fin : M.Finite) :
    weightedTutteInv f M = 0 := by
  by_cases hne : Nonempty (↥M.E ≃ Ω)
  · obtain ⟨s⟩ := hne
    rw [weightedTutteInv_eq_weightedTuttePoly_reynoldsSum f M s,
      reynoldsSum_eq_zero_of_mem_harmonicSpace hd hf, weightedTuttePoly_zero]
  · rw [weightedTutteInv_def, @finsum_of_isEmpty _ _ _ (not_nonempty_iff.mp hne)]

end WeightedTutteInvariant

/-! ### Negative resolution of Problem 6.1 -/

section Problem61

private lemma coeff_shift_tuttePoly {β : Type*} (M : Matroid β) [M.Finite] (i j : ℕ) :
    (MvPolynomial.aeval ![(MvPolynomial.X 0 + 1 : MvPolynomial (Fin 2) ℤ), MvPolynomial.X 1 + 1]
        M.tuttePoly).coeff (Finsupp.single 0 i + Finsupp.single 1 j) =
      (Nat.card {A : Set β // A ⊆ M.E ∧ M.corank A = i ∧ M.nullity A = j} : ℤ) := by
  classical
  have hfinE : Finite {A : Set β // A ⊆ M.E} := M.ground_finite.powerset.to_subtype
  let _ : Fintype {A : Set β // A ⊆ M.E} := Fintype.ofFinite _
  have hP : (MvPolynomial.aeval ![(MvPolynomial.X 0 + 1 : MvPolynomial (Fin 2) ℤ),
        MvPolynomial.X 1 + 1] M.tuttePoly) =
      ∑ A : {A : Set β // A ⊆ M.E},
        MvPolynomial.monomial (Finsupp.single 0 (M.corank A.1) +
          Finsupp.single 1 (M.nullity A.1)) (1 : ℤ) := by
    rw [M.tuttePoly_def, finsum_eq_sum_of_fintype, map_sum]
    refine sum_congr rfl fun A _ ↦ ?_
    simp only [map_mul, map_pow, map_sub, map_one, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, add_sub_cancel_right]
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul]
  let eqv : {A : Set β // A ⊆ M.E ∧ M.corank A = i ∧ M.nullity A = j} ≃
      {A : {A : Set β // A ⊆ M.E} // M.corank A.1 = i ∧ M.nullity A.1 = j} :=
    { toFun A := ⟨⟨A.1, A.2.1⟩, A.2.2⟩
      invFun A := ⟨A.1.1, A.1.2, A.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [hP, MvPolynomial.coeff_sum, Nat.card_congr eqv, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
  refine sum_congr rfl fun A _ ↦ ?_
  simp only [MvPolynomial.coeff_monomial]
  have heq : (Finsupp.single (0 : Fin 2) (M.corank A.1) +
        Finsupp.single 1 (M.nullity A.1) = Finsupp.single 0 i + Finsupp.single 1 j) ↔
      (M.corank A.1 = i ∧ M.nullity A.1 = j) := by
    refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
    · simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
    · simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
  by_cases hcond : M.corank A.1 = i ∧ M.nullity A.1 = j
  · simp [hcond]
  · simp [show ¬ (Finsupp.single (0 : Fin 2) (M.corank A.1) +
      Finsupp.single 1 (M.nullity A.1) = Finsupp.single 0 i + Finsupp.single 1 j) from
        mt heq.mp hcond, hcond]

private lemma rank_le_of_tuttePoly_eq {γ₁ γ₂ : Type*} (N₁ : Matroid γ₁) (N₂ : Matroid γ₂)
    [N₁.Finite] [N₂.Finite] (hN : N₁.tuttePoly = N₂.tuttePoly) : N₁.rank ≤ N₂.rank := by
  classical
  have hc := congrArg (fun p : MvPolynomial (Fin 2) ℤ ↦
    (MvPolynomial.aeval ![(MvPolynomial.X 0 + 1 : MvPolynomial (Fin 2) ℤ), MvPolynomial.X 1 + 1]
      p).coeff (Finsupp.single 0 N₁.rank + Finsupp.single 1 0)) hN
  rw [coeff_shift_tuttePoly N₁, coeff_shift_tuttePoly N₂] at hc
  have hc_nat : Nat.card {A : Set γ₁ // A ⊆ N₁.E ∧ N₁.corank A = N₁.rank ∧ N₁.nullity A = 0} =
      Nat.card {A : Set γ₂ // A ⊆ N₂.E ∧ N₂.corank A = N₁.rank ∧ N₂.nullity A = 0} :=
    Int.ofNat.inj hc
  have : Finite {A : Set γ₁ // A ⊆ N₁.E} := N₁.ground_finite.powerset.to_subtype
  have : Finite {A : Set γ₂ // A ⊆ N₂.E} := N₂.ground_finite.powerset.to_subtype
  have : Finite {A : Set γ₁ // A ⊆ N₁.E ∧ N₁.corank A = N₁.rank ∧ N₁.nullity A = 0} :=
    Finite.of_injective
      (fun A : {A : Set γ₁ // A ⊆ N₁.E ∧ N₁.corank A = N₁.rank ∧ N₁.nullity A = 0} ↦
        (⟨A.1, A.2.1⟩ : {A : Set γ₁ // A ⊆ N₁.E}))
      fun _ _ h ↦ Subtype.ext (congrArg (fun x : {A : Set γ₁ // A ⊆ N₁.E} ↦ x.1) h)
  have : Finite {A : Set γ₂ // A ⊆ N₂.E ∧ N₂.corank A = N₁.rank ∧ N₂.nullity A = 0} :=
    Finite.of_injective
      (fun A : {A : Set γ₂ // A ⊆ N₂.E ∧ N₂.corank A = N₁.rank ∧ N₂.nullity A = 0} ↦
        (⟨A.1, A.2.1⟩ : {A : Set γ₂ // A ⊆ N₂.E}))
      fun _ _ h ↦ Subtype.ext (congrArg (fun x : {A : Set γ₂ // A ⊆ N₂.E} ↦ x.1) h)
  have hpos : 0 < Nat.card
      {A : Set γ₁ // A ⊆ N₁.E ∧ N₁.corank A = N₁.rank ∧ N₁.nullity A = 0} :=
    Nat.card_pos_iff.mpr ⟨⟨⟨∅, Set.empty_subset _, N₁.corank_empty, N₁.nullity_empty⟩⟩,
      inferInstance⟩
  obtain ⟨⟨B, _, hBcor, _⟩⟩ := Nat.card_pos_iff.mp (hc_nat ▸ hpos) |>.1
  have := N₂.rk_add_corank B
  omega

private lemma rank_eq_of_tuttePoly_eq {β₁ β₂ : Type*} {M₁ : Matroid β₁} {M₂ : Matroid β₂}
    [M₁.Finite] [M₂.Finite] (hT : M₁.tuttePoly = M₂.tuttePoly) : M₁.rank = M₂.rank :=
  le_antisymm (rank_le_of_tuttePoly_eq M₁ M₂ hT) (rank_le_of_tuttePoly_eq M₂ M₁ hT.symm)

private lemma weightedTuttePoly_constSlice_eq_sum_fiber {γ Ω : Type*} [Fintype Ω] {d : ℕ}
    (N : Matroid γ) [N.Finite] (s : ↥N.E ≃ Ω) {rk0 ncard0 : ℕ} (hrN : N.rank = rk0)
    (hnN : N.E.ncard = ncard0) :
    weightedTuttePoly (constSlice Ω d) N (⇑s) =
      ∑ ij ∈ Finset.range (rk0 + 1) ×ˢ Finset.range (ncard0 + 1),
        (Nat.card {A : Set γ // A ⊆ N.E ∧ N.corank A = ij.1 ∧ N.nullity A = ij.2}) •
          (MvPolynomial.C ((((rk0 + ij.2 - ij.1).choose d : ℕ) : ℝ)) *
            (MvPolynomial.X 0 - 1) ^ ij.1 * (MvPolynomial.X 1 - 1) ^ ij.2) := by
  classical
  have : Finite {A : Set γ // A ⊆ N.E} := N.ground_finite.powerset.to_subtype
  let _ : Fintype {A : Set γ // A ⊆ N.E} := Fintype.ofFinite _
  let S : Finset (ℕ × ℕ) := Finset.range (rk0 + 1) ×ˢ Finset.range (ncard0 + 1)
  let term : ℕ × ℕ → MvPolynomial (Fin 2) ℝ := fun ij ↦
    MvPolynomial.C ((((rk0 + ij.2 - ij.1).choose d : ℕ) : ℝ)) *
      (MvPolynomial.X 0 - 1) ^ ij.1 * (MvPolynomial.X 1 - 1) ^ ij.2
  rw [weightedTuttePoly_eq_finsum, finsum_eq_sum_of_fintype]
  have hterm_eq : (∑ A : {A : Set γ // A ⊆ N.E},
        MvPolynomial.C (upwardExt (constSlice Ω d) (labelImage (⇑s) A.1)) *
          (MvPolynomial.X 0 - 1) ^ N.corank A.1 * (MvPolynomial.X 1 - 1) ^ N.nullity A.1) =
      ∑ A : {A : Set γ // A ⊆ N.E}, term (N.corank A.1, N.nullity A.1) := by
    refine sum_congr rfl fun A _ ↦ ?_
    have hcardA : A.1.ncard = rk0 + N.nullity A.1 - N.corank A.1 := by
      have h1 := N.rk_add_corank A.1
      have h2 := N.rk_add_nullity (X := A.1) (by
        rw [Set.inter_eq_self_of_subset_left A.2]; exact N.set_finite A.1 A.2)
      rw [Set.inter_eq_self_of_subset_left A.2] at h2
      omega
    rw [upwardExt_constSlice, card_labelImage_of_equiv s A.2, hcardA]
  have hmaps : ∀ A ∈ (Finset.univ : Finset {A : Set γ // A ⊆ N.E}),
      (N.corank A.1, N.nullity A.1) ∈ S := fun A _ ↦ by
    have h1 := N.rk_add_corank A.1
    have h2 := N.rk_add_nullity (X := A.1) (by
      rw [Set.inter_eq_self_of_subset_left A.2]; exact N.set_finite A.1 A.2)
    rw [Set.inter_eq_self_of_subset_left A.2] at h2
    have h3 := Set.ncard_le_ncard A.2 N.ground_finite
    simp only [S, Finset.mem_product, Finset.mem_range]; omega
  rw [hterm_eq, ← Finset.sum_fiberwise_of_maps_to (t := S) hmaps
    (fun A ↦ term (N.corank A.1, N.nullity A.1))]
  refine sum_congr rfl fun ij _ ↦ ?_
  have hfiber : (∑ A ∈ Finset.univ.filter (fun A : {A : Set γ // A ⊆ N.E} ↦
        (N.corank A.1, N.nullity A.1) = ij), term (N.corank A.1, N.nullity A.1)) =
      ∑ _ ∈ Finset.univ.filter (fun A : {A : Set γ // A ⊆ N.E} ↦
        (N.corank A.1, N.nullity A.1) = ij), term ij :=
    sum_congr rfl fun A hA ↦ by rw [(Finset.mem_filter.mp hA).2]
  rw [hfiber, Finset.sum_const]
  let eqv : {A : Set γ // A ⊆ N.E ∧ N.corank A = ij.1 ∧ N.nullity A = ij.2} ≃
      {A : {A : Set γ // A ⊆ N.E} // (N.corank A.1, N.nullity A.1) = ij} :=
    { toFun A := ⟨⟨A.1, A.2.1⟩, Prod.ext A.2.2.1 A.2.2.2⟩
      invFun A := ⟨A.1.1, A.1.2, congrArg Prod.fst A.2, congrArg Prod.snd A.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma weightedTuttePoly_constSlice_eq_of_tuttePoly_eq {β₁ β₂ Ω : Type*} [Fintype Ω]
    {d : ℕ} {M₁ : Matroid β₁} {M₂ : Matroid β₂} [M₁.Finite] [M₂.Finite]
    (s₁ : ↥M₁.E ≃ Ω) (s₂ : ↥M₂.E ≃ Ω) (hT : M₁.tuttePoly = M₂.tuttePoly) :
    weightedTuttePoly (constSlice Ω d) M₁ (⇑s₁) = weightedTuttePoly (constSlice Ω d) M₂ (⇑s₂) := by
  classical
  have hrank : M₁.rank = M₂.rank := rank_eq_of_tuttePoly_eq hT
  have hncard : M₁.E.ncard = M₂.E.ncard := by
    have he := congrArg (MvPolynomial.eval ![2, 2]) hT
    rw [M₁.eval_two_two_tuttePoly, M₂.eval_two_two_tuttePoly] at he
    have he' : 2 ^ M₁.E.ncard = 2 ^ M₂.E.ncard := Int.ofNat.inj (by simpa using he)
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) he'
  rw [weightedTuttePoly_constSlice_eq_sum_fiber M₁ s₁ rfl rfl,
    weightedTuttePoly_constSlice_eq_sum_fiber M₂ s₂ hrank.symm hncard.symm]
  refine sum_congr rfl fun ij _ ↦ ?_
  have hc := congrArg (fun p : MvPolynomial (Fin 2) ℤ ↦
    (MvPolynomial.aeval ![(MvPolynomial.X 0 + 1 : MvPolynomial (Fin 2) ℤ), MvPolynomial.X 1 + 1]
      p).coeff (Finsupp.single 0 ij.1 + Finsupp.single 1 ij.2)) hT
  rw [coeff_shift_tuttePoly M₁, coeff_shift_tuttePoly M₂] at hc
  rw [Int.ofNat.inj hc]

/-- **Negative resolution of Problem 6.1**: for any finite matroids `M₁, M₂`, any finite label
set `Ω`, any degree `d`, and any `f : Space Ω d`, equality of classical Tutte polynomials
`M₁.tuttePoly = M₂.tuttePoly` forces equality of weighted Tutte invariants
`weightedTutteInv f M₁ = weightedTutteInv f M₂`. -/
theorem tuttePoly_eq_implies_weightedTutteInv_eq {β₁ β₂ Ω : Type*} [Fintype Ω] {d : ℕ}
    (f : Space Ω d) (M₁ : Matroid β₁) (M₂ : Matroid β₂) [M₁.Finite] [M₂.Finite]
    (hT : M₁.tuttePoly = M₂.tuttePoly) :
    weightedTutteInv f M₁ = weightedTutteInv f M₂ := by
  classical
  have hncard : M₁.E.ncard = M₂.E.ncard := by
    have he := congrArg (MvPolynomial.eval ![2, 2]) hT
    rw [M₁.eval_two_two_tuttePoly, M₂.eval_two_two_tuttePoly] at he
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) (Int.ofNat.inj (by simpa using he))
  by_cases hcard : M₁.E.ncard = Fintype.card Ω
  · have : Finite ↥M₁.E := M₁.ground_finite
    have : Finite ↥M₂.E := M₂.ground_finite
    let _ : Fintype ↥M₁.E := Fintype.ofFinite _
    let _ : Fintype ↥M₂.E := Fintype.ofFinite _
    have hc1 : Fintype.card ↥M₁.E = Fintype.card Ω := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hcard]
    have hc2 : Fintype.card ↥M₂.E = Fintype.card Ω := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← hncard, hcard]
    obtain ⟨s₁⟩ : Nonempty (↥M₁.E ≃ Ω) := ⟨Fintype.equivOfCardEq hc1⟩
    obtain ⟨s₂⟩ : Nonempty (↥M₂.E ≃ Ω) := ⟨Fintype.equivOfCardEq hc2⟩
    obtain ⟨c, hc⟩ := isPermInvariant_iff_exists_smul_constSlice.mp (isPermInvariant_reynoldsSum f)
    rw [weightedTutteInv_eq_weightedTuttePoly_reynoldsSum f M₁ s₁,
      weightedTutteInv_eq_weightedTuttePoly_reynoldsSum f M₂ s₂, hc,
      weightedTuttePoly_smul, weightedTuttePoly_smul,
      weightedTuttePoly_constSlice_eq_of_tuttePoly_eq s₁ s₂ hT]
  · have hempty1 : IsEmpty (↥M₁.E ≃ Ω) := ⟨fun s ↦ hcard (by
      rw [← Nat.card_coe_set_eq, Nat.card_congr s, Nat.card_eq_fintype_card])⟩
    have hempty2 : IsEmpty (↥M₂.E ≃ Ω) := ⟨fun s ↦ hcard (by
      rw [hncard, ← Nat.card_coe_set_eq, Nat.card_congr s, Nat.card_eq_fintype_card])⟩
    rw [weightedTutteInv_def, weightedTutteInv_def, finsum_of_isEmpty, finsum_of_isEmpty]

/-- Negated existential form of Problem 6.1: there exists no pair of finite matroids with equal
classical Tutte polynomials and distinct weighted Tutte invariants. -/
theorem no_pair_same_tuttePoly_ne_weightedTutteInv :
    ¬ ∃ (β₁ : Type*) (β₂ : Type*) (Ω : Type*) (_ : Fintype Ω) (d : ℕ) (f : Space Ω d)
      (M₁ : Matroid β₁) (M₂ : Matroid β₂) (_ : M₁.Finite) (_ : M₂.Finite),
      ¬ M₁.IsIso M₂ ∧ M₁.tuttePoly = M₂.tuttePoly ∧
        weightedTutteInv f M₁ ≠ weightedTutteInv f M₂ := by
  rintro ⟨_, _, _, _, _, f, M₁, M₂, _, _, _, hT, hne⟩
  exact hne (tuttePoly_eq_implies_weightedTutteInv_eq f M₁ M₂ hT)

end Problem61

/-! ### Weighted chromatic invariants, generalized recipe repairs, and counterexamples -/

section WeightedChromaticAndRecipe
variable {α α' β β' Ω : Type*} [Fintype Ω] {d : ℕ}

@[simp] theorem weightedChromaticPoly_smul_real {d' : ℕ} (c : ℝ) (f : Space Ω d') (G : Graph α β)
    [Finite E(G)] (s : ↥E(G) → Ω) :
    weightedChromaticPoly (c • f) G s = c • weightedChromaticPoly f G s := by
  rw [weightedChromaticPoly_smul, Polynomial.smul_eq_C_mul]

/-- `weightedChromaticInv` is invariant under multigraph isomorphism `φ : G.Iso H`. -/
theorem weightedChromaticInv_congr_iso {α₁ α₂ : Type*} (f : Space Ω d) {G : Graph α₁ β}
    {H : Graph α₂ β'} (φ : G.Iso H) : weightedChromaticInv f G = weightedChromaticInv f H := by
  let eqv : (↥E(H) ≃ Ω) ≃ (↥E(G) ≃ Ω) :=
    { toFun s := φ.edgeEquiv.trans s, invFun t := φ.edgeEquiv.symm.trans t,
      left_inv _ := by ext; simp, right_inv _ := by ext; simp }
  rw [weightedChromaticInv_def, weightedChromaticInv_def, ← finsum_comp_equiv eqv]
  exact finsum_congr fun s ↦ weightedChromaticPoly_congr_iso f φ (⇑s)

/-- Evaluating `weightedChromaticPoly (reynoldsSum f)` at a bijective labeling `s : ↥E(G) ≃ Ω`
equals `weightedChromaticInv f G`. -/
theorem weightedChromaticInv_eq_weightedChromaticPoly_reynoldsSum [DecidableEq Ω] {α₁ : Type*}
    (f : Space Ω d) (G : Graph α₁ β) [Finite E(G)] (s : ↥E(G) ≃ Ω) :
    weightedChromaticInv f G = weightedChromaticPoly (reynoldsSum f) G (⇑s) := by
  have : Finite {A : Set β // A ⊆ E(G)} := (Set.toFinite E(G)).powerset.to_subtype
  let _ : Fintype {A : Set β // A ⊆ E(G)} := Fintype.ofFinite _
  let ePerm : Equiv.Perm Ω ≃ (↥E(G) ≃ Ω) :=
    { toFun σ := s.trans σ, invFun t := s.symm.trans t,
      left_inv _ := by ext; simp, right_inv _ := by ext; simp }
  let _ : Fintype (↥E(G) ≃ Ω) := Fintype.ofEquiv (Equiv.Perm Ω) ePerm
  rw [weightedChromaticInv_def, finsum_eq_sum_of_fintype, ← Equiv.sum_comp ePerm]
  simp_rw [ePerm, Equiv.coe_fn_mk, weightedChromaticPoly_eq_finsum, finsum_eq_sum_of_fintype]
  rw [sum_comm]
  refine sum_congr rfl fun A _ ↦ ?_
  have hreord : (∑ σ : Equiv.Perm Ω,
        Polynomial.C (upwardExt f (labelImage (⇑(s.trans σ)) (E(G) \ A.1))) *
          (-1 : Polynomial ℝ) ^ A.1.ncard * Polynomial.X ^ (G.restrict A.1).componentCount) =
      (∑ σ : Equiv.Perm Ω,
          Polynomial.C (upwardExt f (labelImage (⇑(s.trans σ)) (E(G) \ A.1)))) *
        (-1 : Polynomial ℝ) ^ A.1.ncard * Polynomial.X ^ (G.restrict A.1).componentCount := by
    rw [sum_mul, sum_mul]
  rw [hreord, ← map_sum]
  simp_rw [labelImage_trans_perm, sum_perm_upwardExt_map]

/-- Across isomorphic finite graphs and arbitrary bijective edge labelings `s₁ : ↥E(G) ≃ Ω` and
`s₂ : ↥E(H) ≃ Ω`, `weightedChromaticPoly (reynoldsSum f)` is independent of the choice of labeling
and isomorphism class. -/
theorem weightedChromaticPoly_reynoldsSum_indep [DecidableEq Ω] {α₁ α₂ : Type*} (f : Space Ω d)
    {G : Graph α₁ β} {H : Graph α₂ β'} [Finite E(G)] [Finite E(H)] (φ : G.Iso H)
    (s₁ : ↥E(G) ≃ Ω) (s₂ : ↥E(H) ≃ Ω) :
    weightedChromaticPoly (reynoldsSum f) G (⇑s₁) =
      weightedChromaticPoly (reynoldsSum f) H (⇑s₂) := by
  rw [← weightedChromaticInv_eq_weightedChromaticPoly_reynoldsSum f G s₁,
    ← weightedChromaticInv_eq_weightedChromaticPoly_reynoldsSum f H s₂,
    weightedChromaticInv_congr_iso f φ]

/-- For a permutation-invariant slice function `f`, `weightedChromaticPoly f` is independent of
the bijective labeling and invariant under multigraph isomorphism `φ : G.Iso H`. -/
theorem weightedChromaticPoly_of_isPermInvariant_indep {α₁ α₂ : Type*} {f : Space Ω d}
    (hf : IsPermInvariant f) {G : Graph α₁ β} {H : Graph α₂ β'} [Finite E(G)] [Finite E(H)]
    (φ : G.Iso H) (s₁ : ↥E(G) ≃ Ω) (s₂ : ↥E(H) ≃ Ω) :
    weightedChromaticPoly f G (⇑s₁) = weightedChromaticPoly f H (⇑s₂) := by
  classical
  have hfac : ((Fintype.card Ω).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hrey := weightedChromaticPoly_reynoldsSum_indep f φ s₁ s₂
  rw [reynoldsSum_of_isPermInvariant hf, weightedChromaticPoly_smul,
    weightedChromaticPoly_smul] at hrey
  have hC : Polynomial.C ((Fintype.card Ω).factorial : ℝ) ≠ (0 : Polynomial ℝ) :=
    fun h ↦ hfac (by simpa using congrArg (fun p : Polynomial ℝ ↦ p.coeff 0) h)
  exact mul_left_cancel₀ hC hrey

/-- For a permutation-invariant slice function `f` and any bijective labeling `s : ↥E(G) ≃ Ω`,
`weightedChromaticInv f G` equals `(Fintype.card Ω)! • weightedChromaticPoly f G (⇑s)`. -/
theorem weightedChromaticInv_of_isPermInvariant {α₁ : Type*} {f : Space Ω d}
    (hf : IsPermInvariant f) (G : Graph α₁ β) [Finite E(G)] (s : ↥E(G) ≃ Ω) :
    weightedChromaticInv f G =
      ((Fintype.card Ω).factorial : ℝ) • weightedChromaticPoly f G (⇑s) := by
  classical
  rw [weightedChromaticInv_eq_weightedChromaticPoly_reynoldsSum f G s,
    reynoldsSum_of_isPermInvariant hf, weightedChromaticPoly_smul_real]

/-- At the degree-`0` unit weight `constOne Ω`, for any bijective labeling `s₀ : ↥E(G) ≃ Ω`,
`weightedChromaticInv (constOne Ω) G` equals `(Fintype.card Ω)! • G.chromaticPolynomial` (cast to
`ℝ`). -/
theorem weightedChromaticInv_constOne {α₁ : Type*} (G : Graph α₁ β) [Finite E(G)]
    (s₀ : ↥E(G) ≃ Ω) :
    weightedChromaticInv (constOne Ω) G =
      ((Fintype.card Ω).factorial : ℝ) • G.chromaticPolynomial.map (Int.castRingHom ℝ) := by
  rw [weightedChromaticInv_of_isPermInvariant
    (constSlice_zero Ω ▸ isPermInvariant_constSlice Ω 0) G s₀, weightedChromaticPoly_constOne]

/-- Harmonic vanishing for `weightedChromaticInv`: if `d ≠ 0` and `f ∈ harmonicSpace Ω d`, then
`weightedChromaticInv f G = 0`. -/
theorem weightedChromaticInv_eq_zero_of_mem_harmonicSpace [DecidableEq Ω] {α₁ : Type*}
    (hd : d ≠ 0) {f : Space Ω d} (hf : f ∈ harmonicSpace Ω d) (G : Graph α₁ β) [Finite E(G)] :
    weightedChromaticInv f G = 0 := by
  by_cases hne : Nonempty (↥E(G) ≃ Ω)
  · obtain ⟨s⟩ := hne
    rw [weightedChromaticInv_eq_weightedChromaticPoly_reynoldsSum f G s,
      reynoldsSum_eq_zero_of_mem_harmonicSpace hd hf, weightedChromaticPoly_zero]
  · rw [weightedChromaticInv_def, @finsum_of_isEmpty _ _ _ (not_nonempty_iff.mp hne)]

/-- Dual weighted Tutte-Grothendieck invariant $\widehat{P}_f(G; X, Y, a, b)$ obtained by summing
`weightedHarmDualPoly f G (⇑s) X Y a b` over all bijective edge labelings `s : ↥E(G) ≃ Ω`. -/
noncomputable def weightedHarmDualInv (f : Space Ω d) (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (X Y a b : ℝ) : ℝ := ∑ᶠ s : ↥E(G) ≃ Ω, weightedHarmDualPoly f G (⇑s) X Y a b

/-- Definitional expansion of `weightedHarmDualInv`. -/
theorem weightedHarmDualInv_def (f : Space Ω d) (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (X Y a b : ℝ) :
    weightedHarmDualInv f G X Y a b = ∑ᶠ s : ↥E(G) ≃ Ω, weightedHarmDualPoly f G (⇑s) X Y a b := by
  rfl

/-- `weightedHarmDualInv` is invariant under multigraph isomorphism `φ : G.Iso H`. -/
theorem weightedHarmDualInv_congr_iso (f : Space Ω d) {G : Graph α β} {H : Graph α' β'}
    [Finite V(G)] [Finite E(G)] [Finite V(H)] [Finite E(H)] (φ : G.Iso H) (X Y a b : ℝ) :
    weightedHarmDualInv f G X Y a b = weightedHarmDualInv f H X Y a b := by
  let e : (↥E(H) ≃ Ω) ≃ (↥E(G) ≃ Ω) :=
    { toFun s := φ.edgeEquiv.trans s, invFun t := φ.edgeEquiv.symm.trans t,
      left_inv _ := by ext; simp, right_inv _ := by ext; simp }
  rw [weightedHarmDualInv_def, weightedHarmDualInv_def, ← finsum_comp_equiv e]
  exact finsum_congr fun s ↦ weightedHarmDualPoly_congr_iso f φ (⇑s) X Y a b

/-- **General-`f` dual-invariant repair of `Thm:GenHarmRecipe`**: for every `f : Space Ω d` and
nonzero `a, b`, `weightedHarmDualInv f G X Y a b` equals the Tutte evaluation formula. -/
theorem weightedHarmDualInv_eq_weightedTutteInv_eval (f : Space Ω d) (G : Graph α β) [Finite V(G)]
    [Finite E(G)] {X Y a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    weightedHarmDualInv f G X Y a b =
      a ^ ((E(G).ncard : ℤ) - (V(G).ncard : ℤ) + (G.componentCount : ℤ)) *
        b ^ (V(G).ncard - G.componentCount) *
        MvPolynomial.eval ![X / b, Y / a] (weightedTutteInv f G.cycleMatroid) := by
  classical
  by_cases hne : Nonempty (↥E(G) ≃ Ω)
  · obtain ⟨s₀⟩ := hne
    let _ : Fintype (↥E(G) ≃ Ω) := Fintype.ofEquiv (Equiv.Perm Ω)
      { toFun σ := s₀.trans σ, invFun t := s₀.symm.trans t,
        left_inv _ := by ext; simp, right_inv _ := by ext; simp }
    let eqv := cycleMatroidLabelEquivOfGraph (Ω := Ω) G
    let _ : Fintype (↥G.cycleMatroid.E ≃ Ω) := Fintype.ofEquiv (↥E(G) ≃ Ω) eqv
    rw [weightedHarmDualInv_def, weightedTutteInv_def, finsum_eq_sum_of_fintype,
      finsum_eq_sum_of_fintype, map_sum, Finset.mul_sum, ← Equiv.sum_comp eqv]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [cycleMatroidLabelEquivOfGraph_apply, coe_cycleMatroidLabelEquiv]
    exact weightedHarmDualPoly_eq_weightedTuttePoly_eval_zpow f G (⇑s) ha hb
  · have hne' : ¬ Nonempty (↥G.cycleMatroid.E ≃ Ω) := fun ⟨t⟩ ↦
      hne ⟨(cycleMatroidLabelEquivOfGraph G).symm t⟩
    rw [weightedHarmDualInv_def, weightedTutteInv_def,
      @finsum_of_isEmpty _ _ _ (not_nonempty_iff.mp hne),
      @finsum_of_isEmpty _ _ _ (not_nonempty_iff.mp hne'), map_zero, mul_zero]

/-- **Harmonic repair of `Thm:GenHarmRecipe`**: for `f ∈ harmonicSpace Ω d` and nonzero `a, b`,
`weightedTGInv f G X Y a b` satisfies the generalized recipe identity (both sides vanish when
`d ≠ 0`, and match `weightedHarmDualInv` when `d = 0`). -/
theorem weightedTGInv_eq_harmonic_recipe [DecidableEq Ω] {f : Space Ω d}
    (hf : f ∈ harmonicSpace Ω d) (G : Graph α β) [Finite V(G)] [Finite E(G)] {X Y a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    weightedTGInv f G X Y a b =
      a ^ ((E(G).ncard : ℤ) - (V(G).ncard : ℤ) + (G.componentCount : ℤ)) *
        b ^ (V(G).ncard - G.componentCount) *
        MvPolynomial.eval ![X / b, Y / a] (weightedTutteInv f G.cycleMatroid) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [← weightedHarmDualInv_eq_weightedTutteInv_eval f G ha hb, weightedTGInv_def,
      weightedHarmDualInv_def]
    refine finsum_congr fun s ↦ ?_
    have h0 := weightedTGPoly_eq_neg_one_pow_mul_weightedHarmDualPoly hf G s X Y a b
    simpa using h0
  · rw [weightedTGInv_eq_zero_of_mem_harmonicSpace hd.ne' hf G,
      weightedTutteInv_eq_zero_of_mem_harmonicSpace hd.ne' hf G.cycleMatroid inferInstance,
      map_zero, mul_zero]

/-- **Degree-`0` repair of `Thm:GenHarmRecipe`**: for any `f : Space Ω 0` and nonzero `a, b`,
`weightedTGInv f G X Y a b` satisfies the recipe formula. -/
theorem weightedTGInv_zero_deg_eq_recipe (f : Space Ω 0) (G : Graph α β) [Finite V(G)] [Finite E(G)]
    {X Y a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    weightedTGInv f G X Y a b =
      a ^ ((E(G).ncard : ℤ) - (V(G).ncard : ℤ) + (G.componentCount : ℤ)) *
        b ^ (V(G).ncard - G.componentCount) *
        MvPolynomial.eval ![X / b, Y / a] (weightedTutteInv f G.cycleMatroid) := by
  classical
  exact weightedTGInv_eq_harmonic_recipe (by simp : f ∈ harmonicSpace Ω 0) G ha hb

/-- **Harmonic repair of Corollary 6.1**: for `f ∈ harmonicSpace Ω d`, `weightedChromaticInv f G`
satisfies the Tutte specialization identity. -/
theorem weightedChromaticInv_eq_weightedTutteInv_aeval [DecidableEq Ω] {α₁ : Type*}
    {f : Space Ω d} (hf : f ∈ harmonicSpace Ω d) (G : Graph α₁ β) [Finite V(G)] [Finite E(G)] :
    weightedChromaticInv f G = (-1 : Polynomial ℝ) ^ G.cycleMatroid.rank *
      Polynomial.X ^ G.componentCount *
      MvPolynomial.aeval ![1 - Polynomial.X, 0] (weightedTutteInv f G.cycleMatroid) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · by_cases hne : Nonempty (↥E(G) ≃ Ω)
    · obtain ⟨s₀⟩ := hne
      let _ : Fintype (↥E(G) ≃ Ω) := Fintype.ofEquiv (Equiv.Perm Ω)
        { toFun σ := s₀.trans σ, invFun t := s₀.symm.trans t,
          left_inv _ := by ext; simp, right_inv _ := by ext; simp }
      let eqv := cycleMatroidLabelEquivOfGraph (Ω := Ω) G
      let _ : Fintype (↥G.cycleMatroid.E ≃ Ω) := Fintype.ofEquiv (↥E(G) ≃ Ω) eqv
      rw [weightedChromaticInv_def, weightedTutteInv_def, finsum_eq_sum_of_fintype,
        finsum_eq_sum_of_fintype, map_sum, Finset.mul_sum, ← Equiv.sum_comp eqv]
      refine sum_congr rfl fun s _ ↦ ?_
      rw [cycleMatroidLabelEquivOfGraph_apply]
      exact weightedChromaticPoly_eq_weightedTuttePoly_aeval hf G s
    · have hne' : ¬ Nonempty (↥G.cycleMatroid.E ≃ Ω) := fun ⟨t⟩ ↦
        hne ⟨(cycleMatroidLabelEquivOfGraph G).symm t⟩
      rw [weightedChromaticInv_def, weightedTutteInv_def,
        @finsum_of_isEmpty _ _ _ (not_nonempty_iff.mp hne),
        @finsum_of_isEmpty _ _ _ (not_nonempty_iff.mp hne'), map_zero, mul_zero]
  · rw [weightedChromaticInv_eq_zero_of_mem_harmonicSpace hd.ne' hf G,
      weightedTutteInv_eq_zero_of_mem_harmonicSpace hd.ne' hf G.cycleMatroid inferInstance,
      map_zero, mul_zero]

/-- **Degree-`0` repair of Corollary 6.1**: for any `f : Space Ω 0`, `weightedChromaticInv f G`
satisfies the Tutte specialization identity. -/
theorem weightedChromaticInv_zero_deg_eq_weightedTutteInv_aeval {α₁ : Type*} (f : Space Ω 0)
    (G : Graph α₁ β) [Finite V(G)] [Finite E(G)] :
    weightedChromaticInv f G = (-1 : Polynomial ℝ) ^ G.cycleMatroid.rank *
      Polynomial.X ^ G.componentCount *
      MvPolynomial.aeval ![1 - Polynomial.X, 0] (weightedTutteInv f G.cycleMatroid) := by
  classical
  exact weightedChromaticInv_eq_weightedTutteInv_aeval (by simp : f ∈ harmonicSpace Ω 0) G

private lemma singleBridgeGraph_cycleMatroid_rank : singleBridgeGraph.cycleMatroid.rank = 1 := by
  rw [Graph.cycleMatroid_rank_eq, vertexSet_singleBridgeGraph, Set.ncard_pair Bool.false_ne_true,
    singleBridgeGraph_def, Graph.componentCount_banana (Set.singleton_nonempty ())]

private lemma singleBridgeLabel_unique (s : ↥E(singleBridgeGraph) ≃ Unit) :
    s = singleBridgeLabel := by
  ext e

private lemma weightedTutteInv_constSlice_one_singleBridge :
    weightedTutteInv (constSlice Unit 1) singleBridgeGraph.cycleMatroid = 1 := by
  let _ : Unique (↥singleBridgeGraph.cycleMatroid.E ≃ Unit) :=
    ⟨⟨cycleMatroidLabelEquiv singleBridgeLabel⟩, fun s ↦ by ext e⟩
  let _ : Fintype (↥singleBridgeGraph.cycleMatroid.E ≃ Unit) :=
    Fintype.ofSubsingleton (cycleMatroidLabelEquiv singleBridgeLabel)
  rw [weightedTutteInv_def, finsum_eq_sum_of_fintype, Fintype.sum_unique]
  change weightedTuttePoly (constSlice Unit 1) singleBridgeGraph.cycleMatroid
      (⇑(cycleMatroidLabelEquiv singleBridgeLabel)) = 1
  rw [weightedTuttePoly_eq_finsum]
  have hsub : ∀ A : {A : Set Unit // A ⊆ singleBridgeGraph.cycleMatroid.E},
      A.1 = ∅ ∨ A.1 = {()} := fun ⟨A, _⟩ ↦ by
    by_cases h : () ∈ A
    · exact Or.inr (Set.eq_singleton_iff_unique_mem.mpr ⟨h, fun _ _ ↦ Subsingleton.elim _ _⟩)
    · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by cases x; exact h hx)
  let _ : Fintype {A : Set Unit // A ⊆ singleBridgeGraph.cycleMatroid.E} := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, Finset.sum_eq_single ⟨{()}, by simp⟩]
  · have hcor : singleBridgeGraph.cycleMatroid.corank ({()} : Set Unit) = 0 := by
      rw [← edgeSet_singleBridgeGraph, ← singleBridgeGraph.cycleMatroid_ground,
        Matroid.corank_ground]
    have hnul : singleBridgeGraph.cycleMatroid.nullity ({()} : Set Unit) = 0 := by
      have hcard := singleBridgeGraph.cycleMatroid.rk_add_nullity (X := ({()} : Set Unit))
        (Set.toFinite _)
      rw [singleBridgeGraph.cycleMatroid_ground, Set.inter_eq_left.mpr (by simp)] at hcard
      have hrk : singleBridgeGraph.cycleMatroid.rk ({()} : Set Unit) = 1 := by
        rw [← edgeSet_singleBridgeGraph, ← singleBridgeGraph.cycleMatroid_ground,
          Matroid.rk_ground, singleBridgeGraph_cycleMatroid_rank]
      rw [hrk, Set.ncard_singleton] at hcard; omega
    have hcard : #(labelImage (⇑(cycleMatroidLabelEquiv singleBridgeLabel)) ({()} : Set Unit)) =
        1 := by
      rw [card_labelImage_of_equiv _ (by simp), Set.ncard_singleton]
    simp only [hcor, hnul, upwardExt_constSlice, pow_zero, mul_one]
    rw [hcard, Nat.choose_self]
    simp
  · intro A _ hAne
    rcases hsub A with h0 | h1
    · have hcard : #(labelImage (⇑(cycleMatroidLabelEquiv singleBridgeLabel)) A.1) = 0 := by
        rw [h0, labelImage_empty, Finset.card_empty]
      simp only [upwardExt_constSlice]
      rw [hcard]
      simp
    · exact absurd (Subtype.ext h1) hAne
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Concrete counterexample to literal `Thm:GenHarmRecipe`**: for `d = 1` and
`f = constSlice Unit 1` on `singleBridgeGraph` at `(X, Y, a, b) = (1, 0, 1, 1)`, the left-hand
side `weightedTGInv` equals `0` whereas the right-hand side equals `1`. -/
theorem genHarmRecipe_counterexample :
    weightedTGInv (constSlice Unit 1) singleBridgeGraph 1 0 1 1 = 0 ∧
      (1 : ℝ) ^ ((E(singleBridgeGraph).ncard : ℤ) - (V(singleBridgeGraph).ncard : ℤ) +
          (singleBridgeGraph.componentCount : ℤ)) *
        (1 : ℝ) ^ (V(singleBridgeGraph).ncard - singleBridgeGraph.componentCount) *
        MvPolynomial.eval ![(1 : ℝ) / 1, (0 : ℝ) / 1]
          (weightedTutteInv (constSlice Unit 1) singleBridgeGraph.cycleMatroid) = 1 ∧
      weightedTGInv (constSlice Unit 1) singleBridgeGraph 1 0 1 1 ≠
        (1 : ℝ) ^ ((E(singleBridgeGraph).ncard : ℤ) - (V(singleBridgeGraph).ncard : ℤ) +
            (singleBridgeGraph.componentCount : ℤ)) *
          (1 : ℝ) ^ (V(singleBridgeGraph).ncard - singleBridgeGraph.componentCount) *
          MvPolynomial.eval ![(1 : ℝ) / 1, (0 : ℝ) / 1]
            (weightedTutteInv (constSlice Unit 1) singleBridgeGraph.cycleMatroid) := by
  let _ : Unique (↥E(singleBridgeGraph) ≃ Unit) :=
    ⟨⟨singleBridgeLabel⟩, singleBridgeLabel_unique⟩
  let _ : Fintype (↥E(singleBridgeGraph) ≃ Unit) := Fintype.ofSubsingleton singleBridgeLabel
  have hL : weightedTGInv (constSlice Unit 1) singleBridgeGraph 1 0 1 1 = 0 := by
    rw [weightedTGInv_def, finsum_eq_sum_of_fintype, Fintype.sum_unique]
    change weightedTGPoly (constSlice Unit 1) singleBridgeGraph (⇑singleBridgeLabel) 1 0 1 1 = 0
    have hEne : E(singleBridgeGraph).Nonempty := ⟨(), by simp⟩
    have hsome : hEne.some = () := rfl
    have hempty : E(singleBridgeGraph.deleteEdges {hEne.some}) = ∅ := by
      ext u; cases u; simp [hsome]
    rw [weightedTGPoly_def,
      weightedTGPolyWith_of_isBridge_some _ hEne (hsome ▸ isBridge_singleBridgeGraph),
      weightedTGPolyWith_of_edgeSet_eq_empty _ hempty,
      weightedTGPolyWith_of_edgeSet_eq_empty _ hempty,
      SubsetUnionAlgebra.shiftWeight_apply, Finset.union_empty]
    simp [upwardExt_constSlice]
  have hR : (1 : ℝ) ^ ((E(singleBridgeGraph).ncard : ℤ) - (V(singleBridgeGraph).ncard : ℤ) +
        (singleBridgeGraph.componentCount : ℤ)) *
      (1 : ℝ) ^ (V(singleBridgeGraph).ncard - singleBridgeGraph.componentCount) *
      MvPolynomial.eval ![(1 : ℝ) / 1, (0 : ℝ) / 1]
        (weightedTutteInv (constSlice Unit 1) singleBridgeGraph.cycleMatroid) = 1 := by
    rw [weightedTutteInv_constSlice_one_singleBridge]; simp
  exact ⟨hL, hR, by rw [hL, hR]; norm_num⟩

/-- **Concrete counterexample to literal Corollary 6.1**: for `d = 1` and `f = constSlice Unit 1`
on `singleBridgeGraph`, `weightedChromaticInv` equals `X ^ 2` whereas the literal corollary RHS
equals `-X` (differing at `2`: `4 ≠ -2`). -/
theorem weightedChromaticInv_recipe_counterexample :
    weightedChromaticInv (constSlice Unit 1) singleBridgeGraph = Polynomial.X ^ 2 ∧
      (-1 : Polynomial ℝ) ^ singleBridgeGraph.cycleMatroid.rank *
          Polynomial.X ^ singleBridgeGraph.componentCount *
          MvPolynomial.aeval ![1 - Polynomial.X, 0]
            (weightedTutteInv (constSlice Unit 1) singleBridgeGraph.cycleMatroid) =
        -Polynomial.X ∧
      weightedChromaticInv (constSlice Unit 1) singleBridgeGraph ≠
        (-1 : Polynomial ℝ) ^ singleBridgeGraph.cycleMatroid.rank *
          Polynomial.X ^ singleBridgeGraph.componentCount *
          MvPolynomial.aeval ![1 - Polynomial.X, 0]
            (weightedTutteInv (constSlice Unit 1) singleBridgeGraph.cycleMatroid) := by
  let _ : Unique (↥E(singleBridgeGraph) ≃ Unit) :=
    ⟨⟨singleBridgeLabel⟩, singleBridgeLabel_unique⟩
  let _ : Fintype (↥E(singleBridgeGraph) ≃ Unit) := Fintype.ofSubsingleton singleBridgeLabel
  have hL : weightedChromaticInv (constSlice Unit 1) singleBridgeGraph = Polynomial.X ^ 2 := by
    rw [weightedChromaticInv_def, finsum_eq_sum_of_fintype, Fintype.sum_unique]
    change weightedChromaticPoly (constSlice Unit 1) singleBridgeGraph (⇑singleBridgeLabel) =
      Polynomial.X ^ 2
    have h1 : E(singleBridgeGraph).ncard = 1 := by simp
    rw [weightedChromaticPoly_constSlice, ← h1,
      singleBridgeGraph.deletionChromaticSum_ncard_edgeSet, vertexSet_singleBridgeGraph,
      Set.ncard_pair Bool.false_ne_true]; simp
  have hR : (-1 : Polynomial ℝ) ^ singleBridgeGraph.cycleMatroid.rank *
        Polynomial.X ^ singleBridgeGraph.componentCount *
        MvPolynomial.aeval ![1 - Polynomial.X, 0]
          (weightedTutteInv (constSlice Unit 1) singleBridgeGraph.cycleMatroid) =
      -Polynomial.X := by
    rw [weightedTutteInv_constSlice_one_singleBridge, singleBridgeGraph_cycleMatroid_rank,
      singleBridgeGraph_def, Graph.componentCount_banana (Set.singleton_nonempty ())]; simp
  refine ⟨hL, hR, fun h ↦ ?_⟩
  rw [hL, hR] at h
  have he := congrArg (Polynomial.eval (2 : ℝ)) h
  norm_num at he

end WeightedChromaticAndRecipe

/-! ### Conjecture 6.1: Weighted chromatic log-concavity -/

section WeightedChromaticLogConcavity

/-- Alternating-sign coefficient sequence
`a_j = (-1)^{|V(G)| - j} [X^j] \widehat{\chi}_f(G; X)` on `Fin (V(G).ncard + 1)`. -/
noncomputable def weightedChromaticAltSeq {α β Ω : Type*} [Fintype Ω] {d : ℕ} (f : Space Ω d)
    (G : Graph α β) : Fin (V(G).ncard + 1) → ℝ :=
  fun j ↦ (-1 : ℝ) ^ (V(G).ncard - j.1) * (weightedChromaticInv f G).coeff j.1

/-- Definitional expansion of `weightedChromaticAltSeq`. -/
theorem weightedChromaticAltSeq_def {α β Ω : Type*} [Fintype Ω] {d : ℕ} (f : Space Ω d)
    (G : Graph α β) :
    weightedChromaticAltSeq f G =
      fun j ↦ (-1 : ℝ) ^ (V(G).ncard - j.1) * (weightedChromaticInv f G).coeff j.1 := by
  rfl

/-- Pointwise evaluation of `weightedChromaticAltSeq`. -/
@[simp] theorem weightedChromaticAltSeq_apply {α β Ω : Type*} [Fintype Ω] {d : ℕ} (f : Space Ω d)
    (G : Graph α β) (j : Fin (V(G).ncard + 1)) :
    weightedChromaticAltSeq f G j =
      (-1 : ℝ) ^ (V(G).ncard - j.1) * (weightedChromaticInv f G).coeff j.1 := by
  rfl

/-- Log-concavity predicate for the weighted chromatic invariant of `(f, G)`. -/
def SymmetricWeightedChromaticLogConcaveFor {α β Ω : Type*} [Fintype Ω] {d : ℕ} (f : Space Ω d)
    (G : Graph α β) : Prop :=
  IsLogConcaveFin (weightedChromaticAltSeq f G)

/-- Definitional expansion of `SymmetricWeightedChromaticLogConcaveFor`. -/
theorem symmetricWeightedChromaticLogConcaveFor_def {α β Ω : Type*} [Fintype Ω] {d : ℕ}
    (f : Space Ω d) (G : Graph α β) :
    SymmetricWeightedChromaticLogConcaveFor f G =
      IsLogConcaveFin (weightedChromaticAltSeq f G) := by
  rfl

/-- Equivalence form of `SymmetricWeightedChromaticLogConcaveFor`. -/
@[simp] theorem symmetricWeightedChromaticLogConcaveFor_iff {α β Ω : Type*} [Fintype Ω] {d : ℕ}
    {f : Space Ω d} {G : Graph α β} :
    SymmetricWeightedChromaticLogConcaveFor f G ↔
      IsLogConcaveFin (weightedChromaticAltSeq f G) := by
  rfl

/-- **Weighted Chromatic Log-Concavity Conjecture (Conjecture 6.1)**: for every finite graph `G`
and permutation-invariant `f : Space Ω d`, the alternating-sign coefficient sequence of
`weightedChromaticInv f G` is log-concave. -/
def SymmetricWeightedChromaticLogConcaveConjecture.{u, v, w} : Prop :=
  ∀ ⦃α : Type u⦄ ⦃β : Type v⦄ ⦃Ω : Type w⦄ [Fintype Ω] (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (d : ℕ) (f : Space Ω d), IsPermInvariant f → SymmetricWeightedChromaticLogConcaveFor f G

/-- Definitional expansion of `SymmetricWeightedChromaticLogConcaveConjecture`. -/
theorem symmetricWeightedChromaticLogConcaveConjecture_def.{u, v, w} :
    SymmetricWeightedChromaticLogConcaveConjecture.{u, v, w} =
      ∀ ⦃α : Type u⦄ ⦃β : Type v⦄ ⦃Ω : Type w⦄ [Fintype Ω] (G : Graph α β) [Finite V(G)]
        [Finite E(G)] (d : ℕ) (f : Space Ω d),
        IsPermInvariant f → SymmetricWeightedChromaticLogConcaveFor f G := by
  rfl

/-- Equivalence form of `SymmetricWeightedChromaticLogConcaveConjecture`. -/
@[simp] theorem symmetricWeightedChromaticLogConcaveConjecture_iff.{u, v, w} :
    SymmetricWeightedChromaticLogConcaveConjecture.{u, v, w} ↔
      ∀ ⦃α : Type u⦄ ⦃β : Type v⦄ ⦃Ω : Type w⦄ [Fintype Ω] (G : Graph α β) [Finite V(G)]
        [Finite E(G)] (d : ℕ) (f : Space Ω d),
        IsPermInvariant f → SymmetricWeightedChromaticLogConcaveFor f G := by
  rfl

private lemma weightedChromaticInv_eq_zero_of_card_lt {α β Ω : Type*} [Fintype Ω] {d : ℕ}
    (f : Space Ω d) (G : Graph α β) [Finite E(G)] (hd : Fintype.card Ω < d) :
    weightedChromaticInv f G = 0 := by
  by_cases hne : Nonempty (↥E(G) ≃ Ω)
  · obtain ⟨s⟩ := hne
    have h0 : ∀ s' : ↥E(G) ≃ Ω, weightedChromaticPoly f G (⇑s') = 0 := fun s' ↦ by
      have : Finite {A : Set β // A ⊆ E(G)} := (Set.toFinite E(G)).powerset.to_subtype
      let _ : Fintype {A : Set β // A ⊆ E(G)} := Fintype.ofFinite _
      rw [weightedChromaticPoly_eq_finsum, finsum_eq_sum_of_fintype]
      refine sum_eq_zero fun A _ ↦ ?_
      have hlt : #(labelImage (⇑s') (E(G) \ A.1)) < d :=
        (Finset.card_le_univ _).trans_lt hd
      rw [upwardExt_eq_zero_of_card_lt hlt, map_zero, zero_mul, zero_mul]
    rw [weightedChromaticInv_def, finsum_congr (fun s' ↦ h0 s'), finsum_zero]
  · rw [weightedChromaticInv_def, @finsum_of_isEmpty _ _ _ (not_nonempty_iff.mp hne)]

private lemma weightedChromaticAltSeq_eq_const_mul_deletionChromaticAltSeq {α β Ω : Type*}
    [Fintype Ω] {d : ℕ} {f : Space Ω d} (hf : IsPermInvariant f) (G : Graph α β) [Finite E(G)]
    (s : ↥E(G) ≃ Ω) :
    ∃ c : ℝ, weightedChromaticAltSeq f G =
      fun j ↦ ((Fintype.card Ω).factorial : ℝ) * c *
        ((G.deletionChromaticAltSeq d j : ℤ) : ℝ) := by
  obtain ⟨c, hc⟩ := isPermInvariant_iff_exists_smul_constSlice.mp hf
  refine ⟨c, funext fun j ↦ ?_⟩
  rw [weightedChromaticAltSeq_apply, Graph.deletionChromaticAltSeq_apply,
    weightedChromaticInv_of_isPermInvariant hf G s, hc, weightedChromaticPoly_smul_real,
    weightedChromaticPoly_constSlice]
  simp only [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_map, eq_intCast]
  push_cast; ring

/-- Equivalence between Conjecture 6.1 (`SymmetricWeightedChromaticLogConcaveConjecture`) and
`Graph.DeletionChromaticSumLogConcaveConjecture`. -/
theorem
    symmetricWeightedChromaticLogConcaveConjecture_iff_deletionChromaticSumLogConcaveConjecture.{u,
      v, w} :
    SymmetricWeightedChromaticLogConcaveConjecture.{u, v, w} ↔
      Graph.DeletionChromaticSumLogConcaveConjecture.{u, v} := by
  rw [symmetricWeightedChromaticLogConcaveConjecture_iff,
    Graph.deletionChromaticSumLogConcaveConjecture_iff]
  refine ⟨fun h α β G _ _ d hd ↦ ?_, fun h α β Ω _ G _ _ d f hf ↦ ?_⟩
  · let Ω₀ : Type w := ULift.{w} (Fin (Nat.card ↥E(G)))
    let s₀ : ↥E(G) ≃ Ω₀ := (Finite.equivFin ↥E(G)).trans Equiv.ulift.symm
    have hlog := h G d (constSlice Ω₀ d) (isPermInvariant_constSlice Ω₀ d)
    rw [symmetricWeightedChromaticLogConcaveFor_iff, isLogConcaveFin_iff] at hlog
    rw [Graph.deletionChromaticSumLogConcaveFor_iff, isLogConcaveFin_iff]
    intro k hk
    have hpos : (0 : ℝ) < ((Fintype.card Ω₀).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hseq : weightedChromaticAltSeq (constSlice Ω₀ d) G =
        fun j ↦ ((Fintype.card Ω₀).factorial : ℝ) *
          ((G.deletionChromaticAltSeq d j : ℤ) : ℝ) := funext fun j ↦ by
      rw [weightedChromaticAltSeq_apply, Graph.deletionChromaticAltSeq_apply,
        weightedChromaticInv_of_isPermInvariant (isPermInvariant_constSlice Ω₀ d) G s₀,
        weightedChromaticPoly_constSlice]
      simp only [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_map, eq_intCast]
      push_cast; ring
    have hspec := hlog k hk
    rw [hseq] at hspec
    have hsq : (0 : ℝ) < (((Fintype.card Ω₀).factorial : ℝ) ^ 2) := sq_pos_of_pos hpos
    have hcast : ((G.deletionChromaticAltSeq d ⟨k, by omega⟩ *
          G.deletionChromaticAltSeq d ⟨k + 2, hk⟩ : ℤ) : ℝ) ≤
        ((G.deletionChromaticAltSeq d ⟨k + 1, by omega⟩ ^ 2 : ℤ) : ℝ) := by
      push_cast
      refine le_of_mul_le_mul_left ?_ hsq
      calc (((Fintype.card Ω₀).factorial : ℝ) ^ 2) *
              (((G.deletionChromaticAltSeq d ⟨k, by omega⟩ : ℤ) : ℝ) *
                ((G.deletionChromaticAltSeq d ⟨k + 2, hk⟩ : ℤ) : ℝ))
          = (((Fintype.card Ω₀).factorial : ℝ) *
              (G.deletionChromaticAltSeq d ⟨k, by omega⟩ : ℝ)) *
              (((Fintype.card Ω₀).factorial : ℝ) *
                (G.deletionChromaticAltSeq d ⟨k + 2, hk⟩ : ℝ)) := by ring
        _ ≤ (((Fintype.card Ω₀).factorial : ℝ) *
              (G.deletionChromaticAltSeq d ⟨k + 1, by omega⟩ : ℝ)) ^ 2 := hspec
        _ = (((Fintype.card Ω₀).factorial : ℝ) ^ 2) *
              ((G.deletionChromaticAltSeq d ⟨k + 1, by omega⟩ : ℝ) ^ 2) := by ring
    exact Int.cast_le.mp hcast
  · rw [symmetricWeightedChromaticLogConcaveFor_iff]
    by_cases hne : Nonempty (↥E(G) ≃ Ω)
    · obtain ⟨s⟩ := hne
      have hcard : E(G).ncard = Fintype.card Ω := by
        rw [← Nat.card_coe_set_eq, Nat.card_congr s, Nat.card_eq_fintype_card]
      by_cases hd : d ≤ E(G).ncard
      · have hlog := h G d hd
        rw [Graph.deletionChromaticSumLogConcaveFor_iff, isLogConcaveFin_iff] at hlog
        have hreal : IsLogConcaveFin (fun j ↦ ((G.deletionChromaticAltSeq d j : ℤ) : ℝ)) :=
          isLogConcaveFin_iff.mpr fun k hk ↦ by
            have := hlog k hk
            exact_mod_cast this
        obtain ⟨c, hc⟩ := weightedChromaticAltSeq_eq_const_mul_deletionChromaticAltSeq hf G s
        rw [hc]
        exact hreal.const_mul (sq_nonneg _)
      · have hzero : weightedChromaticInv f G = 0 :=
          weightedChromaticInv_eq_zero_of_card_lt f G (by omega)
        rw [show weightedChromaticAltSeq f G = fun _ ↦ 0 from funext fun j ↦ by
          simp [weightedChromaticAltSeq_apply, hzero]]
        exact isLogConcaveFin_const _ 0
    · have hzero : weightedChromaticInv f G = 0 := by
        rw [weightedChromaticInv_def, @finsum_of_isEmpty _ _ _ (not_nonempty_iff.mp hne)]
      rw [show weightedChromaticAltSeq f G = fun _ ↦ 0 from funext fun j ↦ by
        simp [weightedChromaticAltSeq_apply, hzero]]
      exact isLogConcaveFin_const _ 0

end WeightedChromaticLogConcavity

end Papers.arxiv_2203_14366
