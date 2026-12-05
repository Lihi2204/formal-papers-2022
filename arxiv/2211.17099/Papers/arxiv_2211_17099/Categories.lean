module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guojun Wu, Luoshan Xu, "Representations of
   Domains via CF-approximation Spaces", arXiv:2211.17099, https://arxiv.org/abs/2211.17099,
   DOI: https://doi.org/10.46298/entics.10420. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_17099.SpecialDomains
public import Mathlib.CategoryTheory.Equivalence

/-!
# CF-Approximable Relations and Categorical Equivalence with Continuous Domains

This module formalizes Section 5 (*CF-approximable Relations and Equivalence of Categories*) of Wu
and Xu, *Representations of Domains via CF-approximation Spaces* (`arXiv:2211.17099v2`), proved
under standard Lean axioms.

## Main declarations

- `IsCFApproximableRel`, `CFApproximableRel`, `CFApproximableRel.rel_tfae`: CF-approximable
  relations between CF-approximation spaces, bundled morphisms, projection lemmas, and the four-way
  upper-approximation characterization of relatedness on coordinating finite subsets.
- `CFApproximableRel.tildeTheta`, `CFApproximableRel.tildeThetaCFClosed`,
  `CFApproximableRel.inducedSetMap`, `CFApproximableRel.inducedMap`,
  `CFApproximableRel.subset_tildeTheta_iff`, `CFApproximableRel.scottContinuous_inducedMap`:
  auxiliary CF-closed operator $\widetilde{\Theta}$, induced Scott continuous map $f_\Theta$ between
  CF-closed set domains, and recovery of $\Theta$ from inclusion into $\widetilde{\Theta}(F)$.
- `relOfScottMap`, `isCFApproximableRel_relOfScottMap`, `CFApproximableRel.ofScottContinuous`,
  `CFApproximableRel.ofScottContinuous_inducedMap`,
  `CFApproximableRel.inducedMap_ofScottContinuous`, `cfApproximableRelEquivScottContinuous`:
  CF-approximable relation $\Theta_f$ induced by a Scott continuous map $f$ and the mutually inverse
  bijection between CF-approximable relations and Scott continuous maps.
- `CFApproximableRel.id`, `CFApproximableRel.comp`, `CFGA`, `ScottContinuousHom`, `CDOM`,
  `scottContinuous_orderIso`, `CDOM.isoOfOrderIso`: identity and relational composition of
  CF-approximable relations, the category `CFGA` of CF-approximation spaces, the category `CDOM` of
  continuous domains and Scott continuous maps, and categorical isomorphisms induced by order
  isomorphisms.
- `isEquivalence_of_full_faithful_essSurj`, `nonempty_equivalence_of_full_faithful_essSurj`,
  `cfClosedFunctor`, `instFaithfulCFClosedFunctor`, `instFullCFClosedFunctor`,
  `instEssSurjCFClosedFunctor`, `instIsEquivalenceCFClosedFunctor`, `cfgaEquivalenceCDOM`,
  `TopCFGA`, `ADOM`, `topCFClosedFunctor`, `topCFGAEquivalenceADOM`: full, faithful, and essentially
  surjective representation functors and categorical equivalences `CFGA.{u} ≌ CDOM.{u}` and
  `TopCFGA.{u} ≌ ADOM.{u}`, together with non-vacuity witnesses on `example35CFGA`.

## Source correspondence

Cites `Wu-Xu-repDomain-final.tex`, Section 5 (lines 585–829):

- `\label{dn-CF-app}` (Definition 5.1, lines 587–601): `IsCFApproximableRel`,
  `isCFApproximableRel_def`, `isCFApproximableRel_iff`, `CFApproximableRel`,
  `CFApproximableRel.mem_family_left`, `CFApproximableRel.mem_family_right`,
  `CFApproximableRel.exists_right`, `CFApproximableRel.left_mono`, `CFApproximableRel.right_mono`,
  `CFApproximableRel.interpolate`, `CFApproximableRel.directed_right`.
- `\label{pn1-CF-apprel}` (Proposition 5.2, lines 604–614): `CFApproximableRel.rel_tfae`,
  `CFApproximableRel.rel_iff_exists_left`, `CFApproximableRel.rel_iff_exists_right`,
  `CFApproximableRel.rel_iff_exists_both`.
- Line 618 and `\label{pn2-CF-apprel}` (Proposition 5.3, lines 620–646):
  `CFApproximableRel.tildeTheta`, `CFApproximableRel.tildeTheta_def`,
  `CFApproximableRel.mem_tildeTheta_iff`, `CFApproximableRel.inducedSetMap`,
  `CFApproximableRel.inducedSetMap_def`, `CFApproximableRel.mem_inducedSetMap_iff`,
  `CFApproximableRel.nonempty_upperApprox_rel`, `CFApproximableRel.directedOn_upperApprox_rel`,
  `CFApproximableRel.isCFClosed_tildeTheta`, `CFApproximableRel.tildeThetaCFClosed`,
  `CFApproximableRel.inducedSetMap_gaUpperApprox`, `CFApproximableRel.nonempty_tildeTheta_subset`,
  `CFApproximableRel.directedOn_tildeTheta_subset`, `CFApproximableRel.isCFClosed_inducedSetMap`,
  `CFApproximableRel.inducedMap`, `CFApproximableRel.coe_inducedMap_apply`,
  `CFApproximableRel.inducedMap_upperApproxCFClosed`.
- `\label{pn3-CF-apprel}` (Proposition 5.4, lines 648–658):
  `CFApproximableRel.subset_tildeTheta_iff`.
- `\label{tm-cfap-sco}` (Theorem 5.5, lines 659–672): `CFApproximableRel.monotone_inducedMap`,
  `CFApproximableRel.scottContinuous_inducedMap`.
- Theorem 5.6 (unlabeled `\begin{tm}`, lines 678–728): `relOfScottMap`, `relOfScottMap_def`,
  `relOfScottMap_iff`, `relOfScottMap_iff_subset`, `isCFApproximableRel_relOfScottMap`,
  `CFApproximableRel.ofScottContinuous`.
- `\label{1-1-apsc}` (Theorem 5.7, lines 730–751): `CFApproximableRel.ofScottContinuous_inducedMap`,
  `CFApproximableRel.inducedMap_ofScottContinuous`, `cfApproximableRelEquivScottContinuous`.
- Lines 755–764 (identity, composition, categories `CF-GA` and `CDOM`): `idRel`,
  `isCFApproximableRel_idRel`, `CFApproximableRel.id`, `CFApproximableRel.inducedMap_id`, `compRel`,
  `isCFApproximableRel_compRel`, `CFApproximableRel.comp`, `CFApproximableRel.inducedMap_comp`,
  `CFApproximableRel.comp_id`, `CFApproximableRel.id_comp`, `CFApproximableRel.comp_assoc`, `CFGA`,
  `ScottContinuousHom`, `scottContinuous_orderIso`, `ScottContinuousHom.ofOrderIso`, `CDOM`,
  `CDOM.isoOfOrderIso`.
- `\label{lm-cat-eqv}` (Lemma 5.8, lines 766–775, wrapping
  `CategoryTheory.Functor.IsEquivalence` and `CategoryTheory.Functor.asEquivalence`):
  `isEquivalence_of_full_faithful_essSurj`, `nonempty_equivalence_of_full_faithful_essSurj`.
- Theorem 5.9 (unlabeled `\begin{tm}`, lines 778–828): `cfClosedFunctor`,
  `instFaithfulCFClosedFunctor`, `instFullCFClosedFunctor`, `instEssSurjCFClosedFunctor`,
  `instIsEquivalenceCFClosedFunctor`, `cfgaEquivalenceCDOM`, `nonempty_cfgaEquivalenceCDOM`,
  `example35CFGA`, `instNontrivialCarrierCFClosedFunctorExample35`, `example35EmptyEnd`,
  `example35EmptyEnd_ne_id`, `instNontrivialEndExample35CFGA`.
- Line 829 (categorical equivalence between topological CF-approximation spaces and algebraic
  domains): `TopCFGA`, `ADOM`, `ADOM.isoOfOrderIso`, `topCFClosedFunctor`,
  `instFaithfulTopCFClosedFunctor`, `instFullTopCFClosedFunctor`, `instEssSurjTopCFClosedFunctor`,
  `instIsEquivalenceTopCFClosedFunctor`, `topCFGAEquivalenceADOM`,
  `nonempty_topCFGAEquivalenceADOM`.
-/

@[expose] public section

universe u v w w' u₁ v₁ u₂ v₂
open Set CategoryTheory

namespace Papers.arxiv_2211_17099

/-! ### CF-Approximable Relations Between CF-Approximation Spaces -/

/-- Unbundled predicate asserting that a binary relation `Θ : Set U₁ → Set U₂ → Prop` is a
*CF-approximable relation* from a CF-approximation space `S₁` to a CF-approximation space `S₂`:
`Θ` is supported on `S₁.family × S₂.family`, total on `S₁.family`, upward-closed on the left and
downward-closed on the right with respect to upper approximations, interpolating, and directed in
its second argument. -/
def IsCFApproximableRel {U₁ U₂ : Type*} (S₁ : CFApproxSpace U₁) (S₂ : CFApproxSpace U₂)
    (Θ : Set U₁ → Set U₂ → Prop) : Prop :=
  (∀ ⦃F G⦄, Θ F G → F ∈ S₁.family ∧ G ∈ S₂.family) ∧
  (∀ ⦃F⦄, F ∈ S₁.family → ∃ G ∈ S₂.family, Θ F G) ∧
  (∀ ⦃F F' G⦄, F ∈ S₁.family → F' ∈ S₁.family → G ∈ S₂.family →
    F ⊆ gaUpperApprox S₁.rel F' → Θ F G → Θ F' G) ∧
  (∀ ⦃F G G'⦄, F ∈ S₁.family → G ∈ S₂.family → G' ∈ S₂.family →
    Θ F G → G' ⊆ gaUpperApprox S₂.rel G → Θ F G') ∧
  (∀ ⦃F G⦄, F ∈ S₁.family → G ∈ S₂.family → Θ F G →
    ∃ F' ∈ S₁.family, ∃ G' ∈ S₂.family,
      F' ⊆ gaUpperApprox S₁.rel F ∧ G ⊆ gaUpperApprox S₂.rel G' ∧ Θ F' G') ∧
  (∀ ⦃F G₁ G₂⦄, F ∈ S₁.family → G₁ ∈ S₂.family → G₂ ∈ S₂.family →
    Θ F G₁ → Θ F G₂ →
    ∃ G₃ ∈ S₂.family, G₁ ∪ G₂ ⊆ gaUpperApprox S₂.rel G₃ ∧ Θ F G₃)
/-- Unfolding equation for `IsCFApproximableRel`. -/
theorem isCFApproximableRel_def {U₁ U₂ : Type*} (S₁ : CFApproxSpace U₁) (S₂ : CFApproxSpace U₂)
    (Θ : Set U₁ → Set U₂ → Prop) :
    IsCFApproximableRel S₁ S₂ Θ =
      ((∀ ⦃F G⦄, Θ F G → F ∈ S₁.family ∧ G ∈ S₂.family) ∧
      (∀ ⦃F⦄, F ∈ S₁.family → ∃ G ∈ S₂.family, Θ F G) ∧
      (∀ ⦃F F' G⦄, F ∈ S₁.family → F' ∈ S₁.family → G ∈ S₂.family →
        F ⊆ gaUpperApprox S₁.rel F' → Θ F G → Θ F' G) ∧
      (∀ ⦃F G G'⦄, F ∈ S₁.family → G ∈ S₂.family → G' ∈ S₂.family →
        Θ F G → G' ⊆ gaUpperApprox S₂.rel G → Θ F G') ∧
      (∀ ⦃F G⦄, F ∈ S₁.family → G ∈ S₂.family → Θ F G →
        ∃ F' ∈ S₁.family, ∃ G' ∈ S₂.family,
          F' ⊆ gaUpperApprox S₁.rel F ∧ G ⊆ gaUpperApprox S₂.rel G' ∧ Θ F' G') ∧
      (∀ ⦃F G₁ G₂⦄, F ∈ S₁.family → G₁ ∈ S₂.family → G₂ ∈ S₂.family →
        Θ F G₁ → Θ F G₂ →
        ∃ G₃ ∈ S₂.family, G₁ ∪ G₂ ⊆ gaUpperApprox S₂.rel G₃ ∧ Θ F G₃)) := rfl
/-- Characterization of `IsCFApproximableRel`. -/
@[grind =] theorem isCFApproximableRel_iff {U₁ U₂ : Type*} {S₁ : CFApproxSpace U₁}
    {S₂ : CFApproxSpace U₂} {Θ : Set U₁ → Set U₂ → Prop} :
    IsCFApproximableRel S₁ S₂ Θ ↔
      (∀ ⦃F G⦄, Θ F G → F ∈ S₁.family ∧ G ∈ S₂.family) ∧
      (∀ ⦃F⦄, F ∈ S₁.family → ∃ G ∈ S₂.family, Θ F G) ∧
      (∀ ⦃F F' G⦄, F ∈ S₁.family → F' ∈ S₁.family → G ∈ S₂.family →
        F ⊆ gaUpperApprox S₁.rel F' → Θ F G → Θ F' G) ∧
      (∀ ⦃F G G'⦄, F ∈ S₁.family → G ∈ S₂.family → G' ∈ S₂.family →
        Θ F G → G' ⊆ gaUpperApprox S₂.rel G → Θ F G') ∧
      (∀ ⦃F G⦄, F ∈ S₁.family → G ∈ S₂.family → Θ F G →
        ∃ F' ∈ S₁.family, ∃ G' ∈ S₂.family,
          F' ⊆ gaUpperApprox S₁.rel F ∧ G ⊆ gaUpperApprox S₂.rel G' ∧ Θ F' G') ∧
      (∀ ⦃F G₁ G₂⦄, F ∈ S₁.family → G₁ ∈ S₂.family → G₂ ∈ S₂.family →
        Θ F G₁ → Θ F G₂ →
        ∃ G₃ ∈ S₂.family, G₁ ∪ G₂ ⊆ gaUpperApprox S₂.rel G₃ ∧ Θ F G₃) := Iff.rfl

/-- Bundled *CF-approximable relation* from a CF-approximation space `S₁` to a CF-approximation
space `S₂`. -/
@[ext] structure CFApproximableRel {U₁ : Type u} {U₂ : Type v}
    (S₁ : CFApproxSpace U₁) (S₂ : CFApproxSpace U₂) where
  /-- The underlying binary relation $\Theta \subseteq \mathcal{F}_1 \times \mathcal{F}_2$. -/
  rel : Set U₁ → Set U₂ → Prop
  /-- Proof that `rel` is a CF-approximable relation from `S₁` to `S₂`. -/
  isCFApproximable : IsCFApproximableRel S₁ S₂ rel

namespace CFApproximableRel
section Basic
variable {U₁ : Type u} {U₂ : Type v} {S₁ : CFApproxSpace U₁} {S₂ : CFApproxSpace U₂}

/-- Left domain membership: if `Θ.rel F G` holds, then `F ∈ S₁.family`. -/
theorem mem_family_left (Θ : CFApproximableRel S₁ S₂) {F : Set U₁} {G : Set U₂}
    (h : Θ.rel F G) : F ∈ S₁.family := (Θ.isCFApproximable.1 h).1
/-- Right codomain membership: if `Θ.rel F G` holds, then `G ∈ S₂.family`. -/
theorem mem_family_right (Θ : CFApproximableRel S₁ S₂) {F : Set U₁} {G : Set U₂}
    (h : Θ.rel F G) : G ∈ S₂.family := (Θ.isCFApproximable.1 h).2
/-- Totality on `S₁.family`: every `F ∈ S₁.family` is related by `Θ` to some `G ∈ S₂.family`. -/
theorem exists_right (Θ : CFApproximableRel S₁ S₂) {F : Set U₁} (hF : F ∈ S₁.family) :
    ∃ G ∈ S₂.family, Θ.rel F G := Θ.isCFApproximable.2.1 hF
/-- Left upper-approximation monotonicity: if `F' ∈ S₁.family`, `F ⊆ gaUpperApprox S₁.rel F'`,
and `Θ.rel F G`, then `Θ.rel F' G`. -/
theorem left_mono (Θ : CFApproximableRel S₁ S₂) {F F' : Set U₁} {G : Set U₂}
    (hF' : F' ∈ S₁.family) (hsub : F ⊆ gaUpperApprox S₁.rel F') (hFG : Θ.rel F G) :
    Θ.rel F' G :=
  Θ.isCFApproximable.2.2.1 (Θ.mem_family_left hFG) hF' (Θ.mem_family_right hFG) hsub hFG
/-- Right upper-approximation monotonicity: if `G' ∈ S₂.family`, `Θ.rel F G`, and
`G' ⊆ gaUpperApprox S₂.rel G`, then `Θ.rel F G'`. -/
theorem right_mono (Θ : CFApproximableRel S₁ S₂) {F : Set U₁} {G G' : Set U₂}
    (hG' : G' ∈ S₂.family) (hFG : Θ.rel F G) (hsub : G' ⊆ gaUpperApprox S₂.rel G) :
    Θ.rel F G' :=
  Θ.isCFApproximable.2.2.2.1 (Θ.mem_family_left hFG) (Θ.mem_family_right hFG) hG' hFG hsub
/-- Interpolation property of a CF-approximable relation `Θ`: if `Θ.rel F G`, then there exist
`F' ∈ S₁.family` and `G' ∈ S₂.family` with `F' ⊆ gaUpperApprox S₁.rel F`,
`G ⊆ gaUpperApprox S₂.rel G'`, and `Θ.rel F' G'`. -/
theorem interpolate (Θ : CFApproximableRel S₁ S₂) {F : Set U₁} {G : Set U₂} (hFG : Θ.rel F G) :
    ∃ F' ∈ S₁.family, ∃ G' ∈ S₂.family,
      F' ⊆ gaUpperApprox S₁.rel F ∧ G ⊆ gaUpperApprox S₂.rel G' ∧ Θ.rel F' G' :=
  Θ.isCFApproximable.2.2.2.2.1 (Θ.mem_family_left hFG) (Θ.mem_family_right hFG) hFG
/-- Directedness in the second argument: if `Θ.rel F G₁` and `Θ.rel F G₂`, then there exists
`G₃ ∈ S₂.family` such that `G₁ ∪ G₂ ⊆ gaUpperApprox S₂.rel G₃` and `Θ.rel F G₃`. -/
theorem directed_right (Θ : CFApproximableRel S₁ S₂) {F : Set U₁} {G₁ G₂ : Set U₂}
    (hFG₁ : Θ.rel F G₁) (hFG₂ : Θ.rel F G₂) :
    ∃ G₃ ∈ S₂.family, G₁ ∪ G₂ ⊆ gaUpperApprox S₂.rel G₃ ∧ Θ.rel F G₃ :=
  Θ.isCFApproximable.2.2.2.2.2 (Θ.mem_family_left hFG₁) (Θ.mem_family_right hFG₁)
    (Θ.mem_family_right hFG₂) hFG₁ hFG₂

/-! ### Equivalent Characterizations of Relatedness -/

/-- Four-way equivalence characterizing `Θ.rel F G` for `F ∈ S₁.family` and `G ∈ S₂.family` via
one-sided and two-sided upper-approximation witnesses. -/
theorem rel_tfae (Θ : CFApproximableRel S₁ S₂) {F : Set U₁} {G : Set U₂}
    (hF : F ∈ S₁.family) (hG : G ∈ S₂.family) :
    List.TFAE [
      Θ.rel F G,
      ∃ F' ∈ S₁.family, F' ⊆ gaUpperApprox S₁.rel F ∧ Θ.rel F' G,
      ∃ G' ∈ S₂.family, Θ.rel F G' ∧ G ⊆ gaUpperApprox S₂.rel G',
      ∃ F' ∈ S₁.family, ∃ G' ∈ S₂.family,
        F' ⊆ gaUpperApprox S₁.rel F ∧ G ⊆ gaUpperApprox S₂.rel G' ∧ Θ.rel F' G'] := by
  tfae_have 1 → 4 := fun h ↦ Θ.interpolate h
  tfae_have 4 → 2 := fun ⟨F', hF', _, _, hF'F, hGG', hF'G'⟩ ↦
    ⟨F', hF', hF'F, Θ.right_mono hG hF'G' hGG'⟩
  tfae_have 2 → 1 := fun ⟨_, _, hF'F, hF'G⟩ ↦ Θ.left_mono hF hF'F hF'G
  tfae_have 4 → 3 := fun ⟨_, _, G', hG', hF'F, hGG', hF'G'⟩ ↦
    ⟨G', hG', Θ.left_mono hF hF'F hF'G', hGG'⟩
  tfae_have 3 → 1 := fun ⟨_, _, hFG', hGG'⟩ ↦ Θ.right_mono hG hFG' hGG'
  tfae_finish

/-- Left interpolation equivalence for `Θ.rel F G` when `F ∈ S₁.family`. -/
theorem rel_iff_exists_left (Θ : CFApproximableRel S₁ S₂) {F : Set U₁} {G : Set U₂}
    (hF : F ∈ S₁.family) :
    Θ.rel F G ↔ ∃ F' ∈ S₁.family, F' ⊆ gaUpperApprox S₁.rel F ∧ Θ.rel F' G := by
  refine ⟨fun hFG ↦ ?_, fun ⟨_, _, hF'F, hF'G⟩ ↦ Θ.left_mono hF hF'F hF'G⟩
  obtain ⟨F', hF', _, _, hF'F, hGG', hF'G'⟩ := Θ.interpolate hFG
  exact ⟨F', hF', hF'F, Θ.right_mono (Θ.mem_family_right hFG) hF'G' hGG'⟩
/-- Right interpolation equivalence for `Θ.rel F G` when `G ∈ S₂.family`. -/
theorem rel_iff_exists_right (Θ : CFApproximableRel S₁ S₂) {F : Set U₁} {G : Set U₂}
    (hG : G ∈ S₂.family) :
    Θ.rel F G ↔ ∃ G' ∈ S₂.family, Θ.rel F G' ∧ G ⊆ gaUpperApprox S₂.rel G' := by
  refine ⟨fun hFG ↦ ?_, fun ⟨_, _, hFG', hGG'⟩ ↦ Θ.right_mono hG hFG' hGG'⟩
  obtain ⟨_, _, G', hG', hF'F, hGG', hF'G'⟩ := Θ.interpolate hFG
  exact ⟨G', hG', Θ.left_mono (Θ.mem_family_left hFG) hF'F hF'G', hGG'⟩
/-- Two-sided interpolation equivalence for `Θ.rel F G` when `F ∈ S₁.family` and
`G ∈ S₂.family`. -/
theorem rel_iff_exists_both (Θ : CFApproximableRel S₁ S₂) {F : Set U₁} {G : Set U₂}
    (hF : F ∈ S₁.family) (hG : G ∈ S₂.family) :
    Θ.rel F G ↔ ∃ F' ∈ S₁.family, ∃ G' ∈ S₂.family,
      F' ⊆ gaUpperApprox S₁.rel F ∧ G ⊆ gaUpperApprox S₂.rel G' ∧ Θ.rel F' G' :=
  (Θ.rel_tfae hF hG).out 1 4

/-! ### Auxiliary Operator $\widetilde{\Theta}$ and Induced Scott Continuous Map $f_\Theta$ -/

/-- The auxiliary set $\widetilde{\Theta}(F) = \bigcup \{\overline{R_2}(G) \mid G \in
\mathcal{F}_2,\, F \mathrel{\Theta} G\}$ associated to `Θ` and `F ⊆ U₁`. -/
def tildeTheta (Θ : CFApproximableRel S₁ S₂) (F : Set U₁) : Set U₂ :=
  ⋃ (G ∈ S₂.family) (_ : Θ.rel F G), gaUpperApprox S₂.rel G
/-- Unfolding equation for `CFApproximableRel.tildeTheta`. -/
theorem tildeTheta_def (Θ : CFApproximableRel S₁ S₂) (F : Set U₁) :
    Θ.tildeTheta F = ⋃ (G ∈ S₂.family) (_ : Θ.rel F G), gaUpperApprox S₂.rel G := rfl
/-- Membership characterization for `Θ.tildeTheta F`. -/
@[simp, grind =] theorem mem_tildeTheta_iff (Θ : CFApproximableRel S₁ S₂) {F : Set U₁} {y : U₂} :
    y ∈ Θ.tildeTheta F ↔ ∃ G ∈ S₂.family, Θ.rel F G ∧ y ∈ gaUpperApprox S₂.rel G := by
  simp only [tildeTheta, mem_iUnion, exists_prop]

/-- The set-level map $f_\Theta(E) = \bigcup \{\widetilde{\Theta}(F) \mid F \in \mathcal{F}_1,\,
F \subseteq E\}$ induced by `Θ`. -/
def inducedSetMap (Θ : CFApproximableRel S₁ S₂) (E : Set U₁) : Set U₂ :=
  ⋃ (F ∈ S₁.family) (_ : F ⊆ E), Θ.tildeTheta F
/-- Unfolding equation for `CFApproximableRel.inducedSetMap`. -/
theorem inducedSetMap_def (Θ : CFApproximableRel S₁ S₂) (E : Set U₁) :
    Θ.inducedSetMap E = ⋃ (F ∈ S₁.family) (_ : F ⊆ E), Θ.tildeTheta F := rfl
/-- Membership characterization for `Θ.inducedSetMap E`. -/
@[simp, grind =] theorem mem_inducedSetMap_iff (Θ : CFApproximableRel S₁ S₂) {E : Set U₁}
    {y : U₂} :
    y ∈ Θ.inducedSetMap E ↔ ∃ F ∈ S₁.family, F ⊆ E ∧ y ∈ Θ.tildeTheta F := by
  simp only [inducedSetMap, mem_iUnion, exists_prop]

/-- If `F' ∈ S₁.family` and `F ⊆ gaUpperApprox S₁.rel F'`, then
`Θ.tildeTheta F ⊆ Θ.tildeTheta F'`. -/
theorem tildeTheta_subset_of_subset_gaUpperApprox (Θ : CFApproximableRel S₁ S₂)
    {F F' : Set U₁} (hF' : F' ∈ S₁.family) (hsub : F ⊆ gaUpperApprox S₁.rel F') :
    Θ.tildeTheta F ⊆ Θ.tildeTheta F' := by
  intro y hy; obtain ⟨G, hG, hFG, hyG⟩ := (Θ.mem_tildeTheta_iff).mp hy
  exact (Θ.mem_tildeTheta_iff).mpr ⟨G, hG, Θ.left_mono hF' hsub hFG, hyG⟩

/-- For `F ∈ S₁.family`, the family `{gaUpperApprox S₂.rel G | G ∈ S₂.family, Θ.rel F G}` is
nonempty. -/
theorem nonempty_upperApprox_rel (Θ : CFApproximableRel S₁ S₂) {F : Set U₁}
    (hF : F ∈ S₁.family) :
    {X : Set U₂ | ∃ G ∈ S₂.family, Θ.rel F G ∧ X = gaUpperApprox S₂.rel G}.Nonempty := by
  obtain ⟨G, hG, hFG⟩ := Θ.exists_right hF; exact ⟨gaUpperApprox S₂.rel G, G, hG, hFG, rfl⟩
/-- The family `{gaUpperApprox S₂.rel G | G ∈ S₂.family, Θ.rel F G}` is inclusion-directed. -/
theorem directedOn_upperApprox_rel (Θ : CFApproximableRel S₁ S₂) (F : Set U₁) :
    DirectedOn (· ⊆ ·)
      {X : Set U₂ | ∃ G ∈ S₂.family, Θ.rel F G ∧ X = gaUpperApprox S₂.rel G} := by
  rintro _ ⟨G₁, _, hFG₁, rfl⟩ _ ⟨G₂, _, hFG₂, rfl⟩
  obtain ⟨G₃, hG₃, h12, hFG₃⟩ := Θ.directed_right hFG₁ hFG₂
  exact ⟨gaUpperApprox S₂.rel G₃, ⟨G₃, hG₃, hFG₃, rfl⟩,
    S₂.gaUpperApprox_subset_of_subset (subset_union_left.trans h12),
    S₂.gaUpperApprox_subset_of_subset (subset_union_right.trans h12)⟩

private lemma tildeTheta_eq_sUnion_upperApprox_rel (Θ : CFApproximableRel S₁ S₂) (F : Set U₁) :
    Θ.tildeTheta F =
      ⋃₀ {X : Set U₂ | ∃ G ∈ S₂.family, Θ.rel F G ∧ X = gaUpperApprox S₂.rel G} := by
  ext y; simp only [mem_tildeTheta_iff, mem_sUnion, mem_ofPred_eq]
  exact ⟨fun ⟨G, hG, hFG, hy⟩ ↦ ⟨gaUpperApprox S₂.rel G, ⟨G, hG, hFG, rfl⟩, hy⟩,
    fun ⟨_, ⟨G, hG, hFG, rfl⟩, hy⟩ ↦ ⟨G, hG, hFG, hy⟩⟩

/-- For every `F ∈ S₁.family`, `Θ.tildeTheta F` is CF-closed in `S₂`. -/
theorem isCFClosed_tildeTheta (Θ : CFApproximableRel S₁ S₂) {F : Set U₁}
    (hF : F ∈ S₁.family) : IsCFClosed S₂ (Θ.tildeTheta F) := by
  rw [Θ.tildeTheta_eq_sUnion_upperApprox_rel F]
  refine isCFClosed_sUnion_of_directedOn (Θ.nonempty_upperApprox_rel hF) ?_
    (Θ.directedOn_upperApprox_rel F)
  rintro _ ⟨G, hG, _, rfl⟩; exact mem_cfClosedSets_iff.mpr (S₂.isCFClosed_gaUpperApprox hG)

/-- Bundled CF-closed set $\widetilde{\Theta}(F) \in \mathfrak{C}(U_2, R_2, \mathcal{F}_2)$ for
`F ∈ S₁.family`. -/
def tildeThetaCFClosed (Θ : CFApproximableRel S₁ S₂) {F : Set U₁} (hF : F ∈ S₁.family) :
    CFClosed S₂ where
  carrier := Θ.tildeTheta F
  isCFClosed := by exact Θ.isCFClosed_tildeTheta hF
/-- Underlying carrier of `Θ.tildeThetaCFClosed hF`. -/
@[simp] theorem coe_tildeThetaCFClosed (Θ : CFApproximableRel S₁ S₂) {F : Set U₁}
    (hF : F ∈ S₁.family) :
    ((Θ.tildeThetaCFClosed hF : CFClosed S₂) : Set U₂) = Θ.tildeTheta F := rfl
/-- Membership in `Θ.tildeThetaCFClosed hF`. -/
@[simp, grind =] theorem mem_tildeThetaCFClosed_iff (Θ : CFApproximableRel S₁ S₂) {F : Set U₁}
    (hF : F ∈ S₁.family) {y : U₂} :
    y ∈ Θ.tildeThetaCFClosed hF ↔ y ∈ Θ.tildeTheta F := Iff.rfl

/-- For any `F ∈ S₁.family`, `Θ.inducedSetMap (gaUpperApprox S₁.rel F) = Θ.tildeTheta F`. -/
theorem inducedSetMap_gaUpperApprox (Θ : CFApproximableRel S₁ S₂) {F : Set U₁}
    (hF : F ∈ S₁.family) :
    Θ.inducedSetMap (gaUpperApprox S₁.rel F) = Θ.tildeTheta F := by
  ext y; simp only [mem_inducedSetMap_iff, mem_tildeTheta_iff]
  refine ⟨fun ⟨_, _, hF'F, G, hG, hF'G, hy⟩ ↦ ⟨G, hG, Θ.left_mono hF hF'F hF'G, hy⟩, ?_⟩
  rintro ⟨G, hG, hFG, hy⟩
  obtain ⟨F', hF', hF'F, hF'G⟩ := (Θ.rel_iff_exists_left hF).mp hFG
  exact ⟨F', hF', hF'F, G, hG, hF'G, hy⟩

/-- For any `E : CFClosed S₁`, `{Θ.tildeTheta F | F ∈ S₁.family, F ⊆ E}` is nonempty. -/
theorem nonempty_tildeTheta_subset (Θ : CFApproximableRel S₁ S₂) (E : CFClosed S₁) :
    {Y : Set U₂ | ∃ F ∈ S₁.family, F ⊆ (E : Set U₁) ∧ Y = Θ.tildeTheta F}.Nonempty := by
  obtain ⟨F, hF, _, _, hFE⟩ := isCFClosed_iff.mp E.isCFClosed finite_empty (empty_subset _)
  exact ⟨Θ.tildeTheta F, F, hF, hFE, rfl⟩
/-- For any `E : CFClosed S₁`, `{Θ.tildeTheta F | F ∈ S₁.family, F ⊆ E}` is inclusion-directed. -/
theorem directedOn_tildeTheta_subset (Θ : CFApproximableRel S₁ S₂) (E : CFClosed S₁) :
    DirectedOn (· ⊆ ·)
      {Y : Set U₂ | ∃ F ∈ S₁.family, F ⊆ (E : Set U₁) ∧ Y = Θ.tildeTheta F} := by
  rintro _ ⟨F₁, hF₁, hF₁E, rfl⟩ _ ⟨F₂, hF₂, hF₂E, rfl⟩
  obtain ⟨F₃, hF₃, h12, _, hF₃E⟩ := isCFClosed_iff.mp E.isCFClosed
    ((S₁.finite_mem hF₁).union (S₁.finite_mem hF₂)) (union_subset hF₁E hF₂E)
  exact ⟨Θ.tildeTheta F₃, ⟨F₃, hF₃, hF₃E, rfl⟩,
    Θ.tildeTheta_subset_of_subset_gaUpperApprox hF₃ (subset_union_left.trans h12),
    Θ.tildeTheta_subset_of_subset_gaUpperApprox hF₃ (subset_union_right.trans h12)⟩

private lemma inducedSetMap_eq_sUnion_tildeTheta_subset (Θ : CFApproximableRel S₁ S₂)
    (E : Set U₁) :
    Θ.inducedSetMap E =
      ⋃₀ {Y : Set U₂ | ∃ F ∈ S₁.family, F ⊆ E ∧ Y = Θ.tildeTheta F} := by
  ext y; simp only [mem_inducedSetMap_iff, mem_sUnion, mem_ofPred_eq]
  exact ⟨fun ⟨F, hF, hFE, hy⟩ ↦ ⟨Θ.tildeTheta F, ⟨F, hF, hFE, rfl⟩, hy⟩,
    fun ⟨_, ⟨F, hF, hFE, rfl⟩, hy⟩ ↦ ⟨F, hF, hFE, hy⟩⟩

/-- For every `E : CFClosed S₁`, `Θ.inducedSetMap E` is CF-closed in `S₂`. -/
theorem isCFClosed_inducedSetMap (Θ : CFApproximableRel S₁ S₂) (E : CFClosed S₁) :
    IsCFClosed S₂ (Θ.inducedSetMap E) := by
  rw [Θ.inducedSetMap_eq_sUnion_tildeTheta_subset E]
  refine isCFClosed_sUnion_of_directedOn (Θ.nonempty_tildeTheta_subset E) ?_
    (Θ.directedOn_tildeTheta_subset E)
  rintro _ ⟨F, hF, _, rfl⟩; exact mem_cfClosedSets_iff.mpr (Θ.isCFClosed_tildeTheta hF)

/-- Bundled map $f_\Theta : \mathfrak{C}(U_1, R_1, \mathcal{F}_1) \to
\mathfrak{C}(U_2, R_2, \mathcal{F}_2)$ induced by a CF-approximable relation `Θ`. -/
def inducedMap (Θ : CFApproximableRel S₁ S₂) (E : CFClosed S₁) : CFClosed S₂ where
  carrier := Θ.inducedSetMap E
  isCFClosed := by exact Θ.isCFClosed_inducedSetMap E
/-- Underlying carrier of `Θ.inducedMap E`. -/
@[simp] theorem coe_inducedMap_apply (Θ : CFApproximableRel S₁ S₂) (E : CFClosed S₁) :
    ((Θ.inducedMap E : CFClosed S₂) : Set U₂) = Θ.inducedSetMap E := rfl
/-- Membership in `Θ.inducedMap E`. -/
@[simp, grind =] theorem mem_inducedMap_iff (Θ : CFApproximableRel S₁ S₂) (E : CFClosed S₁)
    {y : U₂} : y ∈ Θ.inducedMap E ↔ y ∈ Θ.inducedSetMap E := Iff.rfl
/-- Evaluation of `Θ.inducedMap` on `upperApproxCFClosed S₁ hF` yields `Θ.tildeThetaCFClosed hF`. -/
@[simp] theorem inducedMap_upperApproxCFClosed (Θ : CFApproximableRel S₁ S₂) {F : Set U₁}
    (hF : F ∈ S₁.family) :
    Θ.inducedMap (upperApproxCFClosed S₁ hF) = Θ.tildeThetaCFClosed hF :=
  CFClosed.ext (Θ.inducedSetMap_gaUpperApprox hF)

/-- For `F ∈ S₁.family` and `G ∈ S₂.family`, `G ⊆ Θ.tildeTheta F` holds if and only if
`Θ.rel F G`. -/
theorem subset_tildeTheta_iff (Θ : CFApproximableRel S₁ S₂) {F : Set U₁} {G : Set U₂}
    (hF : F ∈ S₁.family) (hG : G ∈ S₂.family) :
    G ⊆ Θ.tildeTheta F ↔ Θ.rel F G := by
  constructor
  · intro hsub; rw [Θ.tildeTheta_eq_sUnion_upperApprox_rel F] at hsub
    obtain ⟨_, ⟨G', hG', hFG', rfl⟩, hGG'⟩ := exists_mem_of_finite_subset_sUnion_directedOn
      (Θ.nonempty_upperApprox_rel hF) (Θ.directedOn_upperApprox_rel F) (S₂.finite_mem hG) hsub
    exact Θ.right_mono hG hFG' hGG'
  · intro hFG
    obtain ⟨G', hG', hFG', hGG'⟩ := (Θ.rel_iff_exists_right hG).mp hFG
    exact fun y hy ↦ (Θ.mem_tildeTheta_iff).mpr ⟨G', hG', hFG', hGG' hy⟩

/-- Monotonicity of `Θ.inducedSetMap` with respect to set inclusion. -/
theorem monotone_inducedSetMap (Θ : CFApproximableRel S₁ S₂) : Monotone Θ.inducedSetMap := by
  intro E₁ E₂ h12 y hy; obtain ⟨F, hF, hFE₁, hyF⟩ := (Θ.mem_inducedSetMap_iff).mp hy
  exact (Θ.mem_inducedSetMap_iff).mpr ⟨F, hF, hFE₁.trans h12, hyF⟩
/-- Monotonicity of `Θ.inducedMap` between `CFClosed S₁` and `CFClosed S₂`. -/
theorem monotone_inducedMap (Θ : CFApproximableRel S₁ S₂) : Monotone Θ.inducedMap :=
  fun _ _ h12 ↦ Θ.monotone_inducedSetMap h12

/-- For every CF-approximable relation `Θ` from `S₁` to `S₂`, the induced map
`Θ.inducedMap : CFClosed S₁ → CFClosed S₂` is Scott continuous. -/
theorem scottContinuous_inducedMap (Θ : CFApproximableRel S₁ S₂) :
    ScottContinuous Θ.inducedMap := by
  intro 𝒟 hne hdir M hlub
  have hne' : (Θ.inducedMap '' 𝒟).Nonempty := hne.image Θ.inducedMap
  have hdir' : DirectedOn (· ≤ ·) (Θ.inducedMap '' 𝒟) :=
    directedOn_image.mpr (hdir.mono fun _ _ h ↦ Θ.monotone_inducedMap h)
  rw [CFClosed.isLUB_of_directedOn hne' hdir']
  refine Subset.antisymm (fun y hy ↦ ?_) (iUnion₂_subset ?_)
  · obtain ⟨F, hF, hFM, hyF⟩ := (Θ.mem_inducedSetMap_iff).mp hy
    have hFsub : F ⊆ ⋃₀ ((SetLike.coe : CFClosed S₁ → Set U₁) '' 𝒟) := by
      rw [sUnion_image, ← CFClosed.coe_eq_biUnion_of_isLUB_of_directedOn hne hdir hlub]
      exact hFM
    obtain ⟨_, ⟨E, hE𝒟, rfl⟩, hFE⟩ := exists_mem_of_finite_subset_sUnion_directedOn
      (hne.image _) (directedOn_image.mpr hdir) (S₁.finite_mem hF) hFsub
    exact mem_iUnion₂.mpr ⟨Θ.inducedMap E, ⟨E, hE𝒟, rfl⟩,
      (Θ.mem_inducedSetMap_iff).mpr ⟨F, hF, hFE, hyF⟩⟩
  · rintro _ ⟨E, hE𝒟, rfl⟩; exact Θ.monotone_inducedMap (hlub.1 hE𝒟)

end Basic
end CFApproximableRel

/-! ### CF-Approximable Relation Induced by a Scott Continuous Map and Mutual Inverses -/

/-- Binary relation $\Theta_f \subseteq \mathcal{F}_1 \times \mathcal{F}_2$ associated to a map
`f : CFClosed S₁ → CFClosed S₂`, defined by `F ∈ S₁.family`, `G ∈ S₂.family`, and
`G ⊆ f (upperApproxCFClosed S₁ hF)`. -/
def relOfScottMap {U₁ : Type u} {U₂ : Type v} (S₁ : CFApproxSpace U₁) (S₂ : CFApproxSpace U₂)
    (f : CFClosed S₁ → CFClosed S₂) (F : Set U₁) (G : Set U₂) : Prop :=
  ∃ hF : F ∈ S₁.family, G ∈ S₂.family ∧ G ⊆ (f (upperApproxCFClosed S₁ hF) : Set U₂)
/-- Unfolding equation for `relOfScottMap`. -/
theorem relOfScottMap_def {U₁ : Type u} {U₂ : Type v} (S₁ : CFApproxSpace U₁)
    (S₂ : CFApproxSpace U₂) (f : CFClosed S₁ → CFClosed S₂) (F : Set U₁) (G : Set U₂) :
    relOfScottMap S₁ S₂ f F G =
      (∃ hF : F ∈ S₁.family, G ∈ S₂.family ∧ G ⊆ (f (upperApproxCFClosed S₁ hF) : Set U₂)) := rfl
/-- Characterization of `relOfScottMap`. -/
@[grind =] theorem relOfScottMap_iff {U₁ : Type u} {U₂ : Type v} {S₁ : CFApproxSpace U₁}
    {S₂ : CFApproxSpace U₂} {f : CFClosed S₁ → CFClosed S₂} {F : Set U₁} {G : Set U₂} :
    relOfScottMap S₁ S₂ f F G ↔
      ∃ hF : F ∈ S₁.family, G ∈ S₂.family ∧ G ⊆ (f (upperApproxCFClosed S₁ hF) : Set U₂) := Iff.rfl
/-- Characterization of `relOfScottMap S₁ S₂ f F G` when `F ∈ S₁.family` and `G ∈ S₂.family`. -/
@[simp] theorem relOfScottMap_iff_subset {U₁ : Type u} {U₂ : Type v} (S₁ : CFApproxSpace U₁)
    (S₂ : CFApproxSpace U₂) (f : CFClosed S₁ → CFClosed S₂) {F : Set U₁} {G : Set U₂}
    (hF : F ∈ S₁.family) (hG : G ∈ S₂.family) :
    relOfScottMap S₁ S₂ f F G ↔ G ⊆ (f (upperApproxCFClosed S₁ hF) : Set U₂) :=
  ⟨fun ⟨_, _, hsub⟩ ↦ hsub, fun hsub ↦ ⟨hF, hG, hsub⟩⟩

/-- For every Scott continuous map `f : CFClosed S₁ → CFClosed S₂`, the induced binary relation
`relOfScottMap S₁ S₂ f` is CF-approximable from `S₁` to `S₂`. -/
theorem isCFApproximableRel_relOfScottMap {U₁ : Type u} {U₂ : Type v}
    {S₁ : CFApproxSpace U₁} {S₂ : CFApproxSpace U₂} {f : CFClosed S₁ → CFClosed S₂}
    (hf : ScottContinuous f) :
    IsCFApproximableRel S₁ S₂ (relOfScottMap S₁ S₂ f) := by
  rw [isCFApproximableRel_iff]
  refine ⟨fun _ _ ⟨hF, hG, _⟩ ↦ ⟨hF, hG⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro F hF
    obtain ⟨G, hG, _, _, hGf⟩ :=
      isCFClosed_iff.mp (f (upperApproxCFClosed S₁ hF)).isCFClosed finite_empty (empty_subset _)
    exact ⟨G, hG, hF, hG, hGf⟩
  · intro F F' G _ hF' hG hsub ⟨hF, _, hGf⟩
    have hle : upperApproxCFClosed S₁ hF ≤ upperApproxCFClosed S₁ hF' :=
      S₁.gaUpperApprox_subset_of_subset hsub
    exact ⟨hF', hG, hGf.trans (hf.monotone hle)⟩
  · intro F G G' _ _ hG' ⟨hF, _, hGf⟩ hG'G
    exact ⟨hF, hG', hG'G.trans ((f (upperApproxCFClosed S₁ hF)).gaUpperApprox_subset hGf)⟩
  · intro F G hF hG ⟨_, _, hGf⟩
    let E₁ : CFClosed S₁ := upperApproxCFClosed S₁ hF
    obtain ⟨G', hG', hGG', _, hG'f⟩ :=
      isCFClosed_iff.mp (f E₁).isCFClosed (S₂.finite_mem hG) hGf
    have hne : (f '' E₁.approxSet).Nonempty := E₁.nonempty_approxSet.image f
    have hdir : DirectedOn (· ≤ ·) (f '' E₁.approxSet) :=
      directedOn_image.mpr (E₁.directedOn_approxSet.mono fun _ _ h ↦ hf.monotone h)
    have hlub : IsLUB (f '' E₁.approxSet) (f E₁) :=
      hf E₁.nonempty_approxSet E₁.directedOn_approxSet E₁.isLUB_approxSet
    have hG'sub : G' ⊆ ⋃₀ ((SetLike.coe : CFClosed S₂ → Set U₂) '' (f '' E₁.approxSet)) := by
      rw [sUnion_image, ← CFClosed.coe_eq_biUnion_of_isLUB_of_directedOn hne hdir hlub]
      exact hG'f
    obtain ⟨_, ⟨_, ⟨B, hBmem, rfl⟩, rfl⟩, hG'B⟩ := exists_mem_of_finite_subset_sUnion_directedOn
      (hne.image _) (directedOn_image.mpr hdir) (S₂.finite_mem hG') hG'sub
    obtain ⟨F', hF', hF'F, rfl⟩ := CFClosed.mem_approxSet_iff.mp hBmem
    exact ⟨F', hF', G', hG', hF'F, hGG', hF', hG', hG'B⟩
  · intro F G₁ G₂ hF hG₁ hG₂ ⟨_, _, hG₁f⟩ ⟨_, _, hG₂f⟩
    obtain ⟨G₃, hG₃, h12, _, hG₃f⟩ := isCFClosed_iff.mp (f (upperApproxCFClosed S₁ hF)).isCFClosed
      ((S₂.finite_mem hG₁).union (S₂.finite_mem hG₂)) (union_subset hG₁f hG₂f)
    exact ⟨G₃, hG₃, h12, hF, hG₃, hG₃f⟩

namespace CFApproximableRel

section ScottBijection
variable {U₁ : Type u} {U₂ : Type v} {S₁ : CFApproxSpace U₁} {S₂ : CFApproxSpace U₂}

/-- Bundled CF-approximable relation $\Theta_f$ associated to a Scott continuous map
`f : CFClosed S₁ → CFClosed S₂`. -/
def ofScottContinuous {f : CFClosed S₁ → CFClosed S₂} (hf : ScottContinuous f) :
    CFApproximableRel S₁ S₂ where
  rel := relOfScottMap S₁ S₂ f
  isCFApproximable := by exact isCFApproximableRel_relOfScottMap hf
/-- Underlying relation of `CFApproximableRel.ofScottContinuous hf`. -/
@[simp] theorem ofScottContinuous_rel {f : CFClosed S₁ → CFClosed S₂} (hf : ScottContinuous f) :
    (ofScottContinuous hf).rel = relOfScottMap S₁ S₂ f := rfl

private lemma tildeTheta_ofScottContinuous {f : CFClosed S₁ → CFClosed S₂}
    (hf : ScottContinuous f) {F : Set U₁} (hF : F ∈ S₁.family) :
    (ofScottContinuous hf).tildeTheta F = (f (upperApproxCFClosed S₁ hF) : Set U₂) := by
  ext y; rw [mem_tildeTheta_iff]
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨G, hG, hFG, hyG⟩
    have hGf : G ⊆ (f (upperApproxCFClosed S₁ hF) : Set U₂) := by
      simpa [ofScottContinuous_rel, relOfScottMap_iff_subset S₁ S₂ f hF hG] using hFG
    exact (f (upperApproxCFClosed S₁ hF)).gaUpperApprox_subset hGf hyG
  · obtain ⟨G, hG, hyG, _, hGf⟩ := isCFClosed_iff.mp
      (f (upperApproxCFClosed S₁ hF)).isCFClosed (finite_singleton y)
      (singleton_subset_iff.mpr hy)
    exact ⟨G, hG, ⟨hF, hG, hGf⟩, hyG (mem_singleton y)⟩

/-- Left-inverse law $\Theta_{f_\Theta} = \Theta$: recovering the CF-approximable relation from its
induced Scott continuous map yields `Θ`. -/
@[simp] theorem ofScottContinuous_inducedMap (Θ : CFApproximableRel S₁ S₂) :
    ofScottContinuous Θ.scottContinuous_inducedMap = Θ := by
  ext F G; rw [ofScottContinuous_rel, relOfScottMap_iff]
  refine ⟨?_, fun hFG ↦ ?_⟩
  · rintro ⟨hF, hG, hsub⟩
    rw [inducedMap_upperApproxCFClosed, coe_tildeThetaCFClosed] at hsub
    exact (Θ.subset_tildeTheta_iff hF hG).mp hsub
  · have hF := Θ.mem_family_left hFG; have hG := Θ.mem_family_right hFG
    refine ⟨hF, hG, ?_⟩; rw [inducedMap_upperApproxCFClosed, coe_tildeThetaCFClosed]
    exact (Θ.subset_tildeTheta_iff hF hG).mpr hFG

/-- Right-inverse law $f_{\Theta_f} = f$: the Scott continuous map induced by
`ofScottContinuous hf` coincides with `f`. -/
@[simp] theorem inducedMap_ofScottContinuous {f : CFClosed S₁ → CFClosed S₂}
    (hf : ScottContinuous f) :
    (ofScottContinuous hf).inducedMap = f := by
  funext E; apply CFClosed.ext
  change (((ofScottContinuous hf).inducedMap E : CFClosed S₂) : Set U₂) = (f E : Set U₂)
  have hne : (f '' E.approxSet).Nonempty := E.nonempty_approxSet.image f
  have hdir : DirectedOn (· ≤ ·) (f '' E.approxSet) :=
    directedOn_image.mpr (E.directedOn_approxSet.mono fun _ _ h ↦ hf.monotone h)
  have hlub : IsLUB (f '' E.approxSet) (f E) :=
    hf E.nonempty_approxSet E.directedOn_approxSet E.isLUB_approxSet
  rw [coe_inducedMap_apply, CFClosed.coe_eq_biUnion_of_isLUB_of_directedOn hne hdir hlub]
  ext y
  simp only [mem_inducedSetMap_iff, mem_iUnion, exists_prop, mem_image, CFClosed.mem_approxSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨F, hF, hFE, hy⟩; rw [tildeTheta_ofScottContinuous hf hF] at hy
    exact ⟨f (upperApproxCFClosed S₁ hF), ⟨upperApproxCFClosed S₁ hF, ⟨F, hF, hFE, rfl⟩, rfl⟩, hy⟩
  · rintro ⟨_, ⟨_, ⟨F, hF, hFE, rfl⟩, rfl⟩, hy⟩
    refine ⟨F, hF, hFE, ?_⟩; rwa [tildeTheta_ofScottContinuous hf hF]

end ScottBijection
end CFApproximableRel

/-- Canonical equivalence between CF-approximable relations from `S₁` to `S₂` and Scott continuous
maps from `CFClosed S₁` to `CFClosed S₂`. -/
def cfApproximableRelEquivScottContinuous {U₁ : Type u} {U₂ : Type v}
    (S₁ : CFApproxSpace U₁) (S₂ : CFApproxSpace U₂) :
    CFApproximableRel S₁ S₂ ≃ {f : CFClosed S₁ → CFClosed S₂ // ScottContinuous f} where
  toFun Θ := ⟨Θ.inducedMap, Θ.scottContinuous_inducedMap⟩
  invFun f := CFApproximableRel.ofScottContinuous f.2
  left_inv Θ := Θ.ofScottContinuous_inducedMap
  right_inv f := Subtype.ext (CFApproximableRel.inducedMap_ofScottContinuous f.2)
/-- Forward action of `cfApproximableRelEquivScottContinuous`. -/
@[simp] theorem coe_cfApproximableRelEquivScottContinuous_apply {U₁ : Type u} {U₂ : Type v}
    (S₁ : CFApproxSpace U₁) (S₂ : CFApproxSpace U₂) (Θ : CFApproximableRel S₁ S₂) :
    ((cfApproximableRelEquivScottContinuous S₁ S₂ Θ :
      {f : CFClosed S₁ → CFClosed S₂ // ScottContinuous f}) : CFClosed S₁ → CFClosed S₂) =
      Θ.inducedMap := rfl
/-- Inverse action of `cfApproximableRelEquivScottContinuous`. -/
@[simp] theorem cfApproximableRelEquivScottContinuous_symm_apply {U₁ : Type u} {U₂ : Type v}
    (S₁ : CFApproxSpace U₁) (S₂ : CFApproxSpace U₂)
    (f : {f : CFClosed S₁ → CFClosed S₂ // ScottContinuous f}) :
    (cfApproximableRelEquivScottContinuous S₁ S₂).symm f =
      CFApproximableRel.ofScottContinuous f.2 := rfl

/-! ### Identity and Composition of CF-Approximable Relations -/

/-- Underlying binary relation $\mathrm{Id}_S \subseteq \mathcal{F} \times \mathcal{F}$ of the
identity CF-approximable relation on `S`: `F ∈ S.family`, `G ∈ S.family`, and
`G ⊆ gaUpperApprox S.rel F`. -/
def idRel {U : Type u} (S : CFApproxSpace U) (F G : Set U) : Prop :=
  F ∈ S.family ∧ G ∈ S.family ∧ G ⊆ gaUpperApprox S.rel F
/-- Unfolding equation for `idRel`. -/
theorem idRel_def {U : Type u} (S : CFApproxSpace U) (F G : Set U) :
    idRel S F G = (F ∈ S.family ∧ G ∈ S.family ∧ G ⊆ gaUpperApprox S.rel F) := rfl
/-- Characterization of `idRel`. -/
@[simp, grind =] theorem idRel_iff {U : Type u} {S : CFApproxSpace U} {F G : Set U} :
    idRel S F G ↔ F ∈ S.family ∧ G ∈ S.family ∧ G ⊆ gaUpperApprox S.rel F := Iff.rfl

private lemma idRel_eq_relOfScottMap_id {U : Type u} (S : CFApproxSpace U) :
    idRel S = relOfScottMap S S (_root_.id : CFClosed S → CFClosed S) := by
  funext F G
  exact propext ⟨fun ⟨hF, hG, hGF⟩ ↦ ⟨hF, hG, hGF⟩, fun ⟨hF, hG, hGF⟩ ↦ ⟨hF, hG, hGF⟩⟩

/-- For every CF-approximation space `S`, `idRel S` is a CF-approximable relation on `S`. -/
theorem isCFApproximableRel_idRel {U : Type u} (S : CFApproxSpace U) :
    IsCFApproximableRel S S (idRel S) := by
  rw [idRel_eq_relOfScottMap_id]; exact isCFApproximableRel_relOfScottMap ScottContinuous.id

/-- Relational composition $\Upsilon \circ \Theta \subseteq \mathcal{F}_1 \times \mathcal{F}_3$ of
CF-approximable relations `Θ` (from `S₁` to `S₂`) and `Υ` (from `S₂` to `S₃`). -/
def compRel {U₁ : Type u} {U₂ : Type v} {U₃ : Type w}
    {S₁ : CFApproxSpace U₁} {S₂ : CFApproxSpace U₂} {S₃ : CFApproxSpace U₃}
    (Υ : CFApproximableRel S₂ S₃) (Θ : CFApproximableRel S₁ S₂)
    (F₁ : Set U₁) (F₃ : Set U₃) : Prop :=
  ∃ F₂ ∈ S₂.family, Θ.rel F₁ F₂ ∧ Υ.rel F₂ F₃
/-- Unfolding equation for `compRel`. -/
theorem compRel_def {U₁ : Type u} {U₂ : Type v} {U₃ : Type w}
    {S₁ : CFApproxSpace U₁} {S₂ : CFApproxSpace U₂} {S₃ : CFApproxSpace U₃}
    (Υ : CFApproximableRel S₂ S₃) (Θ : CFApproximableRel S₁ S₂)
    (F₁ : Set U₁) (F₃ : Set U₃) :
    compRel Υ Θ F₁ F₃ = (∃ F₂ ∈ S₂.family, Θ.rel F₁ F₂ ∧ Υ.rel F₂ F₃) := rfl
/-- Characterization of `compRel`. -/
@[simp, grind =] theorem compRel_iff {U₁ : Type u} {U₂ : Type v} {U₃ : Type w}
    {S₁ : CFApproxSpace U₁} {S₂ : CFApproxSpace U₂} {S₃ : CFApproxSpace U₃}
    {Υ : CFApproximableRel S₂ S₃} {Θ : CFApproximableRel S₁ S₂}
    {F₁ : Set U₁} {F₃ : Set U₃} :
    compRel Υ Θ F₁ F₃ ↔ ∃ F₂ ∈ S₂.family, Θ.rel F₁ F₂ ∧ Υ.rel F₂ F₃ := Iff.rfl

private lemma compRel_eq_relOfScottMap {U₁ : Type u} {U₂ : Type v} {U₃ : Type w}
    {S₁ : CFApproxSpace U₁} {S₂ : CFApproxSpace U₂} {S₃ : CFApproxSpace U₃}
    (Υ : CFApproximableRel S₂ S₃) (Θ : CFApproximableRel S₁ S₂) :
    compRel Υ Θ = relOfScottMap S₁ S₃ (Υ.inducedMap ∘ Θ.inducedMap) := by
  funext F₁ F₃; refine propext ⟨?_, ?_⟩
  · rintro ⟨F₂, hF₂, h12, h23⟩
    have hF₁ := Θ.mem_family_left h12; have hF₃ := Υ.mem_family_right h23
    refine ⟨hF₁, hF₃, ?_⟩
    change F₃ ⊆ Υ.inducedSetMap (Θ.inducedMap (upperApproxCFClosed S₁ hF₁))
    rw [Θ.inducedMap_upperApproxCFClosed hF₁, CFApproximableRel.coe_tildeThetaCFClosed]
    have hF₂sub : F₂ ⊆ Θ.tildeTheta F₁ := (Θ.subset_tildeTheta_iff hF₁ hF₂).mpr h12
    have hF₃sub : F₃ ⊆ Υ.tildeTheta F₂ := (Υ.subset_tildeTheta_iff hF₂ hF₃).mpr h23
    exact fun z hz ↦ (Υ.mem_inducedSetMap_iff).mpr ⟨F₂, hF₂, hF₂sub, hF₃sub hz⟩
  · rintro ⟨hF₁, hF₃, hsub⟩
    change F₃ ⊆ Υ.inducedSetMap (Θ.inducedMap (upperApproxCFClosed S₁ hF₁)) at hsub
    rw [Θ.inducedMap_upperApproxCFClosed hF₁,
      Υ.inducedSetMap_eq_sUnion_tildeTheta_subset (Θ.tildeThetaCFClosed hF₁)] at hsub
    obtain ⟨_, ⟨F₂, hF₂, hF₂sub, rfl⟩, hF₃sub⟩ := exists_mem_of_finite_subset_sUnion_directedOn
      (Υ.nonempty_tildeTheta_subset (Θ.tildeThetaCFClosed hF₁))
      (Υ.directedOn_tildeTheta_subset (Θ.tildeThetaCFClosed hF₁))
      (S₃.finite_mem hF₃) hsub
    exact ⟨F₂, hF₂, (Θ.subset_tildeTheta_iff hF₁ hF₂).mp hF₂sub,
      (Υ.subset_tildeTheta_iff hF₂ hF₃).mp hF₃sub⟩

/-- The relational composition `compRel Υ Θ` of two CF-approximable relations is a CF-approximable
relation. -/
theorem isCFApproximableRel_compRel {U₁ : Type u} {U₂ : Type v} {U₃ : Type w}
    {S₁ : CFApproxSpace U₁} {S₂ : CFApproxSpace U₂} {S₃ : CFApproxSpace U₃}
    (Υ : CFApproximableRel S₂ S₃) (Θ : CFApproximableRel S₁ S₂) :
    IsCFApproximableRel S₁ S₃ (compRel Υ Θ) := by
  rw [compRel_eq_relOfScottMap]
  exact isCFApproximableRel_relOfScottMap
    (Θ.scottContinuous_inducedMap.comp Υ.scottContinuous_inducedMap)

namespace CFApproximableRel

/-- Identity CF-approximable relation $\mathrm{Id}_S$ on a CF-approximation space `S`. -/
def id {U : Type u} (S : CFApproxSpace U) : CFApproximableRel S S where
  rel := idRel S
  isCFApproximable := by exact isCFApproximableRel_idRel S
/-- Underlying relation of `CFApproximableRel.id S`. -/
@[simp] theorem id_rel {U : Type u} (S : CFApproxSpace U) :
    (CFApproximableRel.id S).rel = idRel S := rfl
/-- `CFApproximableRel.id S` coincides with `ofScottContinuous ScottContinuous.id`. -/
theorem id_eq_ofScottContinuous_id {U : Type u} (S : CFApproxSpace U) :
    CFApproximableRel.id S = ofScottContinuous ScottContinuous.id :=
  CFApproximableRel.ext (idRel_eq_relOfScottMap_id S)
/-- The Scott continuous map induced by `CFApproximableRel.id S` is the identity on `CFClosed S`. -/
@[simp] theorem inducedMap_id {U : Type u} (S : CFApproxSpace U) :
    (CFApproximableRel.id S).inducedMap = _root_.id := by
  rw [id_eq_ofScottContinuous_id, inducedMap_ofScottContinuous]

/-- Composition $\Upsilon \circ \Theta$ of CF-approximable relations `Θ` (from `S₁` to `S₂`) and
`Υ` (from `S₂` to `S₃`). -/
def comp {U₁ : Type u} {U₂ : Type v} {U₃ : Type w}
    {S₁ : CFApproxSpace U₁} {S₂ : CFApproxSpace U₂} {S₃ : CFApproxSpace U₃}
    (Υ : CFApproximableRel S₂ S₃) (Θ : CFApproximableRel S₁ S₂) :
    CFApproximableRel S₁ S₃ where
  rel := compRel Υ Θ
  isCFApproximable := by exact isCFApproximableRel_compRel Υ Θ
/-- Underlying relation of `CFApproximableRel.comp Υ Θ`. -/
@[simp] theorem comp_rel {U₁ : Type u} {U₂ : Type v} {U₃ : Type w}
    {S₁ : CFApproxSpace U₁} {S₂ : CFApproxSpace U₂} {S₃ : CFApproxSpace U₃}
    (Υ : CFApproximableRel S₂ S₃) (Θ : CFApproximableRel S₁ S₂) :
    (CFApproximableRel.comp Υ Θ).rel = compRel Υ Θ := rfl
/-- `CFApproximableRel.comp Υ Θ` coincides with the relation induced by `Υ.inducedMap ∘
Θ.inducedMap`. -/
theorem comp_eq_ofScottContinuous {U₁ : Type u} {U₂ : Type v} {U₃ : Type w}
    {S₁ : CFApproxSpace U₁} {S₂ : CFApproxSpace U₂} {S₃ : CFApproxSpace U₃}
    (Υ : CFApproximableRel S₂ S₃) (Θ : CFApproximableRel S₁ S₂) :
    CFApproximableRel.comp Υ Θ =
      ofScottContinuous (Θ.scottContinuous_inducedMap.comp Υ.scottContinuous_inducedMap) :=
  CFApproximableRel.ext (compRel_eq_relOfScottMap Υ Θ)
/-- Functoriality of `inducedMap` under composition: $f_{\Upsilon \circ \Theta} = f_\Upsilon \circ
f_\Theta$. -/
@[simp] theorem inducedMap_comp {U₁ : Type u} {U₂ : Type v} {U₃ : Type w}
    {S₁ : CFApproxSpace U₁} {S₂ : CFApproxSpace U₂} {S₃ : CFApproxSpace U₃}
    (Υ : CFApproximableRel S₂ S₃) (Θ : CFApproximableRel S₁ S₂) :
    (CFApproximableRel.comp Υ Θ).inducedMap = Υ.inducedMap ∘ Θ.inducedMap := by
  rw [comp_eq_ofScottContinuous, inducedMap_ofScottContinuous]

/-- Right identity law $\Theta \circ \mathrm{Id}_{S_1} = \Theta$. -/
@[simp] theorem comp_id {U₁ : Type u} {U₂ : Type v}
    {S₁ : CFApproxSpace U₁} {S₂ : CFApproxSpace U₂} (Θ : CFApproximableRel S₁ S₂) :
    CFApproximableRel.comp Θ (CFApproximableRel.id S₁) = Θ := by
  ext F G; simp only [comp_rel, compRel_iff, id_rel, idRel_iff]
  refine ⟨fun ⟨_, _, ⟨hF, _, hF'F⟩, hF'G⟩ ↦ Θ.left_mono hF hF'F hF'G, fun hFG ↦ ?_⟩
  have hF := Θ.mem_family_left hFG
  obtain ⟨F', hF', hF'F, hF'G⟩ := (Θ.rel_iff_exists_left hF).mp hFG
  exact ⟨F', hF', ⟨hF, hF', hF'F⟩, hF'G⟩

/-- Left identity law $\mathrm{Id}_{S_2} \circ \Theta = \Theta$. -/
@[simp] theorem id_comp {U₁ : Type u} {U₂ : Type v}
    {S₁ : CFApproxSpace U₁} {S₂ : CFApproxSpace U₂} (Θ : CFApproximableRel S₁ S₂) :
    CFApproximableRel.comp (CFApproximableRel.id S₂) Θ = Θ := by
  ext F G; simp only [comp_rel, compRel_iff, id_rel, idRel_iff]
  refine ⟨fun ⟨_, _, hFG', _, hG, hGG'⟩ ↦ Θ.right_mono hG hFG' hGG', fun hFG ↦ ?_⟩
  have hG := Θ.mem_family_right hFG
  obtain ⟨G', hG', hFG', hGG'⟩ := (Θ.rel_iff_exists_right hG).mp hFG
  exact ⟨G', hG', hFG', hG', hG, hGG'⟩

/-- Associativity of relational composition of CF-approximable relations. -/
theorem comp_assoc {U₁ : Type u} {U₂ : Type v} {U₃ : Type w} {U₄ : Type w'}
    {S₁ : CFApproxSpace U₁} {S₂ : CFApproxSpace U₂}
    {S₃ : CFApproxSpace U₃} {S₄ : CFApproxSpace U₄}
    (Ω : CFApproximableRel S₃ S₄) (Υ : CFApproximableRel S₂ S₃) (Θ : CFApproximableRel S₁ S₂) :
    CFApproximableRel.comp Ω (CFApproximableRel.comp Υ Θ) =
      CFApproximableRel.comp (CFApproximableRel.comp Ω Υ) Θ := by
  ext F₁ F₄; simp only [comp_rel, compRel_iff]
  exact ⟨fun ⟨F₃, hF₃, ⟨F₂, hF₂, h12, h23⟩, h34⟩ ↦ ⟨F₂, hF₂, h12, F₃, hF₃, h23, h34⟩,
    fun ⟨F₂, hF₂, h12, F₃, hF₃, h23, h34⟩ ↦ ⟨F₃, hF₃, ⟨F₂, hF₂, h12, h23⟩, h34⟩⟩

end CFApproximableRel

/-! ### Categories `CFGA` and `CDOM` -/

/-- Bundled object of the category `CFGA` of CF-approximation spaces and CF-approximable
relations. -/
structure CFGA : Type (u + 1) where
  /-- The underlying universe `U`. -/
  carrier : Type u
  /-- The CF-approximation space structure on `carrier`. -/
  space : CFApproxSpace carrier
/-- Large category structure on `CFGA.{u}` with CF-approximable relations as morphisms. -/
instance instLargeCategoryCFGA : LargeCategory CFGA.{u} where
  Hom X Y := CFApproximableRel X.space Y.space
  id X := CFApproximableRel.id X.space
  comp f g := CFApproximableRel.comp g f
  id_comp f := CFApproximableRel.comp_id f
  comp_id f := CFApproximableRel.id_comp f
  assoc f g h := CFApproximableRel.comp_assoc h g f
/-- Identity morphism in `CFGA` is `CFApproximableRel.id`. -/
theorem CFGA.id_eq (X : CFGA.{u}) :
    (𝟙 X : CFApproximableRel X.space X.space) = CFApproximableRel.id X.space := rfl
/-- Composition `f ≫ g` in `CFGA` is relational composition `CFApproximableRel.comp g f`. -/
theorem CFGA.comp_eq {X Y Z : CFGA.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g : CFApproximableRel X.space Z.space) = CFApproximableRel.comp g f := rfl

/-- Bundled *Scott continuous morphism* between preorders `P` and `Q`. -/
@[ext]
structure ScottContinuousHom (P : Type u) (Q : Type v) [Preorder P] [Preorder Q] where
  /-- The underlying function `P → Q`. -/
  toFun : P → Q
  /-- Proof that `toFun` is Scott continuous. -/
  scottContinuous_toFun : ScottContinuous toFun

namespace ScottContinuousHom
section Preorder
variable {P : Type u} {Q : Type v} {R : Type w} [Preorder P] [Preorder Q] [Preorder R]

/-- `FunLike` instance coercing `ScottContinuousHom P Q` to functions `P → Q`. -/
instance instFunLike : FunLike (ScottContinuousHom P Q) P Q where
  coe := ScottContinuousHom.toFun
  coe_injective _ _ h := by exact ScottContinuousHom.ext h
/-- `OrderHomClass` instance witnessing monotonicity of `ScottContinuousHom P Q`. -/
instance instOrderHomClass : OrderHomClass (ScottContinuousHom P Q) P Q where
  map_rel f _ _ h := by exact f.scottContinuous_toFun.monotone h

/-- Coercion of a constructed `ScottContinuousHom`. -/
@[simp] theorem coe_mk (f : P → Q) (hf : ScottContinuous f) :
    ((⟨f, hf⟩ : ScottContinuousHom P Q) : P → Q) = f := rfl
/-- Every `ScottContinuousHom` is Scott continuous. -/
theorem scottContinuous (f : ScottContinuousHom P Q) : ScottContinuous f := f.scottContinuous_toFun
/-- Every `ScottContinuousHom` is monotone. -/
theorem monotone (f : ScottContinuousHom P Q) : Monotone f := f.scottContinuous_toFun.monotone

/-- Composition of bundled Scott continuous morphisms. -/
def comp (g : ScottContinuousHom Q R) (f : ScottContinuousHom P Q) : ScottContinuousHom P R where
  toFun := g ∘ f
  scottContinuous_toFun := by exact f.scottContinuous_toFun.comp g.scottContinuous_toFun
/-- Coercion of `ScottContinuousHom.comp g f`. -/
theorem coe_comp (g : ScottContinuousHom Q R) (f : ScottContinuousHom P Q) :
    ((ScottContinuousHom.comp g f : ScottContinuousHom P R) : P → R) = g ∘ f := rfl
/-- Pointwise evaluation of `ScottContinuousHom.comp g f`. -/
@[simp] theorem comp_apply (g : ScottContinuousHom Q R) (f : ScottContinuousHom P Q) (x : P) :
    ScottContinuousHom.comp g f x = g (f x) := rfl
end Preorder

/-- Identity `ScottContinuousHom` on a preorder `P`. -/
def id (P : Type u) [Preorder P] : ScottContinuousHom P P where
  toFun := _root_.id
  scottContinuous_toFun := by exact ScottContinuous.id
/-- Coercion of `ScottContinuousHom.id P`. -/
theorem coe_id (P : Type u) [Preorder P] :
    ((ScottContinuousHom.id P : ScottContinuousHom P P) : P → P) = _root_.id := rfl
/-- Pointwise evaluation of `ScottContinuousHom.id P`. -/
@[simp] theorem id_apply {P : Type u} [Preorder P] (x : P) : ScottContinuousHom.id P x = x := rfl
end ScottContinuousHom

/-- Every order isomorphism `e : P ≃o Q` between preorders is Scott continuous. -/
theorem scottContinuous_orderIso {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    (e : P ≃o Q) : ScottContinuous e := fun _ _ _ _ hlub ↦ e.isLUB_image'.mpr hlub
/-- Convert an `OrderIso` `e : P ≃o Q` into a bundled `ScottContinuousHom P Q`. -/
def ScottContinuousHom.ofOrderIso {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    (e : P ≃o Q) : ScottContinuousHom P Q where
  toFun := e
  scottContinuous_toFun := by exact scottContinuous_orderIso e
/-- Pointwise evaluation of `ScottContinuousHom.ofOrderIso`. -/
@[simp] theorem ScottContinuousHom.ofOrderIso_apply {P : Type u} {Q : Type v}
    [Preorder P] [Preorder Q] (e : P ≃o Q) (x : P) : ScottContinuousHom.ofOrderIso e x = e x := rfl

/-- Bundled object of the category `CDOM` of continuous domains and Scott continuous maps. -/
structure CDOM : Type (u + 1) where
  /-- The underlying carrier type of the continuous domain. -/
  carrier : Type u
  /-- The partial order structure on `carrier`. -/
  [instPartialOrder : PartialOrder carrier]
  /-- Directed completeness of `carrier`. -/
  [instIsDirectedComplete : Order.IsDirectedComplete carrier]
  /-- Continuity of the poset `carrier`. -/
  [instIsContinuousPreorder : Order.IsContinuousPreorder carrier]

/-- `PartialOrder` instance on the carrier of a `CDOM` object. -/
instance CDOM.partialOrder (X : CDOM.{u}) : PartialOrder X.carrier := X.instPartialOrder
/-- `IsDirectedComplete` instance on the carrier of a `CDOM` object. -/
instance CDOM.isDirectedComplete (X : CDOM.{u}) : Order.IsDirectedComplete X.carrier :=
  X.instIsDirectedComplete
/-- `IsContinuousPreorder` instance on the carrier of a `CDOM` object. -/
instance CDOM.isContinuousPreorder (X : CDOM.{u}) : Order.IsContinuousPreorder X.carrier :=
  X.instIsContinuousPreorder

/-- Every object of `CDOM` satisfies `IsContinuousDomain`. -/
theorem CDOM.isContinuousDomain (X : CDOM.{u}) : IsContinuousDomain X.carrier :=
  isContinuousDomain_iff.mpr ⟨X.instIsDirectedComplete, X.instIsContinuousPreorder⟩
/-- Construct an object of `CDOM` from an unbundled `IsContinuousDomain` witness. -/
def CDOM.ofIsContinuousDomain (L : Type u) [PartialOrder L] (h : IsContinuousDomain L) :
    CDOM.{u} := let ⟨_, _⟩ := isContinuousDomain_iff.mp h; ⟨L⟩
/-- Large category structure on `CDOM.{u}` with Scott continuous maps as morphisms. -/
instance instLargeCategoryCDOM : LargeCategory CDOM.{u} where
  Hom X Y := ScottContinuousHom X.carrier Y.carrier
  id X := ScottContinuousHom.id X.carrier
  comp f g := ScottContinuousHom.comp g f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
/-- `FunLike` structure on morphisms in `CDOM`. -/
instance instFunLikeCDOMHom {X Y : CDOM.{u}} : FunLike (X ⟶ Y) X.carrier Y.carrier :=
  inferInstanceAs (FunLike (ScottContinuousHom X.carrier Y.carrier) X.carrier Y.carrier)
/-- Extensionality for morphisms in `CDOM`. -/
@[ext] theorem CDOM.hom_ext {X Y : CDOM.{u}} {f g : X ⟶ Y}
    (h : ∀ x : X.carrier, f x = g x) : f = g := ScottContinuousHom.ext (funext h)
/-- Pointwise evaluation of the identity morphism in `CDOM`. -/
@[simp] theorem CDOM.id_apply (X : CDOM.{u}) (x : X.carrier) : (𝟙 X : X ⟶ X) x = x := rfl
/-- Pointwise evaluation of composition in `CDOM`. -/
@[simp] theorem CDOM.comp_apply {X Y Z : CDOM.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.carrier) :
    (f ≫ g) x = g (f x) := rfl

/-- Every order isomorphism `e : X.carrier ≃o Y.carrier` between continuous domains induces an
isomorphism `X ≅ Y` in `CDOM`. -/
def CDOM.isoOfOrderIso {X Y : CDOM.{u}} (e : X.carrier ≃o Y.carrier) : X ≅ Y where
  hom := ScottContinuousHom.ofOrderIso e
  inv := ScottContinuousHom.ofOrderIso e.symm
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y
/-- Forward morphism of `CDOM.isoOfOrderIso e` evaluates as `e`. -/
@[simp] theorem CDOM.isoOfOrderIso_hom_apply {X Y : CDOM.{u}} (e : X.carrier ≃o Y.carrier)
    (x : X.carrier) : (CDOM.isoOfOrderIso e).hom x = e x := rfl
/-- Inverse morphism of `CDOM.isoOfOrderIso e` evaluates as `e.symm`. -/
@[simp] theorem CDOM.isoOfOrderIso_inv_apply {X Y : CDOM.{u}} (e : X.carrier ≃o Y.carrier)
    (y : Y.carrier) : (CDOM.isoOfOrderIso e).inv y = e.symm y := rfl

/-! ### Full, Faithful, Essentially Surjective Criterion and Equivalence `CFGA ≌ CDOM` -/

/-- A full, faithful, and essentially surjective functor `Φ : C ⥤ D` is an equivalence of
categories. -/
theorem isEquivalence_of_full_faithful_essSurj
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (Φ : C ⥤ D) [Φ.Full] [Φ.Faithful] [Φ.EssSurj] : Φ.IsEquivalence :=
  { faithful := inferInstance, full := inferInstance, essSurj := inferInstance }
/-- If a functor `Φ : C ⥤ D` is full, faithful (stated in contrapositive form `f ≠ g → Φ.map f ≠
Φ.map g`), and essentially surjective, then `C` and `D` are categorically equivalent. -/
theorem nonempty_equivalence_of_full_faithful_essSurj
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (Φ : C ⥤ D)
    (hfull : ∀ ⦃A B : C⦄ (g : Φ.obj A ⟶ Φ.obj B), ∃ f : A ⟶ B, Φ.map f = g)
    (hfaith : ∀ ⦃A B : C⦄ {f g : A ⟶ B}, f ≠ g → Φ.map f ≠ Φ.map g)
    (hess : ∀ B : D, ∃ A : C, Nonempty (Φ.obj A ≅ B)) : Nonempty (C ≌ D) := by
  let _ : Φ.Full := ⟨fun g ↦ hfull g⟩
  let _ : Φ.Faithful := ⟨fun hfg ↦ Classical.byContradiction fun hne ↦ hfaith hne hfg⟩
  let _ : Φ.EssSurj := ⟨hess⟩
  let _ : Φ.IsEquivalence := isEquivalence_of_full_faithful_essSurj Φ
  exact ⟨Φ.asEquivalence⟩

/-- The representation functor $\Psi : \mathbf{CF\text{-}GA} \to \mathbf{CDOM}$ sending each
CF-approximation space `X` to `(CFClosed X.space, ⊆)` and each CF-approximable relation `Θ` to its
induced Scott continuous map `Θ.inducedMap`. -/
def cfClosedFunctor : CFGA.{u} ⥤ CDOM.{u} where
  obj X := ⟨CFClosed X.space⟩
  map Θ := ⟨Θ.inducedMap, by exact Θ.scottContinuous_inducedMap⟩
  map_id X := ScottContinuousHom.ext (CFApproximableRel.inducedMap_id X.space)
  map_comp Θ Υ := ScottContinuousHom.ext (CFApproximableRel.inducedMap_comp Υ Θ)
/-- Carrier of `cfClosedFunctor.obj X` is `CFClosed X.space`. -/
theorem cfClosedFunctor_obj_carrier (X : CFGA.{u}) :
    (cfClosedFunctor.obj X).carrier = CFClosed X.space := rfl
/-- Action of `cfClosedFunctor.map Θ` on a CF-closed set `E`. -/
@[simp] theorem cfClosedFunctor_map_apply {X Y : CFGA.{u}} (Θ : X ⟶ Y) (E : CFClosed X.space) :
    (cfClosedFunctor.map Θ) E = Θ.inducedMap E := rfl

/-- The functor `cfClosedFunctor : CFGA.{u} ⥤ CDOM.{u}` is faithful. -/
instance instFaithfulCFClosedFunctor : cfClosedFunctor.{u}.Faithful where
  map_injective {X Y} _ _ h :=
    (cfApproximableRelEquivScottContinuous X.space Y.space).injective
      (Subtype.ext (congrArg ScottContinuousHom.toFun h))
/-- The functor `cfClosedFunctor : CFGA.{u} ⥤ CDOM.{u}` is full. -/
instance instFullCFClosedFunctor : cfClosedFunctor.{u}.Full where
  map_surjective g :=
    ⟨CFApproximableRel.ofScottContinuous g.scottContinuous_toFun,
      ScottContinuousHom.ext (CFApproximableRel.inducedMap_ofScottContinuous
        g.scottContinuous_toFun)⟩
/-- The functor `cfClosedFunctor : CFGA.{u} ⥤ CDOM.{u}` is essentially surjective. -/
instance instEssSurjCFClosedFunctor : cfClosedFunctor.{u}.EssSurj where
  mem_essImage Y :=
    ⟨⟨Y.carrier, domainCFApproxSpace Y.carrier⟩,
      ⟨CDOM.isoOfOrderIso (domainOrderIsoCFClosed Y.carrier).symm⟩⟩
/-- The functor `cfClosedFunctor : CFGA.{u} ⥤ CDOM.{u}` is an equivalence of categories. -/
instance instIsEquivalenceCFClosedFunctor : cfClosedFunctor.{u}.IsEquivalence :=
  isEquivalence_of_full_faithful_essSurj cfClosedFunctor.{u}

/-- Explicit categorical equivalence $\mathbf{CF\text{-}GA} \simeq \mathbf{CDOM}$ between the
category of CF-approximation spaces with CF-approximable relations and the category of continuous
domains with Scott continuous maps. -/
noncomputable def cfgaEquivalenceCDOM : CFGA.{u} ≌ CDOM.{u} := cfClosedFunctor.{u}.asEquivalence
/-- Forward functor of `cfgaEquivalenceCDOM` is `cfClosedFunctor`. -/
@[simp] theorem cfgaEquivalenceCDOM_functor :
    cfgaEquivalenceCDOM.{u}.functor = cfClosedFunctor.{u} := rfl
/-- The categories `CFGA` and `CDOM` are equivalent. -/
theorem nonempty_cfgaEquivalenceCDOM : Nonempty (CFGA.{u} ≌ CDOM.{u}) :=
  nonempty_equivalence_of_full_faithful_essSurj cfClosedFunctor.{u}
    (fun _ _ g ↦ cfClosedFunctor.map_surjective g)
    (fun _ _ _ _ hne hmap ↦ hne (cfClosedFunctor.map_injective hmap))
    (fun B ↦ Functor.EssSurj.mem_essImage cfClosedFunctor.{u} B)

/-! ### Benchmark Object and Non-Identity Endomorphism Witness in `CFGA` -/

/-- The benchmark CF-approximation space `example35CFApproxSpace` on `ℕ` packaged as an object of
`CFGA.{0}`. -/
def example35CFGA : CFGA.{0} := ⟨ℕ, example35CFApproxSpace⟩
/-- The continuous domain `(cfClosedFunctor.obj example35CFGA).carrier` is nontrivial. -/
instance instNontrivialCarrierCFClosedFunctorExample35 :
    Nontrivial (cfClosedFunctor.obj example35CFGA).carrier := instNontrivialCFClosedExample35

private lemma isCFClosed_empty_example35 : IsCFClosed example35CFApproxSpace ∅ := by
  rw [← mem_cfClosedSets_iff, cfClosedSets_example35CFApproxSpace]; exact Or.inl (mem_insert _ _)
private lemma isCFClosed_singleton_one_example35 : IsCFClosed example35CFApproxSpace {1} := by
  rw [← mem_cfClosedSets_iff, cfClosedSets_example35CFApproxSpace]
  exact Or.inl (mem_insert_of_mem _ (mem_singleton _))

/-- Constant-empty CF-approximable endomorphism on `example35CFGA`, induced by the constant Scott
continuous map sending every CF-closed set of `example35CFApproxSpace` to `∅`. -/
def example35EmptyEnd : example35CFGA ⟶ example35CFGA :=
  let emptyCF : CFClosed example35CFApproxSpace := ⟨∅, by exact isCFClosed_empty_example35⟩
  CFApproximableRel.ofScottContinuous (f := Function.const _ emptyCF)
    (by exact ScottContinuous.const emptyCF)
/-- `example35EmptyEnd` is strictly distinct from the identity morphism `𝟙 example35CFGA`. -/
theorem example35EmptyEnd_ne_id : example35EmptyEnd ≠ 𝟙 example35CFGA := by
  intro h
  let emptyCF : CFClosed example35CFApproxSpace := ⟨∅, isCFClosed_empty_example35⟩
  let oneSet : CFClosed example35CFApproxSpace := ⟨{1}, isCFClosed_singleton_one_example35⟩
  have heval : CFApproximableRel.inducedMap example35EmptyEnd oneSet =
      CFApproximableRel.inducedMap (𝟙 example35CFGA) oneSet :=
    congrFun (congrArg CFApproximableRel.inducedMap h) oneSet
  change (CFApproximableRel.ofScottContinuous (f := Function.const _ emptyCF)
      (ScottContinuous.const emptyCF)).inducedMap oneSet =
      (CFApproximableRel.id example35CFApproxSpace).inducedMap oneSet at heval
  rw [CFApproximableRel.inducedMap_ofScottContinuous, CFApproximableRel.inducedMap_id] at heval
  have hset : (∅ : Set ℕ) = {1} := congrArg SetLike.coe heval
  have hmem : (1 : ℕ) ∈ (∅ : Set ℕ) := hset.symm ▸ mem_singleton 1
  exact hmem
/-- The endomorphism hom-type `example35CFGA ⟶ example35CFGA` in `CFGA.{0}` is nontrivial. -/
instance instNontrivialEndExample35CFGA : Nontrivial (example35CFGA ⟶ example35CFGA) :=
  ⟨example35EmptyEnd, 𝟙 example35CFGA, example35EmptyEnd_ne_id⟩

/-! ### Categorical Equivalence `TopCFGA ≌ ADOM` for Algebraic Domains -/

/-- Bundled object of the category `TopCFGA` of topological CF-approximation spaces and
CF-approximable relations. -/
structure TopCFGA : Type (u + 1) where
  /-- The underlying universe `U`. -/
  carrier : Type u
  /-- The topological CF-approximation space structure on `carrier`. -/
  space : TopCFApproxSpace carrier

/-- Large category structure on `TopCFGA.{u}` with CF-approximable relations as morphisms. -/
instance instLargeCategoryTopCFGA : LargeCategory TopCFGA.{u} where
  Hom X Y := CFApproximableRel X.space.toCFApproxSpace Y.space.toCFApproxSpace
  id X := CFApproximableRel.id X.space.toCFApproxSpace
  comp f g := CFApproximableRel.comp g f
  id_comp f := CFApproximableRel.comp_id f
  comp_id f := CFApproximableRel.id_comp f
  assoc f g h := CFApproximableRel.comp_assoc h g f

/-- Bundled object of the category `ADOM` of algebraic domains and Scott continuous maps. -/
structure ADOM : Type (u + 1) where
  /-- The underlying carrier type of the algebraic domain. -/
  carrier : Type u
  /-- The partial order structure on `carrier`. -/
  [instPartialOrder : PartialOrder carrier]
  /-- Directed completeness of `carrier`. -/
  [instIsDirectedComplete : Order.IsDirectedComplete carrier]
  /-- Algebraicity of the poset `carrier`. -/
  [instIsAlgebraicPreorder : Order.IsAlgebraicPreorder carrier]

/-- `PartialOrder` instance on the carrier of an `ADOM` object. -/
instance ADOM.partialOrder (X : ADOM.{u}) : PartialOrder X.carrier := X.instPartialOrder
/-- `IsDirectedComplete` instance on the carrier of an `ADOM` object. -/
instance ADOM.isDirectedComplete (X : ADOM.{u}) : Order.IsDirectedComplete X.carrier :=
  X.instIsDirectedComplete
/-- `IsAlgebraicPreorder` instance on the carrier of an `ADOM` object. -/
instance ADOM.isAlgebraicPreorder (X : ADOM.{u}) : Order.IsAlgebraicPreorder X.carrier :=
  X.instIsAlgebraicPreorder

/-- Large category structure on `ADOM.{u}` with Scott continuous maps as morphisms. -/
instance instLargeCategoryADOM : LargeCategory ADOM.{u} where
  Hom X Y := ScottContinuousHom X.carrier Y.carrier
  id X := ScottContinuousHom.id X.carrier
  comp f g := ScottContinuousHom.comp g f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Every order isomorphism `e : X.carrier ≃o Y.carrier` between algebraic domains induces an
isomorphism `X ≅ Y` in `ADOM`. -/
def ADOM.isoOfOrderIso {X Y : ADOM.{u}} (e : X.carrier ≃o Y.carrier) : X ≅ Y where
  hom := ScottContinuousHom.ofOrderIso e
  inv := ScottContinuousHom.ofOrderIso e.symm
  hom_inv_id := ScottContinuousHom.ext (funext e.symm_apply_apply)
  inv_hom_id := ScottContinuousHom.ext (funext e.apply_symm_apply)

/-- Representation functor sending each topological CF-approximation space `X` to the algebraic
domain `(CFClosed X.space.toCFApproxSpace, ⊆)` and each CF-approximable relation `Θ` to
`Θ.inducedMap`. -/
def topCFClosedFunctor : TopCFGA.{u} ⥤ ADOM.{u} where
  obj X := ⟨CFClosed X.space.toCFApproxSpace⟩
  map Θ := ⟨Θ.inducedMap, by exact Θ.scottContinuous_inducedMap⟩
  map_id X := ScottContinuousHom.ext (CFApproximableRel.inducedMap_id X.space.toCFApproxSpace)
  map_comp Θ Υ := ScottContinuousHom.ext (CFApproximableRel.inducedMap_comp Υ Θ)

/-- The functor `topCFClosedFunctor : TopCFGA.{u} ⥤ ADOM.{u}` is faithful. -/
instance instFaithfulTopCFClosedFunctor : topCFClosedFunctor.{u}.Faithful where
  map_injective {X Y} _ _ h :=
    (cfApproximableRelEquivScottContinuous X.space.toCFApproxSpace
      Y.space.toCFApproxSpace).injective (Subtype.ext (congrArg ScottContinuousHom.toFun h))
/-- The functor `topCFClosedFunctor : TopCFGA.{u} ⥤ ADOM.{u}` is full. -/
instance instFullTopCFClosedFunctor : topCFClosedFunctor.{u}.Full where
  map_surjective g :=
    ⟨CFApproximableRel.ofScottContinuous g.scottContinuous_toFun,
      ScottContinuousHom.ext
        (CFApproximableRel.inducedMap_ofScottContinuous g.scottContinuous_toFun)⟩
/-- The functor `topCFClosedFunctor : TopCFGA.{u} ⥤ ADOM.{u}` is essentially surjective. -/
instance instEssSurjTopCFClosedFunctor : topCFClosedFunctor.{u}.EssSurj where
  mem_essImage Y :=
    ⟨⟨↥(compactElements Y.carrier), compactTopCFApproxSpace Y.carrier⟩,
      ⟨ADOM.isoOfOrderIso (algebraicDomainOrderIsoTopCFClosed Y.carrier).symm⟩⟩
/-- The functor `topCFClosedFunctor : TopCFGA.{u} ⥤ ADOM.{u}` is an equivalence of categories. -/
instance instIsEquivalenceTopCFClosedFunctor : topCFClosedFunctor.{u}.IsEquivalence :=
  isEquivalence_of_full_faithful_essSurj topCFClosedFunctor.{u}

/-- Explicit categorical equivalence `TopCFGA.{u} ≌ ADOM.{u}` between topological CF-approximation
spaces with CF-approximable relations and algebraic domains with Scott continuous maps. -/
noncomputable def topCFGAEquivalenceADOM : TopCFGA.{u} ≌ ADOM.{u} :=
  topCFClosedFunctor.{u}.asEquivalence
/-- The categories `TopCFGA` and `ADOM` are equivalent. -/
theorem nonempty_topCFGAEquivalenceADOM : Nonempty (TopCFGA.{u} ≌ ADOM.{u}) :=
  ⟨topCFGAEquivalenceADOM.{u}⟩

end Papers.arxiv_2211_17099
