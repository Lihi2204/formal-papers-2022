module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pasha Zusmanovich, "On the utility of
   Robinson-Amitsur ultrafilters. III", arXiv:2211.06633 (v1), https://arxiv.org/abs/2211.06633,
   DOI: https://doi.org/10.1007/s10998-021-00445-3. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.UniversalAlgebra.EquationalBasis
public import Papers.arxiv_2211_06633.Indecomposable
public import Papers.arxiv_2211_06633.KappaCompleteFilter

/-!
# Embeddings into Ultraproducts over Kappa-Complete Ultrafilters

This module formalizes Section  (*Embedding into an ultraproduct*) and Section
 (*Remark*) of Pasha Zusmanovich's *On the utility of Robinson--Amitsur
ultrafilters. III* (`arXiv:2211.06633v1`), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_06633.reducedProduct_ker_eq_bot`,
  `Papers.arxiv_2211_06633.reducedProduct_ker_comap_eq_bot`,
  `Papers.arxiv_2211_06633.reducedProductFactorization`,
  `Papers.arxiv_2211_06633.reducedProductFactorization_def`,
  `Papers.arxiv_2211_06633.reducedProductFactorization_apply`,
  `Papers.arxiv_2211_06633.reducedProductFactorization_toHom`,
  `Papers.arxiv_2211_06633.ultraproductFactorization`,
  `Papers.arxiv_2211_06633.ultraproductFactorization_def`,
  `Papers.arxiv_2211_06633.ultraproductFactorization_apply`,
  `Papers.arxiv_2211_06633.ultraproductFactorization_toHom`: factoring an embedding
  `f : A ↪[L] ∀ i, B i` through a reduced product or ultraproduct whenever every filter member
  belongs to `factoringSets f` (over an arbitrary first-order language `L`).
- `Papers.arxiv_2211_06633.factoringSets_inter_hom_eq`,
  `Papers.arxiv_2211_06633.inter_mem_factoringSets`,
  `Papers.arxiv_2211_06633.factoringFilter`,
  `Papers.arxiv_2211_06633.factoringFilter_def`,
  `Papers.arxiv_2211_06633.mem_factoringFilter_iff`,
  `Papers.arxiv_2211_06633.factoringUltrafilter`,
  `Papers.arxiv_2211_06633.factoringUltrafilter_def`,
  `Papers.arxiv_2211_06633.coe_factoringUltrafilter`,
  `Papers.arxiv_2211_06633.mem_factoringUltrafilter_iff`,
  `Papers.arxiv_2211_06633.sInter_mem_factoringUltrafilter_of_lift_lt`,
  `Papers.arxiv_2211_06633.cardinalInterFilter_factoringUltrafilter`,
  `Papers.arxiv_2211_06633.exists_kappaCompleteUltrafilter_embedding`,
  `Papers.arxiv_2211_06633.exists_kappaCompleteUltrafilter_embedding_lift`: the main embedding
  theorem (Theorem ) and its cross-universe `(w, w')` form.
- `Papers.arxiv_2211_06633.isKappaSubdirectlyIrreducible_of_forall_ultraproduct`: the reverse
  direction `(ii) => (i)` (`main.tex:300–302`), deducing `κ`-subdirect irreducibility of `A` from
  factorization through ultraproducts over `κ`-complete ultrafilters for `#ι < κ`.
- `Papers.arxiv_2211_06633.union_mem_factoringSets_elim`,
  `Papers.arxiv_2211_06633.finitelyIrredUltrafilter`,
  `Papers.arxiv_2211_06633.finitelyIrredUltrafilter_def`,
  `Papers.arxiv_2211_06633.mem_finitelyIrredUltrafilter_subset`,
  `Papers.arxiv_2211_06633.exists_ultrafilter_embedding_of_isFinitelySubdirectlyIrreducible`,
  `Papers.arxiv_2211_06633.isFinitelySubdirectlyIrreducible_iff_forall_ultraproduct`: the
  classical $\kappa = \omega$ embedding theorem and equivalence (`main.tex:304–306`).
- `Papers.arxiv_2211_06633.equationalCongruence_singleton_eq_of_finEquationalTheory_eq`,
  `Papers.arxiv_2211_06633.exists_separatingVal_of_no_nontrivial_identity`,
  `Papers.arxiv_2211_06633.separatingValOfNoNontrivialIdentity`,
  `Papers.arxiv_2211_06633.separatingValOfNoNontrivialIdentity_def`,
  `Papers.arxiv_2211_06633.separatingValOfNoNontrivialIdentity_ne`,
  `Papers.arxiv_2211_06633.powerEmbeddingOfNoNontrivialIdentity`,
  `Papers.arxiv_2211_06633.powerEmbeddingOfNoNontrivialIdentity_def`,
  `Papers.arxiv_2211_06633.embed_power_of_no_nontrivial_identity`,
  `Papers.arxiv_2211_06633.finEquationalTheory_eq_of_freeAlgebra_embed_ultrapower`,
  `Papers.arxiv_2211_06633.finEquationalTheory_eq_iff_freeAlgebra_embed_ultrapower`,
  `Papers.arxiv_2211_06633.finEquationalTheory_eq_iff_freeAlgebra_nonempty_embed_ultrapower`,
  `Papers.arxiv_2211_06633.finEquationalTheory_eq_iff_freeAlgebra_nat_embed_ultrapower`,
  `Papers.arxiv_2211_06633.finEquationalTheory_eq_iff_freeAlgebra_fin_embed_ultrapower`: the
  Universal Algebraic Geometry characterization of Section  (`main.tex:404–412`).

## Source correspondence

- Paper: P. Zusmanovich, *On the utility of Robinson--Amitsur ultrafilters. III*,
  `arXiv:2211.06633v1` (`main.tex`).
-  (`lines 289–302, 313–397`): `factoringSets_inter_hom_eq`,
  `factoringFilter`, `factoringUltrafilter`, `cardinalInterFilter_factoringUltrafilter`,
  `reducedProduct_ker_eq_bot`, `reducedProductFactorization`, `ultraproductFactorization`,
  `exists_kappaCompleteUltrafilter_embedding`, `exists_kappaCompleteUltrafilter_embedding_lift`,
  and `isKappaSubdirectlyIrreducible_of_forall_ultraproduct`.
-  (`lines 304–306`): `finitelyIrredUltrafilter`,
  `exists_ultrafilter_embedding_of_isFinitelySubdirectlyIrreducible`, and
  `isFinitelySubdirectlyIrreducible_iff_forall_ultraproduct`.
-  (`lines 402–412`): `embed_power_of_no_nontrivial_identity`,
  `finEquationalTheory_eq_iff_freeAlgebra_embed_ultrapower`,
  `finEquationalTheory_eq_iff_freeAlgebra_nonempty_embed_ultrapower`,
  `finEquationalTheory_eq_iff_freeAlgebra_nat_embed_ultrapower`, and
  `finEquationalTheory_eq_iff_freeAlgebra_fin_embed_ultrapower`.

## Formalization notes

- In  (`main.tex` lines 99–100, 170–172, 392–395, `arXiv:2211.06633v1`), algebraic
  systems are stated to have an arbitrary signature (allowing relation symbols), whereas the proofs
  of the Lemma and Theorem equate embeddings with injective homomorphisms (`Ker(...) = Δ(A)`),
  omitting relation reflection. Over an arbitrary first-order language `L`, our formalization
  handles relation reflection explicitly on projections, reduced products, and ultraproducts; see
  `README.md` (`## Formalization Notes`) and `Witnesses.lean` for compiling relational
  counterexamples.
-/

@[expose] public section

universe u v w w' wA wB

namespace Papers.arxiv_2211_06633

open FirstOrder FirstOrder.Language Filter Cardinal CategoryTheory

/-! ### Reduced-Product and Ultraproduct Factorization -/

section Factorization

/-- If every set in a filter `F : Filter I` belongs to `factoringSets f`, then composing
`f : A ↪[L] ∀ i, B i` with `ReducedProduct.mk L B F` has trivial kernel congruence `⊥`. -/
theorem reducedProduct_ker_eq_bot {L : Language.{u, v}} {A : Type wA} {I : Type w}
    {B : I → Type wB} [L.Structure A] [∀ i, L.Structure (B i)]
    (F : Filter I) (f : A ↪[L] ∀ i, B i)
    (hF : ∀ J ∈ F, J ∈ factoringSets f) :
    Congruence.ker ((ReducedProduct.mk L B F).comp f.toHom) = ⊥ := by
  ext a₁ a₂
  rw [Congruence.ker_rel, Congruence.bot_rel, Hom.comp_apply, Hom.comp_apply,
    Embedding.coe_toHom, ReducedProduct.mk_eq_mk_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Eventually.of_forall fun _ ↦ rfl⟩
  have hmem : {i : I | f a₁ i = f a₂ i} ∈ F := h
  exact (mem_factoringSets_iff_coords.mp (hF _ hmem)).1 a₁ a₂ fun _ hj ↦ hj

/-- Pullback form of `reducedProduct_ker_eq_bot` (`θ ∩ (A × A) = Δ(A)`): pulling back the kernel
congruence of `ReducedProduct.mk L B F` along `f.toHom` gives `⊥`. -/
theorem reducedProduct_ker_comap_eq_bot {L : Language.{u, v}} {A : Type wA} {I : Type w}
    {B : I → Type wB} [L.Structure A] [∀ i, L.Structure (B i)]
    (F : Filter I) (f : A ↪[L] ∀ i, B i)
    (hF : ∀ J ∈ F, J ∈ factoringSets f) :
    (Congruence.ker (ReducedProduct.mk L B F)).comap f.toHom = ⊥ := by
  have h := reducedProduct_ker_eq_bot F f hF
  ext a₁ a₂
  exact Congruence.ext_iff.mp h a₁ a₂

/-- Factoring an embedding `f : A ↪[L] ∀ i, B i` into a reduced product `F.Product B` over an
arbitrary first-order language `L` whenever every `J ∈ F` belongs to `factoringSets f`. -/
def reducedProductFactorization {L : Language.{u, v}} {A : Type wA} {I : Type w}
    {B : I → Type wB} [L.Structure A] [∀ i, L.Structure (B i)]
    (f : A ↪[L] ∀ i, B i) (F : Filter I) (hF : ∀ J ∈ F, J ∈ factoringSets f) :
    A ↪[L] F.Product B where
  toFun := (ReducedProduct.mk L B F).comp f.toHom
  inj' := (Congruence.ker_eq_bot_iff _).mp (reducedProduct_ker_eq_bot F f hF)
  map_fun' {n} g x := ((ReducedProduct.mk L B F).comp f.toHom).map_fun g x
  map_rel' {n} r x := by
    refine ⟨fun h ↦ ?_, ((ReducedProduct.mk L B F).comp f.toHom).map_rel r x⟩
    change Structure.RelMap r (fun k ↦ (f (x k) : F.Product B)) at h
    rw [ReducedProduct.relMap_cast] at h
    exact (mem_factoringSets_iff_coords.mp (hF _ h)).2 r x fun _ hj ↦ hj

/-- Definitional unfolding of `reducedProductFactorization` as a homomorphism. -/
theorem reducedProductFactorization_def {L : Language.{u, v}} {A : Type wA} {I : Type w}
    {B : I → Type wB} [L.Structure A] [∀ i, L.Structure (B i)]
    (f : A ↪[L] ∀ i, B i) (F : Filter I) (hF : ∀ J ∈ F, J ∈ factoringSets f) :
    ⇑(reducedProductFactorization f F hF) = ⇑((ReducedProduct.mk L B F).comp f.toHom) :=
  rfl

/-- Evaluation of `reducedProductFactorization f F hF` at `a : A`. -/
@[simp, grind =] theorem reducedProductFactorization_apply {L : Language.{u, v}} {A : Type wA}
    {I : Type w} {B : I → Type wB} [L.Structure A] [∀ i, L.Structure (B i)]
    (f : A ↪[L] ∀ i, B i) (F : Filter I) (hF : ∀ J ∈ F, J ∈ factoringSets f) (a : A) :
    reducedProductFactorization f F hF a = (f a : F.Product B) :=
  rfl

/-- The underlying `L`-homomorphism of `reducedProductFactorization f F hF` is
`(ReducedProduct.mk L B F).comp f.toHom`. -/
@[simp] theorem reducedProductFactorization_toHom {L : Language.{u, v}} {A : Type wA}
    {I : Type w} {B : I → Type wB} [L.Structure A] [∀ i, L.Structure (B i)]
    (f : A ↪[L] ∀ i, B i) (F : Filter I) (hF : ∀ J ∈ F, J ∈ factoringSets f) :
    (reducedProductFactorization f F hF).toHom = (ReducedProduct.mk L B F).comp f.toHom :=
  rfl

/-- Factoring an embedding `f : A ↪[L] ∀ i, B i` into an ultraproduct `(U : Filter I).Product B`
over an arbitrary first-order language `L` whenever every `J ∈ U` belongs to `factoringSets f`. -/
def ultraproductFactorization {L : Language.{u, v}} {A : Type wA} {I : Type w}
    {B : I → Type wB} [L.Structure A] [∀ i, L.Structure (B i)]
    (f : A ↪[L] ∀ i, B i) (U : Ultrafilter I) (hU : ∀ J ∈ U, J ∈ factoringSets f) :
    A ↪[L] (U : Filter I).Product B :=
  reducedProductFactorization f (U : Filter I) hU

/-- Definitional unfolding of `ultraproductFactorization`. -/
theorem ultraproductFactorization_def {L : Language.{u, v}} {A : Type wA} {I : Type w}
    {B : I → Type wB} [L.Structure A] [∀ i, L.Structure (B i)]
    (f : A ↪[L] ∀ i, B i) (U : Ultrafilter I) (hU : ∀ J ∈ U, J ∈ factoringSets f) :
    ultraproductFactorization f U hU = reducedProductFactorization f (U : Filter I) hU :=
  rfl

/-- Evaluation of `ultraproductFactorization f U hU` at `a : A`. -/
@[simp, grind =] theorem ultraproductFactorization_apply {L : Language.{u, v}} {A : Type wA}
    {I : Type w} {B : I → Type wB} [L.Structure A] [∀ i, L.Structure (B i)]
    (f : A ↪[L] ∀ i, B i) (U : Ultrafilter I) (hU : ∀ J ∈ U, J ∈ factoringSets f) (a : A) :
    ultraproductFactorization f U hU a = (f a : (U : Filter I).Product B) :=
  rfl

/-- The underlying `L`-homomorphism of `ultraproductFactorization f U hU` is
`(ReducedProduct.mk L B (U : Filter I)).comp f.toHom`. -/
@[simp] theorem ultraproductFactorization_toHom {L : Language.{u, v}} {A : Type wA}
    {I : Type w} {B : I → Type wB} [L.Structure A] [∀ i, L.Structure (B i)]
    (f : A ↪[L] ∀ i, B i) (U : Ultrafilter I) (hU : ∀ J ∈ U, J ∈ factoringSets f) :
    (ultraproductFactorization f U hU).toHom =
      (ReducedProduct.mk L B (U : Filter I)).comp f.toHom :=
  rfl

end Factorization

/-! ### Cardinality-Bounded Ultrafilter Embedding Theorem -/

section KappaCompleteEmbedding

/-- Compatibility of factorizations over `J`, `K`, and `J ∩ K`: if `fJ`, `fK`, and `fJK`
witness `J ∈ factoringSets f`, `K ∈ factoringSets f`, and `J ∩ K ∈ factoringSets f`, then
restricting `fJ` and `fK` to `J ∩ K` agrees with `fJK`. -/
theorem factoringSets_inter_hom_eq {L : Language.{u, v}} {A : Type wA} {I : Type w'}
    {B : I → Type wB} [L.Structure A] [∀ i, L.Structure (B i)]
    (f : A ↪[L] ∀ i, B i) {J K : Set I}
    {fJ : A ↪[L] ∀ j : J, B j.1} (hfJ : fJ.toHom = (projSub L B J).comp f.toHom)
    {fK : A ↪[L] ∀ k : K, B k.1} (hfK : fK.toHom = (projSub L B K).comp f.toHom)
    {fJK : A ↪[L] ∀ p : (J ∩ K : Set I), B p.1}
    (hfJK : fJK.toHom = (projSub L B (J ∩ K)).comp f.toHom) :
    (projSubLe L B Set.inter_subset_left).comp fJ.toHom = fJK.toHom ∧
      (projSubLe L B Set.inter_subset_right).comp fK.toHom = fJK.toHom := by
  rw [hfJ, hfK, hfJK, ← Hom.comp_assoc, ← Hom.comp_assoc, projSubLe_comp_projSub,
    projSubLe_comp_projSub]
  exact ⟨rfl, rfl⟩

/-- For a finitely subdirectly irreducible structure `A` and an indecomposable embedding
`f : A ↪[L] ∀ i, B i`, `factoringSets f` is closed under binary intersections (via the four-piece
partition `(J ∪ K)ᶜ`, `J \ K`, `K \ J`, `J ∩ K`). -/
theorem inter_mem_factoringSets {L : Language.{u, v}} {A : Type wA} {I : Type w'}
    {B : I → Type wB} [L.Structure A] [∀ i, L.Structure (B i)]
    (f : A ↪[L] ∀ i, B i) (hA : IsFinitelySubdirectlyIrreducible L A) (hf : IsIndecomposable f)
    {J K : Set I} (hJ : J ∈ factoringSets f) (hK : K ∈ factoringSets f) :
    J ∩ K ∈ factoringSets f := by
  let P : Fin 4 → Set I
    | 0 => (J ∪ K)ᶜ
    | 1 => J \ K
    | 2 => K \ J
    | 3 => J ∩ K
  have hdisj : Pairwise (Function.onFun Disjoint P) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      dsimp only [Function.onFun, P] <;>
      simp only [Set.disjoint_left, Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff,
        Set.mem_inter_iff]
    all_goals first | exact absurd rfl hab | intro x; tauto
  have hcov : (⋃ r : Fin 4, P r) = Set.univ := by
    ext i
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Fin.exists_fin_succ, Fin.isValue]
    dsimp only [P]
    by_cases hiJ : i ∈ J <;> by_cases hiK : i ∈ K
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hiJ, hiK⟩)))
    · exact Or.inr (Or.inl ⟨hiJ, hiK⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hiK, hiJ⟩))
    · exact Or.inl fun h ↦ h.elim hiJ hiK
  let g := (piPartition L B hdisj hcov).toEmbedding.comp f
  obtain ⟨r₀, hr₀⟩ := exists_singleton_mem_factoringSets_of_finite hA g
  rw [mem_factoringSets_comp_piPartition_iff] at hr₀
  fin_cases r₀
  · exact absurd hr₀
      (not_mem_compl_of_isIndecomposable hf (mem_factoringSets_of_subset hJ Set.subset_union_left))
  · exact absurd (mem_factoringSets_of_subset hr₀ fun _ h ↦ h.2)
      (not_mem_compl_of_isIndecomposable hf hK)
  · exact absurd (mem_factoringSets_of_subset hr₀ fun _ h ↦ h.2)
      (not_mem_compl_of_isIndecomposable hf hJ)
  · exact hr₀

/-- The filter on `I` consisting of `factoringSets f` when `A` is finitely subdirectly
irreducible and `f : A ↪[L] ∀ i, B i` is indecomposable. -/
def factoringFilter {L : Language.{u, v}} {A : Type wA} {I : Type w'}
    {B : I → Type wB} [L.Structure A] [∀ i, L.Structure (B i)]
    (f : A ↪[L] ∀ i, B i) (hA : IsFinitelySubdirectlyIrreducible L A)
    (hf : IsIndecomposable f) : Filter I where
  sets := factoringSets f
  univ_sets := univ_mem_factoringSets f
  sets_of_superset hJ hJK := mem_factoringSets_of_subset hJ hJK
  inter_sets hJ hK := inter_mem_factoringSets f hA hf hJ hK

/-- Definitional unfolding of the set collection of `factoringFilter`. -/
theorem factoringFilter_def {L : Language.{u, v}} {A : Type wA} {I : Type w'}
    {B : I → Type wB} [L.Structure A] [∀ i, L.Structure (B i)]
    (f : A ↪[L] ∀ i, B i) (hA : IsFinitelySubdirectlyIrreducible L A)
    (hf : IsIndecomposable f) :
    (factoringFilter f hA hf).sets = factoringSets f :=
  rfl

/-- Membership in `factoringFilter f hA hf` holds if and only if `J ∈ factoringSets f`. -/
@[simp, grind =] theorem mem_factoringFilter_iff {L : Language.{u, v}} {A : Type wA}
    {I : Type w'} {B : I → Type wB} [L.Structure A] [∀ i, L.Structure (B i)]
    (f : A ↪[L] ∀ i, B i) (hA : IsFinitelySubdirectlyIrreducible L A)
    (hf : IsIndecomposable f) {J : Set I} :
    J ∈ factoringFilter f hA hf ↔ J ∈ factoringSets f :=
  Iff.rfl

/-- The ultrafilter `factoringUltrafilter f hA hf` on `I` whose members are `factoringSets f`,
constructed via `ofFactoringSets` when `A` is finitely subdirectly irreducible and `f` is
indecomposable. -/
def factoringUltrafilter {L : Language.{u, v}} {A : Type wA} {I : Type w'}
    {B : I → Type wB} [L.Structure A] [∀ i, L.Structure (B i)]
    (f : A ↪[L] ∀ i, B i) (hA : IsFinitelySubdirectlyIrreducible L A)
    (hf : IsIndecomposable f) : Ultrafilter I :=
  ofFactoringSets (factoringSets f) (univ_mem_factoringSets f) (isUpperSet_factoringSets f)
    (fun hJ hK ↦ inter_mem_factoringSets f hA hf hJ hK) (isIndecomposable_iff.mp hf)

/-- Definitional unfolding of `factoringUltrafilter`. -/
theorem factoringUltrafilter_def {L : Language.{u, v}} {A : Type wA} {I : Type w'}
    {B : I → Type wB} [L.Structure A] [∀ i, L.Structure (B i)]
    (f : A ↪[L] ∀ i, B i) (hA : IsFinitelySubdirectlyIrreducible L A)
    (hf : IsIndecomposable f) :
    factoringUltrafilter f hA hf =
      ofFactoringSets (factoringSets f) (univ_mem_factoringSets f) (isUpperSet_factoringSets f)
        (fun hJ hK ↦ inter_mem_factoringSets f hA hf hJ hK) (isIndecomposable_iff.mp hf) :=
  rfl

/-- Coercing `factoringUltrafilter f hA hf` to `Filter I` yields `factoringFilter f hA hf`. -/
@[simp, norm_cast] theorem coe_factoringUltrafilter {L : Language.{u, v}} {A : Type wA}
    {I : Type w'} {B : I → Type wB} [L.Structure A] [∀ i, L.Structure (B i)]
    (f : A ↪[L] ∀ i, B i) (hA : IsFinitelySubdirectlyIrreducible L A)
    (hf : IsIndecomposable f) :
    (factoringUltrafilter f hA hf : Filter I) = factoringFilter f hA hf :=
  rfl

/-- Membership in `factoringUltrafilter f hA hf` holds if and only if `J ∈ factoringSets f`. -/
@[simp, grind =] theorem mem_factoringUltrafilter_iff {L : Language.{u, v}} {A : Type wA}
    {I : Type w'} {B : I → Type wB} [L.Structure A] [∀ i, L.Structure (B i)]
    (f : A ↪[L] ∀ i, B i) (hA : IsFinitelySubdirectlyIrreducible L A)
    (hf : IsIndecomposable f) {J : Set I} :
    J ∈ factoringUltrafilter f hA hf ↔ J ∈ factoringSets f :=
  mem_ofFactoringSets_iff

/-- Cross-universe $\kappa$-completeness of `factoringUltrafilter`: when `A` is
`κ`-subdirectly irreducible (`Cardinal.aleph0 ≤ κ`, `κ : Cardinal.{w}`) and `I : Type w'` lives in
an arbitrary universe, `factoringUltrafilter` is closed under intersections of families `S` with
`Cardinal.lift.{w, w'} #S < Cardinal.lift.{w', w} κ`. -/
theorem sInter_mem_factoringUltrafilter_of_lift_lt {L : Language.{u, v}} {κ : Cardinal.{w}}
    {A : Type wA} [L.Structure A] (hA : IsKappaSubdirectlyIrreducible L κ A)
    (hκ : Cardinal.aleph0 ≤ κ) {I : Type w'} {B : I → Type wB} [∀ i, L.Structure (B i)]
    (f : A ↪[L] ∀ i, B i) (hf : IsIndecomposable f) {S : Set (Set I)}
    (hS : Cardinal.lift.{w, w'} #S < Cardinal.lift.{w', w} κ)
    (hSU : ∀ s ∈ S, s ∈ factoringUltrafilter f
      (isFinitelySubdirectlyIrreducible_of_isKappaSubdirectlyIrreducible hκ hA) hf) :
    ⋂₀ S ∈ factoringUltrafilter f
      (isFinitelySubdirectlyIrreducible_of_isKappaSubdirectlyIrreducible hκ hA) hf := by
  let U := factoringUltrafilter f
    (isFinitelySubdirectlyIrreducible_of_isKappaSubdirectlyIrreducible hκ hA) hf
  obtain ⟨c, hcκ, hclift⟩ := Cardinal.lt_lift_iff.mp hS
  let β : Type w := c.ord.ToType
  have hβ_mk : #β = c := Cardinal.mk_ord_toType c
  have hmk : Cardinal.lift.{w', w} #β = Cardinal.lift.{w, w'} #S :=
    (congrArg Cardinal.lift.{w', w} hβ_mk).trans hclift
  obtain ⟨e⟩ := Cardinal.lift_mk_eq'.mp hmk
  let P : Option β → Set I
    | none => ⋂₀ S
    | some b => ((e b).1)ᶜ ∩ ⋂ (a : β) (_ : a < b), (e a).1
  have hβ_lt : #β < κ := hβ_mk.symm ▸ hcκ
  have hcard : #(Option β) < κ := by
    rw [Cardinal.mk_option]
    exact Cardinal.add_lt_of_lt hκ hβ_lt (lt_of_lt_of_le Cardinal.one_lt_aleph0 hκ)
  have hdisj : Pairwise (Function.onFun Disjoint P) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
    rcases i with _ | a <;> rcases j with _ | b
    · exact hij rfl
    · exact hxj.1 (Set.mem_sInter.mp hxi (e b).1 (e b).2)
    · exact hxi.1 (Set.mem_sInter.mp hxj (e a).1 (e a).2)
    · have hab : a ≠ b := fun h ↦ hij (congrArg some h)
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · exact hxi.1 (Set.mem_iInter₂.mp hxj.2 a hlt)
      · exact hxj.1 (Set.mem_iInter₂.mp hxi.2 b hlt)
  have hcov : (⋃ j, P j) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    by_cases hx : x ∈ ⋂₀ S
    · exact Set.mem_iUnion.mpr ⟨none, hx⟩
    · simp only [Set.mem_sInter, not_forall, exists_prop] at hx
      rcases hx with ⟨s, hs, hxs⟩
      have hne : {b : β | x ∉ (e b).1}.Nonempty := ⟨e.symm ⟨s, hs⟩, by simpa using hxs⟩
      let b : β := wellFounded_lt.min {b : β | x ∉ (e b).1} hne
      have hxb : x ∉ (e b).1 := wellFounded_lt.min_mem {b : β | x ∉ (e b).1} hne
      have hmin : ∀ a : β, a < b → x ∈ (e a).1 := fun a ha ↦ by
        by_contra hxa
        exact wellFounded_lt.not_lt_min {b : β | x ∉ (e b).1} hxa ha
      exact Set.mem_iUnion.mpr ⟨some b, hxb, Set.mem_iInter₂.mpr hmin⟩
  let g := (piPartition L B hdisj hcov).toEmbedding.comp f
  have hcard_lift : Cardinal.lift.{w, w} #(Option β) < Cardinal.lift.{w, w} κ :=
    Cardinal.lift_lt.mpr hcard
  obtain ⟨j₀, hj₀⟩ := exists_singleton_mem_factoringSets hA hcard_lift g
  rw [mem_factoringSets_comp_piPartition_iff] at hj₀
  rcases j₀ with _ | b
  · exact hj₀
  · have hcompl : ((e b).1)ᶜ ∈ (U : Filter I) :=
      Filter.mem_of_superset hj₀ Set.inter_subset_left
    exact absurd hcompl (Filter.compl_notMem (hSU (e b).1 (e b).2))

/-- When `I : Type w` and `κ : Cardinal.{w}` share universe `w` with `Cardinal.aleph0 ≤ κ`,
`factoringUltrafilter` is `κ`-complete (`CardinalInterFilter (U : Filter I) κ`). -/
theorem cardinalInterFilter_factoringUltrafilter {L : Language.{u, v}} {κ : Cardinal.{w}}
    {A : Type wA} [L.Structure A] (hA : IsKappaSubdirectlyIrreducible L κ A)
    (hκ : Cardinal.aleph0 ≤ κ) {I : Type w} {B : I → Type wB} [∀ i, L.Structure (B i)]
    (f : A ↪[L] ∀ i, B i) (hf : IsIndecomposable f) :
    CardinalInterFilter
      (factoringUltrafilter f
        (isFinitelySubdirectlyIrreducible_of_isKappaSubdirectlyIrreducible hκ hA) hf : Filter I)
      κ := by
  refine cardinalInterFilter_of_forall_partition _ hκ ?_
  intro ι hι P hdisj hcov
  let g := (piPartition L B hdisj hcov).toEmbedding.comp f
  obtain ⟨j₀, hj₀⟩ := exists_singleton_mem_factoringSets hA (Cardinal.lift_lt.mpr hι) g
  rw [mem_factoringSets_comp_piPartition_iff] at hj₀
  exact ⟨j₀, hj₀⟩

/-- **Cardinality-bounded ultraproduct embedding theorem**: for any infinite cardinal
`κ : Cardinal.{w}`, any `κ`-subdirectly irreducible `L`-structure `A`, and any indecomposable
`L`-embedding `f : A ↪[L] ∀ i, B i` into a product over `I : Type w`, there exists a `κ`-complete
ultrafilter `U : Ultrafilter I` such that `f` factors as an `L`-embedding
`A ↪[L] (U : Filter I).Product B`. -/
theorem exists_kappaCompleteUltrafilter_embedding {L : Language.{u, v}} {κ : Cardinal.{w}}
    (hκ : Cardinal.aleph0 ≤ κ) {A : Type wA} [L.Structure A]
    (hA : IsKappaSubdirectlyIrreducible L κ A) {I : Type w} {B : I → Type wB}
    [∀ i, L.Structure (B i)] (f : A ↪[L] ∀ i, B i) (hf : IsIndecomposable f) :
    ∃ (U : Ultrafilter I) (e : A ↪[L] (U : Filter I).Product B),
      CardinalInterFilter (U : Filter I) κ ∧
        e.toHom = (ReducedProduct.mk L B (U : Filter I)).comp f.toHom := by
  let U := factoringUltrafilter f
    (isFinitelySubdirectlyIrreducible_of_isKappaSubdirectlyIrreducible hκ hA) hf
  refine ⟨U, ultraproductFactorization f U fun _ hJ ↦ hJ, ?_, rfl⟩
  exact cardinalInterFilter_factoringUltrafilter hA hκ f hf

/-- Cross-universe `(w, w')` form of `exists_kappaCompleteUltrafilter_embedding`: for arbitrary
`{I : Type w'}` and `{κ : Cardinal.{w}}` with `Cardinal.aleph0 ≤ κ`, there exist an ultrafilter
`U : Ultrafilter I` closed under intersections of size `< κ` (after universe lifting) and an
`L`-embedding `e : A ↪[L] (U : Filter I).Product B` factoring `f`. -/
theorem exists_kappaCompleteUltrafilter_embedding_lift {L : Language.{u, v}} {κ : Cardinal.{w}}
    (hκ : Cardinal.aleph0 ≤ κ) {A : Type wA} [L.Structure A]
    (hA : IsKappaSubdirectlyIrreducible L κ A) {I : Type w'} {B : I → Type wB}
    [∀ i, L.Structure (B i)] (f : A ↪[L] ∀ i, B i) (hf : IsIndecomposable f) :
    ∃ (U : Ultrafilter I) (e : A ↪[L] (U : Filter I).Product B),
      (∀ S : Set (Set I), Cardinal.lift.{w, w'} #S < Cardinal.lift.{w', w} κ →
        (∀ s ∈ S, s ∈ U) → ⋂₀ S ∈ U) ∧
        e.toHom = (ReducedProduct.mk L B (U : Filter I)).comp f.toHom := by
  let U := factoringUltrafilter f
    (isFinitelySubdirectlyIrreducible_of_isKappaSubdirectlyIrreducible hκ hA) hf
  refine ⟨U, ultraproductFactorization f U fun _ hJ ↦ hJ, ?_, rfl⟩
  intro S hS hSU
  exact sInter_mem_factoringUltrafilter_of_lift_lt hA hκ f hf hS hSU

/-- Converse of the cardinality-bounded ultraproduct embedding criterion: if every embedding
`f : A ↪[L] ∀ i, B i` with `#ι < κ` factors through an ultraproduct `(U : Filter ι).Product B`
over a `κ`-complete ultrafilter `U : Ultrafilter ι`, then `A` is `κ`-subdirectly irreducible. -/
theorem isKappaSubdirectlyIrreducible_of_forall_ultraproduct {L : Language.{u, v}}
    {κ : Cardinal.{w}} {A : Type wA} [L.Structure A]
    (h : ∀ {ι : Type w} {B : ι → Type wA} [∀ i, L.Structure (B i)], #ι < κ →
      ∀ f : A ↪[L] ∀ i, B i, ∃ (U : Ultrafilter ι) (e : A ↪[L] (U : Filter ι).Product B),
        CardinalInterFilter (U : Filter ι) κ ∧
          e.toHom = (ReducedProduct.mk L B (U : Filter ι)).comp f.toHom) :
    IsKappaSubdirectlyIrreducible L κ A := by
  rw [isKappaSubdirectlyIrreducible_iff]
  intro ι B _ hι f
  obtain ⟨U, e, hU, he⟩ := h hι f
  have instU : CardinalInterFilter (U : Filter ι) κ := hU
  obtain ⟨i₀, hi₀⟩ := exists_singleton_mem_of_cardinalInterFilter U hι
  refine ⟨i₀, mem_factoringSets_iff_coords.mpr ⟨fun a₁ a₂ ha ↦ ?_, fun r x hr ↦ ?_⟩⟩
  · have hmem : {i : ι | f a₁ i = f a₂ i} ∈ (U : Filter ι) :=
      Filter.mem_of_superset hi₀ fun i hi ↦ ha i hi
    have hmk : (f a₁ : (U : Filter ι).Product B) = (f a₂ : (U : Filter ι).Product B) :=
      (ReducedProduct.mk_eq_mk_iff (L := L)).mpr hmem
    exact e.injective (by change e.toHom a₁ = e.toHom a₂; rw [he]; exact hmk)
  · have hmem : {i : ι | Structure.RelMap r fun k ↦ f (x k) i} ∈ (U : Filter ι) :=
      Filter.mem_of_superset hi₀ fun i hi ↦ hr i hi
    have hrel_prod : Structure.RelMap r (fun k ↦ (f (x k) : (U : Filter ι).Product B)) :=
      (ReducedProduct.relMap_cast r _).mpr hmem
    exact (e.map_rel r x).mp (by change Structure.RelMap r (e.toHom ∘ x); rw [he]; exact hrel_prod)

end KappaCompleteEmbedding

/-! ### Classical $\kappa = \omega$ Ultrafilter Embedding Theorem -/

section ClassicalOmegaEmbedding

/-- When `A` is finitely subdirectly irreducible and `f : A ↪[L] ∀ i, B i`, `factoringSets f`
satisfies the finite join-primality property: `J ∪ K ∈ factoringSets f` implies
`J ∈ factoringSets f ∨ K ∈ factoringSets f`. -/
theorem union_mem_factoringSets_elim {L : Language.{u, v}} {A : Type wA} {I : Type w'}
    {B : I → Type wB} [L.Structure A] [∀ i, L.Structure (B i)]
    (f : A ↪[L] ∀ i, B i) (hA : IsFinitelySubdirectlyIrreducible L A) {J K : Set I}
    (hJK : J ∪ K ∈ factoringSets f) :
    J ∈ factoringSets f ∨ K ∈ factoringSets f := by
  obtain ⟨fJK, hfJK⟩ := mem_factoringSets_iff.mp hJK
  let S : Set (J ∪ K : Set I) := {p | p.1 ∈ J}
  rcases mem_or_compl_mem_factoringSets hA fJK S with hS | hSc
  · rw [mem_factoringSets_projSub_iff hfJK] at hS
    exact Or.inl (mem_factoringSets_of_subset hS fun _ ⟨p, hp, hpi⟩ ↦ hpi ▸ hp)
  · rw [mem_factoringSets_projSub_diff_iff hfJK] at hSc
    refine Or.inr (mem_factoringSets_of_subset hSc fun i ⟨hiJK, hiS⟩ ↦ ?_)
    exact hiJK.elim (fun hiJ ↦ False.elim (hiS ⟨⟨i, Or.inl hiJ⟩, hiJ, rfl⟩)) id

/-- Ultrafilter on `I` extending `{T : Set I | Tᶜ ∉ factoringSets f}` via `ofComplNotMem` when
`A` is finitely subdirectly irreducible (requiring neither indecomposability of `f` nor strongly
compact cardinals). -/
noncomputable def finitelyIrredUltrafilter {L : Language.{u, v}} {A : Type wA} {I : Type w'}
    {B : I → Type wB} [L.Structure A] [∀ i, L.Structure (B i)]
    (f : A ↪[L] ∀ i, B i) (hA : IsFinitelySubdirectlyIrreducible L A) : Ultrafilter I :=
  ofComplNotMem (factoringSets f) (univ_mem_factoringSets f)
    (not_empty_mem_factoringSets_of_fsi hA f) (isUpperSet_factoringSets f)
    (fun hJK ↦ union_mem_factoringSets_elim f hA hJK)

/-- Definitional unfolding of `finitelyIrredUltrafilter`. -/
theorem finitelyIrredUltrafilter_def {L : Language.{u, v}} {A : Type wA} {I : Type w'}
    {B : I → Type wB} [L.Structure A] [∀ i, L.Structure (B i)]
    (f : A ↪[L] ∀ i, B i) (hA : IsFinitelySubdirectlyIrreducible L A) :
    finitelyIrredUltrafilter f hA =
      ofComplNotMem (factoringSets f) (univ_mem_factoringSets f)
        (not_empty_mem_factoringSets_of_fsi hA f) (isUpperSet_factoringSets f)
        (fun hJK ↦ union_mem_factoringSets_elim f hA hJK) :=
  rfl

/-- Every set in `finitelyIrredUltrafilter f hA` belongs to `factoringSets f`. -/
theorem mem_finitelyIrredUltrafilter_subset {L : Language.{u, v}} {A : Type wA} {I : Type w'}
    {B : I → Type wB} [L.Structure A] [∀ i, L.Structure (B i)]
    (f : A ↪[L] ∀ i, B i) (hA : IsFinitelySubdirectlyIrreducible L A) {T : Set I}
    (hT : T ∈ finitelyIrredUltrafilter f hA) :
    T ∈ factoringSets f := by
  rw [finitelyIrredUltrafilter_def] at hT
  exact mem_ofComplNotMem_subset hT

/-- **Classical $\kappa = \omega$ Ultrafilter Embedding Theorem**: if `A` is finitely subdirectly
irreducible over an arbitrary first-order language `L`, then every embedding `f : A ↪[L] ∀ i, B i`
(without requiring `IsIndecomposable f`) factors through an ultraproduct
`(U : Filter I).Product B` for some ultrafilter `U : Ultrafilter I`. -/
theorem exists_ultrafilter_embedding_of_isFinitelySubdirectlyIrreducible
    {L : Language.{u, v}} {A : Type wA} [L.Structure A]
    (hA : IsFinitelySubdirectlyIrreducible L A) {I : Type w'} {B : I → Type wB}
    [∀ i, L.Structure (B i)] (f : A ↪[L] ∀ i, B i) :
    ∃ (U : Ultrafilter I) (e : A ↪[L] (U : Filter I).Product B),
      e.toHom = (ReducedProduct.mk L B (U : Filter I)).comp f.toHom :=
  ⟨finitelyIrredUltrafilter f hA,
    ultraproductFactorization f (finitelyIrredUltrafilter f hA)
      (fun _ hT ↦ mem_finitelyIrredUltrafilter_subset f hA hT), rfl⟩

/-- Equivalence characterization for $\kappa = \omega$ (`main.tex:304–306`): an `L`-structure `A`
is finitely subdirectly irreducible if and only if every product embedding
`f : A ↪[L] ∀ i, B i` (`ι : Type`, `B : ι → Type wA`) factors through an ultraproduct over some
ultrafilter `U : Ultrafilter ι`. -/
theorem isFinitelySubdirectlyIrreducible_iff_forall_ultraproduct
    {L : Language.{u, v}} {A : Type wA} [L.Structure A] :
    IsFinitelySubdirectlyIrreducible L A ↔
      ∀ {ι : Type} {B : ι → Type wA} [∀ i, L.Structure (B i)] (f : A ↪[L] ∀ i, B i),
        ∃ (U : Ultrafilter ι) (e : A ↪[L] (U : Filter ι).Product B),
          e.toHom = (ReducedProduct.mk L B (U : Filter ι)).comp f.toHom := by
  refine ⟨fun hA ι B _ f ↦ exists_ultrafilter_embedding_of_isFinitelySubdirectlyIrreducible hA f,
    fun h ↦ isFinitelySubdirectlyIrreducible_iff.mpr
      (isKappaSubdirectlyIrreducible_iff.mp
        (isKappaSubdirectlyIrreducible_of_forall_ultraproduct fun {ι} {B} _ _ f ↦ ?_))⟩
  obtain ⟨U, e, he⟩ := h f
  exact ⟨U, e, Filter.cardinalInterFilter_aleph0 (U : Filter ι), he⟩

end ClassicalOmegaEmbedding

/-! ### Universal Algebraic Geometry Remark -/

section UAGRemark

/-- If `A ∈ K` and `A` satisfies no nontrivial finitary identity within `K`
(`finEquationalTheory {A} = finEquationalTheory K`), then for every variable type `α`,
`equationalCongruence {A} α = equationalCongruence K α`. -/
theorem equationalCongruence_singleton_eq_of_finEquationalTheory_eq
    {L : Language.{u, v}} {K : Set (Bundled.{w} L.Structure)} {A : Bundled.{w} L.Structure}
    (hAK : A ∈ K)
    (hId : finEquationalTheory ({A} : Set (Bundled.{w} L.Structure)) = finEquationalTheory K)
    (α : Type w') :
    equationalCongruence ({A} : Set (Bundled.{w} L.Structure)) α = equationalCongruence K α := by
  refine le_antisymm ?_ (equationalCongruence_anti (Set.singleton_subset_iff.mpr hAK) α)
  intro t₁ t₂ ht B hBK
  have hBmod : ∀ e ∈ finEquationalTheory ({A} : Set (Bundled.{w} L.Structure)),
      SatisfiesEquation B e.2.1 e.2.2 := by
    intro e he
    rw [hId, mem_finEquationalTheory_iff] at he
    exact he B hBK
  exact satisfiesEquation_of_finEquationalTheory hBmod ht

/-- Existence of a valuation `α → A` separating `j.1.1` and `j.1.2` when `A ∈ K` satisfies no
nontrivial finitary identity within `K`. -/
theorem exists_separatingVal_of_no_nontrivial_identity {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} {A : Bundled.{w} L.Structure} (hAK : A ∈ K)
    (hId : finEquationalTheory ({A} : Set (Bundled.{w} L.Structure)) = finEquationalTheory K)
    (α : Type w') (j : FreeAlgebra.SeparatingIdx K α) :
    ∃ v : α → A, j.1.1.realize v ≠ j.1.2.realize v := by
  have hnot : ¬ equationalCongruence ({A} : Set (Bundled.{w} L.Structure)) α j.1.1 j.1.2 := by
    rw [equationalCongruence_singleton_eq_of_finEquationalTheory_eq hAK hId α]
    exact j.2
  obtain ⟨B, hB, v, hv⟩ :=
    FreeAlgebra.exists_separating ({A} : Set (Bundled.{w} L.Structure)) α ⟨j.1, hnot⟩
  cases hB
  exact ⟨v, hv⟩

/-- Chosen valuation `α → A` separating `j.1.1` and `j.1.2` when `A ∈ K` satisfies no nontrivial
finitary identity within `K`. -/
noncomputable def separatingValOfNoNontrivialIdentity {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} {A : Bundled.{w} L.Structure} (hAK : A ∈ K)
    (hId : finEquationalTheory ({A} : Set (Bundled.{w} L.Structure)) = finEquationalTheory K)
    (α : Type w') (j : FreeAlgebra.SeparatingIdx K α) : α → A :=
  Classical.choose (exists_separatingVal_of_no_nontrivial_identity hAK hId α j)

/-- Definitional unfolding of `separatingValOfNoNontrivialIdentity`. -/
theorem separatingValOfNoNontrivialIdentity_def {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} {A : Bundled.{w} L.Structure} (hAK : A ∈ K)
    (hId : finEquationalTheory ({A} : Set (Bundled.{w} L.Structure)) = finEquationalTheory K)
    (α : Type w') (j : FreeAlgebra.SeparatingIdx K α) :
    separatingValOfNoNontrivialIdentity hAK hId α j =
      Classical.choose (exists_separatingVal_of_no_nontrivial_identity hAK hId α j) :=
  rfl

/-- The valuation `separatingValOfNoNontrivialIdentity` distinguishes `j.1.1` and `j.1.2`. -/
theorem separatingValOfNoNontrivialIdentity_ne {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} {A : Bundled.{w} L.Structure} (hAK : A ∈ K)
    (hId : finEquationalTheory ({A} : Set (Bundled.{w} L.Structure)) = finEquationalTheory K)
    (α : Type w') (j : FreeAlgebra.SeparatingIdx K α) :
    j.1.1.realize (separatingValOfNoNontrivialIdentity hAK hId α j) ≠
      j.1.2.realize (separatingValOfNoNontrivialIdentity hAK hId α j) :=
  Classical.choose_spec (exists_separatingVal_of_no_nontrivial_identity hAK hId α j)

/-- Explicit `L`-embedding of the free algebra `FreeAlgebra K α` into a direct power of `A`
whenever `A ∈ K` satisfies no nontrivial finitary identity within `K`. -/
noncomputable def powerEmbeddingOfNoNontrivialIdentity {L : Language.{u, v}} [L.IsAlgebraic]
    {K : Set (Bundled.{w} L.Structure)} {A : Bundled.{w} L.Structure} (hAK : A ∈ K)
    (hId : finEquationalTheory ({A} : Set (Bundled.{w} L.Structure)) = finEquationalTheory K)
    (α : Type w') :
    FreeAlgebra K α ↪[L] (FreeAlgebra.SeparatingIdx K α → A) :=
  let φ : FreeAlgebra K α →[L] (FreeAlgebra.SeparatingIdx K α → A) :=
    FreeAlgebra.lift (fun _ _ ht ↦ SatisfiesEquation.pi fun _ ↦ ht A hAK)
      fun a j ↦ separatingValOfNoNontrivialIdentity hAK hId α j a
  have hφ : Function.Injective φ := by
    intro x₁ x₂ h
    induction x₁ using FreeAlgebra.induction_on with | h t₁ =>
    induction x₂ using FreeAlgebra.induction_on with | h t₂ =>
    simp only [φ, FreeAlgebra.lift_quotMk] at h
    apply FreeAlgebra.quotMk_eq_iff.mpr
    by_contra hnot
    let j₀ : FreeAlgebra.SeparatingIdx K α := ⟨(t₁, t₂), hnot⟩
    have hcoord := congr_fun h j₀
    rw [Term.realize_pi_apply, Term.realize_pi_apply] at hcoord
    exact separatingValOfNoNontrivialIdentity_ne hAK hId α j₀ hcoord
  Embedding.ofInjective hφ

/-- Definitional unfolding of `powerEmbeddingOfNoNontrivialIdentity` on a quotient class
`FreeAlgebra.quotMk K α t`. -/
theorem powerEmbeddingOfNoNontrivialIdentity_def {L : Language.{u, v}} [L.IsAlgebraic]
    {K : Set (Bundled.{w} L.Structure)} {A : Bundled.{w} L.Structure} (hAK : A ∈ K)
    (hId : finEquationalTheory ({A} : Set (Bundled.{w} L.Structure)) = finEquationalTheory K)
    (α : Type w') (t : L.Term α) (j : FreeAlgebra.SeparatingIdx K α) :
    powerEmbeddingOfNoNontrivialIdentity hAK hId α (FreeAlgebra.quotMk K α t) j =
      t.realize (separatingValOfNoNontrivialIdentity hAK hId α j) := by
  change (FreeAlgebra.lift (fun _ _ ht ↦ SatisfiesEquation.pi fun _ ↦ ht A hAK)
    (fun a j ↦ separatingValOfNoNontrivialIdentity hAK hId α j a)
    (FreeAlgebra.quotMk K α t)) j = _
  rw [FreeAlgebra.lift_quotMk, Term.realize_pi_apply]

/-- If `A ∈ K` satisfies no nontrivial finitary identity within `K`, then `FreeAlgebra K α`
embeds into a direct power of `A`. -/
theorem embed_power_of_no_nontrivial_identity {L : Language.{u, v}} [L.IsAlgebraic]
    {K : Set (Bundled.{w} L.Structure)} {A : Bundled.{w} L.Structure} (hAK : A ∈ K)
    (hId : finEquationalTheory ({A} : Set (Bundled.{w} L.Structure)) = finEquationalTheory K)
    (α : Type w') :
    Nonempty (FreeAlgebra K α ↪[L] (FreeAlgebra.SeparatingIdx K α → A)) :=
  ⟨powerEmbeddingOfNoNontrivialIdentity hAK hId α⟩

private lemma nonempty_constants_of_term_fin_zero {L : Language.{u, v}} (t : L.Term (Fin 0)) :
    Nonempty L.Constants := by
  induction t with
  | var i => exact Fin.elim0 i
  | @func l f ts ih =>
    cases l with
    | zero => exact ⟨f⟩
    | succ m => exact ih 0

private lemma finEquationalTheory_mem_of_satisfies_freeAlgebra_of_embedding
    {L : Language.{u, v}} {K : Set (Bundled.{w} L.Structure)} {α : Type w'}
    (g : ℕ ↪ α) {n : ℕ} {t₁ t₂ : L.Term (Fin n)}
    (hsat : SatisfiesEquation (FreeAlgebra K α) t₁ t₂) :
    (⟨n, t₁, t₂⟩ : L.FinEquation) ∈ finEquationalTheory K := by
  rw [mem_finEquationalTheory_iff]
  intro B hBK
  rw [satisfiesEquation_iff]
  intro v
  have hBne : Nonempty B := by
    cases n with
    | zero =>
      have : Nonempty L.Constants := nonempty_constants_of_term_fin_zero t₁
      exact nonempty_of_nonempty_constants L B
    | succ m => exact ⟨v 0⟩
  let inj : Fin n → α := g ∘ Fin.val
  have hinj : Function.Injective inj := g.injective.comp Fin.val_injective
  let u : α → B := Function.extend inj v (fun _ ↦ Classical.arbitrary B)
  have hu : u ∘ inj = v := funext fun k ↦ by
    change Function.extend inj v (fun _ ↦ Classical.arbitrary B) (inj k) = v k
    exact hinj.extend_apply v _ k
  have hfree := satisfiesEquation_iff.mp hsat (FreeAlgebra.iot K α ∘ inj)
  rw [← Term.realize_relabel, ← Term.realize_relabel, FreeAlgebra.realize_iot,
    FreeAlgebra.realize_iot, FreeAlgebra.quotMk_eq_iff] at hfree
  have hBu := satisfiesEquation_iff.mp (hfree B hBK) u
  rwa [Term.realize_relabel, Term.realize_relabel, hu] at hBu

/-- Backward direction of the UAG remark (without finite subdirect irreducibility and without
assuming `Nonempty A` beforehand): if `FreeAlgebra K α` embeds into an ultrapower of `A ∈ K` for
some type `α` receiving an injection `ℕ ↪ α`, then `A` satisfies no nontrivial identity within `K`.
-/
theorem finEquationalTheory_eq_of_freeAlgebra_embed_ultrapower
    {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure))
    (A : Bundled.{w} L.Structure) (hAK : A ∈ K) {α : Type w'} (g : ℕ ↪ α)
    {ι : Type*} (U : Ultrafilter ι)
    (e : FreeAlgebra K α ↪[L] (U : Filter ι).Product (fun _ ↦ (A : Type w))) :
    finEquationalTheory ({A} : Set (Bundled.{w} L.Structure)) = finEquationalTheory K := by
  refine Set.Subset.antisymm ?_
    (finEquationalTheory_anti (Set.singleton_subset_iff.mpr hAK))
  have hAne : Nonempty A := by
    let rep : ∀ _ : ι, (A : Type w) := Quotient.out (e (FreeAlgebra.iot K α (g 0)))
    obtain ⟨i₀, _⟩ := U.nonempty_of_mem U.univ_mem
    exact ⟨rep i₀⟩
  rintro ⟨n, t₁, t₂⟩ hA
  rw [mem_finEquationalTheory_iff] at hA
  have hAsent : (A : Type w) ⊨ equationSentence t₁ t₂ :=
    (realize_equationSentence t₁ t₂).mpr (hA A rfl)
  have hUsent : (U : Filter ι).Product (fun _ ↦ (A : Type w)) ⊨ equationSentence t₁ t₂ :=
    (Ultraproduct.sentence_realize (M := fun _ : ι ↦ (A : Type w)) (u := U)
      (equationSentence t₁ t₂)).mpr (Eventually.of_forall fun _ ↦ hAsent)
  have hUsat : SatisfiesEquation ((U : Filter ι).Product (fun _ ↦ (A : Type w))) t₁ t₂ :=
    (realize_equationSentence t₁ t₂).mp hUsent
  exact finEquationalTheory_mem_of_satisfies_freeAlgebra_of_embedding g (e.satisfiesEquation hUsat)

/-- **Equational completeness and ultrapower embeddings of free algebras**: over an algebraic
first-order language `L`, if every free algebra `FreeAlgebra K α` (`α : Type w'`) is finitely
subdirectly irreducible, then a structure `A ∈ K` satisfies no nontrivial finitary identity within
`K` (`finEquationalTheory {A} = finEquationalTheory K`) if and only if every free algebra
`FreeAlgebra K α` embeds into an ultrapower of `A`. -/
theorem finEquationalTheory_eq_iff_freeAlgebra_embed_ultrapower
    {L : Language.{u, v}} [L.IsAlgebraic]
    (K : Set (Bundled.{w} L.Structure)) (A : Bundled.{w} L.Structure) (hAK : A ∈ K)
    (hFSI : ∀ α : Type w', IsFinitelySubdirectlyIrreducible L (FreeAlgebra K α)) :
    finEquationalTheory ({A} : Set (Bundled.{w} L.Structure)) = finEquationalTheory K ↔
      ∀ α : Type w',
        ∃ (ι : Type (max u w')) (U : Ultrafilter ι),
          Nonempty (FreeAlgebra K α ↪[L] (U : Filter ι).Product (fun _ ↦ (A : Type w))) := by
  refine ⟨fun hId α ↦ ?_, fun hEmb ↦ ?_⟩
  · let f := powerEmbeddingOfNoNontrivialIdentity hAK hId α
    obtain ⟨U, e, _⟩ := exists_ultrafilter_embedding_of_isFinitelySubdirectlyIrreducible (hFSI α) f
    exact ⟨FreeAlgebra.SeparatingIdx K α, U, ⟨e⟩⟩
  · let g : ℕ ↪ ULift.{w'} ℕ := ⟨ULift.up, fun _ _ h ↦ ULift.up.inj h⟩
    obtain ⟨_, U, ⟨e⟩⟩ := hEmb (ULift.{w'} ℕ)
    exact finEquationalTheory_eq_of_freeAlgebra_embed_ultrapower K A hAK g U e

/-- Nonempty-generator refinement of `finEquationalTheory_eq_iff_freeAlgebra_embed_ultrapower`,
for classes `K` where `0`-generated free algebras may fail to be finitely subdirectly irreducible
while every nonempty-generated free algebra `FreeAlgebra K α` (`[Nonempty α]`) is finitely
subdirectly irreducible. -/
theorem finEquationalTheory_eq_iff_freeAlgebra_nonempty_embed_ultrapower
    {L : Language.{u, v}} [L.IsAlgebraic]
    (K : Set (Bundled.{w} L.Structure)) (A : Bundled.{w} L.Structure) (hAK : A ∈ K)
    (hFSI : ∀ (α : Type w') [Nonempty α], IsFinitelySubdirectlyIrreducible L (FreeAlgebra K α)) :
    finEquationalTheory ({A} : Set (Bundled.{w} L.Structure)) = finEquationalTheory K ↔
      ∀ (α : Type w') [Nonempty α],
        ∃ (ι : Type (max u w')) (U : Ultrafilter ι),
          Nonempty (FreeAlgebra K α ↪[L] (U : Filter ι).Product (fun _ ↦ (A : Type w))) := by
  refine ⟨fun hId α _ ↦ ?_, fun hEmb ↦ ?_⟩
  · let f := powerEmbeddingOfNoNontrivialIdentity hAK hId α
    obtain ⟨U, e, _⟩ := exists_ultrafilter_embedding_of_isFinitelySubdirectlyIrreducible (hFSI α) f
    exact ⟨FreeAlgebra.SeparatingIdx K α, U, ⟨e⟩⟩
  · let g : ℕ ↪ ULift.{w'} ℕ := ⟨ULift.up, fun _ _ h ↦ ULift.up.inj h⟩
    obtain ⟨_, U, ⟨e⟩⟩ := hEmb (ULift.{w'} ℕ)
    exact finEquationalTheory_eq_of_freeAlgebra_embed_ultrapower K A hAK g U e

/-- Countable-generator specialization of
`finEquationalTheory_eq_iff_freeAlgebra_embed_ultrapower`, assuming only that `FreeAlgebra K ℕ`
is finitely subdirectly irreducible. -/
theorem finEquationalTheory_eq_iff_freeAlgebra_nat_embed_ultrapower
    {L : Language.{u, v}} [L.IsAlgebraic]
    (K : Set (Bundled.{w} L.Structure)) (A : Bundled.{w} L.Structure) (hAK : A ∈ K)
    (hFSI : IsFinitelySubdirectlyIrreducible L (FreeAlgebra K ℕ)) :
    finEquationalTheory ({A} : Set (Bundled.{w} L.Structure)) = finEquationalTheory K ↔
      ∃ (ι : Type u) (U : Ultrafilter ι),
        Nonempty (FreeAlgebra K ℕ ↪[L] (U : Filter ι).Product (fun _ ↦ (A : Type w))) := by
  refine ⟨fun hId ↦ ?_, fun ⟨_, U, ⟨e⟩⟩ ↦ ?_⟩
  · let f := powerEmbeddingOfNoNontrivialIdentity hAK hId ℕ
    obtain ⟨U, e, _⟩ := exists_ultrafilter_embedding_of_isFinitelySubdirectlyIrreducible hFSI f
    exact ⟨FreeAlgebra.SeparatingIdx K ℕ, U, ⟨e⟩⟩
  · exact finEquationalTheory_eq_of_freeAlgebra_embed_ultrapower K A hAK (Function.Embedding.refl ℕ)
      U e

/-- Finitely generated specialization of `finEquationalTheory_eq_iff_freeAlgebra_embed_ultrapower`
(`main.tex:404–412`), assuming only that every finitely generated free algebra
`FreeAlgebra K (Fin n)` (`n : ℕ`) is finitely subdirectly irreducible. -/
theorem finEquationalTheory_eq_iff_freeAlgebra_fin_embed_ultrapower
    {L : Language.{u, v}} [L.IsAlgebraic]
    (K : Set (Bundled.{w} L.Structure)) (A : Bundled.{w} L.Structure) (hAK : A ∈ K)
    (hFSI : ∀ n : ℕ, IsFinitelySubdirectlyIrreducible L (FreeAlgebra K (Fin n))) :
    finEquationalTheory ({A} : Set (Bundled.{w} L.Structure)) = finEquationalTheory K ↔
      ∀ n : ℕ,
        ∃ (ι : Type u) (U : Ultrafilter ι),
          Nonempty (FreeAlgebra K (Fin n) ↪[L] (U : Filter ι).Product (fun _ ↦ (A : Type w))) := by
  refine ⟨fun hId n ↦ ?_, fun hEmb ↦ ?_⟩
  · let f := powerEmbeddingOfNoNontrivialIdentity hAK hId (Fin n)
    obtain ⟨U, e, _⟩ := exists_ultrafilter_embedding_of_isFinitelySubdirectlyIrreducible (hFSI n) f
    exact ⟨FreeAlgebra.SeparatingIdx K (Fin n), U, ⟨e⟩⟩
  · refine Set.Subset.antisymm ?_
      (finEquationalTheory_anti (Set.singleton_subset_iff.mpr hAK))
    rintro ⟨n, t₁, t₂⟩ hA
    obtain ⟨ι, U, ⟨e⟩⟩ := hEmb n
    have hAne : Nonempty A := by
      cases n with
      | zero =>
        have : Nonempty L.Constants := nonempty_constants_of_term_fin_zero t₁
        exact nonempty_of_nonempty_constants L A
      | succ m =>
        let rep : ∀ _ : ι, (A : Type w) := Quotient.out (e (FreeAlgebra.iot K (Fin (m + 1)) 0))
        obtain ⟨i₀, _⟩ := U.nonempty_of_mem U.univ_mem
        exact ⟨rep i₀⟩
    rw [mem_finEquationalTheory_iff] at hA ⊢
    have hAsent : (A : Type w) ⊨ equationSentence t₁ t₂ :=
      (realize_equationSentence t₁ t₂).mpr (hA A rfl)
    have hUsent : (U : Filter ι).Product (fun _ ↦ (A : Type w)) ⊨ equationSentence t₁ t₂ :=
      (Ultraproduct.sentence_realize (M := fun _ : ι ↦ (A : Type w)) (u := U)
        (equationSentence t₁ t₂)).mpr (Eventually.of_forall fun _ ↦ hAsent)
    have hUsat : SatisfiesEquation ((U : Filter ι).Product (fun _ ↦ (A : Type w))) t₁ t₂ :=
      (realize_equationSentence t₁ t₂).mp hUsent
    exact equationalCongruence_rel.mp
      (FreeAlgebra.satisfiesEquation_iff_equationalCongruence.mp (e.satisfiesEquation hUsat))

end UAGRemark

end Papers.arxiv_2211_06633
