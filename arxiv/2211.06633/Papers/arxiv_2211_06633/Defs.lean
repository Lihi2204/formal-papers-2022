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

public import PaperLib.ModelTheory.UniversalAlgebra.Product
public import Mathlib.Order.Filter.CardinalInter

/-!
# Core Definitions for Robinson--Amitsur Ultrafilters III

Foundational definitions and `@[simp]` / `_def` APIs for subproduct projections, product
isomorphisms, factoring sets, $\kappa$-subdirect and finite subdirect irreducibility, and
decomposable/indecomposable embeddings, formalized under standard Lean axioms.
-/

public section

universe u v w wA w' wB

namespace Papers.arxiv_2211_06633
open FirstOrder FirstOrder.Language Cardinal

/-- Canonical subproduct restriction `L`-homomorphism `(∀ i, B i) →[L] ∀ j : J, B j.1`. -/
def projSub (L : Language.{u, v}) {I : Type*} (B : I → Type*) [∀ i, L.Structure (B i)]
    (J : Set I) : (∀ i, B i) →[L] (∀ j : J, B j.1) :=
  ⟨fun x j ↦ x j.1, fun _ _ ↦ rfl, fun _ _ h j ↦ h j.1⟩
/-- Definitional unfolding of `projSub`. -/
theorem projSub_def (L : Language.{u, v}) {I : Type*} (B : I → Type*) [∀ i, L.Structure (B i)]
    (J : Set I) : projSub L B J = ⟨fun x j ↦ x j.1, fun _ _ ↦ rfl, fun _ _ h j ↦ h j.1⟩ := by rfl
/-- Relative subproduct restriction `L`-homomorphism induced by `hJK : J ⊆ K`. -/
def projSubLe (L : Language.{u, v}) {I : Type*} (B : I → Type*) [∀ i, L.Structure (B i)]
    {J K : Set I} (hJK : J ⊆ K) : (∀ k : K, B k.1) →[L] (∀ j : J, B j.1) :=
  ⟨fun x j ↦ x ⟨j.1, hJK j.2⟩, fun _ _ ↦ rfl, fun _ _ h j ↦ h ⟨j.1, hJK j.2⟩⟩
/-- Definitional unfolding of `projSubLe`. -/
theorem projSubLe_def (L : Language.{u, v}) {I : Type*} (B : I → Type*) [∀ i, L.Structure (B i)]
    {J K : Set I} (hJK : J ⊆ K) : projSubLe L B hJK =
    ⟨fun x j ↦ x ⟨j.1, hJK j.2⟩, fun _ _ ↦ rfl, fun _ _ h j ↦ h ⟨j.1, hJK j.2⟩⟩ := by rfl

/-- Piecewise `L`-structure on `Sum.elim B C : I ⊕ J → Type w`. -/
scoped instance instStructureSumElim {L : Language.{u, v}} {I J : Type*}
    {B : I → Type w} {C : J → Type w} [∀ i, L.Structure (B i)] [∀ j, L.Structure (C j)] :
    ∀ k : I ⊕ J, L.Structure (Sum.elim B C k)
  | .inl i => ‹∀ i, L.Structure (B i)› i
  | .inr j => ‹∀ j, L.Structure (C j)› j

/-- Canonical `L`-isomorphism `((∀ i, B i) × (∀ j, C j)) ≃[L] (∀ k : I ⊕ J, Sum.elim B C k)`. -/
def prodPiSum (L : Language.{u, v}) {I J : Type*} (B : I → Type w) (C : J → Type w)
    [∀ i, L.Structure (B i)] [∀ j, L.Structure (C j)] :
    ((∀ i, B i) × (∀ j, C j)) ≃[L] (∀ k : I ⊕ J, Sum.elim B C k) where
  toFun p | .inl i => p.1 i | .inr j => p.2 j
  invFun x := (fun i ↦ x (.inl i), fun j ↦ x (.inr j))
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv _ := funext fun | .inl _ => rfl | .inr _ => rfl
  map_fun' _ _ := funext fun | .inl _ => rfl | .inr _ => rfl
  map_rel' _ _ := by rw [pi_relMap, Sum.forall, prod_relMap]; rfl
/-- Underlying forward function of `prodPiSum`. -/
theorem prodPiSum_def (L : Language.{u, v}) {I J : Type*} (B : I → Type w) (C : J → Type w)
    [∀ i, L.Structure (B i)] [∀ j, L.Structure (C j)] : ⇑(prodPiSum L B C) =
    fun p k ↦ match k with | .inl i => p.1 i | .inr j => p.2 j := by rfl

/-- Canonical `L`-isomorphism splitting `∀ i, B i` along `J : Set I` and its complement `Jᶜ`. -/
noncomputable def prodPiCompl (L : Language.{u, v}) {I : Type*} (B : I → Type*)
    [∀ i, L.Structure (B i)] (J : Set I) :
    ((∀ j : J, B j.1) × (∀ k : (Jᶜ : Set I), B k.1)) ≃[L] (∀ i, B i) :=
  let _ := Classical.propDecidable
  { toFun := fun p i ↦ if hi : i ∈ J then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
    invFun := fun x ↦ (fun j ↦ x j.1, fun k ↦ x k.1)
    left_inv := fun ⟨_, _⟩ ↦ Prod.ext
      (funext fun ⟨_, hj⟩ ↦ dite_eq_left hj) (funext fun ⟨_, hk⟩ ↦ dite_eq_right hk)
    right_inv := fun _ ↦ funext fun i ↦ by by_cases hi : i ∈ J <;> simp [hi]
    map_fun' := fun {_} _ _ ↦ funext fun i ↦ by by_cases hi : i ∈ J <;> simp [hi]
    map_rel' := fun {_} r p ↦ by
      simp only [pi_relMap, prod_relMap]
      have hL {i} (hi : i ∈ J) : (fun a ↦ if h : i ∈ J then (p a).1 ⟨i, h⟩ else (p a).2 ⟨i, h⟩) =
          fun a ↦ (p a).1 ⟨i, hi⟩ := funext fun _ ↦ dite_eq_left hi
      have hR {i} (hi : i ∉ J) : (fun a ↦ if h : i ∈ J then (p a).1 ⟨i, h⟩ else (p a).2 ⟨i, h⟩) =
          fun a ↦ (p a).2 ⟨i, hi⟩ := funext fun _ ↦ dite_eq_right hi
      refine ⟨fun h ↦ ⟨fun ⟨j, hj⟩ ↦ hL hj ▸ h j, fun ⟨k, hk⟩ ↦ hR hk ▸ h k⟩, fun ⟨h₁, h₂⟩ i ↦ ?_⟩
      by_cases hi : i ∈ J
      · exact hL hi ▸ h₁ ⟨i, hi⟩
      · exact hR hi ▸ h₂ ⟨i, hi⟩ }
/-- Underlying forward function of `prodPiCompl`. -/
theorem prodPiCompl_def (L : Language.{u, v}) {I : Type*} (B : I → Type*)
    [∀ i, L.Structure (B i)] (J : Set I) : ⇑(prodPiCompl L B J) =
    let _ := Classical.propDecidable
    fun p i ↦ if hi : i ∈ J then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩ := by rfl

private lemma piPartition_eq_of_eq {I ι : Type*} {B : I → Type*} {P : ι → Set I}
    (y : ∀ j : ι, ∀ p : P j, B p.1) {j₁ j₂ : ι} (hj : j₁ = j₂) {i : I}
    (h₁ : i ∈ P j₁) (h₂ : i ∈ P j₂) : y j₁ ⟨i, h₁⟩ = y j₂ ⟨i, h₂⟩ := by subst hj; rfl

/-- Canonical `L`-isomorphism `(∀ i, B i) ≃[L] (∀ j : ι, ∀ p : P j, B p.1)` for a partition `P`. -/
noncomputable def piPartition (L : Language.{u, v}) {I ι : Type*} (B : I → Type*)
    [∀ i, L.Structure (B i)] {P : ι → Set I} (hdisj : Pairwise (Function.onFun Disjoint P))
    (hcov : (⋃ j, P j) = Set.univ) : (∀ i, B i) ≃[L] (∀ j : ι, ∀ p : P j, B p.1) where
  toFun x _ p := x p.1
  invFun y i :=
    let h : ∃ j, i ∈ P j := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ i)
    y (Classical.choose h) ⟨i, Classical.choose_spec h⟩
  left_inv _ := rfl
  right_inv y := funext fun j ↦ funext fun p ↦ by
    dsimp only
    let h : ∃ j', p.1 ∈ P j' := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ p.1)
    have hj : Classical.choose h = j := by
      by_contra hne; exact Set.disjoint_left.mp (hdisj hne) (Classical.choose_spec h) p.2
    exact piPartition_eq_of_eq y hj (Classical.choose_spec h) p.2
  map_fun' _ _ := rfl
  map_rel' _ _ := by
    simp only [pi_relMap]
    refine ⟨fun h i ↦ ?_, fun h j p ↦ h p.1⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ i); exact h j ⟨i, hj⟩
/-- Underlying forward function of `piPartition`. -/
theorem piPartition_def (L : Language.{u, v}) {I ι : Type*} (B : I → Type*)
    [∀ i, L.Structure (B i)] {P : ι → Set I} (hdisj : Pairwise (Function.onFun Disjoint P))
    (hcov : (⋃ j, P j) = Set.univ) : ⇑(piPartition L B hdisj hcov) = fun x _ p ↦ x p.1 := by rfl

section EvalLemmas
variable {L : Language.{u, v}} {I J ι : Type*} {B : I → Type w} {C : J → Type w}
  [∀ i, L.Structure (B i)] [∀ j, L.Structure (C j)]
/-- Coordinate evaluation of `projSub L B J` on `x : ∀ i, B i` at `j : J`. -/
@[simp, grind =] theorem projSub_apply (S : Set I) (x : ∀ i, B i) (j : S) :
    projSub L B S x j = x j.1 := by rfl
/-- Coordinate evaluation of `projSubLe L B hJK` on `x : ∀ k : K, B k.1` at `j : J`. -/
@[simp, grind =] theorem projSubLe_apply {S K : Set I} (hSK : S ⊆ K) (x : ∀ k : K, B k.1) (j : S) :
    projSubLe L B hSK x j = x ⟨j.1, hSK j.2⟩ := by rfl
/-- Evaluation of `prodPiSum L B C` at `Sum.inl i`. -/
@[simp] theorem prodPiSum_apply_inl (p : (∀ i, B i) × (∀ j, C j)) (i : I) :
    prodPiSum L B C p (.inl i) = p.1 i := by rfl
/-- Evaluation of `prodPiSum L B C` at `Sum.inr j`. -/
@[simp] theorem prodPiSum_apply_inr (p : (∀ i, B i) × (∀ j, C j)) (j : J) :
    prodPiSum L B C p (.inr j) = p.2 j := by rfl
/-- Inverse evaluation of `prodPiSum L B C` splitting along `Sum.inl` and `Sum.inr`. -/
@[simp] theorem prodPiSum_symm_apply (x : ∀ k : I ⊕ J, Sum.elim B C k) :
    (prodPiSum L B C).symm x = (fun i ↦ x (.inl i), fun j ↦ x (.inr j)) := by rfl
/-- Evaluation of `prodPiCompl L B S` at a coordinate `i ∈ S`. -/
@[simp] theorem prodPiCompl_apply_of_mem (S : Set I)
    (p : (∀ j : S, B j.1) × (∀ k : (Sᶜ : Set I), B k.1)) {i : I} (hi : i ∈ S) :
    prodPiCompl L B S p i = p.1 ⟨i, hi⟩ := @dite_eq_left _ (Classical.propDecidable _) hi _ _ _
/-- Evaluation of `prodPiCompl L B S` at a coordinate `i ∉ S`. -/
@[simp] theorem prodPiCompl_apply_of_notMem (S : Set I)
    (p : (∀ j : S, B j.1) × (∀ k : (Sᶜ : Set I), B k.1)) {i : I} (hi : i ∉ S) :
    prodPiCompl L B S p i = p.2 ⟨i, hi⟩ := @dite_eq_right _ (Classical.propDecidable _) hi _ _ _
/-- Inverse evaluation of `prodPiCompl L B S` restricting `x` to `S` and `Sᶜ`. -/
@[simp] theorem prodPiCompl_symm_apply (S : Set I) (x : ∀ i, B i) :
    (prodPiCompl L B S).symm x = (fun j : S ↦ x j.1, fun k : (Sᶜ : Set I) ↦ x k.1) := by rfl
/-- Underlying `L`-homomorphism of `(prodPiCompl L B S).symm`. -/
@[simp] theorem prodPiCompl_symm_toHom (S : Set I) :
    (prodPiCompl L B S).symm.toHom = (projSub L B S).prod (projSub L B Sᶜ) := by rfl
/-- Forward evaluation of `piPartition` at part `j : ι` and element `p : P j`. -/
@[simp] theorem piPartition_apply {P : ι → Set I} {hdisj : Pairwise (Function.onFun Disjoint P)}
    {hcov : (⋃ j, P j) = Set.univ} (x : ∀ i, B i) (j : ι) (p : P j) :
    piPartition L B hdisj hcov x j p = x p.1 := by rfl
/-- Inverse evaluation of `piPartition` at `p.1` for `p : P j`. -/
@[simp] theorem piPartition_symm_apply {P : ι → Set I}
    {hdisj : Pairwise (Function.onFun Disjoint P)} {hcov : (⋃ j, P j) = Set.univ}
    (y : ∀ j : ι, ∀ p : P j, B p.1) (j : ι) (p : P j) :
    (piPartition L B hdisj hcov).symm y p.1 = y j p := by
  simpa only [piPartition_apply] using
    congrFun (congrFun ((piPartition L B hdisj hcov).apply_symm_apply y) j) p
/-- Inverse evaluation of `piPartition` at `i : I` given membership `hi : i ∈ P j`. -/
theorem piPartition_symm_apply_of_mem {P : ι → Set I} {hdisj : Pairwise (Function.onFun Disjoint P)}
    {hcov : (⋃ j, P j) = Set.univ} (y : ∀ j : ι, ∀ p : P j, B p.1) {i : I} {j : ι}
    (hi : i ∈ P j) : (piPartition L B hdisj hcov).symm y i = y j ⟨i, hi⟩ :=
  piPartition_symm_apply y j ⟨i, hi⟩
end EvalLemmas

section EmbeddingPreds
variable {L : Language.{u, v}} {A : Type wA} {I : Type w'} {B : I → Type wB}
  [L.Structure A] [∀ i, L.Structure (B i)]
/-- The collection `𝒰(f)` of subsets `J : Set I` through which `f` factors via an `L`-embedding. -/
def factoringSets (f : A ↪[L] ∀ i, B i) : Set (Set I) :=
  {J : Set I | ∃ fJ : A ↪[L] ∀ j : J, B j.1, fJ.toHom = (projSub L B J).comp f.toHom}
/-- Definitional unfolding of `factoringSets`. -/
theorem factoringSets_def (f : A ↪[L] ∀ i, B i) : factoringSets f =
    {J : Set I | ∃ fJ : A ↪[L] ∀ j : J, B j.1, fJ.toHom = (projSub L B J).comp f.toHom} := by rfl
/-- Membership characterization of `factoringSets f`. -/
@[simp, grind =] theorem mem_factoringSets_iff {f : A ↪[L] ∀ i, B i} {J : Set I} :
    J ∈ factoringSets f ↔
      ∃ fJ : A ↪[L] ∀ j : J, B j.1, fJ.toHom = (projSub L B J).comp f.toHom := by rfl
/-- An `L`-embedding `f` is decomposable if both `J` and `Jᶜ` belong to `factoringSets f`. -/
def IsDecomposable (f : A ↪[L] ∀ i, B i) : Prop :=
  ∃ J : Set I, J ∈ factoringSets f ∧ Jᶜ ∈ factoringSets f
/-- Definitional unfolding of `IsDecomposable`. -/
theorem isDecomposable_def (f : A ↪[L] ∀ i, B i) :
    IsDecomposable f = ∃ J : Set I, J ∈ factoringSets f ∧ Jᶜ ∈ factoringSets f := by rfl
/-- Characterization of `IsDecomposable`. -/
@[grind =] theorem isDecomposable_iff {f : A ↪[L] ∀ i, B i} :
    IsDecomposable f ↔ ∃ J : Set I, J ∈ factoringSets f ∧ Jᶜ ∈ factoringSets f := by rfl
/-- An `L`-embedding `f` is indecomposable if for every `J`, exactly one of `J`, `Jᶜ` is in
`factoringSets f`. -/
def IsIndecomposable (f : A ↪[L] ∀ i, B i) : Prop :=
  ∀ J : Set I, (J ∈ factoringSets f ∧ Jᶜ ∉ factoringSets f) ∨
    (J ∉ factoringSets f ∧ Jᶜ ∈ factoringSets f)
/-- Definitional unfolding of `IsIndecomposable`. -/
theorem isIndecomposable_def (f : A ↪[L] ∀ i, B i) : IsIndecomposable f =
    ∀ J : Set I, (J ∈ factoringSets f ∧ Jᶜ ∉ factoringSets f) ∨
      (J ∉ factoringSets f ∧ Jᶜ ∈ factoringSets f) := by rfl
/-- Characterization of `IsIndecomposable`. -/
@[grind =] theorem isIndecomposable_iff {f : A ↪[L] ∀ i, B i} : IsIndecomposable f ↔
    ∀ J : Set I, (J ∈ factoringSets f ∧ Jᶜ ∉ factoringSets f) ∨
      (J ∉ factoringSets f ∧ Jᶜ ∈ factoringSets f) := by rfl
/-- Doubling an `L`-embedding `f : A ↪[L] ∀ i, B i` into `∀ k : I ⊕ I, Sum.elim B B k`. -/
def doubleSumEmbedding (f : A ↪[L] ∀ i, B i) : A ↪[L] ∀ k : I ⊕ I, Sum.elim B B k :=
  (prodPiSum L B B).toEmbedding.comp ((f.prodMap f).comp (Embedding.diag L A))
/-- Definitional unfolding of `doubleSumEmbedding`. -/
theorem doubleSumEmbedding_def (f : A ↪[L] ∀ i, B i) : doubleSumEmbedding f =
    (prodPiSum L B B).toEmbedding.comp ((f.prodMap f).comp (Embedding.diag L A)) := by rfl
/-- Evaluation of `doubleSumEmbedding f a` at a left summand `Sum.inl i`. -/
@[simp, grind =] theorem doubleSumEmbedding_apply_inl (f : A ↪[L] ∀ i, B i) (a : A) (i : I) :
    doubleSumEmbedding f a (.inl i) = f a i := by rfl
/-- Evaluation of `doubleSumEmbedding f a` at a right summand `Sum.inr i`. -/
@[simp, grind =] theorem doubleSumEmbedding_apply_inr (f : A ↪[L] ∀ i, B i) (a : A) (i : I) :
    doubleSumEmbedding f a (.inr i) = f a i := by rfl
end EmbeddingPreds
/-- `A` is `κ`-subdirectly irreducible if every embedding into `< κ` factors through a singleton. -/
def IsKappaSubdirectlyIrreducible (L : Language.{u, v}) (κ : Cardinal.{w}) (A : Type wA)
    [L.Structure A] : Prop :=
  ∀ {ι : Type w} {B : ι → Type wA} [∀ i, L.Structure (B i)],
    #ι < κ → ∀ f : A ↪[L] ∀ i, B i, ∃ i₀ : ι, ({i₀} : Set ι) ∈ factoringSets f
/-- Definitional unfolding of `IsKappaSubdirectlyIrreducible`. -/
theorem isKappaSubdirectlyIrreducible_def (L : Language.{u, v}) (κ : Cardinal.{w}) (A : Type wA)
    [L.Structure A] : IsKappaSubdirectlyIrreducible L κ A =
    (∀ {ι : Type w} {B : ι → Type wA} [∀ i, L.Structure (B i)],
      #ι < κ → ∀ f : A ↪[L] ∀ i, B i, ∃ i₀ : ι, ({i₀} : Set ι) ∈ factoringSets f) := by rfl
/-- Characterization of `IsKappaSubdirectlyIrreducible` in terms of singleton factoring sets. -/
@[grind =] theorem isKappaSubdirectlyIrreducible_iff {L : Language.{u, v}} {κ : Cardinal.{w}}
    {A : Type wA} [L.Structure A] : IsKappaSubdirectlyIrreducible L κ A ↔
    ∀ {ι : Type w} {B : ι → Type wA} [∀ i, L.Structure (B i)],
      #ι < κ → ∀ f : A ↪[L] ∀ i, B i, ∃ i₀ : ι, ({i₀} : Set ι) ∈ factoringSets f := by rfl
/-- `A` is finitely subdirectly irreducible if it is `ℵ₀`-subdirectly irreducible. -/
def IsFinitelySubdirectlyIrreducible (L : Language.{u, v}) (A : Type wA) [L.Structure A] : Prop :=
  IsKappaSubdirectlyIrreducible.{u, v, 0, wA} L Cardinal.aleph0 A
/-- Definitional unfolding of `IsFinitelySubdirectlyIrreducible`. -/
theorem isFinitelySubdirectlyIrreducible_def (L : Language.{u, v}) (A : Type wA)
    [L.Structure A] : IsFinitelySubdirectlyIrreducible L A =
    IsKappaSubdirectlyIrreducible.{u, v, 0, wA} L Cardinal.aleph0 A := by rfl
/-- Characterization of `IsFinitelySubdirectlyIrreducible`. -/
@[grind =] theorem isFinitelySubdirectlyIrreducible_iff {L : Language.{u, v}} {A : Type wA}
    [L.Structure A] : IsFinitelySubdirectlyIrreducible L A ↔
    ∀ {ι : Type} {B : ι → Type wA} [∀ i, L.Structure (B i)],
      #ι < Cardinal.aleph0 → ∀ f : A ↪[L] ∀ i, B i, ∃ i₀ : ι, ({i₀} : Set ι) ∈ factoringSets f :=
  Iff.rfl
end Papers.arxiv_2211_06633
