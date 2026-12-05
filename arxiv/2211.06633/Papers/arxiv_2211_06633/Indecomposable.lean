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

public import PaperLib.Algebra.Universal.Amalgamation.Ultraproduct
public import PaperLib.ModelTheory.UniversalAlgebra.Subdirect
public import Papers.arxiv_2211_06633.Defs
public import Papers.arxiv_2211_06633.ProductProjections

/-!
# Kappa-Subdirect Irreducibility and Indecomposable Embeddings

This module develops $\kappa$-subdirect irreducibility, finite subdirect irreducibility,
decomposable and indecomposable embeddings into direct products, the doubling construction, and
Propositions 1 and 2 of Section  of Pasha Zusmanovich's
*On the utility of Robinson--Amitsur ultrafilters. III* (`arXiv:2211.06633`): diagonal
factorization of decomposable embeddings (`exists_comp_diag_of_isDecomposable`) and thinning to
an indecomposable subproduct embedding via Zorn's lemma (`exists_subset_isIndecomposable_projSub`),
together with equivalence of `IsFinitelySubdirectlyIrreducible` to
`FirstOrder.Language.IsFinitelySubdirectlyIrreducible` in algebraic languages
(`isFinitelySubdirectlyIrreducible_iff_paperLib`), formalized under standard Lean axioms.
-/

public section

universe u v w wA w' wB wC

namespace Papers.arxiv_2211_06633

open FirstOrder FirstOrder.Language Cardinal

/-! ### Kappa-Subdirect and Finite Subdirect Irreducibility -/

section KappaSubdirectIrreducible

private def RelQuotient {L : Language.{u, v}} {A : Type wA} {B : Type wB}
    [L.Structure A] [L.Structure B] (π : A →[L] B) : Type wA :=
  (Congruence.ker π).Quotient

private def toRelQuotient {L : Language.{u, v}} {A : Type wA} {B : Type wB}
    [L.Structure A] [L.Structure B] (π : A →[L] B) (a : A) : RelQuotient π :=
  (Congruence.ker π).toQuotient a

private noncomputable def relQuotientOut {L : Language.{u, v}} {A : Type wA} {B : Type wB}
    [L.Structure A] [L.Structure B] (π : A →[L] B) (q : RelQuotient π) : A :=
  _root_.Quotient.out (s := (Congruence.ker π).toSetoid) q

private lemma apply_relQuotientOut_toRelQuotient {L : Language.{u, v}} {A : Type wA}
    {B : Type wB} [L.Structure A] [L.Structure B] (π : A →[L] B) (a : A) :
    π (relQuotientOut π (toRelQuotient π a)) = π a := by
  rw [← Congruence.ker_rel π, ← Congruence.toQuotient_eq_iff]
  exact _root_.Quotient.out_eq ((Congruence.ker π).toQuotient a)

private noncomputable instance instStructureRelQuotient {L : Language.{u, v}} {A : Type wA}
    {B : Type wB} [L.Structure A] [L.Structure B] (π : A →[L] B) :
    L.Structure (RelQuotient π) where
  funMap {_} fn q :=
    toRelQuotient π (Structure.funMap fn fun k ↦ relQuotientOut π (q k))
  RelMap {_} r q := Structure.RelMap r fun k ↦ π (relQuotientOut π (q k))

private noncomputable def toRelQuotientHom {L : Language.{u, v}} {A : Type wA} {B : Type wB}
    [L.Structure A] [L.Structure B] (π : A →[L] B) : A →[L] RelQuotient π where
  toFun := toRelQuotient π
  map_fun' {_} fn x := by
    change toRelQuotient π (Structure.funMap fn x) =
      toRelQuotient π (Structure.funMap fn fun k ↦ relQuotientOut π (toRelQuotient π (x k)))
    apply Congruence.toQuotient_eq_iff.mpr
    refine (Congruence.ker π).fun_equiv fn fun k ↦ ?_
    exact (Congruence.ker_rel π).mpr (apply_relQuotientOut_toRelQuotient π (x k)).symm
  map_rel' {_} r x hx := by
    change Structure.RelMap r fun k ↦ π (relQuotientOut π (toRelQuotient π (x k)))
    have hfun : (fun k ↦ π (relQuotientOut π (toRelQuotient π (x k)))) = fun k ↦ π (x k) :=
      funext fun k ↦ apply_relQuotientOut_toRelQuotient π (x k)
    rw [hfun]
    exact π.map_rel r x hx

/-- **Arbitrary-universe elimination** for `IsKappaSubdirectlyIrreducible`: if `A` is
`κ`-subdirectly irreducible, then for any index type `ι : Type w'` and family `B : ι → Type wB`
in arbitrary universes with `Cardinal.lift.{w, w'} #ι < Cardinal.lift.{w', w} κ`, every
`L`-embedding `f : A ↪[L] ∀ i, B i` admits `i₀ : ι` with `{i₀} ∈ factoringSets f`. -/
theorem exists_singleton_mem_factoringSets
    {L : Language.{u, v}} {κ : Cardinal.{w}} {A : Type wA} [L.Structure A]
    (hA : IsKappaSubdirectlyIrreducible L κ A)
    {ι : Type w'} {B : ι → Type wB} [∀ i, L.Structure (B i)]
    (hι : Cardinal.lift.{w, w'} #ι < Cardinal.lift.{w', w} κ)
    (f : A ↪[L] ∀ i, B i) :
    ∃ i₀ : ι, ({i₀} : Set ι) ∈ factoringSets f := by
  obtain ⟨c, hcκ, hclift⟩ := Cardinal.lt_lift_iff.mp hι
  let ι₀ : Type w := c.out
  have hι₀_lt : #ι₀ < κ := (Cardinal.mk_out c).symm ▸ hcκ
  have hmk : Cardinal.lift.{w', w} #ι₀ = Cardinal.lift.{w, w'} #ι :=
    (congrArg Cardinal.lift.{w', w} (Cardinal.mk_out c)).trans hclift
  obtain ⟨e⟩ := Cardinal.lift_mk_eq'.mp hmk
  let π : ∀ i : ι₀, A →[L] B (e i) := fun i ↦ (Hom.proj L B (e i)).comp f.toHom
  let gHom : A →[L] ∀ i : ι₀, RelQuotient (π i) := Hom.pi fun i ↦ toRelQuotientHom (π i)
  have hg_inj : Function.Injective gHom := by
    intro a₁ a₂ ha
    apply f.injective
    ext j
    obtain ⟨i, rfl⟩ := e.surjective j
    have hi := congr_fun ha i
    exact (Congruence.ker_rel (π i)).mp (Congruence.toQuotient_eq_iff.mp hi)
  have hg_rel : ∀ {n : ℕ} (r : L.Relations n) (x : Fin n → A),
      Structure.RelMap r (gHom ∘ x) → Structure.RelMap r x := by
    intro n r x hr
    refine (f.map_rel r x).mp ((pi_relMap r _).mpr fun j ↦ ?_)
    obtain ⟨i, rfl⟩ := e.surjective j
    have hi := (pi_relMap r _).mp hr i
    change Structure.RelMap r
      (fun k ↦ π i (relQuotientOut (π i) (toRelQuotient (π i) (x k)))) at hi
    have hfun : (fun k ↦ π i (relQuotientOut (π i) (toRelQuotient (π i) (x k)))) =
        fun k ↦ f (x k) (e i) := by
      ext k
      exact apply_relQuotientOut_toRelQuotient (π i) (x k)
    rwa [hfun] at hi
  let g : A ↪[L] ∀ i : ι₀, RelQuotient (π i) :=
    ⟨⟨gHom, hg_inj⟩, gHom.map_fun', fun {n} r x ↦ ⟨hg_rel r x, gHom.map_rel r x⟩⟩
  obtain ⟨i₀, hi₀⟩ := (isKappaSubdirectlyIrreducible_iff.mp hA) hι₀_lt g
  refine ⟨e i₀, ?_⟩
  rw [mem_factoringSets_iff_coords] at hi₀ ⊢
  refine ⟨fun a₁ a₂ ha ↦ hi₀.1 a₁ a₂ fun i hi ↦ ?_, fun {n} r x hx ↦ hi₀.2 r x fun i hi ↦ ?_⟩
  · rw [Set.mem_singleton_iff.mp hi]
    apply Congruence.toQuotient_eq_iff.mpr
    exact (Congruence.ker_rel (π i₀)).mpr (ha (e i₀) (Set.mem_singleton (e i₀)))
  · rw [Set.mem_singleton_iff.mp hi]
    change Structure.RelMap r
      (fun k ↦ π i₀ (relQuotientOut (π i₀) (toRelQuotient (π i₀) (x k))))
    have hfun : (fun k ↦ π i₀ (relQuotientOut (π i₀) (toRelQuotient (π i₀) (x k)))) =
        fun k ↦ f (x k) (e i₀) := by
      ext k
      exact apply_relQuotientOut_toRelQuotient (π i₀) (x k)
    rw [hfun]
    exact hx (e i₀) (Set.mem_singleton (e i₀))

/-- Universe-lifting of the index cardinal bound in `IsKappaSubdirectlyIrreducible`: if `A` is
`κ`-subdirectly irreducible (`κ : Cardinal.{w}`), then `A` is
`(Cardinal.lift.{w', w} κ)`-subdirectly irreducible in index universe `max w w'`. -/
theorem isKappaSubdirectlyIrreducible_lift
    {L : Language.{u, v}} {κ : Cardinal.{w}} {A : Type wA} [L.Structure A]
    (hA : IsKappaSubdirectlyIrreducible L κ A) :
    IsKappaSubdirectlyIrreducible.{u, v, max w w', wA} L (Cardinal.lift.{w', w} κ) A := by
  rw [isKappaSubdirectlyIrreducible_iff]
  intro ι B _ hι f
  have hι' : Cardinal.lift.{w, max w w'} #ι < Cardinal.lift.{max w w', w} κ := by
    simpa only [Cardinal.lift_lift] using Cardinal.lift_lt.{max w w', w}.mpr hι
  exact exists_singleton_mem_factoringSets hA hι' f

/-- Monotonicity (antitonicity in the cardinal bound) of `IsKappaSubdirectlyIrreducible`:
if `κ₁ ≤ κ₂` and `A` is `κ₂`-subdirectly irreducible, then `A` is `κ₁`-subdirectly
irreducible. -/
theorem isKappaSubdirectlyIrreducible_anti {L : Language.{u, v}} {κ₁ κ₂ : Cardinal.{w}}
    {A : Type wA} [L.Structure A] (hκ : κ₁ ≤ κ₂)
    (hA : IsKappaSubdirectlyIrreducible L κ₂ A) :
    IsKappaSubdirectlyIrreducible L κ₁ A :=
  isKappaSubdirectlyIrreducible_iff.mpr fun hι f ↦
    isKappaSubdirectlyIrreducible_iff.mp hA (lt_of_lt_of_le hι hκ) f

/-- Every `κ`-subdirectly irreducible `L`-structure with `Cardinal.aleph0 ≤ κ` is finitely
subdirectly irreducible. -/
theorem isFinitelySubdirectlyIrreducible_of_isKappaSubdirectlyIrreducible
    {L : Language.{u, v}} {κ : Cardinal.{w}} {A : Type wA} [L.Structure A]
    (hκ : Cardinal.aleph0 ≤ κ) (hA : IsKappaSubdirectlyIrreducible L κ A) :
    IsFinitelySubdirectlyIrreducible L A := by
  rw [isFinitelySubdirectlyIrreducible_iff]
  intro ι B _ hι f
  have hι_lift : Cardinal.lift.{w, 0} #ι < Cardinal.lift.{0, w} κ := by
    have hlt : Cardinal.lift.{w, 0} #ι < Cardinal.lift.{w, 0} Cardinal.aleph0 :=
      Cardinal.lift_lt.mpr hι
    rw [Cardinal.lift_aleph0] at hlt
    exact hlt.trans_le (by simpa only [Cardinal.lift_id'] using hκ)
  exact exists_singleton_mem_factoringSets hA hι_lift f

/-- For any finitely subdirectly irreducible `L`-structure `A` and any finite product embedding
`f : A ↪[L] ∀ i, B i` across arbitrary universes, some singleton `{i₀}` belongs to
`factoringSets f`. -/
theorem exists_singleton_mem_factoringSets_of_finite
    {L : Language.{u, v}} {A : Type wA} [L.Structure A]
    (hA : IsFinitelySubdirectlyIrreducible L A) {ι : Type w'} [Finite ι]
    {B : ι → Type wB} [∀ i, L.Structure (B i)] (f : A ↪[L] ∀ i, B i) :
    ∃ i₀ : ι, ({i₀} : Set ι) ∈ factoringSets f := by
  have hι : Cardinal.lift.{0, w'} #ι < Cardinal.lift.{w', 0} Cardinal.aleph0.{0} := by
    simpa only [Cardinal.lift_id', Cardinal.lift_aleph0] using Cardinal.lt_aleph0_of_finite ι
  exact exists_singleton_mem_factoringSets
    (isKappaSubdirectlyIrreducible_iff.mpr (isFinitelySubdirectlyIrreducible_iff.mp hA)) hι f

@[instance_reducible]
private def uliftStructure {L : Language.{u, v}} (M : Type wA) [L.Structure M] :
    L.Structure (ULift.{wB} M) where
  funMap fn x := .up (Structure.funMap fn fun k ↦ (x k).down)
  RelMap r x := Structure.RelMap r fun k ↦ (x k).down

private def uliftEquiv {L : Language.{u, v}} (M : Type wA) [instM : L.Structure M] :
    @FirstOrder.Language.Equiv L M (ULift.{wB} M) instM
      (uliftStructure.{u, v, wA, wB} (L := L) M) :=
  let _ := uliftStructure.{u, v, wA, wB} (L := L) M
  { toFun := ULift.up
    invFun := ULift.down
    left_inv _ := rfl
    right_inv _ := rfl
    map_fun' _ _ := rfl
    map_rel' _ _ := Iff.rfl }

/-- Finite subdirect irreducibility is equivalent to singleton factorization for every embedding
into a finite product across arbitrary index and lifted factor universes. -/
theorem isFinitelySubdirectlyIrreducible_iff_finite
    {L : Language.{u, v}} {A : Type wA} [L.Structure A] :
    IsFinitelySubdirectlyIrreducible L A ↔
      ∀ {ι : Type w'} [Finite ι] {B : ι → Type (max wA wB)} [∀ i, L.Structure (B i)]
        (f : A ↪[L] ∀ i, B i), ∃ i₀ : ι, ({i₀} : Set ι) ∈ factoringSets f := by
  refine ⟨fun hA _ _ _ _ f ↦ exists_singleton_mem_factoringSets_of_finite hA f, fun h ↦ ?_⟩
  rw [isFinitelySubdirectlyIrreducible_iff]
  intro ι B _ hι f
  have : Finite ι := Cardinal.lt_aleph0_iff_finite.mp hι
  let _ : ∀ i : ι, L.Structure (ULift.{wB} (B i)) :=
    fun i ↦ uliftStructure.{u, v, wA, wB} (B i)
  let eRight : (∀ i : ι, B i) ≃[L] (∀ i : ι, ULift.{wB} (B i)) :=
    FirstOrder.Language.Equiv.piCongrRight fun i ↦ uliftEquiv.{u, v, wA, wB} (B i)
  let eLeft : (∀ j : ULift.{w'} ι, ULift.{wB} (B j.down)) ≃[L] (∀ i : ι, ULift.{wB} (B i)) :=
    FirstOrder.Language.Equiv.piCongrLeft' (fun i : ι ↦ ULift.{wB} (B i)) _root_.Equiv.ulift
  let g : A ↪[L] ∀ j : ULift.{w'} ι, ULift.{wB} (B j.down) :=
    eLeft.symm.toEmbedding.comp (eRight.toEmbedding.comp f)
  obtain ⟨(j₀ : ULift.{w'} ι), hj₀⟩ := h g
  refine ⟨j₀.down, ?_⟩
  rw [mem_factoringSets_iff_coords] at hj₀ ⊢
  refine ⟨fun a₁ a₂ ha ↦ hj₀.1 a₁ a₂ fun j hj ↦ ?_, fun {n} r x hx ↦ hj₀.2 r x fun j hj ↦ ?_⟩
  · rw [Set.mem_singleton_iff.mp hj]
    exact ULift.ext (ha j₀.down (Set.mem_singleton j₀.down))
  · rw [Set.mem_singleton_iff.mp hj]
    exact hx j₀.down (Set.mem_singleton j₀.down)

/-- If `A` is `κ`-subdirectly irreducible with `0 < κ`, then the empty index subset `∅` never
belongs to `factoringSets f` for any product embedding `f : A ↪[L] ∀ i, B i`. -/
theorem not_empty_mem_factoringSets
    {L : Language.{u, v}} {κ : Cardinal.{w}} {A : Type wA} [L.Structure A]
    (hA : IsKappaSubdirectlyIrreducible L κ A) (hκ : 0 < κ)
    {I : Type w'} {B : I → Type wB} [∀ i, L.Structure (B i)]
    (f : A ↪[L] ∀ i, B i) :
    (∅ : Set I) ∉ factoringSets f := by
  rw [mem_factoringSets_iff]
  rintro ⟨f₀, _⟩
  have hempty : Cardinal.lift.{w, w'} #(∅ : Set I) < Cardinal.lift.{w', w} κ := by
    simpa only [Cardinal.mk_eq_zero, Cardinal.lift_zero] using Cardinal.lift_lt.mpr hκ
  obtain ⟨j₀, _⟩ := exists_singleton_mem_factoringSets hA hempty f₀
  exact False.elim j₀.2

/-- If `A` is finitely subdirectly irreducible, then `∅ ∉ factoringSets f` for every product
embedding `f : A ↪[L] ∀ i, B i`. -/
theorem not_empty_mem_factoringSets_of_fsi
    {L : Language.{u, v}} {A : Type wA} [L.Structure A]
    (hA : IsFinitelySubdirectlyIrreducible L A)
    {I : Type w'} {B : I → Type wB} [∀ i, L.Structure (B i)]
    (f : A ↪[L] ∀ i, B i) :
    (∅ : Set I) ∉ factoringSets f :=
  not_empty_mem_factoringSets
    (isKappaSubdirectlyIrreducible_iff.mpr (isFinitelySubdirectlyIrreducible_iff.mp hA))
    Cardinal.aleph0_pos f

/-- In an algebraic language `L`, every `κ`-subdirectly irreducible `L`-structure with `0 < κ` is
nontrivial. -/
theorem nontrivial_of_isKappaSubdirectlyIrreducible_of_isAlgebraic
    {L : Language.{u, v}} [L.IsAlgebraic] {κ : Cardinal.{w}} {A : Type wA} [L.Structure A]
    (hA : IsKappaSubdirectlyIrreducible L κ A) (hκ : 0 < κ) : Nontrivial A := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  let f : A ↪[L] ∀ _ : Empty, A :=
    { toFun := fun _ ↦ isEmptyElim
      inj' := fun a₁ a₂ _ ↦ Subsingleton.elim a₁ a₂
      map_fun' := fun {_} _ _ ↦ funext isEmptyElim
      map_rel' := fun {_} r ↦ isEmptyElim r }
  have hempty : (∅ : Set Empty) = Set.univ := Set.eq_univ_of_forall isEmptyElim
  exact not_empty_mem_factoringSets hA hκ f (hempty ▸ univ_mem_factoringSets f)

/-- In an algebraic language `L`, every finitely subdirectly irreducible `L`-structure is
nontrivial. -/
theorem nontrivial_of_isFinitelySubdirectlyIrreducible_of_isAlgebraic
    {L : Language.{u, v}} [L.IsAlgebraic] {A : Type wA} [L.Structure A]
    (hA : IsFinitelySubdirectlyIrreducible L A) : Nontrivial A :=
  nontrivial_of_isKappaSubdirectlyIrreducible_of_isAlgebraic
    (isKappaSubdirectlyIrreducible_iff.mpr (isFinitelySubdirectlyIrreducible_iff.mp hA))
    Cardinal.aleph0_pos

private lemma factoringSets_comp_equiv {L : Language.{u, v}} {A : Type wA} {C : Type wC}
    {I : Type w'} {B : I → Type wB} [L.Structure A] [L.Structure C] [∀ i, L.Structure (B i)]
    (f : C ↪[L] ∀ i, B i) (e : A ≃[L] C) :
    factoringSets (f.comp e.toEmbedding) = factoringSets f := by
  ext J
  rw [mem_factoringSets_iff, mem_factoringSets_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨g.comp e.symm.toEmbedding, ?_⟩,
    fun ⟨g, hg⟩ ↦ ⟨g.comp e.toEmbedding, ?_⟩⟩
  · rw [Embedding.comp_toHom, Equiv.toEmbedding_toHom, hg]
    refine Hom.ext fun c ↦ ?_
    change projSub L B J (f (e (e.symm c))) = projSub L B J (f c)
    rw [e.apply_symm_apply]
  · rw [Embedding.comp_toHom, Equiv.toEmbedding_toHom, hg, Hom.comp_assoc,
      Embedding.comp_toHom, Equiv.toEmbedding_toHom]

/-- `κ`-subdirect irreducibility is invariant under `L`-isomorphism (even across carrier
universes). -/
theorem equiv_isKappaSubdirectlyIrreducible_iff
    {L : Language.{u, v}} {κ : Cardinal.{w}} {A : Type wA} {C : Type wC}
    [L.Structure A] [L.Structure C] (e : A ≃[L] C) :
    IsKappaSubdirectlyIrreducible L κ A ↔ IsKappaSubdirectlyIrreducible L κ C := by
  rw [isKappaSubdirectlyIrreducible_iff, isKappaSubdirectlyIrreducible_iff]
  refine ⟨fun hA ι B _ hι f ↦ ?_, fun hC ι B _ hι f ↦ ?_⟩
  · have hι' : Cardinal.lift.{w, w} #ι < Cardinal.lift.{w, w} κ := Cardinal.lift_lt.mpr hι
    obtain ⟨i₀, hi₀⟩ := exists_singleton_mem_factoringSets
      (isKappaSubdirectlyIrreducible_iff.mpr hA) hι' (f.comp e.toEmbedding)
    rw [factoringSets_comp_equiv] at hi₀
    exact ⟨i₀, hi₀⟩
  · have hι' : Cardinal.lift.{w, w} #ι < Cardinal.lift.{w, w} κ := Cardinal.lift_lt.mpr hι
    obtain ⟨i₀, hi₀⟩ := exists_singleton_mem_factoringSets
      (isKappaSubdirectlyIrreducible_iff.mpr hC) hι' (f.comp e.symm.toEmbedding)
    rw [factoringSets_comp_equiv] at hi₀
    exact ⟨i₀, hi₀⟩

/-- Finite subdirect irreducibility is invariant under `L`-isomorphism (even across carrier
universes). -/
theorem equiv_isFinitelySubdirectlyIrreducible_iff
    {L : Language.{u, v}} {A : Type wA} {C : Type wC}
    [L.Structure A] [L.Structure C] (e : A ≃[L] C) :
    IsFinitelySubdirectlyIrreducible L A ↔ IsFinitelySubdirectlyIrreducible L C := by
  rw [isFinitelySubdirectlyIrreducible_def, isFinitelySubdirectlyIrreducible_def]
  exact equiv_isKappaSubdirectlyIrreducible_iff e

/-- **Split dichotomy**: if `A` is finitely subdirectly irreducible and `f : A ↪[L] ∀ i, B i`,
then for every subset `J : Set I`, either `J ∈ factoringSets f` or `Jᶜ ∈ factoringSets f`. -/
theorem mem_or_compl_mem_factoringSets
    {L : Language.{u, v}} {A : Type wA} [L.Structure A]
    (hA : IsFinitelySubdirectlyIrreducible L A)
    {I : Type w'} {B : I → Type wB} [∀ i, L.Structure (B i)]
    (f : A ↪[L] ∀ i, B i) (J : Set I) :
    J ∈ factoringSets f ∨ Jᶜ ∈ factoringSets f := by
  let g : A ↪[L] ∀ b : Bool, bif b then (∀ j : J, B j.1) else (∀ k : (Jᶜ : Set I), B k.1) :=
    (Equiv.prodEquivPiBool (L := L)).toEmbedding.comp
      ((prodPiCompl L B J).symm.toEmbedding.comp f)
  obtain ⟨b, hb⟩ := exists_singleton_mem_factoringSets_of_finite hA g
  obtain ⟨gb, hgb⟩ := singleton_mem_factoringSets_iff.mp hb
  cases b with
  | true =>
    refine Or.inl (mem_factoringSets_iff.mpr ⟨gb, ?_⟩)
    rw [hgb]
    refine Hom.ext fun x ↦ funext fun j ↦ ?_
    simp [g]
  | false =>
    refine Or.inr (mem_factoringSets_iff.mpr ⟨gb, ?_⟩)
    rw [hgb]
    refine Hom.ext fun x ↦ funext fun k ↦ ?_
    simp [g]

/-- In an algebraic language `L`, every subdirectly irreducible structure
(`IsSubdirectlyIrreducible`) is `κ`-subdirectly irreducible for every cardinal `κ`. -/
theorem isKappaSubdirectlyIrreducible_of_isSubdirectlyIrreducible
    {L : Language.{u, v}} [L.IsAlgebraic] {A : Type wA} [L.Structure A]
    (hA : IsSubdirectlyIrreducible L A) (κ : Cardinal.{w}) :
    IsKappaSubdirectlyIrreducible L κ A := by
  rw [isKappaSubdirectlyIrreducible_iff]
  intro ι B _ _ f
  let π : ∀ i : ι, A →[L] B i := fun i ↦ (Hom.proj L B i).comp f.toHom
  have hpi : Hom.pi π = f.toHom := Hom.ext fun _ ↦ rfl
  have hker : sInf (Set.range fun i ↦ Congruence.ker (π i)) = ⊥ := by
    rw [sInf_range, ← Congruence.ker_pi, hpi, Congruence.ker_eq_bot_iff]
    exact f.injective
  obtain ⟨i₀, hi₀⟩ := isCompletelyMeetIrred_iff.mp (isSubdirectlyIrreducible_iff.mp hA) _ hker
  have hinj : Function.Injective (π i₀) := (Congruence.ker_eq_bot_iff (π i₀)).mp hi₀
  exact ⟨i₀, singleton_mem_factoringSets_iff.mpr
    ⟨Embedding.ofInjective hinj, Embedding.ofInjective_toHom hinj⟩⟩

/-- In an algebraic language `L`, every subdirectly irreducible structure is finitely subdirectly
irreducible. -/
theorem isFinitelySubdirectlyIrreducible_of_isSubdirectlyIrreducible
    {L : Language.{u, v}} [L.IsAlgebraic] {A : Type wA} [L.Structure A]
    (hA : IsSubdirectlyIrreducible L A) :
    IsFinitelySubdirectlyIrreducible L A :=
  isFinitelySubdirectlyIrreducible_iff.mpr
    (isKappaSubdirectlyIrreducible_iff.mp
      (isKappaSubdirectlyIrreducible_of_isSubdirectlyIrreducible hA Cardinal.aleph0))

private lemma exists_eq_bot_of_iInf_fin_eq_bot
    {L : Language.{u, v}} {A : Type wA} [L.Structure A]
    (hnt : Nontrivial A)
    (hinf : ∀ c₁ c₂ : L.Congruence A, c₁ ⊓ c₂ = ⊥ → c₁ = ⊥ ∨ c₂ = ⊥) :
    ∀ {n : ℕ} (c : Fin n → L.Congruence A), (⨅ k, c k) = ⊥ → ∃ k, c k = ⊥
  | 0, _, h => by
    rw [iInf_of_empty] at h
    obtain ⟨x, y, hxy⟩ := exists_pair_ne A
    have hrel : (⊥ : L.Congruence A) x y := h ▸ trivial
    exact False.elim (hxy hrel)
  | n + 1, c, h => by
    have huniv : (Set.univ : Set (Fin (n + 1))) = insert 0 (Set.range Fin.succ) := by
      ext x; cases x using Fin.cases <;> simp
    rw [← iInf_univ, huniv, iInf_insert, iInf_range] at h
    rcases hinf (c 0) (⨅ k : Fin n, c k.succ) h with h0 | hrest
    · exact ⟨0, h0⟩
    · obtain ⟨k, hk⟩ := exists_eq_bot_of_iInf_fin_eq_bot hnt hinf (fun k ↦ c k.succ) hrest
      exact ⟨k.succ, hk⟩

/-- In an algebraic language `L`, `IsFinitelySubdirectlyIrreducible L A` agrees with the
congruence-theoretic predicate `FirstOrder.Language.IsFinitelySubdirectlyIrreducible L A`. -/
theorem isFinitelySubdirectlyIrreducible_iff_paperLib
    {L : Language.{u, v}} [L.IsAlgebraic] {A : Type wA} [L.Structure A] :
    IsFinitelySubdirectlyIrreducible L A ↔
      PaperLib.FirstOrder.Language.IsFinitelySubdirectlyIrreducible L A := by
  rw [PaperLib.FirstOrder.Language.isFinitelySubdirectlyIrreducible_iff_nontrivial_and_inf_eq_bot]
  refine ⟨fun hA ↦ ⟨nontrivial_of_isFinitelySubdirectlyIrreducible_of_isAlgebraic hA, ?_⟩,
    fun ⟨hnt, hinf⟩ ↦ ?_⟩
  · intro c₁ c₂ hc
    let c : Bool → L.Congruence A := fun b ↦ bif b then c₁ else c₂
    have hiInf : (⨅ b : Bool, c b) = ⊥ := by
      rw [iInf_bool_eq]
      exact hc
    let f : A ↪[L] ∀ b : Bool, (c b).Quotient :=
      Congruence.subdirectEmbeddingOfiInfEqBot hiInf
    obtain ⟨b₀, hb₀⟩ := exists_singleton_mem_factoringSets_of_finite hA f
    obtain ⟨f₀, hf₀⟩ := singleton_mem_factoringSets_iff.mp hb₀
    have hquot_inj : Function.Injective (c b₀).quotMk := by
      intro x y hxy
      apply f₀.injective
      have hx : f₀ x = (c b₀).quotMk x := by
        simpa only [f, Hom.comp_apply, Embedding.coe_toHom, Hom.proj_apply,
          Congruence.subdirectEmbeddingOfiInfEqBot_apply] using
          DFunLike.congr_fun hf₀ x
      have hy : f₀ y = (c b₀).quotMk y := by
        simpa only [f, Hom.comp_apply, Embedding.coe_toHom, Hom.proj_apply,
          Congruence.subdirectEmbeddingOfiInfEqBot_apply] using
          DFunLike.congr_fun hf₀ y
      rw [hx, hy, hxy]
    have hker : c b₀ = ⊥ := by
      rw [← Congruence.ker_quotMk (c b₀), Congruence.ker_eq_bot_iff]
      exact hquot_inj
    cases b₀ with
    | true => exact Or.inl hker
    | false => exact Or.inr hker
  · rw [isFinitelySubdirectlyIrreducible_iff]
    intro ι B _ hι f
    have : Finite ι := Cardinal.lt_aleph0_iff_finite.mp hι
    let _ : Fintype ι := Fintype.ofFinite ι
    let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    let π : ∀ i : ι, A →[L] B i := fun i ↦ (Hom.proj L B i).comp f.toHom
    have hpi : Hom.pi π = f.toHom := Hom.ext fun _ ↦ rfl
    have hker_all : (⨅ i : ι, Congruence.ker (π i)) = ⊥ := by
      rw [← Congruence.ker_pi, hpi, Congruence.ker_eq_bot_iff]
      exact f.injective
    have hker_fin : (⨅ k : Fin (Fintype.card ι), Congruence.ker (π (e.symm k))) = ⊥ :=
      e.symm.iInf_comp.trans hker_all
    obtain ⟨k₀, hk₀⟩ := exists_eq_bot_of_iInf_fin_eq_bot hnt hinf _ hker_fin
    have hinj : Function.Injective (π (e.symm k₀)) :=
      (Congruence.ker_eq_bot_iff (π (e.symm k₀))).mp hk₀
    exact ⟨e.symm k₀, singleton_mem_factoringSets_iff.mpr
      ⟨Embedding.ofInjective hinj, Embedding.ofInjective_toHom hinj⟩⟩

end KappaSubdirectIrreducible

/-! ### Decomposable and Indecomposable Embeddings, Doubling, and Diagonal Factorization -/

section Decomposability

variable {L : Language.{u, v}} {A : Type wA} {I : Type w'} {B : I → Type wB}
  [L.Structure A] [∀ i, L.Structure (B i)]

/-- For a nontrivial carrier `A`, an embedding `f : A ↪[L] ∀ i, B i` is decomposable if and only
if there is a proper subset `J ⊂ Set.univ` with `J ∈ factoringSets f` and
`Jᶜ ∈ factoringSets f`. -/
theorem isDecomposable_iff_exists_ssubset [Nontrivial A] (f : A ↪[L] ∀ i, B i) :
    IsDecomposable f ↔
      ∃ J : Set I, J ⊂ Set.univ ∧ J ∈ factoringSets f ∧ Jᶜ ∈ factoringSets f := by
  rw [isDecomposable_iff]
  refine ⟨fun ⟨J, hJ, hJc⟩ ↦ ?_, fun ⟨J, _, hJ, hJc⟩ ↦ ⟨J, hJ, hJc⟩⟩
  have hne : J ≠ Set.univ := by
    rintro rfl
    rw [Set.compl_univ] at hJc
    exact not_empty_mem_factoringSets_of_nontrivial f hJc
  exact ⟨J, Set.ssubset_univ_iff.mpr hne, hJ, hJc⟩

/-- An indecomposable embedding is not decomposable. -/
theorem not_isDecomposable_of_isIndecomposable {f : A ↪[L] ∀ i, B i}
    (hf : IsIndecomposable f) : ¬ IsDecomposable f := by
  rw [isDecomposable_iff]
  rintro ⟨J, hJ, hJc⟩
  rcases isIndecomposable_iff.mp hf J with ⟨_, hnot⟩ | ⟨hnot, _⟩
  · exact hnot hJc
  · exact hnot hJ

/-- For an indecomposable embedding `f`, every subset `J` or its complement `Jᶜ` belongs to
`factoringSets f`. -/
theorem mem_or_compl_mem_of_isIndecomposable {f : A ↪[L] ∀ i, B i}
    (hf : IsIndecomposable f) (J : Set I) :
    J ∈ factoringSets f ∨ Jᶜ ∈ factoringSets f := by
  rcases isIndecomposable_iff.mp hf J with ⟨hJ, _⟩ | ⟨_, hJc⟩
  · exact Or.inl hJ
  · exact Or.inr hJc

/-- If `f` is indecomposable and `J ∈ factoringSets f`, then `Jᶜ ∉ factoringSets f`. -/
theorem not_mem_compl_of_isIndecomposable {f : A ↪[L] ∀ i, B i}
    (hf : IsIndecomposable f) {J : Set I} (hJ : J ∈ factoringSets f) :
    Jᶜ ∉ factoringSets f := by
  rcases isIndecomposable_iff.mp hf J with ⟨_, hJc⟩ | ⟨hnot, _⟩
  · exact hJc
  · exact absurd hJ hnot

/-- If `f` is indecomposable and `Jᶜ ∉ factoringSets f`, then `J ∈ factoringSets f`. -/
theorem mem_of_compl_notMem_of_isIndecomposable {f : A ↪[L] ∀ i, B i}
    (hf : IsIndecomposable f) {J : Set I} (hJc : Jᶜ ∉ factoringSets f) :
    J ∈ factoringSets f := by
  rcases isIndecomposable_iff.mp hf J with ⟨hJ, _⟩ | ⟨_, hc⟩
  · exact hJ
  · exact absurd hc hJc

/-- For an indecomposable embedding `f`, `Jᶜ ∈ factoringSets f` if and only if
`J ∉ factoringSets f`. -/
theorem compl_mem_iff_notMem_of_isIndecomposable {f : A ↪[L] ∀ i, B i}
    (hf : IsIndecomposable f) (J : Set I) :
    Jᶜ ∈ factoringSets f ↔ J ∉ factoringSets f :=
  ⟨fun hJc hJ ↦ not_mem_compl_of_isIndecomposable hf hJ hJc,
    fun hJ ↦ (mem_or_compl_mem_of_isIndecomposable hf J).resolve_left hJ⟩

/-- When `A` is finitely subdirectly irreducible, an embedding `f : A ↪[L] ∀ i, B i` is
indecomposable if and only if it is not decomposable. -/
theorem isIndecomposable_iff_not_isDecomposable (f : A ↪[L] ∀ i, B i)
    (hA : IsFinitelySubdirectlyIrreducible L A) :
    IsIndecomposable f ↔ ¬ IsDecomposable f := by
  refine ⟨not_isDecomposable_of_isIndecomposable, fun hnot ↦ ?_⟩
  rw [isIndecomposable_iff]
  intro J
  rcases mem_or_compl_mem_factoringSets hA f J with hJ | hJc
  · exact Or.inl ⟨hJ, fun hJc ↦ hnot (isDecomposable_iff.mpr ⟨J, hJ, hJc⟩)⟩
  · exact Or.inr ⟨fun hJ ↦ hnot (isDecomposable_iff.mpr ⟨J, hJ, hJc⟩), hJc⟩

end Decomposability

section Doubling

/-- The diagonal embedding `A ↪[L] ∀ b : Bool, bif b then A else A` obtained by composing
`Embedding.diag L A` with `Equiv.prodEquivPiBool` is decomposable (witnessed by `{true}`). -/
theorem isDecomposable_diag_piBool {L : Language.{u, v}} {A : Type wA} [L.Structure A] :
    IsDecomposable ((Equiv.prodEquivPiBool (L := L)).toEmbedding.comp (Embedding.diag L A)) := by
  rw [isDecomposable_iff]
  refine ⟨{true}, ?_, ?_⟩ <;> rw [mem_factoringSets_iff_coords]
  · exact ⟨fun _ _ h ↦ h true rfl, fun r x h ↦ h true rfl⟩
  · exact ⟨fun _ _ h ↦ h false (by simp), fun r x h ↦ h false (by simp)⟩

/-- The `Bool`-indexed diagonal embedding `Embedding.piDiag L Bool A : A ↪[L] (Bool → A)` is
decomposable (witnessed by `{true}`). -/
theorem isDecomposable_piDiag_bool {L : Language.{u, v}} {A : Type wA} [L.Structure A] :
    IsDecomposable (Embedding.piDiag L Bool A) := by
  rw [isDecomposable_iff]
  refine ⟨{true}, ?_, ?_⟩ <;> rw [mem_factoringSets_iff_coords]
  · exact ⟨fun _ _ h ↦ h true rfl, fun r x h ↦ h true rfl⟩
  · exact ⟨fun _ _ h ↦ h false (by simp), fun r x h ↦ h false (by simp)⟩

variable {L : Language.{u, v}} {A : Type wA} {I : Type w'} {B : I → Type wB}
  [L.Structure A] [∀ i, L.Structure (B i)]

/-- Every doubled embedding `doubleSumEmbedding f` is decomposable (witnessed by
`Set.range Sum.inl`). -/
theorem isDecomposable_doubleSumEmbedding (f : A ↪[L] ∀ i, B i) :
    IsDecomposable (doubleSumEmbedding f) := by
  rw [isDecomposable_iff]
  refine ⟨Set.range Sum.inl, ?_, ?_⟩
  · rw [mem_factoringSets_iff_coords]
    refine ⟨fun a₁ a₂ ha ↦ f.injective (funext fun i ↦ ?_),
      fun {n} r x hx ↦ (f.map_rel r x).mp ((pi_relMap r _).mpr fun i ↦ ?_)⟩
    · have h := ha (.inl i) ⟨i, rfl⟩
      simp only [doubleSumEmbedding_apply_inl] at h
      exact h
    · have h := hx (.inl i) ⟨i, rfl⟩
      simp only [doubleSumEmbedding_apply_inl] at h
      exact h
  · rw [mem_factoringSets_iff_coords]
    refine ⟨fun a₁ a₂ ha ↦ f.injective (funext fun i ↦ ?_),
      fun {n} r x hx ↦ (f.map_rel r x).mp ((pi_relMap r _).mpr fun i ↦ ?_)⟩
    · have hmem : (.inr i : I ⊕ I) ∈ (Set.range Sum.inl)ᶜ := by simp
      have h := ha (.inr i) hmem
      simp only [doubleSumEmbedding_apply_inr] at h
      exact h
    · have hmem : (.inr i : I ⊕ I) ∈ (Set.range Sum.inl)ᶜ := by simp
      have h := hx (.inr i) hmem
      simp only [doubleSumEmbedding_apply_inr] at h
      exact h

/-- The `Bool`-indexed doubled embedding
`(Equiv.prodEquivPiBool (L := L)).toEmbedding.comp ((f.prodMap f).comp (Embedding.diag L A))`
is decomposable (witnessed by `{true}`). -/
theorem isDecomposable_doubleProdEmbedding (f : A ↪[L] ∀ i, B i) :
    IsDecomposable
      ((Equiv.prodEquivPiBool (L := L)).toEmbedding.comp
        ((f.prodMap f).comp (Embedding.diag L A))) := by
  rw [isDecomposable_iff]
  refine ⟨{true}, ?_, ?_⟩ <;> rw [mem_factoringSets_iff_coords]
  · refine ⟨fun a₁ a₂ h ↦ f.injective (h true rfl),
      fun {n} r x h ↦ (f.map_rel r x).mp (h true rfl)⟩
  · refine ⟨fun a₁ a₂ h ↦ f.injective (h false (by simp)),
      fun {n} r x h ↦ (f.map_rel r x).mp (h false (by simp))⟩

/-- **Diagonal factorization of decomposable embeddings**: every decomposable embedding
`f : A ↪[L] ∀ i, B i` factors through the diagonal embedding `Embedding.diag L A` via some
`L`-embedding `g : A × A ↪[L] ∀ i, B i`. -/
theorem exists_comp_diag_of_isDecomposable {f : A ↪[L] ∀ i, B i} (hf : IsDecomposable f) :
    ∃ g : A × A ↪[L] ∀ i, B i, g.comp (Embedding.diag L A) = f := by
  rcases isDecomposable_iff.mp hf with ⟨J, hJ, hJc⟩
  obtain ⟨fJ, hfJ⟩ := mem_factoringSets_iff.mp hJ
  obtain ⟨fJc, hfJc⟩ := mem_factoringSets_iff.mp hJc
  refine ⟨(prodPiCompl L B J).toEmbedding.comp (fJ.prodMap fJc), ?_⟩
  ext a i
  by_cases hi : i ∈ J
  · simp only [Embedding.comp_apply, Embedding.diag_apply, Embedding.prodMap_apply]
    change prodPiCompl L B J (fJ a, fJc a) i = f a i
    rw [prodPiCompl_apply_of_mem J _ hi]
    simpa only [Hom.comp_apply, Embedding.coe_toHom, projSub_apply] using
      congr_fun (DFunLike.congr_fun hfJ a) ⟨i, hi⟩
  · simp only [Embedding.comp_apply, Embedding.diag_apply, Embedding.prodMap_apply]
    change prodPiCompl L B J (fJ a, fJc a) i = f a i
    rw [prodPiCompl_apply_of_notMem J _ hi]
    simpa only [Hom.comp_apply, Embedding.coe_toHom, projSub_apply] using
      congr_fun (DFunLike.congr_fun hfJc a) ⟨i, hi⟩

end Doubling

/-! ### Thinning to an Indecomposable Subproduct Embedding -/

section Thinning

private lemma isIndecomposable_projSub_univ {L : Language.{u, v}} {A : Type wA}
    {I : Type w'} {B : I → Type wB} [L.Structure A] [∀ i, L.Structure (B i)]
    {f : A ↪[L] ∀ i, B i} (hf : IsIndecomposable f)
    {fU : A ↪[L] ∀ j : (Set.univ : Set I), B j.1}
    (hfU : fU.toHom = (projSub L B Set.univ).comp f.toHom) :
    IsIndecomposable fU := by
  rw [isIndecomposable_iff]
  intro K
  have hmem : K ∈ factoringSets fU ↔ (Subtype.val '' K) ∈ factoringSets f :=
    mem_factoringSets_projSub_iff hfU
  have hcompl : Kᶜ ∈ factoringSets fU ↔ (Subtype.val '' K)ᶜ ∈ factoringSets f := by
    rw [mem_factoringSets_projSub_diff_iff hfU, Set.compl_eq_univ_sdiff]
  rw [hmem, hcompl]
  exact isIndecomposable_iff.mp hf (Subtype.val '' K)

/-- If `A` is finitely subdirectly irreducible and `J₀ : Set I` is minimal among subsets
`J : Set I` satisfying `J ∈ factoringSets f ∧ Jᶜ ∈ factoringSets f`, then any subproduct factor
`fJ₀ : A ↪[L] ∀ j : J₀, B j.1` with `fJ₀.toHom = (projSub L B J₀).comp f.toHom` is
indecomposable. -/
theorem isIndecomposable_projSub_of_minimal
    {L : Language.{u, v}} {A : Type wA} [L.Structure A]
    (hA : IsFinitelySubdirectlyIrreducible L A)
    {I : Type w'} {B : I → Type wB} [∀ i, L.Structure (B i)]
    {f : A ↪[L] ∀ i, B i} {J₀ : Set I}
    (hmin : Minimal (fun J : Set I ↦ J ∈ factoringSets f ∧ Jᶜ ∈ factoringSets f) J₀)
    {fJ₀ : A ↪[L] ∀ j : J₀, B j.1}
    (hfJ₀ : fJ₀.toHom = (projSub L B J₀).comp f.toHom) :
    IsIndecomposable fJ₀ := by
  rw [isIndecomposable_iff_not_isDecomposable fJ₀ hA, isDecomposable_iff]
  rintro ⟨K, hK, hKc⟩
  let J : Set I := Subtype.val '' K
  have hJ_sub : J ⊆ J₀ := Subtype.coe_image_subset J₀ K
  have hJ_mem : J ∈ factoringSets f := (mem_factoringSets_projSub_iff hfJ₀).mp hK
  have hdiff_mem : J₀ \ J ∈ factoringSets f :=
    (mem_factoringSets_projSub_diff_iff hfJ₀).mp hKc
  have hJc_mem : Jᶜ ∈ factoringSets f :=
    mem_factoringSets_of_subset hdiff_mem fun _ hx ↦ hx.2
  have hJ₀_sub : J₀ ⊆ J := hmin.le_of_le ⟨hJ_mem, hJc_mem⟩ hJ_sub
  rw [Set.sdiff_eq_empty.mpr hJ₀_sub] at hdiff_mem
  exact not_empty_mem_factoringSets_of_fsi hA f hdiff_mem

/-- **Thinning to an indecomposable subproduct embedding**: if `A` is finitely subdirectly
irreducible and `f : A ↪[L] ∀ i, B i` is an embedding such that the intersection of every nonempty
descending chain in `factoringSets f` lies in `factoringSets f`, then there exist `J : Set I` and
an indecomposable embedding `fJ : A ↪[L] ∀ j : J, B j.1` satisfying
`fJ.toHom = (projSub L B J).comp f.toHom`. -/
theorem exists_subset_isIndecomposable_projSub
    {L : Language.{u, v}} {A : Type wA} [L.Structure A]
    (hA : IsFinitelySubdirectlyIrreducible L A)
    {I : Type w'} {B : I → Type wB} [∀ i, L.Structure (B i)]
    (f : A ↪[L] ∀ i, B i)
    (hchain : ∀ C : Set (Set I), C.Nonempty → C ⊆ factoringSets f → IsChain (· ⊇ ·) C →
      ⋂₀ C ∈ factoringSets f) :
    ∃ (J : Set I) (fJ : A ↪[L] ∀ j : J, B j.1),
      fJ.toHom = (projSub L B J).comp f.toHom ∧ IsIndecomposable fJ := by
  let S : Set (Set I) := {J : Set I | J ∈ factoringSets f ∧ Jᶜ ∈ factoringSets f}
  by_cases hS : S.Nonempty
  · obtain ⟨J₁, hJ₁⟩ := hS
    have hZorn : ∀ c ⊆ S, IsChain (· ⊆ ·) c → ∃ lb ∈ S, ∀ s ∈ c, lb ⊆ s := by
      intro c hcS hc_chain
      by_cases hne : c.Nonempty
      · refine ⟨⋂₀ c, ⟨?_, ?_⟩, fun _ hs ↦ Set.sInter_subset_of_mem hs⟩
        · exact hchain c hne (hcS.trans fun _ h ↦ h.1) hc_chain.symm
        · obtain ⟨K, hKc⟩ := hne
          exact mem_factoringSets_of_subset (hcS hKc).2
            (Set.compl_subset_compl.mpr (Set.sInter_subset_of_mem hKc))
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        subst hne
        exact ⟨J₁, hJ₁, fun _ hs ↦ False.elim hs⟩
    obtain ⟨J₀, hmin⟩ := zorn_superset S hZorn
    obtain ⟨fJ₀, hfJ₀⟩ := mem_factoringSets_iff.mp hmin.prop.1
    exact ⟨J₀, fJ₀, hfJ₀, isIndecomposable_projSub_of_minimal hA hmin hfJ₀⟩
  · have hf_indec : IsIndecomposable f := by
      rw [isIndecomposable_iff_not_isDecomposable f hA, isDecomposable_iff]
      rintro ⟨J, hJ, hJc⟩
      exact hS ⟨J, hJ, hJc⟩
    refine ⟨Set.univ, (piUniv L B).symm.toEmbedding.comp f, ?_, ?_⟩
    · rw [Embedding.comp_toHom, Equiv.toEmbedding_toHom, piUniv_symm_toHom]
    · exact isIndecomposable_projSub_univ hf_indec
        (by rw [Embedding.comp_toHom, Equiv.toEmbedding_toHom, piUniv_symm_toHom])

end Thinning

end Papers.arxiv_2211_06633
