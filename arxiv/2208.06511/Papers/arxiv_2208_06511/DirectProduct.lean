module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George M. Bergman, "An elementary result on
   infinite and finite direct sums of modules", arXiv:2208.06511,
   https://arxiv.org/abs/2208.06511. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Artinian.Cogenerated
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Direct Products and Finitely Cogenerated Modules

This module formalizes the direct-product discussion in George M. Bergman's note on infinite and
finite direct sums of modules, building directly on `PaperLib.RingTheory.Finiteness.Cogenerated`:

1. **Direct-product restriction, zero-extension, and projection embeddings**: the 1-to-1 recall
   `Papers.arxiv_2208_06511.exists_finset_pi_comp_injective` of
   `LinearMap.exists_finset_pi_comp_injective`, explicit canonical `R`-linear maps
   `Papers.arxiv_2208_06511.prodPiRestrict` and `Papers.arxiv_2208_06511.prodPiZeroExtend`
   between `B × ∀ i : ι, E i` and `B × ∀ i : s, E i` for `s : Finset ι`, together with
   `Papers.arxiv_2208_06511.exists_finset_prod_pi_comp_injective`, showing that over any semiring
   `R`, an injective linear map from a finitely cogenerated module into `B × ∀ i : ι, E i` stays
   injective after projecting onto `B × ∀ i : s, E i` for some finite `s : Finset ι`.
2. **Chain of embeddings and non-commutativity obstructions**: over any ring `R`, given an
   isomorphism `e : (A × ∀ i : I, C i) ≃ₗ[R] (B × ∀ j : J, D j)` with `A`, `B`, and each `D j`
   finitely cogenerated (with no finiteness assumption on `C i`),
   `Papers.arxiv_2208_06511.exists_finset_chain_injective_of_prod_pi_equiv` constructs finite
   subsets `I₀ : Finset I`, `J₀ : Finset J` making all three canonical Bergman maps injective,
   verified on a nontrivial `ℚ`-module witness
   (`Papers.arxiv_2208_06511.exists_finset_chain_injective_rat_nat`). Two obstruction witnesses
   (`Papers.arxiv_2208_06511.exists_prod_pi_equiv_chain_ne_inl` via an explicit computable shear
   and `Papers.arxiv_2208_06511.exists_prod_pi_equiv_forall_finset_chain_ne` via a functional
   vanishing on finitely supported sequences) demonstrate why successive composites in this chain
   need not agree with the canonical direct-product inclusions—and in fact can fail for *every*
   choice of finite subsets `I₀, J₀`.
3. **Failure of finite generation in infinite direct products**: over any division ring (in
   particular any field) `k`, `Papers.arxiv_2208_06511.exists_one_dim_submodule_not_le_finite_pi`
   refines `Module.exists_fg_submodule_not_le_finite_pi` by exhibiting a `1`-dimensional subspace of
   `ℕ → k` not contained in any finite subproduct.
4. **Open direct-product finite-summand question and division-ring resolution**:
   `Papers.arxiv_2208_06511.DirectProductFiniteSummandProp` and
   `Papers.arxiv_2208_06511.DirectProductQuestion` formalize the open direct-product analog for
   finitely cogenerated modules, and
   `Papers.arxiv_2208_06511.directProductFiniteSummandProp_of_divisionRing` (using
   `Papers.arxiv_2208_06511.finite_of_isFinitelyCogenerated_divisionRing`) proves it
   unconditionally over every division ring.

## Main declarations

- `Papers.arxiv_2208_06511.exists_finset_pi_comp_injective`: 1-to-1 recall of
  `LinearMap.exists_finset_pi_comp_injective` for finite-subproduct projection embeddings.
- `Papers.arxiv_2208_06511.prodPiRestrict`, `Papers.arxiv_2208_06511.prodPiZeroExtend`,
  `Papers.arxiv_2208_06511.prodPiRestrict_comp_prodPiZeroExtend`,
  `Papers.arxiv_2208_06511.prodPiZeroExtend_injective`,
  `Papers.arxiv_2208_06511.prodPiRestrict_surjective`: canonical restriction and zero-extension
  linear maps on direct products `B × ∀ i : ι, E i`.
- `Papers.arxiv_2208_06511.exists_finset_prod_pi_comp_injective`: finite-subproduct projection
  embedding keeping the distinguished factor `B`.
- `Papers.arxiv_2208_06511.exists_finset_chain_injective_of_prod_pi_equiv`,
  `Papers.arxiv_2208_06511.exists_finset_chain_injective_rat_nat`: Bergman's three-step chain of
  embeddings for isomorphic direct products of modules and its nontrivial `ℚ`-module witness.
- `Papers.arxiv_2208_06511.exists_prod_pi_equiv_chain_ne_inl`,
  `Papers.arxiv_2208_06511.exists_prod_pi_equiv_forall_finset_chain_ne`: concrete and universal
  non-commutativity obstruction witnesses for successive composites in the chain.
- `Papers.arxiv_2208_06511.exists_one_dim_submodule_not_le_finite_pi`: one-dimensional subspace of
  `ℕ → k` not contained in any finite subproduct over any division ring `k`.
- `Papers.arxiv_2208_06511.DirectProductFiniteSummandProp`,
  `Papers.arxiv_2208_06511.DirectProductQuestion`,
  `Papers.arxiv_2208_06511.finite_of_isFinitelyCogenerated_divisionRing`,
  `Papers.arxiv_2208_06511.directProductFiniteSummandProp_of_divisionRing`: the open
  direct-product question and its affirmative resolution over division rings.

## Source correspondence

- `main.tex`:
  - : `Papers.arxiv_2208_06511.DirectProductFiniteSummandProp`,
    `Papers.arxiv_2208_06511.DirectProductQuestion`,
    `Papers.arxiv_2208_06511.directProductFiniteSummandProp_of_divisionRing`.
  - Lines 420–426 (failure of finite generation in infinite direct products):
    `Papers.arxiv_2208_06511.exists_one_dim_submodule_not_le_finite_pi` (complementing
    `Module.exists_fg_submodule_not_le_finite_pi` and
    `Module.exists_fg_submodule_not_finite_support_pi`).
  - Lines 432–435 (finite-subproduct projection embedding for finitely cogenerated modules):
    `Papers.arxiv_2208_06511.exists_finset_pi_comp_injective` (recalling
    `LinearMap.exists_finset_pi_comp_injective`).
  -  and : `Papers.arxiv_2208_06511.prodPiRestrict`,
    `Papers.arxiv_2208_06511.prodPiZeroExtend`,
    `Papers.arxiv_2208_06511.exists_finset_prod_pi_comp_injective`,
    `Papers.arxiv_2208_06511.exists_finset_chain_injective_of_prod_pi_equiv`,
    `Papers.arxiv_2208_06511.exists_finset_chain_injective_rat_nat`.
  - Lines 455–459 (non-commutativity obstruction for successive composites in
    ): `Papers.arxiv_2208_06511.exists_prod_pi_equiv_chain_ne_inl`,
    `Papers.arxiv_2208_06511.exists_prod_pi_equiv_forall_finset_chain_ne`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_06511

open PaperLib

section ProjectionRecall

/-- Over a semiring `R`, any injective `R`-linear map `f : A →ₗ[R] ∀ i : ι, E i` from a finitely
cogenerated `R`-module `A` (between additive commutative groups) remains injective after projecting
onto some finite subset `s : Finset ι` of coordinates. -/
theorem exists_finset_pi_comp_injective {R A ι : Type*} {E : ι → Type*}
    [Semiring R] [AddCommGroup A] [Module R A]
    [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)]
    [Module.IsFinitelyCogenerated R A] (f : A →ₗ[R] ∀ i : ι, E i)
    (hf : Function.Injective f) :
    ∃ s : Finset ι, Function.Injective (fun a (i : s) ↦ f a i) :=
  LinearMap.exists_finset_pi_comp_injective f hf

end ProjectionRecall

section ProdPiMaps

variable (R : Type*) (B : Type*) {ι : Type*} (E : ι → Type*)
variable [Semiring R] [AddCommMonoid B] [Module R B]
variable [∀ i, AddCommMonoid (E i)] [∀ i, Module R (E i)]

/-- Canonical `R`-linear projection from `B × ∀ i : ι, E i` onto the finite subproduct
`B × ∀ i : s, E i`, retaining the factor `B` and the coordinates indexed by `s : Finset ι`. -/
def prodPiRestrict (s : Finset ι) : (B × ∀ i : ι, E i) →ₗ[R] (B × ∀ i : s, E i) where
  toFun x := (x.1, fun i ↦ x.2 i.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Explicit definitional formula for `prodPiRestrict`. -/
theorem prodPiRestrict_def (s : Finset ι) (x : B × ∀ i : ι, E i) :
    prodPiRestrict R B E s x = (x.1, fun i : s ↦ x.2 i.1) := by
  unfold prodPiRestrict
  rfl

@[simp, grind =]
theorem prodPiRestrict_apply (s : Finset ι) (x : B × ∀ i : ι, E i) :
    prodPiRestrict R B E s x = (x.1, fun i : s ↦ x.2 i.1) :=
  prodPiRestrict_def R B E s x

/-- Canonical `R`-linear zero-extension embedding from `B × ∀ i : s, E i` into `B × ∀ i : ι, E i`,
retaining the factor `B` and the coordinates indexed by `s : Finset ι` and setting all coordinates
outside `s` to `0`. -/
noncomputable def prodPiZeroExtend (s : Finset ι) :
    (B × ∀ i : s, E i) →ₗ[R] (B × ∀ i : ι, E i) where
  toFun x :=
    (x.1, fun i ↦ @dite _ (i ∈ s) (Classical.propDecidable _) (fun hi ↦ x.2 ⟨i, hi⟩) (fun _ ↦ 0))
  map_add' x y := by
    ext
    · rfl
    · rename_i i
      by_cases hi : i ∈ s <;> simp [hi]
  map_smul' r x := by
    ext
    · rfl
    · rename_i i
      by_cases hi : i ∈ s <;> simp [hi]

/-- Explicit definitional formula for `prodPiZeroExtend`. -/
theorem prodPiZeroExtend_def (s : Finset ι) (x : B × ∀ i : s, E i) :
    prodPiZeroExtend R B E s x =
      (x.1, fun i ↦ @dite _ (i ∈ s) (Classical.propDecidable _)
        (fun hi ↦ x.2 ⟨i, hi⟩) (fun _ ↦ 0)) := by
  unfold prodPiZeroExtend
  rfl

@[simp, grind =]
theorem prodPiZeroExtend_fst (s : Finset ι) (x : B × ∀ i : s, E i) :
    (prodPiZeroExtend R B E s x).1 = x.1 := by
  simp [prodPiZeroExtend_def]

@[simp, grind =]
theorem prodPiZeroExtend_snd_of_mem (s : Finset ι) (x : B × ∀ i : s, E i) {i : ι} (hi : i ∈ s) :
    (prodPiZeroExtend R B E s x).2 i = x.2 ⟨i, hi⟩ := by
  simp [prodPiZeroExtend_def, hi]

@[simp, grind =]
theorem prodPiZeroExtend_snd_of_notMem (s : Finset ι) (x : B × ∀ i : s, E i) {i : ι}
    (hi : i ∉ s) : (prodPiZeroExtend R B E s x).2 i = 0 := by
  simp [prodPiZeroExtend_def, hi]

@[simp]
theorem prodPiRestrict_comp_prodPiZeroExtend (s : Finset ι) :
    (prodPiRestrict R B E s).comp (prodPiZeroExtend R B E s) = LinearMap.id := by
  refine LinearMap.ext fun x ↦ Prod.ext rfl (funext fun i ↦ ?_)
  exact prodPiZeroExtend_snd_of_mem R B E s x i.2

/-- Evaluating `prodPiRestrict` after `prodPiZeroExtend` recovers the input. -/
theorem prodPiRestrict_prodPiZeroExtend (s : Finset ι) (x : B × ∀ i : s, E i) :
    prodPiRestrict R B E s (prodPiZeroExtend R B E s x) = x :=
  DFunLike.congr_fun (prodPiRestrict_comp_prodPiZeroExtend R B E s) x

/-- Zero-extension `prodPiZeroExtend` is injective on `B × ∀ i : s, E i`. -/
theorem prodPiZeroExtend_injective (s : Finset ι) :
    Function.Injective (prodPiZeroExtend R B E s) :=
  Function.LeftInverse.injective (prodPiRestrict_prodPiZeroExtend R B E s)

/-- Finite-subproduct restriction `prodPiRestrict` is surjective onto `B × ∀ i : s, E i`. -/
theorem prodPiRestrict_surjective (s : Finset ι) :
    Function.Surjective (prodPiRestrict R B E s) :=
  Function.RightInverse.surjective (prodPiRestrict_prodPiZeroExtend R B E s)

end ProdPiMaps

section ProjectionEmbedding

/-- Over a semiring `R`, any injective `R`-linear map `f : A →ₗ[R] (B × ∀ i : ι, E i)` from a
finitely cogenerated `R`-module `A` (between additive commutative groups in arbitrary universes)
remains injective after projecting onto `B × ∀ i : s, E i` for some finite subset `s : Finset ι`. -/
theorem exists_finset_prod_pi_comp_injective {R A B ι : Type*} {E : ι → Type*}
    [Semiring R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)]
    [Module.IsFinitelyCogenerated R A] (f : A →ₗ[R] (B × ∀ i : ι, E i))
    (hf : Function.Injective f) :
    ∃ s : Finset ι, Function.Injective ((prodPiRestrict R B E s).comp f) := by
  let N : Option ι → Submodule R A
    | none => LinearMap.ker ((LinearMap.fst R B (∀ i : ι, E i)).comp f)
    | some i => LinearMap.ker (((LinearMap.proj i).comp (LinearMap.snd R B (∀ i : ι, E i))).comp f)
  have hker : ⨅ o : Option ι, N o = ⊥ := by
    refine le_bot_iff.mp fun a ha ↦ ?_
    have hfst : (f a).1 = 0 :=
      (LinearMap.mem_ker).mp ((Submodule.mem_iInf _).mp ha none)
    have hsnd : (f a).2 = 0 :=
      funext fun i ↦ (LinearMap.mem_ker).mp ((Submodule.mem_iInf _).mp ha (some i))
    have hfa : f a = 0 := Prod.ext hfst hsnd
    exact hf (hfa.trans (map_zero f).symm)
  obtain ⟨F, hF⟩ := Module.IsFinitelyCogenerated.exists_finset_iInf_eq_bot N hker
  refine ⟨F.eraseNone, fun a b hab ↦ ?_⟩
  have hsub : a - b ∈ ⨅ o ∈ F, N o := by
    refine (Submodule.mem_iInf _).mpr fun o ↦ (Submodule.mem_iInf _).mpr fun ho ↦ ?_
    cases o with
    | none =>
      have h1 : (f a).1 = (f b).1 := by
        simpa using congrArg Prod.fst hab
      simp [N, h1]
    | some i =>
      have hi : i ∈ F.eraseNone := Finset.mem_eraseNone.mpr ho
      have h2 : (f a).2 i = (f b).2 i := by
        simpa using congrFun (congrArg Prod.snd hab) ⟨i, hi⟩
      simp [N, h2]
  rw [hF] at hsub
  exact sub_eq_zero.mp ((Submodule.mem_bot R).mp hsub)

end ProjectionEmbedding

section ChainOfEmbeddings

/-- Over a ring `R`, given an `R`-linear equivalence
`e : (A × ∀ i : I, C i) ≃ₗ[R] (B × ∀ j : J, D j)` between additive commutative groups in arbitrary
universes such that `A`, `B`, and each `D j` are finitely cogenerated (with no finiteness
assumption on `C i`), there exist finite subsets `I₀ : Finset I` and `J₀ : Finset J` such that the
three canonical maps
- `A →ₗ[R] (B × ∀ j : J₀, D j)` (projecting `e ∘ LinearMap.inl`),
- `(B × ∀ j : J₀, D j) →ₗ[R] (A × ∀ i : I₀, C i)` (projecting `e.symm ∘ prodPiZeroExtend`),
- `(A × ∀ i : I₀, C i) →ₗ[R] (B × ∀ j : J, D j)` (composing `e ∘ prodPiZeroExtend`),
are all injective. -/
theorem exists_finset_chain_injective_of_prod_pi_equiv
    {R A B I J : Type*} {C : I → Type*} {D : J → Type*}
    [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
    [∀ j, AddCommGroup (D j)] [∀ j, Module R (D j)]
    [Module.IsFinitelyCogenerated R A] [Module.IsFinitelyCogenerated R B]
    [∀ j, Module.IsFinitelyCogenerated R (D j)]
    (e : (A × ∀ i : I, C i) ≃ₗ[R] (B × ∀ j : J, D j)) :
    ∃ (I₀ : Finset I) (J₀ : Finset J),
      Function.Injective
        ((prodPiRestrict R B D J₀).comp
          (e.toLinearMap.comp (LinearMap.inl R A (∀ i : I, C i)))) ∧
      Function.Injective
        ((prodPiRestrict R A C I₀).comp
          (e.symm.toLinearMap.comp (prodPiZeroExtend R B D J₀))) ∧
      Function.Injective
        (e.toLinearMap.comp (prodPiZeroExtend R A C I₀)) := by
  have hg₁ : Function.Injective (e.toLinearMap.comp (LinearMap.inl R A (∀ i : I, C i))) :=
    e.injective.comp LinearMap.inl_injective
  obtain ⟨J₀, hf₁⟩ := exists_finset_prod_pi_comp_injective
    (e.toLinearMap.comp (LinearMap.inl R A (∀ i : I, C i))) hg₁
  have hg₂ : Function.Injective (e.symm.toLinearMap.comp (prodPiZeroExtend R B D J₀)) :=
    e.symm.injective.comp (prodPiZeroExtend_injective R B D J₀)
  obtain ⟨I₀, hf₂⟩ := exists_finset_prod_pi_comp_injective
    (e.symm.toLinearMap.comp (prodPiZeroExtend R B D J₀)) hg₂
  exact ⟨I₀, J₀, hf₁, hf₂, e.injective.comp (prodPiZeroExtend_injective R A C I₀)⟩

end ChainOfEmbeddings

section ObstructionWitnesses

private def diagShearRatNat : (ℚ × (ℕ → ℚ)) ≃ₗ[ℚ] (ℚ × (ℕ → ℚ)) where
  toFun x := (x.1, fun n ↦ x.2 n + x.1)
  invFun y := (y.1, fun n ↦ y.2 n - y.1)
  map_add' x y := by
    ext
    · rfl
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      ring
  map_smul' r x := by
    ext
    · rfl
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring
  left_inv x := by
    ext
    · rfl
    · simp
  right_inv y := by
    ext
    · rfl
    · simp

/-- Active non-vacuity witness: the hypotheses of
`exists_finset_chain_injective_of_prod_pi_equiv` are jointly satisfiable on the nontrivial infinite
direct-product equivalence `(ℚ × (ℕ → ℚ)) ≃ₗ[ℚ] (ℚ × (ℕ → ℚ))` with constant factors `ℚ`, yielding
finite index sets `I₀, J₀ : Finset ℕ` whose three canonical maps are injective. -/
theorem exists_finset_chain_injective_rat_nat :
    ∃ (e : (ℚ × (ℕ → ℚ)) ≃ₗ[ℚ] (ℚ × (ℕ → ℚ))) (I₀ J₀ : Finset ℕ),
      Module.IsFinitelyCogenerated ℚ ℚ ∧
      (∀ n : ℕ, Module.IsFinitelyCogenerated ℚ ((fun _ : ℕ ↦ ℚ) n)) ∧
      Function.Injective
        ((prodPiRestrict ℚ ℚ (fun _ : ℕ ↦ ℚ) J₀).comp
          (e.toLinearMap.comp (LinearMap.inl ℚ ℚ (ℕ → ℚ)))) ∧
      Function.Injective
        ((prodPiRestrict ℚ ℚ (fun _ : ℕ ↦ ℚ) I₀).comp
          (e.symm.toLinearMap.comp (prodPiZeroExtend ℚ ℚ (fun _ : ℕ ↦ ℚ) J₀))) ∧
      Function.Injective
        (e.toLinearMap.comp (prodPiZeroExtend ℚ ℚ (fun _ : ℕ ↦ ℚ) I₀)) := by
  obtain ⟨I₀, J₀, hf₁, hf₂, hf₃⟩ :=
    exists_finset_chain_injective_of_prod_pi_equiv
      (R := ℚ) (A := ℚ) (B := ℚ) (I := ℕ) (J := ℕ)
      (C := fun _ ↦ ℚ) (D := fun _ ↦ ℚ) diagShearRatNat
  exact ⟨diagShearRatNat, I₀, J₀, inferInstance, fun _ ↦ inferInstance, hf₁, hf₂, hf₃⟩

/-- Concrete non-commutativity obstruction witness: there exist an explicit `ℚ`-linear equivalence
`e : (ℚ × (ℕ → ℚ)) ≃ₗ[ℚ] (ℚ × (ℕ → ℚ))` and finite subsets `I₀, J₀ : Finset ℕ` for which all three
canonical maps in the chain are injective, yet the composite of the first two maps differs from
the canonical direct-product inclusion `LinearMap.inl ℚ ℚ (∀ _ : I₀, ℚ)` because zeroing out the
coordinates outside `J₀` shifts the `I₀`-coordinates under `e.symm`. -/
theorem exists_prod_pi_equiv_chain_ne_inl :
    ∃ (e : (ℚ × (ℕ → ℚ)) ≃ₗ[ℚ] (ℚ × (ℕ → ℚ))) (I₀ J₀ : Finset ℕ),
      Function.Injective
        ((prodPiRestrict ℚ ℚ (fun _ : ℕ ↦ ℚ) J₀).comp
          (e.toLinearMap.comp (LinearMap.inl ℚ ℚ (ℕ → ℚ)))) ∧
      Function.Injective
        ((prodPiRestrict ℚ ℚ (fun _ : ℕ ↦ ℚ) I₀).comp
          (e.symm.toLinearMap.comp (prodPiZeroExtend ℚ ℚ (fun _ : ℕ ↦ ℚ) J₀))) ∧
      Function.Injective
        (e.toLinearMap.comp (prodPiZeroExtend ℚ ℚ (fun _ : ℕ ↦ ℚ) I₀)) ∧
      ((prodPiRestrict ℚ ℚ (fun _ : ℕ ↦ ℚ) I₀).comp
        (e.symm.toLinearMap.comp (prodPiZeroExtend ℚ ℚ (fun _ : ℕ ↦ ℚ) J₀))).comp
        ((prodPiRestrict ℚ ℚ (fun _ : ℕ ↦ ℚ) J₀).comp
          (e.toLinearMap.comp (LinearMap.inl ℚ ℚ (ℕ → ℚ)))) ≠
        LinearMap.inl ℚ ℚ (∀ _ : I₀, ℚ) := by
  refine ⟨diagShearRatNat, {0}, ∅, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    simpa [diagShearRatNat] using congrArg Prod.fst hab
  · intro x y hxy
    ext
    · simpa [diagShearRatNat] using congrArg Prod.fst hxy
    · rename_i j
      exact (Finset.notMem_empty j.1 j.2).elim
  · exact diagShearRatNat.injective.comp (prodPiZeroExtend_injective ℚ ℚ (fun _ : ℕ ↦ ℚ) {0})
  · intro heq
    have h1 := DFunLike.congr_fun heq (1 : ℚ)
    have h0 := congrFun (congrArg Prod.snd h1) ⟨0, Finset.mem_singleton_self 0⟩
    simp [diagShearRatNat] at h0

private theorem exists_functional_vanishing_on_finset_support_rat :
    ∃ φ : (ℕ → ℚ) →ₗ[ℚ] ℚ,
      φ (fun _ ↦ 1) = 1 ∧
      ∀ (s : Finset ℕ) (x : ℕ → ℚ), (∀ n, n ∉ s → x n = 0) → φ x = 0 := by
  let W : Submodule ℚ (ℕ → ℚ) :=
    ⨆ n : ℕ, LinearMap.range (LinearMap.single ℚ (fun _ : ℕ ↦ ℚ) n)
  let c : ℕ → ℚ := fun _ ↦ 1
  have hcW : c ∉ W := by
    intro hc
    have hW_mem : ∀ x ∈ W, ∃ s : Finset ℕ, ∀ n, n ∉ s → x n = 0 := by
      intro x hx
      refine Submodule.iSup_induction (p := fun n ↦ LinearMap.range (LinearMap.single ℚ
        (fun _ : ℕ ↦ ℚ) n)) (motive := fun y ↦ ∃ s : Finset ℕ, ∀ n, n ∉ s → y n = 0)
        hx ?_ ?_ ?_
      · rintro n y ⟨r, rfl⟩
        refine ⟨{n}, fun m hm ↦ ?_⟩
        exact Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℚ) (Finset.notMem_singleton.mp hm) r
      · exact ⟨∅, fun _ _ ↦ rfl⟩
      · rintro y z ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
        refine ⟨s₁ ∪ s₂, fun n hn ↦ ?_⟩
        rw [Finset.mem_union, not_or] at hn
        simp [hs₁ n hn.1, hs₂ n hn.2]
    obtain ⟨s, hs⟩ := hW_mem c hc
    let m : ℕ := s.sup _root_.id + 1
    have hm : m ∉ s := fun hms ↦ by
      have hle : m ≤ s.sup _root_.id := Finset.le_sup (f := _root_.id) hms
      omega
    exact one_ne_zero (hs m hm)
  let q : (ℕ → ℚ) ⧸ W := Submodule.Quotient.mk c
  have hq0 : q ≠ 0 := by
    intro h
    exact hcW ((Submodule.Quotient.mk_eq_zero W).mp h)
  let f : ℚ →ₗ[ℚ] ((ℕ → ℚ) ⧸ W) := LinearMap.toSpanSingleton ℚ ((ℕ → ℚ) ⧸ W) q
  have hfker : LinearMap.ker f = ⊥ := by
    refine le_bot_iff.mp fun r hr ↦ ?_
    have hrq : r • q = 0 := (LinearMap.mem_ker).mp hr
    exact (Submodule.mem_bot ℚ).mpr ((smul_eq_zero.mp hrq).resolve_right hq0)
  obtain ⟨ψ, hψ⟩ := f.exists_leftInverse_of_injective hfker
  refine ⟨ψ.comp W.mkQ, ?_, ?_⟩
  · have hψq : ψ q = 1 := by
      have h := DFunLike.congr_fun hψ (1 : ℚ)
      simpa [f] using h
    exact hψq
  · intro s x hx
    have hxW : x ∈ W := by
      have hsum : ∑ n ∈ s, LinearMap.single ℚ (fun _ : ℕ ↦ ℚ) n (x n) = x := by
        ext m
        rw [Finset.sum_apply]
        by_cases hm : m ∈ s
        · rw [Finset.sum_eq_single m]
          · simp
          · intro n _ hnm
            exact Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℚ) hnm.symm (x n)
          · intro h
            exact (h hm).elim
        · rw [hx m hm]
          refine Finset.sum_eq_zero fun n hn ↦ ?_
          have hne : m ≠ n := fun h ↦ hm (h ▸ hn)
          exact Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℚ) hne (x n)
      rw [← hsum]
      refine Submodule.sum_mem W fun n _ ↦ ?_
      exact Submodule.mem_iSup_of_mem n ⟨x n, rfl⟩
    simp [Submodule.Quotient.mk_eq_zero W |>.mpr hxW]

/-- Universal non-commutativity obstruction witness: there exists a `ℚ`-linear equivalence
`e : (ℚ × (ℕ → ℚ)) ≃ₗ[ℚ] (ℚ × (ℕ → ℚ))` such that for *every* choice of finite subsets
`I₀, J₀ : Finset ℕ` (including those making the three canonical maps injective), neither
successive composite in the chain agrees with the canonical direct-product inclusion. -/
theorem exists_prod_pi_equiv_forall_finset_chain_ne :
    ∃ e : (ℚ × (ℕ → ℚ)) ≃ₗ[ℚ] (ℚ × (ℕ → ℚ)),
      ∀ (I₀ J₀ : Finset ℕ),
        ((prodPiRestrict ℚ ℚ (fun _ : ℕ ↦ ℚ) I₀).comp
          (e.symm.toLinearMap.comp (prodPiZeroExtend ℚ ℚ (fun _ : ℕ ↦ ℚ) J₀))).comp
          ((prodPiRestrict ℚ ℚ (fun _ : ℕ ↦ ℚ) J₀).comp
            (e.toLinearMap.comp (LinearMap.inl ℚ ℚ (ℕ → ℚ)))) ≠
          LinearMap.inl ℚ ℚ (∀ _ : I₀, ℚ) ∧
        (e.toLinearMap.comp (prodPiZeroExtend ℚ ℚ (fun _ : ℕ ↦ ℚ) I₀)).comp
          ((prodPiRestrict ℚ ℚ (fun _ : ℕ ↦ ℚ) I₀).comp
            (e.symm.toLinearMap.comp (prodPiZeroExtend ℚ ℚ (fun _ : ℕ ↦ ℚ) J₀))) ≠
          prodPiZeroExtend ℚ ℚ (fun _ : ℕ ↦ ℚ) J₀ := by
  obtain ⟨φ, hφ1, hφ0⟩ := exists_functional_vanishing_on_finset_support_rat
  let s₂ : (ℚ × (ℕ → ℚ)) ≃ₗ[ℚ] (ℚ × (ℕ → ℚ)) :=
    { toFun := fun y ↦ (y.1 + φ y.2, y.2)
      invFun := fun z ↦ (z.1 - φ z.2, z.2)
      map_add' := fun y₁ y₂ ↦ by
        ext
        · simp only [Prod.fst_add, Prod.snd_add, map_add]
          ring
        · rfl
      map_smul' := fun r y ↦ by
        ext
        · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply]
          ring
        · rfl
      left_inv := fun y ↦ by
        ext
        · simp
        · rfl
      right_inv := fun z ↦ by
        ext
        · simp
        · rfl }
  let e : (ℚ × (ℕ → ℚ)) ≃ₗ[ℚ] (ℚ × (ℕ → ℚ)) := diagShearRatNat.trans s₂
  refine ⟨e, fun I₀ J₀ ↦ ⟨?_, ?_⟩⟩
  · intro heq
    have h1 := congrArg Prod.fst (DFunLike.congr_fun heq (1 : ℚ))
    have he1 : e (1, 0) = (2, fun _ ↦ 1) := by
      ext
      · change (1 : ℚ) + φ (fun _ ↦ 0 + 1) = 2
        have hfun : (fun _ : ℕ ↦ (0 : ℚ) + 1) = fun _ ↦ 1 := by ext; ring
        rw [hfun, hφ1]
        norm_num
      · change (0 : ℚ) + 1 = 1
        ring
    let z : ℚ × (ℕ → ℚ) :=
      prodPiZeroExtend ℚ ℚ (fun _ : ℕ ↦ ℚ) J₀
        (prodPiRestrict ℚ ℚ (fun _ : ℕ ↦ ℚ) J₀ (e (1, 0)))
    have hφz : φ z.2 = 0 := hφ0 J₀ z.2 fun n hn ↦
      prodPiZeroExtend_snd_of_notMem ℚ ℚ (fun _ : ℕ ↦ ℚ) J₀ _ hn
    have hz1 : z.1 = 2 := by
      change (e (1, 0)).1 = 2
      rw [he1]
    have hsymm1 : (e.symm z).1 = 2 := by
      change z.1 - φ z.2 = 2
      rw [hz1, hφz, sub_zero]
    have h1' : (e.symm z).1 = 1 := by
      simpa [z] using h1
    linarith
  · intro heq
    have h1 := congrArg Prod.fst (DFunLike.congr_fun heq ((1 : ℚ), (0 : ∀ _ : J₀, ℚ)))
    let w : ℚ × (ℕ → ℚ) := prodPiZeroExtend ℚ ℚ (fun _ : ℕ ↦ ℚ) J₀ (1, 0)
    have hφw : φ w.2 = 0 := hφ0 J₀ w.2 fun n hn ↦
      prodPiZeroExtend_snd_of_notMem ℚ ℚ (fun _ : ℕ ↦ ℚ) J₀ _ hn
    have hw1 : (e.symm w).1 = 1 := by
      change w.1 - φ w.2 = 1
      simp [w, hφw]
    let u : ℚ × (ℕ → ℚ) :=
      prodPiZeroExtend ℚ ℚ (fun _ : ℕ ↦ ℚ) I₀
        (prodPiRestrict ℚ ℚ (fun _ : ℕ ↦ ℚ) I₀ (e.symm w))
    have hφu : φ u.2 = 0 := hφ0 I₀ u.2 fun n hn ↦
      prodPiZeroExtend_snd_of_notMem ℚ ℚ (fun _ : ℕ ↦ ℚ) I₀ _ hn
    have hu1 : u.1 = 1 := by
      change (e.symm w).1 = 1
      exact hw1
    have heu1 : (e u).1 = 2 := by
      change u.1 + φ (fun n ↦ u.2 n + u.1) = 2
      have hadd : (fun n : ℕ ↦ u.2 n + u.1) = u.2 + (fun _ ↦ 1) := by
        ext n
        simp [hu1]
      rw [hadd, map_add, hφu, hφ1, hu1]
      norm_num
    have h1' : (e u).1 = 1 := by
      simpa [u, w] using h1
    linarith

end ObstructionWitnesses

section InfiniteProductFailure

/-- Over any division ring (in particular, any field) `k`, the infinite direct product `ℕ → k`
contains a `1`-dimensional (and hence finitely generated) subspace that is not contained in any
internal finite subproduct `⨆ i ∈ s, LinearMap.range (LinearMap.single k _ i)`. -/
theorem exists_one_dim_submodule_not_le_finite_pi {k : Type*} [DivisionRing k] :
    ∃ N : Submodule k (ℕ → k),
      Module.finrank k N = 1 ∧ N.FG ∧
        ¬ ∃ s : Finset ℕ,
          N ≤ ⨆ i ∈ (s : Set ℕ), LinearMap.range (LinearMap.single k (fun _ : ℕ ↦ k) i) := by
  let v : ℕ → k := fun _ ↦ 1
  have hv0 : v ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  refine ⟨Submodule.span k {v}, finrank_span_singleton hv0,
    Submodule.fg_span (Set.finite_singleton v), ?_⟩
  rintro ⟨s, hs⟩
  let m : ℕ := s.sup id + 1
  have hm : m ∉ s := fun hms ↦ by
    have hle : m ≤ s.sup id := Finset.le_sup (f := id) hms
    omega
  have hle :
      ⨆ j ∈ (s : Set ℕ), LinearMap.range (LinearMap.single k (fun _ : ℕ ↦ k) j) ≤
        ⨅ j ∈ ({m} : Set ℕ), LinearMap.ker (LinearMap.proj j : (ℕ → k) →ₗ[k] k) :=
    LinearMap.iSup_range_single_le_iInf_ker_proj k (fun _ : ℕ ↦ k) (s : Set ℕ) {m}
      (Set.disjoint_singleton_right.mpr hm)
  have hvker : v ∈ ⨅ j ∈ ({m} : Set ℕ),
      LinearMap.ker (LinearMap.proj j : (ℕ → k) →ₗ[k] k) :=
    hle (hs (Submodule.subset_span rfl))
  have hvm : v m = 0 :=
    (LinearMap.mem_ker).mp ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hvker m) rfl)
  exact one_ne_zero hvm

end InfiniteProductFailure

section DirectProductQuestion

/-- The finitely cogenerated direct-product finite-summand property for a ring `R` (at module
universe `v` and index universe `w`): whenever `(A × ∀ i : I, C i) ≃ₗ[R] (B × ∀ j : J, D j)` with
`A`, `B`, and each `D j` finitely cogenerated, there exist finite subsets `I₀ : Finset I`,
`J₀ : Finset J`, and a direct summand `Y` of `∀ i : I₀, C i` such that
`(A × Y) ≃ₗ[R] (B × ∀ j : J₀, D j)`. -/
def DirectProductFiniteSummandProp.{u, v, w} (R : Type u) [Ring R] : Prop :=
  ∀ (A B : Type v) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (I J : Type w) (C : I → Type v) (D : J → Type v)
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
    [∀ j, AddCommGroup (D j)] [∀ j, Module R (D j)]
    [Module.IsFinitelyCogenerated R A] [Module.IsFinitelyCogenerated R B]
    [∀ j, Module.IsFinitelyCogenerated R (D j)],
    Nonempty ((A × ∀ i : I, C i) ≃ₗ[R] (B × ∀ j : J, D j)) →
      ∃ (I₀ : Finset I) (J₀ : Finset J) (Y Z : Submodule R (∀ i : I₀, C i)),
        IsCompl Y Z ∧ Nonempty ((A × Y) ≃ₗ[R] (B × ∀ j : J₀, D j))

/-- Explicit definitional equality for `DirectProductFiniteSummandProp`. -/
theorem directProductFiniteSummandProp_def.{u, v, w} (R : Type u) [Ring R] :
    DirectProductFiniteSummandProp.{u, v, w} R =
      (∀ (A B : Type v) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
        (I J : Type w) (C : I → Type v) (D : J → Type v)
        [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
        [∀ j, AddCommGroup (D j)] [∀ j, Module R (D j)]
        [Module.IsFinitelyCogenerated R A] [Module.IsFinitelyCogenerated R B]
        [∀ j, Module.IsFinitelyCogenerated R (D j)],
        Nonempty ((A × ∀ i : I, C i) ≃ₗ[R] (B × ∀ j : J, D j)) →
          ∃ (I₀ : Finset I) (J₀ : Finset J) (Y Z : Submodule R (∀ i : I₀, C i)),
            IsCompl Y Z ∧ Nonempty ((A × Y) ≃ₗ[R] (B × ∀ j : J₀, D j))) := by
  unfold DirectProductFiniteSummandProp
  rfl

@[simp, grind =]
theorem directProductFiniteSummandProp_iff.{u, v, w} (R : Type u) [Ring R] :
    DirectProductFiniteSummandProp.{u, v, w} R ↔
      ∀ (A B : Type v) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
        (I J : Type w) (C : I → Type v) (D : J → Type v)
        [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
        [∀ j, AddCommGroup (D j)] [∀ j, Module R (D j)]
        [Module.IsFinitelyCogenerated R A] [Module.IsFinitelyCogenerated R B]
        [∀ j, Module.IsFinitelyCogenerated R (D j)],
        Nonempty ((A × ∀ i : I, C i) ≃ₗ[R] (B × ∀ j : J, D j)) →
          ∃ (I₀ : Finset I) (J₀ : Finset J) (Y Z : Submodule R (∀ i : I₀, C i)),
            IsCompl Y Z ∧ Nonempty ((A × Y) ≃ₗ[R] (B × ∀ j : J₀, D j)) := by
  rw [directProductFiniteSummandProp_def]

/-- The open direct-product finite-summand question across all rings `R : Type u` (at module
universe `v` and index universe `w`): does `DirectProductFiniteSummandProp R` hold for every
associative unital ring `R`? -/
def DirectProductQuestion.{u, v, w} : Prop :=
  ∀ (R : Type u) [Ring R], DirectProductFiniteSummandProp.{u, v, w} R

/-- Explicit definitional equality for `DirectProductQuestion`. -/
theorem directProductQuestion_def.{u, v, w} :
    DirectProductQuestion.{u, v, w} =
      (∀ (R : Type u) [Ring R], DirectProductFiniteSummandProp.{u, v, w} R) := by
  unfold DirectProductQuestion
  rfl

@[simp, grind =]
theorem directProductQuestion_iff.{u, v, w} :
    DirectProductQuestion.{u, v, w} ↔
      ∀ (R : Type u) [Ring R], DirectProductFiniteSummandProp.{u, v, w} R := by
  rw [directProductQuestion_def]

/-- Over any division ring `k`, every finitely cogenerated left `k`-vector space is
finite-dimensional. -/
theorem finite_of_isFinitelyCogenerated_divisionRing {k V : Type*} [DivisionRing k]
    [AddCommGroup V] [Module k V] [Module.IsFinitelyCogenerated k V] :
    Module.Finite k V := by
  classical
  let b := Module.Basis.ofVectorSpace k V
  let κ := Module.Basis.ofVectorSpaceIndex k V
  let N : κ → Submodule k V := fun x ↦ LinearMap.ker ((Finsupp.lapply x).comp b.repr.toLinearMap)
  have hker : ⨅ x : κ, N x = ⊥ := by
    refine le_bot_iff.mp fun v hv ↦ ?_
    have hrepr : b.repr v = 0 := by
      ext x
      exact (LinearMap.mem_ker).mp ((Submodule.mem_iInf _).mp hv x)
    exact (Submodule.mem_bot k).mpr (b.repr.injective (hrepr.trans (map_zero b.repr).symm))
  obtain ⟨F, hF⟩ := Module.IsFinitelyCogenerated.exists_finset_iInf_eq_bot N hker
  have hmem : ∀ y : κ, y ∈ F := by
    intro y
    by_contra hy
    have hby : b y ∈ ⨅ x ∈ F, N x := by
      refine (Submodule.mem_iInf _).mpr fun x ↦ (Submodule.mem_iInf _).mpr fun hx ↦ ?_
      have hne : x ≠ y := fun h ↦ hy (h ▸ hx)
      simp [N, Finsupp.single_eq_of_ne hne]
    rw [hF] at hby
    exact b.ne_zero y ((Submodule.mem_bot k).mp hby)
  have : Fintype κ := ⟨F, hmem⟩
  exact Module.Finite.of_basis b

private lemma exists_inj_fin_of_not_finite {k V : Type*} [DivisionRing k]
    [AddCommGroup V] [Module k V] (hV : ¬ Module.Finite k V) :
    ∀ d : ℕ, ∃ f : (Fin d → k) →ₗ[k] V, Function.Injective f := by
  intro d
  induction d with
  | zero =>
    exact ⟨0, fun x y _ ↦ funext fun i ↦ Fin.elim0 i⟩
  | succ d ih =>
    obtain ⟨g, hg⟩ := ih
    have hrange_ne : LinearMap.range g ≠ ⊤ := by
      intro htop
      have hfin : Module.Finite k (LinearMap.range g) :=
        Module.Finite.equiv (LinearEquiv.ofInjective g hg)
      have htop_fin : Module.Finite k (⊤ : Submodule k V) := htop ▸ hfin
      exact hV (Module.Finite.equiv Submodule.topEquiv)
    obtain ⟨v, hv⟩ : ∃ v : V, v ∉ LinearMap.range g := by
      by_contra hall
      push Not at hall
      exact hrange_ne (eq_top_iff.mpr fun x _ ↦ hall x)
    let f : (Fin (d + 1) → k) →ₗ[k] V :=
      { toFun := fun x ↦ g (fun t ↦ x t.castSucc) + x (Fin.last d) • v
        map_add' := fun x y ↦ by
          simp only [Pi.add_apply, add_smul]
          have hadd : (fun t : Fin d ↦ x t.castSucc + y t.castSucc) =
              (fun t : Fin d ↦ x t.castSucc) + (fun t : Fin d ↦ y t.castSucc) := rfl
          rw [hadd, map_add]
          abel
        map_smul' := fun r x ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]
          have hsmul : (fun t : Fin d ↦ r * x t.castSucc) =
              r • (fun t : Fin d ↦ x t.castSucc) := rfl
          rw [hsmul, map_smul] }
    refine ⟨f, (LinearMap.ker_eq_bot).mp (le_bot_iff.mp fun x hx ↦ ?_)⟩
    have hfx : g (fun t ↦ x t.castSucc) + x (Fin.last d) • v = 0 := (LinearMap.mem_ker).mp hx
    have hlast : x (Fin.last d) = 0 := by
      by_contra hc
      have hv_eq : v = g (-(x (Fin.last d))⁻¹ • (fun t ↦ x t.castSucc)) := by
        rw [map_smul]
        have h1 : x (Fin.last d) • v = -g (fun t ↦ x t.castSucc) := eq_neg_of_add_eq_zero_right hfx
        calc
          v = (x (Fin.last d))⁻¹ • (x (Fin.last d) • v) := by
            rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
          _ = (x (Fin.last d))⁻¹ • (-g (fun t ↦ x t.castSucc)) := by rw [h1]
          _ = -(x (Fin.last d))⁻¹ • g (fun t ↦ x t.castSucc) := by simp
      exact hv ⟨-(x (Fin.last d))⁻¹ • (fun t ↦ x t.castSucc), hv_eq.symm⟩
    have hinit : (fun t : Fin d ↦ x t.castSucc) = 0 := by
      apply hg
      simpa [hlast] using hfx
    rw [Submodule.mem_bot]
    ext i
    refine Fin.lastCases hlast (fun j ↦ congrFun hinit j) i

private lemma infinite_nontrivial_of_not_finite_pi {k ι : Type*} {M : ι → Type*}
    [DivisionRing k] [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
    [∀ i, Module.Finite k (M i)] (hnot : ¬ Module.Finite k (∀ i, M i)) :
    {i : ι | Nontrivial (M i)}.Infinite := by
  classical
  intro hfin
  let s : Finset ι := hfin.toFinset
  let projS : (∀ i : ι, M i) →ₗ[k] (∀ i : s, M i) :=
    { toFun := fun x i ↦ x i.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hbij : Function.Bijective projS := by
    refine ⟨fun x y hxy ↦ funext fun i ↦ ?_, fun y ↦ ?_⟩
    · by_cases hi : i ∈ s
      · exact congrFun hxy ⟨i, hi⟩
      · have hnotnt : ¬ Nontrivial (M i) := by
          simpa [s, Set.Finite.mem_toFinset] using hi
        have : Subsingleton (M i) := not_nontrivial_iff_subsingleton.mp hnotnt
        exact Subsingleton.elim (x i) (y i)
    · refine ⟨fun i ↦ if hi : i ∈ s then y ⟨i, hi⟩ else 0, funext fun i ↦ ?_⟩
      simp [projS, i.2]
  have eS : (∀ i : ι, M i) ≃ₗ[k] (∀ i : s, M i) := LinearEquiv.ofBijective projS hbij
  exact hnot (Module.Finite.equiv eS.symm)

/-- Affirmative resolution of the direct-product finite-summand question over every division ring
(in particular every field) `k`, across arbitrary module and index universes. -/
theorem directProductFiniteSummandProp_of_divisionRing.{u, v, w} (k : Type u) [DivisionRing k] :
    DirectProductFiniteSummandProp.{u, v, w} k := by
  classical
  intro A B _ _ _ _ I J C D _ _ _ _ _ _ _ ⟨e⟩
  have hAfin : Module.Finite k A := finite_of_isFinitelyCogenerated_divisionRing
  have hBfin : Module.Finite k B := finite_of_isFinitelyCogenerated_divisionRing
  have hDfin : ∀ j : J, Module.Finite k (D j) :=
    fun _ ↦ finite_of_isFinitelyCogenerated_divisionRing
  by_cases hCfin : Module.Finite k (∀ i : I, C i)
  · have hRHSfin : Module.Finite k (B × ∀ j : J, D j) := Module.Finite.equiv e
    have hDallFin : Module.Finite k (∀ j : J, D j) :=
      Module.Finite.of_surjective (LinearMap.snd k B (∀ j : J, D j)) Prod.snd_surjective
    have hCfc : Module.IsFinitelyCogenerated k (∀ i : I, C i) :=
      Module.IsFinitelyCogenerated.of_isArtinian
    have hDfc : Module.IsFinitelyCogenerated k (∀ j : J, D j) :=
      Module.IsFinitelyCogenerated.of_isArtinian
    obtain ⟨I₀, hI₀⟩ := exists_finset_pi_comp_injective
      (LinearMap.id : (∀ i : I, C i) →ₗ[k] ∀ i : I, C i) Function.injective_id
    obtain ⟨J₀, hJ₀⟩ := exists_finset_pi_comp_injective
      (LinearMap.id : (∀ j : J, D j) →ₗ[k] ∀ j : J, D j) Function.injective_id
    have hRI₀_bij : Function.Bijective (prodPiRestrict k A C I₀) :=
      ⟨fun x y hxy ↦ Prod.ext (by simpa using congrArg Prod.fst hxy)
        (hI₀ (by simpa using congrArg Prod.snd hxy)),
        prodPiRestrict_surjective k A C I₀⟩
    have hRJ₀_bij : Function.Bijective (prodPiRestrict k B D J₀) :=
      ⟨fun x y hxy ↦ Prod.ext (by simpa using congrArg Prod.fst hxy)
        (hJ₀ (by simpa using congrArg Prod.snd hxy)),
        prodPiRestrict_surjective k B D J₀⟩
    let eI₀ : (A × ∀ i : I, C i) ≃ₗ[k] (A × ∀ i : I₀, C i) :=
      LinearEquiv.ofBijective (prodPiRestrict k A C I₀) hRI₀_bij
    let eJ₀ : (B × ∀ j : J, D j) ≃ₗ[k] (B × ∀ j : J₀, D j) :=
      LinearEquiv.ofBijective (prodPiRestrict k B D J₀) hRJ₀_bij
    let eTop : (A × (⊤ : Submodule k (∀ i : I₀, C i))) ≃ₗ[k] (A × ∀ i : I₀, C i) :=
      LinearEquiv.prodCongr (LinearEquiv.refl k A) Submodule.topEquiv
    exact ⟨I₀, J₀, ⊤, ⊥, isCompl_top_bot, ⟨eTop.trans (eI₀.symm.trans (e.trans eJ₀))⟩⟩
  · have hDnot : ¬ Module.Finite k (∀ j : J, D j) := by
      intro hDall
      have hLHSfin : Module.Finite k (A × ∀ i : I, C i) := Module.Finite.equiv e.symm
      exact hCfin
        (Module.Finite.of_surjective (LinearMap.snd k A (∀ i : I, C i)) Prod.snd_surjective)
    have hDinf : {j : J | Nontrivial (D j)}.Infinite :=
      infinite_nontrivial_of_not_finite_pi hDnot
    obtain ⟨J₀, hJ₀sub, hJ₀card⟩ := hDinf.exists_subset_card_eq (Module.finrank k A)
    have hAle : Module.finrank k A ≤ Module.finrank k (B × ∀ j : J₀, D j) := by
      rw [Module.finrank_prod, Module.finrank_pi_fintype]
      have hsum : J₀.card ≤ ∑ j : J₀, Module.finrank k (D j) := by
        calc
          J₀.card = ∑ _ : J₀, 1 := by simp
          _ ≤ ∑ j : J₀, Module.finrank k (D j) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have : Nontrivial (D j.1) := hJ₀sub j.2
            exact Module.finrank_pos
      omega
    let d : ℕ := Module.finrank k (B × ∀ j : J₀, D j) - Module.finrank k A
    have hY_exists : ∃ (I₀ : Finset I) (Y : Submodule k (∀ i : I₀, C i)),
        Module.Finite k Y ∧ Module.finrank k Y = d := by
      by_cases hall : ∀ i : I, Module.Finite k (C i)
      · have hCinf : {i : I | Nontrivial (C i)}.Infinite :=
          infinite_nontrivial_of_not_finite_pi hCfin
        obtain ⟨I₀, hI₀sub, hI₀card⟩ := hCinf.exists_subset_card_eq d
        have hnz : ∀ i : I₀, ∃ v : C i.1, v ≠ 0 := fun i ↦ by
          have : Nontrivial (C i.1) := hI₀sub i.2
          exact exists_ne 0
        choose v hv using hnz
        let eIdx : Fin d ≃ I₀ := (Fintype.equivFinOfCardEq (by simp [hI₀card])).symm
        let f : (Fin d → k) →ₗ[k] (∀ i : I₀, C i) :=
          { toFun := fun x i ↦ x (eIdx.symm i) • v i
            map_add' := fun x y ↦ funext fun i ↦ add_smul _ _ _
            map_smul' := fun r x ↦ funext fun i ↦ mul_smul _ _ _ }
        have hf : Function.Injective f := by
          intro x y hxy
          ext t
          have ht : x t • v (eIdx t) = y t • v (eIdx t) := by
            have h := congrFun hxy (eIdx t)
            simpa [f] using h
          have hsub : (x t - y t) • v (eIdx t) = 0 := by
            rw [sub_smul, ht, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (hv (eIdx t)))
        let eY : (Fin d → k) ≃ₗ[k] LinearMap.range f := LinearEquiv.ofInjective f hf
        refine ⟨I₀, LinearMap.range f, Module.Finite.equiv eY, ?_⟩
        rw [← eY.finrank_eq, Module.finrank_fin_fun]
      · push Not at hall
        obtain ⟨i₀, hi₀⟩ := hall
        obtain ⟨g, hg⟩ := exists_inj_fin_of_not_finite hi₀ d
        let I₀ : Finset I := {i₀}
        let f : (Fin d → k) →ₗ[k] (∀ i : I₀, C i) :=
          { toFun := fun x i ↦ cast (congrArg C (Finset.mem_singleton.mp i.2).symm) (g x)
            map_add' := fun x y ↦ funext fun i ↦ by
              rcases i with ⟨j, hj⟩
              obtain rfl : j = i₀ := Finset.mem_singleton.mp hj
              simp
            map_smul' := fun r x ↦ funext fun i ↦ by
              rcases i with ⟨j, hj⟩
              obtain rfl : j = i₀ := Finset.mem_singleton.mp hj
              simp }
        have hf : Function.Injective f := by
          intro x y hxy
          apply hg
          have h := congrFun hxy ⟨i₀, Finset.mem_singleton_self i₀⟩
          simpa [f] using h
        let eY : (Fin d → k) ≃ₗ[k] LinearMap.range f := LinearEquiv.ofInjective f hf
        refine ⟨I₀, LinearMap.range f, Module.Finite.equiv eY, ?_⟩
        rw [← eY.finrank_eq, Module.finrank_fin_fun]
    obtain ⟨I₀, Y, hYfin, hYdim⟩ := hY_exists
    obtain ⟨Z, hYZ⟩ := Submodule.exists_isCompl Y
    have hdim_eq : Module.finrank k (A × Y) = Module.finrank k (B × ∀ j : J₀, D j) := by
      rw [Module.finrank_prod, hYdim]
      omega
    exact ⟨I₀, J₀, Y, Z, hYZ, FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hdim_eq⟩

end DirectProductQuestion

end Papers.arxiv_2208_06511
