module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andy R. Magid, "The Complete Picard Vessiot
   Closure", arXiv:2203.00705 (arXiv:2203.00705v1), https://arxiv.org/abs/2203.00705. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2203_00705.PVClosureStep

import Mathlib.Algebra.Colimit.Ring
import Mathlib.Order.Zorn

/-!
# Universal Property and Uniqueness of Single-Step Picard--Vessiot Closures

Intrinsic characterization (`IsPVClosure`), universal differential ring-homomorphism extension
(`exists_ringHom_of_isPVClosure`), uniqueness (`exists_diffAlgEquiv_of_isPVClosure`), and
base-isomorphism transport (`exists_ringEquiv_of_isPVClosure`) for single-step Picard--Vessiot
closures, formalized in Lean with standard axioms.

## Main declarations

- `Papers.«arxiv-2203.00705».IsPVClosure`,
  `Papers.«arxiv-2203.00705».isPVClosure_pvClosure`: intrinsic characterization of single-step
  Picard--Vessiot closures and verification for `PVClosure D_F`.
- `Papers.«arxiv-2203.00705».exists_ringHom_of_isPVClosure`: universal Zorn extension property of a
  single-step Picard--Vessiot closure into any differential field in which all monic homogeneous
  linear differential equations have full solution spaces.
- `Papers.«arxiv-2203.00705».exists_diffAlgEquiv_of_isPVClosure`,
  `Papers.«arxiv-2203.00705».exists_ringEquiv_of_isPVClosure`: uniqueness up to differential
  $F$-isomorphism and extension of base differential field isomorphisms to single-step
  Picard--Vessiot closures.

## Source correspondence

Corresponds to Andy R. Magid, *The Complete Picard Vessiot Closure* (`arXiv:2203.00705v1`),
Section 2 (Universal Property, lines 131--145): universal property and uniqueness of single-step
Picard--Vessiot closures.
-/

public section

open scoped Matrix Polynomial IntermediateField TensorProduct

namespace Papers.arxiv_2203_00705

universe u v w z

section SingleStepPVClosure

/-- Predicate characterizing a single-step Picard--Vessiot closure `(E, D_E)` of `(F, D_F)`:
`D_E` extends `D_F`, introduces no new constants, every monic homogeneous linear differential
equation over `F` has a full solution set in `E`, and `E` is differentially generated over `F` by
all such solutions. -/
def IsPVClosure {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_F : Derivation ℤ F F) (D_E : Derivation ℤ E E) : Prop :=
  IsDiffExtension D_F D_E ∧ Derivation.HasNoNewConstants D_F D_E ∧
    (∀ {n : ℕ} (a : Fin n → F), HasFullSolutionSet D_E a) ∧
    diffAdjoin F D_E {x : E | ∃ (n : ℕ) (a : Fin n → F), x ∈ solutionSpace D_E a} = ⊤

/-- Definitional formula for `IsPVClosure`. -/
theorem isPVClosure_def {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_F : Derivation ℤ F F) (D_E : Derivation ℤ E E) :
    IsPVClosure D_F D_E =
      (IsDiffExtension D_F D_E ∧ Derivation.HasNoNewConstants D_F D_E ∧
        (∀ {n : ℕ} (a : Fin n → F), HasFullSolutionSet D_E a) ∧
        diffAdjoin F D_E {x : E | ∃ (n : ℕ) (a : Fin n → F), x ∈ solutionSpace D_E a} = ⊤) := by
  rfl

/-- Unfolding characterization of `IsPVClosure`. -/
@[simp, grind =]
theorem isPVClosure_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {D_F : Derivation ℤ F F} {D_E : Derivation ℤ E E} :
    IsPVClosure D_F D_E ↔
      IsDiffExtension D_F D_E ∧ Derivation.HasNoNewConstants D_F D_E ∧
        (∀ {n : ℕ} (a : Fin n → F), HasFullSolutionSet D_E a) ∧
        diffAdjoin F D_E {x : E | ∃ (n : ℕ) (a : Fin n → F), x ∈ solutionSpace D_E a} = ⊤ := by
  rfl

/-- The constructed `PVClosure D_F` is a single-step Picard--Vessiot closure of `(F, D_F)`. -/
theorem isPVClosure_pvClosure {F : Type u} [Field F] [CharZero F] (D_F : Derivation ℤ F F)
    [IsAlgClosed D_F.constantSubfield] :
    IsPVClosure D_F (pvClosureDeriv D_F) :=
  ⟨isDiffExtension_pvClosure D_F, hasNoNewConstants_pvClosure D_F,
    hasFullSolutionSet_pvClosure D_F, diffAdjoin_solutions_pvClosure_eq_top D_F⟩

/-- Transfer algebraic closure of the constant subfield across a differential ring isomorphism. -/
theorem isAlgClosed_constantSubfield_of_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    {D₁ : Derivation ℤ F₁ F₁} {D₂ : Derivation ℤ F₂ F₂} [IsAlgClosed D₁.constantSubfield]
    (e : F₁ ≃+* F₂) (he : ∀ x : F₁, e (D₁ x) = D₂ (e x)) :
    IsAlgClosed D₂.constantSubfield := by
  let eC : D₁.constantSubfield ≃+* D₂.constantSubfield :=
    RingEquiv.ofBijective
      ((e.toRingHom.comp D₁.constantSubfield.subtype).codRestrict D₂.constantSubfield fun c => by
        rw [Derivation.mem_constantSubfield_iff]
        change D₂ (e (c : F₁)) = 0
        rw [← he, Derivation.mem_constantSubfield_iff.mp c.2, map_zero])
      ⟨fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)),
       fun y => by
         refine ⟨⟨e.symm y.1, Derivation.mem_constantSubfield_iff.mpr (e.injective ?_)⟩,
           Subtype.ext (e.apply_symm_apply y.1)⟩
         rw [he, e.apply_symm_apply, map_zero, Derivation.mem_constantSubfield_iff.mp y.2]⟩
  exact ⟨fun p => by
    simpa [Polynomial.map_map] using
      IsAlgClosed.splits_domain (f := eC.toRingHom) (p.map eC.symm.toRingHom)⟩

/-- The field range of a differential ring homomorphism is closed under the codomain derivation. -/
theorem isDifferentialAlgHom_fieldRange_mem_deriv {E K : Type*} [Field E]
    [Field K] {D_E : Derivation ℤ E E} {D_K : Derivation ℤ K K}
    (φ : E →+* K) (hφ : ∀ x : E, φ (D_E x) = D_K (φ x)) :
    ∀ x : φ.fieldRange, D_K x.1 ∈ φ.fieldRange := by
  rintro ⟨_, x, rfl⟩
  change D_K (φ x) ∈ φ.fieldRange
  rw [← hφ x]
  exact ⟨D_E x, rfl⟩

/-- Adjoining the ambient solution space of a monic equation over a differential intermediate
field `M` yields a Picard--Vessiot extension over `M`. -/
theorem isPicardVessiotExtFor_sup_diffAdjoin_solutionSpace {F E : Type*} [Field F] [Field E]
    [Algebra F E] {D_F : Derivation ℤ F F} {D_E : Derivation ℤ E E}
    (h_ext : IsDiffExtension D_F D_E) (h_nnc : Derivation.HasNoNewConstants D_F D_E)
    {M N : IntermediateField F E} (hM : M.IsDifferentialIntermediateField D_E)
    (hN : N.IsDifferentialIntermediateField D_E) (hMN : M ≤ N)
    {n : ℕ} (a : Fin n → M) (hfull : HasFullSolutionSet D_E (fun j => (a j : E)))
    (hN_eq : N = M ⊔ diffAdjoin F D_E (solutionSpace D_E (fun j => (a j : E)) : Set E)) :
    let _ : Algebra M N := (IntermediateField.inclusion hMN).toRingHom.toAlgebra
    IsPicardVessiotExtFor hM.restrictDerivation hN.restrictDerivation a := by
  let _ : Algebra M N := (IntermediateField.inclusion hMN).toRingHom.toAlgebra
  let aE : Fin n → E := fun j => (a j : E)
  have hL_le : diffAdjoin F D_E (solutionSpace D_E aE : Set E) ≤ N := hN_eq ▸ le_sup_right
  have hN_nnc : Derivation.HasNoNewConstants D_F hN.restrictDerivation :=
    (hasNoNewConstants_of_tower (isDiffExtension_restrictDerivation_left h_ext hN)
      (isDiffExtension_restrictDerivation_right hN) h_nnc).1
  have hMN_nnc : Derivation.HasNoNewConstants hM.restrictDerivation hN.restrictDerivation :=
    (hasNoNewConstants_of_tower (isDiffExtension_restrictDerivation_left h_ext hM)
      (isDiffExtension_restrictDerivation_of_le hMN hM hN) hN_nnc).2
  have hiter_coe : ∀ (r : ℕ) (x : N),
      ((hN.restrictDerivation : N → N)^[r] x : E) = (D_E : E → E)^[r] x.1 := fun r =>
    Nat.rec (fun _ => rfl) (fun _ ih x => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih x]; rfl) r
  have hsol_iff : ∀ y : N,
      y ∈ solutionSpace hN.restrictDerivation a ↔ y.1 ∈ solutionSpace D_E aE := fun y => by
    rw [mem_solutionSpace_iff, mem_solutionSpace_iff, monicLinearDiffOp_apply,
      monicLinearDiffOp_apply]
    have ha_coe : ∀ j : Fin n, ((algebraMap M N (a j) : N) : E) = aE j := fun _ => rfl
    refine ⟨fun hy => ?_, fun hy => Subtype.ext ?_⟩
    · simpa only [ZeroMemClass.coe_zero, IntermediateField.coe_add, IntermediateField.coe_sum,
        MulMemClass.coe_mul, Algebra.algebraMap_self, RingHom.id_apply, hiter_coe,
        ha_coe] using congrArg Subtype.val hy
    · simpa only [ZeroMemClass.coe_zero, IntermediateField.coe_add, IntermediateField.coe_sum,
        MulMemClass.coe_mul, Algebra.algebraMap_self, RingHom.id_apply, hiter_coe,
        ha_coe] using hy
  have hfullN : HasFullSolutionSet hN.restrictDerivation a := by
    rw [hasFullSolutionSet_iff]
    have := finiteDimensional_solutionSpace D_E aE
    let b := Module.finBasisOfFinrankEq D_E.constantSubfield (solutionSpace D_E aE) hfull
    let v : Fin n → solutionSpace hN.restrictDerivation a := fun j =>
      ⟨⟨(b j : E), hL_le (subset_diffAdjoin D_E _ (b j).2)⟩, (hsol_iff _).mpr (b j).2⟩
    have hv_li : LinearIndependent hN.restrictDerivation.constantSubfield v := by
      rw [linearIndependent_iff']; intro s g hsum j hj
      let g' : Fin n → D_E.constantSubfield := fun i => ⟨(g i : N).1,
        Derivation.mem_constantSubfield_iff.mpr
          (congrArg Subtype.val (Derivation.mem_constantSubfield_iff.mp (g i).2))⟩
      have hsum' : ∑ i ∈ s, g' i • b i = 0 := Subtype.ext <| by
        simpa [v, g', Submodule.coe_sum, IntermediateField.coe_sum,
          show ∀ (c : hN.restrictDerivation.constantSubfield) (x : N),
            (c • x : N).1 = (c : N).1 * x.1 from fun _ _ => rfl,
          show ∀ (c : D_E.constantSubfield) (x : E), c • x = (c : E) * x from fun _ _ => rfl]
          using congrArg (fun x : solutionSpace hN.restrictDerivation a => (x : N).1) hsum
      exact Subtype.ext (Subtype.ext (by
        have h := congrArg (fun c : D_E.constantSubfield => (c : E))
          (linearIndependent_iff'.mp b.linearIndependent s g' hsum' j hj)
        simpa only [ZeroMemClass.coe_zero] using h))
    have := finiteDimensional_solutionSpace hN.restrictDerivation a
    exact le_antisymm (finrank_solutionSpace_le hN.restrictDerivation a)
      (by simpa using hv_li.fintype_card_le_finrank)
  have hgenN : diffAdjoin M hN.restrictDerivation
      (solutionSpace hN.restrictDerivation a : Set N) = ⊤ := by
    let G := diffAdjoin M hN.restrictDerivation (solutionSpace hN.restrictDerivation a : Set N)
    let G_E : IntermediateField F E :=
      { carrier := {x : E | ∃ hx : x ∈ N, (⟨x, hx⟩ : N) ∈ G}
        zero_mem' := ⟨N.zero_mem, G.zero_mem⟩
        one_mem' := ⟨N.one_mem, G.one_mem⟩
        add_mem' := fun {_ _} ⟨hx, hxG⟩ ⟨hy, hyG⟩ => ⟨N.add_mem hx hy, G.add_mem hxG hyG⟩
        mul_mem' := fun {_ _} ⟨hx, hxG⟩ ⟨hy, hyG⟩ => ⟨N.mul_mem hx hy, G.mul_mem hxG hyG⟩
        inv_mem' := fun {_} ⟨hx, hxG⟩ => ⟨N.inv_mem hx, G.inv_mem hxG⟩
        algebraMap_mem' := fun f => ⟨N.algebraMap_mem f, G.algebraMap_mem (algebraMap F M f)⟩ }
    have hG_diff : G_E.IsDifferentialIntermediateField D_E := by
      have hGN_diff : G.IsDifferentialIntermediateField hN.restrictDerivation :=
        isDifferentialIntermediateField_diffAdjoin
          (isDiffExtension_restrictDerivation_of_le hMN hM hN) _
      rintro x ⟨hx, hxG⟩; exact ⟨hN hx, hGN_diff hxG⟩
    have hM_le : M ≤ G_E := fun x hx => ⟨hMN hx, G.algebraMap_mem ⟨x, hx⟩⟩
    have hL_le' : diffAdjoin F D_E (solutionSpace D_E aE : Set E) ≤ G_E :=
      (diffAdjoin_le_iff hG_diff).mpr fun y hy =>
        ⟨hL_le (subset_diffAdjoin D_E _ hy),
          subset_diffAdjoin hN.restrictDerivation _ ((hsol_iff _).mpr hy)⟩
    have hN_le : N ≤ G_E := hN_eq ▸ sup_le hM_le hL_le'
    rw [eq_top_iff]; rintro ⟨x, hx⟩ _
    obtain ⟨_, hxG⟩ := hN_le hx; exact hxG
  exact ⟨isDiffExtension_restrictDerivation_of_le hMN hM hN, hMN_nnc, hfullN, hgenN⟩

/-- Transfer full solution set along a differential ring isomorphism. -/
theorem hasFullSolutionSet_of_ringEquiv {E₁ E₂ : Type*} [Field E₁] [Field E₂]
    {D₁ : Derivation ℤ E₁ E₁} {D₂ : Derivation ℤ E₂ E₂}
    (e : E₁ ≃+* E₂) (he : ∀ x : E₁, e (D₁ x) = D₂ (e x))
    {n : ℕ} {a : Fin n → E₁} (hfull : HasFullSolutionSet D₁ a) :
    HasFullSolutionSet D₂ (e ∘ a) := by
  rw [hasFullSolutionSet_iff] at hfull ⊢
  have hiter : ∀ (k : ℕ) (x : E₁), e ((D₁ : E₁ → E₁)^[k] x) = (D₂ : E₂ → E₂)^[k] (e x) := by
    intro k x; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (he _).trans (congrArg D₂ ih)
  have hsol : ∀ x : E₁, x ∈ solutionSpace D₁ a → e x ∈ solutionSpace D₂ (e ∘ a) := by
    intro x hx; rw [mem_solutionSpace_iff, monicLinearDiffOp_apply] at hx ⊢
    simpa only [map_zero, map_add, map_sum, map_mul, Algebra.algebraMap_self, RingHom.id_apply,
      Function.comp_apply, hiter] using congrArg e hx
  have := finiteDimensional_solutionSpace D₁ a
  let b := Module.finBasisOfFinrankEq D₁.constantSubfield (solutionSpace D₁ a) hfull
  let v : Fin n → solutionSpace D₂ (e ∘ a) := fun i => ⟨e (b i : E₁), hsol _ (b i).2⟩
  have hv_li : LinearIndependent D₂.constantSubfield v := by
    rw [linearIndependent_iff']; intro s g hsum j hj
    let c₁ : Fin n → D₁.constantSubfield := fun i => ⟨e.symm (g i : E₂),
      Derivation.mem_constantSubfield_iff.mpr <| e.injective <| by
        rw [he, e.apply_symm_apply, map_zero, Derivation.mem_constantSubfield_iff.mp (g i).2]⟩
    have hsum₁ : ∑ i ∈ s, c₁ i • b i = 0 := Subtype.ext <| e.injective <| by
      rw [ZeroMemClass.coe_zero, map_zero]
      have h0 := congrArg (fun x : solutionSpace D₂ (e ∘ a) => (x : E₂)) hsum
      simp only [Submodule.coe_sum, map_sum] at h0 ⊢
      refine (Finset.sum_congr rfl fun i _ => ?_).trans h0
      change e ((e.symm (g i : E₂)) * (b i : E₁)) = (g i : E₂) * e (b i : E₁)
      rw [map_mul, e.apply_symm_apply]
    exact Subtype.ext <| e.symm.injective <| by
      have h := congrArg (fun x : D₁.constantSubfield => (x : E₁))
        (linearIndependent_iff'.mp b.linearIndependent s c₁ hsum₁ j hj)
      simpa only [c₁, ZeroMemClass.coe_zero, map_zero] using h
  have := finiteDimensional_solutionSpace D₂ (e ∘ a)
  exact le_antisymm (finrank_solutionSpace_le D₂ (e ∘ a))
    (by simpa using hv_li.fintype_card_le_finrank)

/-- If a differential intermediate field `E` has no new constants relative to `K` and already
contains a full solution set for a monic homogeneous linear differential equation over `E`, then
every solution in `K` lies in `E`. -/
theorem solutionSpace_sub_of_hasFullSolutionSet {F K : Type*} [Field F] [Field K]
    [Algebra F K] {D_F : Derivation ℤ F F} {D_K : Derivation ℤ K K}
    (h_ext : IsDiffExtension D_F D_K) (h_nnc : Derivation.HasNoNewConstants D_F D_K)
    {E : IntermediateField F K} (hE : E.IsDifferentialIntermediateField D_K)
    {n : ℕ} {a : Fin n → K} (ha : ∀ j, a j ∈ E)
    (hfullE : HasFullSolutionSet hE.restrictDerivation (fun j => (⟨a j, ha j⟩ : E))) :
    ∀ y ∈ solutionSpace D_K a, y ∈ E := by
  let aE : Fin n → E := fun j => ⟨a j, ha j⟩
  have hiter_coe : ∀ (k : ℕ) (x : E),
      ((hE.restrictDerivation : E → E)^[k] x : K) = (D_K : K → K)^[k] x.1 := fun k =>
    Nat.rec (fun _ => rfl) (fun _ ih x => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih x]; rfl) k
  have hsub : ∀ u : solutionSpace hE.restrictDerivation aE,
      (u : E).1 ∈ solutionSpace D_K a := fun u => by
    rw [mem_solutionSpace_iff, monicLinearDiffOp_apply]
    have hu2 := u.2
    rw [mem_solutionSpace_iff, monicLinearDiffOp_apply] at hu2
    have h0 := congrArg Subtype.val hu2
    have haE_coe : ∀ j : Fin n, ((algebraMap E E (aE j) : E) : K) = a j := fun _ => rfl
    simpa only [ZeroMemClass.coe_zero, IntermediateField.coe_add, IntermediateField.coe_sum,
      MulMemClass.coe_mul, Algebra.algebraMap_self, RingHom.id_apply, hiter_coe, haE_coe] using h0
  have := finiteDimensional_solutionSpace hE.restrictDerivation aE
  let bE : Module.Basis (Fin n) hE.restrictDerivation.constantSubfield
      (solutionSpace hE.restrictDerivation aE) :=
    Module.finBasisOfFinrankEq hE.restrictDerivation.constantSubfield
      (solutionSpace hE.restrictDerivation aE) hfullE
  let w : Fin n → solutionSpace D_K a := fun i => ⟨(bE i : E).1, hsub (bE i)⟩
  have hw_li : LinearIndependent D_K.constantSubfield w := by
    rw [linearIndependent_iff']; intro s g hsum j hj
    have hg_all : ∀ i, ∃ c₀ ∈ D_F.constantSubfield, algebraMap F K c₀ = (g i : K) := fun i =>
      h_nnc (g i : K) (Derivation.mem_constantSubring_iff.mpr
        (Derivation.mem_constantSubfield_iff.mp (g i).2))
    choose c₀ hc₀ hc₀_eq using hg_all
    let cE : Fin n → hE.restrictDerivation.constantSubfield := fun i => ⟨algebraMap F E (c₀ i),
      Derivation.mem_constantSubfield_iff.mpr <| Subtype.ext <| by
        change D_K (algebraMap F K (c₀ i)) = 0
        rw [h_ext, Derivation.mem_constantSubfield_iff.mp (hc₀ i), map_zero]⟩
    have hsumE : ∑ i ∈ s, SMul.smul (cE i) (bE i) = 0 := by
      refine Subtype.ext (Subtype.ext ?_)
      have h0 := congrArg (fun x : solutionSpace D_K a => (x : K)) hsum
      have hsum_val : ∀ (t : Finset (Fin n)) (u : Fin n → solutionSpace hE.restrictDerivation aE),
          ((∑ i ∈ t, u i : solutionSpace hE.restrictDerivation aE) : E).1 =
            ∑ i ∈ t, (u i : E).1 := by
        intro t u
        induction t using Finset.induction_on with
        | empty => simp
        | insert a s' ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Submodule.coe_add,
            IntermediateField.coe_add, ih]
      rw [hsum_val s (fun i => SMul.smul (cE i) (bE i)), ZeroMemClass.coe_zero]
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero] at h0
      refine (Finset.sum_congr rfl fun i _ => ?_).trans h0
      change (algebraMap F K (c₀ i)) * (bE i : E).1 = (g i : K) * (bE i : E).1
      rw [hc₀_eq i]
    have hlin := linearIndependent_iff'.mp bE.linearIndependent s cE hsumE
    exact Subtype.ext <| by
      rw [← hc₀_eq j]
      have h := congrArg (fun x : hE.restrictDerivation.constantSubfield => (x : E).1)
        (hlin j hj)
      change algebraMap F K (c₀ j) = 0 at h
      exact h
  have := finiteDimensional_solutionSpace D_K a
  have hspan_top : Submodule.span D_K.constantSubfield (Set.range w) = ⊤ :=
    Submodule.eq_top_of_finrank_eq <| le_antisymm (Submodule.finrank_le _) <| by
      rw [finrank_span_eq_card hw_li, Fintype.card_fin]; exact finrank_solutionSpace_le D_K a
  intro y hy
  have hy_mem : (⟨y, hy⟩ : solutionSpace D_K a) ∈
      Submodule.span D_K.constantSubfield (Set.range w) := hspan_top ▸ Submodule.mem_top
  have hspan_sub : ∀ u ∈ Submodule.span D_K.constantSubfield (Set.range w), (u : K) ∈ E := by
    intro u hu; induction hu using Submodule.span_induction with
    | mem z hz => rcases hz with ⟨i, rfl⟩; exact (bE i : E).2
    | zero => simp only [ZeroMemClass.coe_zero, zero_mem]
    | add _ _ _ _ hu hv => exact E.add_mem hu hv
    | smul c z _ hz =>
      obtain ⟨c₀, _, hc₀_eq⟩ := h_nnc (c : K)
        (Derivation.mem_constantSubring_iff.mpr (Derivation.mem_constantSubfield_iff.mp c.2))
      change (c : K) * (z : K) ∈ E; rw [← hc₀_eq]; exact E.mul_mem (E.algebraMap_mem c₀) hz
  exact hspan_sub ⟨y, hy⟩ hy_mem

private structure CCFieldCopy (α : Type*) where
  val : α

private def ccFieldCopyEquiv (α : Type*) : CCFieldCopy α ≃ α where
  toFun := CCFieldCopy.val
  invFun := CCFieldCopy.mk
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance instFieldCCFieldCopy (α : Type*) [Field α] :
    Field (CCFieldCopy α) :=
  (ccFieldCopyEquiv α).field

private noncomputable def ccFieldCopyRingEquiv (α : Type*) [Field α] : α ≃+* CCFieldCopy α :=
  (ccFieldCopyEquiv α).ringEquiv.symm

@[instance_reducible]
private noncomputable def ccFieldCopyAlgebra (F α : Type*) [CommSemiring F] [Field α]
    [Algebra F α] : Algebra F (CCFieldCopy α) :=
  ((ccFieldCopyRingEquiv α).toRingHom.comp (algebraMap F α)).toAlgebra

private noncomputable def ccDerivationToFieldCopy {R A : Type*} [CommSemiring R] [Field A]
    [Algebra R A] {mA : Module A A} {mR : Module R A}
    (hmA : ∀ x y : A, @SMul.smul A A mA.toSMul x y = x * y)
    (d : @Derivation R A A _ _ _ _ mA mR) :
    Derivation ℤ (CCFieldCopy A) (CCFieldCopy A) where
  toFun x := ccFieldCopyRingEquiv A (d ((ccFieldCopyRingEquiv A).symm x))
  map_add' x y := by
    let e := ccFieldCopyRingEquiv A
    change e (d (e.symm (x + y))) = e (d (e.symm x)) + e (d (e.symm y))
    rw [map_add, @Derivation.map_add R A A _ _ _ _ mA mR d, map_add]
  map_smul' m x := by
    let e := ccFieldCopyRingEquiv A
    change e (d (e.symm (m • x))) = m • e (d (e.symm x))
    let hadd : A →+ A :=
      { toFun := d
        map_zero' := @Derivation.map_zero R A A _ _ _ _ mA mR d
        map_add' := @Derivation.map_add R A A _ _ _ _ mA mR d }
    have hzsmul : hadd (m • e.symm x) = m • hadd (e.symm x) := hadd.map_zsmul m (e.symm x)
    rw [map_zsmul]
    exact (congrArg e hzsmul).trans (map_zsmul e m (d (e.symm x)))
  map_one_eq_zero' := by
    let e := ccFieldCopyRingEquiv A
    change e (d (e.symm 1)) = 0
    rw [map_one, @Derivation.map_one_eq_zero R A A _ _ _ _ mA mR d, map_zero]
  leibniz' x y := by
    let e := ccFieldCopyRingEquiv A
    change e (d (e.symm (x * y))) = x * e (d (e.symm y)) + y * e (d (e.symm x))
    have hleib := (@Derivation.leibniz R A A _ _ _ _ mA mR d (e.symm x) (e.symm y)).trans
      (congrArg₂ (· + ·) (hmA _ _) (hmA _ _))
    rw [map_mul, hleib, map_add, map_mul, map_mul, e.apply_symm_apply, e.apply_symm_apply]

private lemma ccDerivationToFieldCopy_apply {R A : Type*} [CommSemiring R] [Field A]
    [Algebra R A] {mA : Module A A} {mR : Module R A}
    (hmA : ∀ x y : A, @SMul.smul A A mA.toSMul x y = x * y)
    (d : @Derivation R A A _ _ _ _ mA mR) (x : A) :
    ccDerivationToFieldCopy hmA d (ccFieldCopyRingEquiv A x) = ccFieldCopyRingEquiv A (d x) := by
  change ccFieldCopyRingEquiv A (d ((ccFieldCopyRingEquiv A).symm (ccFieldCopyRingEquiv A x))) =
    ccFieldCopyRingEquiv A (d x)
  rw [(ccFieldCopyRingEquiv A).symm_apply_apply]

private lemma exists_fundamentalMatrix_of_hasFullSolutionSet {F K : Type*} [Field F] [Field K]
    [Algebra F K] {D_K : Derivation ℤ K K} {n : ℕ} {a : Fin n → F}
    (hfull : HasFullSolutionSet D_K a) :
    ∃ Z : Matrix.GeneralLinearGroup (Fin n) K,
      D_K.IsFundamentalMatrix ((Derivation.diffCompanion (-a)).map (algebraMap F K)) Z := by
  cases n with
  | zero =>
    refine ⟨1, ?_⟩
    rw [Derivation.isFundamentalMatrix_iff, Derivation.isMatrixSolution_iff]
    ext i; exact Fin.elim0 i
  | succ m =>
    let toC : Derivation D_K.constantSubfield K K :=
      { toFun := D_K
        map_add' := D_K.map_add
        map_one_eq_zero' := D_K.map_one_eq_zero
        leibniz' := D_K.leibniz
        map_smul' := fun c x => by
          change D_K ((c : K) * x) = (c : K) * D_K x
          rw [D_K.leibniz, Derivation.mem_constantSubfield_iff.mp c.2, smul_zero, add_zero,
            smul_eq_mul] }
    have hconst : ∀ x : K, toC x = 0 → ∃ c : D_K.constantSubfield,
        algebraMap D_K.constantSubfield K c = x := fun x hx =>
      ⟨⟨x, Derivation.mem_constantSubfield_iff.mpr hx⟩, rfl⟩
    let bK : Fin (m + 1) → K := algebraMap F K ∘ (-a)
    have hcomp : (Derivation.diffCompanion (-a)).map (algebraMap F K) =
        Derivation.diffCompanion bK := by
      ext i j
      by_cases hi : i.val + 1 < m + 1
      · simp only [Matrix.map_apply, Derivation.diffCompanion_apply_of_lt _ j hi]
        split_ifs <;> simp
      · simp [Matrix.map_apply, Derivation.diffCompanion_apply_of_not_lt _ j hi, bK]
    have hiter_toC : ∀ (k : ℕ) (y : K), (toC : K → K)^[k] y = (D_K : K → K)^[k] y := fun k =>
      Nat.rec (fun _ => rfl)
        (fun _ ih y => by
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; rfl) k
    have hsol_eq : solutionSpace D_K a = LinearMap.ker (toC.scalarDiffOp bK) := by
      ext y
      change (D_K : K → K)^[m + 1] y +
          ∑ j : Fin (m + 1), algebraMap F K (a j) * (D_K : K → K)^[j.val] y = 0 ↔
        (toC : K → K)^[m + 1] y -
          ∑ j : Fin (m + 1), bK j * (toC : K → K)^[j.val] y = 0
      simp only [hiter_toC, bK, Function.comp_apply, Pi.neg_apply, map_neg, neg_mul,
        Finset.sum_neg_distrib, sub_neg_eq_add]
    have := finiteDimensional_solutionSpace D_K a
    let bV := Module.finBasisOfFinrankEq D_K.constantSubfield (solutionSpace D_K a) hfull
    have hli : LinearIndependent D_K.constantSubfield (fun j => (bV j : K)) :=
      bV.linearIndependent.map' (solutionSpace D_K a).subtype (Submodule.ker_subtype _)
    have hw : toC.wronskian (fun j => (bV j : K)) ≠ 0 :=
      toC.wronskian_ne_zero_of_linearIndependent hconst hli
    let W : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
      Matrix.of fun i j => (D_K : K → K)^[i.val] (bV j : K)
    have hw' : W.det ≠ 0 := by rwa [Derivation.wronskian_def] at hw
    let Z : Matrix.GeneralLinearGroup (Fin (m + 1)) K :=
      Matrix.GeneralLinearGroup.mkOfDetNeZero W hw'
    refine ⟨Z, ?_⟩
    rw [Derivation.isFundamentalMatrix_iff, hcomp]
    exact toC.isMatrixSolution_wronskianMatrix_of_mem_ker_scalarDiffOp fun j => hsol_eq ▸ (bV j).2

private lemma exists_diffAlgHom_of_isPicardVessiotRing {k M' K R₀ : Type*} [CommRing k]
    [Field M'] [CharZero M'] [Field K] [CommRing R₀]
    [Algebra k M'] [Algebra k K] [Algebra k R₀] [Algebra M' K] [Algebra M' R₀]
    [IsScalarTower k M' R₀]
    {D_M' : Derivation k M' M'} {D_K : Derivation k K K} [IsAlgClosed D_K.constantSubfield]
    {D_R₀ : Derivation k R₀ R₀}
    (h_extK : ∀ f : M', D_K (algebraMap M' K f) = algebraMap M' K (D_M' f))
    {n : ℕ} {A' : Matrix (Fin n) (Fin n) M'}
    (hPV_ring : Derivation.IsPicardVessiotRing D_M' D_R₀ A')
    {Z_K : Matrix.GeneralLinearGroup (Fin n) K}
    (hZ_K' : D_K.IsFundamentalMatrix (A'.map (algebraMap M' K)) Z_K) :
    ∃ ψR : R₀ →ₐ[M'] K,
      (∀ r : R₀, ψR (D_R₀ r) = D_K (ψR r)) ∧ Function.Injective ψR := by
  have hFT_R₀ : Algebra.FiniteType M' R₀ := Derivation.IsPicardVessiotRing.finiteType hPV_ring
  obtain ⟨Z₀_ring, h_extR₀, hsimpR₀, hZ₀_ring, hgenR₀, _⟩ := hPV_ring
  have hntR₀ : Nontrivial R₀ := hsimpR₀.nontrivial
  have hfreeR₀ : Module.Free M' R₀ := Module.Free.of_divisionRing M' R₀
  have hntT : Nontrivial (R₀ ⊗[M'] K) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left
      M' R₀ K (algebraMap M' K).injective
  let D_T := Derivation.tensorDerivation h_extR₀ h_extK
  obtain ⟨q, hq⟩ := Ideal.exists_isMaximalDifferential D_T
  let S := (R₀ ⊗[M'] K) ⧸ q
  let D_S := D_T.quotient q hq.isDifferential
  have hsimpS : D_S.IsSimpleDifferentialRing :=
    (Ideal.Quotient.isSimpleDifferentialRing_quotient_iff hq.isDifferential).mpr hq
  have hntS : Nontrivial S := hsimpS.nontrivial
  let _ : Algebra ℚ S :=
    ((Ideal.Quotient.mk q).comp (algebraMap M' (R₀ ⊗[M'] K)) |>.comp
      (algebraMap ℚ M')).toAlgebra
  have hdomS : IsDomain S := hsimpS.isDomain
  let ιR : R₀ →ₐ[M'] S := (Ideal.Quotient.mkₐ M' q).comp Algebra.TensorProduct.includeLeft
  let ιK : K →ₐ[M'] S := (Ideal.Quotient.mkₐ M' q).comp Algebra.TensorProduct.includeRight
  have hιR_diff : Derivation.IsDifferentialAlgHom D_R₀ D_S ιR := fun r => by
    change Ideal.Quotient.mk q _ = D_S (Ideal.Quotient.mk q _)
    rw [D_T.quotient_mk]
    exact congrArg (Ideal.Quotient.mk q)
      (Derivation.tensorDerivation_algebraMap_left h_extR₀ h_extK r).symm
  have hιK_diff : Derivation.IsDifferentialAlgHom D_K D_S ιK := fun x => by
    change Ideal.Quotient.mk q _ = D_S (Ideal.Quotient.mk q _)
    rw [D_T.quotient_mk]
    exact congrArg (Ideal.Quotient.mk q)
      (Derivation.tensorDerivation_algebraMap_right h_extR₀ h_extK x).symm
  have hιK_inj : Function.Injective ιK := RingHom.injective ιK.toRingHom
  let _ : Algebra K (R₀ ⊗[M'] K) :=
    (Algebra.TensorProduct.includeRight : K →ₐ[M'] R₀ ⊗[M'] K).toRingHom.toAlgebra
  have hFT_T : Algebra.FiniteType K (R₀ ⊗[M'] K) :=
    Algebra.FiniteType.of_surjective
      ({ toRingHom := (Algebra.TensorProduct.comm M' K R₀).toAlgHom.toRingHom
         commutes' := fun _ => rfl } : (K ⊗[M'] R₀) →ₐ[K] (R₀ ⊗[M'] K))
      (Algebra.TensorProduct.comm M' K R₀).surjective
  have hFT_S : Algebra.FiniteType K S := Algebra.FiniteType.quotient K q
  have h_extKS : ∀ x : K, D_S (algebraMap K S x) = algebraMap K S (D_K x) := fun x =>
    (hιK_diff x).symm
  have h_nncKS : Derivation.HasNoNewConstants D_K D_S := fun _ hc =>
    hsimpS.mem_range_constantSubfield_of_finiteType h_extKS hc
  have hmapA : (A'.map (algebraMap M' K)).map (algebraMap K S) =
      A'.map (algebraMap M' S) := by
    ext i j; simp only [Matrix.map_apply]
    change ιK (algebraMap M' K (A' i j)) = algebraMap M' S (A' i j)
    exact ιK.commutes _
  have hZ₀_S : (Derivation.toBaseConstantSubfield h_extKS).IsFundamentalMatrix
      ((A'.map (algebraMap M' K)).map (algebraMap K S))
      (Matrix.GeneralLinearGroup.map ιR.toRingHom Z₀_ring) := by
    rw [Derivation.isFundamentalMatrix_toBaseConstantSubfield_iff, hmapA]
    exact hιR_diff.isFundamentalMatrix_map hZ₀_ring
  have hZK_S : (Derivation.toBaseConstantSubfield h_extKS).IsFundamentalMatrix
      ((A'.map (algebraMap M' K)).map (algebraMap K S))
      (Matrix.GeneralLinearGroup.map ιK.toRingHom Z_K) := by
    rw [Derivation.isFundamentalMatrix_toBaseConstantSubfield_iff, hmapA]
    exact hιK_diff.isFundamentalMatrix_map hZ_K'
  have hconstS : ∀ r : S, Derivation.toBaseConstantSubfield h_extKS r = 0 →
      ∃ c : D_K.constantSubfield, algebraMap D_K.constantSubfield S c = r := fun r hr => by
    obtain ⟨c, hc, hceq⟩ := h_nncKS r (Derivation.mem_constantSubring_iff.mpr hr)
    exact ⟨⟨c, hc⟩, hceq⟩
  obtain ⟨C_mat, hC_mat, _⟩ := hZK_S.existsUnique_const_gl_mul_eq hconstS hZ₀_S
  let W_K := Z_K * Matrix.GeneralLinearGroup.map (algebraMap D_K.constantSubfield K) C_mat
  have hW_K_map : Matrix.GeneralLinearGroup.map ιR.toRingHom Z₀_ring =
      Matrix.GeneralLinearGroup.map ιK.toRingHom W_K := by
    apply Units.ext
    have hmat : (Z₀_ring : Matrix (Fin n) (Fin n) R₀).map ιR =
        (Z_K : Matrix (Fin n) (Fin n) K).map ιK *
          (C_mat : Matrix (Fin n) (Fin n) D_K.constantSubfield).map
            (algebraMap D_K.constantSubfield S) := hC_mat
    change (Z₀_ring : Matrix (Fin n) (Fin n) R₀).map ιR =
      ((Z_K : Matrix (Fin n) (Fin n) K) *
        (C_mat : Matrix (Fin n) (Fin n) D_K.constantSubfield).map
          (algebraMap D_K.constantSubfield K)).map ιK
    rw [hmat, Matrix.map_mul]
    congr 1
  have hrange_le : ιR.range ≤ ιK.range := by
    have hmat : (Z₀_ring : Matrix (Fin n) (Fin n) R₀).map ιR =
        (W_K : Matrix (Fin n) (Fin n) K).map ιK := congrArg Units.val hW_K_map
    rw [← Algebra.map_top ιR, ← hgenR₀, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨y, ⟨⟨i, j⟩, rfl⟩ | rfl, rfl⟩
    · exact ⟨(W_K : Matrix (Fin n) (Fin n) K) i j, (congrFun (congrFun hmat i) j).symm⟩
    · let MK : Matrix (Fin n) (Fin n) K := ↑(W_K⁻¹)
      let MR : Matrix (Fin n) (Fin n) R₀ := ↑(Z₀_ring⁻¹)
      refine ⟨MK.det, ?_⟩
      have hinv := congrArg Inv.inv hW_K_map
      rw [← map_inv (Matrix.GeneralLinearGroup.map ιR.toRingHom),
        ← map_inv (Matrix.GeneralLinearGroup.map ιK.toRingHom)] at hinv
      change ιK MK.det = ιR MR.det
      rw [AlgHom.map_det, AlgHom.map_det]
      exact (congrArg Matrix.det (congrArg Units.val hinv)).symm
  let ψR : R₀ →ₐ[M'] K :=
    (AlgEquiv.ofInjective ιK hιK_inj).symm.toAlgHom.comp
      ((Subalgebra.inclusion hrange_le).comp ιR.rangeRestrict)
  have hψR_comm : ∀ r : R₀, ιK (ψR r) = ιR r := fun r =>
    congrArg Subtype.val <| AlgEquiv.apply_symm_apply (AlgEquiv.ofInjective ιK hιK_inj)
      (Subalgebra.inclusion hrange_le (ιR.rangeRestrict r))
  have hψR_diff : ∀ r : R₀, ψR (D_R₀ r) = D_K (ψR r) := fun r => hιK_inj <| by
    rw [hψR_comm _, hιR_diff r, ← hψR_comm r, ← hιK_diff (ψR r)]
  have hψR_inj : Function.Injective ψR := by
    rw [RingHom.injective_iff_ker_eq_bot]
    exact hsimpR₀.eq_bot_of_ne_top (Ideal.isDifferential_ker hψR_diff) fun htop =>
      zero_ne_one (α := K) <| by
        have h1 : (1 : R₀) ∈ RingHom.ker ψR.toRingHom := htop ▸ Submodule.mem_top
        rw [RingHom.mem_ker, map_one] at h1
        exact h1.symm
  exact ⟨ψR, hψR_diff, hψR_inj⟩

private lemma diffRingHom_localization {k R₀ E₀' K : Type*} [CommRing k] [CommRing R₀]
    [IsDomain R₀] [Field E₀'] [Field K] [Algebra k R₀] [Algebra k E₀'] [Algebra k K]
    [Algebra R₀ E₀'] [IsFractionRing R₀ E₀'] [IsScalarTower k R₀ E₀']
    {D_R₀ : Derivation k R₀ R₀} {D_K : Derivation k K K}
    (ψR : R₀ →+* K) (hψR_diff : ∀ r : R₀, ψR (D_R₀ r) = D_K (ψR r))
    (hψR_inj : Function.Injective ψR) :
    ∃ ψFrac : E₀' →+* K,
      (∀ z : E₀', ψFrac ((D_R₀.localization (nonZeroDivisors R₀) E₀') z) = D_K (ψFrac z)) ∧
      (∀ r : R₀, ψFrac (algebraMap R₀ E₀' r) = ψR r) := by
  let d_loc := D_R₀.localization (nonZeroDivisors R₀) E₀'
  let ψFrac : E₀' →+* K := IsLocalization.lift (M := nonZeroDivisors R₀) (g := ψR)
    fun ⟨x, hx⟩ => IsUnit.mk0 (ψR x) fun h0 => nonZeroDivisors.ne_zero hx
      (hψR_inj (h0.trans (map_zero ψR).symm))
  have hψFrac_alg : ∀ r : R₀, ψFrac (algebraMap R₀ E₀' r) = ψR r := fun r =>
    IsLocalization.lift_eq (M := nonZeroDivisors R₀) _ r
  refine ⟨ψFrac, fun z => ?_, hψFrac_alg⟩
  obtain ⟨r, s, hs, hz⟩ := IsFractionRing.div_surjective (A := R₀) z
  have hsK : ψFrac (algebraMap R₀ E₀' s) ≠ 0 := by
    rw [hψFrac_alg]
    exact fun h0 => nonZeroDivisors.ne_zero hs (hψR_inj (h0.trans (map_zero ψR).symm))
  have hmul : z * algebraMap R₀ E₀' s = algebraMap R₀ E₀' r := by
    rw [← hz, div_mul_cancel₀ _ (fun h0 => nonZeroDivisors.ne_zero hs
      (IsFractionRing.injective R₀ E₀' (h0.trans (map_zero _).symm)))]
  have h1 := congrArg (fun w => ψFrac (d_loc w)) hmul
  rw [d_loc.leibniz, smul_eq_mul, smul_eq_mul, ψFrac.map_add, ψFrac.map_mul, ψFrac.map_mul,
    D_R₀.localization_algebraMap (nonZeroDivisors R₀) E₀',
    D_R₀.localization_algebraMap (nonZeroDivisors R₀) E₀',
    hψFrac_alg, hψFrac_alg, hψFrac_alg, hψR_diff, hψR_diff] at h1
  have h2 := congrArg D_K (congrArg ψFrac hmul)
  rw [ψFrac.map_mul, hψFrac_alg, hψFrac_alg, D_K.leibniz, smul_eq_mul, smul_eq_mul] at h2
  have h3 : ψFrac (d_loc z) * ψR s = D_K (ψFrac z) * ψR s := by
    have h1' : ψFrac (d_loc z) * ψR s + ψFrac z * D_K (ψR s) =
        D_K (ψFrac z) * ψR s + ψFrac z * D_K (ψR s) := by
      simpa [add_comm, mul_comm] using h1.trans h2.symm
    exact add_right_cancel h1'
  exact mul_right_cancel₀ (by simpa [hψFrac_alg] using hsK) h3

/-- Extension of a base differential field isomorphism `eM : M ≃+* M'` from a Picard--Vessiot
extension `(N, D_N)` over `(M, D_M)` into any differential extension `(K, D_K)` of `(M', D_M')`
having a full solution set for the transported equation. -/
theorem exists_diffRingHom_of_isPicardVessiotExtFor
    {M N M' K : Type*} [Field M] [CharZero M] [Field N] [Algebra M N]
    {D_M : Derivation ℤ M M} [IsAlgClosed D_M.constantSubfield] {D_N : Derivation ℤ N N}
    [Field M'] [Field K] [Algebra M' K]
    {D_M' : Derivation ℤ M' M'} {D_K : Derivation ℤ K K} [IsAlgClosed D_K.constantSubfield]
    (h_extK : IsDiffExtension D_M' D_K) (eM : M ≃+* M')
    (heM : ∀ x : M, eM (D_M x) = D_M' (eM x))
    {n : ℕ} {a : Fin n → M} (hPV : IsPicardVessiotExtFor D_M D_N a)
    (hfullK : HasFullSolutionSet D_K (fun j => algebraMap M' K (eM (a j)))) :
    ∃ ψ : N →+* K, (∀ x : N, ψ (D_N x) = D_K (ψ x)) ∧
      (∀ m : M, ψ (algebraMap M N m) = algebraMap M' K (eM m)) := by
  have : CharZero M' := eM.symm.toRingHom.charZero
  have : IsAlgClosed D_M'.constantSubfield := isAlgClosed_constantSubfield_of_ringEquiv eM heM
  let a' : Fin n → M' := fun j => eM (a j)
  let A' : Matrix (Fin n) (Fin n) M' := Derivation.diffCompanion (-a')
  obtain ⟨m, hm, _, hdom, hPV_ring, hPV_R₀⟩ :=
    Derivation.exists_isPicardVessiotRing_and_extension M' D_M' A'
  let R₀ := TauCeti.GeneralLinear.CoordinateRing M' n ⧸ m
  let _ : IsDomain R₀ := hdom
  let E₀' := FractionRing R₀
  let E₀ := CCFieldCopy E₀'
  let _ : Algebra M' E₀ := ccFieldCopyAlgebra M' E₀'
  let eC : E₀' ≃+* E₀ := ccFieldCopyRingEquiv E₀'
  let d_loc := ((Derivation.univSystemDerivation D_M' A').quotient m hm.isDifferential).localization
    (nonZeroDivisors R₀) E₀'
  let D_E₀ : Derivation ℤ E₀ E₀ := ccDerivationToFieldCopy (fun _ _ => rfl) d_loc
  have hD_eC : ∀ x : E₀', D_E₀ (eC x) = eC (d_loc x) :=
    ccDerivationToFieldCopy_apply (fun _ _ => rfl) d_loc
  obtain ⟨Z₀', h_ext', hZ₀', hgen', h_nnc'⟩ := hPV_R₀
  let Z₀ : Matrix.GeneralLinearGroup (Fin n) E₀ := Matrix.GeneralLinearGroup.map eC.toRingHom Z₀'
  have hPV_E₀ : IsPicardVessiotExtFor D_M' D_E₀ a' :=
    (isPicardVessiotExtFor_iff_companion a').mpr <| by
      refine ⟨Z₀, fun f => ?_, ?_, ?_, fun c hc => ?_⟩
      · change D_E₀ (eC (algebraMap M' E₀' f)) = eC (algebraMap M' E₀' (D_M' f))
        rw [hD_eC, h_ext']
      · rw [Derivation.isFundamentalMatrix_iff, Derivation.isMatrixSolution_iff] at hZ₀' ⊢
        ext i j
        simp only [Z₀, Matrix.map_apply, Matrix.GeneralLinearGroup.map_apply,
          RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, Matrix.mul_apply]
        rw [hD_eC]
        have hij := congrFun (congrFun hZ₀' i) j
        simp only [Matrix.map_apply, Matrix.mul_apply] at hij
        rw [hij, eC.map_sum]
        exact Finset.sum_congr rfl fun k _ => eC.map_mul _ _
      · let L := IntermediateField.adjoin M'
          (Set.range fun ij : Fin n × Fin n => (Z₀ : Matrix _ _ E₀) ij.1 ij.2)
        let L' : IntermediateField M' E₀' :=
          { carrier := {x : E₀' | eC x ∈ L}
            zero_mem' := by change eC 0 ∈ L; rw [eC.map_zero]; exact L.zero_mem
            one_mem' := by change eC 1 ∈ L; rw [eC.map_one]; exact L.one_mem
            add_mem' := fun {_ _} hx hy => by
              change eC _ ∈ L; rw [eC.map_add]; exact L.add_mem hx hy
            mul_mem' := fun {_ _} hx hy => by
              change eC _ ∈ L; rw [eC.map_mul]; exact L.mul_mem hx hy
            inv_mem' := fun {_} hx => by
              change eC _ ∈ L; rw [map_inv₀ eC]; exact L.inv_mem hx
            algebraMap_mem' := fun f => L.algebraMap_mem f }
        have hL'_top : IntermediateField.adjoin M'
            (Set.range fun ij : Fin n × Fin n =>
              (Z₀' : Matrix (Fin n) (Fin n) E₀') ij.1 ij.2) ≤ L' := by
          rw [IntermediateField.adjoin_le_iff]
          rintro _ ⟨⟨i, j⟩, rfl⟩
          exact IntermediateField.subset_adjoin M' _ ⟨(i, j), rfl⟩
        rw [hgen', top_le_iff] at hL'_top
        rw [eq_top_iff]
        intro y _
        have hy : eC.symm y ∈ L' := hL'_top ▸ IntermediateField.mem_top
        change eC (eC.symm y) ∈ L at hy
        rwa [eC.apply_symm_apply] at hy
      · have hc' : eC.symm c ∈ d_loc.constantSubring := by
          rw [Derivation.mem_constantSubring_iff]
          apply eC.injective
          rw [eC.map_zero, ← hD_eC, eC.apply_symm_apply]
          exact Derivation.mem_constantSubring_iff.mp hc
        obtain ⟨c₀, hc₀, hc₀_eq⟩ := h_nnc' (eC.symm c) hc'
        refine ⟨c₀, hc₀, eC.symm.injective ?_⟩
        change eC.symm (eC (algebraMap M' E₀' c₀)) = eC.symm c
        rw [eC.symm_apply_apply, hc₀_eq]
  obtain ⟨φ₁, hφ₁_diff, hφ₁_base⟩ :=
    exists_ringEquiv_of_isPicardVessiotExtFor eM heM rfl hPV hPV_E₀
  obtain ⟨Z_K, hZ_K⟩ := exists_fundamentalMatrix_of_hasFullSolutionSet (D_K := D_K) hfullK
  have hZ_K' : D_K.IsFundamentalMatrix (A'.map (algebraMap M' K)) Z_K := by
    have hmap : A'.map (algebraMap M' K) =
        (Derivation.diffCompanion (-(fun j => algebraMap M' K (a' j)))).map
          (algebraMap K K) := by
      ext i j
      by_cases hi : i.val + 1 < n
      · simp only [A', Matrix.map_apply, Derivation.diffCompanion_apply_of_lt _ j hi]
        split_ifs <;> simp
      · simp [A', Matrix.map_apply, Derivation.diffCompanion_apply_of_not_lt _ j hi]
    exact hmap ▸ hZ_K
  obtain ⟨ψR, hψR_diff, hψR_inj⟩ :=
    exists_diffAlgHom_of_isPicardVessiotRing h_extK hPV_ring hZ_K'
  obtain ⟨ψFrac, hψFrac_diff, hψFrac_alg⟩ :=
    diffRingHom_localization (E₀' := E₀') ψR.toRingHom hψR_diff hψR_inj
  let ψE₀ : E₀ →+* K := ψFrac.comp eC.symm.toRingHom
  refine ⟨ψE₀.comp φ₁.toRingHom, fun x => ?_, fun m => ?_⟩
  · change ψFrac (eC.symm (φ₁ (D_N x))) = D_K (ψFrac (eC.symm (φ₁ x)))
    rw [hφ₁_diff x]
    have hsy : eC.symm (D_E₀ (φ₁ x)) = d_loc (eC.symm (φ₁ x)) := eC.injective <| by
      rw [eC.apply_symm_apply, ← hD_eC, eC.apply_symm_apply]
    rw [hsy, hψFrac_diff]
  · change ψFrac (eC.symm (φ₁ (algebraMap M N m))) = algebraMap M' K (eM m)
    rw [hφ₁_base m]
    change ψFrac (eC.symm (eC (algebraMap M' E₀' (eM m)))) = algebraMap M' K (eM m)
    rw [eC.symm_apply_apply, IsScalarTower.algebraMap_apply M' R₀ E₀', hψFrac_alg]
    exact ψR.commutes (eM m)

private structure PartialPVExt {F₁ : Type u} {E₁ : Type v} {K : Type z}
    [Field F₁] [Field E₁] [Algebra F₁ E₁] [Field K]
    (D_E₁ : Derivation ℤ E₁ E₁) (D_K : Derivation ℤ K K)
    (g₀ : F₁ →+* K) : Type (max v z) where
  sub : IntermediateField F₁ E₁
  diff : sub.IsDifferentialIntermediateField D_E₁
  hom : sub →+* K
  hom_diff : ∀ x : sub, hom (diff.restrictDerivation x) = D_K (hom x)
  hom_base : ∀ f : F₁, hom (algebraMap F₁ sub f) = g₀ f

private instance instPartialOrderPartialPVExt {F₁ : Type u} {E₁ : Type v} {K : Type z}
    [Field F₁] [Field E₁] [Algebra F₁ E₁] [Field K]
    (D_E₁ : Derivation ℤ E₁ E₁) (D_K : Derivation ℤ K K)
    (g₀ : F₁ →+* K) : PartialOrder (PartialPVExt D_E₁ D_K g₀) where
  le p q := ∃ h : p.sub ≤ q.sub, ∀ x : p.sub, q.hom (IntermediateField.inclusion h x) = p.hom x
  le_refl p := ⟨le_rfl, fun _ => rfl⟩
  le_trans p q r hpq hqr :=
    ⟨hpq.1.trans hqr.1, fun x => (hqr.2 (IntermediateField.inclusion hpq.1 x)).trans (hpq.2 x)⟩
  le_antisymm p q hpq hqp := by
    have hsub : p.sub = q.sub := le_antisymm hpq.1 hqp.1
    cases p with
    | mk sub₁ diff₁ hom₁ hd₁ hb₁ =>
      cases q with
      | mk sub₂ diff₂ hom₂ hd₂ hb₂ =>
        dsimp only at hsub hpq hqp
        subst hsub
        congr
        ext x
        exact (hpq.2 x).symm

private noncomputable def botPartialPVExt {F₁ : Type u} {E₁ : Type v} {K : Type z}
    [Field F₁] [Field E₁] [Algebra F₁ E₁] [Field K] {D_F₁ : Derivation ℤ F₁ F₁}
    {D_E₁ : Derivation ℤ E₁ E₁} {D_K : Derivation ℤ K K}
    (h_ext₁ : IsDiffExtension D_F₁ D_E₁) (g₀ : F₁ →+* K)
    (hg₀ : ∀ f : F₁, g₀ (D_F₁ f) = D_K (g₀ f)) :
    PartialPVExt D_E₁ D_K g₀ :=
  let ebot : (⊥ : IntermediateField F₁ E₁) ≃+* F₁ :=
    (RingEquiv.ofBijective (algebraMap F₁ (⊥ : IntermediateField F₁ E₁))
      ⟨(algebraMap F₁ (⊥ : IntermediateField F₁ E₁)).injective, fun y => by
        obtain ⟨f, hf⟩ := IntermediateField.mem_bot.mp y.2
        exact ⟨f, Subtype.ext hf⟩⟩).symm
  let hbot := IntermediateField.isDifferentialIntermediateField_bot h_ext₁
  { sub := ⊥
    diff := hbot
    hom := g₀.comp ebot.toRingHom
    hom_diff := fun x => by
      obtain ⟨f, hf⟩ := IntermediateField.mem_bot.mp x.2
      have hx : x = algebraMap F₁ (⊥ : IntermediateField F₁ E₁) f := Subtype.ext hf.symm
      subst hx
      have hderiv : hbot.restrictDerivation (algebraMap F₁ (⊥ : IntermediateField F₁ E₁) f) =
          algebraMap F₁ (⊥ : IntermediateField F₁ E₁) (D_F₁ f) := Subtype.ext (h_ext₁ f)
      rw [hderiv]
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      have h_id : ∀ y : F₁, ebot (algebraMap F₁ (⊥ : IntermediateField F₁ E₁) y) = y := fun y =>
        ebot.apply_symm_apply y
      rw [h_id (D_F₁ f), h_id f, hg₀ f]
    hom_base := fun f => by
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      exact congrArg g₀ (ebot.apply_symm_apply f) }

private lemma exists_ringHom_of_isPVClosure_base
    {F₁ : Type u} {E₁ : Type v} {F₂ : Type w} {K : Type z}
    [Field F₁] [CharZero F₁] [Field E₁] [Algebra F₁ E₁] [Field F₂] [Field K] [Algebra F₂ K]
    {D_F₁ : Derivation ℤ F₁ F₁} [IsAlgClosed D_F₁.constantSubfield]
    {D_E₁ : Derivation ℤ E₁ E₁} (hPV₁ : IsPVClosure D_F₁ D_E₁)
    {D_F₂ : Derivation ℤ F₂ F₂} {D_K : Derivation ℤ K K} [IsAlgClosed D_K.constantSubfield]
    (h_ext₂ : IsDiffExtension D_F₂ D_K)
    (h_full : ∀ {n : ℕ} (a : Fin n → F₂), HasFullSolutionSet D_K a)
    (f₀ : F₁ →+* F₂) (hf₀ : ∀ x : F₁, f₀ (D_F₁ x) = D_F₂ (f₀ x)) :
    ∃ φ : E₁ →+* K, (∀ x : E₁, φ (D_E₁ x) = D_K (φ x)) ∧
      (∀ f : F₁, φ (algebraMap F₁ E₁ f) = algebraMap F₂ K (f₀ f)) := by
  classical
  let g₀ : F₁ →+* K := (algebraMap F₂ K).comp f₀
  have hg₀ : ∀ f : F₁, g₀ (D_F₁ f) = D_K (g₀ f) := fun f => by
    simp only [g₀, RingHom.comp_apply]; rw [hf₀ f, h_ext₂]
  have hex_ub : ∀ C : Set (PartialPVExt D_E₁ D_K g₀), IsChain (· ≤ ·) C → BddAbove C := by
    intro C hC
    by_cases hne : C.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne
      let U : IntermediateField F₁ E₁ :=
        { carrier := {x : E₁ | ∃ p ∈ C, x ∈ p.sub}
          zero_mem' := ⟨p₀, hp₀, p₀.sub.zero_mem⟩
          one_mem' := ⟨p₀, hp₀, p₀.sub.one_mem⟩
          add_mem' := fun {x y} ⟨p, hp, hx⟩ ⟨q, hq, hy⟩ => by
            rcases hC.total hp hq with hpq | hqp
            · exact ⟨q, hq, q.sub.add_mem (hpq.1 hx) hy⟩
            · exact ⟨p, hp, p.sub.add_mem hx (hqp.1 hy)⟩
          mul_mem' := fun {x y} ⟨p, hp, hx⟩ ⟨q, hq, hy⟩ => by
            rcases hC.total hp hq with hpq | hqp
            · exact ⟨q, hq, q.sub.mul_mem (hpq.1 hx) hy⟩
            · exact ⟨p, hp, p.sub.mul_mem hx (hqp.1 hy)⟩
          inv_mem' := fun {x} ⟨p, hp, hx⟩ => ⟨p, hp, p.sub.inv_mem hx⟩
          algebraMap_mem' := fun f => ⟨p₀, hp₀, p₀.sub.algebraMap_mem f⟩ }
      have hU_diff : U.IsDifferentialIntermediateField D_E₁ :=
        fun _ ⟨p, hp, hx⟩ => ⟨p, hp, p.diff hx⟩
      have hchoose_eq : ∀ {x : U} {p q : PartialPVExt D_E₁ D_K g₀},
          p ∈ C → q ∈ C → (hx : x.1 ∈ p.sub) → (hy : x.1 ∈ q.sub) →
          p.hom ⟨x.1, hx⟩ = q.hom ⟨x.1, hy⟩ := by
        intro x p q hp hq hx hy
        rcases hC.total hp hq with hpq | hqp
        · exact (hpq.2 ⟨x.1, hx⟩).symm
        · exact hqp.2 ⟨x.1, hy⟩
      let homU_fun : U → K := fun x => (x.2.choose).hom ⟨x.1, x.2.choose_spec.2⟩
      have homU_eval : ∀ (x : U) {p : PartialPVExt D_E₁ D_K g₀} (hp : p ∈ C)
          (hx : x.1 ∈ p.sub), homU_fun x = p.hom ⟨x.1, hx⟩ := fun x p hp hx =>
        hchoose_eq x.2.choose_spec.1 hp x.2.choose_spec.2 hx
      let homU : U →+* K :=
        { toFun := homU_fun
          map_one' := by rw [homU_eval (1 : U) hp₀ p₀.sub.one_mem]; exact p₀.hom.map_one
          map_mul' := fun x y => by
            obtain ⟨px, hpx, hx⟩ := x.2; obtain ⟨py, hpy, hy⟩ := y.2
            rcases hC.total hpx hpy with hpq | hqp
            · rw [homU_eval (x * y) hpy (py.sub.mul_mem (hpq.1 hx) hy),
                homU_eval x hpy (hpq.1 hx), homU_eval y hpy hy]
              exact py.hom.map_mul ⟨x.1, hpq.1 hx⟩ ⟨y.1, hy⟩
            · rw [homU_eval (x * y) hpx (px.sub.mul_mem hx (hqp.1 hy)),
                homU_eval x hpx hx, homU_eval y hpx (hqp.1 hy)]
              exact px.hom.map_mul ⟨x.1, hx⟩ ⟨y.1, hqp.1 hy⟩
          map_zero' := by rw [homU_eval (0 : U) hp₀ p₀.sub.zero_mem]; exact p₀.hom.map_zero
          map_add' := fun x y => by
            obtain ⟨px, hpx, hx⟩ := x.2; obtain ⟨py, hpy, hy⟩ := y.2
            rcases hC.total hpx hpy with hpq | hqp
            · rw [homU_eval (x + y) hpy (py.sub.add_mem (hpq.1 hx) hy),
                homU_eval x hpy (hpq.1 hx), homU_eval y hpy hy]
              exact py.hom.map_add ⟨x.1, hpq.1 hx⟩ ⟨y.1, hy⟩
            · rw [homU_eval (x + y) hpx (px.sub.add_mem hx (hqp.1 hy)),
                homU_eval x hpx hx, homU_eval y hpx (hqp.1 hy)]
              exact px.hom.map_add ⟨x.1, hx⟩ ⟨y.1, hqp.1 hy⟩ }
      refine ⟨⟨U, hU_diff, homU, fun x => ?_, fun f => ?_⟩, fun p hp => ?_⟩
      · obtain ⟨p, hp, hx⟩ := x.2
        change homU_fun (hU_diff.restrictDerivation x) = D_K (homU_fun x)
        rw [homU_eval (hU_diff.restrictDerivation x) hp (p.diff hx), homU_eval x hp hx]
        exact p.hom_diff ⟨x.1, hx⟩
      · change homU_fun (algebraMap F₁ U f) = g₀ f
        rw [homU_eval (algebraMap F₁ U f) hp₀ (p₀.sub.algebraMap_mem f)]; exact p₀.hom_base f
      · exact ⟨fun _ hx => ⟨p, hp, hx⟩, fun x => homU_eval _ hp x.2⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne
      exact ⟨botPartialPVExt hPV₁.1 g₀ hg₀, fun _ h => (Set.notMem_empty _ h).elim⟩
  obtain ⟨m, hm⟩ := zorn_le hex_ub
  have hm_top : m.sub = ⊤ := by
    by_contra hne
    have hnot : ¬ ({x : E₁ | ∃ (n : ℕ) (a : Fin n → F₁), x ∈ solutionSpace D_E₁ a} ⊆
        (m.sub : Set E₁)) := fun hsub =>
      hne (eq_top_iff.mpr (hPV₁.2.2.2 ▸ (diffAdjoin_le_iff m.diff).mpr hsub))
    rw [Set.not_subset] at hnot
    obtain ⟨x₀, ⟨n, a, hx₀_sol⟩, hx₀_not⟩ := hnot
    let L := diffAdjoin F₁ D_E₁ (solutionSpace D_E₁ a : Set E₁)
    let N := m.sub ⊔ L
    have hN_diff := isDifferentialIntermediateField_sup m.diff
      (isDifferentialIntermediateField_diffAdjoin hPV₁.1 (solutionSpace D_E₁ a : Set E₁))
    have hMN : m.sub ≤ N := le_sup_left
    let _ : Algebra m.sub N := (IntermediateField.inclusion hMN).toRingHom.toAlgebra
    have hCharM : CharZero m.sub :=
      charZero_of_injective_algebraMap (algebraMap F₁ m.sub).injective
    have hm_nnc : Derivation.HasNoNewConstants D_F₁ m.diff.restrictDerivation :=
      (hasNoNewConstants_of_tower (isDiffExtension_restrictDerivation_left hPV₁.1 m.diff)
        (isDiffExtension_restrictDerivation_right m.diff) hPV₁.2.1).1
    have : IsAlgClosed m.diff.restrictDerivation.constantSubfield :=
      isAlgClosed_constantSubfield_of_hasNoNewConstants
        (isDiffExtension_restrictDerivation_left hPV₁.1 m.diff) hm_nnc
    have hPV_N := isPicardVessiotExtFor_sup_diffAdjoin_solutionSpace hPV₁.1 hPV₁.2.1
      m.diff hN_diff hMN (fun j => algebraMap F₁ m.sub (a j)) (hPV₁.2.2.1 a) rfl
    let M' := m.hom.fieldRange
    have hM'_diff : ∀ y : M', D_K y.1 ∈ M' :=
      isDifferentialAlgHom_fieldRange_mem_deriv m.hom m.hom_diff
    let D_M' : Derivation ℤ M' M' :=
      { toFun := fun y => ⟨D_K y.1, hM'_diff y⟩
        map_add' := fun u v => Subtype.ext (D_K.map_add u.1 v.1)
        map_smul' := fun r u => Subtype.ext (D_K.map_smul r u.1)
        map_one_eq_zero' := Subtype.ext D_K.map_one_eq_zero
        leibniz' := fun u v => Subtype.ext (D_K.leibniz u.1 v.1) }
    let eM : m.sub ≃+* M' :=
      RingEquiv.ofBijective (m.hom.codRestrict M'.toSubring fun x => ⟨x, rfl⟩)
        ⟨fun _ _ h => m.hom.injective (congrArg Subtype.val h),
         fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
    have heM : ∀ x : m.sub, eM (m.diff.restrictDerivation x) = D_M' (eM x) := fun x =>
      Subtype.ext (m.hom_diff x)
    have hfullK_a : HasFullSolutionSet D_K
        (fun j => algebraMap M' K (eM (algebraMap F₁ m.sub (a j)))) := by
      have hsol_eq : solutionSpace D_K
          (fun j => algebraMap M' K (eM (algebraMap F₁ m.sub (a j)))) =
          solutionSpace D_K (f₀ ∘ a) := by
        ext y
        simp only [mem_solutionSpace_iff, monicLinearDiffOp_apply, Function.comp_apply,
          Algebra.algebraMap_self, RingHom.id_apply]
        have heq : ∀ j : Fin n,
            algebraMap M' K (eM (algebraMap F₁ m.sub (a j))) = algebraMap F₂ K (f₀ (a j)) :=
          fun j => m.hom_base (a j)
        simp_rw [heq]
      rw [hasFullSolutionSet_iff, hsol_eq]; exact h_full (f₀ ∘ a)
    obtain ⟨ψ, hψ_diff, hψ_base⟩ :=
      exists_diffRingHom_of_isPicardVessiotExtFor (fun _ => rfl) eM heM hPV_N hfullK_a
    let n' : PartialPVExt D_E₁ D_K g₀ :=
      { sub := N, diff := hN_diff, hom := ψ, hom_diff := hψ_diff
        hom_base := fun f => by
          have h1 := hψ_base (algebraMap F₁ m.sub f)
          change ψ (algebraMap F₁ N f) = m.hom (algebraMap F₁ m.sub f) at h1
          exact h1.trans (m.hom_base f) }
    exact hx₀_not ((hm (b := n') ⟨hMN, fun x => hψ_base x⟩).1
      ((le_sup_right : L ≤ N) (subset_diffAdjoin D_E₁ _ hx₀_sol)))
  let topEquiv : E₁ ≃+* m.sub :=
    RingEquiv.ofBijective
      ((RingHom.id E₁).codRestrict m.sub.toSubring fun _ =>
        hm_top ▸ (IntermediateField.mem_top : _ ∈ (⊤ : IntermediateField F₁ E₁)))
      ⟨fun _ _ h => congrArg Subtype.val h, fun x => ⟨x.1, Subtype.ext rfl⟩⟩
  refine ⟨m.hom.comp topEquiv.toRingHom, fun x => ?_, fun f => ?_⟩
  · have hd : m.diff.restrictDerivation (topEquiv x) = topEquiv (D_E₁ x) := Subtype.ext rfl
    change m.hom (topEquiv (D_E₁ x)) = D_K (m.hom (topEquiv x)); rw [← hd, m.hom_diff]
  · have hf : topEquiv (algebraMap F₁ E₁ f) = algebraMap F₁ m.sub f := Subtype.ext rfl
    change m.hom (topEquiv (algebraMap F₁ E₁ f)) = g₀ f; rw [hf]; exact m.hom_base f

/-- **Universal Extension for `IsPVClosure`**: over characteristic zero with algebraically closed
constant fields, any differential ring homomorphism `f₀ : F₁ →+* F₂` into a no-new-constants
differential extension `(K, D_K)` of `(F₂, D_F₂)` in which every linear homogeneous differential
equation over `K` has a full solution set extends to a differential ring homomorphism
`E₁ →+* K` from any single-step Picard--Vessiot closure `(E₁, D_E₁)` of `(F₁, D_F₁)`. -/
theorem exists_ringHom_of_isPVClosure
    {F₁ : Type u} {E₁ : Type v} {F₂ : Type w} {K : Type z}
    [Field F₁] [CharZero F₁] [Field E₁] [Algebra F₁ E₁] [Field F₂] [Field K] [Algebra F₂ K]
    {D_F₁ : Derivation ℤ F₁ F₁} [IsAlgClosed D_F₁.constantSubfield]
    {D_E₁ : Derivation ℤ E₁ E₁} (hPV₁ : IsPVClosure D_F₁ D_E₁)
    {D_F₂ : Derivation ℤ F₂ F₂} [IsAlgClosed D_F₂.constantSubfield] {D_K : Derivation ℤ K K}
    (h_ext₂ : IsDiffExtension D_F₂ D_K) (h_nnc₂ : Derivation.HasNoNewConstants D_F₂ D_K)
    (h_full : ∀ {n : ℕ} (a : Fin n → K), HasFullSolutionSet D_K a)
    (f₀ : F₁ →+* F₂) (hf₀ : ∀ x : F₁, f₀ (D_F₁ x) = D_F₂ (f₀ x)) :
    ∃ φ : E₁ →+* K, (∀ x : E₁, φ (D_E₁ x) = D_K (φ x)) ∧
      (∀ f : F₁, φ (algebraMap F₁ E₁ f) = algebraMap F₂ K (f₀ f)) :=
  have : IsAlgClosed D_K.constantSubfield :=
    isAlgClosed_constantSubfield_of_hasNoNewConstants h_ext₂ h_nnc₂
  exists_ringHom_of_isPVClosure_base hPV₁ h_ext₂ (fun {n} a => by
    have hsol : solutionSpace (F := F₂) D_K a =
        solutionSpace (F := K) D_K (fun j => algebraMap F₂ K (a j)) := by
      ext y; simp [mem_solutionSpace_iff, monicLinearDiffOp_apply]
    rw [hasFullSolutionSet_iff, hsol]; exact h_full _) f₀ hf₀

/-- **Uniqueness of Single-Step Picard--Vessiot Closures**: any two single-step Picard--Vessiot
closures `(E₁, D_E₁)` and `(E₂, D_E₂)` of `(F, D_F)` are differentially `F`-isomorphic. -/
theorem exists_diffAlgEquiv_of_isPVClosure {F E₁ E₂ : Type*} [Field F] [CharZero F]
    [Field E₁] [Field E₂] [Algebra F E₁] [Algebra F E₂]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {D_E₁ : Derivation ℤ E₁ E₁} {D_E₂ : Derivation ℤ E₂ E₂}
    (hPV₁ : IsPVClosure D_F D_E₁) (hPV₂ : IsPVClosure D_F D_E₂) :
    ∃ e : E₁ ≃ₐ[F] E₂, Derivation.IsDifferentialAlgEquiv D_E₁ D_E₂ e := by
  have : IsAlgClosed D_E₂.constantSubfield :=
    isAlgClosed_constantSubfield_of_hasNoNewConstants hPV₂.1 hPV₂.2.1
  obtain ⟨φ, hφ_diff, hφ_base⟩ :=
    exists_ringHom_of_isPVClosure_base hPV₁ hPV₂.1 (fun {n} a => hPV₂.2.2.1 a)
      (RingHom.id F) (fun _ => rfl)
  let φ_alg : E₁ →ₐ[F] E₂ := { toRingHom := φ, commutes' := fun f => hφ_base f }
  have hrange_diff : φ_alg.fieldRange.IsDifferentialIntermediateField D_E₂ := fun x hx =>
    isDifferentialAlgHom_fieldRange_mem_deriv φ hφ_diff ⟨x, hx⟩
  let eR : E₁ ≃+* φ_alg.fieldRange :=
    RingEquiv.ofBijective (φ.codRestrict φ_alg.fieldRange.toSubring fun x => ⟨x, rfl⟩)
      ⟨fun _ _ h => φ.injective (congrArg Subtype.val h), fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  have heR_diff : ∀ x : E₁, eR (D_E₁ x) = hrange_diff.restrictDerivation (eR x) := fun x =>
    Subtype.ext (hφ_diff x)
  have hsol_sub : {y : E₂ | ∃ (n : ℕ) (a : Fin n → F), y ∈ solutionSpace D_E₂ a} ⊆
      (φ_alg.fieldRange : Set E₂) := by
    rintro y ⟨n, a, hy⟩
    have hfull₁_E : HasFullSolutionSet D_E₁ (fun j => algebraMap F E₁ (a j)) := by
      have hsol : solutionSpace (F := E₁) D_E₁ (fun j => algebraMap F E₁ (a j)) =
          solutionSpace (F := F) D_E₁ a := by
        ext y; simp [mem_solutionSpace_iff, monicLinearDiffOp_apply]
      rw [hasFullSolutionSet_iff, hsol]
      exact hPV₁.2.2.1 a
    have hfull₁ := hasFullSolutionSet_of_ringEquiv eR heR_diff hfull₁_E
    have hfullR : HasFullSolutionSet hrange_diff.restrictDerivation
        (fun j => (⟨algebraMap F E₂ (a j), φ_alg.fieldRange.algebraMap_mem (a j)⟩ :
          φ_alg.fieldRange)) := by
      have heq : (fun j => (⟨algebraMap F E₂ (a j), φ_alg.fieldRange.algebraMap_mem (a j)⟩ :
          φ_alg.fieldRange)) = eR ∘ (fun j => algebraMap F E₁ (a j)) :=
        funext fun j => Subtype.ext (hφ_base (a j)).symm
      exact heq ▸ hfull₁
    exact solutionSpace_sub_of_hasFullSolutionSet hPV₂.1 hPV₂.2.1 hrange_diff
      (fun j => φ_alg.fieldRange.algebraMap_mem (a j)) hfullR y hy
  have htop_le : (⊤ : IntermediateField F E₂) ≤ φ_alg.fieldRange :=
    hPV₂.2.2.2 ▸ (diffAdjoin_le_iff hrange_diff).mpr hsol_sub
  exact ⟨AlgEquiv.ofBijective φ_alg ⟨φ_alg.injective, fun y =>
    let ⟨x, hx⟩ := htop_le IntermediateField.mem_top; ⟨x, hx⟩⟩, hφ_diff⟩

/-- **Base-Isomorphism Extension for Single-Step Picard--Vessiot Closures**: any differential field
isomorphism `f₀ : F₁ ≃+* F₂` extends to a differential field isomorphism `E₁ ≃+* E₂` between
single-step Picard--Vessiot closures. -/
theorem exists_ringEquiv_of_isPVClosure {F₁ F₂ E₁ E₂ : Type*} [Field F₁] [CharZero F₁]
    [Field F₂] [Field E₁] [Field E₂] [Algebra F₁ E₁] [Algebra F₂ E₂]
    {D_F₁ : Derivation ℤ F₁ F₁} [IsAlgClosed D_F₁.constantSubfield]
    {D_F₂ : Derivation ℤ F₂ F₂} {D_E₁ : Derivation ℤ E₁ E₁} {D_E₂ : Derivation ℤ E₂ E₂}
    (f₀ : F₁ ≃+* F₂) (hf₀ : ∀ x : F₁, f₀ (D_F₁ x) = D_F₂ (f₀ x))
    (hPV₁ : IsPVClosure D_F₁ D_E₁) (hPV₂ : IsPVClosure D_F₂ D_E₂) :
    ∃ φ : E₁ ≃+* E₂, (∀ x : E₁, φ (D_E₁ x) = D_E₂ (φ x)) ∧
      (∀ f : F₁, φ (algebraMap F₁ E₁ f) = algebraMap F₂ E₂ (f₀ f)) := by
  let alg₁₂ : Algebra F₁ E₂ := ((algebraMap F₂ E₂).comp f₀.toRingHom).toAlgebra
  have halg_eq : ∀ f : F₁, @algebraMap F₁ E₂ _ _ alg₁₂ f = algebraMap F₂ E₂ (f₀ f) := fun _ => rfl
  have hPV₂' : @IsPVClosure F₁ E₂ _ _ alg₁₂ D_F₁ D_E₂ := by
    refine ⟨fun f => ?_, fun c hc => ?_, fun {n} a => ?_, ?_⟩
    · rw [halg_eq, hPV₂.1, ← hf₀, ← halg_eq]
    · obtain ⟨c₂, hc₂, rfl⟩ := hPV₂.2.1 c hc
      refine ⟨f₀.symm c₂, ?_, by simp [halg_eq]⟩
      rw [Derivation.mem_constantSubfield_iff]
      apply f₀.injective
      rw [hf₀, f₀.apply_symm_apply, map_zero, Derivation.mem_constantSubfield_iff.mp hc₂]
    · have hsol : @solutionSpace F₁ E₂ _ _ alg₁₂ D_E₂ n a = solutionSpace D_E₂ (f₀ ∘ a) := by
        ext y
        simp only [mem_solutionSpace_iff, monicLinearDiffOp_apply, halg_eq, Function.comp_apply]
      rw [@hasFullSolutionSet_iff F₁ E₂ _ _ alg₁₂, hsol]
      exact hPV₂.2.2.1 (f₀ ∘ a)
    · let S₁ := {x : E₂ | ∃ (n : ℕ) (a : Fin n → F₁),
        x ∈ @solutionSpace F₁ E₂ _ _ alg₁₂ D_E₂ n a}
      let S₂ := {x : E₂ | ∃ (n : ℕ) (a : Fin n → F₂), x ∈ solutionSpace D_E₂ a}
      have hS_eq : S₁ = S₂ := by
        ext y; constructor
        · rintro ⟨n, a, hy⟩
          refine ⟨n, f₀ ∘ a, ?_⟩
          simpa only [mem_solutionSpace_iff, monicLinearDiffOp_apply, halg_eq,
            Function.comp_apply] using hy
        · rintro ⟨n, a, hy⟩
          refine ⟨n, f₀.symm ∘ a, ?_⟩
          simpa only [mem_solutionSpace_iff, monicLinearDiffOp_apply, halg_eq,
            Function.comp_apply, f₀.apply_symm_apply] using hy
      let L₁ := @diffAdjoin F₁ _ E₂ _ alg₁₂ D_E₂ S₁
      let L₂ : IntermediateField F₂ E₂ :=
        { L₁.toSubfield with
          algebraMap_mem' := fun y => by
            have : algebraMap F₂ E₂ y = @algebraMap F₁ E₂ _ _ alg₁₂ (f₀.symm y) := by
              simp [halg_eq]
            rw [this]
            exact L₁.algebraMap_mem (f₀.symm y) }
      have hL₂_top : diffAdjoin F₂ D_E₂ S₂ ≤ L₂ := by
        rw [diffAdjoin_def, IntermediateField.adjoin_le_iff]
        rintro _ ⟨k, s, hs, rfl⟩
        exact @iterate_mem_diffAdjoin F₁ E₂ _ _ alg₁₂ D_E₂ S₁ s (hS_eq ▸ hs) k
      rw [hPV₂.2.2.2, top_le_iff] at hL₂_top
      rw [eq_top_iff]
      intro x _
      exact (hL₂_top ▸ IntermediateField.mem_top : x ∈ L₂)
  obtain ⟨e, he⟩ := @exists_diffAlgEquiv_of_isPVClosure
    F₁ E₁ E₂ _ _ _ _ _ alg₁₂ D_F₁ _ D_E₁ D_E₂ hPV₁ hPV₂'
  exact ⟨e.toRingEquiv, he, fun f => e.commutes f⟩

end SingleStepPVClosure

end Papers.arxiv_2203_00705
