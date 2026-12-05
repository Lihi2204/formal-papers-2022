module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fattoum Harrathi, Sami Mabrouk, Othmen Ncib, Sergei Silvestrov, "Kupershmidt operators on
Hom-Malcev algebras and their deformation", arXiv:2205.03762 (v1),
https://arxiv.org/abs/2205.03762 (DOI: 10.1142/S0219887823500469). Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2205_03762.HomPreMalcev
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Infinitesimal Deformations of Kupershmidt Operators and Nijenhuis Elements

Morphisms and isomorphisms of Kupershmidt operators, one-parameter infinitesimal deformations and
induced Hom-pre-Malcev / Hom-Malcev deformations, equivalence and triviality of deformations,
Nijenhuis elements (Definition 4.5), Nijenhuis operators on Hom-pre-Malcev algebras
(Definition 4.6), a 3D sharpness counterexample for verbatim `IsNijenhuisElement`, and a 5D non-Lie
twisted Hom-Malcev witness for Section 4 of Harrathi, Mabrouk, Ncib, and Silvestrov
(`arXiv:2205.03762v1`), proved under standard Lean axioms.

## Main declarations
* `HomMalcev`: `homBracketHomSymmOfBijective`, `IsKupershmidtMorphism.toHomPreMalcevHom`,
  `IsKupershmidtMorphism.toAssociatedHomBracketHom`, `isKupershmidtInfDeformation_iff_conditions`,
  `IsKupershmidtInfDeformation.isHPMInfDeformation`, `kupershmidtDeformBracket`,
  `IsKupershmidtInfDeformation.isHomMalcevInfDeformation`, `IsEquivalenceElement.conditions`,
  `nijenhuisDeformGenerator`, `IsTrivialDeformation.exists_isStrongNijenhuisElement`,
  `IsStrongNijenhuisElement.trivial_infDeformation`,
  `IsStrongNijenhuisElement.isNijenhuis_kupershmidtHomPreMalcev`,
  `IsStrongNijenhuisElement.isNijenhuis_kupershmidtAssociatedHomBracket`,
  `verbatimNijenhuisCounterexample_sharpness`, `twistedMalcev5DNijenhuis_joint_witness`.
* `HomPreMalcev`: `IsNijenhuis.toHomBracketAlgebra`,
  `IsNijenhuis.toHomBracketAlgebra_of_isMultiplicative`.

## Source correspondence
* `main.tex` (`arXiv:2205.03762v1`), Section 4
  (`\label{sec:infdef}`, lines 1416–1655): `\label{morphism of O-operators}`,
  `\label{defi:isocon1}`–`\label{defi:isocon3}`, Proposition 4.1, Proposition 4.2,
  Corollary 4.1, Definition 4.5 (`Nij(T)`), `\label{eq:Nij1}`–`\label{eq:Nij3}`, Definition 4.6,
  Propositions 4.3 and 4.4.

## Formalization Notes
* In `\label{thm:trivial}` and Proposition 4.4, the derivation laws for `ad_x` on `A` and `ϱ(x)` on
  `V` (together with `α([x, y]) = [x, α(y)]`, automatic when `A` is multiplicative) are needed
  alongside `\label{eq:Nij1}`–`\label{eq:Nij3}` (`IsStrongNijenhuisElement`; counterexample
  `verbatimNijenhuisCounterexample_sharpness` on `abelianHomMalcev K (Fin 3 → K)`).
* Extracting linear and quadratic `t`-coefficients in `\label{eq:deform1}`–`\label{eq:deform2}` and
  `\label{eq:Nij1}`–`\label{eq:Nij2}` uses `2`-torsion-freeness (`[IsAddTorsionFree]` or
  `[Invertible (2 : R)]`).
-/

public section

namespace Papers.arxiv_2205_03762
namespace HomMalcev

/-! ### 1. Morphisms and Isomorphisms of Kupershmidt Operators & Proposition 4.1 -/
section KupershmidtMorphisms
variable {R M N V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup V] [Module R V]
  {A : _root_.HomBracketAlgebra R M} {B : _root_.HomBracketAlgebra R N}

/-- Inverse `_root_.HomBracketHom` associated to a bijective `_root_.HomBracketHom`. -/
noncomputable def homBracketHomSymmOfBijective (f : _root_.HomBracketHom A B)
    (hf : Function.Bijective f) : _root_.HomBracketHom B A where
  toLinearMap := (LinearEquiv.ofBijective f.toLinearMap hf).symm.toLinearMap
  map_twist' x := by
    set e := LinearEquiv.ofBijective f.toLinearMap hf
    refine e.injective ?_
    have hfx : f (e.symm x) = x := e.apply_symm_apply x
    change e (e.symm (B.twist x)) = f (A.twist (e.symm x))
    rw [e.apply_symm_apply, f.map_twist (e.symm x), hfx]
  map_bracket' x y := by
    set e := LinearEquiv.ofBijective f.toLinearMap hf
    refine e.injective ?_
    have hfx : f (e.symm x) = x := e.apply_symm_apply x
    have hfy : f (e.symm y) = y := e.apply_symm_apply y
    change e (e.symm (B.bracket x y)) = f (A.bracket (e.symm x) (e.symm y))
    rw [e.apply_symm_apply, f.map_bracket (e.symm x) (e.symm y), hfx, hfy]
/-- Definitional unfolding of `homBracketHomSymmOfBijective`. -/
theorem homBracketHomSymmOfBijective_def (f : _root_.HomBracketHom A B)
    (hf : Function.Bijective f) (y : N) :
    homBracketHomSymmOfBijective f hf y =
      (LinearEquiv.ofBijective f.toLinearMap hf).symm y := by rfl
/-- Underlying linear map of `homBracketHomSymmOfBijective`. -/
@[simp, grind =] theorem homBracketHomSymmOfBijective_toLinearMap
    (f : _root_.HomBracketHom A B) (hf : Function.Bijective f) :
    (homBracketHomSymmOfBijective f hf).toLinearMap =
      (LinearEquiv.ofBijective f.toLinearMap hf).symm.toLinearMap := by rfl
/-- Pointwise evaluation of `homBracketHomSymmOfBijective`. -/
@[grind =] theorem homBracketHomSymmOfBijective_apply (f : _root_.HomBracketHom A B)
    (hf : Function.Bijective f) (y : N) :
    homBracketHomSymmOfBijective f hf y =
      (LinearEquiv.ofBijective f.toLinearMap hf).symm y := by rfl
/-- Right-inverse law `f (homBracketHomSymmOfBijective f hf y) = y`. -/
@[simp, grind =] theorem apply_homBracketHomSymmOfBijective (f : _root_.HomBracketHom A B)
    (hf : Function.Bijective f) (y : N) :
    f (homBracketHomSymmOfBijective f hf y) = y :=
  (LinearEquiv.ofBijective f.toLinearMap hf).apply_symm_apply y
/-- Left-inverse law `homBracketHomSymmOfBijective f hf (f x) = x`. -/
@[simp, grind =] theorem homBracketHomSymmOfBijective_apply_self (f : _root_.HomBracketHom A B)
    (hf : Function.Bijective f) (x : M) :
    homBracketHomSymmOfBijective f hf (f x) = x :=
  (LinearEquiv.ofBijective f.toLinearMap hf).symm_apply_apply x
/-- `homBracketHomSymmOfBijective` is bijective. -/
theorem bijective_homBracketHomSymmOfBijective (f : _root_.HomBracketHom A B)
    (hf : Function.Bijective f) : Function.Bijective (homBracketHomSymmOfBijective f hf) :=
  (LinearEquiv.ofBijective f.toLinearMap hf).symm.bijective

variable {ϱ : M →ₗ[R] Module.End R V} {β : Module.End R V} {T'' T' T : V →ₗ[R] M}
  {ψA φA : _root_.HomBracketHom A A} {ψV φV : Module.End R V}

/-- Identity morphism `(_root_.HomBracketHom.id A, LinearMap.id)` of a Kupershmidt operator
`T`. -/
theorem IsKupershmidtMorphism.id (A : _root_.HomBracketAlgebra R M) (ϱ : M →ₗ[R] Module.End R V)
    (β : Module.End R V) (T : V →ₗ[R] M) :
    IsKupershmidtMorphism A ϱ β T T (_root_.HomBracketHom.id A) LinearMap.id :=
  ⟨by ext; rfl, by ext; rfl, fun _ _ ↦ rfl⟩
/-- Composition of morphisms of Kupershmidt operators. -/
theorem IsKupershmidtMorphism.comp (hg : IsKupershmidtMorphism A ϱ β T' T ψA ψV)
    (hf : IsKupershmidtMorphism A ϱ β T'' T' φA φV) :
    IsKupershmidtMorphism A ϱ β T'' T (ψA.comp φA) (ψV ∘ₗ φV) := by
  obtain ⟨hg1, hg2, hg3⟩ := isKupershmidtMorphism_iff.mp hg
  obtain ⟨hf1, hf2, hf3⟩ := isKupershmidtMorphism_iff.mp hf
  refine isKupershmidtMorphism_iff.mpr ⟨LinearMap.ext fun a ↦ ?_,
    by rw [LinearMap.comp_assoc, hf2, ← LinearMap.comp_assoc, hg2, LinearMap.comp_assoc],
    fun x a ↦ by simp only [LinearMap.comp_apply, _root_.HomBracketHom.comp_apply, hf3, hg3]⟩
  have hga : T (ψV (φV a)) = ψA (T' (φV a)) := LinearMap.congr_fun hg1 (φV a)
  have hfa : T' (φV a) = φA (T'' a) := LinearMap.congr_fun hf1 a
  change T (ψV (φV a)) = ψA (φA (T'' a))
  rw [hga, hfa]
/-- Reflexivity of Kupershmidt operator isomorphisms. -/
theorem IsKupershmidtIsomorphism.refl (A : _root_.HomBracketAlgebra R M)
    (ϱ : M →ₗ[R] Module.End R V) (β : Module.End R V) (T : V →ₗ[R] M) :
    IsKupershmidtIsomorphism A ϱ β T T (_root_.HomBracketHom.id A) LinearMap.id :=
  ⟨IsKupershmidtMorphism.id A ϱ β T, Function.bijective_id, Function.bijective_id⟩
/-- Composition of isomorphisms of Kupershmidt operators. -/
theorem IsKupershmidtIsomorphism.comp (hg : IsKupershmidtIsomorphism A ϱ β T' T ψA ψV)
    (hf : IsKupershmidtIsomorphism A ϱ β T'' T' φA φV) :
    IsKupershmidtIsomorphism A ϱ β T'' T (ψA.comp φA) (ψV ∘ₗ φV) :=
  ⟨hg.1.comp hf.1, hg.2.1.comp hf.2.1, hg.2.2.comp hf.2.2⟩
/-- Symmetry of Kupershmidt operator isomorphisms via `LinearEquiv.ofBijective`. -/
theorem IsKupershmidtIsomorphism.symm (hIso : IsKupershmidtIsomorphism A ϱ β T' T φA φV) :
    IsKupershmidtIsomorphism A ϱ β T T' (homBracketHomSymmOfBijective φA hIso.2.1)
      (LinearEquiv.ofBijective φV hIso.2.2).symm.toLinearMap := by
  set eV := LinearEquiv.ofBijective φV hIso.2.2
  refine isKupershmidtIsomorphism_iff.mpr ⟨isKupershmidtMorphism_iff.mpr
    ⟨LinearMap.ext fun a ↦ hIso.2.1.1 ?_, LinearMap.ext fun a ↦ eV.injective ?_,
      fun x a ↦ eV.injective ?_⟩,
    bijective_homBracketHomSymmOfBijective φA hIso.2.1, eV.symm.bijective⟩
  · have h1a := LinearMap.congr_fun hIso.1.1 (eV.symm a)
    simp only [LinearMap.comp_apply] at h1a
    change φA (T' (eV.symm a)) = φA ((homBracketHomSymmOfBijective φA hIso.2.1) (T a))
    rw [apply_homBracketHomSymmOfBijective]
    exact h1a.symm.trans (congrArg T (eV.apply_symm_apply a))
  · have h2a := LinearMap.congr_fun hIso.1.2.1 (eV.symm a); simp only [LinearMap.comp_apply] at h2a
    exact (eV.apply_symm_apply _).trans <| (congrArg β (eV.apply_symm_apply a).symm).trans h2a.symm
  · calc eV (eV.symm (ϱ x a)) = ϱ x a := eV.apply_symm_apply _
      _ = ϱ (φA (homBracketHomSymmOfBijective φA hIso.2.1 x)) (φV (eV.symm a)) := by
          rw [apply_homBracketHomSymmOfBijective, show φV (eV.symm a) = eV (eV.symm a) from rfl,
            eV.apply_symm_apply]
      _ = eV (ϱ (homBracketHomSymmOfBijective φA hIso.2.1 x) (eV.symm a)) := (hIso.1.2.2 _ _).symm

section InducedHoms
variable (hRep : IsRepresentation A ϱ β) (hKup' : IsKupershmidt A ϱ β T')
  (hKup : IsKupershmidt A ϱ β T) (hMor : IsKupershmidtMorphism A ϱ β T' T φA φV)

/-- Any morphism `(φA, φV)` from `T'` to `T` induces a `HomPreMalcevHom` `φV` between the
Kupershmidt-induced Hom-pre-Malcev algebras. -/
def IsKupershmidtMorphism.toHomPreMalcevHom :
    HomPreMalcev.HomPreMalcevHom (HomPreMalcev.kupershmidtHomPreMalcev hRep hKup')
      (HomPreMalcev.kupershmidtHomPreMalcev hRep hKup) where
  toLinearMap := φV
  map_mul' a b := by
    have h1a : T (φV a) = φA (T' a) := LinearMap.congr_fun hMor.1 a
    simp only [HomPreMalcev.kupershmidtHomPreMalcev_mul, HomPreMalcev.kupershmidtMul_apply,
      h1a, hMor.2.2 (T' a) b]
  map_twist' a := by
    simp only [HomPreMalcev.kupershmidtHomPreMalcev_twist]
    exact LinearMap.congr_fun hMor.2.1 a
/-- Definitional unfolding of `IsKupershmidtMorphism.toHomPreMalcevHom`. -/
theorem IsKupershmidtMorphism.toHomPreMalcevHom_def (a : V) :
    hMor.toHomPreMalcevHom hRep hKup' hKup a = φV a := by rfl
/-- Underlying linear map of `IsKupershmidtMorphism.toHomPreMalcevHom`. -/
@[simp, grind =] theorem IsKupershmidtMorphism.toHomPreMalcevHom_toLinearMap :
    (hMor.toHomPreMalcevHom hRep hKup' hKup).toLinearMap = φV := by rfl
/-- Pointwise evaluation of `IsKupershmidtMorphism.toHomPreMalcevHom`. -/
@[simp, grind =] theorem IsKupershmidtMorphism.toHomPreMalcevHom_apply (a : V) :
    hMor.toHomPreMalcevHom hRep hKup' hKup a = φV a := by rfl

/-- Induced `_root_.HomBracketHom` between the sub-adjacent Hom-Malcev algebras associated to `T'`
and `T`. -/
def IsKupershmidtMorphism.toAssociatedHomBracketHom :
    _root_.HomBracketHom (HomPreMalcev.kupershmidtAssociatedHomBracket hRep hKup')
      (HomPreMalcev.kupershmidtAssociatedHomBracket hRep hKup) where
  toLinearMap := φV
  map_bracket' a b := by
    have hmul := (hMor.toHomPreMalcevHom hRep hKup' hKup).map_mul
    simp only [IsKupershmidtMorphism.toHomPreMalcevHom_apply,
      HomPreMalcev.kupershmidtHomPreMalcev_mul, HomPreMalcev.kupershmidtMul_apply] at hmul
    simp only [HomPreMalcev.kupershmidtAssociatedHomBracket_bracket_apply, map_sub, hmul]
  map_twist' a := by
    simp only [HomPreMalcev.kupershmidtAssociatedHomBracket_twist]
    exact LinearMap.congr_fun hMor.2.1 a
/-- Definitional unfolding of `IsKupershmidtMorphism.toAssociatedHomBracketHom`. -/
theorem IsKupershmidtMorphism.toAssociatedHomBracketHom_def (a : V) :
    hMor.toAssociatedHomBracketHom hRep hKup' hKup a = φV a := by rfl
/-- Underlying linear map of `IsKupershmidtMorphism.toAssociatedHomBracketHom`. -/
@[simp, grind =] theorem IsKupershmidtMorphism.toAssociatedHomBracketHom_toLinearMap :
    (hMor.toAssociatedHomBracketHom hRep hKup' hKup).toLinearMap = φV := by rfl
/-- Pointwise evaluation of `IsKupershmidtMorphism.toAssociatedHomBracketHom`. -/
@[simp, grind =] theorem IsKupershmidtMorphism.toAssociatedHomBracketHom_apply (a : V) :
    hMor.toAssociatedHomBracketHom hRep hKup' hKup a = φV a := by rfl
end InducedHoms

/-- An isomorphism `(φA, φV)` of Kupershmidt operators induces bijective Hom-pre-Malcev and
sub-adjacent Hom-bracket homomorphisms on `V`. -/
theorem IsKupershmidtIsomorphism.bijective_induced (hRep : IsRepresentation A ϱ β)
    (hKup' : IsKupershmidt A ϱ β T') (hKup : IsKupershmidt A ϱ β T)
    (hIso : IsKupershmidtIsomorphism A ϱ β T' T φA φV) :
    Function.Bijective (hIso.1.toHomPreMalcevHom hRep hKup' hKup) ∧
      Function.Bijective (hIso.1.toAssociatedHomBracketHom hRep hKup' hKup) :=
  ⟨hIso.2.2, hIso.2.2⟩
end KupershmidtMorphisms

/-! ### 2. One-Parameter Infinitesimal Deformations, Proposition 4.2 & Corollary 4.1 -/
section InfinitesimalDeformations
variable {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]

private lemma eq_zero_of_add_self_torsionFree [IsAddTorsionFree M] (u : M) (h : u + u = 0) :
    u = 0 := eq_of_nsmul_eq_nsmul_of_addCommute (by decide : (2 : ℕ) ≠ 0) (AddCommute.zero_right _)
  (by rw [two_nsmul, smul_zero]; exact h)
private lemma eq_zero_of_add_self_invTwo [Invertible (2 : R)] (u : M) (h : u + u = 0) : u = 0 := by
  have h2 : (2 : R) • u = 0 := by rw [two_smul]; exact h
  rw [← one_smul R u, ← invOf_mul_self (2 : R), mul_smul, h2, smul_zero]
private lemma linear_quadratic_eq_zero {c₁ c₂ : M} (h2 : ∀ u : M, u + u = 0 → u = 0)
    (hp : ∀ t : R, t • c₁ + (t * t) • c₂ = 0) : c₁ = 0 ∧ c₂ = 0 := by
  have h1 : c₁ + c₂ = 0 := by simpa [one_smul] using hp 1
  have hm1 : -c₁ + c₂ = 0 := by
    have h := hp (-1); rwa [neg_one_smul, show (-1 : R) * (-1 : R) = 1 by ring, one_smul] at h
  have hc₂ : c₂ = 0 := h2 c₂ (by
    have hsum := congrArg₂ (· + ·) h1 hm1; simp only [add_zero] at hsum; rw [← hsum]; abel)
  exact ⟨by rwa [hc₂, add_zero] at h1, hc₂⟩

variable {A : _root_.HomBracketAlgebra R M} {ϱ : M →ₗ[R] Module.End R V} {β : Module.End R V}
  {T 𝓣 : V →ₗ[R] M}

/-- Specializing `t = 0` recovers `IsKupershmidt A ϱ β T` from `IsKupershmidtInfDeformation`. -/
theorem IsKupershmidtInfDeformation.isKupershmidt_base
    (hDef : IsKupershmidtInfDeformation A ϱ β T 𝓣) : IsKupershmidt A ϱ β T := by simpa using hDef 0
/-- Every infinitesimal deformation generator satisfies `𝓣 ∘ₗ β = A.twist ∘ₗ 𝓣`. -/
theorem IsKupershmidtInfDeformation.hom_comp
    (hDef : IsKupershmidtInfDeformation A ϱ β T 𝓣) : 𝓣 ∘ₗ β = A.twist ∘ₗ 𝓣 := by
  have h0 := (isKupershmidt_iff.mp (hDef 0)).1; have h1 := (isKupershmidt_iff.mp (hDef 1)).1
  simp only [zero_smul, add_zero] at h0
  simp only [one_smul, LinearMap.comp_add, LinearMap.add_comp, h0] at h1
  exact (add_left_cancel h1).symm
/-- Characteristic-free sufficiency of the twisting-commutation, linear, and quadratic deformation
identities for `IsKupershmidtInfDeformation A ϱ β T 𝓣`. -/
theorem isKupershmidtInfDeformation_of_conditions (hKup : IsKupershmidt A ϱ β T)
    (hComm : 𝓣 ∘ₗ β = A.twist ∘ₗ 𝓣)
    (hDef1 : ∀ a b : V, A.bracket (T a) (𝓣 b) + A.bracket (𝓣 a) (T b) =
      T (ϱ (𝓣 a) b - ϱ (𝓣 b) a) + 𝓣 (ϱ (T a) b - ϱ (T b) a))
    (hDef2 : ∀ a b : V, A.bracket (𝓣 a) (𝓣 b) = 𝓣 (ϱ (𝓣 a) b - ϱ (𝓣 b) a)) :
    IsKupershmidtInfDeformation A ϱ β T 𝓣 := by
  obtain ⟨hT1, hT2⟩ := isKupershmidt_iff.mp hKup; intro t
  refine isKupershmidt_iff.mpr ⟨by rw [LinearMap.comp_add, LinearMap.add_comp,
    LinearMap.comp_smul, LinearMap.smul_comp, hT1, hComm], fun a b ↦ sub_eq_zero.mp ?_⟩
  have hlin : t • (A.bracket (T a) (𝓣 b) + A.bracket (𝓣 a) (T b) -
      (T (ϱ (𝓣 a) b - ϱ (𝓣 b) a) + 𝓣 (ϱ (T a) b - ϱ (T b) a))) = 0 := by
    rw [sub_eq_zero.mpr (hDef1 a b), smul_zero]
  have hquad : (t * t) • (A.bracket (𝓣 a) (𝓣 b) - 𝓣 (ϱ (𝓣 a) b - ϱ (𝓣 b) a)) = 0 := by
    rw [sub_eq_zero.mpr (hDef2 a b), smul_zero]
  have hbase := sub_eq_zero.mpr (hT2 a b)
  simp only [map_sub, smul_add, smul_sub, mul_smul] at hlin hquad hbase
  calc A.bracket ((T + t • 𝓣) a) ((T + t • 𝓣) b) -
        (T + t • 𝓣) (ϱ ((T + t • 𝓣) a) b - ϱ ((T + t • 𝓣) b) a)
      = (A.bracket (T a) (T b) - (T (ϱ (T a) b) - T (ϱ (T b) a))) +
          (t • (A.bracket (T a) (𝓣 b) + A.bracket (𝓣 a) (T b)) -
            (t • (T (ϱ (𝓣 a) b) - T (ϱ (𝓣 b) a)) + t • (𝓣 (ϱ (T a) b) - 𝓣 (ϱ (T b) a)))) +
          (t • t • A.bracket (𝓣 a) (𝓣 b) - t • t • (𝓣 (ϱ (𝓣 a) b) - 𝓣 (ϱ (𝓣 b) a))) := by
        simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, map_sub,
          smul_add, smul_sub]; abel
    _ = 0 := by simp only [smul_add, smul_sub] at hlin hquad ⊢; rw [hbase, hlin, hquad]; abel

private lemma infDeformation_extract_quadratic (h2 : ∀ u : M, u + u = 0 → u = 0)
    (hDef : IsKupershmidtInfDeformation A ϱ β T 𝓣) :
    (∀ a b : V, A.bracket (T a) (𝓣 b) + A.bracket (𝓣 a) (T b) =
      T (ϱ (𝓣 a) b - ϱ (𝓣 b) a) + 𝓣 (ϱ (T a) b - ϱ (T b) a)) ∧
    ∀ a b : V, A.bracket (𝓣 a) (𝓣 b) = 𝓣 (ϱ (𝓣 a) b - ϱ (𝓣 b) a) := by
  have hpoly (a b : V) := linear_quadratic_eq_zero (R := R) h2
    (c₁ := A.bracket (T a) (𝓣 b) + A.bracket (𝓣 a) (T b) -
      (T (ϱ (𝓣 a) b - ϱ (𝓣 b) a) + 𝓣 (ϱ (T a) b - ϱ (T b) a)))
    (c₂ := A.bracket (𝓣 a) (𝓣 b) - 𝓣 (ϱ (𝓣 a) b - ϱ (𝓣 b) a)) fun t ↦ by
      have h0 := sub_eq_zero.mpr ((isKupershmidt_iff.mp hDef.isKupershmidt_base).2 a b)
      have ht := sub_eq_zero.mpr ((isKupershmidt_iff.mp (hDef t)).2 a b)
      refine Eq.trans ?_ (sub_eq_zero.mpr (ht.trans h0.symm))
      simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, map_sub,
        smul_add, smul_sub, mul_smul]; abel
  exact ⟨fun a b ↦ sub_eq_zero.mp (hpoly a b).1, fun a b ↦ sub_eq_zero.mp (hpoly a b).2⟩

/-- Over additive-torsion-free `M`, `𝓣` generates an infinitesimal deformation of `T` iff it
commutes with the twisting maps and satisfies the linear and quadratic deformation identities. -/
theorem isKupershmidtInfDeformation_iff_conditions [IsAddTorsionFree M]
    (hKup : IsKupershmidt A ϱ β T) :
    IsKupershmidtInfDeformation A ϱ β T 𝓣 ↔ 𝓣 ∘ₗ β = A.twist ∘ₗ 𝓣 ∧
      (∀ a b : V, A.bracket (T a) (𝓣 b) + A.bracket (𝓣 a) (T b) =
        T (ϱ (𝓣 a) b - ϱ (𝓣 b) a) + 𝓣 (ϱ (T a) b - ϱ (T b) a)) ∧
      ∀ a b : V, A.bracket (𝓣 a) (𝓣 b) = 𝓣 (ϱ (𝓣 a) b - ϱ (𝓣 b) a) :=
  ⟨fun hDef ↦ ⟨hDef.hom_comp,
      infDeformation_extract_quadratic eq_zero_of_add_self_torsionFree hDef⟩,
    fun ⟨hC, h1, h2⟩ ↦ isKupershmidtInfDeformation_of_conditions hKup hC h1 h2⟩
/-- When `(2 : R)` is invertible, `𝓣` generates an infinitesimal deformation of `T` iff it commutes
with the twisting maps and satisfies the linear and quadratic deformation identities. -/
theorem isKupershmidtInfDeformation_iff_conditions_of_invertible_two [Invertible (2 : R)]
    (hKup : IsKupershmidt A ϱ β T) :
    IsKupershmidtInfDeformation A ϱ β T 𝓣 ↔ 𝓣 ∘ₗ β = A.twist ∘ₗ 𝓣 ∧
      (∀ a b : V, A.bracket (T a) (𝓣 b) + A.bracket (𝓣 a) (T b) =
        T (ϱ (𝓣 a) b - ϱ (𝓣 b) a) + 𝓣 (ϱ (T a) b - ϱ (T b) a)) ∧
      ∀ a b : V, A.bracket (𝓣 a) (𝓣 b) = 𝓣 (ϱ (𝓣 a) b - ϱ (𝓣 b) a) :=
  ⟨fun hDef ↦ ⟨hDef.hom_comp,
      infDeformation_extract_quadratic (eq_zero_of_add_self_invTwo (R := R)) hDef⟩,
    fun ⟨hC, h1, h2⟩ ↦ isKupershmidtInfDeformation_of_conditions hKup hC h1 h2⟩
/-- The twisting-commutation and quadratic deformation conditions are equivalent to
`IsKupershmidt A ϱ β 𝓣`. -/
theorem isKupershmidt_iff_commuting_and_deform2 :
    (𝓣 ∘ₗ β = A.twist ∘ₗ 𝓣 ∧
        ∀ a b : V, A.bracket (𝓣 a) (𝓣 b) = 𝓣 (ϱ (𝓣 a) b - ϱ (𝓣 b) a)) ↔
      IsKupershmidt A ϱ β 𝓣 := by rw [isKupershmidt_iff, eq_comm]
/-- Over additive-torsion-free `M`, any infinitesimal deformation generator `𝓣` is Kupershmidt. -/
theorem IsKupershmidtInfDeformation.isKupershmidt_generator [IsAddTorsionFree M]
    (hDef : IsKupershmidtInfDeformation A ϱ β T 𝓣) : IsKupershmidt A ϱ β 𝓣 :=
  isKupershmidt_iff_commuting_and_deform2.mp ⟨hDef.hom_comp,
    (infDeformation_extract_quadratic eq_zero_of_add_self_torsionFree hDef).2⟩
/-- When `(2 : R)` is invertible, any infinitesimal deformation generator `𝓣` is Kupershmidt. -/
theorem IsKupershmidtInfDeformation.isKupershmidt_generator_of_invertible_two [Invertible (2 : R)]
    (hDef : IsKupershmidtInfDeformation A ϱ β T 𝓣) : IsKupershmidt A ϱ β 𝓣 :=
  isKupershmidt_iff_commuting_and_deform2.mp ⟨hDef.hom_comp,
    (infDeformation_extract_quadratic (eq_zero_of_add_self_invTwo (R := R)) hDef).2⟩
/-- If `𝓣` generates an infinitesimal deformation of `T`, then `kupershmidtMul ϱ 𝓣` generates an
infinitesimal deformation of `kupershmidtHomPreMalcev hRep hKup`. -/
theorem IsKupershmidtInfDeformation.isHPMInfDeformation (hRep : IsRepresentation A ϱ β)
    (hKup : IsKupershmidt A ϱ β T) (hDef : IsKupershmidtInfDeformation A ϱ β T 𝓣) :
    HomPreMalcev.IsHPMInfDeformation (HomPreMalcev.kupershmidtHomPreMalcev hRep hKup)
      (HomPreMalcev.kupershmidtMul ϱ 𝓣) := by
  intro t a b c d
  have hAlg : (⟨(HomPreMalcev.kupershmidtHomPreMalcev hRep hKup).toHomModule,
      (HomPreMalcev.kupershmidtHomPreMalcev hRep hKup).mul +
        t • HomPreMalcev.kupershmidtMul ϱ 𝓣⟩ : HomAlgebra R V) =
      (HomPreMalcev.kupershmidtHomPreMalcev hRep (hDef t)).toHomAlgebra :=
    HomAlgebra.ext (by simp) (by ext u v; simp [HomPreMalcev.kupershmidtMul_apply])
  rw [hAlg]
  exact (HomPreMalcev.kupershmidtHomPreMalcev hRep (hDef t)).hom_pre_malcev a b c d

/-- Sub-adjacent bracket deformation generator `ω_𝓣(a, b) = ϱ(𝓣 a) b - ϱ(𝓣 b) a`. -/
def kupershmidtDeformBracket (ϱ : M →ₗ[R] Module.End R V) (𝓣 : V →ₗ[R] M) :
    V →ₗ[R] V →ₗ[R] V :=
  HomPreMalcev.kupershmidtMul ϱ 𝓣 - (HomPreMalcev.kupershmidtMul ϱ 𝓣).flip
/-- Definitional unfolding of `kupershmidtDeformBracket`. -/
theorem kupershmidtDeformBracket_def (ϱ : M →ₗ[R] Module.End R V) (𝓣 : V →ₗ[R] M) :
    kupershmidtDeformBracket ϱ 𝓣 =
      HomPreMalcev.kupershmidtMul ϱ 𝓣 - (HomPreMalcev.kupershmidtMul ϱ 𝓣).flip := by rfl
/-- Evaluation formula for `kupershmidtDeformBracket`. -/
@[simp, grind =] theorem kupershmidtDeformBracket_apply (ϱ : M →ₗ[R] Module.End R V)
    (𝓣 : V →ₗ[R] M) (a b : V) :
    kupershmidtDeformBracket ϱ 𝓣 a b = ϱ (𝓣 a) b - ϱ (𝓣 b) a := by rfl
/-- `kupershmidtDeformBracket ϱ 𝓣` generates an infinitesimal deformation of
`kupershmidtAssociatedHomBracket hRep hKup`. -/
theorem IsKupershmidtInfDeformation.isHomMalcevInfDeformation (hRep : IsRepresentation A ϱ β)
    (hKup : IsKupershmidt A ϱ β T) (hDef : IsKupershmidtInfDeformation A ϱ β T 𝓣) :
    IsHomMalcevInfDeformation (HomPreMalcev.kupershmidtAssociatedHomBracket hRep hKup)
      (kupershmidtDeformBracket ϱ 𝓣) := by
  intro t; let Bt := HomPreMalcev.kupershmidtAssociatedHomBracket hRep (hDef t)
  have hbr : (HomPreMalcev.kupershmidtAssociatedHomBracket hRep hKup).bracket +
      t • kupershmidtDeformBracket ϱ 𝓣 = Bt.bracket := by
    ext a b; simp only [Bt, HomPreMalcev.kupershmidtAssociatedHomBracket_bracket_apply,
      kupershmidtDeformBracket_apply, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
      smul_sub]; abel
  have hMalBt : Bt.IsHomMalcev :=
    HomPreMalcev.kupershmidtAssociatedHomBracket_isHomMalcev hRep (hDef t)
  have htw : Bt.twist = β := HomPreMalcev.kupershmidtAssociatedHomBracket_twist hRep (hDef t)
  rw [hbr, HomPreMalcev.kupershmidtAssociatedHomBracket_twist, ← htw]
  exact ⟨Bt.bracket_self, (HomAlgebra.isHomMalcev_iff_homJacobian Bt).mp hMalBt⟩
end InfinitesimalDeformations

/-! ### 3. Equivalence of Deformations, Trivial Deformations & Nijenhuis Elements -/
section EquivalenceAndNijenhuis
variable {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]

/-- Element-level equivalence predicate stating that `x : M` satisfies `α(x) = x` and
`(id_M + t • ad_x, id_V + t • ϱ(x))` is a morphism from `T + t • 𝓣₂` to `T + t • 𝓣₁` for all `t`. -/
def IsEquivalenceElement (A : _root_.HomBracketAlgebra R M) (ϱ : M →ₗ[R] Module.End R V)
    (β : Module.End R V) (T 𝓣₁ 𝓣₂ : V →ₗ[R] M) (x : M) : Prop :=
  A.twist x = x ∧ ∀ t : R,
    let φM : Module.End R M := LinearMap.id + t • adjoint A x
    ∃ (hEnd : ∀ u v : M, φM (A.bracket u v) = A.bracket (φM u) (φM v))
      (hHom : ∀ u : M, φM (A.twist u) = A.twist (φM u)),
      IsKupershmidtMorphism A ϱ β (T + t • 𝓣₂) (T + t • 𝓣₁) ⟨⟨φM, hHom⟩, hEnd⟩
        (LinearMap.id + t • ϱ x)

variable {A : _root_.HomBracketAlgebra R M} {ϱ : M →ₗ[R] Module.End R V} {β : Module.End R V}
  {T 𝓣₁ 𝓣₂ 𝓣 : V →ₗ[R] M} {x : M}

/-- Definitional unfolding of `IsEquivalenceElement`. -/
theorem isEquivalenceElement_def (A : _root_.HomBracketAlgebra R M) (ϱ : M →ₗ[R] Module.End R V)
    (β : Module.End R V) (T 𝓣₁ 𝓣₂ : V →ₗ[R] M) (x : M) :
    IsEquivalenceElement A ϱ β T 𝓣₁ 𝓣₂ x = (A.twist x = x ∧ ∀ t : R,
      let φM : Module.End R M := LinearMap.id + t • adjoint A x
      ∃ (hEnd : ∀ u v : M, φM (A.bracket u v) = A.bracket (φM u) (φM v))
        (hHom : ∀ u : M, φM (A.twist u) = A.twist (φM u)),
        IsKupershmidtMorphism A ϱ β (T + t • 𝓣₂) (T + t • 𝓣₁) ⟨⟨φM, hHom⟩, hEnd⟩
          (LinearMap.id + t • ϱ x)) := by rfl
/-- Logical equivalence unfolding `IsEquivalenceElement`. -/
@[simp, grind =] theorem isEquivalenceElement_iff :
    IsEquivalenceElement A ϱ β T 𝓣₁ 𝓣₂ x ↔ A.twist x = x ∧ ∀ t : R,
      let φM : Module.End R M := LinearMap.id + t • adjoint A x
      ∃ (hEnd : ∀ u v : M, φM (A.bracket u v) = A.bracket (φM u) (φM v))
        (hHom : ∀ u : M, φM (A.twist u) = A.twist (φM u)),
        IsKupershmidtMorphism A ϱ β (T + t • 𝓣₂) (T + t • 𝓣₁) ⟨⟨φM, hHom⟩, hEnd⟩
          (LinearMap.id + t • ϱ x) := by rfl
/-- `AreEquivalentDeformations` is existential quantification over `IsEquivalenceElement`. -/
theorem areEquivalentDeformations_iff_exists_isEquivalenceElement :
    AreEquivalentDeformations A ϱ β T 𝓣₁ 𝓣₂ ↔ ∃ x : M, IsEquivalenceElement A ϱ β T 𝓣₁ 𝓣₂ x := by
  rfl
/-- Reflexivity of `AreEquivalentDeformations` via `x = 0`. -/
theorem AreEquivalentDeformations.refl (A : _root_.HomBracketAlgebra R M)
    (ϱ : M →ₗ[R] Module.End R V) (β : Module.End R V) (T 𝓣 : V →ₗ[R] M) :
    AreEquivalentDeformations A ϱ β T 𝓣 𝓣 :=
  ⟨0, map_zero A.twist, fun _ ↦ ⟨fun _ _ ↦ by simp, fun _ ↦ by simp,
    LinearMap.ext fun _ ↦ by simp, LinearMap.ext fun _ ↦ by simp, fun _ _ ↦ by
      simp only [map_zero, smul_zero, add_zero, LinearMap.id_apply]; rfl⟩⟩
/-- Any equivalence element `x` satisfies `ϱ x ∘ₗ β = β ∘ₗ ϱ x`. -/
theorem IsEquivalenceElement.commute_hom_V (hx : IsEquivalenceElement A ϱ β T 𝓣₁ 𝓣₂ x) :
    ϱ x ∘ₗ β = β ∘ₗ ϱ x := by
  obtain ⟨_, _, hMor⟩ := hx.2 1; have h := hMor.2.1
  simp only [one_smul, LinearMap.add_comp, LinearMap.comp_add, LinearMap.id_comp,
    LinearMap.comp_id] at h; exact add_left_cancel h

/-- Linear deformation generator `𝓣_x(a) = T(ϱ(x) a) + [T a, x]`. -/
def nijenhuisDeformGenerator (A : _root_.HomBracketAlgebra R M) (ϱ : M →ₗ[R] Module.End R V)
    (T : V →ₗ[R] M) (x : M) : V →ₗ[R] M := T ∘ₗ ϱ x + A.bracket.flip x ∘ₗ T
/-- Definitional unfolding of `nijenhuisDeformGenerator`. -/
theorem nijenhuisDeformGenerator_def (A : _root_.HomBracketAlgebra R M)
    (ϱ : M →ₗ[R] Module.End R V) (T : V →ₗ[R] M) (x : M) :
    nijenhuisDeformGenerator A ϱ T x = T ∘ₗ ϱ x + A.bracket.flip x ∘ₗ T := by rfl
/-- Evaluation formula for `nijenhuisDeformGenerator`. -/
@[simp, grind =] theorem nijenhuisDeformGenerator_apply (A : _root_.HomBracketAlgebra R M)
    (ϱ : M →ₗ[R] Module.End R V) (T : V →ₗ[R] M) (x : M) (a : V) :
    nijenhuisDeformGenerator A ϱ T x a = T (ϱ x a) + A.bracket (T a) x := by rfl

private lemma isEquivalenceElement_extract (h2M : ∀ u : M, u + u = 0 → u = 0)
    (h2V : ∀ v : V, v + v = 0 → v = 0) (hx : IsEquivalenceElement A ϱ β T 𝓣₁ 𝓣₂ x) :
    A.twist x = x ∧ (∀ y : M, A.twist (A.bracket x y) = A.bracket x (A.twist y)) ∧
      (∀ y z : M, A.bracket x (A.bracket y z) =
        A.bracket (A.bracket x y) z + A.bracket y (A.bracket x z)) ∧
      (∀ y z : M, A.bracket (A.bracket x y) (A.bracket x z) = 0) ∧
      (∀ a : V, (𝓣₂ - 𝓣₁) a = T (ϱ x a) + A.bracket (T a) x) ∧
      (∀ a : V, 𝓣₁ (ϱ x a) = A.bracket x (𝓣₂ a)) ∧
      (∀ (y : M) (a : V), ϱ (A.bracket x y) a = ϱ x (ϱ y a) - ϱ y (ϱ x a)) ∧
      ∀ y : M, ϱ (A.bracket x y) ∘ₗ ϱ x = 0 := by
  obtain ⟨hx0, ht⟩ := hx
  have hαbr (y : M) : A.twist (A.bracket x y) = A.bracket x (A.twist y) := by
    obtain ⟨_, hHom, _⟩ := ht 1; have hy := hHom y
    simp only [LinearMap.add_apply, LinearMap.id_coe, id_eq, one_smul, adjoint_apply, map_add] at hy
    exact (add_left_cancel hy).symm
  have hbr (y z : M) := linear_quadratic_eq_zero (R := R) h2M
    (c₁ := A.bracket (A.bracket x y) z + A.bracket y (A.bracket x z) - A.bracket x (A.bracket y z))
    (c₂ := A.bracket (A.bracket x y) (A.bracket x z)) fun t ↦ by
      obtain ⟨hEnd, _, _⟩ := ht t; refine Eq.trans ?_ (sub_eq_zero.mpr (hEnd y z).symm)
      simp only [LinearMap.add_apply, LinearMap.id_coe, id_eq, LinearMap.smul_apply, adjoint_apply,
        map_add, map_smul, smul_add, smul_sub, mul_smul]; abel
  have hdefor (a : V) := linear_quadratic_eq_zero (R := R) h2M
    (c₁ := T (ϱ x a) + A.bracket (T a) x - (𝓣₂ - 𝓣₁) a)
    (c₂ := 𝓣₁ (ϱ x a) - A.bracket x (𝓣₂ a)) fun t ↦ by
      obtain ⟨_, _, hMor⟩ := ht t
      refine Eq.trans ?_ (sub_eq_zero.mpr (LinearMap.congr_fun hMor.1 a))
      rw [A.bracket_skew (T a) x]; simp only [LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq, adjoint_apply, map_add,
        map_smul, smul_add, smul_sub, smul_neg, mul_smul]; abel
  have hrep (y : M) (a : V) := linear_quadratic_eq_zero (R := R) h2V
    (c₁ := ϱ (A.bracket x y) a - (ϱ x (ϱ y a) - ϱ y (ϱ x a)))
    (c₂ := ϱ (A.bracket x y) (ϱ x a)) fun t ↦ by
      obtain ⟨_, _, hMor⟩ := ht t
      have hmr := hMor.2.2 y a
      change ((LinearMap.id : Module.End R V) + t • ϱ x) (ϱ y a) =
        ϱ (((LinearMap.id : Module.End R M) + t • adjoint A x) y)
          (((LinearMap.id : Module.End R V) + t • ϱ x) a) at hmr
      refine Eq.trans ?_ (sub_eq_zero.mpr hmr.symm)
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
        adjoint_apply, map_add, map_smul, smul_add, smul_sub, mul_smul]; abel
  exact ⟨hx0, hαbr, fun y z ↦ (sub_eq_zero.mp (hbr y z).1).symm, fun y z ↦ (hbr y z).2,
    fun a ↦ (sub_eq_zero.mp (hdefor a).1).symm, fun a ↦ sub_eq_zero.mp (hdefor a).2,
    fun y a ↦ sub_eq_zero.mp (hrep y a).1, fun y ↦ LinearMap.ext fun a ↦ (hrep y a).2⟩

private lemma isStrongNijenhuis_of_equiv_zero (h2M : ∀ u : M, u + u = 0 → u = 0)
    (h2V : ∀ v : V, v + v = 0 → v = 0) (hx : IsEquivalenceElement A ϱ β T 0 𝓣 x) :
    IsStrongNijenhuisElement A ϱ T x ∧ x ∈ nijenhuisSet A ϱ T ∧
      𝓣 = nijenhuisDeformGenerator A ϱ T x := by
  obtain ⟨hx0, hαbr, hDer, hNij1, hdef1, hdef2, hϱbr, hNij2⟩ :=
    isEquivalenceElement_extract h2M h2V hx
  have h𝓣 : 𝓣 = nijenhuisDeformGenerator A ϱ T x := LinearMap.ext fun a ↦ by
    simpa only [sub_zero, nijenhuisDeformGenerator_apply] using hdef1 a
  have hNij : IsNijenhuisElement A ϱ T x := ⟨hx0, hNij1, hNij2, fun a ↦ by
    have h0 := (hdef2 a).symm
    rwa [LinearMap.zero_apply, h𝓣, nijenhuisDeformGenerator_apply, add_comm] at h0⟩
  exact ⟨⟨hNij, hαbr, hDer, hϱbr⟩, hNij, h𝓣⟩

/-- Over additive-torsion-free `M` and `V`, any equivalence element `x` satisfies the Nijenhuis and
deformation-equivalence identities. -/
theorem IsEquivalenceElement.conditions [IsAddTorsionFree M] [IsAddTorsionFree V]
    (hx : IsEquivalenceElement A ϱ β T 𝓣₁ 𝓣₂ x) :
    A.twist x = x ∧ (∀ y : M, A.twist (A.bracket x y) = A.bracket x (A.twist y)) ∧
      (∀ y z : M, A.bracket x (A.bracket y z) =
        A.bracket (A.bracket x y) z + A.bracket y (A.bracket x z)) ∧
      (∀ y z : M, A.bracket (A.bracket x y) (A.bracket x z) = 0) ∧
      (∀ a : V, (𝓣₂ - 𝓣₁) a = T (ϱ x a) + A.bracket (T a) x) ∧
      (∀ a : V, 𝓣₁ (ϱ x a) = A.bracket x (𝓣₂ a)) ∧
      (∀ (y : M) (a : V), ϱ (A.bracket x y) a = ϱ x (ϱ y a) - ϱ y (ϱ x a)) ∧
      ∀ y : M, ϱ (A.bracket x y) ∘ₗ ϱ x = 0 :=
  isEquivalenceElement_extract eq_zero_of_add_self_torsionFree eq_zero_of_add_self_torsionFree hx
/-- When `(2 : R)` is invertible, any equivalence element `x` satisfies the Nijenhuis and
deformation-equivalence identities. -/
theorem IsEquivalenceElement.conditions_of_invertible_two [Invertible (2 : R)]
    (hx : IsEquivalenceElement A ϱ β T 𝓣₁ 𝓣₂ x) :
    A.twist x = x ∧ (∀ y : M, A.twist (A.bracket x y) = A.bracket x (A.twist y)) ∧
      (∀ y z : M, A.bracket x (A.bracket y z) =
        A.bracket (A.bracket x y) z + A.bracket y (A.bracket x z)) ∧
      (∀ y z : M, A.bracket (A.bracket x y) (A.bracket x z) = 0) ∧
      (∀ a : V, (𝓣₂ - 𝓣₁) a = T (ϱ x a) + A.bracket (T a) x) ∧
      (∀ a : V, 𝓣₁ (ϱ x a) = A.bracket x (𝓣₂ a)) ∧
      (∀ (y : M) (a : V), ϱ (A.bracket x y) a = ϱ x (ϱ y a) - ϱ y (ϱ x a)) ∧
      ∀ y : M, ϱ (A.bracket x y) ∘ₗ ϱ x = 0 :=
  isEquivalenceElement_extract (eq_zero_of_add_self_invTwo (R := R))
    (eq_zero_of_add_self_invTwo (R := R)) hx
/-- Over additive-torsion-free `M` and `V`, any witness `x` of `IsTrivialDeformation A ϱ β T 𝓣` is
a strong Nijenhuis element with `𝓣 = nijenhuisDeformGenerator A ϱ T x`. -/
theorem IsEquivalenceElement.trivial_isStrongNijenhuisElement [IsAddTorsionFree M]
    [IsAddTorsionFree V] (hx : IsEquivalenceElement A ϱ β T 0 𝓣 x) :
    IsStrongNijenhuisElement A ϱ T x ∧ x ∈ nijenhuisSet A ϱ T ∧
      𝓣 = nijenhuisDeformGenerator A ϱ T x :=
  isStrongNijenhuis_of_equiv_zero eq_zero_of_add_self_torsionFree eq_zero_of_add_self_torsionFree hx
/-- When `(2 : R)` is invertible, any witness `x` of `IsTrivialDeformation A ϱ β T 𝓣` is a strong
Nijenhuis element with `𝓣 = nijenhuisDeformGenerator A ϱ T x`. -/
theorem IsEquivalenceElement.trivial_isStrongNijenhuisElement_of_invertible_two [Invertible (2 : R)]
    (hx : IsEquivalenceElement A ϱ β T 0 𝓣 x) :
    IsStrongNijenhuisElement A ϱ T x ∧ x ∈ nijenhuisSet A ϱ T ∧
      𝓣 = nijenhuisDeformGenerator A ϱ T x :=
  isStrongNijenhuis_of_equiv_zero (eq_zero_of_add_self_invTwo (R := R))
    (eq_zero_of_add_self_invTwo (R := R)) hx
/-- Over additive-torsion-free `M` and `V`, every trivial deformation `T + t • 𝓣` arises from a
strong Nijenhuis element `x ∈ nijenhuisSet A ϱ T`. -/
theorem IsTrivialDeformation.exists_isStrongNijenhuisElement [IsAddTorsionFree M]
    [IsAddTorsionFree V] (hTriv : IsTrivialDeformation A ϱ β T 𝓣) :
    ∃ x : M, IsStrongNijenhuisElement A ϱ T x ∧ x ∈ nijenhuisSet A ϱ T ∧
      𝓣 = nijenhuisDeformGenerator A ϱ T x :=
  let ⟨x, hx⟩ := hTriv; ⟨x, IsEquivalenceElement.trivial_isStrongNijenhuisElement hx⟩
/-- When `(2 : R)` is invertible, every trivial deformation `T + t • 𝓣` arises from a strong
Nijenhuis element `x ∈ nijenhuisSet A ϱ T`. -/
theorem IsTrivialDeformation.exists_isStrongNijenhuisElement_of_invertible_two [Invertible (2 : R)]
    (hTriv : IsTrivialDeformation A ϱ β T 𝓣) :
    ∃ x : M, IsStrongNijenhuisElement A ϱ T x ∧ x ∈ nijenhuisSet A ϱ T ∧
      𝓣 = nijenhuisDeformGenerator A ϱ T x :=
  let ⟨x, hx⟩ := hTriv
  ⟨x, IsEquivalenceElement.trivial_isStrongNijenhuisElement_of_invertible_two hx⟩
/-- Every `IsStrongNijenhuisElement` belongs to `nijenhuisSet A ϱ T`. -/
theorem IsStrongNijenhuisElement.mem_nijenhuisSet (hx : IsStrongNijenhuisElement A ϱ T x) :
    x ∈ nijenhuisSet A ϱ T := hx.1
/-- When `A` is multiplicative, `A.twist x = x` implies `∀ y, A.twist [x, y] = [x, A.twist y]`. -/
theorem IsStrongNijenhuisElement.of_isMultiplicative (hMult : A.IsMultiplicative)
    (hNij : IsNijenhuisElement A ϱ T x)
    (hDer : ∀ y z : M, A.bracket x (A.bracket y z) =
      A.bracket (A.bracket x y) z + A.bracket y (A.bracket x z))
    (hRepDer : ∀ (y : M) (a : V), ϱ (A.bracket x y) a = ϱ x (ϱ y a) - ϱ y (ϱ x a)) :
    IsStrongNijenhuisElement A ϱ T x :=
  ⟨hNij, fun y ↦ by rw [(_root_.HomBracketAlgebra.isMultiplicative_iff A).mp hMult x y, hNij.1],
    hDer, hRepDer⟩

/-! ### 4. Strong Nijenhuis Elements & Trivial Deformations -/
private lemma bracket_Ta_Tb_x (hKup : IsKupershmidt A ϱ β T)
    (hDer : ∀ y z : M, A.bracket x (A.bracket y z) =
      A.bracket (A.bracket x y) z + A.bracket y (A.bracket x z)) (a b : V) :
    A.bracket (T a) (A.bracket (T b) x) + A.bracket (A.bracket (T a) x) (T b) =
      A.bracket (T (ϱ (T a) b - ϱ (T b) a)) x := by
  rw [A.bracket_skew (T b) x, A.bracket_skew (T a) x]; simp only [map_neg, LinearMap.neg_apply]
  rw [← neg_add, add_comm (A.bracket (T a) _), ← hDer (T a) (T b),
    ← A.bracket_skew (A.bracket (T a) (T b)) x, hKup.2 a b]

/-- Twisting-commutation identity for `nijenhuisDeformGenerator A ϱ T x`. -/
theorem IsStrongNijenhuisElement.commuting_condition (hRep : IsRepresentation A ϱ β)
    (hKup : IsKupershmidt A ϱ β T) (hx : IsStrongNijenhuisElement A ϱ T x) :
    nijenhuisDeformGenerator A ϱ T x ∘ₗ β = A.twist ∘ₗ nijenhuisDeformGenerator A ϱ T x := by
  ext a; have hTβ (v : V) : A.twist (T v) = T (β v) := LinearMap.congr_fun hKup.1 v
  have hβx : β (ϱ x a) = ϱ x (β a) := by rw [← hRep.twist_apply x a, hx.1.1]
  simp only [LinearMap.comp_apply, nijenhuisDeformGenerator_apply, map_add, hTβ (ϱ x a), hβx]
  rw [A.bracket_skew (T a) x, map_neg, hx.2.1 (T a), hTβ a, A.bracket_skew (T (β a)) x]
/-- Linear Kupershmidt deformation compatibility for `nijenhuisDeformGenerator A ϱ T x`. -/
theorem IsStrongNijenhuisElement.deform1 (hKup : IsKupershmidt A ϱ β T)
    (hx : IsStrongNijenhuisElement A ϱ T x) (a b : V) :
    let 𝓣 := nijenhuisDeformGenerator A ϱ T x
    A.bracket (T a) (𝓣 b) + A.bracket (𝓣 a) (T b) =
      T (ϱ (𝓣 a) b - ϱ (𝓣 b) a) + 𝓣 (ϱ (T a) b - ϱ (T b) a) := by
  dsimp only
  have hϱ_u (c d : V) : ϱ (A.bracket (T c) x) d = ϱ (T c) (ϱ x d) - ϱ x (ϱ (T c) d) := by
    rw [A.bracket_skew (T c) x, map_neg, LinearMap.neg_apply, hx.2.2.2 (T c) d, neg_sub]
  simp only [nijenhuisDeformGenerator_apply]
  calc A.bracket (T a) (T (ϱ x b) + A.bracket (T b) x) +
        A.bracket (T (ϱ x a) + A.bracket (T a) x) (T b)
      = T (ϱ (T a) (ϱ x b) - ϱ (T (ϱ x b)) a + (ϱ (T (ϱ x a)) b - ϱ (T b) (ϱ x a))) +
          A.bracket (T (ϱ (T a) b - ϱ (T b) a)) x := by
        simp only [map_add, LinearMap.add_apply]
        rw [add_add_add_comm, hKup.2 a (ϱ x b), hKup.2 (ϱ x a) b, ← map_add T,
          bracket_Ta_Tb_x hKup hx.2.2.1 a b]
    _ = _ := by
        rw [← add_assoc, ← map_add T]; congr 2
        simp only [map_add, map_sub, LinearMap.add_apply, hϱ_u]; abel

/-- Quadratic Kupershmidt deformation compatibility for `nijenhuisDeformGenerator A ϱ T x`. -/
theorem IsStrongNijenhuisElement.deform2 (hKup : IsKupershmidt A ϱ β T)
    (hx : IsStrongNijenhuisElement A ϱ T x) (a b : V) :
    let 𝓣 := nijenhuisDeformGenerator A ϱ T x
    A.bracket (𝓣 a) (𝓣 b) = 𝓣 (ϱ (𝓣 a) b - ϱ (𝓣 b) a) := by
  dsimp only; obtain ⟨⟨_, hNij1, hNij2, hNij3⟩, _, hDer, hϱbr⟩ := hx
  let u : V → M := fun c ↦ A.bracket (T c) x; let v : V → M := fun c ↦ T (ϱ x c)
  have huu (c d : V) : A.bracket (u c) (u d) = 0 := by
    dsimp only [u]; rw [A.bracket_skew (T c) x, A.bracket_skew (T d) x]
    simp only [map_neg, LinearMap.neg_apply, neg_neg]; exact hNij1 (T c) (T d)
  have hx_uv (c : V) : A.bracket x (v c) = -A.bracket x (u c) :=
    eq_neg_of_add_eq_zero_left (by rw [← map_add, add_comm]; exact hNij3 c)
  have htriple (c d : V) : ϱ (v c) (ϱ x d) - ϱ x (ϱ (u c) d) - ϱ x (ϱ (v c) d) = 0 := by
    have hv := hϱbr (v c) d; rw [hx_uv c, map_neg, LinearMap.neg_apply] at hv
    have h1 : ϱ (v c) (ϱ x d) - ϱ x (ϱ (v c) d) = ϱ (A.bracket x (u c)) d := by
      have h' := congrArg Neg.neg hv; simp only [neg_neg, neg_sub] at h'; exact h'.symm
    have h3 : ϱ (u c) (ϱ x d) = 0 := by
      dsimp only [u]; rw [A.bracket_skew (T c) x, map_neg, LinearMap.neg_apply]
      exact neg_eq_zero.mpr (LinearMap.congr_fun (hNij2 (T c)) d)
    rw [sub_right_comm, h1, hϱbr (u c) d, h3, sub_zero, sub_self]
  let P : V → V → M := fun c d ↦
    A.bracket (u c) (v d) - A.bracket (T (ϱ (u c) d)) x + A.bracket (T (ϱ (v d) c)) x
  have hP (c d : V) :
      P c d = -A.bracket x (A.bracket (T c) (u d)) + A.bracket x (u (ϱ (T c) d)) := by
    have huv : A.bracket (u c) (v d) =
        A.bracket (T c) (A.bracket x (v d)) + A.bracket (A.bracket (T c) (v d)) x := by
      dsimp only [u]; rw [A.bracket_skew (T c) x, map_neg, LinearMap.neg_apply,
        A.bracket_skew (A.bracket (T c) (v d)) x, hDer (T c) (v d)]; abel
    have hTxu : A.bracket (T c) (A.bracket x (u d)) = A.bracket x (A.bracket (T c) (u d)) := by
      have hd := hDer (T c) (u d)
      have h0 : A.bracket (A.bracket x (T c)) (u d) = 0 := by
        dsimp only [u]; rw [A.bracket_skew (T d) x, map_neg, hNij1 (T c) (T d), neg_zero]
      rw [h0, zero_add] at hd; exact hd.symm
    have hw : ϱ (T c) (ϱ x d) - ϱ (v d) c - ϱ (u c) d + ϱ (v d) c = ϱ x (ϱ (T c) d) := by
      dsimp only [u]; rw [A.bracket_skew (T c) x, map_neg, LinearMap.neg_apply, hϱbr (T c) d]; abel
    have hTav : A.bracket (A.bracket (T c) (v d)) x - A.bracket (T (ϱ (u c) d)) x +
        A.bracket (T (ϱ (v d) c)) x = A.bracket x (u (ϱ (T c) d)) := by
      rw [hKup.2 c (ϱ x d), ← LinearMap.sub_apply, ← map_sub A.bracket, ← LinearMap.add_apply,
        ← map_add A.bracket, ← map_sub T, ← map_add T, hw, A.bracket_skew (v (ϱ (T c) d)) x,
        hx_uv (ϱ (T c) d), neg_neg]
    dsimp only [P]; rw [huv, hx_uv d, map_neg, hTxu, add_sub_assoc, add_assoc, hTav]
  have hP_skew : P a b - P b a = 0 := by
    rw [hP a b, hP b a]
    have hbr_x : A.bracket (T a) (u b) - A.bracket (T b) (u a) = u (ϱ (T a) b - ϱ (T b) a) := by
      dsimp only [u]; rw [A.bracket_skew (T b) (A.bracket (T a) x), sub_neg_eq_add]
      exact bracket_Ta_Tb_x hKup hDer a b
    have u_sub : u (ϱ (T a) b) - u (ϱ (T b) a) = u (ϱ (T a) b - ϱ (T b) a) := by
      dsimp only [u]; rw [map_sub, map_sub, LinearMap.sub_apply]
    calc -A.bracket x (A.bracket (T a) (u b)) + A.bracket x (u (ϱ (T a) b)) -
          (-A.bracket x (A.bracket (T b) (u a)) + A.bracket x (u (ϱ (T b) a)))
        = -A.bracket x (A.bracket (T a) (u b) - A.bracket (T b) (u a)) +
            A.bracket x (u (ϱ (T a) b) - u (ϱ (T b) a)) := by simp only [map_sub]; abel
      _ = 0 := by rw [hbr_x, u_sub, neg_add_cancel]
  refine sub_eq_zero.mp ?_
  have hexpand : A.bracket (nijenhuisDeformGenerator A ϱ T x a)
        (nijenhuisDeformGenerator A ϱ T x b) -
      nijenhuisDeformGenerator A ϱ T x (ϱ (nijenhuisDeformGenerator A ϱ T x a) b -
        ϱ (nijenhuisDeformGenerator A ϱ T x b) a) =
      T (ϱ (v a) (ϱ x b) - ϱ x (ϱ (u a) b) - ϱ x (ϱ (v a) b)) -
        T (ϱ (v b) (ϱ x a) - ϱ x (ϱ (u b) a) - ϱ x (ϱ (v b) a)) + (P a b - P b a) := by
    have hvv : A.bracket (v a) (v b) = T (ϱ (v a) (ϱ x b) - ϱ (v b) (ϱ x a)) :=
      hKup.2 (ϱ x a) (ϱ x b)
    simp only [nijenhuisDeformGenerator_apply]
    change A.bracket (v a + u a) (v b + u b) - (T (ϱ x (ϱ (v a + u a) b - ϱ (v b + u b) a)) +
      A.bracket (T (ϱ (v a + u a) b - ϱ (v b + u b) a)) x) = _
    simp only [P, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, huu a b, hvv,
      A.bracket_skew (v a) (u b)]; abel
  rw [hexpand, htriple a b, htriple b a, hP_skew, map_zero, sub_self, add_zero]

/-- Any strong Nijenhuis element `x` generates an infinitesimal deformation of `T`. -/
theorem IsStrongNijenhuisElement.isKupershmidtInfDeformation (hRep : IsRepresentation A ϱ β)
    (hKup : IsKupershmidt A ϱ β T) (hx : IsStrongNijenhuisElement A ϱ T x) :
    IsKupershmidtInfDeformation A ϱ β T (nijenhuisDeformGenerator A ϱ T x) :=
  isKupershmidtInfDeformation_of_conditions hKup (hx.commuting_condition hRep hKup)
    (hx.deform1 hKup) (hx.deform2 hKup)
/-- For any strong Nijenhuis element `x`, `T + t • nijenhuisDeformGenerator A ϱ T x` is a trivial
one-parameter deformation of `T` witnessed by `x` over any commutative ring `R`. -/
theorem IsStrongNijenhuisElement.isTrivialDeformation (hRep : IsRepresentation A ϱ β)
    (hx : IsStrongNijenhuisElement A ϱ T x) :
    IsTrivialDeformation A ϱ β T (nijenhuisDeformGenerator A ϱ T x) := by
  obtain ⟨⟨hx0, hNij1, hNij2, hNij3⟩, hαbr, hDer, hϱbr⟩ := hx; refine ⟨x, hx0, fun t ↦ ?_⟩
  have hEnd (u v : M) : ((LinearMap.id : Module.End R M) + t • adjoint A x) (A.bracket u v) =
      A.bracket (((LinearMap.id : Module.End R M) + t • adjoint A x) u)
        (((LinearMap.id : Module.End R M) + t • adjoint A x) v) := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq, adjoint_apply,
      map_add, map_smul, hNij1 u v, smul_zero, add_zero, hDer u v, smul_add]; abel
  have hHom (u : M) : ((LinearMap.id : Module.End R M) + t • adjoint A x) (A.twist u) =
      A.twist (((LinearMap.id : Module.End R M) + t • adjoint A x) u) := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq, adjoint_apply,
      map_add, map_smul, hαbr u]
  refine ⟨hEnd, hHom, LinearMap.ext fun a ↦ ?_, LinearMap.ext fun a ↦ ?_, fun y a ↦ ?_⟩
  · have h3 : A.bracket x (T (ϱ x a)) + A.bracket x (A.bracket (T a) x) = 0 := by
      rw [← map_add, add_comm]; exact hNij3 a
    calc ((T + t • (0 : V →ₗ[R] M)) ∘ₗ ((LinearMap.id : Module.End R V) + t • ϱ x)) a
        = T a + t • T (ϱ x a) := by simp
      _ = T a + t • (T (ϱ x a) + A.bracket (T a) x + A.bracket x (T a)) +
            t • t • (A.bracket x (T (ϱ x a)) + A.bracket x (A.bracket (T a) x)) := by
          rw [h3, smul_zero, smul_zero, add_zero, A.bracket_skew (T a) x, add_assoc,
            neg_add_cancel, add_zero]
      _ = (((LinearMap.id : Module.End R M) + t • adjoint A x) ∘ₗ
            (T + t • nijenhuisDeformGenerator A ϱ T x)) a := by
          simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
            LinearMap.id_coe, id_eq, adjoint_apply, nijenhuisDeformGenerator_apply, map_add,
            map_smul, smul_add]; abel
  · have hβx : ϱ x (β a) = β (ϱ x a) := by rw [← hRep.twist_apply x a, hx0]
    simp [hβx]
  · have h2 : ϱ (A.bracket x y) (ϱ x a) = 0 := LinearMap.congr_fun (hNij2 y) a
    change ((LinearMap.id : Module.End R V) + t • ϱ x) (ϱ y a) =
      ϱ (((LinearMap.id : Module.End R M) + t • adjoint A x) y)
        (((LinearMap.id : Module.End R V) + t • ϱ x) a)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
      adjoint_apply, map_add, map_smul, h2, smul_zero, add_zero, hϱbr y a, smul_sub]; abel
/-- Over any commutative ring `R`, for any strong Nijenhuis element `x` associated to `T` on
`(A, ϱ, β)`, `T + t • nijenhuisDeformGenerator A ϱ T x` is a trivial one-parameter infinitesimal
deformation. -/
theorem IsStrongNijenhuisElement.trivial_infDeformation (hRep : IsRepresentation A ϱ β)
    (hKup : IsKupershmidt A ϱ β T) (hx : IsStrongNijenhuisElement A ϱ T x) :
    IsKupershmidtInfDeformation A ϱ β T (nijenhuisDeformGenerator A ϱ T x) ∧
      IsTrivialDeformation A ϱ β T (nijenhuisDeformGenerator A ϱ T x) :=
  ⟨hx.isKupershmidtInfDeformation hRep hKup, hx.isTrivialDeformation hRep⟩
end EquivalenceAndNijenhuis
end HomMalcev

/-! ### 5. Nijenhuis Operators on Hom-Pre-Malcev Algebras -/
namespace HomPreMalcev
section NijenhuisOperators
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {P : HomPreMalcevAlgebra R M} {N_op : Module.End R M}

/-- Any Nijenhuis operator `N_op` on a Hom-pre-Malcev algebra `P` is Nijenhuis on the associated
`_root_.HomBracketAlgebra` `P.toHomBracketAlgebra`. -/
theorem IsNijenhuis.toHomBracketAlgebra (hNij : IsNijenhuis P N_op) :
    HomMalcev.IsNijenhuis P.toHomBracketAlgebra N_op := by
  obtain ⟨h1, h2⟩ := isNijenhuis_iff.mp hNij
  refine HomMalcev.isNijenhuis_iff.mpr
    ⟨by simp only [HomPreMalcevAlgebra.toHomBracketAlgebra_twist]; exact h1.symm, fun x y ↦ ?_⟩
  simp only [HomPreMalcevAlgebra.toHomBracketAlgebra_bracket, HomAlgebra.commutator_apply,
    h2 x y, h2 y x]; rw [← map_sub N_op]; congr 1; simp only [map_sub]; abel
/-- If `N_op` is Nijenhuis on a multiplicative Hom-pre-Malcev algebra `P`, then
`P.toHomBracketAlgebra` is Hom-Malcev and `N_op` is Nijenhuis on `P.toHomBracketAlgebra`. -/
theorem IsNijenhuis.toHomBracketAlgebra_of_isMultiplicative (hMult : P.IsMultiplicative)
    (hNij : IsNijenhuis P N_op) :
    P.toHomBracketAlgebra.IsHomMalcev ∧ HomMalcev.IsNijenhuis P.toHomBracketAlgebra N_op :=
  ⟨P.toHomBracketAlgebra_isHomMalcev hMult, hNij.toHomBracketAlgebra⟩
end NijenhuisOperators
end HomPreMalcev

namespace HomMalcev
section KupershmidtNijenhuisOperator
variable {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]
  {A : _root_.HomBracketAlgebra R M} {ϱ : M →ₗ[R] Module.End R V} {β : Module.End R V}
  {T : V →ₗ[R] M} {x : M}

/-- If `x` is a strong Nijenhuis element associated to `T` on `(A, ϱ, β)`, then `ϱ x` is a
Nijenhuis operator on `kupershmidtHomPreMalcev hRep hKup`. -/
theorem IsStrongNijenhuisElement.isNijenhuis_kupershmidtHomPreMalcev
    (hRep : IsRepresentation A ϱ β) (hKup : IsKupershmidt A ϱ β T)
    (hx : IsStrongNijenhuisElement A ϱ T x) :
    HomPreMalcev.IsNijenhuis (HomPreMalcev.kupershmidtHomPreMalcev hRep hKup) (ϱ x) := by
  obtain ⟨⟨hx0, _, hNij2, hNij3⟩, _, _, hϱbr⟩ := hx
  refine HomPreMalcev.isNijenhuis_iff.mpr ⟨LinearMap.ext fun a ↦ by
    simp only [LinearMap.comp_apply, HomPreMalcev.kupershmidtHomPreMalcev_twist]
    rw [← hRep.twist_apply x a, hx0], fun a b ↦ ?_⟩
  simp only [HomPreMalcev.kupershmidtHomPreMalcev_mul, HomPreMalcev.kupershmidtMul_apply]
  symm; refine sub_eq_zero.mp ?_
  have h1 := (hϱbr (T (ϱ x a)) b).symm
  have h2 : ϱ (T a) (ϱ x b) - ϱ x (ϱ (T a) b) = ϱ (A.bracket (T a) x) b := by
    rw [A.bracket_skew (T a) x, map_neg, LinearMap.neg_apply, hϱbr (T a) b, neg_sub]
  have h3 : ϱ x (ϱ (A.bracket (T a) x) b) = ϱ (A.bracket x (A.bracket (T a) x)) b := by
    have hr := hϱbr (A.bracket (T a) x) b
    have h2b : ϱ (A.bracket x (T a)) (ϱ x b) = 0 := LinearMap.congr_fun (hNij2 (T a)) b
    have hz : ϱ (A.bracket (T a) x) (ϱ x b) = 0 := by
      rw [A.bracket_skew (T a) x, map_neg, LinearMap.neg_apply, h2b, neg_zero]
    rw [hz, sub_zero] at hr; exact hr.symm
  calc ϱ x (ϱ (T (ϱ x a)) b + ϱ (T a) (ϱ x b) - ϱ x (ϱ (T a) b)) - ϱ (T (ϱ x a)) (ϱ x b)
      = (ϱ x (ϱ (T (ϱ x a)) b) - ϱ (T (ϱ x a)) (ϱ x b)) +
          ϱ x (ϱ (T a) (ϱ x b) - ϱ x (ϱ (T a) b)) := by simp only [map_sub, map_add]; abel
    _ = ϱ (A.bracket x (A.bracket (T a) x + T (ϱ x a))) b := by
        rw [h1, h2, h3, ← LinearMap.add_apply, ← map_add ϱ, ← map_add (A.bracket x), add_comm]
    _ = 0 := by rw [hNij3 a, map_zero, LinearMap.zero_apply]
/-- For any strong Nijenhuis element `x` associated to `T`, `ϱ x` is a Nijenhuis operator on
`kupershmidtAssociatedHomBracket hRep hKup`. -/
theorem IsStrongNijenhuisElement.isNijenhuis_kupershmidtAssociatedHomBracket
    (hRep : IsRepresentation A ϱ β) (hKup : IsKupershmidt A ϱ β T)
    (hx : IsStrongNijenhuisElement A ϱ T x) :
    IsNijenhuis (HomPreMalcev.kupershmidtAssociatedHomBracket hRep hKup) (ϱ x) := by
  rw [HomPreMalcev.kupershmidtAssociatedHomBracket_def]
  exact (hx.isNijenhuis_kupershmidtHomPreMalcev hRep hKup).toHomBracketAlgebra
end KupershmidtNijenhuisOperator

/-! ### 6. 3D Sharpness Counterexample for Verbatim `IsNijenhuisElement` & 5D Non-Lie Witness -/
section CounterexampleAndWitness
variable (K : Type*) [Field K]

/-- Three-step nilpotent linear map `ϱ(u)(v) = ![u 1 * v 1, u 0 * v 2, 0]` on `Fin 3 → K`. -/
def verbatimNijenhuisRep : (Fin 3 → K) →ₗ[K] Module.End K (Fin 3 → K) :=
  LinearMap.mk₂ K (fun u v ↦ ![u 1 * v 1, u 0 * v 2, 0])
    (fun _ _ _ ↦ funext fun i ↦ by fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ funext fun i ↦ by fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ funext fun i ↦ by fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ funext fun i ↦ by fin_cases i <;> simp <;> ring)
/-- Definitional unfolding of `verbatimNijenhuisRep`. -/
theorem verbatimNijenhuisRep_def (u v : Fin 3 → K) :
    verbatimNijenhuisRep K u v = ![u 1 * v 1, u 0 * v 2, 0] := by rfl
/-- Evaluation formula for `verbatimNijenhuisRep`. -/
@[simp, grind =] theorem verbatimNijenhuisRep_apply (u v : Fin 3 → K) :
    verbatimNijenhuisRep K u v = ![u 1 * v 1, u 0 * v 2, 0] := by rfl
/-- Linear operator `T(v) = ![0, v 1, v 0]` on `Fin 3 → K` for the verbatim Nijenhuis example. -/
def verbatimNijenhuisOp : (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  ⟨⟨fun v ↦ ![0, v 1, v 0], fun _ _ ↦ funext fun i ↦ by fin_cases i <;> simp⟩,
    fun _ _ ↦ funext fun i ↦ by fin_cases i <;> simp⟩
/-- Definitional unfolding of `verbatimNijenhuisOp`. -/
theorem verbatimNijenhuisOp_def (v : Fin 3 → K) :
    verbatimNijenhuisOp K v = ![0, v 1, v 0] := by rfl
/-- Evaluation formula for `verbatimNijenhuisOp`. -/
@[simp, grind =] theorem verbatimNijenhuisOp_apply (v : Fin 3 → K) :
    verbatimNijenhuisOp K v = ![0, v 1, v 0] := by rfl
/-- `verbatimNijenhuisRep K` is a representation of `abelianHomMalcev K (Fin 3 → K)`. -/
theorem verbatimNijenhuisRep_isRepresentation :
    IsRepresentation (abelianHomMalcev K (Fin 3 → K)) (verbatimNijenhuisRep K) LinearMap.id :=
  isRepresentation_iff.mpr ⟨fun _ ↦ by simp, fun _ _ _ ↦ LinearMap.ext fun _ ↦ funext fun i ↦ by
    fin_cases i <;> simp⟩
/-- `verbatimNijenhuisOp K` is a Kupershmidt operator on `abelianHomMalcev K (Fin 3 → K)`. -/
theorem verbatimNijenhuisOp_isKupershmidt :
    IsKupershmidt (abelianHomMalcev K (Fin 3 → K)) (verbatimNijenhuisRep K) LinearMap.id
      (verbatimNijenhuisOp K) :=
  isKupershmidt_iff.mpr ⟨LinearMap.ext fun _ ↦ by simp,
    fun _ _ ↦ funext fun i ↦ by fin_cases i <;> simp [mul_comm]⟩

/-- Simultaneous sharpness counterexample over `[Field K] [CharZero K]`: on
`abelianHomMalcev K (Fin 3 → K)`, `x = ![1, 0, 0] ∈ nijenhuisSet A ϱ T`, yet
`𝓣 = nijenhuisDeformGenerator A ϱ T x` is neither a Kupershmidt infinitesimal deformation nor a
trivial deformation of `T`, and `ϱ x` is not Nijenhuis on `kupershmidtHomPreMalcev hRep hKup`. -/
theorem verbatimNijenhuisCounterexample_sharpness [CharZero K] :
    let A := abelianHomMalcev K (Fin 3 → K)
    let ϱ := verbatimNijenhuisRep K
    let T := verbatimNijenhuisOp K
    let hRep := verbatimNijenhuisRep_isRepresentation K
    let hKup := verbatimNijenhuisOp_isKupershmidt K
    let x : Fin 3 → K := ![1, 0, 0]
    let 𝓣 := nijenhuisDeformGenerator A ϱ T x
    A.IsMultiplicative ∧ IsRegular A ∧ IsInvolutive A ∧ x ∈ nijenhuisSet A ϱ T ∧
      ¬ IsKupershmidtInfDeformation A ϱ LinearMap.id T 𝓣 ∧
      ¬ IsTrivialDeformation A ϱ LinearMap.id T 𝓣 ∧
      ¬ HomPreMalcev.IsNijenhuis (HomPreMalcev.kupershmidtHomPreMalcev hRep hKup) (ϱ x) := by
  dsimp only
  refine ⟨⟨fun _ _ ↦ by simp⟩,
    isRegular_iff.mpr (by simpa only [abelianHomMalcev_twist, LinearMap.id_coe] using
      Function.bijective_id),
    isInvolutive_iff.mpr fun _ ↦ by simp,
    ⟨by simp, fun _ _ ↦ by simp, fun _ ↦ LinearMap.ext fun _ ↦ by simp, fun _ ↦ by simp⟩,
    ?_, ?_, ?_⟩
  · intro hDef
    have h2 := congrFun ((isKupershmidt_iff.mp (hDef 1)).2 ![0, 1, 0] ![0, 0, 1]) 2; simp at h2
  · rintro ⟨x', _, ht⟩; obtain ⟨_, _, hMor⟩ := ht 1
    let idM : Module.End K (Fin 3 → K) := LinearMap.id
    have h22 := hMor.2.2 ![0, 1, 0] ![0, 0, 1]
    change (idM + (1 : K) • verbatimNijenhuisRep K x')
        (verbatimNijenhuisRep K ![0, 1, 0] ![0, 0, 1]) =
      verbatimNijenhuisRep K
        ((idM + (1 : K) • adjoint (abelianHomMalcev K (Fin 3 → K)) x') ![0, 1, 0])
        ((idM + (1 : K) • verbatimNijenhuisRep K x') ![0, 0, 1]) at h22
    have h22_0 := congrFun h22 0
    simp [idM] at h22_0
    have hx'0 : x' 0 = 0 := h22_0.symm
    have h1m := LinearMap.congr_fun hMor.1 ![0, 0, 1]
    change (verbatimNijenhuisOp K + (1 : K) • (0 : (Fin 3 → K) →ₗ[K] (Fin 3 → K)))
        ((idM + (1 : K) • verbatimNijenhuisRep K x') ![0, 0, 1]) =
      (idM + (1 : K) • adjoint (abelianHomMalcev K (Fin 3 → K)) x')
        ((verbatimNijenhuisOp K + (1 : K) • nijenhuisDeformGenerator
          (abelianHomMalcev K (Fin 3 → K)) (verbatimNijenhuisRep K)
          (verbatimNijenhuisOp K) ![1, 0, 0]) ![0, 0, 1]) at h1m
    have h1 := congrFun h1m 1
    simp [idM, hx'0] at h1
  · intro hNij
    have h0 := congrFun ((HomPreMalcev.isNijenhuis_iff.mp hNij).2 ![0, 0, 1] ![0, 0, 1]) 0
    simp at h0

/-- Five-dimensional non-Lie twisted Hom-Malcev algebra on `Fin 5 → K` (`[e₀, e₃] = e₁`,
`[e₁, e₄] = e₂`, twisting map `α(u) = ![u 0, u 1, u 2 + u 3, u 3, u 4]`). -/
def twistedMalcev5D : _root_.HomBracketAlgebra K (Fin 5 → K) where
  bracket := LinearMap.mk₂ K (fun u v ↦ ![0, u 0 * v 3 - u 3 * v 0, u 1 * v 4 - u 4 * v 1, 0, 0])
    (fun _ _ _ ↦ funext fun i ↦ by fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ funext fun i ↦ by fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ funext fun i ↦ by fin_cases i <;> simp <;> ring)
    (fun _ _ _ ↦ funext fun i ↦ by fin_cases i <;> simp <;> ring)
  twist := ⟨⟨fun u ↦ ![u 0, u 1, u 2 + u 3, u 3, u 4],
    fun _ _ ↦ funext fun i ↦ by fin_cases i <;> simp; ring⟩,
    fun _ _ ↦ funext fun i ↦ by fin_cases i <;> simp; ring⟩
  bracket_self u := funext fun i ↦ by fin_cases i <;> simp <;> ring
/-- Definitional unfolding of `(twistedMalcev5D K).bracket`. -/
theorem twistedMalcev5D_bracket_def (u v : Fin 5 → K) :
    (twistedMalcev5D K).bracket u v =
      ![0, u 0 * v 3 - u 3 * v 0, u 1 * v 4 - u 4 * v 1, 0, 0] := by rfl
/-- Evaluation formula for `(twistedMalcev5D K).bracket`. -/
@[simp, grind =] theorem twistedMalcev5D_bracket_apply (u v : Fin 5 → K) :
    (twistedMalcev5D K).bracket u v =
      ![0, u 0 * v 3 - u 3 * v 0, u 1 * v 4 - u 4 * v 1, 0, 0] := by rfl
/-- Definitional unfolding of `(twistedMalcev5D K).twist`. -/
theorem twistedMalcev5D_twist_def (u : Fin 5 → K) :
    (twistedMalcev5D K).twist u = ![u 0, u 1, u 2 + u 3, u 3, u 4] := by rfl
/-- Evaluation formula for `(twistedMalcev5D K).twist`. -/
@[simp, grind =] theorem twistedMalcev5D_twist_apply (u : Fin 5 → K) :
    (twistedMalcev5D K).twist u = ![u 0, u 1, u 2 + u 3, u 3, u 4] := by rfl
/-- `twistedMalcev5D K` satisfies the Hom-Malcev identity. -/
theorem twistedMalcev5D_isHomMalcev : (twistedMalcev5D K).IsHomMalcev := by
  rw [HomAlgebra.isHomMalcev_iff_homJacobian]; intro _ _ _
  funext i; fin_cases i <;> simp [HomAlgebra.homJacobian_apply]
/-- Kupershmidt operator `T(u) = ![u 0, -u 3, u 1, 0, u 0]` on `twistedMalcev5D K`. -/
def twistedMalcev5DKupershmidtOp : (Fin 5 → K) →ₗ[K] (Fin 5 → K) :=
  ⟨⟨fun u ↦ ![u 0, -u 3, u 1, 0, u 0],
    fun _ _ ↦ funext fun i ↦ by fin_cases i <;> simp; ring⟩,
    fun _ _ ↦ funext fun i ↦ by fin_cases i <;> simp⟩
/-- Definitional unfolding of `twistedMalcev5DKupershmidtOp`. -/
theorem twistedMalcev5DKupershmidtOp_def (u : Fin 5 → K) :
    twistedMalcev5DKupershmidtOp K u = ![u 0, -u 3, u 1, 0, u 0] := by rfl
/-- Evaluation formula for `twistedMalcev5DKupershmidtOp`. -/
@[simp, grind =] theorem twistedMalcev5DKupershmidtOp_apply
    (u : Fin 5 → K) : twistedMalcev5DKupershmidtOp K u = ![u 0, -u 3, u 1, 0, u 0] := by rfl

/-- Intended-domain non-vacuity witness over `[Field K] [CharZero K]`: `twistedMalcev5D K` is a
multiplicative, regular Hom-Malcev algebra with `twist ≠ id` and `homJacobiator e₀ e₃ e₄ = e₂ ≠ 0`,
on which `(adjoint A, A.twist)` is a representation, `twistedMalcev5DKupershmidtOp K` is a
non-zero Kupershmidt operator, and `x = ![0, 1, 0, 0, 0]` is a non-zero strong Nijenhuis element
with `adjoint A x ≠ 0` and `nijenhuisDeformGenerator A (adjoint A) T x ≠ 0`. -/
theorem twistedMalcev5DNijenhuis_joint_witness [CharZero K] :
    let A := twistedMalcev5D K
    let ϱ := adjoint A
    let T := twistedMalcev5DKupershmidtOp K
    let x : Fin 5 → K := ![0, 1, 0, 0, 0]
    A.IsHomMalcev ∧ A.IsMultiplicative ∧ IsRegular A ∧ A.twist ≠ LinearMap.id ∧
      (∃ u v w : Fin 5 → K, A.homJacobiator u v w ≠ 0) ∧
      IsRepresentation A ϱ A.twist ∧ IsKupershmidt A ϱ A.twist T ∧
      IsStrongNijenhuisElement A ϱ T x ∧
      x ≠ 0 ∧ ϱ x ≠ 0 ∧ T ≠ 0 ∧ nijenhuisDeformGenerator A ϱ T x ≠ 0 := by
  dsimp only
  have := twistedMalcev5D_isHomMalcev K
  have hMult : (twistedMalcev5D K).IsMultiplicative :=
    ⟨fun _ _ ↦ funext fun i ↦ by fin_cases i <;> simp⟩
  refine ⟨this, hMult, isRegular_iff.mpr <| Function.bijective_iff_has_inverse.mpr
      ⟨fun u ↦ ![u 0, u 1, u 2 - u 3, u 3, u 4], fun _ ↦ funext fun i ↦ by fin_cases i <;> simp,
        fun _ ↦ funext fun i ↦ by fin_cases i <;> simp⟩,
    fun hEq ↦ by have h2 := congrFun (LinearMap.congr_fun hEq ![0, 0, 0, 1, 0]) 2; simp at h2,
    ⟨![1, 0, 0, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1], fun h ↦ by
      have h2 := congrFun h 2; simp [_root_.HomBracketAlgebra.homJacobiator_def] at h2⟩,
    adjoint_isRepresentation_of_charZero (twistedMalcev5D K) hMult,
    isKupershmidt_iff.mpr ⟨LinearMap.ext fun _ ↦ funext fun i ↦ by fin_cases i <;> simp,
      fun _ _ ↦ funext fun i ↦ by fin_cases i <;> simp; ring⟩,
    IsStrongNijenhuisElement.of_isMultiplicative hMult
      ⟨funext fun i ↦ by fin_cases i <;> simp, fun _ _ ↦ funext fun i ↦ by fin_cases i <;> simp,
        fun _ ↦ LinearMap.ext fun _ ↦ funext fun i ↦ by fin_cases i <;> simp,
        fun _ ↦ funext fun i ↦ by fin_cases i <;> simp⟩
      (fun _ _ ↦ funext fun i ↦ by fin_cases i <;> simp)
      (fun _ _ ↦ funext fun i ↦ by fin_cases i <;> simp),
    fun h ↦ by have h1 := congrFun h 1; simp at h1,
    fun h ↦ by have h2 := congrFun (LinearMap.congr_fun h ![0, 0, 0, 0, 1]) 2; simp at h2,
    fun h ↦ by have h0 := congrFun (LinearMap.congr_fun h ![1, 0, 0, 0, 0]) 0; simp at h0,
    fun h ↦ by have h2 := congrFun (LinearMap.congr_fun h ![1, 0, 0, 0, 0]) 2; simp at h2⟩
end CounterexampleAndWitness

end HomMalcev
end Papers.arxiv_2205_03762
end
