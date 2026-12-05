module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun Xu, "The classification of
   $n$-dimensional nilpotent non-Tortkara anticommutative algebras with $(n-4)$-dimensional
   annihilator", arXiv:2203.03416, https://arxiv.org/abs/2203.03416. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_03416.Basic
public import PaperLib.LinearAlgebra.Grassmannian.Basic

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Span.Basic

/-!
# The Skjelbred--Sund Method for Anticommutative and Tortkara Algebras

Formalization of Section 2 of Shun Xu (`arXiv:2203.03416`), developing the Skjelbred--Sund
central-extension classification method for anticommutative algebras and its restriction to
Tortkara and non-Tortkara central extensions: quotient by annihilator and Lemma 1 (`[Lemma 5]` of
Hegazi--Abdelwahab--Calderón), coordinate decomposition on `V = Fin s → K`, `Aut(A)`-actions on
`Z²(A, V)`, `H²(A, K)`, and `G_s(H²(A, K))`, annihilator components and Theorem 2 (`T_s(A)`),
and Tortkara cocycles and Theorem 3 (`R_s(A)` and `U_s(A)`).

## Main declarations

- `Papers.arxiv_2203_03416.QuotientAnn`,
  `Papers.arxiv_2203_03416.exists_centralExt_of_annihilator_ne_bot`,
  `Papers.arxiv_2203_03416.quotientAnn_equiv_of_centralExt_equiv`,
  `Papers.arxiv_2203_03416.cocycleCoord`, `Papers.arxiv_2203_03416.cocycleRadical_pi_eq_iInf`,
  `Papers.arxiv_2203_03416.mem_twoCoboundary_pi_iff`, `Papers.arxiv_2203_03416.autActCocycle`,
  `Papers.arxiv_2203_03416.autActCocycle_mem_twoCoboundary_iff`,
  `Papers.arxiv_2203_03416.autActCohom`, `Papers.arxiv_2203_03416.autActGrassmann`,
  `Papers.arxiv_2203_03416.HasAnnihilatorComponent`,
  `Papers.arxiv_2203_03416.hasAnnihilatorComponent_centralExt_iff`,
  `Papers.arxiv_2203_03416.centralExt_nonempty_equiv_iff`,
  `Papers.arxiv_2203_03416.admissibleGrassmannian`,
  `Papers.arxiv_2203_03416.NonAnnCompExtClass`, `Papers.arxiv_2203_03416.skjelbredSundEquiv`,
  `Papers.arxiv_2203_03416.isTortkaraAlg_centralExt_iff`,
  `Papers.arxiv_2203_03416.tortkaraTwoCocycle`,
  `Papers.arxiv_2203_03416.tortkaraSecondCohomology`,
  `Papers.arxiv_2203_03416.tortkaraAdmissibleGrassmannian`,
  `Papers.arxiv_2203_03416.nonTortkaraAdmissibleGrassmannian`,
  `Papers.arxiv_2203_03416.skjelbredSundTortkaraEquiv`,
  `Papers.arxiv_2203_03416.skjelbredSundNonTortkaraEquiv`

## Source correspondence

- `document.tex` (Section 2, lines 123–212): Lemma 1 (lines 131–133),
  coordinate decomposition (lines 135–139), `Aut(A)`-action and `[Lemma 8]` (lines 141–153),
  annihilator components and Theorem 2 (, lines 145–166), Tortkara cocycles and
  Theorem 3 (, lines 175–187).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_03416

/-! ### 1. Quotient by Annihilator and Lemma 1 -/

section QuotientAnnihilator

variable (K : Type*) [CommRing K] (A : Type*) [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

private def quotientAnnLeftMap (x : A) : (A ⧸ annihilator K A) →ₗ[K] (A ⧸ annihilator K A) :=
  (annihilator K A).liftQ ((annihilator K A).mkQ.comp (LinearMap.mulLeft K x)) fun y hy ↦ by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      zero_mul_of_mem_annihilator hy x, map_zero]

/-- Induced `K`-bilinear multiplication on the quotient `A ⧸ annihilator K A`. -/
def quotientAnnMul :
    (A ⧸ annihilator K A) →ₗ[K] (A ⧸ annihilator K A) →ₗ[K] (A ⧸ annihilator K A) :=
  (annihilator K A).liftQ
    { toFun := quotientAnnLeftMap K A
      map_add' := fun x₁ x₂ ↦ by
        ext y; dsimp [quotientAnnLeftMap]; rw [add_mul, Submodule.Quotient.mk_add]
      map_smul' := fun r x ↦ by
        ext y; dsimp [quotientAnnLeftMap]; rw [smul_mul_assoc, Submodule.Quotient.mk_smul] }
    fun x hx ↦ by
      rw [LinearMap.mem_ker]; ext y; dsimp [quotientAnnLeftMap]
      rw [mul_eq_zero_of_mem_annihilator hx y, Submodule.Quotient.mk_zero]

/-- Evaluation of `quotientAnnMul` on quotient classes. -/
@[simp, grind =]
theorem quotientAnnMul_mk (x y : A) :
    quotientAnnMul K A (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (x * y) := by dsimp [quotientAnnMul, quotientAnnLeftMap]

/-- The quotient algebra `A ⧸ annihilator K A` equipped with `quotientAnnMul K A`. -/
abbrev QuotientAnn : Type _ := LinearMap.BilinAlg (quotientAnnMul K A)

/-- Canonical quotient projection `A → QuotientAnn K A`. -/
def quotientAnnMk (x : A) : QuotientAnn K A := ⟨(annihilator K A).mkQ x⟩

@[simp, grind =]
theorem quotientAnnMk_zero : quotientAnnMk K A 0 = 0 := by ext; simp [quotientAnnMk]

@[simp, grind =]
theorem quotientAnnMk_add (x y : A) :
    quotientAnnMk K A (x + y) = quotientAnnMk K A x + quotientAnnMk K A y := by
  ext; simp [quotientAnnMk]

@[simp, grind =]
theorem quotientAnnMk_sub (x y : A) :
    quotientAnnMk K A (x - y) = quotientAnnMk K A x - quotientAnnMk K A y := by
  ext; simp [quotientAnnMk]

@[simp, grind =]
theorem quotientAnnMk_smul (c : K) (x : A) :
    quotientAnnMk K A (c • x) = c • quotientAnnMk K A x := by ext; simp [quotientAnnMk]

@[simp, grind =]
theorem quotientAnnMk_mul (x y : A) :
    quotientAnnMk K A (x * y) = quotientAnnMk K A x * quotientAnnMk K A y := by
  ext; exact (quotientAnnMul_mk K A x y).symm

/-- Surjectivity of `quotientAnnMk K A`. -/
theorem quotientAnnMk_surjective : Function.Surjective (quotientAnnMk K A) := by
  rintro ⟨q⟩; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; exact ⟨x, rfl⟩

/-- Kernel characterization of `quotientAnnMk K A`. -/
@[simp, grind =]
theorem quotientAnnMk_eq_zero_iff {x : A} : quotientAnnMk K A x = 0 ↔ x ∈ annihilator K A := by
  refine ⟨fun h ↦ (Submodule.Quotient.mk_eq_zero _).mp (congrArg LinearMap.BilinAlg.val h),
    fun hx ↦ ?_⟩
  ext; exact (Submodule.Quotient.mk_eq_zero _).mpr hx

/-- If `A` is anticommutative, then `QuotientAnn K A` is anticommutative. -/
theorem isAnticommutativeMul_quotientAnn (hanti : NonAssocAlg.IsAnticommutativeMul A) :
    NonAssocAlg.IsAnticommutativeMul (QuotientAnn K A) := by
  intro q; obtain ⟨x, rfl⟩ := quotientAnnMk_surjective K A q
  rw [← quotientAnnMk_mul, hanti x, quotientAnnMk_zero]

end QuotientAnnihilator

section LemmaOne

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

private noncomputable def quotientAnnSection : QuotientAnn K A →ₗ[K] A :=
  let N := annihilator K A
  let C := Classical.choose (Submodule.exists_isCompl N)
  let hNC : IsCompl N C := Classical.choose_spec (Submodule.exists_isCompl N)
  (C.subtype.comp (Submodule.quotientEquivOfIsCompl N C hNC).toLinearMap).comp
    (LinearMap.ofBilinAlg (quotientAnnMul K A)).toLinearMap

private theorem quotientAnnMk_section (q : QuotientAnn K A) :
    quotientAnnMk K A (quotientAnnSection q) = q := by
  let N := annihilator K A
  let C := Classical.choose (Submodule.exists_isCompl N)
  let hNC : IsCompl N C := Classical.choose_spec (Submodule.exists_isCompl N)
  ext; exact (Submodule.quotientEquivOfIsCompl N C hNC).symm_apply_apply q.val

private theorem sub_section_mem_annihilator (x : A) :
    x - quotientAnnSection (quotientAnnMk K A x) ∈ annihilator K A := by
  rw [← quotientAnnMk_eq_zero_iff, quotientAnnMk_sub, quotientAnnMk_section, sub_self]

/-- **Lemma 1 (Existence)**: Any anticommutative algebra `A` over a field `K` with
`annihilator K A ≠ ⊥` is isomorphic to a central extension of `QuotientAnn K A` by
`annihilator K A` whose cocycle radical meets `annihilator K (QuotientAnn K A)` trivially. -/
theorem exists_centralExt_of_annihilator_ne_bot
    (hanti : NonAssocAlg.IsAnticommutativeMul A) (hann : annihilator K A ≠ ⊥) :
    ∃ θ : twoCocycle K (QuotientAnn K A) ↥(annihilator K A),
      cocycleRadical K (QuotientAnn K A) ↥(annihilator K A) θ ⊓
          annihilator K (QuotientAnn K A) = ⊥ ∧
        annihilator K (CentralExt θ) ≠ ⊥ ∧
        Nonempty (A ≃ₙₐ[K] CentralExt θ) := by
  let s : QuotientAnn K A →ₗ[K] A := quotientAnnSection
  have hsec : ∀ q, quotientAnnMk K A (s q) = q := quotientAnnMk_section
  have hsub : ∀ x, x - s (quotientAnnMk K A x) ∈ annihilator K A := sub_section_mem_annihilator
  have hmem : ∀ q₁ q₂ : QuotientAnn K A, s q₁ * s q₂ - s (q₁ * q₂) ∈ annihilator K A := by
    intro q₁ q₂; rw [← quotientAnnMk_eq_zero_iff, quotientAnnMk_sub, quotientAnnMk_mul,
      hsec, hsec, hsec, sub_self]
  let θ : twoCocycle K (QuotientAnn K A) ↥(annihilator K A) :=
    ⟨{ toFun := fun q₁ ↦
         { toFun := fun q₂ ↦ ⟨s q₁ * s q₂ - s (q₁ * q₂), hmem q₁ q₂⟩
           map_add' := fun _ _ ↦ by ext; simp only [Submodule.coe_add, map_add, mul_add]; abel
           map_smul' := fun _ _ ↦ by
             ext; simp only [Submodule.coe_smul, map_smul, mul_smul_comm, RingHom.id_apply,
               smul_sub] }
       map_add' := fun _ _ ↦ by
         ext q₃; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Submodule.coe_add,
           map_add, add_mul]; abel
       map_smul' := fun _ _ ↦ by
         ext q₃; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
           Submodule.coe_smul, map_smul, smul_mul_assoc, RingHom.id_apply, smul_sub] },
     mem_twoCocycle_iff.mpr fun q ↦ by
       ext; simp only [LinearMap.coe_mk, AddHom.coe_mk, hanti (s q),
         isAnticommutativeMul_quotientAnn K A hanti q, map_zero, sub_self, Submodule.coe_zero]⟩
  have hmul_eq : ∀ x y : A, x * y = s (quotientAnnMk K A x) * s (quotientAnnMk K A y) := by
    intro x y; let x' := s (quotientAnnMk K A x); let y' := s (quotientAnnMk K A y)
    calc x * y = (x' + (x - x')) * (y' + (y - y')) := by rw [add_sub_cancel, add_sub_cancel]
      _ = x' * y' + x' * (y - y') + (x - x') * y' + (x - x') * (y - y') := by
          rw [add_mul, mul_add, mul_add]; abel
      _ = x' * y' := by
          rw [zero_mul_of_mem_annihilator (hsub y) x', mul_eq_zero_of_mem_annihilator (hsub x) y',
            mul_eq_zero_of_mem_annihilator (hsub x) (y - y'), add_zero, add_zero, add_zero]
  let e : A ≃ₙₐ[K] CentralExt θ :=
    { toFun := fun x ↦ ⟨(quotientAnnMk K A x, ⟨x - s (quotientAnnMk K A x), hsub x⟩)⟩
      invFun := fun p ↦ s p.val.1 + p.val.2.1
      left_inv := fun x ↦ add_sub_cancel _ _
      right_inv := fun p ↦ by
        ext <;> simp [quotientAnnMk_add, hsec, (quotientAnnMk_eq_zero_iff K A).mpr p.val.2.2]
      map_mul' := fun x y ↦ by
        ext
        · rfl
        · simp only [LinearMap.BilinAlg.mul_val, centralExtMul_apply, θ, LinearMap.coe_mk,
            AddHom.coe_mk, ← quotientAnnMk_mul, ← hmul_eq x y]
      map_add' := fun x y ↦ by
        ext
        · exact congrArg LinearMap.BilinAlg.val (quotientAnnMk_add K A x y)
        · simp only [quotientAnnMk_add, map_add, LinearMap.BilinAlg.add_val, Prod.snd_add,
            Submodule.coe_add]; abel
      map_smul' := fun r x ↦ by
        ext
        · exact congrArg LinearMap.BilinAlg.val (quotientAnnMk_smul K A r x)
        · simp only [quotientAnnMk_smul, map_smul, LinearMap.BilinAlg.smul_val, Prod.smul_snd,
            Submodule.coe_smul, smul_sub] }
  have hrad : cocycleRadical K (QuotientAnn K A) ↥(annihilator K A) θ ⊓
      annihilator K (QuotientAnn K A) = ⊥ := by
    rw [eq_bot_iff]; intro q hq; rw [Submodule.mem_inf] at hq; rw [Submodule.mem_bot]
    obtain ⟨x, rfl⟩ := quotientAnnMk_surjective K A q
    rw [quotientAnnMk_eq_zero_iff, mem_annihilator_iff_of_anticommutative hanti]; intro y
    have hmul0 : quotientAnnMk K A x * quotientAnnMk K A y = 0 :=
      mul_eq_zero_of_mem_annihilator hq.2 (quotientAnnMk K A y)
    have hθ0 := (mem_cocycleRadical_iff.mp hq.1) (quotientAnnMk K A y)
    have hval0 : s (quotientAnnMk K A x) * s (quotientAnnMk K A y) -
        s (quotientAnnMk K A x * quotientAnnMk K A y) = 0 := congrArg Subtype.val hθ0
    rw [hmul0, map_zero, sub_zero, ← hmul_eq x y] at hval0; exact hval0
  have hann_ext : annihilator K (CentralExt θ) ≠ ⊥ := by
    intro hbot; apply hann
    have hmap := annihilator_map (NonAssocAlg.linearEquivOfNonUnitalAlgEquiv (R := K) e)
      (map_mul e)
    rw [hbot, Submodule.map_eq_bot_iff] at hmap; exact hmap
  exact ⟨θ, hrad, hann_ext, ⟨e⟩⟩

/-- Isomorphic algebras have isomorphic quotients by their annihilators. -/
noncomputable def quotientAnnCongr {B : Type*} [NonUnitalNonAssocRing B] [Module K B]
    [IsScalarTower K B B] [SMulCommClass K B B] (e : A ≃ₙₐ[K] B) :
    QuotientAnn K A ≃ₙₐ[K] QuotientAnn K B :=
  let elin : A ≃ₗ[K] B := NonAssocAlg.linearEquivOfNonUnitalAlgEquiv (R := K) e
  let qlin : (A ⧸ annihilator K A) ≃ₗ[K] (B ⧸ annihilator K B) :=
    Submodule.Quotient.equiv (annihilator K A) (annihilator K B) elin
      (annihilator_map elin (map_mul e))
  { toFun := fun q ↦ ⟨qlin q.val⟩, invFun := fun q ↦ ⟨qlin.symm q.val⟩
    left_inv := fun q ↦ by ext; exact qlin.symm_apply_apply q.val
    right_inv := fun q ↦ by ext; exact qlin.apply_symm_apply q.val
    map_mul' := fun q₁ q₂ ↦ by
      obtain ⟨x, rfl⟩ := quotientAnnMk_surjective K A q₁
      obtain ⟨y, rfl⟩ := quotientAnnMk_surjective K A q₂; ext
      change Submodule.Quotient.mk (e (x * y)) =
        quotientAnnMul K B (Submodule.Quotient.mk (e x)) (Submodule.Quotient.mk (e y))
      rw [map_mul, quotientAnnMul_mk]
    map_add' := fun q₁ q₂ ↦ by ext; exact qlin.map_add q₁.val q₂.val
    map_smul' := fun r q ↦ by ext; exact qlin.map_smul r q.val }

/-- When `cocycleRadical K B V ϑ ⊓ annihilator K B = ⊥`, `QuotientAnn K (CentralExt ϑ)` is
canonically isomorphic to `B`. -/
noncomputable def quotientAnnCentralExtEquiv {B V : Type*}
    [NonUnitalNonAssocRing B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B]
    [AddCommGroup V] [Module K V]
    {ϑ : twoCocycle K B V} (hrad : cocycleRadical K B V ϑ ⊓ annihilator K B = ⊥) :
    QuotientAnn K (CentralExt ϑ) ≃ₙₐ[K] B :=
  let proj : CentralExt ϑ →ₗ[K] B :=
    (LinearMap.fst K B V).comp (LinearMap.ofBilinAlg (centralExtMul K B V ϑ)).toLinearMap
  have hker : LinearMap.ker proj = annihilator K (CentralExt ϑ) := by
    ext p; rw [LinearMap.mem_ker, mem_annihilator_centralExt_iff, hrad, Submodule.mem_bot]; rfl
  let qlin : (CentralExt ϑ ⧸ annihilator K (CentralExt ϑ)) ≃ₗ[K] B :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans
      (proj.quotKerEquivOfSurjective fun b ↦ ⟨⟨(b, 0)⟩, rfl⟩)
  { toFun := fun q ↦ qlin q.val, invFun := fun b ↦ ⟨qlin.symm b⟩
    left_inv := fun q ↦ by ext; exact qlin.symm_apply_apply q.val
    right_inv := fun b ↦ qlin.apply_symm_apply b
    map_mul' := fun q₁ q₂ ↦ by
      obtain ⟨p₁, rfl⟩ := quotientAnnMk_surjective K (CentralExt ϑ) q₁
      obtain ⟨p₂, rfl⟩ := quotientAnnMk_surjective K (CentralExt ϑ) q₂; rfl
    map_add' := fun q₁ q₂ ↦ qlin.map_add q₁.val q₂.val
    map_smul' := fun r q ↦ qlin.map_smul r q.val }

/-- **Lemma 1 (Uniqueness)**: If `B` is an algebra and `ϑ : twoCocycle K B V` satisfies
`cocycleRadical K B V ϑ ⊓ annihilator K B = ⊥` with `A ≃ₙₐ[K] CentralExt ϑ`, then
`B ≃ₙₐ[K] QuotientAnn K A`. -/
theorem quotientAnn_equiv_of_centralExt_equiv {B V : Type*}
    [NonUnitalNonAssocRing B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B]
    [AddCommGroup V] [Module K V]
    {ϑ : twoCocycle K B V} (hrad : cocycleRadical K B V ϑ ⊓ annihilator K B = ⊥)
    (heq : Nonempty (A ≃ₙₐ[K] CentralExt ϑ)) :
    Nonempty (B ≃ₙₐ[K] QuotientAnn K A) :=
  heq.elim fun e ↦ ⟨(quotientAnnCentralExtEquiv hrad).symm.trans (quotientAnnCongr e).symm⟩

end LemmaOne

/-! ### 2. Coordinate Decomposition on `V = Fin s → K` -/

section CoordinateDecomposition

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A] {s : ℕ}

/-- The `i`-th coordinate cocycle `θ_i : twoCocycle K A K` of `θ : twoCocycle K A (Fin s → K)`. -/
def cocycleCoord (θ : twoCocycle K A (Fin s → K)) (i : Fin s) : twoCocycle K A K :=
  ⟨{ toFun := fun x ↦
       { toFun := fun y ↦ (θ : A →ₗ[K] A →ₗ[K] (Fin s → K)) x y i
         map_add' := fun _ _ ↦ by simp
         map_smul' := fun _ _ ↦ by simp }
     map_add' := fun _ _ ↦ by ext y; simp
     map_smul' := fun _ _ ↦ by ext y; simp },
   mem_twoCocycle_iff.mpr fun x ↦ by
     change (θ : A →ₗ[K] A →ₗ[K] (Fin s → K)) x x i = 0; rw [twoCocycle_self θ x, Pi.zero_apply]⟩

@[simp, grind =]
theorem cocycleCoord_apply (θ : twoCocycle K A (Fin s → K)) (i : Fin s) (x y : A) :
    ((cocycleCoord θ i : twoCocycle K A K) : A →ₗ[K] A →ₗ[K] K) x y =
      (θ : A →ₗ[K] A →ₗ[K] (Fin s → K)) x y i := by dsimp [cocycleCoord]

@[simp, grind =]
theorem cocycleCoord_add (θ₁ θ₂ : twoCocycle K A (Fin s → K)) (i : Fin s) :
    cocycleCoord (θ₁ + θ₂) i = cocycleCoord θ₁ i + cocycleCoord θ₂ i := by ext x y; rfl

@[simp, grind =]
theorem cocycleCoord_sub (θ₁ θ₂ : twoCocycle K A (Fin s → K)) (i : Fin s) :
    cocycleCoord (θ₁ - θ₂) i = cocycleCoord θ₁ i - cocycleCoord θ₂ i := by ext x y; rfl

@[simp, grind =]
theorem cocycleCoord_smul (c : K) (θ : twoCocycle K A (Fin s → K)) (i : Fin s) :
    cocycleCoord (c • θ) i = c • cocycleCoord θ i := by ext x y; rfl

/-- The radical of `θ : twoCocycle K A (Fin s → K)` is the intersection of the radicals of its
coordinate cocycles `cocycleCoord θ i`. -/
theorem cocycleRadical_pi_eq_iInf (θ : twoCocycle K A (Fin s → K)) :
    cocycleRadical K A (Fin s → K) θ =
      ⨅ i : Fin s, cocycleRadical K A K (cocycleCoord θ i) := by
  ext x; simp only [mem_cocycleRadical_iff, Submodule.mem_iInf, cocycleCoord_apply, funext_iff,
    Pi.zero_apply]
  exact ⟨fun h i y ↦ h y i, fun h y i ↦ h i y⟩

/-- A `2`-cocycle `θ : twoCocycle K A (Fin s → K)` is a coboundary if and only if each coordinate
`cocycleCoord θ i` is a coboundary. -/
theorem mem_twoCoboundary_pi_iff [IsScalarTower K A A] [SMulCommClass K A A]
    (hanti : NonAssocAlg.IsAnticommutativeMul A) (θ : twoCocycle K A (Fin s → K)) :
    θ ∈ twoCoboundary K A (Fin s → K) hanti ↔
      ∀ i : Fin s, cocycleCoord θ i ∈ twoCoboundary K A K hanti := by
  simp only [mem_twoCoboundary_iff]
  refine ⟨fun ⟨f, hf⟩ i ↦ ⟨(LinearMap.proj i).comp f, ?_⟩, fun h ↦ ?_⟩
  · subst hf; ext x y; rfl
  · choose f hf using h; refine ⟨LinearMap.pi f, ?_⟩; ext x y i
    exact congrArg (fun c : twoCocycle K A K ↦ (c : A →ₗ[K] A →ₗ[K] K) x y) (hf i)

end CoordinateDecomposition

/-! ### 3. Automorphism Action on Cocycles, Cohomology, and Grassmannians -/

section AutomorphismAction

variable {K A V : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [AddCommGroup V] [Module K V]

/-- Right action of `φ : A ≃ₙₐ[K] A` on `twoCocycle K A V`, sending `θ` to
`(x, y) ↦ θ (φ x) (φ y)`. -/
def autActCocycle (φ : A ≃ₙₐ[K] A) : twoCocycle K A V →ₗ[K] twoCocycle K A V where
  toFun θ :=
    ⟨{ toFun := fun x ↦
         { toFun := fun y ↦ (θ : A →ₗ[K] A →ₗ[K] V) (φ x) (φ y)
           map_add' := fun _ _ ↦ by simp [map_add]
           map_smul' := fun _ _ ↦ by simp [map_smul] }
       map_add' := fun _ _ ↦ by ext y; simp [map_add]
       map_smul' := fun _ _ ↦ by ext y; simp [map_smul] },
     mem_twoCocycle_iff.mpr fun x ↦ twoCocycle_self θ (φ x)⟩
  map_add' _ _ := by ext x y; rfl
  map_smul' _ _ := by ext x y; rfl

@[simp, grind =]
theorem autActCocycle_apply (φ : A ≃ₙₐ[K] A) (θ : twoCocycle K A V) (x y : A) :
    ((autActCocycle φ θ : twoCocycle K A V) : A →ₗ[K] A →ₗ[K] V) x y =
      (θ : A →ₗ[K] A →ₗ[K] V) (φ x) (φ y) := by dsimp [autActCocycle]

@[simp]
theorem autActCocycle_refl (θ : twoCocycle K A V) :
    autActCocycle (NonUnitalAlgEquiv.refl K A) θ = θ := by ext x y; rfl

theorem autActCocycle_trans (φ ψ : A ≃ₙₐ[K] A) (θ : twoCocycle K A V) :
    autActCocycle (φ.trans ψ) θ = autActCocycle φ (autActCocycle ψ θ) := by ext x y; rfl

@[simp]
theorem autActCocycle_symm_apply_apply (φ : A ≃ₙₐ[K] A) (θ : twoCocycle K A V) :
    autActCocycle φ.symm (autActCocycle φ θ) = θ := by ext x y; simp [autActCocycle_apply]

@[simp]
theorem autActCocycle_apply_symm_apply (φ : A ≃ₙₐ[K] A) (θ : twoCocycle K A V) :
    autActCocycle φ (autActCocycle φ.symm θ) = θ := by ext x y; simp [autActCocycle_apply]

/-- `[Lemma 8]`: `autActCocycle φ θ` is a `2`-coboundary if and only if `θ` is a
`2`-coboundary. -/
theorem autActCocycle_mem_twoCoboundary_iff [IsScalarTower K A A] [SMulCommClass K A A]
    (hanti : NonAssocAlg.IsAnticommutativeMul A) (φ : A ≃ₙₐ[K] A) (θ : twoCocycle K A V) :
    autActCocycle φ θ ∈ twoCoboundary K A V hanti ↔ θ ∈ twoCoboundary K A V hanti := by
  have hfwd : ∀ (ψ : A ≃ₙₐ[K] A) (ϑ : twoCocycle K A V),
      ϑ ∈ twoCoboundary K A V hanti → autActCocycle ψ ϑ ∈ twoCoboundary K A V hanti := by
    intro ψ ϑ hϑ; rcases (mem_twoCoboundary_iff K A V hanti).mp hϑ with ⟨f, rfl⟩
    rw [mem_twoCoboundary_iff]
    refine ⟨f.comp (NonAssocAlg.linearEquivOfNonUnitalAlgEquiv (R := K) ψ).toLinearMap, ?_⟩
    ext x y; change f (ψ (x * y)) = f (ψ x * ψ y); rw [map_mul]
  exact ⟨fun h ↦ by simpa using hfwd φ.symm (autActCocycle φ θ) h, hfwd φ θ⟩

/-- Induced `K`-linear automorphism of `secondCohomology K A K hanti` associated to
`φ : A ≃ₙₐ[K] A`. -/
def autActCohom [IsScalarTower K A A] [SMulCommClass K A A]
    (hanti : NonAssocAlg.IsAnticommutativeMul A) (φ : A ≃ₙₐ[K] A) :
    secondCohomology K A K hanti ≃ₗ[K] secondCohomology K A K hanti :=
  { toLinearMap := (twoCoboundary K A K hanti).mapQ (twoCoboundary K A K hanti)
      (autActCocycle φ) fun θ hθ ↦ (autActCocycle_mem_twoCoboundary_iff hanti φ θ).mpr hθ
    invFun := (twoCoboundary K A K hanti).mapQ (twoCoboundary K A K hanti)
      (autActCocycle φ.symm) fun θ hθ ↦ (autActCocycle_mem_twoCoboundary_iff hanti φ.symm θ).mpr hθ
    left_inv := fun x ↦ Quotient.inductionOn x fun θ ↦
      congrArg (secondCohomologyMk K A K hanti) (autActCocycle_symm_apply_apply φ θ)
    right_inv := fun x ↦ Quotient.inductionOn x fun θ ↦
      congrArg (secondCohomologyMk K A K hanti) (autActCocycle_apply_symm_apply φ θ) }

@[simp, grind =]
theorem autActCohom_mk [IsScalarTower K A A] [SMulCommClass K A A]
    (hanti : NonAssocAlg.IsAnticommutativeMul A) (φ : A ≃ₙₐ[K] A) (θ : twoCocycle K A K) :
    autActCohom hanti φ (secondCohomologyMk K A K hanti θ) =
      secondCohomologyMk K A K hanti (autActCocycle φ θ) := by
  rw [secondCohomologyMk_def]; rfl

@[simp]
theorem autActCohom_symm_apply_apply [IsScalarTower K A A] [SMulCommClass K A A]
    (hanti : NonAssocAlg.IsAnticommutativeMul A) (φ : A ≃ₙₐ[K] A)
    (x : secondCohomology K A K hanti) :
    autActCohom hanti φ.symm (autActCohom hanti φ x) = x :=
  Quotient.inductionOn x fun θ ↦
    congrArg (secondCohomologyMk K A K hanti) (autActCocycle_symm_apply_apply φ θ)

@[simp]
theorem autActCohom_refl [IsScalarTower K A A] [SMulCommClass K A A]
    (hanti : NonAssocAlg.IsAnticommutativeMul A) :
    autActCohom hanti (NonUnitalAlgEquiv.refl K A) =
      LinearEquiv.refl K (secondCohomology K A K hanti) :=
  LinearEquiv.ext fun x ↦ Quotient.inductionOn x fun θ ↦
    congrArg (secondCohomologyMk K A K hanti) (autActCocycle_refl θ)

theorem autActCohom_trans [IsScalarTower K A A] [SMulCommClass K A A]
    (hanti : NonAssocAlg.IsAnticommutativeMul A) (φ ψ : A ≃ₙₐ[K] A) :
    autActCohom hanti (φ.trans ψ) = (autActCohom hanti ψ).trans (autActCohom hanti φ) :=
  LinearEquiv.ext fun x ↦ Quotient.inductionOn x fun θ ↦
    congrArg (secondCohomologyMk K A K hanti) (autActCocycle_trans φ ψ θ)

/-- Induced bijection of `φ : A ≃ₙₐ[K] A` on `Grassmannian K s (secondCohomology K A K hanti)`. -/
def autActGrassmann [IsScalarTower K A A] [SMulCommClass K A A]
    (hanti : NonAssocAlg.IsAnticommutativeMul A) (s : ℕ) (φ : A ≃ₙₐ[K] A) :
    Grassmannian K s (secondCohomology K A K hanti) ≃
      Grassmannian K s (secondCohomology K A K hanti) := Grassmannian.mapEquiv (autActCohom hanti φ)

@[simp, grind =]
theorem autActGrassmann_submodule [IsScalarTower K A A] [SMulCommClass K A A]
    (hanti : NonAssocAlg.IsAnticommutativeMul A) (s : ℕ) (φ : A ≃ₙₐ[K] A)
    (W : Grassmannian K s (secondCohomology K A K hanti)) :
    (autActGrassmann hanti s φ W).submodule =
      W.submodule.map (autActCohom hanti φ).toLinearMap := by dsimp [autActGrassmann]

@[simp]
theorem autActGrassmann_refl [IsScalarTower K A A] [SMulCommClass K A A]
    (hanti : NonAssocAlg.IsAnticommutativeMul A) (s : ℕ) :
    autActGrassmann hanti s (NonUnitalAlgEquiv.refl K A) =
      Equiv.refl (Grassmannian K s (secondCohomology K A K hanti)) := by
  ext W x; simp [autActGrassmann]

theorem autActGrassmann_trans [IsScalarTower K A A] [SMulCommClass K A A]
    (hanti : NonAssocAlg.IsAnticommutativeMul A) (s : ℕ) (φ ψ : A ≃ₙₐ[K] A) :
    autActGrassmann hanti s (φ.trans ψ) =
      (autActGrassmann hanti s ψ).trans (autActGrassmann hanti s φ) := by
  ext W x; simp [autActGrassmann, autActCohom_trans]

end AutomorphismAction

/-! ### 4. Annihilator Components and Theorem 2 -/

section AnnihilatorComponents

/-- An algebra `A` over a field `K` has an *annihilator component* if `A = I ⊕ K x` is a direct
sum of two two-sided ideals with `x ≠ 0`. -/
@[expose] def HasAnnihilatorComponent (K : Type*) [Field K] (A : Type*)
    [NonUnitalNonAssocRing A] [Module K A] : Prop :=
  ∃ (I : Submodule K A) (x : A), x ≠ 0 ∧
    (∀ a ∈ I, ∀ b : A, a * b ∈ I ∧ b * a ∈ I) ∧
    (∀ a ∈ Submodule.span K ({x} : Set A), ∀ b : A,
      a * b ∈ Submodule.span K ({x} : Set A) ∧ b * a ∈ Submodule.span K ({x} : Set A)) ∧
    IsCompl I (Submodule.span K ({x} : Set A))

/-- Unfolding characterization of `HasAnnihilatorComponent K A`. -/
theorem hasAnnihilatorComponent_iff (K : Type*) [Field K] (A : Type*)
    [NonUnitalNonAssocRing A] [Module K A] :
    HasAnnihilatorComponent K A ↔
      ∃ (I : Submodule K A) (x : A), x ≠ 0 ∧
        (∀ a ∈ I, ∀ b : A, a * b ∈ I ∧ b * a ∈ I) ∧
        (∀ a ∈ Submodule.span K ({x} : Set A), ∀ b : A,
          a * b ∈ Submodule.span K ({x} : Set A) ∧ b * a ∈ Submodule.span K ({x} : Set A)) ∧
        IsCompl I (Submodule.span K ({x} : Set A)) := Iff.rfl

private theorem hasAnnihilatorComponent_of_equiv {K C D : Type*} [Field K]
    [NonUnitalNonAssocRing C] [Module K C] [NonUnitalNonAssocRing D] [Module K D]
    (f : C ≃ₙₐ[K] D) (h : HasAnnihilatorComponent K C) : HasAnnihilatorComponent K D := by
  rcases h with ⟨I, x, hx, hI, hxid, hcompl⟩
  let flin : C ≃ₗ[K] D := NonAssocAlg.linearEquivOfNonUnitalAlgEquiv (R := K) f
  have hspan : (Submodule.span K ({x} : Set C)).map flin.toLinearMap =
      Submodule.span K ({f x} : Set D) := by rw [Submodule.map_span, Set.image_singleton]; rfl
  refine ⟨I.map flin.toLinearMap, f x, fun hfx ↦ hx (f.injective (hfx.trans (map_zero f).symm)),
    ?_, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ d; obtain ⟨b, rfl⟩ := f.surjective d
    exact ⟨⟨a * b, (hI a ha b).1, map_mul f a b⟩, ⟨b * a, (hI a ha b).2, map_mul f b a⟩⟩
  · rw [← hspan]; rintro _ ⟨a, ha, rfl⟩ d; obtain ⟨b, rfl⟩ := f.surjective d
    exact ⟨⟨a * b, (hxid a ha b).1, map_mul f a b⟩, ⟨b * a, (hxid a ha b).2, map_mul f b a⟩⟩
  · rw [← hspan, isCompl_iff]; refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]; rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      obtain rfl : a = b := flin.injective hab.symm
      rw [(Submodule.disjoint_def.mp hcompl.disjoint) a ha hb, map_zero]
    · rw [codisjoint_iff, eq_top_iff]; intro d _; obtain ⟨c, rfl⟩ := f.surjective d
      have hc : c ∈ I ⊔ Submodule.span K ({x} : Set C) := by rw [hcompl.codisjoint.eq_top]; trivial
      rcases Submodule.mem_sup.mp hc with ⟨a, ha, b, hb, rfl⟩
      rw [map_add]; exact Submodule.add_mem_sup ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩

/-- `HasAnnihilatorComponent` is invariant under `NonUnitalAlgEquiv`. -/
theorem hasAnnihilatorComponent_iff_of_equiv {K A B : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [NonUnitalNonAssocRing B] [Module K B]
    (e : A ≃ₙₐ[K] B) : HasAnnihilatorComponent K A ↔ HasAnnihilatorComponent K B :=
  ⟨hasAnnihilatorComponent_of_equiv e, hasAnnihilatorComponent_of_equiv e.symm⟩

private noncomputable def annCompFunctional {K B : Type*} [Field K]
    [NonUnitalNonAssocRing B] [Module K B] {I : Submodule K B} {u₀ : B} (hu₀ : u₀ ≠ 0)
    (hcompl : IsCompl I (Submodule.span K ({u₀} : Set B))) : B →ₗ[K] K :=
  ((LinearEquiv.toSpanNonzeroSingleton K B u₀ hu₀).symm.toLinearMap.comp
    (Submodule.quotientEquivOfIsCompl I (Submodule.span K ({u₀} : Set B)) hcompl).toLinearMap).comp
    I.mkQ

private theorem annCompFunctional_self {K B : Type*} [Field K]
    [NonUnitalNonAssocRing B] [Module K B] {I : Submodule K B} {u₀ : B} (hu₀ : u₀ ≠ 0)
    (hcompl : IsCompl I (Submodule.span K ({u₀} : Set B))) :
    annCompFunctional hu₀ hcompl u₀ = 1 := by
  simp only [annCompFunctional, LinearMap.comp_apply, LinearEquiv.coe_coe]
  let qEquiv := Submodule.quotientEquivOfIsCompl I (Submodule.span K ({u₀} : Set B)) hcompl
  have h1 : qEquiv (I.mkQ u₀) = ⟨u₀, Submodule.subset_span (Set.mem_singleton u₀)⟩ := by
    apply qEquiv.symm.injective; rw [LinearEquiv.symm_apply_apply]; rfl
  rw [h1, ← LinearEquiv.toSpanNonzeroSingleton_one K B u₀ hu₀]
  exact (LinearEquiv.toSpanNonzeroSingleton K B u₀ hu₀).symm_apply_apply 1

private theorem sub_annCompFunctional_smul_mem {K B : Type*} [Field K]
    [NonUnitalNonAssocRing B] [Module K B] {I : Submodule K B} {u₀ : B} (hu₀ : u₀ ≠ 0)
    (hcompl : IsCompl I (Submodule.span K ({u₀} : Set B))) (p : B) :
    p - annCompFunctional hu₀ hcompl p • u₀ ∈ I := by
  rw [← Submodule.Quotient.mk_eq_zero I]
  apply (Submodule.quotientEquivOfIsCompl I (Submodule.span K ({u₀} : Set B)) hcompl).injective
  rw [map_zero]; apply (LinearEquiv.toSpanNonzeroSingleton K B u₀ hu₀).symm.injective; rw [map_zero]
  change annCompFunctional hu₀ hcompl (p - annCompFunctional hu₀ hcompl p • u₀) = 0
  rw [map_sub, map_smul, annCompFunctional_self, smul_eq_mul, mul_one, sub_self]

private def centralExtInl {K A V : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [AddCommGroup V] [Module K V]
    (θ : twoCocycle K A V) : A →ₗ[K] CentralExt θ where
  toFun x := ⟨(x, 0)⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

private def centralExtInr {K A V : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [AddCommGroup V] [Module K V]
    (θ : twoCocycle K A V) : V →ₗ[K] CentralExt θ where
  toFun v := ⟨(0, v)⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

private lemma centralExt_sum_snd {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    {s : ℕ} (θ : twoCocycle K A (Fin s → K)) (v : Fin s → K) :
    (⟨(0, v)⟩ : CentralExt θ) = ∑ i : Fin s, v i • (⟨(0, Pi.single i 1)⟩ : CentralExt θ) := by
  change centralExtInr θ v = ∑ i : Fin s, v i • centralExtInr θ (Pi.single i 1)
  have h1 : (∑ i : Fin s, v i • centralExtInr θ (Pi.single i 1)) =
      centralExtInr θ (∑ i : Fin s, v i • Pi.single i (1 : K)) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ (map_smul _ _ _).symm
  rw [h1]; congr 1; ext k; simp [Finset.sum_apply, Pi.single_apply]

/-- **`[Lemma 13]`**: When `cocycleRadical K A (Fin s → K) θ ⊓ annihilator K A = ⊥`,
`CentralExt θ` admits an annihilator component if and only if the coordinate cohomology classes
`[θ_i]` (`i : Fin s`) are linearly dependent in `secondCohomology K A K hanti`. -/
theorem hasAnnihilatorComponent_centralExt_iff {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (hanti : NonAssocAlg.IsAnticommutativeMul A) {s : ℕ}
    (θ : twoCocycle K A (Fin s → K))
    (hrad : cocycleRadical K A (Fin s → K) θ ⊓ annihilator K A = ⊥) :
    HasAnnihilatorComponent K (CentralExt θ) ↔
      ¬ LinearIndependent K
        (fun i : Fin s ↦ secondCohomologyMk K A K hanti (cocycleCoord θ i)) := by
  classical
  constructor
  · rintro ⟨I, u₀, hu₀, hI, hu₀id, hcompl⟩
    let φ := annCompFunctional hu₀ hcompl
    have hφu₀ : φ u₀ = 1 := annCompFunctional_self hu₀ hcompl
    have hφI : ∀ a ∈ I, φ a = 0 := fun a ha ↦ by
      simp [φ, annCompFunctional, (Submodule.Quotient.mk_eq_zero I).mpr ha]
    have hsubI : ∀ p : CentralExt θ, p - φ p • u₀ ∈ I := sub_annCompFunctional_smul_mem hu₀ hcompl
    have hantiExt : NonAssocAlg.IsAnticommutativeMul (CentralExt θ) :=
      (isAnticommutativeMul_centralExt θ).mpr hanti
    have hφmul : ∀ p q : CentralExt θ, φ (p * q) = 0 := by
      intro p q; apply hφI
      have hp : p = (p - φ p • u₀) + φ p • u₀ := (sub_add_cancel p _).symm
      have hq : q = (q - φ q • u₀) + φ q • u₀ := (sub_add_cancel q _).symm
      have hprod : p * q = (p - φ p • u₀) * (q - φ q • u₀) +
          φ q • ((p - φ p • u₀) * u₀) + φ p • (u₀ * (q - φ q • u₀)) := by
        calc p * q = ((p - φ p • u₀) + φ p • u₀) * ((q - φ q • u₀) + φ q • u₀) := by
              conv_lhs => rw [hp, hq]
          _ = (p - φ p • u₀) * (q - φ q • u₀) + φ q • ((p - φ p • u₀) * u₀) +
                φ p • (u₀ * (q - φ q • u₀)) + (φ p * φ q) • (u₀ * u₀) := by
              rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
                mul_smul_comm, smul_smul]; abel
          _ = _ := by rw [hantiExt u₀, smul_zero, add_zero]
      rw [hprod]
      exact I.add_mem (I.add_mem (hI _ (hsubI p) _).1 (I.smul_mem _ (hI _ (hsubI p) u₀).1))
        (I.smul_mem _ (hI _ (hsubI q) u₀).2)
    have hu₀ann : u₀ ∈ annihilator K (CentralExt θ) := by
      rw [mem_annihilator_iff_of_anticommutative hantiExt]; intro q
      have hq : q = (q - φ q • u₀) + φ q • u₀ := (sub_add_cancel q _).symm
      have hmul : u₀ * q = u₀ * (q - φ q • u₀) := by
        calc u₀ * q = u₀ * ((q - φ q • u₀) + φ q • u₀) := by conv_lhs => rw [hq]
          _ = u₀ * (q - φ q • u₀) + φ q • (u₀ * u₀) := by rw [mul_add, mul_smul_comm]
          _ = u₀ * (q - φ q • u₀) := by rw [hantiExt u₀, smul_zero, add_zero]
      rw [hmul]
      exact (Submodule.disjoint_def.mp hcompl.disjoint) _ (hI _ (hsubI q) u₀).2
        ((hu₀id u₀ (Submodule.subset_span (Set.mem_singleton u₀)) _).1)
    have hu₀1 : u₀.val.1 = 0 := by
      have hm := (mem_annihilator_centralExt_iff θ u₀).mp hu₀ann
      rwa [hrad, Submodule.mem_bot] at hm
    let c : Fin s → K := fun i ↦ φ ⟨(0, Pi.single i 1)⟩
    have hc_ne : ∃ i₀ : Fin s, c i₀ ≠ 0 := by
      by_contra hall; push Not at hall
      have hφ0 : ∀ v : Fin s → K, φ ⟨(0, v)⟩ = 0 := fun v ↦ by
        rw [centralExt_sum_snd θ v, map_sum]
        exact Finset.sum_eq_zero fun i _ ↦ by
          rw [map_smul, smul_eq_mul]; change v i * c i = 0; rw [hall i, mul_zero]
      have hu₀eq : u₀ = ⟨(0, u₀.val.2)⟩ := LinearMap.BilinAlg.ext (Prod.ext hu₀1 rfl)
      rw [hu₀eq, hφ0] at hφu₀; exact zero_ne_one hφu₀
    rcases hc_ne with ⟨i₀, hci₀⟩
    rw [Fintype.not_linearIndependent_iff]; refine ⟨c, ?_, i₀, hci₀⟩
    let f : A →ₗ[K] K := -(φ.comp (centralExtInl θ))
    have hsum : ∑ i : Fin s, c i • cocycleCoord θ i = coboundaryMap K A K hanti f := by
      ext x y
      have hpq : (⟨(x, 0)⟩ : CentralExt θ) * ⟨(y, 0)⟩ =
          ⟨(x * y, 0)⟩ + ⟨(0, (θ : A →ₗ[K] A →ₗ[K] (Fin s → K)) x y)⟩ := by ext <;> simp
      rw [centralExt_sum_snd θ] at hpq
      have h0 := hφmul ⟨(x, 0)⟩ ⟨(y, 0)⟩
      rw [hpq, map_add, map_sum] at h0
      simp only [map_smul, smul_eq_mul, Submodule.coe_sum, Submodule.coe_smul_of_tower,
        LinearMap.sum_apply, LinearMap.smul_apply, cocycleCoord_apply, coboundaryMap_apply, f,
        LinearMap.neg_apply, LinearMap.comp_apply, centralExtInl, LinearMap.coe_mk,
        AddHom.coe_mk, c] at h0 ⊢
      rw [← eq_neg_of_add_eq_zero_right h0]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hmap : secondCohomologyMk K A K hanti (∑ i : Fin s, c i • cocycleCoord θ i) = 0 := by
      rw [hsum, secondCohomologyMk_def, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact LinearMap.mem_range_self _ f
    simpa only [map_sum, map_smul] using hmap
  · intro hnotli
    rw [Fintype.not_linearIndependent_iff] at hnotli
    rcases hnotli with ⟨c, hsum0, i₀, hci₀⟩
    have hsum0' : secondCohomologyMk K A K hanti (∑ i : Fin s, c i • cocycleCoord θ i) = 0 := by
      simpa only [map_sum, map_smul] using hsum0
    have hcob : ∑ i : Fin s, c i • cocycleCoord θ i ∈ twoCoboundary K A K hanti := by
      rw [secondCohomologyMk_def, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hsum0'
      exact hsum0'
    rcases (mem_twoCoboundary_iff K A K hanti).mp hcob with ⟨f, hf⟩
    let ψ : CentralExt θ →ₗ[K] K :=
      { toFun := fun p ↦ -f p.val.1 + ∑ i : Fin s, c i * p.val.2 i
        map_add' := fun p q ↦ by
          simp only [LinearMap.BilinAlg.add_val, Prod.fst_add, Prod.snd_add, Pi.add_apply,
            map_add, mul_add, Finset.sum_add_distrib]; ring
        map_smul' := fun r p ↦ by
          simp only [LinearMap.BilinAlg.smul_val, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
            map_smul, smul_eq_mul, RingHom.id_apply]
          rw [mul_add, Finset.mul_sum]
          exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun i _ ↦ by ring) }
    let u₀ : CentralExt θ := ⟨(0, Pi.single i₀ 1)⟩
    have hu₀ : u₀ ≠ 0 := fun h0 ↦ by
      have h1 := congrArg (fun p : CentralExt θ ↦ p.val.2 i₀) h0; simp [u₀] at h1
    have hψu₀ : ψ u₀ = c i₀ := by simp [ψ, u₀, Pi.single_apply]
    have hψmul : ∀ p q : CentralExt θ, ψ (p * q) = 0 := fun p q ↦ by
      have hxy := congrArg (fun d : twoCocycle K A K ↦ (d : A →ₗ[K] A →ₗ[K] K) p.val.1 q.val.1) hf
      simp only [coboundaryMap_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower,
        LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, cocycleCoord_apply] at hxy
      simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.BilinAlg.mul_val,
        centralExtMul_apply, hxy, neg_add_cancel]
    refine ⟨LinearMap.ker ψ, u₀, hu₀, fun a _ b ↦ ⟨LinearMap.mem_ker.mpr (hψmul a b),
      LinearMap.mem_ker.mpr (hψmul b a)⟩, ?_, ?_⟩
    · intro a ha b
      rcases Submodule.mem_span_singleton.mp ha with ⟨r, rfl⟩
      have : (r • u₀) * b = 0 ∧ b * (r • u₀) = 0 := ⟨by ext <;> simp [u₀], by ext <;> simp [u₀]⟩
      rw [this.1, this.2]; exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
    · rw [isCompl_iff]; refine ⟨?_, ?_⟩
      · rw [Submodule.disjoint_def]; intro p hpI hpS
        rcases Submodule.mem_span_singleton.mp hpS with ⟨r, rfl⟩
        rw [LinearMap.mem_ker, map_smul, hψu₀, smul_eq_mul, mul_eq_zero] at hpI
        rw [hpI.resolve_right hci₀, zero_smul]
      · rw [codisjoint_iff, eq_top_iff]; intro p _
        rw [(sub_add_cancel p ((ψ p * (c i₀)⁻¹) • u₀)).symm]
        refine Submodule.add_mem_sup ?_ (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩)
        rw [LinearMap.mem_ker, map_sub, map_smul, hψu₀, smul_eq_mul,
          mul_assoc, inv_mul_cancel₀ hci₀, mul_one, sub_self]

private theorem centralExt_nonempty_equiv_mp {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (hanti : NonAssocAlg.IsAnticommutativeMul A) {s : ℕ}
    (θ ϑ : twoCocycle K A (Fin s → K))
    (hno_ann : ¬ HasAnnihilatorComponent K (CentralExt θ))
    (hrad_θ : cocycleRadical K A (Fin s → K) θ ⊓ annihilator K A = ⊥)
    (hrad_ϑ : cocycleRadical K A (Fin s → K) ϑ ⊓ annihilator K A = ⊥)
    (heq : Nonempty (CentralExt θ ≃ₙₐ[K] CentralExt ϑ)) :
    ∃ φ : A ≃ₙₐ[K] A,
      Submodule.span K (Set.range (fun i : Fin s ↦
        autActCohom hanti φ (secondCohomologyMk K A K hanti (cocycleCoord ϑ i)))) =
      Submodule.span K (Set.range (fun i : Fin s ↦
        secondCohomologyMk K A K hanti (cocycleCoord θ i))) := by
  classical
  have hli_θ : LinearIndependent K
      (fun i : Fin s ↦ secondCohomologyMk K A K hanti (cocycleCoord θ i)) := by
    by_contra hnot; exact hno_ann ((hasAnnihilatorComponent_centralExt_iff hanti θ hrad_θ).mpr hnot)
  rcases heq with ⟨e⟩
  have hno_ann_ϑ : ¬ HasAnnihilatorComponent K (CentralExt ϑ) := by
    rwa [← hasAnnihilatorComponent_iff_of_equiv e]
  have hli_ϑ : LinearIndependent K
      (fun i : Fin s ↦ secondCohomologyMk K A K hanti (cocycleCoord ϑ i)) := by
    by_contra hnot
    exact hno_ann_ϑ ((hasAnnihilatorComponent_centralExt_iff hanti ϑ hrad_ϑ).mpr hnot)
  have hv0 : ∀ v : Fin s → K, (e ⟨(0, v)⟩).val.1 = 0 := fun v ↦ by
    have hv_ann : (⟨(0, v)⟩ : CentralExt θ) ∈ annihilator K (CentralExt θ) := by
      rw [mem_annihilator_centralExt_iff, hrad_θ]; exact Submodule.zero_mem ⊥
    have hev_ann : e ⟨(0, v)⟩ ∈ annihilator K (CentralExt ϑ) := by
      rw [← annihilator_map (NonAssocAlg.linearEquivOfNonUnitalAlgEquiv (R := K) e) (map_mul e)]
      exact ⟨⟨(0, v)⟩, hv_ann, rfl⟩
    rwa [mem_annihilator_centralExt_iff, hrad_ϑ, Submodule.mem_bot] at hev_ann
  let elin : CentralExt θ →ₗ[K] CentralExt ϑ :=
    (NonAssocAlg.linearEquivOfNonUnitalAlgEquiv (R := K) e).toLinearMap
  let pr1 : CentralExt ϑ →ₗ[K] A :=
    (LinearMap.fst K A (Fin s → K)).comp
      (LinearMap.ofBilinAlg (centralExtMul K A (Fin s → K) ϑ)).toLinearMap
  let pr2 : CentralExt ϑ →ₗ[K] (Fin s → K) :=
    (LinearMap.snd K A (Fin s → K)).comp
      (LinearMap.ofBilinAlg (centralExtMul K A (Fin s → K) ϑ)).toLinearMap
  let ψ : (Fin s → K) →ₗ[K] (Fin s → K) := pr2.comp (elin.comp (centralExtInr θ))
  let φ₀ : A →ₗ[K] A := pr1.comp (elin.comp (centralExtInl θ))
  let f : A →ₗ[K] (Fin s → K) := pr2.comp (elin.comp (centralExtInl θ))
  have hψ_inj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro v hv; rw [LinearMap.mem_ker] at hv
    have he0 : e ⟨(0, v)⟩ = 0 := LinearMap.BilinAlg.ext (Prod.ext (hv0 v) hv)
    rw [Submodule.mem_bot]
    exact congrArg (fun p : CentralExt θ ↦ p.val.2) (e.injective (he0.trans (map_zero e).symm))
  have he_decomp : ∀ (x : A) (v : Fin s → K), e ⟨(x, v)⟩ = ⟨(φ₀ x, f x + ψ v)⟩ := by
    intro x v
    have hsplit : (⟨(x, v)⟩ : CentralExt θ) = ⟨(x, 0)⟩ + ⟨(0, v)⟩ := by ext <;> simp
    rw [hsplit, map_add]; ext <;> [simp [φ₀, pr1, elin, centralExtInl, hv0 v]; rfl]
  have hφ_mul : ∀ x y : A, φ₀ (x * y) = φ₀ x * φ₀ y := fun x y ↦ by
    have h1 := congrArg (fun p : CentralExt ϑ ↦ p.val.1) (map_mul e ⟨(x, 0)⟩ ⟨(y, 0)⟩)
    rw [he_decomp, he_decomp, he_decomp] at h1; exact h1
  have hψ_surj : Function.Surjective ψ := LinearMap.injective_iff_surjective.mp hψ_inj
  have hφ_inj : Function.Injective φ₀ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro x hx; rw [LinearMap.mem_ker] at hx
    obtain ⟨v, hv⟩ := hψ_surj (f x)
    have heeq : e ⟨(x, 0)⟩ = e ⟨(0, v)⟩ := by simp [he_decomp, hx, hv]
    rw [Submodule.mem_bot]; exact congrArg (fun p : CentralExt θ ↦ p.val.1) (e.injective heeq)
  have hφ_surj : Function.Surjective φ₀ := fun a ↦ by
    obtain ⟨p, hp⟩ := e.surjective ⟨(a, 0)⟩; refine ⟨p.val.1, ?_⟩
    have h1 : (e ⟨(p.val.1, p.val.2)⟩).val.1 = a := congrArg (fun q : CentralExt ϑ ↦ q.val.1) hp
    rw [he_decomp] at h1; exact h1
  let φ : A ≃ₙₐ[K] A :=
    { Equiv.ofBijective φ₀ ⟨hφ_inj, hφ_surj⟩ with
      map_mul' := hφ_mul, map_add' := φ₀.map_add, map_smul' := φ₀.map_smul }
  have hcocycle_rel : ∀ x y : A,
      ψ ((θ : A →ₗ[K] A →ₗ[K] (Fin s → K)) x y) + f (x * y) =
        (ϑ : A →ₗ[K] A →ₗ[K] (Fin s → K)) (φ x) (φ y) := fun x y ↦ by
    have h2 := congrArg (fun p : CentralExt ϑ ↦ p.val.2) (map_mul e ⟨(x, 0)⟩ ⟨(y, 0)⟩)
    have hm1 : (⟨(x, 0)⟩ : CentralExt θ) * ⟨(y, 0)⟩ =
        ⟨(x * y, (θ : A →ₗ[K] A →ₗ[K] (Fin s → K)) x y)⟩ := by ext <;> simp
    rw [hm1, he_decomp, he_decomp, he_decomp] at h2
    have hm2 : ((⟨(φ₀ x, f x + ψ 0)⟩ : CentralExt ϑ) * ⟨(φ₀ y, f y + ψ 0)⟩).val.2 =
        (ϑ : A →ₗ[K] A →ₗ[K] (Fin s → K)) (φ x) (φ y) := rfl
    rw [hm2, add_comm] at h2; exact h2
  have hfin_θ : FiniteDimensional K (Submodule.span K (Set.range (fun i : Fin s ↦
      secondCohomologyMk K A K hanti (cocycleCoord θ i)))) :=
    FiniteDimensional.span_of_finite K (Set.finite_range _)
  refine ⟨φ, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    have hcoord : cocycleCoord (autActCocycle φ ϑ) j =
        ∑ i : Fin s, (ψ (Pi.single i 1) j) • cocycleCoord θ i +
          coboundaryMap K A K hanti ((LinearMap.proj j).comp f) := by
      ext x y; have hrel := congrFun (hcocycle_rel x y) j; rw [Pi.add_apply] at hrel
      have hv : (θ : A →ₗ[K] A →ₗ[K] (Fin s → K)) x y =
          ∑ i : Fin s, ((θ : A →ₗ[K] A →ₗ[K] (Fin s → K)) x y i) • Pi.single i 1 := by
        ext k; simp [Pi.single_apply]
      have hψv : ψ ((θ : A →ₗ[K] A →ₗ[K] (Fin s → K)) x y) j =
          ∑ i : Fin s, ψ (Pi.single i 1) j * (θ : A →ₗ[K] A →ₗ[K] (Fin s → K)) x y i := by
        conv_lhs => rw [hv]
        rw [map_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      calc ((cocycleCoord (autActCocycle φ ϑ) j : twoCocycle K A K) : A →ₗ[K] A →ₗ[K] K) x y
          = (ϑ : A →ₗ[K] A →ₗ[K] (Fin s → K)) (φ x) (φ y) j := rfl
        _ = ψ ((θ : A →ₗ[K] A →ₗ[K] (Fin s → K)) x y) j + f (x * y) j := hrel.symm
        _ = ∑ i : Fin s, ψ (Pi.single i 1) j *
              (θ : A →ₗ[K] A →ₗ[K] (Fin s → K)) x y i + f (x * y) j := by rw [hψv]
        _ = _ := by
            simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul_of_tower,
              LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
              cocycleCoord_apply, coboundaryMap_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    have hcohom : autActCohom hanti φ (secondCohomologyMk K A K hanti (cocycleCoord ϑ j)) =
        ∑ i : Fin s, (ψ (Pi.single i 1) j) •
          secondCohomologyMk K A K hanti (cocycleCoord θ i) := by
      rw [autActCohom_mk]
      change secondCohomologyMk K A K hanti (cocycleCoord (autActCocycle φ ϑ) j) = _
      rw [hcoord, map_add, map_sum]
      have hcob0 : secondCohomologyMk K A K hanti
          (coboundaryMap K A K hanti ((LinearMap.proj j).comp f)) = 0 := by
        rw [secondCohomologyMk_def, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact LinearMap.mem_range_self _ _
      rw [hcob0, add_zero]; simp only [map_smul]
    dsimp only; rw [hcohom]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · have hli_act : LinearIndependent K (fun i : Fin s ↦
        autActCohom hanti φ (secondCohomologyMk K A K hanti (cocycleCoord ϑ i))) :=
      ((autActCohom hanti φ).toLinearMap.linearIndependent_iff (LinearEquiv.ker _)).mpr hli_ϑ
    rw [finrank_span_eq_card hli_act, finrank_span_eq_card hli_θ]

private theorem centralExt_nonempty_equiv_mpr {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (hanti : NonAssocAlg.IsAnticommutativeMul A) {s : ℕ}
    (θ ϑ : twoCocycle K A (Fin s → K))
    (hno_ann : ¬ HasAnnihilatorComponent K (CentralExt θ))
    (hrad_θ : cocycleRadical K A (Fin s → K) θ ⊓ annihilator K A = ⊥)
    (φ : A ≃ₙₐ[K] A)
    (hspan :
      Submodule.span K (Set.range (fun i : Fin s ↦
        autActCohom hanti φ (secondCohomologyMk K A K hanti (cocycleCoord ϑ i)))) =
      Submodule.span K (Set.range (fun i : Fin s ↦
        secondCohomologyMk K A K hanti (cocycleCoord θ i)))) :
    Nonempty (CentralExt θ ≃ₙₐ[K] CentralExt ϑ) := by
  classical
  have hli_θ : LinearIndependent K
      (fun i : Fin s ↦ secondCohomologyMk K A K hanti (cocycleCoord θ i)) := by
    by_contra hnot; exact hno_ann ((hasAnnihilatorComponent_centralExt_iff hanti θ hrad_θ).mpr hnot)
  let v : Fin s → secondCohomology K A K hanti :=
    fun i ↦ secondCohomologyMk K A K hanti (cocycleCoord θ i)
  let w : Fin s → secondCohomology K A K hanti :=
    fun i ↦ autActCohom hanti φ (secondCohomologyMk K A K hanti (cocycleCoord ϑ i))
  have hspan' : Submodule.span K (Set.range w) = Submodule.span K (Set.range v) := hspan
  have hli_w : LinearIndependent K w := by
    refine linearIndependent_iff_card_eq_finrank_span.mpr ?_
    change Fintype.card (Fin s) = Module.finrank K (Submodule.span K (Set.range w))
    rw [hspan', finrank_span_eq_card hli_θ]
  let bw : Module.Basis (Fin s) K (Submodule.span K (Set.range w)) := Module.Basis.span hli_w
  have hbw : ∀ i : Fin s, (bw i : secondCohomology K A K hanti) = w i := fun i ↦
    congrArg Subtype.val (Module.Basis.span_apply hli_w i)
  have hv_mem : ∀ j : Fin s, v j ∈ Submodule.span K (Set.range w) := fun j ↦
    hspan' ▸ Submodule.subset_span ⟨j, rfl⟩
  let M : Fin s → Fin s → K := fun i j ↦ bw.repr ⟨v j, hv_mem j⟩ i
  have hv_eq : ∀ j : Fin s, v j = ∑ i : Fin s, M i j • w i := fun j ↦ by
    have hval := congrArg Subtype.val (bw.sum_repr ⟨v j, hv_mem j⟩)
    simp only [Submodule.coe_sum, SetLike.val_smul, hbw] at hval; exact hval.symm
  let ψT : (Fin s → K) →ₗ[K] (Fin s → K) :=
    { toFun := fun u j ↦ ∑ i : Fin s, M i j * u i
      map_add' := fun _ _ ↦ by ext j; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r u ↦ by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring }
  have hψT_inj : Function.Injective ψT := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro u hu
    rw [LinearMap.mem_ker] at hu; rw [Submodule.mem_bot]; ext i₀
    have hbw_mem : (bw i₀ : secondCohomology K A K hanti) ∈ Submodule.span K (Set.range v) := by
      rw [hbw i₀, ← hspan']; exact hbw i₀ ▸ (bw i₀).2
    rcases (Submodule.mem_span_range_iff_exists_fun K).mp hbw_mem with ⟨c, hc⟩
    have hc_comb : ∑ i : Fin s, (∑ j : Fin s, c j * M i j) • w i = w i₀ := by
      calc ∑ i : Fin s, (∑ j : Fin s, c j * M i j) • w i
          = ∑ i : Fin s, ∑ j : Fin s, c j • (M i j • w i) :=
              Finset.sum_congr rfl fun i _ ↦ by simp_rw [Finset.sum_smul, smul_smul]
        _ = ∑ j : Fin s, c j • (∑ i : Fin s, M i j • w i) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ ↦ (Finset.smul_sum).symm
        _ = ∑ j : Fin s, c j • v j := Finset.sum_congr rfl fun j _ ↦ by rw [hv_eq j]
        _ = w i₀ := hc.trans (hbw i₀)
    have hbasis_eq : ∀ i : Fin s, (∑ j : Fin s, c j * M i j) = if i = i₀ then 1 else 0 := by
      have hdiff : ∑ i : Fin s,
          ((∑ j : Fin s, c j * M i j) - if i = i₀ then 1 else 0) • w i = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hc_comb, sub_self]
      intro i; exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli_w _ hdiff i)
    have hsum_zero : ∑ j : Fin s, c j * (∑ i : Fin s, M i j * u i) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have hj : ∑ i : Fin s, M i j * u i = 0 := congrFun hu j
        rw [hj, mul_zero]
    have hswap : ∑ j : Fin s, c j * (∑ i : Fin s, M i j * u i) = u i₀ := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      calc ∑ i : Fin s, ∑ j : Fin s, c j * (M i j * u i)
          = ∑ i : Fin s, (∑ j : Fin s, c j * M i j) * u i :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm
        _ = ∑ i : Fin s, (if i = i₀ then 1 else 0) * u i :=
              Finset.sum_congr rfl fun i _ ↦ by rw [hbasis_eq i]
        _ = u i₀ := by simp
    exact hswap.symm.trans hsum_zero
  let ψe : (Fin s → K) ≃ₗ[K] (Fin s → K) :=
    LinearEquiv.ofBijective ψT ⟨hψT_inj, LinearMap.injective_iff_surjective.mp hψT_inj⟩
  let ϑ' : twoCocycle K A (Fin s → K) :=
    ⟨{ toFun := fun x ↦
         { toFun := fun y ↦ ψe ((ϑ : A →ₗ[K] A →ₗ[K] (Fin s → K)) (φ x) (φ y))
           map_add' := fun _ _ ↦ by simp [map_add]
           map_smul' := fun _ _ ↦ by simp [map_smul] }
       map_add' := fun _ _ ↦ by ext y; simp [map_add]
       map_smul' := fun _ _ ↦ by ext y; simp [map_smul] },
     mem_twoCocycle_iff.mpr fun x ↦ by
       dsimp; rw [twoCocycle_self ϑ (φ x), map_zero]⟩
  have hsub : θ - ϑ' ∈ twoCoboundary K A (Fin s → K) hanti := by
    rw [mem_twoCoboundary_pi_iff]; intro j
    have hcoord : cocycleCoord ϑ' j =
        ∑ i : Fin s, M i j • autActCocycle φ (cocycleCoord ϑ i) := by
      ext x y
      change ψT ((ϑ : A →ₗ[K] A →ₗ[K] (Fin s → K)) (φ x) (φ y)) j =
        ((∑ i : Fin s, M i j • autActCocycle φ (cocycleCoord ϑ i) : twoCocycle K A K) :
          A →ₗ[K] A →ₗ[K] K) x y
      simp only [ψT, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum,
        Submodule.coe_smul_of_tower, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        autActCocycle_apply, cocycleCoord_apply]
    have heq_mk : secondCohomologyMk K A K hanti (cocycleCoord θ j) =
        secondCohomologyMk K A K hanti (cocycleCoord ϑ' j) := by
      rw [hcoord, map_sum]; simp only [map_smul, ← autActCohom_mk]; exact hv_eq j
    rw [secondCohomologyMk_def, Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.eq] at heq_mk
    rw [cocycleCoord_sub]; exact heq_mk
  let e' : CentralExt ϑ' ≃ₙₐ[K] CentralExt ϑ :=
    { toFun := fun p ↦ ⟨(φ p.val.1, ψe.symm p.val.2)⟩
      invFun := fun q ↦ ⟨(φ.symm q.val.1, ψe q.val.2)⟩
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun q ↦ by ext <;> simp
      map_mul' := fun p q ↦ by
        apply LinearMap.BilinAlg.ext; apply Prod.ext
        · exact map_mul φ p.val.1 q.val.1
        · exact ψe.symm_apply_apply _
      map_add' := fun p q ↦ by ext <;> simp [map_add]
      map_smul' := fun r p ↦ by ext <;> simp [map_smul] }
  exact ⟨(centralExtEquivOfSub hanti hsub).trans e'⟩

/-- **`[Lemma 14]`**: If `CentralExt θ` has no annihilator component and both `θ` and `ϑ` have
trivial radical intersection with `annihilator K A`, then
`Nonempty (CentralExt θ ≃ₙₐ[K] CentralExt ϑ)` holds if and only if some `φ : A ≃ₙₐ[K] A` sends
`span {[ϑ_i]}` onto `span {[θ_i]}`. -/
theorem centralExt_nonempty_equiv_iff {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (hanti : NonAssocAlg.IsAnticommutativeMul A) {s : ℕ}
    (θ ϑ : twoCocycle K A (Fin s → K))
    (hno_ann : ¬ HasAnnihilatorComponent K (CentralExt θ))
    (hrad_θ : cocycleRadical K A (Fin s → K) θ ⊓ annihilator K A = ⊥)
    (hrad_ϑ : cocycleRadical K A (Fin s → K) ϑ ⊓ annihilator K A = ⊥) :
    Nonempty (CentralExt θ ≃ₙₐ[K] CentralExt ϑ) ↔
      ∃ φ : A ≃ₙₐ[K] A,
        Submodule.span K (Set.range (fun i : Fin s ↦
          autActCohom hanti φ (secondCohomologyMk K A K hanti (cocycleCoord ϑ i)))) =
        Submodule.span K (Set.range (fun i : Fin s ↦
          secondCohomologyMk K A K hanti (cocycleCoord θ i))) :=
  ⟨centralExt_nonempty_equiv_mp hanti θ ϑ hno_ann hrad_θ hrad_ϑ,
   fun ⟨φ, hspan⟩ ↦ centralExt_nonempty_equiv_mpr hanti θ ϑ hno_ann hrad_θ φ hspan⟩

end AnnihilatorComponents

/-! ### 5. Admissible Grassmannians, `Aut(A)`-Orbits, and Theorem 2 -/

section TheoremTwo

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- **`[Lemma 15]`**: The radical intersection `θ^⊥ ∩ Ann(A)` depends only on the subspace of
`H²(A, K)` spanned by `[θ_1], …, [θ_s]`. -/
theorem cocycleRadical_inf_annihilator_eq_of_span_eq
    (hanti : NonAssocAlg.IsAnticommutativeMul A) {s : ℕ}
    (θ ϑ : twoCocycle K A (Fin s → K))
    (hspan :
      Submodule.span K (Set.range (fun i : Fin s ↦
        secondCohomologyMk K A K hanti (cocycleCoord θ i))) =
      Submodule.span K (Set.range (fun i : Fin s ↦
        secondCohomologyMk K A K hanti (cocycleCoord ϑ i)))) :
    cocycleRadical K A (Fin s → K) θ ⊓ annihilator K A =
      cocycleRadical K A (Fin s → K) ϑ ⊓ annihilator K A := by
  have hle : ∀ (α β : twoCocycle K A (Fin s → K)),
      Submodule.span K (Set.range (fun i : Fin s ↦
        secondCohomologyMk K A K hanti (cocycleCoord α i))) ≤
      Submodule.span K (Set.range (fun i : Fin s ↦
        secondCohomologyMk K A K hanti (cocycleCoord β i))) →
      cocycleRadical K A (Fin s → K) β ⊓ annihilator K A ≤
        cocycleRadical K A (Fin s → K) α ⊓ annihilator K A := by
    intro α β hsub x hx; rw [Submodule.mem_inf] at hx ⊢; refine ⟨?_, hx.2⟩
    rw [cocycleRadical_pi_eq_iInf, Submodule.mem_iInf]; intro j
    have hmem : secondCohomologyMk K A K hanti (cocycleCoord α j) ∈
        Submodule.span K (Set.range (fun i : Fin s ↦
          secondCohomologyMk K A K hanti (cocycleCoord β i))) :=
      hsub (Submodule.subset_span ⟨j, rfl⟩)
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem; rcases hmem with ⟨c, hc⟩
    have hcomb_eq : secondCohomologyMk K A K hanti (∑ i : Fin s, c i • cocycleCoord β i) =
        secondCohomologyMk K A K hanti (cocycleCoord α j) := by
      rw [map_sum]; simp only [map_smul]; exact hc
    rw [secondCohomologyMk_def, Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.eq] at hcomb_eq
    have hrad_eq := cocycleRadical_inf_annihilator_eq_of_sub hanti hcomb_eq
    have hx_comb : x ∈ cocycleRadical K A K (∑ i : Fin s, c i • cocycleCoord β i) ⊓
        annihilator K A := by
      rw [Submodule.mem_inf]; refine ⟨?_, hx.2⟩; rw [mem_cocycleRadical_iff]; intro y
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hxi : x ∈ cocycleRadical K A K (cocycleCoord β i) := by
        have hx' := hx.1; rw [cocycleRadical_pi_eq_iInf, Submodule.mem_iInf] at hx'; exact hx' i
      rw [mem_cocycleRadical_iff.mp hxi y, mul_zero]
    rw [hrad_eq] at hx_comb; exact (Submodule.mem_inf.mp hx_comb).1
  exact le_antisymm (hle ϑ θ hspan.ge) (hle θ ϑ hspan.le)

variable (K A)
/-- The admissible Grassmannian `T_s(A)` of `s`-dimensional subspaces `W = ⟨[θ_1], …, [θ_s]⟩`
in `H²(A, K)` satisfying `θ^⊥ ∩ Ann(A) = ⊥`. -/
@[expose] def admissibleGrassmannian (s : ℕ) (hanti : NonAssocAlg.IsAnticommutativeMul A) :
    Set (Grassmannian K s (secondCohomology K A K hanti)) :=
  {W | ∃ θ : twoCocycle K A (Fin s → K),
    W.submodule = Submodule.span K (Set.range (fun i : Fin s ↦
      secondCohomologyMk K A K hanti (cocycleCoord θ i))) ∧
    cocycleRadical K A (Fin s → K) θ ⊓ annihilator K A = ⊥}
variable {K A}

theorem autActGrassmann_symm_self
    (hanti : NonAssocAlg.IsAnticommutativeMul A) (s : ℕ) (φ : A ≃ₙₐ[K] A)
    (W : Grassmannian K s (secondCohomology K A K hanti)) :
    autActGrassmann hanti s φ.symm (autActGrassmann hanti s φ W) = W := by
  ext x; simp only [autActGrassmann_submodule, Submodule.mem_map, LinearEquiv.coe_coe]
  refine ⟨?_, fun hx ↦ ⟨autActCohom hanti φ x, ⟨x, hx, rfl⟩,
    autActCohom_symm_apply_apply hanti φ x⟩⟩
  rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; rwa [autActCohom_symm_apply_apply]

/-- **`[Lemma 16]`**: The admissible Grassmannian `T_s(A)` is stable under `Aut(A)`. -/
theorem autActGrassmann_mem_admissibleGrassmannian_iff
    (hanti : NonAssocAlg.IsAnticommutativeMul A) (s : ℕ) (φ : A ≃ₙₐ[K] A)
    (W : Grassmannian K s (secondCohomology K A K hanti)) :
    autActGrassmann hanti s φ W ∈ admissibleGrassmannian K A s hanti ↔
      W ∈ admissibleGrassmannian K A s hanti := by
  have hfwd : ∀ (ψ : A ≃ₙₐ[K] A) (U : Grassmannian K s (secondCohomology K A K hanti)),
      U ∈ admissibleGrassmannian K A s hanti →
        autActGrassmann hanti s ψ U ∈ admissibleGrassmannian K A s hanti := by
    rintro ψ U ⟨θ, hspan, hrad⟩; refine ⟨autActCocycle ψ θ, ?_, ?_⟩
    · rw [autActGrassmann_submodule, hspan, Submodule.map_span, ← Set.range_comp]; rfl
    · rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_inf] at hx; rw [Submodule.mem_bot]
      have hψx_rad : ψ x ∈ cocycleRadical K A (Fin s → K) θ := by
        rw [mem_cocycleRadical_iff]; intro y; obtain ⟨z, rfl⟩ := ψ.surjective y
        exact mem_cocycleRadical_iff.mp hx.1 z
      have hψx_ann : ψ x ∈ annihilator K A := by
        rw [← annihilator_map (NonAssocAlg.linearEquivOfNonUnitalAlgEquiv (R := K) ψ) (map_mul ψ)]
        exact ⟨x, hx.2, rfl⟩
      exact ψ.injective (((Submodule.mem_bot K).mp (hrad ▸ Submodule.mem_inf.mpr
        ⟨hψx_rad, hψx_ann⟩)).trans (map_zero ψ).symm)
  refine ⟨fun h ↦ ?_, hfwd φ W⟩
  have h' := hfwd φ.symm (autActGrassmann hanti s φ W) h; rwa [autActGrassmann_symm_self] at h'

/-- Orbit equivalence relation under `Aut(A)` on
`Grassmannian K s (secondCohomology K A K hanti)`. -/
@[expose] def GrassmannianAutRel (hanti : NonAssocAlg.IsAnticommutativeMul A) (s : ℕ)
    (W₁ W₂ : Grassmannian K s (secondCohomology K A K hanti)) : Prop :=
  ∃ φ : A ≃ₙₐ[K] A, autActGrassmann hanti s φ W₁ = W₂

/-- `Setoid` of `Aut(A)`-orbits on `S ⊆ Grassmannian K s (secondCohomology K A K hanti)`. -/
@[expose] def grassmannianOrbitSetoid (hanti : NonAssocAlg.IsAnticommutativeMul A) (s : ℕ)
    (S : Set (Grassmannian K s (secondCohomology K A K hanti))) : Setoid S where
  r W₁ W₂ := GrassmannianAutRel hanti s W₁.1 W₂.1
  iseqv := ⟨fun _ ↦ ⟨NonUnitalAlgEquiv.refl K A, by simp⟩,
    fun ⟨φ, hφ⟩ ↦ ⟨φ.symm, by rw [← hφ, autActGrassmann_symm_self]⟩,
    fun ⟨φ, hφ⟩ ⟨ψ, hψ⟩ ↦ ⟨ψ.trans φ, by rw [autActGrassmann_trans, Equiv.trans_apply, hφ, hψ]⟩⟩

/-- The set of `Aut(A)`-orbits on `S ⊆ Grassmannian K s (secondCohomology K A K hanti)`. -/
abbrev GrassmannianAutOrbit (hanti : NonAssocAlg.IsAnticommutativeMul A) (s : ℕ)
    (S : Set (Grassmannian K s (secondCohomology K A K hanti))) : Type _ :=
  Quotient (grassmannianOrbitSetoid hanti s S)

/-- Admissibility predicate on `θ : twoCocycle K A (Fin s → K)`: `θ^⊥ ∩ Ann(A) = ⊥` and
`CentralExt θ` has no annihilator component (`E(A, K^s)`). -/
@[expose] def IsAdmissibleCocycle {s : ℕ} (θ : twoCocycle K A (Fin s → K)) : Prop :=
  cocycleRadical K A (Fin s → K) θ ⊓ annihilator K A = ⊥ ∧
    ¬ HasAnnihilatorComponent K (CentralExt θ)

variable (K A)

/-- Equivalence relation of non-unital `K`-algebra isomorphism
`Nonempty (CentralExt θ ≃ₙₐ[K] CentralExt ϑ)` on admissible cocycles. -/
def centralExtIsoSetoid (s : ℕ) :
    Setoid {θ : twoCocycle K A (Fin s → K) // IsAdmissibleCocycle θ} where
  r θ ϑ := Nonempty (CentralExt θ.1 ≃ₙₐ[K] CentralExt ϑ.1)
  iseqv :=
    ⟨fun _ ↦ ⟨NonUnitalAlgEquiv.refl K _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- Isomorphism classes of `s`-dimensional annihilator extensions `E(A, K^s)` without
annihilator components. -/
abbrev NonAnnCompExtClass (s : ℕ) : Type _ := Quotient (centralExtIsoSetoid K A s)

variable {K A}

/-- Two admissible cocycles yield the same class in `NonAnnCompExtClass K A s` iff their
central extensions are isomorphic. -/
theorem nonAnnCompExtClass_mk_eq_iff {s : ℕ}
    {θ ϑ : {θ : twoCocycle K A (Fin s → K) // IsAdmissibleCocycle θ}} :
    (Quotient.mk (centralExtIsoSetoid K A s) θ : NonAnnCompExtClass K A s) = Quotient.mk _ ϑ ↔
      Nonempty (CentralExt θ.1 ≃ₙₐ[K] CentralExt ϑ.1) :=
  Quotient.eq (r := centralExtIsoSetoid K A s)

private noncomputable def chooseAdmissibleCocycle
    (hanti : NonAssocAlg.IsAnticommutativeMul A) {s : ℕ}
    (W : admissibleGrassmannian K A s hanti) : twoCocycle K A (Fin s → K) := Classical.choose W.2

private theorem chooseAdmissibleCocycle_span
    (hanti : NonAssocAlg.IsAnticommutativeMul A) {s : ℕ}
    (W : admissibleGrassmannian K A s hanti) :
    Submodule.span K (Set.range (fun i : Fin s ↦
      secondCohomologyMk K A K hanti (cocycleCoord (chooseAdmissibleCocycle hanti W) i))) =
      W.1.submodule := (Classical.choose_spec W.2).1.symm

private theorem chooseAdmissibleCocycle_rad
    (hanti : NonAssocAlg.IsAnticommutativeMul A) {s : ℕ}
    (W : admissibleGrassmannian K A s hanti) :
    cocycleRadical K A (Fin s → K) (chooseAdmissibleCocycle hanti W) ⊓ annihilator K A = ⊥ :=
  (Classical.choose_spec W.2).2

private noncomputable def admissibleGrassmannianToCocycle
    (hanti : NonAssocAlg.IsAnticommutativeMul A) {s : ℕ}
    (W : admissibleGrassmannian K A s hanti) :
    {θ : twoCocycle K A (Fin s → K) // IsAdmissibleCocycle θ} :=
  let θ := chooseAdmissibleCocycle hanti W
  have hrad := chooseAdmissibleCocycle_rad hanti W
  ⟨θ, hrad, by
    rw [hasAnnihilatorComponent_centralExt_iff hanti θ hrad, not_not,
      linearIndependent_iff_card_eq_finrank_span]
    change Fintype.card (Fin s) = Module.finrank K (Submodule.span K (Set.range (fun i : Fin s ↦
      secondCohomologyMk K A K hanti (cocycleCoord θ i))))
    rw [chooseAdmissibleCocycle_span hanti W, W.1.finrank_submodule, Fintype.card_fin]⟩

private noncomputable def cocycleToAdmissibleGrassmannian
    (hanti : NonAssocAlg.IsAnticommutativeMul A) {s : ℕ}
    (θ : {θ : twoCocycle K A (Fin s → K) // IsAdmissibleCocycle θ}) :
    admissibleGrassmannian K A s hanti :=
  have hli : LinearIndependent K
      (fun i : Fin s ↦ secondCohomologyMk K A K hanti (cocycleCoord θ.1 i)) := by
    by_contra hnot; exact θ.2.2 ((hasAnnihilatorComponent_centralExt_iff hanti θ.1 θ.2.1).mpr hnot)
  ⟨⟨Submodule.span K (Set.range (fun i : Fin s ↦
      secondCohomologyMk K A K hanti (cocycleCoord θ.1 i))),
    FiniteDimensional.span_of_finite K (Set.finite_range _),
    by rw [finrank_span_eq_card hli, Fintype.card_fin]⟩, ⟨θ.1, rfl, θ.2.1⟩⟩

variable (K A)

/-- **Theorem 2**: Canonical bijection between `Aut(A)`-orbits on
`admissibleGrassmannian K A s hanti` (`T_s(A)`) and isomorphism classes `NonAnnCompExtClass K A s`
of `s`-dimensional central extensions of `A` with `s`-dimensional annihilator and no annihilator
components. -/
noncomputable def skjelbredSundEquiv (s : ℕ) (hanti : NonAssocAlg.IsAnticommutativeMul A) :
    GrassmannianAutOrbit hanti s (admissibleGrassmannian K A s hanti) ≃
      NonAnnCompExtClass K A s where
  toFun := Quotient.lift (fun W ↦ Quotient.mk _ (admissibleGrassmannianToCocycle hanti W))
    (by
      rintro W₁ W₂ ⟨φ, hφ⟩; apply Quotient.sound
      let c₁ := admissibleGrassmannianToCocycle hanti W₁
      let c₂ := admissibleGrassmannianToCocycle hanti W₂
      have hspan :
          Submodule.span K (Set.range (fun i : Fin s ↦
            autActCohom hanti φ (secondCohomologyMk K A K hanti (cocycleCoord c₁.1 i)))) =
          Submodule.span K (Set.range (fun i : Fin s ↦
            secondCohomologyMk K A K hanti (cocycleCoord c₂.1 i))) := by
        have h1 : (autActGrassmann hanti s φ W₁.1).submodule =
            Submodule.span K (Set.range (fun i : Fin s ↦
              autActCohom hanti φ (secondCohomologyMk K A K hanti (cocycleCoord c₁.1 i)))) := by
          rw [autActGrassmann_submodule, ← chooseAdmissibleCocycle_span hanti W₁,
            Submodule.map_span, ← Set.range_comp]; rfl
        rw [← h1, hφ]; exact (chooseAdmissibleCocycle_span hanti W₂).symm
      exact ((centralExt_nonempty_equiv_iff hanti c₂.1 c₁.1 c₂.2.2 c₂.2.1 c₁.2.1).mpr
        ⟨φ, hspan⟩).elim fun e ↦ ⟨e.symm⟩)
  invFun := Quotient.lift (fun θ ↦ Quotient.mk _ (cocycleToAdmissibleGrassmannian hanti θ))
    (by
      intro θ ϑ hiso; apply Quotient.sound
      rcases (centralExt_nonempty_equiv_iff hanti θ.1 ϑ.1 θ.2.2 θ.2.1 ϑ.2.1).mp hiso with ⟨φ, hspan⟩
      refine ⟨φ.symm, Grassmannian.ext ?_⟩
      have hmap : (cocycleToAdmissibleGrassmannian hanti θ).1.submodule =
          (cocycleToAdmissibleGrassmannian hanti ϑ).1.submodule.map
            (autActCohom hanti φ).toLinearMap := by
        change Submodule.span K (Set.range _) =
          (Submodule.span K (Set.range _)).map (autActCohom hanti φ).toLinearMap
        rw [Submodule.map_span, ← Set.range_comp]; exact hspan.symm
      rw [autActGrassmann_submodule, hmap, ← Submodule.map_comp]; ext x
      simp only [Submodule.mem_map, LinearMap.comp_apply, LinearEquiv.coe_coe]
      refine ⟨?_, fun hx ↦ ⟨x, hx, autActCohom_symm_apply_apply hanti φ x⟩⟩
      rintro ⟨y, hy, rfl⟩; rwa [autActCohom_symm_apply_apply])
  left_inv q := Quotient.inductionOn q fun W ↦ Quotient.sound ⟨NonUnitalAlgEquiv.refl K A, by
    rw [autActGrassmann_refl, Equiv.refl_apply]
    exact Grassmannian.ext (chooseAdmissibleCocycle_span hanti W)⟩
  right_inv q := Quotient.inductionOn q fun θ ↦ Quotient.sound <| by
    let c := admissibleGrassmannianToCocycle hanti (cocycleToAdmissibleGrassmannian hanti θ)
    refine (centralExt_nonempty_equiv_iff hanti c.1 θ.1 c.2.2 c.2.1 θ.2.1).mpr
      ⟨NonUnitalAlgEquiv.refl K A, ?_⟩
    simp only [autActCohom_refl, LinearEquiv.refl_apply]
    exact (chooseAdmissibleCocycle_span hanti (cocycleToAdmissibleGrassmannian hanti θ)).symm

/-- Action of `skjelbredSundEquiv` on a Grassmannian subspace spanned by the coordinate classes of
an admissible cocycle `θ`. -/
theorem skjelbredSundEquiv_mk_eq {s : ℕ} (hanti : NonAssocAlg.IsAnticommutativeMul A)
    (W : admissibleGrassmannian K A s hanti)
    (θ : {θ : twoCocycle K A (Fin s → K) // IsAdmissibleCocycle θ})
    (hspan : W.1.submodule = Submodule.span K (Set.range (fun i : Fin s ↦
      secondCohomologyMk K A K hanti (cocycleCoord θ.1 i)))) :
    skjelbredSundEquiv K A s hanti (Quotient.mk _ W) = Quotient.mk _ θ := by
  have hW : (Quotient.mk _ W :
      GrassmannianAutOrbit hanti s (admissibleGrassmannian K A s hanti)) =
      Quotient.mk _ (cocycleToAdmissibleGrassmannian hanti θ) :=
    Quotient.sound ⟨NonUnitalAlgEquiv.refl K A, by
      rw [autActGrassmann_refl, Equiv.refl_apply]; exact Grassmannian.ext hspan⟩
  rw [hW]; exact (skjelbredSundEquiv K A s hanti).apply_symm_apply (Quotient.mk _ θ)

end TheoremTwo

/-! ### 6. Tortkara Cocycles and Theorem 3 -/

section TortkaraCocycles

variable {K A V : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [AddCommGroup V] [Module K V]

/-- Characterization of when a central extension `CentralExt θ` of a Tortkara algebra `A` is
again a Tortkara algebra. -/
theorem isTortkaraAlg_centralExt_iff [IsScalarTower K A A] [SMulCommClass K A A]
    (htort : NonAssocAlg.IsTortkaraAlg A) (θ : twoCocycle K A V) :
    NonAssocAlg.IsTortkaraAlg (CentralExt θ) ↔
      ∀ a b c : A, (θ : A →ₗ[K] A →ₗ[K] V) (a * b) (c * b) =
        (θ : A →ₗ[K] A →ₗ[K] V) (NonAssocAlg.algJacobian a b c) b := by
  rw [NonAssocAlg.isTortkaraAlg_iff, isAnticommutativeMul_centralExt]
  refine ⟨fun ⟨_, h⟩ a b c ↦ congrArg (fun u : CentralExt θ ↦ u.val.2)
      (h ⟨(a, 0)⟩ ⟨(b, 0)⟩ ⟨(c, 0)⟩),
    fun h ↦ ⟨htort.1, fun p q r ↦ ?_⟩⟩
  ext <;> [exact htort.2 p.val.1 q.val.1 r.val.1; exact h p.val.1 q.val.1 r.val.1]

/-- Any central extension of a non-Tortkara algebra is non-Tortkara. -/
theorem not_isTortkaraAlg_centralExt_of_not_isTortkaraAlg
    [IsScalarTower K A A] [SMulCommClass K A A]
    (hnot : ¬ NonAssocAlg.IsTortkaraAlg A) (θ : twoCocycle K A V) :
    ¬ NonAssocAlg.IsTortkaraAlg (CentralExt θ) := by
  intro htort; apply hnot; rw [NonAssocAlg.isTortkaraAlg_iff] at htort ⊢
  refine ⟨(isAnticommutativeMul_centralExt θ).mp htort.1, fun a b c ↦ ?_⟩
  exact congrArg (fun u : CentralExt θ ↦ u.val.1) (htort.2 ⟨(a, 0)⟩ ⟨(b, 0)⟩ ⟨(c, 0)⟩)

variable (K A V)
/-- The `K`-subspace `Z_T²(A, V)` of Tortkara `2`-cocycles in `twoCocycle K A V`. -/
def tortkaraTwoCocycle : Submodule K (twoCocycle K A V) where
  carrier := {θ | ∀ a b c : A, (θ : A →ₗ[K] A →ₗ[K] V) (a * b) (c * b) =
    (θ : A →ₗ[K] A →ₗ[K] V) (NonAssocAlg.algJacobian a b c) b}
  zero_mem' _ _ _ := rfl
  add_mem' h₁ h₂ a b c := by simp [h₁ a b c, h₂ a b c]
  smul_mem' r {θ} h a b c := by simp [h a b c]

variable {K A V}
@[simp, grind =]
theorem mem_tortkaraTwoCocycle_iff {θ : twoCocycle K A V} :
    θ ∈ tortkaraTwoCocycle K A V ↔ ∀ a b c : A, (θ : A →ₗ[K] A →ₗ[K] V) (a * b) (c * b) =
      (θ : A →ₗ[K] A →ₗ[K] V) (NonAssocAlg.algJacobian a b c) b := Iff.rfl

/-- For a Tortkara algebra `A`, every `2`-coboundary lies in `tortkaraTwoCocycle K A V`. -/
theorem twoCoboundary_le_tortkaraTwoCocycle [IsScalarTower K A A] [SMulCommClass K A A]
    (htort : NonAssocAlg.IsTortkaraAlg A) :
    twoCoboundary K A V htort.1 ≤ tortkaraTwoCocycle K A V := by
  rintro _ ⟨f, rfl⟩ a b c; simp only [coboundaryMap_apply, htort.2 a b c]

/-- `tortkaraTwoCocycle` is invariant under `autActCocycle φ`. -/
theorem autActCocycle_mem_tortkaraTwoCocycle_iff (φ : A ≃ₙₐ[K] A) (θ : twoCocycle K A V) :
    autActCocycle φ θ ∈ tortkaraTwoCocycle K A V ↔ θ ∈ tortkaraTwoCocycle K A V := by
  have hfwd : ∀ (ψ : A ≃ₙₐ[K] A) (ϑ : twoCocycle K A V),
      ϑ ∈ tortkaraTwoCocycle K A V → autActCocycle ψ ϑ ∈ tortkaraTwoCocycle K A V := by
    intro ψ ϑ hϑ a b c
    simp only [autActCocycle_apply, map_mul, NonAssocAlg.map_algJacobian ψ]; exact hϑ _ _ _
  exact ⟨fun h ↦ by simpa using hfwd φ.symm _ h, hfwd φ θ⟩

variable (K A)
/-- The Tortkara second cohomology subspace `H_T²(A, K) = Z_T²(A, K) / B²(A, K)` inside
`secondCohomology K A K hanti`. -/
def tortkaraSecondCohomology [IsScalarTower K A A] [SMulCommClass K A A]
    (hanti : NonAssocAlg.IsAnticommutativeMul A) : Submodule K (secondCohomology K A K hanti) :=
  (tortkaraTwoCocycle K A K).map (secondCohomologyMk K A K hanti)

variable {K A}
/-- For a Tortkara algebra `A`, a cohomology class `[θ]` belongs to `H_T²(A, K)` if and only if
`θ ∈ Z_T²(A, K)`. -/
theorem mem_tortkaraSecondCohomology_iff [IsScalarTower K A A] [SMulCommClass K A A]
    (htort : NonAssocAlg.IsTortkaraAlg A) (θ : twoCocycle K A K) :
    secondCohomologyMk K A K htort.1 θ ∈ tortkaraSecondCohomology K A htort.1 ↔
      θ ∈ tortkaraTwoCocycle K A K := by
  simp only [tortkaraSecondCohomology, Submodule.mem_map]
  refine ⟨?_, fun h ↦ ⟨θ, h, rfl⟩⟩
  rintro ⟨ϑ, hϑ, heq⟩
  rw [secondCohomologyMk_def, Submodule.mkQ_apply, Submodule.mkQ_apply,
    Submodule.Quotient.eq] at heq
  have hdiff : θ - ϑ ∈ tortkaraTwoCocycle K A K :=
    twoCoboundary_le_tortkaraTwoCocycle htort (by simpa [neg_sub] using Submodule.neg_mem _ heq)
  simpa only [sub_add_cancel] using (tortkaraTwoCocycle K A K).add_mem hdiff hϑ

/-- `H_T²(A, K)` is invariant under `autActCohom hanti φ`. -/
theorem autActCohom_mem_tortkaraSecondCohomology_iff [IsScalarTower K A A] [SMulCommClass K A A]
    (hanti : NonAssocAlg.IsAnticommutativeMul A) (φ : A ≃ₙₐ[K] A)
    (x : secondCohomology K A K hanti) :
    autActCohom hanti φ x ∈ tortkaraSecondCohomology K A hanti ↔
      x ∈ tortkaraSecondCohomology K A hanti := by
  have hfwd : ∀ (ψ : A ≃ₙₐ[K] A) (ϑ : twoCocycle K A K),
      secondCohomologyMk K A K hanti ϑ ∈ tortkaraSecondCohomology K A hanti →
        autActCohom hanti ψ (secondCohomologyMk K A K hanti ϑ) ∈
          tortkaraSecondCohomology K A hanti := by
    rintro ψ ϑ ⟨α, hα, heq⟩
    rw [← (heq : secondCohomologyMk K A K hanti α = secondCohomologyMk K A K hanti ϑ),
      autActCohom_mk]
    exact ⟨autActCocycle ψ α, (autActCocycle_mem_tortkaraTwoCocycle_iff ψ α).mpr hα, rfl⟩
  have hsurj : Function.Surjective (secondCohomologyMk K A K hanti) := by
    rw [secondCohomologyMk_def]; exact Submodule.mkQ_surjective _
  obtain ⟨θ, rfl⟩ := hsurj x
  refine ⟨fun h ↦ ?_, hfwd φ θ⟩
  have h' := hfwd φ.symm (autActCocycle φ θ) (by rwa [autActCohom_mk] at h)
  rwa [autActCohom_mk, autActCocycle_symm_apply_apply] at h'

variable (K A)
/-- The Tortkara admissible Grassmannian `R_s(A) = T_s(A) ∩ G_s(H_T²(A, K))`. -/
def tortkaraAdmissibleGrassmannian [IsScalarTower K A A] [SMulCommClass K A A]
    (s : ℕ) (hanti : NonAssocAlg.IsAnticommutativeMul A) :
    Set (Grassmannian K s (secondCohomology K A K hanti)) :=
  admissibleGrassmannian K A s hanti ∩ {W | W.submodule ≤ tortkaraSecondCohomology K A hanti}

/-- The non-Tortkara admissible Grassmannian `U_s(A) = T_s(A) \ R_s(A)`. -/
def nonTortkaraAdmissibleGrassmannian [IsScalarTower K A A] [SMulCommClass K A A]
    (s : ℕ) (hanti : NonAssocAlg.IsAnticommutativeMul A) :
    Set (Grassmannian K s (secondCohomology K A K hanti)) :=
  admissibleGrassmannian K A s hanti \ tortkaraAdmissibleGrassmannian K A s hanti

variable {K A}
/-- Membership characterization for `nonTortkaraAdmissibleGrassmannian`. -/
@[simp]
theorem mem_nonTortkaraAdmissibleGrassmannian_iff [IsScalarTower K A A] [SMulCommClass K A A]
    {s : ℕ} {hanti : NonAssocAlg.IsAnticommutativeMul A}
    {W : Grassmannian K s (secondCohomology K A K hanti)} :
    W ∈ nonTortkaraAdmissibleGrassmannian K A s hanti ↔
      W ∈ admissibleGrassmannian K A s hanti ∧
        ¬ (W.submodule ≤ tortkaraSecondCohomology K A hanti) := by
  simp only [nonTortkaraAdmissibleGrassmannian, tortkaraAdmissibleGrassmannian,
    Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, not_and]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩⟩

private theorem autActGrassmann_submodule_le_tortkara_iff
    [IsScalarTower K A A] [SMulCommClass K A A]
    (hanti : NonAssocAlg.IsAnticommutativeMul A) (s : ℕ) (φ : A ≃ₙₐ[K] A)
    (W : Grassmannian K s (secondCohomology K A K hanti)) :
    (autActGrassmann hanti s φ W).submodule ≤ tortkaraSecondCohomology K A hanti ↔
      W.submodule ≤ tortkaraSecondCohomology K A hanti := by
  rw [autActGrassmann_submodule, Submodule.map_le_iff_le_comap]
  exact ⟨fun h x hx ↦ (autActCohom_mem_tortkaraSecondCohomology_iff hanti φ x).mp (h hx),
    fun h x hx ↦ (autActCohom_mem_tortkaraSecondCohomology_iff hanti φ x).mpr (h hx)⟩

/-- Stability of `R_s(A)` under `Aut(A)`. -/
theorem autActGrassmann_mem_tortkaraAdmissibleGrassmannian_iff
    [IsScalarTower K A A] [SMulCommClass K A A]
    (hanti : NonAssocAlg.IsAnticommutativeMul A) (s : ℕ) (φ : A ≃ₙₐ[K] A)
    (W : Grassmannian K s (secondCohomology K A K hanti)) :
    autActGrassmann hanti s φ W ∈ tortkaraAdmissibleGrassmannian K A s hanti ↔
      W ∈ tortkaraAdmissibleGrassmannian K A s hanti := by
  simp only [tortkaraAdmissibleGrassmannian, Set.mem_inter_iff, Set.mem_ofPred_eq,
    autActGrassmann_mem_admissibleGrassmannian_iff, autActGrassmann_submodule_le_tortkara_iff]

/-- Stability of `U_s(A)` under `Aut(A)`. -/
theorem autActGrassmann_mem_nonTortkaraAdmissibleGrassmannian_iff
    [IsScalarTower K A A] [SMulCommClass K A A]
    (hanti : NonAssocAlg.IsAnticommutativeMul A) (s : ℕ) (φ : A ≃ₙₐ[K] A)
    (W : Grassmannian K s (secondCohomology K A K hanti)) :
    autActGrassmann hanti s φ W ∈ nonTortkaraAdmissibleGrassmannian K A s hanti ↔
      W ∈ nonTortkaraAdmissibleGrassmannian K A s hanti := by
  simp only [mem_nonTortkaraAdmissibleGrassmannian_iff,
    autActGrassmann_mem_admissibleGrassmannian_iff, autActGrassmann_submodule_le_tortkara_iff]

private theorem span_le_tortkaraSecondCohomology_iff [IsScalarTower K A A] [SMulCommClass K A A]
    (htort : NonAssocAlg.IsTortkaraAlg A) {s : ℕ} (θ : twoCocycle K A (Fin s → K)) :
    Submodule.span K (Set.range (fun i : Fin s ↦
      secondCohomologyMk K A K htort.1 (cocycleCoord θ i))) ≤
        tortkaraSecondCohomology K A htort.1 ↔ NonAssocAlg.IsTortkaraAlg (CentralExt θ) := by
  rw [Submodule.span_le, Set.range_subset_iff, isTortkaraAlg_centralExt_iff htort θ]
  simp only [SetLike.mem_coe, mem_tortkaraSecondCohomology_iff htort, mem_tortkaraTwoCocycle_iff,
    cocycleCoord_apply, funext_iff]
  exact ⟨fun h a b c i ↦ h i a b c, fun h i a b c ↦ h a b c i⟩

/-- Predicate on `NonAnnCompExtClass K A s` asserting the extension is Tortkara. -/
def IsTortkaraExtClass [IsScalarTower K A A] [SMulCommClass K A A] {s : ℕ} :
    NonAnnCompExtClass K A s → Prop :=
  Quotient.lift (fun θ ↦ NonAssocAlg.IsTortkaraAlg (CentralExt θ.1))
    (fun _ _ ⟨e⟩ ↦ propext (NonAssocAlg.isTortkaraAlg_iff_of_equiv e))

@[simp, grind =]
theorem isTortkaraExtClass_mk [IsScalarTower K A A] [SMulCommClass K A A] {s : ℕ}
    (θ : {θ : twoCocycle K A (Fin s → K) // IsAdmissibleCocycle θ}) :
    IsTortkaraExtClass (Quotient.mk _ θ) ↔ NonAssocAlg.IsTortkaraAlg (CentralExt θ.1) := Iff.rfl

variable (K A)
/-- Isomorphism classes of Tortkara central extensions in `E_T(A, K^s)`. -/
abbrev TortkaraNonAnnCompExtClass [IsScalarTower K A A] [SMulCommClass K A A]
    (s : ℕ) : Type _ := {c : NonAnnCompExtClass K A s // IsTortkaraExtClass c}
/-- Isomorphism classes of non-Tortkara central extensions in `E_{non-T}(A, K^s)`. -/
abbrev NonTortkaraNonAnnCompExtClass [IsScalarTower K A A] [SMulCommClass K A A]
    (s : ℕ) : Type _ := {c : NonAnnCompExtClass K A s // ¬ IsTortkaraExtClass c}
variable {K A}

private theorem skjelbredSundEquiv_mem_tortkara_iff [IsScalarTower K A A] [SMulCommClass K A A]
    (htort : NonAssocAlg.IsTortkaraAlg A) (s : ℕ) (W : admissibleGrassmannian K A s htort.1) :
    IsTortkaraExtClass (skjelbredSundEquiv K A s htort.1 (Quotient.mk _ W)) ↔
      W.1.submodule ≤ tortkaraSecondCohomology K A htort.1 := by
  change NonAssocAlg.IsTortkaraAlg (CentralExt (chooseAdmissibleCocycle htort.1 W)) ↔ _
  rw [← span_le_tortkaraSecondCohomology_iff htort, chooseAdmissibleCocycle_span htort.1 W]

private noncomputable def restrictOrbitEquiv [IsScalarTower K A A] [SMulCommClass K A A]
    (hanti : NonAssocAlg.IsAnticommutativeMul A) (s : ℕ)
    (S : Set (Grassmannian K s (secondCohomology K A K hanti)))
    (P : Grassmannian K s (secondCohomology K A K hanti) → Prop)
    (Q : NonAnnCompExtClass K A s → Prop)
    (hS : ∀ W, W ∈ S ↔ W ∈ admissibleGrassmannian K A s hanti ∧ P W)
    (hPQ : ∀ W : admissibleGrassmannian K A s hanti,
      Q (skjelbredSundEquiv K A s hanti (Quotient.mk _ W)) ↔ P W.1) :
    GrassmannianAutOrbit hanti s S ≃ {c : NonAnnCompExtClass K A s // Q c} :=
  let e := skjelbredSundEquiv K A s hanti
  { toFun := Quotient.lift (fun W ↦ ⟨e (Quotient.mk _ ⟨W.1, ((hS W.1).mp W.2).1⟩),
        (hPQ ⟨W.1, ((hS W.1).mp W.2).1⟩).mpr ((hS W.1).mp W.2).2⟩)
      (fun _ _ h ↦ Subtype.ext (congrArg e (Quotient.sound h)))
    invFun := fun c ↦
      have hPW : P (e.symm c.1).out.1 := by
        rw [← hPQ (e.symm c.1).out, Quotient.out_eq, e.apply_symm_apply]; exact c.2
      Quotient.mk _ ⟨(e.symm c.1).out.1, (hS _).mpr ⟨(e.symm c.1).out.2, hPW⟩⟩
    left_inv := fun q ↦ Quotient.inductionOn q fun W ↦ Quotient.sound <|
      have heq : (Quotient.mk (grassmannianOrbitSetoid hanti s (admissibleGrassmannian K A s hanti))
          (e.symm (e (Quotient.mk _ ⟨W.1, ((hS W.1).mp W.2).1⟩))).out) =
          Quotient.mk _ ⟨W.1, ((hS W.1).mp W.2).1⟩ :=
        (Quotient.out_eq _).trans (e.symm_apply_apply _)
      (Quotient.exact
        (s := grassmannianOrbitSetoid hanti s (admissibleGrassmannian K A s hanti)) heq :
        GrassmannianAutRel hanti s _ W.1)
    right_inv := fun c ↦
      Subtype.ext ((congrArg e (Quotient.out_eq _)).trans (e.apply_symm_apply c.1)) }

variable (K A)
/-- **Theorem 3 (1)**: `Aut(A)`-orbits on `R_s(A)` correspond to `E_T(A, K^s)`. -/
noncomputable def skjelbredSundTortkaraEquiv [IsScalarTower K A A] [SMulCommClass K A A]
    (s : ℕ) (htort : NonAssocAlg.IsTortkaraAlg A) :
    GrassmannianAutOrbit htort.1 s (tortkaraAdmissibleGrassmannian K A s htort.1) ≃
      TortkaraNonAnnCompExtClass K A s :=
  restrictOrbitEquiv htort.1 s (tortkaraAdmissibleGrassmannian K A s htort.1)
    (fun W ↦ W.submodule ≤ tortkaraSecondCohomology K A htort.1) IsTortkaraExtClass
    (fun _ ↦ Iff.rfl) (skjelbredSundEquiv_mem_tortkara_iff htort s)

/-- **Theorem 3 (2)**: `Aut(A)`-orbits on `U_s(A)` correspond to `E_{non-T}(A, K^s)`. -/
noncomputable def skjelbredSundNonTortkaraEquiv [IsScalarTower K A A] [SMulCommClass K A A]
    (s : ℕ) (htort : NonAssocAlg.IsTortkaraAlg A) :
    GrassmannianAutOrbit htort.1 s (nonTortkaraAdmissibleGrassmannian K A s htort.1) ≃
      NonTortkaraNonAnnCompExtClass K A s :=
  restrictOrbitEquiv htort.1 s (nonTortkaraAdmissibleGrassmannian K A s htort.1)
    (fun W ↦ ¬ (W.submodule ≤ tortkaraSecondCohomology K A htort.1))
    (fun c ↦ ¬ IsTortkaraExtClass c)
    (fun _ ↦ mem_nonTortkaraAdmissibleGrassmannian_iff)
    (fun W ↦ not_congr (skjelbredSundEquiv_mem_tortkara_iff htort s W))

variable {K A}
/-- Underlying `NonAnnCompExtClass` value of `skjelbredSundNonTortkaraEquiv` on an orbit class. -/
theorem skjelbredSundNonTortkaraEquiv_coe_mk [IsScalarTower K A A] [SMulCommClass K A A]
    {s : ℕ} (htort : NonAssocAlg.IsTortkaraAlg A)
    (W : nonTortkaraAdmissibleGrassmannian K A s htort.1) :
    (skjelbredSundNonTortkaraEquiv K A s htort (Quotient.mk _ W)).1 =
      skjelbredSundEquiv K A s htort.1
        (Quotient.mk _ ⟨W.1, (mem_nonTortkaraAdmissibleGrassmannian_iff.mp W.2).1⟩) := by
  dsimp [skjelbredSundNonTortkaraEquiv, restrictOrbitEquiv]
end TortkaraCocycles
end Papers.arxiv_2203_03416
