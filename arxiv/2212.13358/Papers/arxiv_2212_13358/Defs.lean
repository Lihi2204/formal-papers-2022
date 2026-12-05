module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Panasenko, "On radicals of Novikov
   algebras", arXiv:2212.13358 (v1), https://arxiv.org/abs/2212.13358, DOI:
   https://doi.org/10.1080/00927872.2023.2235420. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import PaperLib.Algebra.NonAssoc.Novikov
public import PaperLib.Algebra.NonAssociative.Alternative
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.SimpleRing.Basic

/-!
# Ideals, Quotients, and Radicals of Novikov Algebras

Two-sided algebra ideals (`AlgIdeal F A`), subalgebra and quotient Novikov structures, isomorphism
and correspondence theorems, and Definitions 1–7 of Panasenko (`arXiv:2212.13358v1`) under
standard Lean axioms:
1. **Two-sided ideals and quotients** (`AlgIdeal`): complete lattice, ideal product `I * J` matching
   `NonAssocAlgebra.mulSubmodule`, `LeftNovikovAlgebra` on `↥I` and `A ⧸ I`, simplicity bridge, and
   first/second/third isomorphism and correspondence theorems.
2. **Semiprime, prime, nuclear, and subdirectly irreducible algebras**: `isNovikovAlgebra_iff`,
   `subspaceT`, `subspaceP`, `IsSemiprimeAlgebra`, `IsPrimeAlgebra`, `IsAssociativeAlgebra`,
   `leftAnnihilator`, `heart`, `IsSubdirectlyIrreducible`, and `HasIdempotentHeart`.
3. **Radical classes and quasiregularity**: `InClassB`, `IsBIdeal`, `IsRadicalClass`,
   `IsHereditaryRadical`, `InAndrunakievichClass`, `andrunakievichRadical`, `baerRadical`,
   `solvableRadical`, left/right/two-sided quasiregularity, `leftPower`, and `IsLeftNilpotent`.

## Main declarations

- `AlgIdeal`, `isNovikovAlgebra_iff`, `subspaceT`, `subspaceP`, `IsSemiprimeAlgebra`,
  `IsPrimeAlgebra`, `IsAssociativeAlgebra`, `leftAnnihilator`, `heart`,
  `IsSubdirectlyIrreducible`, `HasIdempotentHeart`, `InClassB`, `IsBIdeal`.
- `radicalIdeal`, `IsRadicalClass`, `IsHereditaryRadical`, `InAndrunakievichClass`,
  `andrunakievichRadical`, `baerRadical`, `solvableRadical`, `IsLeftQuasiregularElem`,
  `IsRightQuasiregularElem`, `IsQuasiregularElem`, `IsLeftQuasiregularAlgebra`,
  `IsRightQuasiregularAlgebra`, `IsQuasiregularAlgebra`, `leftPower`, `IsLeftNilpotent`.

## Source correspondence

- `main.tex` (`arXiv:2212.13358v1`): lines 58–99, 129–152, 240, 272.

## Formalization Notes

None.
-/

public section


open scoped NonUnitalAlgEquiv
namespace Papers.arxiv_2212_13358

open NonAssocAlgebra NonAssocRing

universe u v

/-! ### 1. Two-sided algebra ideals, subalgebras, and quotients -/

/-- Underlying `F`-linear map of a non-unital `F`-algebra homomorphism `f : A →ₙₐ[F] B`. -/
def nonUnitalAlgHomToLinearMap {F A B : Type*} [Semiring F] [NonUnitalNonAssocSemiring A]
    [Module F A] [NonUnitalNonAssocSemiring B] [Module F B] (f : A →ₙₐ[F] B) : A →ₗ[F] B where
  toFun := f; map_add' := map_add f; map_smul' := map_smul f

@[simp] theorem nonUnitalAlgHomToLinearMap_apply {F A B : Type*} [Semiring F]
    [NonUnitalNonAssocSemiring A] [Module F A] [NonUnitalNonAssocSemiring B] [Module F B]
    (f : A →ₙₐ[F] B) (x : A) : nonUnitalAlgHomToLinearMap f x = f x := by rfl

/-- A two-sided ideal of a non-unital non-associative `F`-algebra `A` is an `F`-submodule closed
under left and right multiplication by arbitrary elements of `A`. -/
@[ext]
structure AlgIdeal (F A : Type*) [Semiring F] [NonUnitalNonAssocSemiring A] [Module F A]
    extends Submodule F A where
  /-- Left absorption: `a * x ∈ carrier` whenever `x ∈ carrier`. -/
  mul_mem_left' : ∀ (a : A) {x : A}, x ∈ carrier → a * x ∈ carrier
  /-- Right absorption: `x * a ∈ carrier` whenever `x ∈ carrier`. -/
  mul_mem_right' : ∀ {x : A} (a : A), x ∈ carrier → x * a ∈ carrier

namespace AlgIdeal

section Basic
variable {F A : Type*} [Semiring F] [NonUnitalNonAssocSemiring A] [Module F A]

theorem toSubmodule_injective :
    Function.Injective (AlgIdeal.toSubmodule : AlgIdeal F A → Submodule F A) := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h; congr

@[simp] theorem toSubmodule_inj {I J : AlgIdeal F A} :
    I.toSubmodule = J.toSubmodule ↔ I = J := toSubmodule_injective.eq_iff

instance instSetLike : SetLike (AlgIdeal F A) A where
  coe I := I.carrier
  coe_injective _ _ h := toSubmodule_injective (SetLike.coe_injective h)
instance instPartialOrder : PartialOrder (AlgIdeal F A) := .ofSetLike (AlgIdeal F A)
instance instAddSubmonoidClass : AddSubmonoidClass (AlgIdeal F A) A where
  add_mem {I} := I.add_mem'; zero_mem {I} := I.zero_mem'
instance instSMulMemClass : SMulMemClass (AlgIdeal F A) F A where smul_mem {I} := I.smul_mem'
instance instMulMemClass : MulMemClass (AlgIdeal F A) A where
  mul_mem {I} _ _ hx _ := I.mul_mem_right' _ hx

theorem mem_carrier {I : AlgIdeal F A} {x : A} : x ∈ I.carrier ↔ x ∈ I := Iff.rfl
@[simp] theorem mem_mk {S : Submodule F A} {hL hR} {x : A} :
    x ∈ (⟨S, hL, hR⟩ : AlgIdeal F A) ↔ x ∈ S := Iff.rfl
@[simp] theorem toSubmodule_mk (S : Submodule F A) (hL hR) :
    (⟨S, hL, hR⟩ : AlgIdeal F A).toSubmodule = S := by rfl
@[simp] theorem mem_toSubmodule {I : AlgIdeal F A} {x : A} : x ∈ I.toSubmodule ↔ x ∈ I := Iff.rfl
@[simp] theorem coe_toSubmodule (I : AlgIdeal F A) :
    (I.toSubmodule : Set A) = (I : Set A) := by rfl
@[simp] theorem toSubmodule_le_toSubmodule {I J : AlgIdeal F A} :
    I.toSubmodule ≤ J.toSubmodule ↔ I ≤ J := Iff.rfl

theorem mul_mem_left (I : AlgIdeal F A) (a : A) {x : A} (hx : x ∈ I) : a * x ∈ I :=
  I.mul_mem_left' a hx
theorem mul_mem_right (I : AlgIdeal F A) {x : A} (a : A) (hx : x ∈ I) : x * a ∈ I :=
  I.mul_mem_right' a hx
theorem isTwoSidedIdealSubmodule_toSubmodule (I : AlgIdeal F A) :
    IsTwoSidedIdealSubmodule F I.toSubmodule :=
  ⟨fun a _ hx ↦ I.mul_mem_left a hx, fun _ hx a ↦ I.mul_mem_right a hx⟩

/-- Construct an `AlgIdeal F A` from an `F`-submodule satisfying `IsTwoSidedIdealSubmodule`. -/
def mkOfIsTwoSided (S : Submodule F A) (h : IsTwoSidedIdealSubmodule F S) : AlgIdeal F A where
  toSubmodule := S; mul_mem_left' a {_} hx := h.1 a _ hx; mul_mem_right' {_} a hx := h.2 _ hx a

@[simp] theorem toSubmodule_mkOfIsTwoSided (S : Submodule F A) (h : IsTwoSidedIdealSubmodule F S) :
    (mkOfIsTwoSided S h).toSubmodule = S := by rfl
@[simp] theorem mem_mkOfIsTwoSided {S : Submodule F A} {h : IsTwoSidedIdealSubmodule F S} {x : A} :
    x ∈ mkOfIsTwoSided S h ↔ x ∈ S := Iff.rfl

/-- Order embedding of two-sided ideals into `F`-submodules. -/
def toSubmoduleOrderEmbedding : AlgIdeal F A ↪o Submodule F A where
  toFun := AlgIdeal.toSubmodule; inj' := toSubmodule_injective; map_rel_iff' := Iff.rfl
@[simp] theorem toSubmoduleOrderEmbedding_apply (I : AlgIdeal F A) :
    toSubmoduleOrderEmbedding I = I.toSubmodule := by rfl

instance instBot : Bot (AlgIdeal F A) := ⟨mkOfIsTwoSided ⊥ (isTwoSidedIdealSubmodule_bot F)⟩
instance instTop : Top (AlgIdeal F A) := ⟨mkOfIsTwoSided ⊤ (isTwoSidedIdealSubmodule_top F)⟩
instance instInf : Min (AlgIdeal F A) where
  min I J :=
    { toSubmodule := I.toSubmodule ⊓ J.toSubmodule
      mul_mem_left' := fun a {_} hx ↦ ⟨I.mul_mem_left a hx.1, J.mul_mem_left a hx.2⟩
      mul_mem_right' := fun {_} a hx ↦ ⟨I.mul_mem_right a hx.1, J.mul_mem_right a hx.2⟩ }
instance instSup : Max (AlgIdeal F A) where
  max I J :=
    { toSubmodule := I.toSubmodule ⊔ J.toSubmodule
      mul_mem_left' := fun a {_} hx ↦ by
        rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
        rw [mul_add]; exact Submodule.add_mem_sup (I.mul_mem_left a hu) (J.mul_mem_left a hv)
      mul_mem_right' := fun {_} a hx ↦ by
        rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
        rw [add_mul]; exact Submodule.add_mem_sup (I.mul_mem_right a hu) (J.mul_mem_right a hv) }
instance instInfSet : InfSet (AlgIdeal F A) where
  sInf S :=
    { toSubmodule := sInf (AlgIdeal.toSubmodule '' S)
      mul_mem_left' := fun a {x} hx ↦ by
        have hx' : x ∈ sInf (AlgIdeal.toSubmodule '' S) := hx; rw [Submodule.mem_sInf] at hx'
        change a * x ∈ sInf (AlgIdeal.toSubmodule '' S); rw [Submodule.mem_sInf]
        rintro _ ⟨I, hI, rfl⟩; exact I.mul_mem_left a (hx' I.toSubmodule ⟨I, hI, rfl⟩)
      mul_mem_right' := fun {x} a hx ↦ by
        have hx' : x ∈ sInf (AlgIdeal.toSubmodule '' S) := hx; rw [Submodule.mem_sInf] at hx'
        change x * a ∈ sInf (AlgIdeal.toSubmodule '' S); rw [Submodule.mem_sInf]
        rintro _ ⟨I, hI, rfl⟩; exact I.mul_mem_right a (hx' I.toSubmodule ⟨I, hI, rfl⟩) }
instance instSupSet : SupSet (AlgIdeal F A) where
  sSup S :=
    { toSubmodule := sSup (AlgIdeal.toSubmodule '' S)
      mul_mem_left' := fun a {x} hx ↦ by
        let U : Submodule F A := sSup (AlgIdeal.toSubmodule '' S)
        let P : AddSubmonoid A :=
          { carrier := {y : A | a * y ∈ U}
            add_mem' := fun {u v} hu hv ↦ by
              change a * (u + v) ∈ U; rw [mul_add]; exact U.add_mem hu hv
            zero_mem' := by change a * 0 ∈ U; rw [mul_zero]; exact U.zero_mem }
        have hle : U.toAddSubmonoid ≤ P := by
          rw [Submodule.toAddSubmonoid_sSup]
          refine sSup_le ?_; rintro _ ⟨_, ⟨I, hI, rfl⟩, rfl⟩ y hy
          exact Submodule.mem_sSup_of_mem (Set.mem_image_of_mem _ hI) (I.mul_mem_left a hy)
        exact hle hx
      mul_mem_right' := fun {x} a hx ↦ by
        let U : Submodule F A := sSup (AlgIdeal.toSubmodule '' S)
        let P : AddSubmonoid A :=
          { carrier := {y : A | y * a ∈ U}
            add_mem' := fun {u v} hu hv ↦ by
              change (u + v) * a ∈ U; rw [add_mul]; exact U.add_mem hu hv
            zero_mem' := by change 0 * a ∈ U; rw [zero_mul]; exact U.zero_mem }
        have hle : U.toAddSubmonoid ≤ P := by
          rw [Submodule.toAddSubmonoid_sSup]
          refine sSup_le ?_; rintro _ ⟨_, ⟨I, hI, rfl⟩, rfl⟩ y hy
          exact Submodule.mem_sSup_of_mem (Set.mem_image_of_mem _ hI) (I.mul_mem_right a hy)
        exact hle hx }

@[simp] theorem toSubmodule_bot : (⊥ : AlgIdeal F A).toSubmodule = ⊥ := by rfl
@[simp] theorem toSubmodule_top : (⊤ : AlgIdeal F A).toSubmodule = ⊤ := by rfl
@[simp] theorem toSubmodule_inf (I J : AlgIdeal F A) :
    (I ⊓ J).toSubmodule = I.toSubmodule ⊓ J.toSubmodule := by rfl
@[simp] theorem toSubmodule_sup (I J : AlgIdeal F A) :
    (I ⊔ J).toSubmodule = I.toSubmodule ⊔ J.toSubmodule := by rfl
@[simp] theorem toSubmodule_sInf (S : Set (AlgIdeal F A)) :
    (sInf S).toSubmodule = ⨅ I ∈ S, I.toSubmodule := by
  change sInf (AlgIdeal.toSubmodule '' S) = ⨅ I ∈ S, I.toSubmodule; rw [sInf_image]
@[simp] theorem toSubmodule_sSup (S : Set (AlgIdeal F A)) :
    (sSup S).toSubmodule = ⨆ I ∈ S, I.toSubmodule := by
  change sSup (AlgIdeal.toSubmodule '' S) = ⨆ I ∈ S, I.toSubmodule; rw [sSup_image]

instance instCompleteLattice : CompleteLattice (AlgIdeal F A) where
  sup := (· ⊔ ·)
  le_sup_left _ _ := toSubmodule_le_toSubmodule.mp le_sup_left
  le_sup_right _ _ := toSubmodule_le_toSubmodule.mp le_sup_right
  sup_le _ _ _ hIK hJK := toSubmodule_le_toSubmodule.mp (sup_le hIK hJK)
  inf := (· ⊓ ·)
  inf_le_left _ _ := toSubmodule_le_toSubmodule.mp inf_le_left
  inf_le_right _ _ := toSubmodule_le_toSubmodule.mp inf_le_right
  le_inf _ _ _ hIJ hIK := toSubmodule_le_toSubmodule.mp (le_inf hIJ hIK)
  sSup := sSup
  isLUB_sSup S :=
    ⟨fun _ hI ↦ by rw [← toSubmodule_le_toSubmodule, toSubmodule_sSup]; exact le_biSup _ hI,
     fun _ hK ↦ by
       rw [← toSubmodule_le_toSubmodule, toSubmodule_sSup]; exact iSup₂_le fun _ hI ↦ hK hI⟩
  sInf := sInf
  isGLB_sInf S :=
    ⟨fun _ hI ↦ by rw [← toSubmodule_le_toSubmodule, toSubmodule_sInf]; exact biInf_le _ hI,
     fun _ hK ↦ by
       rw [← toSubmodule_le_toSubmodule, toSubmodule_sInf]; exact le_iInf₂ fun _ hI ↦ hK hI⟩
  top := ⊤
  le_top _ := by rw [← toSubmodule_le_toSubmodule, toSubmodule_top]; exact le_top
  bot := ⊥
  bot_le _ := by rw [← toSubmodule_le_toSubmodule, toSubmodule_bot]; exact bot_le

@[simp] theorem mem_bot {x : A} : x ∈ (⊥ : AlgIdeal F A) ↔ x = 0 := Submodule.mem_bot F
@[simp] theorem mem_top (x : A) : x ∈ (⊤ : AlgIdeal F A) := trivial
@[simp] theorem mem_inf {I J : AlgIdeal F A} {x : A} : x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J := Iff.rfl
theorem mem_sup {I J : AlgIdeal F A} {x : A} :
    x ∈ I ⊔ J ↔ ∃ u ∈ I, ∃ v ∈ J, u + v = x := Submodule.mem_sup
@[simp] theorem mem_sInf {S : Set (AlgIdeal F A)} {x : A} :
    x ∈ sInf S ↔ ∀ I ∈ S, x ∈ I := by
  rw [← mem_toSubmodule]; change x ∈ sInf (AlgIdeal.toSubmodule '' S) ↔ ∀ I ∈ S, x ∈ I
  rw [Submodule.mem_sInf]
  exact ⟨fun h I hI ↦ h I.toSubmodule ⟨I, hI, rfl⟩, fun h _ ⟨I, hI, hp⟩ ↦ hp ▸ h I hI⟩
@[simp] theorem toSubmodule_iInf {ι : Sort*} (f : ι → AlgIdeal F A) :
    (⨅ i, f i).toSubmodule = ⨅ i, (f i).toSubmodule := by rw [iInf, toSubmodule_sInf, iInf_range]
@[simp] theorem toSubmodule_iSup {ι : Sort*} (f : ι → AlgIdeal F A) :
    (⨆ i, f i).toSubmodule = ⨆ i, (f i).toSubmodule := by rw [iSup, toSubmodule_sSup, iSup_range]
@[simp] theorem mem_iInf {ι : Sort*} {f : ι → AlgIdeal F A} {x : A} :
    x ∈ ⨅ i, f i ↔ ∀ i, x ∈ f i := by
  rw [← mem_toSubmodule, toSubmodule_iInf, Submodule.mem_iInf]; rfl

theorem eq_bot_iff (I : AlgIdeal F A) : I = ⊥ ↔ ∀ x ∈ I, x = 0 := by
  rw [← toSubmodule_inj, toSubmodule_bot, Submodule.eq_bot_iff]; rfl
theorem ne_bot_iff (I : AlgIdeal F A) : I ≠ ⊥ ↔ ∃ x ∈ I, x ≠ 0 := by
  rw [ne_eq, eq_bot_iff]; push Not; rfl
theorem eq_top_iff' (I : AlgIdeal F A) : I = ⊤ ↔ ∀ x : A, x ∈ I :=
  SetLike.ext_iff.trans (by simp)

instance instSubsingletonOfSubsingleton [Subsingleton A] : Subsingleton (AlgIdeal F A) :=
  ⟨fun _ _ ↦ SetLike.ext fun x ↦ by rw [Subsingleton.elim x 0]; simp [zero_mem]⟩
instance instNontrivial [Nontrivial A] : Nontrivial (AlgIdeal F A) :=
  ⟨⟨⊥, ⊤, fun h ↦ by
    obtain ⟨x, hx⟩ := exists_ne (0 : A); exact hx (mem_bot.mp (h.symm ▸ mem_top x))⟩⟩

variable (F) in
/-- The two-sided ideal generated by a subset `s : Set A`. -/
def span (s : Set A) : AlgIdeal F A := sInf {I : AlgIdeal F A | s ⊆ I}
theorem span_def (s : Set A) : span F s = sInf {I : AlgIdeal F A | s ⊆ I} := by rfl
theorem subset_span {s : Set A} : s ⊆ (span F s : Set A) :=
  fun _ hx ↦ mem_sInf.mpr fun _ hI ↦ hI hx
@[simp] theorem span_le {s : Set A} {I : AlgIdeal F A} : span F s ≤ I ↔ s ⊆ (I : Set A) :=
  ⟨fun h ↦ subset_span.trans h, fun h ↦ by rw [span_def]; exact sInf_le h⟩
@[gcongr, mono] theorem span_mono {s t : Set A} (h : s ⊆ t) : span F s ≤ span F t :=
  span_le.mpr (h.trans subset_span)
@[simp] theorem span_coe (I : AlgIdeal F A) : span F (I : Set A) = I :=
  le_antisymm (span_le.mpr Set.Subset.rfl) subset_span
@[simp] theorem span_empty : span F (∅ : Set A) = ⊥ :=
  le_antisymm (span_le.mpr (Set.empty_subset _)) bot_le

/-- Ideal product `I * J`, defined as the two-sided ideal generated by `{x * y | x ∈ I, y ∈ J}`. -/
instance instMulAlgIdeal : Mul (AlgIdeal F A) where
  mul I J := span F {z : A | ∃ x ∈ I, ∃ y ∈ J, z = x * y}
theorem mul_def (I J : AlgIdeal F A) :
    I * J = span F {z : A | ∃ x ∈ I, ∃ y ∈ J, z = x * y} := by rfl
theorem mul_mem_mul {I J : AlgIdeal F A} {x y : A} (hx : x ∈ I) (hy : y ∈ J) :
    x * y ∈ I * J := by rw [mul_def]; exact subset_span ⟨x, hx, y, hy, rfl⟩
@[simp] theorem mul_le {I J K : AlgIdeal F A} :
    I * J ≤ K ↔ ∀ x ∈ I, ∀ y ∈ J, x * y ∈ K := by
  rw [mul_def, span_le]
  exact ⟨fun h x hx y hy ↦ h ⟨x, hx, y, hy, rfl⟩,
    fun h _ ⟨x, hx, y, hy, hz⟩ ↦ hz ▸ h x hx y hy⟩
theorem mul_le_left {I J : AlgIdeal F A} : I * J ≤ I :=
  mul_le.mpr fun _ hx y _ ↦ I.mul_mem_right y hx
theorem mul_le_right {I J : AlgIdeal F A} : I * J ≤ J :=
  mul_le.mpr fun x _ _ hy ↦ J.mul_mem_left x hy
theorem mul_le_inf {I J : AlgIdeal F A} : I * J ≤ I ⊓ J := le_inf mul_le_left mul_le_right
@[gcongr, mono] theorem mul_mono {I₁ I₂ J₁ J₂ : AlgIdeal F A} (hI : I₁ ≤ I₂) (hJ : J₁ ≤ J₂) :
    I₁ * J₁ ≤ I₂ * J₂ := mul_le.mpr fun _ hx _ hy ↦ mul_mem_mul (hI hx) (hJ hy)
@[simp] theorem mul_eq_bot_iff {I J : AlgIdeal F A} :
    I * J = ⊥ ↔ ∀ x ∈ I, ∀ y ∈ J, x * y = 0 := by
  rw [← le_bot_iff, mul_le]; simp only [mem_bot]
@[simp] theorem bot_mul (I : AlgIdeal F A) : ⊥ * I = ⊥ :=
  mul_eq_bot_iff.mpr fun _ hx _ _ ↦ by rw [mem_bot.mp hx, zero_mul]
@[simp] theorem mul_bot (I : AlgIdeal F A) : I * ⊥ = ⊥ :=
  mul_eq_bot_iff.mpr fun _ _ _ hy ↦ by rw [mem_bot.mp hy, mul_zero]

end Basic

section Ring
variable {F A : Type*} [Ring F] [NonUnitalNonAssocRing A] [Module F A]

instance instAddSubgroupClass : AddSubgroupClass (AlgIdeal F A) A where
  neg_mem {I} {x} hx := I.toSubmodule.neg_mem (hx : x ∈ I.toSubmodule)

/-- Forget the `F`-module action to view `I : AlgIdeal F A` as a `TwoSidedIdeal A`. -/
def toTwoSidedIdeal (I : AlgIdeal F A) : TwoSidedIdeal A :=
  TwoSidedIdeal.mk' (I : Set A) I.zero_mem (fun hx hy ↦ add_mem hx hy)
    (fun hx ↦ neg_mem hx) (fun hy ↦ I.mul_mem_left _ hy) (fun hx ↦ I.mul_mem_right _ hx)
@[simp] theorem mem_toTwoSidedIdeal {I : AlgIdeal F A} {x : A} :
    x ∈ I.toTwoSidedIdeal ↔ x ∈ I := by
  unfold toTwoSidedIdeal; exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x
@[simp] theorem coe_toTwoSidedIdeal (I : AlgIdeal F A) :
    (I.toTwoSidedIdeal : Set A) = (I : Set A) := Set.ext fun _ ↦ mem_toTwoSidedIdeal
theorem toTwoSidedIdeal_injective :
    Function.Injective (toTwoSidedIdeal : AlgIdeal F A → TwoSidedIdeal A) :=
  fun _ _ h ↦ SetLike.coe_injective (by simpa using congrArg SetLike.coe h)

end Ring

section SimpleBridge
variable {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]

theorem isSimple_iff_algIdeal :
    IsSimple F A ↔ IsNonZeroMul A ∧ ∀ I : AlgIdeal F A, I = ⊥ ∨ I = ⊤ := by
  rw [isSimple_iff]
  refine and_congr_right fun _ ↦ ⟨fun h I ↦ ?_, fun h S hS ↦ ?_⟩
  · rcases h I.toSubmodule I.isTwoSidedIdealSubmodule_toSubmodule with h0 | h1
    · exact Or.inl (toSubmodule_injective h0)
    · exact Or.inr (toSubmodule_injective h1)
  · rcases h (mkOfIsTwoSided S hS) with h0 | h1
    · exact Or.inl (congrArg AlgIdeal.toSubmodule h0)
    · exact Or.inr (congrArg AlgIdeal.toSubmodule h1)

/-- Over a field `F`, simplicity as an `F`-algebra (`NonAssocAlgebra.IsSimple F A`) is equivalent
to ring-theoretic simplicity (`IsSimpleRing A`) paired with nonzero multiplication. -/
theorem isSimple_iff_isSimpleRing_and_nonZeroMul [IsScalarTower F A A] [SMulCommClass F A A] :
    IsSimple F A ↔ IsSimpleRing A ∧ IsNonZeroMul A := by
  rw [isSimple_iff_algIdeal]
  constructor
  · rintro ⟨⟨x₀, y₀, hxy₀⟩, hsimp⟩
    have hnt : Nontrivial A := ⟨⟨x₀ * y₀, 0, hxy₀⟩⟩
    refine ⟨IsSimpleRing.of_eq_bot_or_eq_top fun J ↦ ?_, ⟨x₀, y₀, hxy₀⟩⟩
    let L : AlgIdeal F A :=
      { carrier := {x : A | x ∈ J ∧ ∀ c : F, c • x ∈ J}
        add_mem' := fun {u v} hu hv ↦
          ⟨J.add_mem hu.1 hv.1, fun c ↦ by rw [smul_add]; exact J.add_mem (hu.2 c) (hv.2 c)⟩
        zero_mem' := ⟨J.zero_mem, fun c ↦ by rw [smul_zero]; exact J.zero_mem⟩
        smul_mem' := fun r {x} hx ↦ ⟨hx.2 r, fun c ↦ by rw [smul_smul]; exact hx.2 (c * r)⟩
        mul_mem_left' := fun a {x} hx ↦
          ⟨J.mul_mem_left a x hx.1,
            fun c ↦ by rw [← smul_mul_assoc]; exact J.mul_mem_left (c • a) x hx.1⟩
        mul_mem_right' := fun {x} a hx ↦
          ⟨J.mul_mem_right x a hx.1,
            fun c ↦ by rw [← mul_smul_comm]; exact J.mul_mem_right x (c • a) hx.1⟩ }
    rcases hsimp L with hLbot | hLtop
    · left
      let ann : AlgIdeal F A :=
        { toSubmodule := annihilator F A
          mul_mem_left' := fun a {x} hx y ↦ by
            have hxa := (mem_annihilator_iff.mp hx) a
            rw [hxa.2, zero_mul, mul_zero]; exact ⟨rfl, rfl⟩
          mul_mem_right' := fun {x} a hx y ↦ by
            have hxa := (mem_annihilator_iff.mp hx) a
            rw [hxa.1, zero_mul, mul_zero]; exact ⟨rfl, rfl⟩ }
      have hann_bot : ann = ⊥ := (hsimp ann).resolve_right fun htop ↦
        hxy₀ (((mem_annihilator_iff.mp ((eq_top_iff' ann).mp htop x₀)) y₀).1)
      ext j; simp only [TwoSidedIdeal.mem_bot]
      refine ⟨fun hj ↦ ?_, fun hj ↦ hj ▸ J.zero_mem⟩
      have hj_ann : j ∈ ann := by
        change j ∈ annihilator F A; rw [mem_annihilator_iff]; intro a
        have hja : j * a ∈ L := ⟨J.mul_mem_right j a hj,
          fun c ↦ by rw [← mul_smul_comm]; exact J.mul_mem_right j (c • a) hj⟩
        have haj : a * j ∈ L := ⟨J.mul_mem_left a j hj,
          fun c ↦ by rw [← smul_mul_assoc]; exact J.mul_mem_left (c • a) j hj⟩
        rw [hLbot] at hja haj; exact ⟨mem_bot.mp hja, mem_bot.mp haj⟩
      rw [hann_bot] at hj_ann; exact mem_bot.mp hj_ann
    · right; ext x; simp only [TwoSidedIdeal.mem_top, iff_true]
      exact ((eq_top_iff' L).mp hLtop x).1
  · rintro ⟨_, hmul⟩; refine ⟨hmul, fun I ↦ ?_⟩
    rcases eq_bot_or_eq_top I.toTwoSidedIdeal with h0 | h1
    · left; refine SetLike.ext fun x ↦ ?_
      rw [← mem_toTwoSidedIdeal, h0, TwoSidedIdeal.mem_bot, mem_bot]
    · right; refine SetLike.ext fun x ↦ ?_; rw [← mem_toTwoSidedIdeal, h1]; simp

end SimpleBridge

section SubalgebraCarrier
variable {F A : Type*} [CommSemiring F] [NonUnitalNonAssocSemiring A] [Module F A]

/-- Every two-sided algebra ideal is a non-unital `F`-subalgebra. -/
def toNonUnitalSubalgebra (I : AlgIdeal F A) : NonUnitalSubalgebra F A where
  toSubmodule := I.toSubmodule; mul_mem' {_ _} hx _ := I.mul_mem_right _ hx

@[simp] theorem mem_toNonUnitalSubalgebra {I : AlgIdeal F A} {x : A} :
    x ∈ I.toNonUnitalSubalgebra ↔ x ∈ I := Iff.rfl
@[simp] theorem toSubmodule_toNonUnitalSubalgebra (I : AlgIdeal F A) :
    I.toNonUnitalSubalgebra.toSubmodule = I.toSubmodule := by rfl

instance instMulElem (I : AlgIdeal F A) : Mul ↥I where
  mul x y := ⟨x.1 * y.1, I.mul_mem_right y.1 x.2⟩

@[simp, norm_cast] theorem coe_mul (I : AlgIdeal F A) (x y : ↥I) :
    ((x * y : ↥I) : A) = (x : A) * (y : A) := by rfl

instance instNonUnitalNonAssocSemiringElem (I : AlgIdeal F A) : NonUnitalNonAssocSemiring ↥I :=
  Subtype.coe_injective.nonUnitalNonAssocSemiring Subtype.val rfl (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instIsScalarTowerElem [IsScalarTower F A A] (I : AlgIdeal F A) :
    IsScalarTower F ↥I ↥I where
  smul_assoc r x y := Subtype.ext <| smul_mul_assoc r (x : A) (y : A)
instance instSMulCommClassElem [SMulCommClass F A A] (I : AlgIdeal F A) :
    SMulCommClass F ↥I ↥I where
  smul_comm r x y := Subtype.ext <| (mul_smul_comm r (x : A) (y : A)).symm

/-- Canonical injective non-unital `F`-algebra homomorphism `↥I →ₙₐ[F] A`. -/
def subtypeHom (I : AlgIdeal F A) : ↥I →ₙₐ[F] A where
  toFun := Subtype.val; map_smul' _ _ := rfl; map_zero' := rfl
  map_add' _ _ := rfl; map_mul' _ _ := rfl

@[simp] theorem subtypeHom_apply (I : AlgIdeal F A) (x : ↥I) : I.subtypeHom x = (x : A) := by rfl
theorem subtypeHom_injective (I : AlgIdeal F A) : Function.Injective I.subtypeHom :=
  Subtype.coe_injective

end SubalgebraCarrier

section SubalgebraRingAndNovikov
variable {F A : Type*} [CommRing F]

instance instNonUnitalNonAssocRingElem [NonUnitalNonAssocRing A] [Module F A]
    (I : AlgIdeal F A) : NonUnitalNonAssocRing ↥I :=
  Subtype.coe_injective.nonUnitalNonAssocRing Subtype.val rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp, norm_cast] theorem coe_associator [NonUnitalNonAssocRing A] [Module F A]
    (I : AlgIdeal F A) (x y z : ↥I) :
    ((associator x y z : ↥I) : A) = associator (x : A) (y : A) (z : A) := by rfl

instance instLeftPreLieRingElem [LeftPreLieRing A] [Module F A] (I : AlgIdeal F A) :
    LeftPreLieRing ↥I where
  assoc_symm' x y z := Subtype.ext <| LeftPreLieRing.assoc_symm (x : A) (y : A) (z : A)

instance instLeftNovikovRingElem [LeftNovikovRing A] [Module F A] (I : AlgIdeal F A) :
    LeftNovikovRing ↥I where
  mul_right_comm' x y z := Subtype.ext <| LeftNovikovRing.mul_right_comm (x : A) (y : A) (z : A)

instance instLeftNovikovAlgebraElem [LeftNovikovRing A] [LeftNovikovAlgebra F A]
    (I : AlgIdeal F A) : LeftNovikovAlgebra F ↥I where
  smul_assoc r x y := Subtype.ext <| smul_mul_assoc r (x : A) (y : A)
  smul_comm r x y := Subtype.ext <| (mul_smul_comm r (x : A) (y : A)).symm

/-- In a left Novikov `F`-algebra, the product of two ideals `I * J` has underlying `F`-submodule
equal to `NonAssocAlgebra.mulSubmodule F I.toSubmodule J.toSubmodule`. -/
theorem toSubmodule_mul [LeftNovikovRing A] [LeftNovikovAlgebra F A] (I J : AlgIdeal F A) :
    (I * J).toSubmodule = mulSubmodule F I.toSubmodule J.toSubmodule := by
  let M : Submodule F A := mulSubmodule F I.toSubmodule J.toSubmodule
  have hM_right : ∀ z ∈ M, ∀ a : A, z * a ∈ M := fun z hz a ↦ by
    have hz' : z ∈ Submodule.span F {z : A | ∃ x ∈ I.toSubmodule, ∃ y ∈ J.toSubmodule, z = x * y} :=
      (mulSubmodule_def I.toSubmodule J.toSubmodule) ▸ hz
    refine Submodule.span_induction (p := fun w _ ↦ w * a ∈ M)
      (fun _ hw ↦ ?_) (by rw [zero_mul]; exact M.zero_mem)
      (fun _ _ _ _ hu hv ↦ by rw [add_mul]; exact M.add_mem hu hv)
      (fun c _ _ hu ↦ by rw [smul_mul_assoc]; exact M.smul_mem c hu) hz'
    rcases hw with ⟨x, hx, y, hy, rfl⟩
    rw [LeftNovikovRing.mul_right_comm]
    exact mul_mem_mulSubmodule (I.mul_mem_right a hx) hy
  have hM_left : ∀ a : A, ∀ z ∈ M, a * z ∈ M := fun a z hz ↦ by
    have hz' : z ∈ Submodule.span F {z : A | ∃ x ∈ I.toSubmodule, ∃ y ∈ J.toSubmodule, z = x * y} :=
      (mulSubmodule_def I.toSubmodule J.toSubmodule) ▸ hz
    refine Submodule.span_induction (p := fun w _ ↦ a * w ∈ M)
      (fun _ hw ↦ ?_) (by rw [mul_zero]; exact M.zero_mem)
      (fun _ _ _ _ hu hv ↦ by rw [mul_add]; exact M.add_mem hu hv)
      (fun c _ _ hu ↦ by rw [mul_smul_comm]; exact M.smul_mem c hu) hz'
    rcases hw with ⟨x, hx, y, hy, rfl⟩
    have hassoc := LeftPreLieRing.assoc_symm a x y
    simp only [associator_apply] at hassoc
    have hrewrite : a * (x * y) = (a * x) * y - (x * a) * y + x * (a * y) := by
      have h1 : (a * x) * y - ((a * x) * y - a * (x * y)) =
          (a * x) * y - ((x * a) * y - x * (a * y)) := congrArg ((a * x) * y - ·) hassoc
      abel_nf at h1 ⊢; exact h1
    rw [hrewrite]
    exact M.add_mem
      (M.sub_mem (mul_mem_mulSubmodule (I.mul_mem_left a hx) hy)
        (mul_mem_mulSubmodule (I.mul_mem_right a hx) hy))
      (mul_mem_mulSubmodule hx (J.mul_mem_left a hy))
  let K : AlgIdeal F A := mkOfIsTwoSided M ⟨hM_left, hM_right⟩
  have hIK : I * J = K := le_antisymm
    (mul_le.mpr fun _ hx _ hy ↦ mul_mem_mulSubmodule hx hy)
    (by
      rw [← toSubmodule_le_toSubmodule]
      change M ≤ (I * J).toSubmodule
      rw [mulSubmodule_le_iff]; exact fun _ hx _ hy ↦ mul_mem_mul hx hy)
  exact congrArg AlgIdeal.toSubmodule hIK

end SubalgebraRingAndNovikov

section SubalgebraFiniteDimensional
variable {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]

instance instFiniteDimensionalElem [FiniteDimensional F A] (I : AlgIdeal F A) :
    FiniteDimensional F ↥I :=
  FiniteDimensional.finiteDimensional_submodule I.toSubmodule

theorem nontrivial_elem_iff {I : AlgIdeal F A} : Nontrivial ↥I ↔ I ≠ ⊥ := by
  rw [ne_bot_iff]
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩
    by_cases hx0 : x = 0
    · exact ⟨y, hy, fun hy0 ↦ hxy (Subtype.ext (hx0.trans hy0.symm))⟩
    · exact ⟨x, hx, hx0⟩
  · rintro ⟨x, hx, hx0⟩
    exact ⟨⟨⟨x, hx⟩, ⟨0, I.zero_mem⟩, fun h ↦ hx0 (congrArg Subtype.val h)⟩⟩

end SubalgebraFiniteDimensional

/-- Quotient of an `F`-algebra `A` by a two-sided algebra ideal `I : AlgIdeal F A`. -/
abbrev Quotient {F A : Type*} [Ring F] [NonUnitalNonAssocRing A] [Module F A]
    (I : AlgIdeal F A) : Type _ := A ⧸ I.toSubmodule

instance instHasQuotientAlgIdeal {F A : Type*} [Ring F] [NonUnitalNonAssocRing A]
    [Module F A] : HasQuotient A (AlgIdeal F A) where
  Quotient I := AlgIdeal.Quotient I

section QuotientRing
variable {F A : Type*} [CommRing F] [NonUnitalNonAssocRing A] [Module F A]

instance instAddCommGroupQuotient (I : AlgIdeal F A) : AddCommGroup (A ⧸ I) :=
  Submodule.Quotient.addCommGroup I.toSubmodule
instance instModuleQuotient (I : AlgIdeal F A) : Module F (A ⧸ I) :=
  Submodule.Quotient.module I.toSubmodule
instance instFiniteDimensionalQuotient {K V : Type*} [Field K] [NonUnitalNonAssocRing V]
    [Module K V] [FiniteDimensional K V] (I : AlgIdeal K V) : FiniteDimensional K (V ⧸ I) :=
  FiniteDimensional.finiteDimensional_quotient I.toSubmodule

instance instMulQuotient (I : AlgIdeal F A) : Mul (A ⧸ I) where
  mul := _root_.Quotient.lift₂
    (fun x y : A ↦ (Submodule.Quotient.mk (p := I.toSubmodule) (x * y) : A ⧸ I))
    fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by
      have h₁' : a₁ - a₂ ∈ I := (Submodule.quotientRel_def I.toSubmodule).mp h₁
      have h₂' : b₁ - b₂ ∈ I := (Submodule.quotientRel_def I.toSubmodule).mp h₂
      refine (Submodule.Quotient.eq I.toSubmodule).mpr ?_
      rw [show a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) by rw [sub_mul, mul_sub]; abel]
      exact add_mem (I.mul_mem_right b₁ h₁') (I.mul_mem_left a₂ h₂')

instance instNonUnitalNonAssocRingQuotient (I : AlgIdeal F A) : NonUnitalNonAssocRing (A ⧸ I) where
  __ := instAddCommGroupQuotient I
  __ := instMulQuotient I
  left_distrib a b c := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I.toSubmodule a
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective I.toSubmodule b
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective I.toSubmodule c
    change Submodule.Quotient.mk (p := I.toSubmodule) (x * (y + z)) =
      Submodule.Quotient.mk (p := I.toSubmodule) (x * y + x * z); rw [mul_add]
  right_distrib a b c := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I.toSubmodule a
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective I.toSubmodule b
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective I.toSubmodule c
    change Submodule.Quotient.mk (p := I.toSubmodule) ((x + y) * z) =
      Submodule.Quotient.mk (p := I.toSubmodule) (x * z + y * z); rw [add_mul]
  zero_mul a := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I.toSubmodule a
    change Submodule.Quotient.mk (p := I.toSubmodule) (0 * x) = 0; rw [zero_mul]; rfl
  mul_zero a := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I.toSubmodule a
    change Submodule.Quotient.mk (p := I.toSubmodule) (x * 0) = 0; rw [mul_zero]; rfl

instance instIsScalarTowerQuotient [IsScalarTower F A A] (I : AlgIdeal F A) :
    IsScalarTower F (A ⧸ I) (A ⧸ I) where
  smul_assoc r a b := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I.toSubmodule a
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective I.toSubmodule b
    change Submodule.Quotient.mk (p := I.toSubmodule) ((r • x) * y) =
      Submodule.Quotient.mk (p := I.toSubmodule) (r • (x * y)); rw [smul_mul_assoc]

instance instSMulCommClassQuotient [SMulCommClass F A A] (I : AlgIdeal F A) :
    SMulCommClass F (A ⧸ I) (A ⧸ I) where
  smul_comm r a b := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective I.toSubmodule a
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective I.toSubmodule b
    change Submodule.Quotient.mk (p := I.toSubmodule) (r • (x * y)) =
      Submodule.Quotient.mk (p := I.toSubmodule) (x * (r • y)); rw [mul_smul_comm]

/-- Canonical quotient homomorphism `A →ₙₐ[F] A ⧸ I`. -/
def Quotient.mk (I : AlgIdeal F A) : A →ₙₐ[F] A ⧸ I where
  toFun := Submodule.Quotient.mk (p := I.toSubmodule)
  map_smul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl; map_mul' _ _ := rfl

theorem Quotient.mk_def (I : AlgIdeal F A) (x : A) :
    AlgIdeal.Quotient.mk I x = Submodule.Quotient.mk (p := I.toSubmodule) x := by rfl
theorem Quotient.toLinearMap_mk (I : AlgIdeal F A) :
    nonUnitalAlgHomToLinearMap (AlgIdeal.Quotient.mk I) = I.toSubmodule.mkQ := by ext x; rfl
theorem Quotient.mk_surjective (I : AlgIdeal F A) :
    Function.Surjective (AlgIdeal.Quotient.mk I) := Submodule.Quotient.mk_surjective I.toSubmodule

theorem Quotient.induction_on (I : AlgIdeal F A) {motive : A ⧸ I → Prop}
    (q : A ⧸ I) (h : ∀ x : A, motive (AlgIdeal.Quotient.mk I x)) : motive q :=
  Submodule.Quotient.induction_on I.toSubmodule q h

@[simp] theorem Quotient.mk_zero (I : AlgIdeal F A) : AlgIdeal.Quotient.mk I 0 = 0 := map_zero _
@[simp] theorem Quotient.mk_add (I : AlgIdeal F A) (x y : A) :
    AlgIdeal.Quotient.mk I (x + y) = AlgIdeal.Quotient.mk I x + AlgIdeal.Quotient.mk I y :=
  map_add _ x y
@[simp] theorem Quotient.mk_neg (I : AlgIdeal F A) (x : A) :
    AlgIdeal.Quotient.mk I (-x) = -AlgIdeal.Quotient.mk I x := map_neg _ x
@[simp] theorem Quotient.mk_sub (I : AlgIdeal F A) (x y : A) :
    AlgIdeal.Quotient.mk I (x - y) = AlgIdeal.Quotient.mk I x - AlgIdeal.Quotient.mk I y :=
  map_sub _ x y
theorem Quotient.mk_smul (I : AlgIdeal F A) (r : F) (x : A) :
    AlgIdeal.Quotient.mk I (r • x) = r • AlgIdeal.Quotient.mk I x := map_smul _ r x
@[simp] theorem Quotient.mk_mul (I : AlgIdeal F A) (x y : A) :
    AlgIdeal.Quotient.mk I (x * y) = AlgIdeal.Quotient.mk I x * AlgIdeal.Quotient.mk I y :=
  map_mul _ x y
@[simp] theorem Quotient.eq_zero_iff_mem {I : AlgIdeal F A} {x : A} :
    AlgIdeal.Quotient.mk I x = 0 ↔ x ∈ I := by
  rw [AlgIdeal.Quotient.mk_def, Submodule.Quotient.mk_eq_zero, mem_toSubmodule]
theorem Quotient.eq_iff {I : AlgIdeal F A} {x y : A} :
    AlgIdeal.Quotient.mk I x = AlgIdeal.Quotient.mk I y ↔ x - y ∈ I := by
  rw [AlgIdeal.Quotient.mk_def, AlgIdeal.Quotient.mk_def, Submodule.Quotient.eq, mem_toSubmodule]
@[simp] theorem nontrivial_quotient_iff {I : AlgIdeal F A} : Nontrivial (A ⧸ I) ↔ I ≠ ⊤ := by
  change Nontrivial (A ⧸ I.toSubmodule) ↔ I ≠ ⊤
  rw [Submodule.Quotient.nontrivial_iff, ne_eq, ← toSubmodule_top, toSubmodule_inj]
@[simp] theorem subsingleton_quotient_iff {I : AlgIdeal F A} : Subsingleton (A ⧸ I) ↔ I = ⊤ := by
  change Subsingleton (A ⧸ I.toSubmodule) ↔ I = ⊤
  rw [Submodule.Quotient.subsingleton_iff, ← toSubmodule_top, toSubmodule_inj]
@[simp] theorem Quotient.mk_associator (I : AlgIdeal F A) (x y z : A) :
    AlgIdeal.Quotient.mk I (associator x y z) =
      associator (AlgIdeal.Quotient.mk I x) (AlgIdeal.Quotient.mk I y)
        (AlgIdeal.Quotient.mk I z) := by
  simp only [associator_apply, map_sub, map_mul]

end QuotientRing

section HomOperations
variable {F A B : Type*} [CommRing F] [NonUnitalNonAssocRing A] [Module F A]
  [NonUnitalNonAssocRing B] [Module F B]

/-- Pullback of a two-sided ideal along `f : A →ₙₐ[F] B`. -/
def comap (f : A →ₙₐ[F] B) (K : AlgIdeal F B) : AlgIdeal F A where
  toSubmodule := K.toSubmodule.comap (nonUnitalAlgHomToLinearMap f)
  mul_mem_left' a {_} hx := by change f _ ∈ K; rw [map_mul]; exact K.mul_mem_left (f a) hx
  mul_mem_right' {_} a hx := by change f _ ∈ K; rw [map_mul]; exact K.mul_mem_right (f a) hx

@[simp] theorem mem_comap {f : A →ₙₐ[F] B} {K : AlgIdeal F B} {x : A} :
    x ∈ comap f K ↔ f x ∈ K := by
  change x ∈ K.toSubmodule.comap (nonUnitalAlgHomToLinearMap f) ↔ f x ∈ K; simp
@[simp] theorem toSubmodule_comap (f : A →ₙₐ[F] B) (K : AlgIdeal F B) :
    (comap f K).toSubmodule = K.toSubmodule.comap (nonUnitalAlgHomToLinearMap f) := by rfl
@[gcongr, mono] theorem comap_mono {f : A →ₙₐ[F] B} {K₁ K₂ : AlgIdeal F B} (h : K₁ ≤ K₂) :
    comap f K₁ ≤ comap f K₂ := fun _ hx ↦ mem_comap.mpr (h (mem_comap.mp hx))

/-- Two-sided ideal kernel of `f : A →ₙₐ[F] B`. -/
def ker (f : A →ₙₐ[F] B) : AlgIdeal F A := comap f ⊥

theorem ker_def (f : A →ₙₐ[F] B) : ker f = comap f ⊥ := by rfl
@[simp] theorem mem_ker {f : A →ₙₐ[F] B} {x : A} : x ∈ ker f ↔ f x = 0 := by
  rw [ker_def, mem_comap, mem_bot]
@[simp] theorem toSubmodule_ker (f : A →ₙₐ[F] B) :
    (ker f).toSubmodule = LinearMap.ker (nonUnitalAlgHomToLinearMap f) := by
  ext x; simp [← mem_ker]
@[simp] theorem ker_mk (I : AlgIdeal F A) : ker (AlgIdeal.Quotient.mk I) = I :=
  SetLike.ext fun _ ↦ mem_ker.trans AlgIdeal.Quotient.eq_zero_iff_mem

/-- Pushforward of a two-sided ideal along a surjective homomorphism `f : A →ₙₐ[F] B`. -/
def map (f : A →ₙₐ[F] B) (hf : Function.Surjective f) (J : AlgIdeal F A) : AlgIdeal F B where
  toSubmodule := J.toSubmodule.map (nonUnitalAlgHomToLinearMap f)
  mul_mem_left' b {_} hy := by
    obtain ⟨a, rfl⟩ := hf b; rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact Submodule.mem_map.mpr ⟨a * x, J.mul_mem_left a hx, map_mul f a x⟩
  mul_mem_right' {_} b hy := by
    obtain ⟨a, rfl⟩ := hf b; rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact Submodule.mem_map.mpr ⟨x * a, J.mul_mem_right a hx, map_mul f x a⟩

@[simp] theorem toSubmodule_map (f : A →ₙₐ[F] B) (hf : Function.Surjective f) (J : AlgIdeal F A) :
    (map f hf J).toSubmodule = J.toSubmodule.map (nonUnitalAlgHomToLinearMap f) := by rfl
@[simp] theorem mem_map {f : A →ₙₐ[F] B} {hf : Function.Surjective f} {J : AlgIdeal F A} {y : B} :
    y ∈ map f hf J ↔ ∃ x ∈ J, f x = y := by
  rw [← mem_toSubmodule, toSubmodule_map, Submodule.mem_map]
  simp only [mem_toSubmodule, nonUnitalAlgHomToLinearMap_apply]
@[gcongr, mono] theorem map_mono {f : A →ₙₐ[F] B} {hf : Function.Surjective f}
    {J₁ J₂ : AlgIdeal F A} (h : J₁ ≤ J₂) : map f hf J₁ ≤ map f hf J₂ := by
  rw [← toSubmodule_le_toSubmodule, toSubmodule_map, toSubmodule_map]
  exact Submodule.map_mono h
@[simp] theorem map_bot (f : A →ₙₐ[F] B) (hf : Function.Surjective f) : map f hf ⊥ = ⊥ :=
  toSubmodule_injective <| by
    rw [toSubmodule_map, toSubmodule_bot, Submodule.map_bot, toSubmodule_bot]
@[simp] theorem map_top (f : A →ₙₐ[F] B) (hf : Function.Surjective f) : map f hf ⊤ = ⊤ :=
  SetLike.ext fun y ↦ by
    obtain ⟨x, rfl⟩ := hf y; simp only [mem_map, mem_top, true_and, iff_true]; exact ⟨x, rfl⟩
@[simp] theorem map_comap_surjective (f : A →ₙₐ[F] B) (hf : Function.Surjective f)
    (K : AlgIdeal F B) : map f hf (comap f K) = K :=
  SetLike.ext fun y ↦ by
    obtain ⟨x, rfl⟩ := hf y; simp only [mem_map, mem_comap]
    exact ⟨fun ⟨_, hx', hfx⟩ ↦ hfx ▸ hx', fun hx ↦ ⟨x, hx, rfl⟩⟩

theorem comap_map_mk (J K : AlgIdeal F A) :
    comap (AlgIdeal.Quotient.mk J)
      (map (AlgIdeal.Quotient.mk J) (AlgIdeal.Quotient.mk_surjective J) K) = J ⊔ K := by
  rw [← toSubmodule_inj, toSubmodule_comap, toSubmodule_map, toSubmodule_sup,
    AlgIdeal.Quotient.toLinearMap_mk]
  exact Submodule.comap_map_mkQ J.toSubmodule K.toSubmodule

theorem comap_map_mk_of_le {J K : AlgIdeal F A} (hJK : J ≤ K) :
    comap (AlgIdeal.Quotient.mk J)
      (map (AlgIdeal.Quotient.mk J) (AlgIdeal.Quotient.mk_surjective J) K) = K := by
  rw [comap_map_mk, sup_eq_right.mpr hJK]

theorem map_mul_surjective (f : A →ₙₐ[F] B) (hf : Function.Surjective f) (I J : AlgIdeal F A) :
    map f hf (I * J) = map f hf I * map f hf J := by
  refine le_antisymm ?_ (mul_le.mpr ?_)
  · rw [← toSubmodule_le_toSubmodule, toSubmodule_map, Submodule.map_le_iff_le_comap,
      ← toSubmodule_comap, toSubmodule_le_toSubmodule, mul_le]
    intro x hx y hy; rw [mem_comap, map_mul]
    exact mul_mem_mul (mem_map.mpr ⟨x, hx, rfl⟩) (mem_map.mpr ⟨y, hy, rfl⟩)
  · intro u hu v hv
    rcases mem_map.mp hu with ⟨x, hx, rfl⟩; rcases mem_map.mp hv with ⟨y, hy, rfl⟩
    rw [← map_mul]; exact mem_map.mpr ⟨x * y, mul_mem_mul hx hy, rfl⟩

theorem mul_le_comap_iff {f : A →ₙₐ[F] B} (hf : Function.Surjective f)
    {I J : AlgIdeal F A} {K : AlgIdeal F B} :
    I * J ≤ comap f K ↔ map f hf I * map f hf J ≤ K := by
  rw [mul_le, mul_le]
  exact ⟨fun h u hu v hv ↦ by
      rcases mem_map.mp hu with ⟨x, hx, rfl⟩; rcases mem_map.mp hv with ⟨y, hy, rfl⟩
      rw [← map_mul]; exact mem_comap.mp (h x hx y hy),
    fun h x hx y hy ↦ by
      rw [mem_comap, map_mul]
      exact h (f x) (mem_map.mpr ⟨x, hx, rfl⟩) (f y) (mem_map.mpr ⟨y, hy, rfl⟩)⟩

/-- Universal property of `A ⧸ I`: lift `f : A →ₙₐ[F] B` vanishing on `I` to `(A ⧸ I) →ₙₐ[F] B`. -/
def Quotient.lift (I : AlgIdeal F A) (f : A →ₙₐ[F] B) (hf : ∀ x ∈ I, f x = 0) :
    (A ⧸ I) →ₙₐ[F] B :=
  have hker : I.toSubmodule ≤ LinearMap.ker (nonUnitalAlgHomToLinearMap f) := fun x hx ↦ hf x hx
  let g : (A ⧸ I.toSubmodule) →ₗ[F] B := I.toSubmodule.liftQ (nonUnitalAlgHomToLinearMap f) hker
  { toFun := g
    map_smul' := map_smul g
    map_zero' := map_zero g
    map_add' := map_add g
    map_mul' := fun a b ↦ by
      obtain ⟨x, rfl⟩ := AlgIdeal.Quotient.mk_surjective I a
      obtain ⟨y, rfl⟩ := AlgIdeal.Quotient.mk_surjective I b
      exact map_mul f x y }

@[simp] theorem Quotient.lift_mk (I : AlgIdeal F A) (f : A →ₙₐ[F] B) (hf : ∀ x ∈ I, f x = 0)
    (x : A) : AlgIdeal.Quotient.lift I f hf (AlgIdeal.Quotient.mk I x) = f x := by rfl

/-- First Isomorphism Theorem for non-unital `F`-algebras: `(A ⧸ ker f) ≃ₙₐ[F] B` for any
surjective `f : A →ₙₐ[F] B`. -/
noncomputable def quotientKerEquivOfSurjective (f : A →ₙₐ[F] B) (hf : Function.Surjective f) :
    (A ⧸ ker f) ≃ₙₐ[F] B :=
  let e₀ : (A ⧸ (ker f).toSubmodule) ≃ₗ[F] (A ⧸ LinearMap.ker (nonUnitalAlgHomToLinearMap f)) :=
    Submodule.quotEquivOfEq _ _ (toSubmodule_ker f)
  let e : (A ⧸ (ker f).toSubmodule) ≃ₗ[F] B :=
    e₀.trans ((nonUnitalAlgHomToLinearMap f).quotKerEquivOfSurjective hf)
  { e with
    map_mul' := fun a b ↦ by
      obtain ⟨x, rfl⟩ := AlgIdeal.Quotient.mk_surjective (ker f) a
      obtain ⟨y, rfl⟩ := AlgIdeal.Quotient.mk_surjective (ker f) b
      exact map_mul f x y }

@[simp] theorem quotientKerEquivOfSurjective_apply_mk (f : A →ₙₐ[F] B) (hf : Function.Surjective f)
    (x : A) :
    quotientKerEquivOfSurjective f hf (AlgIdeal.Quotient.mk (ker f) x) = f x := by rfl

@[simp] theorem quotientKerEquivOfSurjective_symm_apply (f : A →ₙₐ[F] B)
    (hf : Function.Surjective f) (x : A) :
    (quotientKerEquivOfSurjective f hf).symm (f x) = AlgIdeal.Quotient.mk (ker f) x :=
  (quotientKerEquivOfSurjective f hf).injective <|
    ((quotientKerEquivOfSurjective f hf).apply_symm_apply (f x)).trans
      (quotientKerEquivOfSurjective_apply_mk f hf x).symm

/-- Equivalence of ideals induced by a non-unital `F`-algebra equivalence `e : A ≃ₙₐ[F] B`. -/
def mapOrderIso (e : A ≃ₙₐ[F] B) : AlgIdeal F A ≃o AlgIdeal F B where
  toFun I := comap (e.symm : B →ₙₐ[F] A) I
  invFun J := comap (e : A →ₙₐ[F] B) J
  left_inv I := SetLike.ext fun x ↦ by
    rw [mem_comap, mem_comap]; change e.symm (e x) ∈ I ↔ x ∈ I; rw [e.symm_apply_apply]
  right_inv J := SetLike.ext fun y ↦ by
    rw [mem_comap, mem_comap]; change e (e.symm y) ∈ J ↔ y ∈ J; rw [e.apply_symm_apply]
  map_rel_iff' := ⟨fun h x hx ↦ by
    have hx' : e.symm (e x) ∈ _ := mem_comap.mp (h (mem_comap.mpr (by
      change e.symm (e x) ∈ _; rwa [e.symm_apply_apply])))
    rwa [e.symm_apply_apply] at hx', fun h ↦ comap_mono h⟩

@[simp] theorem mem_mapOrderIso {e : A ≃ₙₐ[F] B} {I : AlgIdeal F A} {y : B} :
    y ∈ mapOrderIso e I ↔ e.symm y ∈ I := by unfold mapOrderIso; exact mem_comap
@[simp] theorem mapOrderIso_symm (e : A ≃ₙₐ[F] B) :
    (mapOrderIso e).symm = mapOrderIso e.symm := by ext I x; unfold mapOrderIso; rfl

@[simp] theorem mapOrderIso_mul (e : A ≃ₙₐ[F] B) (I J : AlgIdeal F A) :
    mapOrderIso e (I * J) = mapOrderIso e I * mapOrderIso e J := by
  refine le_antisymm ?_ (mul_le.mpr fun u hu v hv ↦ ?_)
  · suffices h : I * J ≤ (mapOrderIso e).symm (mapOrderIso e I * mapOrderIso e J) by
      have hle := (mapOrderIso e).monotone h
      rwa [OrderIso.apply_symm_apply] at hle
    rw [mapOrderIso_symm]
    refine mul_le.mpr fun x hx y hy ↦ mem_mapOrderIso.mpr ?_
    change e (x * y) ∈ mapOrderIso e I * mapOrderIso e J
    rw [map_mul]
    exact mul_mem_mul (mem_mapOrderIso.mpr (by rwa [e.symm_apply_apply]))
      (mem_mapOrderIso.mpr (by rwa [e.symm_apply_apply]))
  · rw [mem_mapOrderIso, map_mul]
    exact mul_mem_mul (mem_mapOrderIso.mp hu) (mem_mapOrderIso.mp hv)

/-- Third Isomorphism Theorem for non-unital `F`-algebras:
`((A ⧸ J) ⧸ K.map (Quotient.mk J)) ≃ₙₐ[F] (A ⧸ K)` for `J ≤ K`. -/
def quotientQuotientEquivQuotient {J K : AlgIdeal F A} (hJK : J ≤ K) :
    ((A ⧸ J) ⧸ map (AlgIdeal.Quotient.mk J) (AlgIdeal.Quotient.mk_surjective J) K) ≃ₙₐ[F]
      (A ⧸ K) :=
  let Mbar := map (AlgIdeal.Quotient.mk J) (AlgIdeal.Quotient.mk_surjective J) K
  have hMbar : Mbar.toSubmodule = K.toSubmodule.map J.toSubmodule.mkQ := by
    rw [toSubmodule_map, AlgIdeal.Quotient.toLinearMap_mk]
  let e : ((A ⧸ J.toSubmodule) ⧸ Mbar.toSubmodule) ≃ₗ[F] (A ⧸ K.toSubmodule) :=
    (Submodule.quotEquivOfEq Mbar.toSubmodule _ hMbar).trans
      (Submodule.quotientQuotientEquivQuotient J.toSubmodule K.toSubmodule hJK)
  { e with
    map_mul' := fun u v ↦ by
      obtain ⟨a, rfl⟩ := AlgIdeal.Quotient.mk_surjective Mbar u
      obtain ⟨b, rfl⟩ := AlgIdeal.Quotient.mk_surjective Mbar v
      obtain ⟨x, rfl⟩ := AlgIdeal.Quotient.mk_surjective J a
      obtain ⟨y, rfl⟩ := AlgIdeal.Quotient.mk_surjective J b
      change e (Submodule.Quotient.mk (Submodule.Quotient.mk (x * y))) =
        Submodule.Quotient.mk (x * y); rfl }
@[simp] theorem quotientQuotientEquivQuotient_apply_mk_mk {J K : AlgIdeal F A} (hJK : J ≤ K)
    (x : A) :
    quotientQuotientEquivQuotient hJK
      (AlgIdeal.Quotient.mk
        (map (AlgIdeal.Quotient.mk J) (AlgIdeal.Quotient.mk_surjective J) K)
        (AlgIdeal.Quotient.mk J x)) =
      AlgIdeal.Quotient.mk K x := by rfl

/-- Lattice correspondence theorem for two-sided ideals of `A ⧸ J`. -/
def comapMkOrderIso (J : AlgIdeal F A) :
    AlgIdeal F (A ⧸ J) ≃o {K : AlgIdeal F A // J ≤ K} where
  toFun L := ⟨comap (AlgIdeal.Quotient.mk J) L, fun _ hx ↦ by
    rw [mem_comap, AlgIdeal.Quotient.eq_zero_iff_mem.mpr hx]; exact L.zero_mem⟩
  invFun K := map (AlgIdeal.Quotient.mk J) (AlgIdeal.Quotient.mk_surjective J) K.1
  left_inv L := map_comap_surjective (AlgIdeal.Quotient.mk J) (AlgIdeal.Quotient.mk_surjective J) L
  right_inv K := Subtype.ext (comap_map_mk_of_le K.2)
  map_rel_iff' := ⟨fun h x hx ↦ by
    obtain ⟨a, rfl⟩ := AlgIdeal.Quotient.mk_surjective J x
    exact mem_comap.mp (h (mem_comap.mpr hx)), fun h ↦ comap_mono h⟩
@[simp] theorem comapMkOrderIso_apply_coe (J : AlgIdeal F A) (L : AlgIdeal F (A ⧸ J)) :
    ((comapMkOrderIso J L : {K : AlgIdeal F A // J ≤ K}) : AlgIdeal F A) =
      comap (AlgIdeal.Quotient.mk J) L := by rfl
@[simp] theorem comapMkOrderIso_symm_apply (J : AlgIdeal F A) (K : {K : AlgIdeal F A // J ≤ K}) :
    (comapMkOrderIso J).symm K =
      map (AlgIdeal.Quotient.mk J) (AlgIdeal.Quotient.mk_surjective J) K.1 := by rfl
theorem comapMkOrderIso_bot (J : AlgIdeal F A) : (comapMkOrderIso J ⊥).1 = J := by
  rw [comapMkOrderIso_apply_coe, ← ker_def, ker_mk]
@[simp] theorem comapMkOrderIso_eq_bot_iff {J : AlgIdeal F A} {L : AlgIdeal F (A ⧸ J)} :
    L = ⊥ ↔ comap (AlgIdeal.Quotient.mk J) L = J := by
  constructor
  · rintro rfl; exact comapMkOrderIso_bot J
  · intro h; apply (comapMkOrderIso J).injective; ext1
    rw [comapMkOrderIso_apply_coe, comapMkOrderIso_bot, h]

theorem mul_eq_bot_in_quotient_iff {J : AlgIdeal F A} {L₁ L₂ : AlgIdeal F (A ⧸ J)} :
    L₁ * L₂ = ⊥ ↔ comap (AlgIdeal.Quotient.mk J) L₁ * comap (AlgIdeal.Quotient.mk J) L₂ ≤ J := by
  rw [mul_eq_bot_iff, mul_le]
  constructor
  · intro h x hx y hy; rw [← AlgIdeal.Quotient.eq_zero_iff_mem, map_mul]
    exact h _ (mem_comap.mp hx) _ (mem_comap.mp hy)
  · intro h u hu v hv
    obtain ⟨x, rfl⟩ := AlgIdeal.Quotient.mk_surjective J u
    obtain ⟨y, rfl⟩ := AlgIdeal.Quotient.mk_surjective J v
    rw [← map_mul, AlgIdeal.Quotient.eq_zero_iff_mem]
    exact h x (mem_comap.mpr hu) y (mem_comap.mpr hv)

/-- Restriction `I ∩ K` of an ambient ideal `K : AlgIdeal F A` to an ideal `I` viewed as an
`F`-algebra `↥I`. -/
def restrict (I K : AlgIdeal F A) : AlgIdeal F ↥I := comap I.subtypeHom K
theorem restrict_def (I K : AlgIdeal F A) : restrict I K = comap I.subtypeHom K := by rfl
@[simp] theorem mem_restrict {I K : AlgIdeal F A} {x : ↥I} : x ∈ restrict I K ↔ (x : A) ∈ K := by
  rw [restrict_def, mem_comap, subtypeHom_apply]
@[simp] theorem restrict_self (I : AlgIdeal F A) : restrict I I = ⊤ :=
  SetLike.ext fun x ↦ by simp [x.2]
@[simp] theorem restrict_bot (I : AlgIdeal F A) : restrict I ⊥ = ⊥ :=
  SetLike.ext fun x ↦ by rw [mem_restrict, mem_bot, mem_bot, Subtype.ext_iff]; rfl
@[simp] theorem restrict_inf_left (I K : AlgIdeal F A) : restrict I (I ⊓ K) = restrict I K :=
  SetLike.ext fun x ↦ by simp [x.2]
@[simp] theorem restrict_inf (I K₁ K₂ : AlgIdeal F A) :
    restrict I (K₁ ⊓ K₂) = restrict I K₁ ⊓ restrict I K₂ := SetLike.ext fun _ ↦ by simp
@[gcongr, mono] theorem restrict_mono {I K₁ K₂ : AlgIdeal F A} (h : K₁ ≤ K₂) :
    restrict I K₁ ≤ restrict I K₂ := fun _ hx ↦ mem_restrict.mpr (h (mem_restrict.mp hx))
theorem restrict_eq_bot_iff {I K : AlgIdeal F A} : restrict I K = ⊥ ↔ I ⊓ K = ⊥ := by
  simp only [eq_bot_iff, mem_restrict, mem_inf, Subtype.forall, Subtype.ext_iff]
  exact ⟨fun h x ⟨hxI, hxK⟩ ↦ h x hxI hxK, fun h x hxI hxK ↦ h x ⟨hxI, hxK⟩⟩
theorem restrict_eq_top_iff {I K : AlgIdeal F A} : restrict I K = ⊤ ↔ I ≤ K := by
  simp only [eq_top_iff', mem_restrict, Subtype.forall]; rfl

/-- Lift an ideal `J : AlgIdeal F ↥I` that absorbs ambient left and right multiplication by `A`
to a genuine two-sided ideal of `A` contained in `I`. -/
def ofSubIdeal {I : AlgIdeal F A} (J : AlgIdeal F ↥I)
    (hL : ∀ (a : A), ∀ x ∈ J, (⟨a * x.1, I.mul_mem_left a x.2⟩ : ↥I) ∈ J)
    (hR : ∀ (x : ↥I), x ∈ J → ∀ (a : A), (⟨x.1 * a, I.mul_mem_right a x.2⟩ : ↥I) ∈ J) :
    AlgIdeal F A where
  toSubmodule := J.toSubmodule.map I.toSubmodule.subtype
  mul_mem_left' a {_} hy := by
    rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact Submodule.mem_map.mpr ⟨⟨a * x.1, I.mul_mem_left a x.2⟩, hL a x hx, rfl⟩
  mul_mem_right' {_} a hy := by
    rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact Submodule.mem_map.mpr ⟨⟨x.1 * a, I.mul_mem_right a x.2⟩, hR x hx a, rfl⟩
@[simp] theorem mem_ofSubIdeal {I : AlgIdeal F A} {J : AlgIdeal F ↥I} {hL hR} {y : A} :
    y ∈ ofSubIdeal J hL hR ↔ ∃ hy : y ∈ I, (⟨y, hy⟩ : ↥I) ∈ J := by
  change y ∈ J.toSubmodule.map I.toSubmodule.subtype ↔ _
  simp only [Submodule.mem_map, mem_toSubmodule, Submodule.coe_subtype]
  exact ⟨fun ⟨⟨_, hxI⟩, hxJ, hxy⟩ ↦ hxy ▸ ⟨hxI, hxJ⟩, fun ⟨hyI, hyJ⟩ ↦ ⟨⟨y, hyI⟩, hyJ, rfl⟩⟩
theorem ofSubIdeal_le {I : AlgIdeal F A} (J : AlgIdeal F ↥I) (hL hR) :
    ofSubIdeal J hL hR ≤ I := fun _ hy ↦ (mem_ofSubIdeal.mp hy).1
@[simp] theorem restrict_ofSubIdeal {I : AlgIdeal F A} (J : AlgIdeal F ↥I) (hL hR) :
    restrict I (ofSubIdeal J hL hR) = J := SetLike.ext fun ⟨_, hxI⟩ ↦ by simp [hxI]

/-- Second Isomorphism Theorem for two-sided ideals:
`(↥I ⧸ restrict I K) ≃ₙₐ[F] ↥(map (Quotient.mk K) _ I)`. -/
noncomputable def quotientInfEquivSupQuotient (I K : AlgIdeal F A) :
    (↥I ⧸ restrict I K) ≃ₙₐ[F]
      ↥(map (AlgIdeal.Quotient.mk K) (AlgIdeal.Quotient.mk_surjective K) I) :=
  let φ : ↥I →ₙₐ[F] ↥(map (AlgIdeal.Quotient.mk K) (AlgIdeal.Quotient.mk_surjective K) I) :=
    { toFun := fun x ↦ ⟨AlgIdeal.Quotient.mk K x.1, mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      map_smul' := fun r x ↦ Subtype.ext (AlgIdeal.Quotient.mk_smul K r x.1)
      map_zero' := Subtype.ext (AlgIdeal.Quotient.mk_zero K)
      map_add' := fun x y ↦ Subtype.ext (AlgIdeal.Quotient.mk_add K x.1 y.1)
      map_mul' := fun x y ↦ Subtype.ext (AlgIdeal.Quotient.mk_mul K x.1 y.1) }
  have hφ_surj : Function.Surjective φ := fun y ↦ by
    rcases mem_map.mp y.2 with ⟨x, hxI, hkx⟩; exact ⟨⟨x, hxI⟩, Subtype.ext hkx⟩
  have hker : ker φ = restrict I K := SetLike.ext fun x ↦ by
    rw [mem_ker, mem_restrict, Subtype.ext_iff]; exact AlgIdeal.Quotient.eq_zero_iff_mem
  let e₀ : (↥I ⧸ (restrict I K).toSubmodule) ≃ₗ[F] (↥I ⧸ (ker φ).toSubmodule) :=
    Submodule.quotEquivOfEq (restrict I K).toSubmodule (ker φ).toSubmodule
      (congrArg AlgIdeal.toSubmodule hker.symm)
  ({ e₀ with
     map_mul' := fun a b ↦ by
       obtain ⟨x, rfl⟩ := AlgIdeal.Quotient.mk_surjective (restrict I K) a
       obtain ⟨y, rfl⟩ := AlgIdeal.Quotient.mk_surjective (restrict I K) b; rfl } :
    (↥I ⧸ restrict I K) ≃ₙₐ[F] (↥I ⧸ ker φ)).trans (quotientKerEquivOfSurjective φ hφ_surj)
@[simp] theorem quotientInfEquivSupQuotient_apply_mk (I K : AlgIdeal F A) (x : ↥I) :
    (quotientInfEquivSupQuotient I K (AlgIdeal.Quotient.mk (restrict I K) x) : A ⧸ K) =
      AlgIdeal.Quotient.mk K x.1 := by rfl

/-- Canonical isomorphism `(↥I ⧸ J) ≃ₙₐ[F] ↥(map (Quotient.mk (ofSubIdeal J hL hR)) _ I)` when an
ideal `J` of `↥I` lifts to an ideal of `A`. -/
noncomputable def quotientOfSubIdealEquiv {I : AlgIdeal F A} (J : AlgIdeal F ↥I) (hL hR) :
    (↥I ⧸ J) ≃ₙₐ[F]
      ↥(map (AlgIdeal.Quotient.mk (ofSubIdeal J hL hR))
        (AlgIdeal.Quotient.mk_surjective (ofSubIdeal J hL hR)) I) :=
  let J' := ofSubIdeal J hL hR
  let e₀ : (↥I ⧸ J.toSubmodule) ≃ₗ[F] (↥I ⧸ (restrict I J').toSubmodule) :=
    Submodule.quotEquivOfEq J.toSubmodule (restrict I J').toSubmodule
      (congrArg AlgIdeal.toSubmodule (restrict_ofSubIdeal J hL hR).symm)
  ({ e₀ with
     map_mul' := fun a b ↦ by
       obtain ⟨x, rfl⟩ := AlgIdeal.Quotient.mk_surjective J a
       obtain ⟨y, rfl⟩ := AlgIdeal.Quotient.mk_surjective J b; rfl } :
    (↥I ⧸ J) ≃ₙₐ[F] (↥I ⧸ restrict I J')).trans (quotientInfEquivSupQuotient I J')
@[simp] theorem quotientOfSubIdealEquiv_apply_mk {I : AlgIdeal F A} (J : AlgIdeal F ↥I) (hL hR)
    (x : ↥I) :
    (quotientOfSubIdealEquiv J hL hR (AlgIdeal.Quotient.mk J x) : A ⧸ ofSubIdeal J hL hR) =
      AlgIdeal.Quotient.mk (ofSubIdeal J hL hR) x.1 := by rfl

end HomOperations

section QuotientNovikov
variable {F A : Type*} [CommRing F]

instance instLeftPreLieRingQuotient [LeftPreLieRing A] [Module F A]
    (I : AlgIdeal F A) : LeftPreLieRing (A ⧸ I) where
  assoc_symm' a b c := by
    obtain ⟨x, rfl⟩ := AlgIdeal.Quotient.mk_surjective I a
    obtain ⟨y, rfl⟩ := AlgIdeal.Quotient.mk_surjective I b
    obtain ⟨z, rfl⟩ := AlgIdeal.Quotient.mk_surjective I c
    rw [← AlgIdeal.Quotient.mk_associator, ← AlgIdeal.Quotient.mk_associator,
      LeftPreLieRing.assoc_symm]
instance instLeftNovikovRingQuotient [LeftNovikovRing A] [Module F A]
    (I : AlgIdeal F A) : LeftNovikovRing (A ⧸ I) where
  mul_right_comm' a b c := by
    obtain ⟨x, rfl⟩ := AlgIdeal.Quotient.mk_surjective I a
    obtain ⟨y, rfl⟩ := AlgIdeal.Quotient.mk_surjective I b
    obtain ⟨z, rfl⟩ := AlgIdeal.Quotient.mk_surjective I c
    simp only [← AlgIdeal.Quotient.mk_mul, LeftNovikovRing.mul_right_comm]
instance instLeftNovikovAlgebraQuotient [LeftNovikovRing A] [LeftNovikovAlgebra F A]
    (I : AlgIdeal F A) : LeftNovikovAlgebra F (A ⧸ I) where
  smul_assoc := smul_mul_assoc
  smul_comm r x y := (mul_smul_comm r x y).symm

end QuotientNovikov

end AlgIdeal

/-! ### 2. Novikov algebras, subspaces `T(I)` and `P(I)`, primality, and the heart -/

/-- Characterization of Novikov algebras by left-symmetry of the associator `(x, y, z) = (y, x, z)`
and right-commutativity `(x * y) * z = (x * z) * y`. -/
theorem isNovikovAlgebra_iff (F A : Type*) [CommRing F] [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] :
    ((∀ x y z : A, associator x y z = associator y x z) ∧
      (∀ x y z : A, (x * y) * z = (x * z) * y)) ↔
      ∃ (inst : LeftNovikovRing A),
        inst.toNonUnitalNonAssocRing = ‹NonUnitalNonAssocRing A› ∧
          @Nonempty (@LeftNovikovAlgebra F A _ inst) := by
  constructor
  · rintro ⟨hassoc, hcomm⟩
    let inst : LeftNovikovRing A := { assoc_symm' := hassoc, mul_right_comm' := hcomm }
    refine ⟨inst, rfl, ⟨?_⟩⟩
    exact @LeftNovikovAlgebra.mk F A _ inst
      { toModule := ‹Module F A›
        smul_assoc := smul_mul_assoc
        smul_comm := fun r x y ↦ (mul_smul_comm r x y).symm }
  · rintro ⟨inst, hring, _⟩
    rcases inst with @⟨@⟨ringA, hassoc⟩, hcomm⟩
    cases hring
    exact ⟨hassoc, hcomm⟩

/-- The `F`-subspace `T(I)` generated by all elements `(i * j) * j` with `i, j ∈ I`. -/
def subspaceT {F A : Type*} [Semiring F] [NonUnitalNonAssocSemiring A] [Module F A]
    (I : AlgIdeal F A) : Submodule F A :=
  Submodule.span F {z : A | ∃ i ∈ I, ∃ j ∈ I, z = (i * j) * j}
theorem subspaceT_def {F A : Type*} [Semiring F] [NonUnitalNonAssocSemiring A] [Module F A]
    (I : AlgIdeal F A) :
    subspaceT I = Submodule.span F {z : A | ∃ i ∈ I, ∃ j ∈ I, z = (i * j) * j} := by rfl
theorem mul_self_mem_subspaceT {F A : Type*} [Semiring F] [NonUnitalNonAssocSemiring A]
    [Module F A] {I : AlgIdeal F A} {i j : A} (hi : i ∈ I) (hj : j ∈ I) :
    (i * j) * j ∈ subspaceT I := by
  rw [subspaceT_def]; exact Submodule.subset_span ⟨i, hi, j, hj, rfl⟩
theorem subspaceT_le {F A : Type*} [Semiring F] [NonUnitalNonAssocSemiring A] [Module F A]
    (I : AlgIdeal F A) : subspaceT I ≤ I.toSubmodule := by
  rw [subspaceT_def]
  exact Submodule.span_le.mpr fun _ ⟨_, hi, j, _, hz⟩ ↦
    hz ▸ I.mul_mem_right j (I.mul_mem_right j hi)

/-- The `F`-subspace `P(I)` generated by all elements `(a * j) * j` with `a : A` and `j ∈ I`. -/
def subspaceP {F A : Type*} [Semiring F] [NonUnitalNonAssocSemiring A] [Module F A]
    (I : AlgIdeal F A) : Submodule F A :=
  Submodule.span F {z : A | ∃ a : A, ∃ j ∈ I, z = (a * j) * j}
theorem subspaceP_def {F A : Type*} [Semiring F] [NonUnitalNonAssocSemiring A] [Module F A]
    (I : AlgIdeal F A) :
    subspaceP I = Submodule.span F {z : A | ∃ a : A, ∃ j ∈ I, z = (a * j) * j} := by rfl
theorem mul_self_mem_subspaceP {F A : Type*} [Semiring F] [NonUnitalNonAssocSemiring A]
    [Module F A] {I : AlgIdeal F A} (a : A) {j : A} (hj : j ∈ I) :
    (a * j) * j ∈ subspaceP I := by
  rw [subspaceP_def]; exact Submodule.subset_span ⟨a, j, hj, rfl⟩
theorem subspaceP_le {F A : Type*} [Semiring F] [NonUnitalNonAssocSemiring A] [Module F A]
    (I : AlgIdeal F A) : subspaceP I ≤ I.toSubmodule := by
  rw [subspaceP_def]
  exact Submodule.span_le.mpr fun _ ⟨a, j, hj, hz⟩ ↦ hz ▸ I.mul_mem_right j (I.mul_mem_left a hj)
theorem subspaceT_le_subspaceP {F A : Type*} [Semiring F] [NonUnitalNonAssocSemiring A]
    [Module F A] (I : AlgIdeal F A) : subspaceT I ≤ subspaceP I := by
  rw [subspaceT_def, subspaceP_def]
  exact Submodule.span_mono fun _ ⟨i, _, j, hj, hz⟩ ↦ ⟨i, j, hj, hz⟩

/-- An `F`-algebra `A` is *semiprime* if `I * I = ⊥ → I = ⊥` for every two-sided ideal `I`. -/
def IsSemiprimeAlgebra (F A : Type*) [Semiring F] [NonUnitalNonAssocSemiring A] [Module F A] :
    Prop := ∀ I : AlgIdeal F A, I * I = ⊥ → I = ⊥
theorem isSemiprimeAlgebra_def (F A : Type*) [Semiring F] [NonUnitalNonAssocSemiring A]
    [Module F A] : IsSemiprimeAlgebra F A = (∀ I : AlgIdeal F A, I * I = ⊥ → I = ⊥) := by rfl
@[simp] theorem isSemiprimeAlgebra_iff {F A : Type*} [Semiring F] [NonUnitalNonAssocSemiring A]
    [Module F A] : IsSemiprimeAlgebra F A ↔ ∀ I : AlgIdeal F A, I * I = ⊥ → I = ⊥ := Iff.rfl

/-- An `F`-algebra `A` is *prime* if `A` is nontrivial and `I * J ≠ ⊥` for all nonzero ideals
`I, J : AlgIdeal F A`. -/
def IsPrimeAlgebra (F A : Type*) [Semiring F] [NonUnitalNonAssocSemiring A] [Module F A] : Prop :=
  Nontrivial A ∧ ∀ I J : AlgIdeal F A, I ≠ ⊥ → J ≠ ⊥ → I * J ≠ ⊥
theorem isPrimeAlgebra_def (F A : Type*) [Semiring F] [NonUnitalNonAssocSemiring A] [Module F A] :
    IsPrimeAlgebra F A = (Nontrivial A ∧ ∀ I J : AlgIdeal F A, I ≠ ⊥ → J ≠ ⊥ → I * J ≠ ⊥) := by rfl
@[simp] theorem isPrimeAlgebra_iff {F A : Type*} [Semiring F] [NonUnitalNonAssocSemiring A]
    [Module F A] :
    IsPrimeAlgebra F A ↔ Nontrivial A ∧ ∀ I J : AlgIdeal F A, I ≠ ⊥ → J ≠ ⊥ → I * J ≠ ⊥ := Iff.rfl
theorem IsPrimeAlgebra.nontrivial {F A : Type*} [Semiring F] [NonUnitalNonAssocSemiring A]
    [Module F A] (h : IsPrimeAlgebra F A) : Nontrivial A := h.1
theorem IsPrimeAlgebra.isSemiprimeAlgebra {F A : Type*} [Semiring F]
    [NonUnitalNonAssocSemiring A] [Module F A] (h : IsPrimeAlgebra F A) :
    IsSemiprimeAlgebra F A := fun I hII ↦ by by_contra hI; exact h.2 I I hI hI hII

section PrimalityTransport
variable {F A B : Type*} [CommRing F] [NonUnitalNonAssocRing A] [Module F A]
  [NonUnitalNonAssocRing B] [Module F B]

theorem isSemiprimeAlgebra_congr (e : A ≃ₙₐ[F] B) :
    IsSemiprimeAlgebra F A ↔ IsSemiprimeAlgebra F B := by
  simp only [isSemiprimeAlgebra_iff]
  refine ⟨fun h J hJJ ↦ ?_, fun h I hII ↦ ?_⟩
  · have h1 : (AlgIdeal.mapOrderIso e).symm J * (AlgIdeal.mapOrderIso e).symm J = ⊥ := by
      rw [AlgIdeal.mapOrderIso_symm, ← AlgIdeal.mapOrderIso_mul, hJJ,
        ← AlgIdeal.mapOrderIso_symm, OrderIso.map_bot]
    have h2 := congrArg (AlgIdeal.mapOrderIso e) (h _ h1)
    rwa [OrderIso.apply_symm_apply, OrderIso.map_bot] at h2
  · have h1 : AlgIdeal.mapOrderIso e I * AlgIdeal.mapOrderIso e I = ⊥ := by
      rw [← AlgIdeal.mapOrderIso_mul, hII, OrderIso.map_bot]
    have h2 := congrArg (AlgIdeal.mapOrderIso e).symm (h _ h1)
    rwa [OrderIso.symm_apply_apply, OrderIso.map_bot] at h2

theorem isPrimeAlgebra_congr (e : A ≃ₙₐ[F] B) :
    IsPrimeAlgebra F A ↔ IsPrimeAlgebra F B := by
  simp only [isPrimeAlgebra_iff]
  refine and_congr e.toEquiv.nontrivial_congr ⟨fun h I J hI hJ hIJ ↦ ?_, fun h I J hI hJ hIJ ↦ ?_⟩
  · have hI' : (AlgIdeal.mapOrderIso e).symm I ≠ ⊥ := fun h0 ↦ hI <| by
      have h1 := congrArg (AlgIdeal.mapOrderIso e) h0
      rwa [OrderIso.apply_symm_apply, OrderIso.map_bot] at h1
    have hJ' : (AlgIdeal.mapOrderIso e).symm J ≠ ⊥ := fun h0 ↦ hJ <| by
      have h1 := congrArg (AlgIdeal.mapOrderIso e) h0
      rwa [OrderIso.apply_symm_apply, OrderIso.map_bot] at h1
    refine h _ _ hI' hJ' ?_
    rw [AlgIdeal.mapOrderIso_symm, ← AlgIdeal.mapOrderIso_mul, hIJ,
      ← AlgIdeal.mapOrderIso_symm, OrderIso.map_bot]
  · have hI' : AlgIdeal.mapOrderIso e I ≠ ⊥ := fun h0 ↦ hI <| by
      have h1 := congrArg (AlgIdeal.mapOrderIso e).symm h0
      rwa [OrderIso.symm_apply_apply, OrderIso.map_bot] at h1
    have hJ' : AlgIdeal.mapOrderIso e J ≠ ⊥ := fun h0 ↦ hJ <| by
      have h1 := congrArg (AlgIdeal.mapOrderIso e).symm h0
      rwa [OrderIso.symm_apply_apply, OrderIso.map_bot] at h1
    refine h _ _ hI' hJ' ?_
    rw [← AlgIdeal.mapOrderIso_mul, hIJ, OrderIso.map_bot]

end PrimalityTransport

/-- Multiplication in `A` is associative: `(x * y) * z = x * (y * z)` for all `x, y, z : A`. -/
def IsAssociativeAlgebra (A : Type*) [Mul A] : Prop := ∀ x y z : A, (x * y) * z = x * (y * z)
theorem isAssociativeAlgebra_def (A : Type*) [Mul A] :
    IsAssociativeAlgebra A = (∀ x y z : A, (x * y) * z = x * (y * z)) := by rfl
@[simp] theorem isAssociativeAlgebra_iff {A : Type*} [Mul A] :
    IsAssociativeAlgebra A ↔ ∀ x y z : A, (x * y) * z = x * (y * z) := Iff.rfl
theorem isAssociativeAlgebra_iff_associator_eq_zero {A : Type*} [NonUnitalNonAssocRing A] :
    IsAssociativeAlgebra A ↔ ∀ x y z : A, associator x y z = 0 := by
  simp only [isAssociativeAlgebra_iff, associator_apply, sub_eq_zero]
theorem isAssociativeAlgebra_iff_nucleus_eq_top {A : Type*} [NonUnitalNonAssocRing A] :
    IsAssociativeAlgebra A ↔ nucleus A = ⊤ := by
  rw [isAssociativeAlgebra_iff_associator_eq_zero, NonUnitalSubring.eq_top_iff']
  simp only [mem_nucleus_iff, mem_leftNucleus_iff, mem_middleNucleus_iff, mem_rightNucleus_iff]
  exact ⟨fun h a ↦ ⟨fun x y ↦ h a x y, fun x y ↦ h x a y, fun x y ↦ h x y a⟩,
    fun h x y z ↦ (h x).1 y z⟩
theorem not_isAssociativeAlgebra_nontrivial {A : Type*} [NonUnitalNonAssocRing A]
    (h : ¬ IsAssociativeAlgebra A) : Nontrivial A := by
  rw [isAssociativeAlgebra_iff_associator_eq_zero] at h; push Not at h
  rcases h with ⟨x, y, z, hxyz⟩; exact ⟨⟨associator x y z, 0, hxyz⟩⟩

/-- Left annihilator `Ann_l(M) = {a : A | ∀ m ∈ M, a * m = 0}` of a subset `M ⊆ A` as an
`F`-submodule. -/
def leftAnnihilator (F : Type*) {A : Type*} [Semiring F] [NonUnitalNonAssocSemiring A]
    [Module F A] [IsScalarTower F A A] (M : Set A) : Submodule F A where
  carrier := {a : A | ∀ m ∈ M, a * m = 0}
  add_mem' {_ _} ha hb m hm := by rw [add_mul, ha m hm, hb m hm, add_zero]
  zero_mem' m _ := zero_mul m
  smul_mem' r {_} ha m hm := by rw [smul_mul_assoc, ha m hm, smul_zero]
theorem leftAnnihilator_def (F : Type*) {A : Type*} [Semiring F] [NonUnitalNonAssocSemiring A]
    [Module F A] [IsScalarTower F A A] (M : Set A) :
    (leftAnnihilator F M : Set A) = {a : A | ∀ m ∈ M, a * m = 0} := by rfl
@[simp] theorem mem_leftAnnihilator_iff {F A : Type*} [Semiring F] [NonUnitalNonAssocSemiring A]
    [Module F A] [IsScalarTower F A A] {M : Set A} {a : A} :
    a ∈ leftAnnihilator F M ↔ ∀ m ∈ M, a * m = 0 := Iff.rfl

/-- The *heart* `H(A)` of an `F`-algebra `A`, defined as the intersection of all nonzero two-sided
ideals of `A` (equal to `⊤ = ⊥` when `A` is a subsingleton). -/
def heart (F A : Type*) [Semiring F] [NonUnitalNonAssocSemiring A] [Module F A] : AlgIdeal F A :=
  sInf {I : AlgIdeal F A | I ≠ ⊥}
theorem heart_def (F A : Type*) [Semiring F] [NonUnitalNonAssocSemiring A] [Module F A] :
    heart F A = sInf {I : AlgIdeal F A | I ≠ ⊥} := by rfl
theorem heart_le_of_ne_bot {F A : Type*} [Semiring F] [NonUnitalNonAssocSemiring A] [Module F A]
    {I : AlgIdeal F A} (hI : I ≠ ⊥) : heart F A ≤ I := by rw [heart_def]; exact sInf_le hI
theorem le_heart_iff {F A : Type*} [Semiring F] [NonUnitalNonAssocSemiring A] [Module F A]
    {J : AlgIdeal F A} : J ≤ heart F A ↔ ∀ I : AlgIdeal F A, I ≠ ⊥ → J ≤ I := by
  rw [heart_def]; exact le_sInf_iff
@[simp] theorem mem_heart_iff {F A : Type*} [Semiring F] [NonUnitalNonAssocSemiring A] [Module F A]
    {x : A} : x ∈ heart F A ↔ ∀ I : AlgIdeal F A, I ≠ ⊥ → x ∈ I := by
  rw [heart_def]; exact AlgIdeal.mem_sInf

/-- An `F`-algebra `A` is *subdirectly irreducible* if its heart `heart F A` is nonzero. -/
def IsSubdirectlyIrreducible (F A : Type*) [Semiring F] [NonUnitalNonAssocSemiring A]
    [Module F A] : Prop := heart F A ≠ ⊥
theorem isSubdirectlyIrreducible_def (F A : Type*) [Semiring F] [NonUnitalNonAssocSemiring A]
    [Module F A] : IsSubdirectlyIrreducible F A = (heart F A ≠ ⊥) := by rfl
@[simp] theorem isSubdirectlyIrreducible_iff {F A : Type*} [Semiring F]
    [NonUnitalNonAssocSemiring A] [Module F A] :
    IsSubdirectlyIrreducible F A ↔ heart F A ≠ ⊥ := Iff.rfl
theorem IsSubdirectlyIrreducible.nontrivial {F A : Type*} [Semiring F]
    [NonUnitalNonAssocSemiring A] [Module F A] (h : IsSubdirectlyIrreducible F A) :
    Nontrivial A := by
  by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
  exact h (Subsingleton.elim (heart F A) ⊥)

/-- An `F`-algebra `A` is subdirectly irreducible with an *idempotent heart* if `heart F A ≠ ⊥` and
`heart F A * heart F A = heart F A`. -/
def HasIdempotentHeart (F A : Type*) [Semiring F] [NonUnitalNonAssocSemiring A] [Module F A] :
    Prop := IsSubdirectlyIrreducible F A ∧ heart F A * heart F A = heart F A
theorem hasIdempotentHeart_def (F A : Type*) [Semiring F] [NonUnitalNonAssocSemiring A]
    [Module F A] :
    HasIdempotentHeart F A =
      (IsSubdirectlyIrreducible F A ∧ heart F A * heart F A = heart F A) := by rfl
@[simp] theorem hasIdempotentHeart_iff {F A : Type*} [Semiring F] [NonUnitalNonAssocSemiring A]
    [Module F A] :
    HasIdempotentHeart F A ↔
      IsSubdirectlyIrreducible F A ∧ heart F A * heart F A = heart F A := Iff.rfl
/-- Every subdirectly irreducible algebra with an idempotent heart is prime. -/
theorem HasIdempotentHeart.isPrimeAlgebra {F A : Type*} [Semiring F]
    [NonUnitalNonAssocSemiring A] [Module F A] (h : HasIdempotentHeart F A) :
    IsPrimeAlgebra F A := by
  rcases h with ⟨hsi, hidem⟩
  refine ⟨hsi.nontrivial, fun I J hI hJ hIJ ↦ hsi ?_⟩
  have hle : heart F A ≤ I * J :=
    hidem.symm.trans_le (AlgIdeal.mul_mono (heart_le_of_ne_bot hI) (heart_le_of_ne_bot hJ))
  exact le_bot_iff.mp (hIJ ▸ hle)

section HeartTransport
variable {F A B : Type*} [CommRing F] [NonUnitalNonAssocRing A] [Module F A]
  [NonUnitalNonAssocRing B] [Module F B]

theorem heart_congr (e : A ≃ₙₐ[F] B) :
    AlgIdeal.mapOrderIso e (heart F A) = heart F B := by
  refine le_antisymm ?_ ?_
  · rw [le_heart_iff]
    intro J hJ
    have hJ' : (AlgIdeal.mapOrderIso e).symm J ≠ ⊥ := fun h0 ↦ hJ <| by
      have h1 := congrArg (AlgIdeal.mapOrderIso e) h0
      rwa [OrderIso.apply_symm_apply, OrderIso.map_bot] at h1
    have hle := (AlgIdeal.mapOrderIso e).monotone (heart_le_of_ne_bot hJ')
    rwa [OrderIso.apply_symm_apply] at hle
  · suffices h : (AlgIdeal.mapOrderIso e).symm (heart F B) ≤ heart F A by
      have hle := (AlgIdeal.mapOrderIso e).monotone h
      rwa [OrderIso.apply_symm_apply] at hle
    rw [le_heart_iff]
    intro I hI
    have hI' : AlgIdeal.mapOrderIso e I ≠ ⊥ := fun h0 ↦ hI <| by
      have h1 := congrArg (AlgIdeal.mapOrderIso e).symm h0
      rwa [OrderIso.symm_apply_apply, OrderIso.map_bot] at h1
    have hle := (AlgIdeal.mapOrderIso e).symm.monotone (heart_le_of_ne_bot hI')
    rwa [OrderIso.symm_apply_apply] at hle

theorem isSubdirectlyIrreducible_congr (e : A ≃ₙₐ[F] B) :
    IsSubdirectlyIrreducible F A ↔ IsSubdirectlyIrreducible F B := by
  rw [isSubdirectlyIrreducible_iff, isSubdirectlyIrreducible_iff, ← heart_congr e]
  refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h, OrderIso.map_bot]
  · have h1 := congrArg (AlgIdeal.mapOrderIso e).symm h
    rwa [OrderIso.symm_apply_apply, OrderIso.map_bot] at h1

theorem hasIdempotentHeart_congr (e : A ≃ₙₐ[F] B) :
    HasIdempotentHeart F A ↔ HasIdempotentHeart F B := by
  rw [hasIdempotentHeart_iff, hasIdempotentHeart_iff, isSubdirectlyIrreducible_congr e]
  refine and_congr_right fun _ ↦ ?_
  rw [← heart_congr e, ← AlgIdeal.mapOrderIso_mul, (AlgIdeal.mapOrderIso e).injective.eq_iff]

end HeartTransport

/-! ### 3. Radical classes, Andrunakievich radical, Baer radical, and quasiregularity -/

/-- Class `ℬ` of subdirectly irreducible algebras with idempotent heart. -/
def InClassB (F A : Type*) [Semiring F] [NonUnitalNonAssocSemiring A] [Module F A] : Prop :=
  HasIdempotentHeart F A
theorem inClassB_def (F A : Type*) [Semiring F] [NonUnitalNonAssocSemiring A] [Module F A] :
    InClassB F A = HasIdempotentHeart F A := by rfl
@[simp] theorem inClassB_iff {F A : Type*} [Semiring F] [NonUnitalNonAssocSemiring A] [Module F A] :
    InClassB F A ↔ HasIdempotentHeart F A := Iff.rfl
theorem inClassB_congr {F A B : Type*} [CommRing F] [NonUnitalNonAssocRing A] [Module F A]
    [NonUnitalNonAssocRing B] [Module F B] (e : A ≃ₙₐ[F] B) :
    InClassB F A ↔ InClassB F B := by rw [inClassB_iff, inClassB_iff, hasIdempotentHeart_congr e]

/-- An ideal `I : AlgIdeal F A` is a `ℬ`-ideal if `A ⧸ I` belongs to `ℬ`. -/
def IsBIdeal {F A : Type*} [CommRing F] [NonUnitalNonAssocRing A] [Module F A]
    (I : AlgIdeal F A) : Prop := InClassB F (A ⧸ I)
theorem isBIdeal_def {F A : Type*} [CommRing F] [NonUnitalNonAssocRing A] [Module F A]
    (I : AlgIdeal F A) : IsBIdeal I = InClassB F (A ⧸ I) := by rfl
@[simp] theorem isBIdeal_iff {F A : Type*} [CommRing F] [NonUnitalNonAssocRing A] [Module F A]
    {I : AlgIdeal F A} : IsBIdeal I ↔ InClassB F (A ⧸ I) := Iff.rfl
theorem IsBIdeal.ne_top {F A : Type*} [CommRing F] [NonUnitalNonAssocRing A] [Module F A]
    {I : AlgIdeal F A} (hI : IsBIdeal I) : I ≠ ⊤ := by
  rw [isBIdeal_iff, inClassB_iff, hasIdempotentHeart_iff] at hI
  exact AlgIdeal.nontrivial_quotient_iff.mp hI.1.nontrivial

/-- A class of Novikov `F`-algebras in universe `v`. -/
abbrev NovikovClass (F : Type u) [Field F] :=
  ∀ (A : Type v) [LeftNovikovRing A] [LeftNovikovAlgebra F A], Prop

/-- Sum `ℛ(A)` of all ideals `I` of `A` belonging to a class `R` of Novikov algebras. -/
def radicalIdeal {F : Type u} [Field F] (R : NovikovClass.{u, v} F) (A : Type v)
    [LeftNovikovRing A] [LeftNovikovAlgebra F A] : AlgIdeal F A :=
  sSup {I : AlgIdeal F A | R ↥I}
theorem radicalIdeal_def {F : Type u} [Field F] (R : NovikovClass.{u, v} F) (A : Type v)
    [LeftNovikovRing A] [LeftNovikovAlgebra F A] :
    radicalIdeal R A = sSup {I : AlgIdeal F A | R ↥I} := by rfl
theorem le_radicalIdeal {F : Type u} [Field F] {R : NovikovClass.{u, v} F} {A : Type v}
    [LeftNovikovRing A] [LeftNovikovAlgebra F A] {I : AlgIdeal F A} (hI : R ↥I) :
    I ≤ radicalIdeal R A := by rw [radicalIdeal_def]; exact le_sSup hI

/-- Kurosh–Amitsur *radical class* on the variety of Novikov `F`-algebras:
(1) closed under surjective homomorphic images, (2) every Novikov algebra contains an `R`-ideal
containing all `R`-ideals of `A`, and (3) `A ⧸ radicalIdeal R A` contains no nonzero `R`-ideals. -/
def IsRadicalClass {F : Type u} [Field F] (R : NovikovClass.{u, v} F) : Prop :=
  (∀ {A B : Type v} [LeftNovikovRing A] [LeftNovikovAlgebra F A]
      [LeftNovikovRing B] [LeftNovikovAlgebra F B] (f : A →ₙₐ[F] B),
      Function.Surjective f → R A → R B) ∧
  (∀ (A : Type v) [LeftNovikovRing A] [LeftNovikovAlgebra F A],
      ∃ I : AlgIdeal F A, R ↥I ∧ ∀ J : AlgIdeal F A, R ↥J → J ≤ I) ∧
  (∀ (A : Type v) [LeftNovikovRing A] [LeftNovikovAlgebra F A]
      (K : AlgIdeal F (A ⧸ radicalIdeal R A)), R ↥K → K = ⊥)
theorem isRadicalClass_def {F : Type u} [Field F] (R : NovikovClass.{u, v} F) :
    IsRadicalClass R =
      ((∀ {A B : Type v} [LeftNovikovRing A] [LeftNovikovAlgebra F A] [LeftNovikovRing B]
          [LeftNovikovAlgebra F B] (f : A →ₙₐ[F] B), Function.Surjective f → R A → R B) ∧
      (∀ (A : Type v) [LeftNovikovRing A] [LeftNovikovAlgebra F A],
          ∃ I : AlgIdeal F A, R ↥I ∧ ∀ J : AlgIdeal F A, R ↥J → J ≤ I) ∧
      (∀ (A : Type v) [LeftNovikovRing A] [LeftNovikovAlgebra F A]
          (K : AlgIdeal F (A ⧸ radicalIdeal R A)), R ↥K → K = ⊥)) := by rfl
@[simp] theorem isRadicalClass_iff {F : Type u} [Field F] {R : NovikovClass.{u, v} F} :
    IsRadicalClass R ↔
      (∀ {A B : Type v} [LeftNovikovRing A] [LeftNovikovAlgebra F A] [LeftNovikovRing B]
          [LeftNovikovAlgebra F B] (f : A →ₙₐ[F] B), Function.Surjective f → R A → R B) ∧
      (∀ (A : Type v) [LeftNovikovRing A] [LeftNovikovAlgebra F A],
          ∃ I : AlgIdeal F A, R ↥I ∧ ∀ J : AlgIdeal F A, R ↥J → J ≤ I) ∧
      (∀ (A : Type v) [LeftNovikovRing A] [LeftNovikovAlgebra F A]
          (K : AlgIdeal F (A ⧸ radicalIdeal R A)), R ↥K → K = ⊥) := Iff.rfl
theorem radicalIdeal_eq_of_largest {F : Type u} [Field F] {R : NovikovClass.{u, v} F}
    {A : Type v} [LeftNovikovRing A] [LeftNovikovAlgebra F A] {I : AlgIdeal F A}
    (hI_mem : R ↥I) (hI_max : ∀ J : AlgIdeal F A, R ↥J → J ≤ I) : radicalIdeal R A = I :=
  le_antisymm (by rw [radicalIdeal_def]; exact sSup_le fun J hJ ↦ hI_max J hJ)
    (le_radicalIdeal hI_mem)
theorem IsRadicalClass.radicalIdeal_mem {F : Type u} [Field F] {R : NovikovClass.{u, v} F}
    (hR : IsRadicalClass R) (A : Type v) [LeftNovikovRing A] [LeftNovikovAlgebra F A] :
    R ↥(radicalIdeal R A) := by
  rw [isRadicalClass_def] at hR; obtain ⟨I, hI_mem, hI_max⟩ := hR.2.1 A
  exact (radicalIdeal_eq_of_largest hI_mem hI_max) ▸ hI_mem

/-- A radical class `R` of Novikov algebras is *hereditary* if `ℛ(I) = I ∩ ℛ(A)` for every ideal
`I` of `A`. -/
def IsHereditaryRadical {F : Type u} [Field F] (R : NovikovClass.{u, v} F) : Prop :=
  IsRadicalClass R ∧ ∀ (A : Type v) [LeftNovikovRing A] [LeftNovikovAlgebra F A]
    (I : AlgIdeal F A), radicalIdeal R ↥I = AlgIdeal.restrict I (radicalIdeal R A)
theorem isHereditaryRadical_def {F : Type u} [Field F] (R : NovikovClass.{u, v} F) :
    IsHereditaryRadical R = (IsRadicalClass R ∧ ∀ (A : Type v) [LeftNovikovRing A]
      [LeftNovikovAlgebra F A] (I : AlgIdeal F A),
      radicalIdeal R ↥I = AlgIdeal.restrict I (radicalIdeal R A)) := by rfl
@[simp] theorem isHereditaryRadical_iff {F : Type u} [Field F] {R : NovikovClass.{u, v} F} :
    IsHereditaryRadical R ↔ IsRadicalClass R ∧ ∀ (A : Type v) [LeftNovikovRing A]
      [LeftNovikovAlgebra F A] (I : AlgIdeal F A),
      radicalIdeal R ↥I = AlgIdeal.restrict I (radicalIdeal R A) := Iff.rfl

/-- The Andrunakievich class `𝒜`: Novikov `F`-algebras admitting no surjective homomorphism onto
any Novikov algebra in `ℬ`. -/
def InAndrunakievichClass (F : Type u) [Field F] (A : Type v) [LeftNovikovRing A]
    [LeftNovikovAlgebra F A] : Prop :=
  ∀ (B : Type v) [LeftNovikovRing B] [LeftNovikovAlgebra F B] (f : A →ₙₐ[F] B),
    Function.Surjective f → ¬ InClassB F B
theorem inAndrunakievichClass_def (F : Type u) [Field F] (A : Type v) [LeftNovikovRing A]
    [LeftNovikovAlgebra F A] : InAndrunakievichClass F A = (∀ (B : Type v) [LeftNovikovRing B]
      [LeftNovikovAlgebra F B] (f : A →ₙₐ[F] B), Function.Surjective f → ¬ InClassB F B) := by rfl
@[simp] theorem inAndrunakievichClass_iff {F : Type u} [Field F] {A : Type v} [LeftNovikovRing A]
    [LeftNovikovAlgebra F A] : InAndrunakievichClass F A ↔ ∀ (B : Type v) [LeftNovikovRing B]
      [LeftNovikovAlgebra F B] (f : A →ₙₐ[F] B), Function.Surjective f → ¬ InClassB F B := Iff.rfl
theorem inAndrunakievichClass_iff_forall_not_isBIdeal {F : Type u} [Field F] {A : Type v}
    [LeftNovikovRing A] [LeftNovikovAlgebra F A] :
    InAndrunakievichClass F A ↔ ∀ I : AlgIdeal F A, ¬ IsBIdeal I := by
  rw [inAndrunakievichClass_def]
  exact ⟨fun h I hI ↦ h (A ⧸ I) (AlgIdeal.Quotient.mk I) (AlgIdeal.Quotient.mk_surjective I)
      (isBIdeal_iff.mp hI), fun h B _ _ f hf hB ↦ h (AlgIdeal.ker f)
      (isBIdeal_iff.mpr ((inClassB_congr (AlgIdeal.quotientKerEquivOfSurjective f hf)).mpr hB))⟩

/-- The *Andrunakievich radical* `𝒜(A)` of a Novikov `F`-algebra `A`. -/
def andrunakievichRadical (F : Type u) [Field F] (A : Type v) [LeftNovikovRing A]
    [LeftNovikovAlgebra F A] : AlgIdeal F A := radicalIdeal (InAndrunakievichClass F) A
theorem andrunakievichRadical_def (F : Type u) [Field F] (A : Type v) [LeftNovikovRing A]
    [LeftNovikovAlgebra F A] :
    andrunakievichRadical F A = radicalIdeal (InAndrunakievichClass F) A := by rfl

/-- The *Baer radical* `B(A)` of a Novikov `F`-algebra `A`, defined as the smallest semiprime
ideal of `A` (`sInf {P : AlgIdeal F A | IsSemiprimeAlgebra F (A ⧸ P)}`). -/
def baerRadical (F A : Type*) [Field F] [LeftNovikovRing A] [LeftNovikovAlgebra F A] :
    AlgIdeal F A := sInf {P : AlgIdeal F A | IsSemiprimeAlgebra F (A ⧸ P)}
theorem baerRadical_def (F A : Type*) [Field F] [LeftNovikovRing A] [LeftNovikovAlgebra F A] :
    baerRadical F A = sInf {P : AlgIdeal F A | IsSemiprimeAlgebra F (A ⧸ P)} := by rfl
theorem baerRadical_le_of_isSemiprime {F A : Type*} [Field F] [LeftNovikovRing A]
    [LeftNovikovAlgebra F A] {P : AlgIdeal F A} (hP : IsSemiprimeAlgebra F (A ⧸ P)) :
    baerRadical F A ≤ P := by rw [baerRadical_def]; exact sInf_le hP
theorem isSemiprimeAlgebra_quotient_iff {F A : Type*} [Field F] [LeftNovikovRing A]
    [LeftNovikovAlgebra F A] {P : AlgIdeal F A} :
    IsSemiprimeAlgebra F (A ⧸ P) ↔ ∀ L : AlgIdeal F A, L * L ≤ P → L ≤ P := by
  rw [isSemiprimeAlgebra_iff]; refine ⟨fun h L hLL ↦ ?_, fun h K hKK ↦ ?_⟩
  · let Lbar := AlgIdeal.map (AlgIdeal.Quotient.mk P) (AlgIdeal.Quotient.mk_surjective P) (P ⊔ L)
    have hcomap : AlgIdeal.comap (AlgIdeal.Quotient.mk P) Lbar = P ⊔ L :=
      AlgIdeal.comap_map_mk_of_le le_sup_left
    have hsq : Lbar * Lbar = ⊥ := by
      rw [AlgIdeal.mul_eq_bot_in_quotient_iff, hcomap, AlgIdeal.mul_le]; intro x hx y hy
      rcases AlgIdeal.mem_sup.mp hx with ⟨p₁, hp₁, l₁, hl₁, rfl⟩
      rcases AlgIdeal.mem_sup.mp hy with ⟨p₂, hp₂, l₂, hl₂, rfl⟩
      rw [add_mul, mul_add, mul_add]
      exact add_mem (add_mem (P.mul_mem_right p₂ hp₁) (P.mul_mem_right l₂ hp₁))
        (add_mem (P.mul_mem_left l₁ hp₂) (hLL (AlgIdeal.mul_mem_mul hl₁ hl₂)))
    have hbot := (AlgIdeal.comapMkOrderIso_eq_bot_iff.mp (h Lbar hsq)).symm.trans hcomap
    exact le_sup_right.trans hbot.symm.le
  · rw [AlgIdeal.mul_eq_bot_in_quotient_iff] at hKK; rw [AlgIdeal.comapMkOrderIso_eq_bot_iff]
    exact le_antisymm (h _ hKK) ((AlgIdeal.comapMkOrderIso P K).2)
/-- The quotient `A ⧸ baerRadical F A` is always a semiprime Novikov algebra. -/
theorem isSemiprimeAlgebra_quotient_baerRadical (F A : Type*) [Field F] [LeftNovikovRing A]
    [LeftNovikovAlgebra F A] : IsSemiprimeAlgebra F (A ⧸ baerRadical F A) := by
  rw [isSemiprimeAlgebra_quotient_iff]; intro L hLL; rw [baerRadical_def] at hLL ⊢
  exact le_sInf fun P hP ↦ (isSemiprimeAlgebra_quotient_iff.mp hP) L (hLL.trans (sInf_le hP))

/-- The *solvable radical* of a Novikov `F`-algebra `A`, defined as the sum of all solvable ideals
of `A`. -/
def solvableRadical (F A : Type*) [Field F] [LeftNovikovRing A] [LeftNovikovAlgebra F A] :
    AlgIdeal F A := sSup {I : AlgIdeal F A | IsSolvable F ↥I}
theorem solvableRadical_def (F A : Type*) [Field F] [LeftNovikovRing A] [LeftNovikovAlgebra F A] :
    solvableRadical F A = sSup {I : AlgIdeal F A | IsSolvable F ↥I} := by rfl

/-! ### 4. Quasiregularity and left nilpotency -/

/-- An element `x : A` is *left quasiregular* if `x + y = y * x` for some `y : A`. -/
def IsLeftQuasiregularElem {A : Type*} [Add A] [Mul A] (x : A) : Prop := ∃ y : A, x + y = y * x
theorem isLeftQuasiregularElem_def {A : Type*} [Add A] [Mul A] (x : A) :
    IsLeftQuasiregularElem x = (∃ y : A, x + y = y * x) := by rfl
@[simp] theorem isLeftQuasiregularElem_iff {A : Type*} [Add A] [Mul A] {x : A} :
    IsLeftQuasiregularElem x ↔ ∃ y : A, x + y = y * x := Iff.rfl

/-- An element `x : A` is *right quasiregular* if `x + y = x * y` for some `y : A`. -/
def IsRightQuasiregularElem {A : Type*} [Add A] [Mul A] (x : A) : Prop := ∃ y : A, x + y = x * y
theorem isRightQuasiregularElem_def {A : Type*} [Add A] [Mul A] (x : A) :
    IsRightQuasiregularElem x = (∃ y : A, x + y = x * y) := by rfl
@[simp] theorem isRightQuasiregularElem_iff {A : Type*} [Add A] [Mul A] {x : A} :
    IsRightQuasiregularElem x ↔ ∃ y : A, x + y = x * y := Iff.rfl

/-- An element `x : A` is *quasiregular* if `x + y = x * y` and `x * y = y * x` for some `y : A`. -/
def IsQuasiregularElem {A : Type*} [Add A] [Mul A] (x : A) : Prop :=
  ∃ y : A, x + y = x * y ∧ x * y = y * x
theorem isQuasiregularElem_def {A : Type*} [Add A] [Mul A] (x : A) :
    IsQuasiregularElem x = (∃ y : A, x + y = x * y ∧ x * y = y * x) := by rfl
@[simp] theorem isQuasiregularElem_iff {A : Type*} [Add A] [Mul A] {x : A} :
    IsQuasiregularElem x ↔ ∃ y : A, x + y = x * y ∧ x * y = y * x := Iff.rfl

/-- An algebra `A` is *left quasiregular* if every element of `A` is left quasiregular. -/
def IsLeftQuasiregularAlgebra (A : Type*) [Add A] [Mul A] : Prop :=
  ∀ x : A, IsLeftQuasiregularElem x
theorem isLeftQuasiregularAlgebra_def (A : Type*) [Add A] [Mul A] :
    IsLeftQuasiregularAlgebra A = (∀ x : A, IsLeftQuasiregularElem x) := by rfl
@[simp] theorem isLeftQuasiregularAlgebra_iff {A : Type*} [Add A] [Mul A] :
    IsLeftQuasiregularAlgebra A ↔ ∀ x : A, IsLeftQuasiregularElem x := Iff.rfl

/-- An algebra `A` is *right quasiregular* if every element of `A` is right quasiregular. -/
def IsRightQuasiregularAlgebra (A : Type*) [Add A] [Mul A] : Prop :=
  ∀ x : A, IsRightQuasiregularElem x
theorem isRightQuasiregularAlgebra_def (A : Type*) [Add A] [Mul A] :
    IsRightQuasiregularAlgebra A = (∀ x : A, IsRightQuasiregularElem x) := by rfl
@[simp] theorem isRightQuasiregularAlgebra_iff {A : Type*} [Add A] [Mul A] :
    IsRightQuasiregularAlgebra A ↔ ∀ x : A, IsRightQuasiregularElem x := Iff.rfl

/-- An algebra `A` is *quasiregular* if every element of `A` is quasiregular. -/
def IsQuasiregularAlgebra (A : Type*) [Add A] [Mul A] : Prop := ∀ x : A, IsQuasiregularElem x
theorem isQuasiregularAlgebra_def (A : Type*) [Add A] [Mul A] :
    IsQuasiregularAlgebra A = (∀ x : A, IsQuasiregularElem x) := by rfl
@[simp] theorem isQuasiregularAlgebra_iff {A : Type*} [Add A] [Mul A] :
    IsQuasiregularAlgebra A ↔ ∀ x : A, IsQuasiregularElem x := Iff.rfl

/-- Left powers of an `F`-algebra `A`: `leftPower F A 1 = ⊤` and
`leftPower F A (k + 1) = mulSubmodule F ⊤ (leftPower F A k)` for `k ≥ 1`. -/
def leftPower (F A : Type*) [CommSemiring F] [NonUnitalNonAssocSemiring A] [Module F A] :
    ℕ → Submodule F A
  | 0 => ⊤
  | 1 => ⊤
  | k + 2 => mulSubmodule F ⊤ (leftPower F A (k + 1))

@[simp] theorem leftPower_zero (F A : Type*) [CommSemiring F] [NonUnitalNonAssocSemiring A]
    [Module F A] : leftPower F A 0 = ⊤ := by rw [leftPower]
@[simp] theorem leftPower_one (F A : Type*) [CommSemiring F] [NonUnitalNonAssocSemiring A]
    [Module F A] : leftPower F A 1 = ⊤ := by rw [leftPower]
@[simp] theorem leftPower_succ (F A : Type*) [CommSemiring F] [NonUnitalNonAssocSemiring A]
    [Module F A] {k : ℕ} (hk : 1 ≤ k) :
    leftPower F A (k + 1) = mulSubmodule F ⊤ (leftPower F A k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [leftPower]

/-- A non-associative `F`-algebra `A` is *left-nilpotent* if `leftPower F A k = ⊥` for some
`k ≥ 1`. -/
def IsLeftNilpotent (F A : Type*) [CommSemiring F] [NonUnitalNonAssocSemiring A] [Module F A] :
    Prop := ∃ k ≥ 1, leftPower F A k = ⊥
theorem isLeftNilpotent_def (F A : Type*) [CommSemiring F] [NonUnitalNonAssocSemiring A]
    [Module F A] : IsLeftNilpotent F A = (∃ k ≥ 1, leftPower F A k = ⊥) := by rfl
@[simp] theorem isLeftNilpotent_iff {F A : Type*} [CommSemiring F] [NonUnitalNonAssocSemiring A]
    [Module F A] : IsLeftNilpotent F A ↔ ∃ k ≥ 1, leftPower F A k = ⊥ := Iff.rfl

end Papers.arxiv_2212_13358
