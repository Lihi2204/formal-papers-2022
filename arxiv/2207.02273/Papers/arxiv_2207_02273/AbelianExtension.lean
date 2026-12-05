module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apurba Das, "A cohomological study of
   modified Rota-Baxter algebras", arXiv:2207.02273, https://arxiv.org/abs/2207.02273. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_02273.Cohomology
public import Mathlib.Algebra.DualNumber

import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Abelian Extensions of Modified Rota–Baxter Algebras

This module formalizes Section 5 ("Abelian extensions of modified Rota-Baxter algebras") of
Apurba Das, *A cohomological study of modified Rota-Baxter algebras* (`arXiv:2207.02273v1`),
under standard Lean axioms:

1. **Trivial-multiplication algebra (`TrivialMulAlgebra`)**: any $k$-module $M$ equipped with
   zero multiplication and an endomorphism $S : M \to_k M$ forms a modified Rota–Baxter algebra
   $(M, S)$ of arbitrary weight $\kappa$.
2. **Abelian extensions and isomorphisms (`AbelianExtension`, `AbelianExtension.Iso`)**: short
   exact sequences $0 \to (M, S) \xrightarrow{i} (E, U) \xrightarrow{\pi} (A, R) \to 0$ of
   modified Rota–Baxter algebras of weight $\kappa$, together with their isomorphisms.
3. **Section-induced bimodule (`AbelianExtension.inducedBimodule`)**: over a field $k$, every
   abelian extension admits a $k$-linear section $s : A \to_k E$ of $\pi$, and the induced
   $A$-bimodule structure on $(M, S)$ is independent of the choice of section and invariant under
   extension isomorphism.
4. **Classification theorem (`Ext`, `upsilon`, `omega`, `extEquivHmRBA`)**: construction of the
   twisted semidirect extension $(A \oplus_\chi M, R_\Phi)$ from a $2$-cocycle, the section
   $2$-cocycle $(\chi^s, \Phi^s)$ from an extension, and the canonical bijection
   $\mathrm{Ext}((A, R), (M, S)) \simeq H^2_{\mathrm{mRBA}}((A, R), (M, S))$.
5. **Non-split abelian extension benchmark on `DualNumber ℚ`**: explicit witness
   $0 \to (\mathbb{Q}, 0) \to (\mathbb{Q}[\varepsilon], \mathrm{dualEpsOp}) \to (\mathbb{Q}, 0)
   \to 0$ with nonzero cohomology class in $H^2_{\mathrm{mRBA}}$, non-isomorphic to the split
   extension $(\mathbb{Q}[\varepsilon], 0)$, yielding nontriviality of both $\mathrm{Ext}$ and
   $H^2_{\mathrm{mRBA}}$.

## Source correspondence

- `main.tex` (`arXiv:2207.02273v1`), Section 5 (lines 825–914):
  - Trivial-multiplication algebra (line 830): `TrivialMulAlgebra`, `trivialMulOp`.
  - Definition (lines 832–848, diagrams `\label{diag}` and `\label{diag2}`): `AbelianExtension`,
    `AbelianExtension.Iso` (interpreting the lower-middle `(E, U)` in `\label{diag2}` line 845
    as `(E', U')`).
  - Induced bimodule (lines 850–853): `AbelianExtension.sectionBimodule`,
    `AbelianExtension.sectionBimodule_eq_of_sections`, `AbelianExtension.exists_section`,
    `AbelianExtension.inducedBimodule`, `AbelianExtension.inducedBimodule_eq_of_section`,
    `AbelianExtensionWithBimodule`, `Ext`.
  - Classification theorem (lines 854–914, diagram at lines 868–872): `TwistedSemidirect`,
    `twistedOp`, `twistedExtension`, `twistedExtensionWithBimodule`, `upsilon`, `sectionChi`,
    `sectionPhi`, `sectionCocycle`, `omega`, `extEquivHmRBA` (correcting minor typographical slips
    in the display formulas: `u · a` to `u · b` at line 861, `u - \theta(a)` to `u + \theta(a)`
    at line 883, and `U` to `U'` at lines 909–910).
-/

public section

namespace Papers.arxiv_2207_02273

universe u v w

section TrivialMultiplicationAlgebra

/-- Carrier equipping a $k$-module $M$ with the trivial associative multiplication
$u \cdot v = 0$. -/
@[ext]
structure TrivialMulAlgebra (M : Type w) : Type w where
  /-- Underlying element in $M$. -/
  val : M

namespace TrivialMulAlgebra

variable {M : Type w} [AddCommGroup M]

instance instAddCommGroup : AddCommGroup (TrivialMulAlgebra M) where
  add x y := ⟨x.val + y.val⟩; zero := ⟨0⟩; neg x := ⟨-x.val⟩; sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩; zsmul z x := ⟨z • x.val⟩
  add_assoc _ _ _ := congrArg mk (add_assoc _ _ _); zero_add _ := congrArg mk (zero_add _)
  add_zero _ := congrArg mk (add_zero _); neg_add_cancel _ := congrArg mk (neg_add_cancel _)
  add_comm _ _ := congrArg mk (add_comm _ _)
  sub_eq_add_neg _ _ := congrArg mk (sub_eq_add_neg _ _)
  nsmul_zero _ := congrArg mk (zero_nsmul _); nsmul_succ _ _ := congrArg mk (succ_nsmul _ _)
  zsmul_zero' _ := congrArg mk (zero_zsmul _)
  zsmul_succ' _ _ := congrArg mk (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := congrArg mk (SubNegMonoid.zsmul_neg' _ _)

instance instNonUnitalRing : NonUnitalRing (TrivialMulAlgebra M) where
  __ := instAddCommGroup; mul _ _ := ⟨0⟩
  left_distrib _ _ _ := congrArg mk (add_zero (0 : M)).symm
  right_distrib _ _ _ := congrArg mk (add_zero (0 : M)).symm
  zero_mul _ := rfl; mul_zero _ := rfl; mul_assoc _ _ _ := rfl

instance instModule {k : Type u} [Semiring k] [Module k M] : Module k (TrivialMulAlgebra M) where
  smul c x := ⟨c • x.val⟩
  one_smul _ := congrArg mk (one_smul _ _); mul_smul _ _ _ := congrArg mk (mul_smul _ _ _)
  smul_zero _ := congrArg mk (smul_zero _); smul_add _ _ _ := congrArg mk (smul_add _ _ _)
  add_smul c d x := congrArg mk (add_smul c d x.val); zero_smul _ := congrArg mk (zero_smul _ _)

instance instIsScalarTower {k : Type u} [Semiring k] [Module k M] :
    IsScalarTower k (TrivialMulAlgebra M) (TrivialMulAlgebra M) where
  smul_assoc _ _ _ := congrArg mk (smul_zero _).symm

instance instSMulCommClass {k : Type u} [Semiring k] [Module k M] :
    SMulCommClass k (TrivialMulAlgebra M) (TrivialMulAlgebra M) where
  smul_comm _ _ _ := congrArg mk (smul_zero _)

@[simp, grind =] lemma val_zero : (0 : TrivialMulAlgebra M).val = 0 := rfl
@[simp, grind =] lemma val_add (x y : TrivialMulAlgebra M) : (x + y).val = x.val + y.val := rfl
@[simp, grind =] lemma val_neg (x : TrivialMulAlgebra M) : (-x).val = -x.val := rfl
@[simp, grind =] lemma val_sub (x y : TrivialMulAlgebra M) : (x - y).val = x.val - y.val := rfl
@[simp, grind =] lemma val_smul {k : Type u} [Semiring k] [Module k M] (c : k)
    (x : TrivialMulAlgebra M) : (c • x).val = c • x.val := rfl
@[simp, grind =] lemma mul_eq_zero (x y : TrivialMulAlgebra M) : x * y = 0 := rfl

end TrivialMulAlgebra

/-- Canonical $k$-linear equivalence $M \simeq_k \mathrm{TrivialMulAlgebra}\,M$. -/
@[expose] def toTrivialMul (k : Type u) (M : Type w) [Semiring k] [AddCommGroup M] [Module k M] :
    M ≃ₗ[k] TrivialMulAlgebra M where
  toFun := TrivialMulAlgebra.mk; invFun := TrivialMulAlgebra.val
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

lemma toTrivialMul_val {k : Type u} {M : Type w} [Semiring k] [AddCommGroup M] [Module k M]
    (u : M) : (toTrivialMul k M u).val = u := rfl
lemma toTrivialMul_symm_apply {k : Type u} {M : Type w}
    [Semiring k] [AddCommGroup M] [Module k M] (x : TrivialMulAlgebra M) :
    (toTrivialMul k M).symm x = x.val := rfl

/-- Any $k$-linear endomorphism $S : M \to_k M$ defines a modified Rota–Baxter operator of
arbitrary weight $\kappa$ on `TrivialMulAlgebra M`. -/
@[expose] def trivialMulOp {k : Type u} {M : Type w} [CommSemiring k] [AddCommGroup M]
    [Module k M] (κ : k) (S : M →ₗ[k] M) : ModifiedRotaBaxterOp κ (TrivialMulAlgebra M) :=
  ModifiedRotaBaxterOp.ofIsModifiedRotaBaxterOp
    ((toTrivialMul k M).toLinearMap.comp (S.comp (toTrivialMul k M).symm.toLinearMap))
    (fun _ _ ↦ by simp)

lemma trivialMulOp_def {k : Type u} {M : Type w} [CommSemiring k] [AddCommGroup M] [Module k M]
    (κ : k) (S : M →ₗ[k] M) :
    trivialMulOp κ S = ModifiedRotaBaxterOp.ofIsModifiedRotaBaxterOp
      ((toTrivialMul k M).toLinearMap.comp (S.comp (toTrivialMul k M).symm.toLinearMap))
      (fun _ _ ↦ by simp) := rfl

@[simp, grind =] lemma trivialMulOp_toTrivialMul {k : Type u} {M : Type w}
    [CommSemiring k] [AddCommGroup M] [Module k M] (κ : k) (S : M →ₗ[k] M) (u : M) :
    trivialMulOp κ S (toTrivialMul k M u) = toTrivialMul k M (S u) := rfl

@[simp, grind =] lemma toTrivialMul_symm_trivialMulOp {k : Type u} {M : Type w}
    [CommSemiring k] [AddCommGroup M] [Module k M]
    (κ : k) (S : M →ₗ[k] M) (x : TrivialMulAlgebra M) :
    (toTrivialMul k M).symm (trivialMulOp κ S x) = S ((toTrivialMul k M).symm x) := rfl

end TrivialMultiplicationAlgebra

section AbelianExtensions

/-- An abelian extension of $(A, R)$ of weight $\kappa$ by $(M, S)$ is a short exact sequence
$0 \to (M, S) \xrightarrow{i} (E, U) \xrightarrow{\pi} (A, R) \to 0$ of modified Rota–Baxter
algebras of weight $\kappa$, where $M$ carries the trivial multiplication. -/
structure AbelianExtension {k : Type u} {A : Type v} {M : Type w}
    [CommRing k] [NonUnitalRing A] [Module k A] [AddCommGroup M] [Module k M]
    {κ : k} (R : ModifiedRotaBaxterOp κ A) (S : M →ₗ[k] M) : Type (max u v w + 1) where
  /-- Underlying non-unital associative $k$-algebra carrier $E$. -/
  E : Type (max v w)
  /-- Non-unital ring instance on $E$. -/
  [ringE : NonUnitalRing E]
  /-- $k$-module instance on $E$. -/
  [moduleE : Module k E]
  [isScalarTowerE : IsScalarTower k E E]
  [smulCommClassE : SMulCommClass k E E]
  /-- Modified Rota–Baxter operator $U : E \to_k E$ of weight $\kappa$. -/
  U : ModifiedRotaBaxterOp κ E
  /-- Injective modified Rota–Baxter morphism $i : (M, S) \to (E, U)$. -/
  i : ModifiedRotaBaxterHom (trivialMulOp κ S).toLinearMap U.toLinearMap
  /-- Surjective modified Rota–Baxter morphism $\pi : (E, U) \to (A, R)$. -/
  π : ModifiedRotaBaxterHom U.toLinearMap R.toLinearMap
  /-- Injectivity of $i$. -/
  i_injective : Function.Injective i
  /-- Surjectivity of $\pi$. -/
  π_surjective : Function.Surjective π
  /-- Exactness $\mathrm{im}(i) = \ker(\pi)$. -/
  exact : Function.Exact i π

namespace AbelianExtension

section BasicAPI

variable {k : Type u} {A : Type v} {M : Type w}
  [CommRing k] [NonUnitalRing A] [Module k A] [AddCommGroup M] [Module k M]
  {κ : k} {R : ModifiedRotaBaxterOp κ A} {S : M →ₗ[k] M}

instance instNonUnitalRingE (ext : AbelianExtension R S) : NonUnitalRing ext.E := ext.ringE
instance instModuleE (ext : AbelianExtension R S) : Module k ext.E := ext.moduleE
instance instIsScalarTowerE (ext : AbelianExtension R S) :
    IsScalarTower k ext.E ext.E := ext.isScalarTowerE
instance instSMulCommClassE (ext : AbelianExtension R S) :
    SMulCommClass k ext.E ext.E := ext.smulCommClassE

@[simp, grind =] lemma pi_comp_i (ext : AbelianExtension R S) (u : TrivialMulAlgebra M) :
    ext.π (ext.i u) = 0 := (ext.exact (ext.i u)).mpr ⟨u, rfl⟩

lemma U_comp_i (ext : AbelianExtension R S) (u : TrivialMulAlgebra M) :
    ext.U (ext.i u) = ext.i (trivialMulOp κ S u) := ext.i.map_op u

lemma range_i_eq_ker_pi (ext : AbelianExtension R S) :
    LinearMap.range ext.i.toLinearMap = LinearMap.ker ext.π.toLinearMap := by
  ext x; simp only [LinearMap.mem_range, ModifiedRotaBaxterHom.toLinearMap_apply,
    LinearMap.mem_ker]; exact (ext.exact x).symm

/-- Linear inclusion $M \to_k E$ obtained by composing `ext.i` with `toTrivialMul k M`. -/
def inc (ext : AbelianExtension R S) : M →ₗ[k] ext.E :=
  ext.i.toLinearMap.comp (toTrivialMul k M).toLinearMap

lemma inc_def (ext : AbelianExtension R S) :
    ext.inc = ext.i.toLinearMap.comp (toTrivialMul k M).toLinearMap := by rfl
lemma inc_apply (ext : AbelianExtension R S) (u : M) :
    ext.inc u = ext.i (toTrivialMul k M u) := by rfl
lemma inc_injective (ext : AbelianExtension R S) : Function.Injective ext.inc :=
  ext.i_injective.comp (toTrivialMul k M).injective

@[simp, grind =] lemma pi_inc (ext : AbelianExtension R S) (u : M) :
    ext.π (ext.inc u) = 0 := ext.pi_comp_i (toTrivialMul k M u)
@[simp, grind =] lemma U_inc (ext : AbelianExtension R S) (u : M) :
    ext.U (ext.inc u) = ext.inc (S u) := by
  rw [inc_apply, ext.U_comp_i, trivialMulOp_toTrivialMul, inc_apply]
@[simp, grind =] lemma inc_mul_inc (ext : AbelianExtension R S) (u v : M) :
    ext.inc u * ext.inc v = 0 := by
  rw [inc_apply, inc_apply, ← map_mul, TrivialMulAlgebra.mul_eq_zero, map_zero]

lemma exact_inc (ext : AbelianExtension R S) (x : ext.E) :
    ext.π x = 0 ↔ ∃ u : M, ext.inc u = x :=
  (ext.exact x).trans ⟨fun ⟨t, ht⟩ ↦ ⟨t.val, ht⟩, fun ⟨u, hu⟩ ↦ ⟨⟨u⟩, hu⟩⟩

/-- Canonical $k$-linear isomorphism $M \simeq_k \ker(\pi)$ induced by `ext.i`. -/
noncomputable def iEquivKer (ext : AbelianExtension R S) :
    M ≃ₗ[k] LinearMap.ker ext.π.toLinearMap :=
  LinearEquiv.ofBijective (ext.inc.codRestrict (LinearMap.ker ext.π.toLinearMap) ext.pi_inc)
    ⟨fun _ _ h ↦ ext.inc_injective (congrArg Subtype.val h),
     fun ⟨x, hx⟩ ↦ by obtain ⟨u, hu⟩ := (ext.exact_inc x).mp hx; exact ⟨u, Subtype.ext hu⟩⟩

@[simp, grind =] lemma iEquivKer_apply (ext : AbelianExtension R S) (u : M) :
    (ext.iEquivKer u : ext.E) = ext.inc u := by rfl

/-- Unique preimage in $M$ of an element $x \in \ker(\pi) \subseteq E$. -/
noncomputable def retract (ext : AbelianExtension R S) (x : ext.E) (hx : ext.π x = 0) : M :=
  ext.iEquivKer.symm ⟨x, hx⟩

lemma retract_def (ext : AbelianExtension R S) (x : ext.E) (hx : ext.π x = 0) :
    ext.retract x hx = ext.iEquivKer.symm ⟨x, hx⟩ := by rfl

@[simp, grind =] lemma inc_retract (ext : AbelianExtension R S) (x : ext.E) (hx : ext.π x = 0) :
    ext.inc (ext.retract x hx) = x :=
  congrArg Subtype.val (ext.iEquivKer.apply_symm_apply ⟨x, hx⟩)

@[simp, grind =] lemma retract_inc (ext : AbelianExtension R S) (u : M) :
    ext.retract (ext.inc u) (ext.pi_inc u) = u :=
  ext.inc_injective (ext.inc_retract (ext.inc u) (ext.pi_inc u))

lemma retract_eq_iff (ext : AbelianExtension R S) (x : ext.E) (hx : ext.π x = 0) (u : M) :
    ext.retract x hx = u ↔ ext.inc u = x :=
  ⟨fun h ↦ by rw [← h, ext.inc_retract], fun h ↦ ext.inc_injective (by rw [ext.inc_retract, h])⟩

@[simp, grind =] lemma retract_zero (ext : AbelianExtension R S) :
    ext.retract 0 (map_zero ext.π) = 0 := (ext.retract_eq_iff 0 _ 0).mpr (map_zero ext.inc)

end BasicAPI

/-- An isomorphism of abelian extensions between $(E, U)$ and $(E', U')$ is an isomorphism
$\varphi : (E, U) \xrightarrow{\sim} (E', U')$ of modified Rota–Baxter algebras satisfying
$\varphi \circ i = i'$ and $\pi' \circ \varphi = \pi$. -/
structure Iso {k : Type u} {A : Type v} {M : Type w}
    [CommRing k] [NonUnitalRing A] [Module k A] [AddCommGroup M] [Module k M]
    {κ : k} {R : ModifiedRotaBaxterOp κ A} {S : M →ₗ[k] M}
    (ext₁ ext₂ : AbelianExtension R S) where
  /-- Underlying isomorphism of modified Rota–Baxter algebras
  $\varphi : (E, U) \simeq (E', U')$. -/
  equiv : ModifiedRotaBaxterEquiv ext₁.U.toLinearMap ext₂.U.toLinearMap
  /-- Commutation with the inclusions: $\varphi \circ i = i'$. -/
  comp_i : ∀ u : TrivialMulAlgebra M, equiv (ext₁.i u) = ext₂.i u
  /-- Commutation with the projections: $\pi' \circ \varphi = \pi$. -/
  pi_comp : ∀ x : ext₁.E, ext₂.π (equiv x) = ext₁.π x

namespace Iso

variable {k : Type u} {A : Type v} {M : Type w}
  [CommRing k] [NonUnitalRing A] [Module k A] [AddCommGroup M] [Module k M]
  {κ : k} {R : ModifiedRotaBaxterOp κ A} {S : M →ₗ[k] M}

@[ext] theorem ext {ext₁ ext₂ : AbelianExtension R S} {φ ψ : Iso ext₁ ext₂}
    (h : ∀ x : ext₁.E, φ.equiv x = ψ.equiv x) : φ = ψ := by
  cases φ; cases ψ; congr 1; exact ModifiedRotaBaxterEquiv.ext h

@[simp, grind =] lemma comp_inc {ext₁ ext₂ : AbelianExtension R S} (φ : Iso ext₁ ext₂) (u : M) :
    φ.equiv (ext₁.inc u) = ext₂.inc u := φ.comp_i (toTrivialMul k M u)

@[simp, grind =] lemma retract_equiv {ext₁ ext₂ : AbelianExtension R S} (φ : Iso ext₁ ext₂)
    (x : ext₁.E) (hx : ext₁.π x = 0) :
    ext₂.retract (φ.equiv x) (by rw [φ.pi_comp, hx]) = ext₁.retract x hx :=
  ext₂.inc_injective (by rw [inc_retract, ← comp_inc φ, inc_retract])

/-- Reflexive isomorphism of an abelian extension. -/
def refl (ext : AbelianExtension R S) : Iso ext ext where
  equiv := ModifiedRotaBaxterEquiv.refl ext.U.toLinearMap; comp_i _ := rfl; pi_comp _ := rfl

@[simp, grind =] lemma refl_apply (ext : AbelianExtension R S) (x : ext.E) :
    (refl ext).equiv x = x := by rfl

/-- Inverse of an isomorphism of abelian extensions. -/
def symm {ext₁ ext₂ : AbelianExtension R S} (φ : Iso ext₁ ext₂) : Iso ext₂ ext₁ where
  equiv := φ.equiv.symm
  comp_i u := φ.equiv.injective (by
    simp only [ModifiedRotaBaxterEquiv.toLinearEquiv_apply, φ.equiv.apply_symm_apply, φ.comp_i])
  pi_comp y := by rw [← φ.pi_comp (φ.equiv.symm y), φ.equiv.apply_symm_apply]

@[simp, grind =] lemma symm_apply {ext₁ ext₂ : AbelianExtension R S} (φ : Iso ext₁ ext₂)
    (y : ext₂.E) : φ.symm.equiv y = φ.equiv.symm y := by rfl

/-- Composition (transitivity) of isomorphisms of abelian extensions. -/
def trans {ext₁ ext₂ ext₃ : AbelianExtension R S}
    (φ : Iso ext₁ ext₂) (ψ : Iso ext₂ ext₃) : Iso ext₁ ext₃ where
  equiv := φ.equiv.trans ψ.equiv
  comp_i u := by simp only [ModifiedRotaBaxterEquiv.trans_apply, φ.comp_i, ψ.comp_i]
  pi_comp x := by simp only [ModifiedRotaBaxterEquiv.trans_apply, ψ.pi_comp, φ.pi_comp]

@[simp, grind =] lemma trans_apply {ext₁ ext₂ ext₃ : AbelianExtension R S}
    (φ : Iso ext₁ ext₂) (ψ : Iso ext₂ ext₃) (x : ext₁.E) :
    (φ.trans ψ).equiv x = ψ.equiv (φ.equiv x) := by rfl

/-- Isomorphism of abelian extensions is an equivalence relation. -/
theorem equivalence (R : ModifiedRotaBaxterOp κ A) (S : M →ₗ[k] M) :
    Equivalence (fun ext₁ ext₂ : AbelianExtension R S ↦ Nonempty (Iso ext₁ ext₂)) where
  refl ext := ⟨refl ext⟩; symm := fun ⟨φ⟩ ↦ ⟨φ.symm⟩; trans := fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩

end Iso

section InducedBimodule

section ArbitraryRing

variable {k : Type u} {A : Type v} {M : Type w}
  [CommRing k] [NonUnitalRing A] [Module k A] [AddCommGroup M] [Module k M]
  {κ : k} {R : ModifiedRotaBaxterOp κ A} {S : M →ₗ[k] M}

private lemma pi_section_mul_inc (ext : AbelianExtension R S) (s : A →ₗ[k] ext.E) (a : A)
    (u : M) : ext.π (s a * ext.inc u) = 0 := by rw [map_mul, ext.pi_inc, mul_zero]

private lemma pi_inc_mul_section (ext : AbelianExtension R S) (s : A →ₗ[k] ext.E) (u : M)
    (a : A) : ext.π (ext.inc u * s a) = 0 := by rw [map_mul, ext.pi_inc, zero_mul]

private lemma pi_section_mul_sub (ext : AbelianExtension R S) (s : A →ₗ[k] ext.E)
    (hs : ext.π.toLinearMap.comp s = LinearMap.id) (a b : A) :
    ext.π (s a * s b - s (a * b)) = 0 := by
  have hpi (x : A) : ext.π (s x) = x := LinearMap.congr_fun hs x
  rw [map_sub, map_mul, hpi, hpi, hpi, sub_self]

private lemma pi_U_section_sub (ext : AbelianExtension R S) (s : A →ₗ[k] ext.E)
    (hs : ext.π.toLinearMap.comp s = LinearMap.id) (a : A) :
    ext.π (ext.U (s a) - s (R a)) = 0 := by
  have hpi (x : A) : ext.π (s x) = x := LinearMap.congr_fun hs x
  rw [map_sub, ← ModifiedRotaBaxterOp.toLinearMap_apply ext.U, ← ext.π.map_op,
    ModifiedRotaBaxterOp.toLinearMap_apply, hpi, hpi, sub_self]

private lemma exists_section_mul_eq (ext : AbelianExtension R S) (s : A →ₗ[k] ext.E)
    (hs : ext.π.toLinearMap.comp s = LinearMap.id) (a₁ a₂ : A) :
    ∃ w : M, s (a₁ * a₂) = s a₁ * s a₂ + ext.inc w := by
  obtain ⟨w, hw⟩ := (ext.exact_inc _).mp (by
    rw [← neg_eq_zero, ← map_neg, neg_sub]; exact pi_section_mul_sub ext s hs a₁ a₂)
  exact ⟨w, (eq_add_of_sub_eq hw.symm).trans (add_comm _ _)⟩

private lemma exists_U_section_eq (ext : AbelianExtension R S) (s : A →ₗ[k] ext.E)
    (hs : ext.π.toLinearMap.comp s = LinearMap.id) (a : A) :
    ∃ w : M, ext.U (s a) = s (R a) + ext.inc w := by
  obtain ⟨w, hw⟩ := (ext.exact_inc _).mp (pi_U_section_sub ext s hs a)
  exact ⟨w, (eq_add_of_sub_eq hw.symm).trans (add_comm _ _)⟩

/-- Left $A$-action on $M$ induced by a $k$-linear section $s : A \to_k E$ of $\pi$:
$a \cdot_s u = i^{-1}(s(a) \cdot_E i(u))$. -/
noncomputable def sectionLsmul (ext : AbelianExtension R S) (s : A →ₗ[k] ext.E) :
    A →ₗ[k] M →ₗ[k] M :=
  LinearMap.mk₂ k (fun a u ↦ ext.retract (s a * ext.inc u) (pi_section_mul_inc ext s a u))
    (fun _ _ _ ↦ ext.inc_injective (by simp [add_mul]))
    (fun _ _ _ ↦ ext.inc_injective (by simp [smul_mul_assoc]))
    (fun _ _ _ ↦ ext.inc_injective (by simp [mul_add]))
    (fun _ _ _ ↦ ext.inc_injective (by simp [mul_smul_comm]))

@[simp, grind =] lemma inc_sectionLsmul (ext : AbelianExtension R S) (s : A →ₗ[k] ext.E)
    (a : A) (u : M) : ext.inc (ext.sectionLsmul s a u) = s a * ext.inc u := ext.inc_retract _ _

/-- Right $A$-action on $M$ induced by a $k$-linear section $s : A \to_k E$ of $\pi$:
$u \cdot_s a = i^{-1}(i(u) \cdot_E s(a))$. -/
noncomputable def sectionRsmul (ext : AbelianExtension R S) (s : A →ₗ[k] ext.E) :
    M →ₗ[k] A →ₗ[k] M :=
  LinearMap.mk₂ k (fun u a ↦ ext.retract (ext.inc u * s a) (pi_inc_mul_section ext s u a))
    (fun _ _ _ ↦ ext.inc_injective (by simp [add_mul]))
    (fun _ _ _ ↦ ext.inc_injective (by simp [smul_mul_assoc]))
    (fun _ _ _ ↦ ext.inc_injective (by simp [mul_add]))
    (fun _ _ _ ↦ ext.inc_injective (by simp [mul_smul_comm]))

@[simp, grind =] lemma inc_sectionRsmul (ext : AbelianExtension R S) (s : A →ₗ[k] ext.E)
    (u : M) (a : A) : ext.inc (ext.sectionRsmul s u a) = ext.inc u * s a := ext.inc_retract _ _

/-- Modified Rota–Baxter bimodule structure on $(M, S)$ over $(A, R)$ induced by a section $s$ of
$\pi$. -/
noncomputable def sectionBimodule (ext : AbelianExtension R S) (s : A →ₗ[k] ext.E)
    (hs : ext.π.toLinearMap.comp s = LinearMap.id) :
    ModifiedRotaBaxterBimodule κ R.toLinearMap M where
  lsmul := ext.sectionLsmul s; rsmul := ext.sectionRsmul s; op := S
  lsmul_mul' a₁ a₂ u := ext.inc_injective (by
    obtain ⟨_, hs_eq⟩ := exists_section_mul_eq ext s hs a₁ a₂
    simp only [inc_sectionLsmul, hs_eq, add_mul, ext.inc_mul_inc, add_zero, mul_assoc])
  rsmul_lsmul' _ _ _ := ext.inc_injective (by simp [mul_assoc])
  rsmul_mul' u a₁ a₂ := ext.inc_injective (by
    obtain ⟨_, hs_eq⟩ := exists_section_mul_eq ext s hs a₁ a₂
    simp only [inc_sectionRsmul, hs_eq, mul_add, ext.inc_mul_inc, add_zero, mul_assoc])
  lsmul_op_eq' a u := ext.inc_injective (by
    obtain ⟨_, hU⟩ := exists_U_section_eq ext s hs a
    have h1 : ext.U (s a) * ext.inc u = ext.inc (ext.sectionLsmul s (R.toLinearMap a) u) := by
      rw [hU, add_mul, ext.inc_mul_inc, add_zero, inc_sectionLsmul]; rfl
    have h2 : ext.U (s a) * ext.U (ext.inc u) =
        ext.inc (ext.sectionLsmul s (R.toLinearMap a) (S u)) := by
      rw [hU, ext.U_inc, add_mul, ext.inc_mul_inc, add_zero, inc_sectionLsmul]; rfl
    rw [← h2, ext.U.map_mul_map, h1, ext.U_inc, ← inc_sectionLsmul ext s a (S u),
      ← inc_sectionLsmul ext s a u]
    simp only [map_add, map_smul, ext.U_inc])
  op_rsmul_eq' u a := ext.inc_injective (by
    obtain ⟨_, hU⟩ := exists_U_section_eq ext s hs a
    have h1 : ext.inc u * ext.U (s a) = ext.inc (ext.sectionRsmul s u (R.toLinearMap a)) := by
      rw [hU, mul_add, ext.inc_mul_inc, add_zero, inc_sectionRsmul]; rfl
    have h2 : ext.U (ext.inc u) * ext.U (s a) =
        ext.inc (ext.sectionRsmul s (S u) (R.toLinearMap a)) := by
      rw [hU, ext.U_inc, mul_add, ext.inc_mul_inc, add_zero, inc_sectionRsmul]; rfl
    rw [← h2, ext.U.map_mul_map, ext.U_inc, h1, ← inc_sectionRsmul ext s (S u) a,
      ← inc_sectionRsmul ext s u a]
    simp only [map_add, map_smul, ext.U_inc])

@[simp, grind =] lemma sectionBimodule_lsmul_apply (ext : AbelianExtension R S)
    (s : A →ₗ[k] ext.E) (hs : ext.π.toLinearMap.comp s = LinearMap.id) (a : A) (u : M) :
    (ext.sectionBimodule s hs).lsmul a u = ext.sectionLsmul s a u := by rfl

@[simp, grind =] lemma sectionBimodule_rsmul_apply (ext : AbelianExtension R S)
    (s : A →ₗ[k] ext.E) (hs : ext.π.toLinearMap.comp s = LinearMap.id) (u : M) (a : A) :
    (ext.sectionBimodule s hs).rsmul u a = ext.sectionRsmul s u a := by rfl

@[simp, grind =] lemma sectionBimodule_op (ext : AbelianExtension R S) (s : A →ₗ[k] ext.E)
    (hs : ext.π.toLinearMap.comp s = LinearMap.id) :
    (ext.sectionBimodule s hs).op = S := by rfl

/-- The induced bimodule structure on $(M, S)$ is independent of the choice of linear section
of $\pi$. -/
theorem sectionBimodule_eq_of_sections (ext : AbelianExtension R S) {s₁ s₂ : A →ₗ[k] ext.E}
    (hs₁ : ext.π.toLinearMap.comp s₁ = LinearMap.id)
    (hs₂ : ext.π.toLinearMap.comp s₂ = LinearMap.id) :
    ext.sectionBimodule s₁ hs₁ = ext.sectionBimodule s₂ hs₂ := by
  have hdiff (a : A) : ∃ w : M, s₁ a = s₂ a + ext.inc w := by
    obtain ⟨w, hw⟩ := (ext.exact_inc (s₁ a - s₂ a)).mp (by
      rw [map_sub]; exact sub_eq_zero.mpr
        ((LinearMap.congr_fun hs₁ a).trans (LinearMap.congr_fun hs₂ a).symm))
    exact ⟨w, (eq_add_of_sub_eq hw.symm).trans (add_comm _ _)⟩
  refine ModifiedRotaBaxterBimodule.ext (LinearMap.ext fun a ↦ LinearMap.ext fun u ↦
    ext.inc_injective ?_) (LinearMap.ext fun u ↦ LinearMap.ext fun a ↦ ext.inc_injective ?_) rfl
  · obtain ⟨_, hs⟩ := hdiff a; simp [hs, add_mul]
  · obtain ⟨_, hs⟩ := hdiff a; simp [hs, mul_add]

lemma Iso.pi_comp_section {ext₁ ext₂ : AbelianExtension R S} (φ : Iso ext₁ ext₂)
    {s : A →ₗ[k] ext₁.E} (hs : ext₁.π.toLinearMap.comp s = LinearMap.id) :
    ext₂.π.toLinearMap.comp (φ.equiv.toLinearMap.comp s) = LinearMap.id :=
  LinearMap.ext fun a ↦ (φ.pi_comp (s a)).trans (LinearMap.congr_fun hs a)

/-- An isomorphism of abelian extensions preserves the section-induced bimodule structure. -/
theorem Iso.sectionBimodule_eq {ext₁ ext₂ : AbelianExtension R S} (φ : Iso ext₁ ext₂)
    (s : A →ₗ[k] ext₁.E) (hs : ext₁.π.toLinearMap.comp s = LinearMap.id) :
    ext₂.sectionBimodule (φ.equiv.toLinearMap.comp s) (φ.pi_comp_section hs) =
      ext₁.sectionBimodule s hs := by
  refine ModifiedRotaBaxterBimodule.ext (LinearMap.ext fun a ↦ LinearMap.ext fun u ↦
    ext₂.inc_injective ?_) (LinearMap.ext fun u ↦ LinearMap.ext fun a ↦ ext₂.inc_injective ?_) rfl
  · rw [sectionBimodule_lsmul_apply, inc_sectionLsmul, sectionBimodule_lsmul_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, ModifiedRotaBaxterEquiv.toLinearEquiv_apply,
      ← φ.comp_inc u, ← map_mul, ← inc_sectionLsmul ext₁ s a u, φ.comp_inc]
  · rw [sectionBimodule_rsmul_apply, inc_sectionRsmul, sectionBimodule_rsmul_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, ModifiedRotaBaxterEquiv.toLinearEquiv_apply,
      ← φ.comp_inc u, ← map_mul, ← inc_sectionRsmul ext₁ s u a, φ.comp_inc]

end ArbitraryRing

section FieldBase

variable {k : Type u} {A : Type v} {M : Type w}
  [Field k] [NonUnitalRing A] [Module k A] [AddCommGroup M] [Module k M]
  {κ : k} {R : ModifiedRotaBaxterOp κ A} {S : M →ₗ[k] M}

/-- Over a field $k$, every abelian extension admits a $k$-linear section $s : A \to_k E$ of
$\pi$. -/
theorem exists_section (ext : AbelianExtension R S) :
    ∃ s : A →ₗ[k] ext.E, ext.π.toLinearMap.comp s = LinearMap.id :=
  LinearMap.exists_rightInverse_of_surjective ext.π.toLinearMap
    (LinearMap.range_eq_top.mpr ext.π_surjective)

/-- Canonical induced modified Rota–Baxter bimodule structure on $(M, S)$ over $(A, R)$
associated to an abelian extension over a field $k$. -/
noncomputable def inducedBimodule (ext : AbelianExtension R S) :
    ModifiedRotaBaxterBimodule κ R.toLinearMap M :=
  ext.sectionBimodule (Classical.choose ext.exists_section)
    (Classical.choose_spec ext.exists_section)

/-- The canonical induced bimodule agrees with `sectionBimodule` for every $k$-linear section
$s$ of $\pi$. -/
theorem inducedBimodule_eq_of_section (ext : AbelianExtension R S)
    (s : A →ₗ[k] ext.E) (hs : ext.π.toLinearMap.comp s = LinearMap.id) :
    ext.inducedBimodule = ext.sectionBimodule s hs :=
  ext.sectionBimodule_eq_of_sections (Classical.choose_spec ext.exists_section) hs

@[simp, grind =] lemma inducedBimodule_op (ext : AbelianExtension R S) :
    ext.inducedBimodule.op = S := by rfl

lemma inc_inducedBimodule_lsmul (ext : AbelianExtension R S)
    (s : A →ₗ[k] ext.E) (hs : ext.π.toLinearMap.comp s = LinearMap.id) (a : A) (u : M) :
    ext.inc (ext.inducedBimodule.lsmul a u) = s a * ext.inc u := by
  rw [ext.inducedBimodule_eq_of_section s hs, sectionBimodule_lsmul_apply, inc_sectionLsmul]

lemma inc_inducedBimodule_rsmul (ext : AbelianExtension R S)
    (s : A →ₗ[k] ext.E) (hs : ext.π.toLinearMap.comp s = LinearMap.id) (u : M) (a : A) :
    ext.inc (ext.inducedBimodule.rsmul u a) = ext.inc u * s a := by
  rw [ext.inducedBimodule_eq_of_section s hs, sectionBimodule_rsmul_apply, inc_sectionRsmul]

/-- Isomorphic abelian extensions induce the same modified Rota–Baxter bimodule on $(M, S)$. -/
theorem Iso.inducedBimodule_eq {ext₁ ext₂ : AbelianExtension R S} (φ : Iso ext₁ ext₂) :
    ext₁.inducedBimodule = ext₂.inducedBimodule := by
  obtain ⟨s, hs⟩ := ext₁.exists_section
  rw [ext₁.inducedBimodule_eq_of_section s hs,
    ext₂.inducedBimodule_eq_of_section (φ.equiv.toLinearMap.comp s) (φ.pi_comp_section hs)]
  exact (φ.sectionBimodule_eq s hs).symm

end FieldBase

end InducedBimodule

end AbelianExtension

section ExtQuotient

variable {k : Type u} {A : Type v} {M₀ : Type w}
  [Field k] [NonUnitalRing A] [Module k A] [AddCommGroup M₀] [Module k M₀] {κ : k}

/-- An abelian extension of $(A, R)$ by $(M_0, S)$ whose induced bimodule coincides with a fixed
`M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀`. -/
structure AbelianExtensionWithBimodule (R : ModifiedRotaBaxterOp κ A)
    (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀) : Type (max u v w + 1) where
  /-- Underlying abelian extension of $(A, R)$ by $(M_0, M.\mathrm{op})$. -/
  ext : AbelianExtension R M.op
  /-- Compatibility of the induced bimodule with $M$. -/
  inducedBimodule_eq : ext.inducedBimodule = M

/-- Setoid of abelian extension isomorphism classes on `AbelianExtensionWithBimodule R M`. -/
def extSetoid (R : ModifiedRotaBaxterOp κ A)
    (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀) :
    Setoid (AbelianExtensionWithBimodule R M) where
  r e₁ e₂ := Nonempty (AbelianExtension.Iso e₁.ext e₂.ext)
  iseqv := ⟨fun e ↦ ⟨AbelianExtension.Iso.refl e.ext⟩,
    fun ⟨φ⟩ ↦ ⟨φ.symm⟩, fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩⟩

/-- Set $\mathrm{Ext}((A, R), (M, S))$ of isomorphism classes of abelian extensions of $(A, R)$ by
$(M, S)$ inducing the given bimodule structure $M$. -/
abbrev Ext (R : ModifiedRotaBaxterOp κ A)
    (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀) : Type (max u v w + 1) :=
  Quotient (extSetoid R M)

namespace Ext

variable (R : ModifiedRotaBaxterOp κ A) (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀)

/-- Quotient projection `AbelianExtensionWithBimodule R M → Ext R M`. -/
def mk : AbelianExtensionWithBimodule R M → Ext R M := Quotient.mk (extSetoid R M)
lemma mk_def : mk R M = Quotient.mk (extSetoid R M) := by rfl
lemma mk_surjective : Function.Surjective (mk R M) := Quotient.mk_surjective
lemma sound {e₁ e₂ : AbelianExtensionWithBimodule R M}
    (h : Nonempty (AbelianExtension.Iso e₁.ext e₂.ext)) : mk R M e₁ = mk R M e₂ :=
  Quotient.sound h

@[simp, grind =] lemma mk_eq_mk_iff (e₁ e₂ : AbelianExtensionWithBimodule R M) :
    mk R M e₁ = mk R M e₂ ↔ Nonempty (AbelianExtension.Iso e₁.ext e₂.ext) :=
  Quotient.eq (r := extSetoid R M)

end Ext

end ExtQuotient

end AbelianExtensions

section TwistedSemidirectConstruction

variable {k : Type u} {A : Type v} {M₀ : Type w}
  [CommRing k] [NonUnitalRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
  [AddCommGroup M₀] [Module k M₀]

/-- Carrier $A \oplus_\chi M_0$ of the twisted semidirect product algebra associated to a
Hochschild $2$-cocycle $\chi \in Z^2(A, M_0)$, with multiplication
$(a, u) * (b, v) = (a b, a \cdot v + u \cdot b + \chi(a, b))$. -/
@[ext]
structure TwistedSemidirect (B : RotaBaxter.Bimodule k A M₀)
    (_χ : hochschildCocycles B 2) : Type (max v w) where
  /-- First coordinate in $A$. -/
  fst : A
  /-- Second coordinate in $M_0$. -/
  snd : M₀

namespace TwistedSemidirect

variable (B : RotaBaxter.Bimodule k A M₀) (χ : hochschildCocycles B 2)

private lemma chi_zero_left (b : A) : χ.1 ![0, b] = 0 :=
  LinearMap.congr_fun (hochschildCochainTwoEquiv k A M₀ χ.1).map_zero b
private lemma chi_zero_right (a : A) : χ.1 ![a, 0] = 0 :=
  (hochschildCochainTwoEquiv k A M₀ χ.1 a).map_zero
private lemma chi_add_left (a₁ a₂ b : A) : χ.1 ![a₁ + a₂, b] = χ.1 ![a₁, b] + χ.1 ![a₂, b] :=
  LinearMap.congr_fun ((hochschildCochainTwoEquiv k A M₀ χ.1).map_add a₁ a₂) b
private lemma chi_add_right (a b₁ b₂ : A) : χ.1 ![a, b₁ + b₂] = χ.1 ![a, b₁] + χ.1 ![a, b₂] :=
  (hochschildCochainTwoEquiv k A M₀ χ.1 a).map_add b₁ b₂
private lemma chi_smul_left (c : k) (a b : A) : χ.1 ![c • a, b] = c • χ.1 ![a, b] :=
  LinearMap.congr_fun ((hochschildCochainTwoEquiv k A M₀ χ.1).map_smul c a) b
private lemma chi_smul_right (c : k) (a b : A) : χ.1 ![a, c • b] = c • χ.1 ![a, b] :=
  (hochschildCochainTwoEquiv k A M₀ χ.1 a).map_smul c b

instance instAddCommGroup : AddCommGroup (TwistedSemidirect B χ) where
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩; zero := ⟨0, 0⟩
  neg x := ⟨-x.fst, -x.snd⟩; sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  nsmul n x := ⟨n • x.fst, n • x.snd⟩; zsmul z x := ⟨z • x.fst, z • x.snd⟩
  add_assoc _ _ _ := TwistedSemidirect.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := TwistedSemidirect.ext (zero_add _) (zero_add _)
  add_zero _ := TwistedSemidirect.ext (add_zero _) (add_zero _)
  neg_add_cancel _ := TwistedSemidirect.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := TwistedSemidirect.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := TwistedSemidirect.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero _ := TwistedSemidirect.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := TwistedSemidirect.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := TwistedSemidirect.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ :=
    TwistedSemidirect.ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ :=
    TwistedSemidirect.ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)

instance instModule : Module k (TwistedSemidirect B χ) where
  smul c x := ⟨c • x.fst, c • x.snd⟩
  one_smul _ := TwistedSemidirect.ext (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := TwistedSemidirect.ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := TwistedSemidirect.ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := TwistedSemidirect.ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := TwistedSemidirect.ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := TwistedSemidirect.ext (zero_smul _ _) (zero_smul _ _)

@[simp, grind =] lemma fst_zero : (0 : TwistedSemidirect B χ).fst = 0 := rfl
@[simp, grind =] lemma snd_zero : (0 : TwistedSemidirect B χ).snd = 0 := rfl
@[simp, grind =] lemma fst_add (x y : TwistedSemidirect B χ) : (x + y).fst = x.fst + y.fst := rfl
@[simp, grind =] lemma snd_add (x y : TwistedSemidirect B χ) : (x + y).snd = x.snd + y.snd := rfl
@[simp, grind =] lemma fst_sub (x y : TwistedSemidirect B χ) : (x - y).fst = x.fst - y.fst := rfl
@[simp, grind =] lemma snd_sub (x y : TwistedSemidirect B χ) : (x - y).snd = x.snd - y.snd := rfl
@[simp, grind =] lemma fst_smul (c : k) (x : TwistedSemidirect B χ) :
    (c • x).fst = c • x.fst := rfl
@[simp, grind =] lemma snd_smul (c : k) (x : TwistedSemidirect B χ) :
    (c • x).snd = c • x.snd := rfl

instance instNonUnitalRing : NonUnitalRing (TwistedSemidirect B χ) where
  __ := instAddCommGroup B χ
  mul x y := ⟨x.fst * y.fst, B.lsmul x.fst y.snd + B.rsmul x.snd y.fst + χ.1 ![x.fst, y.fst]⟩
  left_distrib x y z := TwistedSemidirect.ext (mul_add _ _ _) (by
    change B.lsmul x.fst (y + z).snd + B.rsmul x.snd (y + z).fst + χ.1 ![x.fst, (y + z).fst] =
      (B.lsmul x.fst y.snd + B.rsmul x.snd y.fst + χ.1 ![x.fst, y.fst]) +
        (B.lsmul x.fst z.snd + B.rsmul x.snd z.fst + χ.1 ![x.fst, z.fst])
    simp only [fst_add, snd_add, map_add, chi_add_right]; abel)
  right_distrib x y z := TwistedSemidirect.ext (add_mul _ _ _) (by
    change B.lsmul (x + y).fst z.snd + B.rsmul (x + y).snd z.fst + χ.1 ![(x + y).fst, z.fst] =
      (B.lsmul x.fst z.snd + B.rsmul x.snd z.fst + χ.1 ![x.fst, z.fst]) +
        (B.lsmul y.fst z.snd + B.rsmul y.snd z.fst + χ.1 ![y.fst, z.fst])
    simp only [fst_add, snd_add, map_add, LinearMap.add_apply, chi_add_left]; abel)
  zero_mul x := TwistedSemidirect.ext (zero_mul _) (by
    change B.lsmul 0 x.snd + B.rsmul 0 x.fst + χ.1 ![0, x.fst] = 0; simp [chi_zero_left])
  mul_zero x := TwistedSemidirect.ext (mul_zero _) (by
    change B.lsmul x.fst 0 + B.rsmul x.snd 0 + χ.1 ![x.fst, 0] = 0; simp [chi_zero_right])
  mul_assoc x y z := TwistedSemidirect.ext (mul_assoc _ _ _) (by
    have hc := congrArg (fun g : HochschildCochain k A M₀ 3 ↦ g ![x.fst, y.fst, z.fst]) χ.2
    rw [zero_apply, hochschildDiff_two_apply, neg_eq_zero] at hc
    change B.lsmul (x.fst * y.fst) z.snd + B.rsmul (B.lsmul x.fst y.snd + B.rsmul x.snd y.fst +
        χ.1 ![x.fst, y.fst]) z.fst + χ.1 ![x.fst * y.fst, z.fst] =
      B.lsmul x.fst (B.lsmul y.fst z.snd + B.rsmul y.snd z.fst + χ.1 ![y.fst, z.fst]) +
        B.rsmul x.snd (y.fst * z.fst) + χ.1 ![x.fst, y.fst * z.fst]
    simp only [map_add, LinearMap.add_apply, B.lsmul_mul, B.rsmul_lsmul, B.rsmul_mul]
    apply eq_of_sub_eq_zero; rw [← neg_zero, ← hc]; abel)

@[simp, grind =] lemma fst_mul (x y : TwistedSemidirect B χ) :
    (x * y).fst = x.fst * y.fst := by rfl
@[simp, grind =] lemma snd_mul (x y : TwistedSemidirect B χ) :
    (x * y).snd = B.lsmul x.fst y.snd + B.rsmul x.snd y.fst + χ.1 ![x.fst, y.fst] := by rfl

instance instIsScalarTower :
    IsScalarTower k (TwistedSemidirect B χ) (TwistedSemidirect B χ) where
  smul_assoc c x y := TwistedSemidirect.ext (smul_mul_assoc c x.fst y.fst) (by
    change ((c • x) * y).snd = (c • (x * y)).snd
    simp only [snd_mul, fst_smul, snd_smul, map_smul, LinearMap.smul_apply, chi_smul_left,
      smul_add])

instance instSMulCommClass :
    SMulCommClass k (TwistedSemidirect B χ) (TwistedSemidirect B χ) where
  smul_comm c x y := TwistedSemidirect.ext (mul_smul_comm c x.fst y.fst).symm (by
    change (c • (x * y)).snd = (x * (c • y)).snd
    simp only [snd_mul, fst_smul, snd_smul, map_smul, chi_smul_right, smul_add])

end TwistedSemidirect

/-- Canonical $k$-linear equivalence between $A \times M_0$ and `TwistedSemidirect B χ`. -/
def twistedOfProd (B : RotaBaxter.Bimodule k A M₀) (χ : hochschildCocycles B 2) :
    (A × M₀) ≃ₗ[k] TwistedSemidirect B χ where
  toFun p := ⟨p.1, p.2⟩; invFun x := (x.fst, x.snd)
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

lemma fst_mem_hochschildCocycles {κ : k} {R : ModifiedRotaBaxterOp κ A}
    {M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀} (z : mRBACocycles R M 2) :
    z.1.1 ∈ hochschildCocycles M.toBimodule 2 := by
  have hz := z.2
  rw [mem_mRBACocycles_iff, mRBADiff_succ_apply, Prod.ext_iff] at hz; exact hz.1

/-- First component $\chi$ of a modified Rota–Baxter $2$-cocycle $z = (\chi, \Phi)$ packaged as
an element of `hochschildCocycles M.toBimodule 2`. -/
@[expose] def toHochschildCocycle {κ : k} {R : ModifiedRotaBaxterOp κ A}
    {M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀} (z : mRBACocycles R M 2) :
    hochschildCocycles M.toBimodule 2 :=
  ⟨z.1.1, fst_mem_hochschildCocycles z⟩

@[simp, grind =] lemma toHochschildCocycle_coe {κ : k} {R : ModifiedRotaBaxterOp κ A}
    {M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀} (z : mRBACocycles R M 2) :
    (toHochschildCocycle z).1 = z.1.1 := by rfl

/-- Modified Rota–Baxter operator $R_\Phi(a, u) = (R(a), S(u) + \Phi(a))$ of weight $\kappa$ on
`TwistedSemidirect M.toBimodule (toHochschildCocycle z)`. -/
@[expose] def twistedOp {κ : k} {R : ModifiedRotaBaxterOp κ A}
    {M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀} (z : mRBACocycles R M 2) :
    ModifiedRotaBaxterOp κ (TwistedSemidirect M.toBimodule (toHochschildCocycle z)) :=
  let Φ₁ : A →ₗ[k] M₀ := hochschildCochainOneEquiv k A M₀ z.1.2
  let f : TwistedSemidirect M.toBimodule (toHochschildCocycle z) →ₗ[k]
      TwistedSemidirect M.toBimodule (toHochschildCocycle z) :=
    { toFun := fun x ↦ ⟨R x.fst, M.op x.snd + z.1.2 (fun _ ↦ x.fst)⟩
      map_add' := fun x y ↦ TwistedSemidirect.ext (map_add R x.fst y.fst) (by
        have ha : z.1.2 (fun _ ↦ x.fst + y.fst) =
            z.1.2 (fun _ ↦ x.fst) + z.1.2 (fun _ ↦ y.fst) := Φ₁.map_add x.fst y.fst
        simp only [TwistedSemidirect.fst_add, TwistedSemidirect.snd_add, map_add, ha]; abel)
      map_smul' := fun c x ↦ TwistedSemidirect.ext (map_smul R c x.fst) (by
        have hs : z.1.2 (fun _ ↦ c • x.fst) = c • z.1.2 (fun _ ↦ x.fst) := Φ₁.map_smul c x.fst
        simp only [TwistedSemidirect.fst_smul, TwistedSemidirect.snd_smul, map_smul, hs,
          RingHom.id_apply, smul_add]) }
  ModifiedRotaBaxterOp.ofIsModifiedRotaBaxterOp f fun x y ↦
    TwistedSemidirect.ext (R.map_mul_map x.fst y.fst) (by
      have hz2 := ((mRBATwoCocycle_iff R M z.1.1 z.1.2).mp z.2).2 x.fst y.fst
      rw [map_add] at hz2
      have hlop := M.lsmul_op_eq x.fst y.snd; have hrop := M.op_rsmul_eq x.snd y.fst
      simp only [ModifiedRotaBaxterOp.toLinearMap_apply] at hlop hrop
      change (f x * f y).snd = (f (f x * y + x * f y) + κ • (x * y)).snd
      dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [TwistedSemidirect.fst_add, TwistedSemidirect.snd_add, TwistedSemidirect.fst_mul,
        TwistedSemidirect.snd_mul, TwistedSemidirect.snd_smul, toHochschildCocycle_coe, map_add,
        LinearMap.add_apply, smul_add, hlop, hrop]
      apply eq_of_sub_eq_zero; rw [← hz2]; abel)

@[simp, grind =] lemma twistedOp_fst {κ : k} {R : ModifiedRotaBaxterOp κ A}
    {M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀} (z : mRBACocycles R M 2)
    (x : TwistedSemidirect M.toBimodule (toHochschildCocycle z)) :
    (twistedOp z x).fst = R x.fst := by rfl
@[simp, grind =] lemma twistedOp_snd {κ : k} {R : ModifiedRotaBaxterOp κ A}
    {M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀} (z : mRBACocycles R M 2)
    (x : TwistedSemidirect M.toBimodule (toHochschildCocycle z)) :
    (twistedOp z x).snd = M.op x.snd + z.1.2 (fun _ ↦ x.fst) := by rfl

/-- Canonical abelian extension $0 \to (M, S) \to (A \oplus_\chi M, R_\Phi) \to (A, R) \to 0$
associated to a $2$-cocycle $z = (\chi, \Phi) \in Z^2_{\mathrm{mRBA}}((A, R), (M, S))$. -/
@[expose] def twistedExtension {κ : k} {R : ModifiedRotaBaxterOp κ A}
    {M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀} (z : mRBACocycles R M 2) :
    AbelianExtension R M.op :=
  let iHom : ModifiedRotaBaxterHom (trivialMulOp κ M.op).toLinearMap (twistedOp z).toLinearMap :=
    ModifiedRotaBaxterHom.ofIsModifiedRotaBaxterHom
      { toFun := fun x ↦ ⟨0, x.val⟩
        map_add' := fun _ _ ↦ TwistedSemidirect.ext (add_zero (0 : A)).symm rfl
        map_smul' := fun _ _ ↦ TwistedSemidirect.ext (smul_zero _).symm rfl }
      ⟨fun _ _ ↦ by
        have h0 : z.1.1 ![0, 0] = 0 :=
          LinearMap.congr_fun (hochschildCochainTwoEquiv k A M₀ z.1.1).map_zero 0
        ext <;> simp [h0], fun _ ↦ by
        have hPhi0 : z.1.2 (fun _ ↦ (0 : A)) = 0 :=
          (hochschildCochainOneEquiv k A M₀ z.1.2).map_zero
        apply TwistedSemidirect.ext
        · simp only [ModifiedRotaBaxterOp.toLinearMap_apply, LinearMap.coe_mk, AddHom.coe_mk,
            twistedOp_fst, map_zero]
        · simp only [ModifiedRotaBaxterOp.toLinearMap_apply, LinearMap.coe_mk, AddHom.coe_mk,
            twistedOp_snd, hPhi0, add_zero]; rfl⟩
  let πHom : ModifiedRotaBaxterHom (twistedOp z).toLinearMap R.toLinearMap :=
    ModifiedRotaBaxterHom.ofIsModifiedRotaBaxterHom
      { toFun := fun x ↦ x.fst, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  { E := TwistedSemidirect M.toBimodule (toHochschildCocycle z), U := twistedOp z
    i := iHom, π := πHom
    i_injective := fun _ _ h ↦ TrivialMulAlgebra.ext (congrArg TwistedSemidirect.snd h)
    π_surjective := fun a ↦ ⟨⟨a, 0⟩, rfl⟩
    exact := fun x ↦ ⟨fun hx ↦ ⟨⟨x.snd⟩, TwistedSemidirect.ext hx.symm rfl⟩,
      fun h ↦ by rcases h with ⟨_, rfl⟩; rfl⟩ }

@[simp, grind =] lemma twistedExtension_inc_eq {κ : k} {R : ModifiedRotaBaxterOp κ A}
    {M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀} (z : mRBACocycles R M 2) (u : M₀) :
    (twistedExtension z).inc u = ⟨0, u⟩ := by rfl
@[simp, grind =] lemma twistedExtension_pi_apply {κ : k} {R : ModifiedRotaBaxterOp κ A}
    {M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀} (z : mRBACocycles R M 2)
    (x : (twistedExtension z).E) : (twistedExtension z).π x = x.fst := by rfl

/-- Canonical linear section $a \mapsto (a, 0)$ of `(twistedExtension z).π`. -/
def twistedSection {κ : k} {R : ModifiedRotaBaxterOp κ A}
    {M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀} (z : mRBACocycles R M 2) :
    A →ₗ[k] (twistedExtension z).E where
  toFun a := ⟨a, 0⟩
  map_add' _ _ := TwistedSemidirect.ext rfl (add_zero (0 : M₀)).symm
  map_smul' _ _ := TwistedSemidirect.ext rfl (smul_zero _).symm

@[simp, grind =] lemma twistedSection_apply {κ : k} {R : ModifiedRotaBaxterOp κ A}
    {M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀} (z : mRBACocycles R M 2) (a : A) :
    twistedSection z a = ⟨a, 0⟩ := by rfl

lemma twistedExtension_pi_comp_twistedSection {κ : k} {R : ModifiedRotaBaxterOp κ A}
    {M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀} (z : mRBACocycles R M 2) :
    (twistedExtension z).π.toLinearMap.comp (twistedSection z) = LinearMap.id := by rfl

lemma twistedExtension_sectionBimodule_eq {κ : k} {R : ModifiedRotaBaxterOp κ A}
    {M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀} (z : mRBACocycles R M 2) :
    (twistedExtension z).sectionBimodule (twistedSection z)
      (twistedExtension_pi_comp_twistedSection z) = M := by
  refine ModifiedRotaBaxterBimodule.ext (LinearMap.ext fun a ↦ LinearMap.ext fun u ↦
    (twistedExtension z).inc_injective ?_) (LinearMap.ext fun u ↦ LinearMap.ext fun a ↦
    (twistedExtension z).inc_injective ?_) rfl
  · rw [AbelianExtension.sectionBimodule_lsmul_apply, AbelianExtension.inc_sectionLsmul,
      twistedSection_apply, twistedExtension_inc_eq, twistedExtension_inc_eq]
    refine (?_ : (⟨a, 0⟩ * ⟨0, u⟩ :
      TwistedSemidirect M.toBimodule (toHochschildCocycle z)) = ⟨0, M.lsmul a u⟩)
    exact TwistedSemidirect.ext (mul_zero a) (by
      rw [TwistedSemidirect.snd_mul, TwistedSemidirect.chi_zero_right]; simp)
  · rw [AbelianExtension.sectionBimodule_rsmul_apply, AbelianExtension.inc_sectionRsmul,
      twistedSection_apply, twistedExtension_inc_eq, twistedExtension_inc_eq]
    refine (?_ : (⟨0, u⟩ * ⟨a, 0⟩ :
      TwistedSemidirect M.toBimodule (toHochschildCocycle z)) = ⟨0, M.rsmul u a⟩)
    exact TwistedSemidirect.ext (zero_mul a) (by
      rw [TwistedSemidirect.snd_mul, TwistedSemidirect.chi_zero_left]; simp)

/-- Cohomologous $2$-cocycles give rise to isomorphic twisted semidirect abelian extensions via
$(a, u) \mapsto (a, u + \theta(a))$. -/
theorem twistedExtension_iso_of_coboundary {κ : k} {R : ModifiedRotaBaxterOp κ A}
    {M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀} {z₁ z₂ : mRBACocycles R M 2}
    (h : HmRBA.mk R M 2 z₁ = HmRBA.mk R M 2 z₂) :
    Nonempty (AbelianExtension.Iso (twistedExtension z₁) (twistedExtension z₂)) := by
  rw [HmRBA.mk_eq_mk_iff, mRBATwoCoboundary_iff_exists_snd_zero] at h
  obtain ⟨θ₁, hθ₁⟩ := h
  let θ : A →ₗ[k] M₀ := hochschildCochainOneEquiv k A M₀ θ₁
  have hχ_eq (a b : A) :
      z₁.1.1 ![a, b] - z₂.1.1 ![a, b] = M.lsmul a (θ b) - θ (a * b) + M.rsmul (θ a) b := by
    have hd := congrArg (fun p : MRBACochain R M 2 ↦ p.1 ![a, b]) hθ₁
    rw [mRBADiff_succ_apply, hochschildDiff_one_apply] at hd; exact hd.symm
  have hΦ_eq (a : A) : z₁.1.2 (fun _ ↦ a) - z₂.1.2 (fun _ ↦ a) = M.op (θ a) - θ (R a) := by
    have hd := congrArg (fun p : MRBACochain R M 2 ↦ p.2 (fun _ ↦ a)) hθ₁
    rw [mRBADiff_succ_apply] at hd
    simp only [Prod.snd_sub, sub_apply, neg_apply, map_zero, neg_zero, zero_sub,
      psiMap_one_apply R M θ₁ a] at hd
    exact hd.symm.trans (neg_sub _ _)
  let eLin : TwistedSemidirect M.toBimodule (toHochschildCocycle z₁) ≃ₗ[k]
      TwistedSemidirect M.toBimodule (toHochschildCocycle z₂) :=
    { toFun := fun x ↦ ⟨x.fst, x.snd + θ x.fst⟩
      map_add' := fun _ _ ↦ TwistedSemidirect.ext rfl (by
        simp only [TwistedSemidirect.fst_add, TwistedSemidirect.snd_add, map_add]; abel)
      map_smul' := fun _ _ ↦ TwistedSemidirect.ext rfl (by
        simp only [TwistedSemidirect.fst_smul, TwistedSemidirect.snd_smul, map_smul,
          RingHom.id_apply, smul_add])
      invFun := fun y ↦ ⟨y.fst, y.snd - θ y.fst⟩
      left_inv := fun _ ↦ TwistedSemidirect.ext rfl (by simp)
      right_inv := fun _ ↦ TwistedSemidirect.ext rfl (by simp) }
  refine ⟨⟨⟨eLin, fun x y ↦ TwistedSemidirect.ext rfl ?_, fun x ↦ TwistedSemidirect.ext rfl ?_⟩,
    fun u ↦ ?_, fun _ ↦ rfl⟩⟩
  · change M.lsmul x.fst y.snd + M.rsmul x.snd y.fst + z₁.1.1 ![x.fst, y.fst] +
        θ (x.fst * y.fst) =
      M.lsmul x.fst (y.snd + θ y.fst) + M.rsmul (x.snd + θ x.fst) y.fst + z₂.1.1 ![x.fst, y.fst]
    simp only [map_add, LinearMap.add_apply]; rw [eq_add_of_sub_eq (hχ_eq x.fst y.fst)]; abel
  · change M.op (x.snd + θ x.fst) + z₂.1.2 (fun _ ↦ x.fst) =
      M.op x.snd + z₁.1.2 (fun _ ↦ x.fst) + θ (R x.fst)
    rw [map_add, eq_add_of_sub_eq (hΦ_eq x.fst)]; abel
  · change (⟨0, u.val + θ 0⟩ : TwistedSemidirect M.toBimodule (toHochschildCocycle z₂)) =
      ⟨0, u.val⟩
    simp

end TwistedSemidirectConstruction

section ClassificationTheorem

section UpsilonMap

variable {k : Type u} {A : Type v} {M₀ : Type w}
  [Field k] [NonUnitalRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
  [AddCommGroup M₀] [Module k M₀] {κ : k}

theorem twistedExtension_inducedBimodule {R : ModifiedRotaBaxterOp κ A}
    {M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀} (z : mRBACocycles R M 2) :
    (twistedExtension z).inducedBimodule = M := by
  rw [(twistedExtension z).inducedBimodule_eq_of_section (twistedSection z)
    (twistedExtension_pi_comp_twistedSection z)]
  exact twistedExtension_sectionBimodule_eq z

/-- Canonical `AbelianExtensionWithBimodule R M` attached to a $2$-cocycle
$z \in Z^2_{\mathrm{mRBA}}((A, R), (M, S))$. -/
@[expose] def twistedExtensionWithBimodule {R : ModifiedRotaBaxterOp κ A}
    {M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀} (z : mRBACocycles R M 2) :
    AbelianExtensionWithBimodule R M where
  ext := twistedExtension z
  inducedBimodule_eq := twistedExtension_inducedBimodule z

variable (R : ModifiedRotaBaxterOp κ A) (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀)

/-- Classification map $\Upsilon : H^2_{\mathrm{mRBA}}((A, R), (M, S)) \to \mathrm{Ext}((A, R),
(M, S))$ sending $[(\chi, \Phi)]$ to the isomorphism class of $(A \oplus_\chi M, R_\Phi)$. -/
noncomputable def upsilon : HmRBA R M 2 → Ext R M :=
  fun c ↦ Ext.mk R M (twistedExtensionWithBimodule
    (Classical.choose (HmRBA.mk_surjective R M 2 c)))

@[grind =] theorem upsilon_mk (z : mRBACocycles R M 2) :
    upsilon R M (HmRBA.mk R M 2 z) = Ext.mk R M (twistedExtensionWithBimodule z) :=
  Ext.sound R M (twistedExtension_iso_of_coboundary
    (Classical.choose_spec (HmRBA.mk_surjective R M 2 (HmRBA.mk R M 2 z))))

end UpsilonMap

section SectionCocycle

variable {k : Type u} {A : Type v} {M₀ : Type w}
  [CommRing k] [NonUnitalRing A] [Module k A] [AddCommGroup M₀] [Module k M₀] {κ : k}

/-- Induced $1$-cochain $\Phi^s(a) = i^{-1}(U(s(a)) - s(R(a)))$ associated to a linear section $s$
of $\pi$. -/
noncomputable def sectionPhi {R : ModifiedRotaBaxterOp κ A}
    {M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀}
    (ext : AbelianExtension R M.op) (s : A →ₗ[k] ext.E)
    (hs : ext.π.toLinearMap.comp s = LinearMap.id) : HochschildCochain k A M₀ 1 :=
  (hochschildCochainOneEquiv k A M₀).symm
    { toFun := fun a ↦
        ext.retract (ext.U (s a) - s (R a)) (AbelianExtension.pi_U_section_sub ext s hs a)
      map_add' := fun _ _ ↦ ext.inc_injective (by simp [map_add]; abel)
      map_smul' := fun _ _ ↦ ext.inc_injective (by simp [smul_sub]) }

lemma inc_sectionPhi {R : ModifiedRotaBaxterOp κ A}
    {M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀}
    (ext : AbelianExtension R M.op) (s : A →ₗ[k] ext.E)
    (hs : ext.π.toLinearMap.comp s = LinearMap.id) (a : A) :
    ext.inc (sectionPhi ext s hs (fun _ ↦ a)) = ext.U (s a) - s (R a) := by
  change ext.inc ((hochschildCochainOneEquiv k A M₀) (sectionPhi ext s hs) a) = _
  simp [sectionPhi]

private lemma inc_lsmul_of_eq {R : ModifiedRotaBaxterOp κ A}
    {M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀}
    (ext : AbelianExtension R M.op) (s : A →ₗ[k] ext.E)
    (hs : ext.π.toLinearMap.comp s = LinearMap.id) (hm : ext.sectionBimodule s hs = M)
    (a : A) (u : M₀) : ext.inc (M.lsmul a u) = s a * ext.inc u := by
  have hbm := congrArg (fun N : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀ ↦ N.lsmul a u) hm
  rw [← hbm, AbelianExtension.sectionBimodule_lsmul_apply, AbelianExtension.inc_sectionLsmul]

private lemma inc_rsmul_of_eq {R : ModifiedRotaBaxterOp κ A}
    {M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀}
    (ext : AbelianExtension R M.op) (s : A →ₗ[k] ext.E)
    (hs : ext.π.toLinearMap.comp s = LinearMap.id) (hm : ext.sectionBimodule s hs = M)
    (u : M₀) (a : A) : ext.inc (M.rsmul u a) = ext.inc u * s a := by
  have hbm := congrArg (fun N : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀ ↦ N.rsmul u a) hm
  rw [← hbm, AbelianExtension.sectionBimodule_rsmul_apply, AbelianExtension.inc_sectionRsmul]

variable [IsScalarTower k A A] [SMulCommClass k A A]

/-- Hochschild $2$-cochain $\chi^s(a, b) = i^{-1}(s(a) \cdot_E s(b) - s(a b))$ associated to a
linear section $s$ of $\pi$. -/
noncomputable def sectionChi {R : ModifiedRotaBaxterOp κ A}
    {M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀}
    (ext : AbelianExtension R M.op) (s : A →ₗ[k] ext.E)
    (hs : ext.π.toLinearMap.comp s = LinearMap.id) : HochschildCochain k A M₀ 2 :=
  (hochschildCochainTwoEquiv k A M₀).symm
    (LinearMap.mk₂ k (fun a b ↦ ext.retract (s a * s b - s (a * b))
      (AbelianExtension.pi_section_mul_sub ext s hs a b))
      (fun _ _ _ ↦ ext.inc_injective (by simp [add_mul]; abel))
      (fun _ _ _ ↦ ext.inc_injective (by simp [smul_mul_assoc, smul_sub]))
      (fun _ _ _ ↦ ext.inc_injective (by simp [mul_add]; abel))
      (fun _ _ _ ↦ ext.inc_injective (by simp [mul_smul_comm, smul_sub])))

@[simp, grind =] lemma inc_sectionChi {R : ModifiedRotaBaxterOp κ A}
    {M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀}
    (ext : AbelianExtension R M.op) (s : A →ₗ[k] ext.E)
    (hs : ext.π.toLinearMap.comp s = LinearMap.id) (a b : A) :
    ext.inc (sectionChi ext s hs ![a, b]) = s a * s b - s (a * b) := by
  change ext.inc ((hochschildCochainTwoEquiv k A M₀) (sectionChi ext s hs) a b) = _
  simp [sectionChi]

/-- The pair $(\chi^s, \Phi^s)$ associated to a linear section $s$ is a modified Rota–Baxter
$2$-cocycle in $Z^2_{\mathrm{mRBA}}((A, R), (M, S))$. -/
theorem sectionCocycle_mem {R : ModifiedRotaBaxterOp κ A}
    {M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀}
    (ext : AbelianExtension R M.op) (s : A →ₗ[k] ext.E)
    (hs : ext.π.toLinearMap.comp s = LinearMap.id)
    (hm : ext.sectionBimodule s hs = M) :
    ((sectionChi ext s hs, sectionPhi ext s hs) : MRBACochain R M 2) ∈ mRBACocycles R M 2 := by
  have hl := inc_lsmul_of_eq ext s hs hm; have hr := inc_rsmul_of_eq ext s hs hm
  rw [mRBATwoCocycle_iff]
  refine ⟨fun a b c ↦ ext.inc_injective ?_, fun a b ↦ ext.inc_injective ?_⟩
  · simp only [map_sub, map_add, map_zero, hl, hr, inc_sectionChi, mul_sub, sub_mul, mul_assoc]
    abel
  · have hmul0 : (ext.U (s a) - s (R a)) * (ext.U (s b) - s (R b)) = 0 := by
      rw [← inc_sectionPhi ext s hs a, ← inc_sectionPhi ext s hs b, ext.inc_mul_inc]
    have hrhs : -((ext.U (s a) - s (R a)) * (ext.U (s b) - s (R b))) +
        (ext.U (s a) * ext.U (s b) - ext.U (ext.U (s a) * s b + s a * ext.U (s b)) -
          κ • (s a * s b)) = 0 := by
      rw [hmul0, ext.U.map_mul_map]; simp
    simp only [map_sub, map_add, map_smul, map_zero, ← ext.U_inc, hl, hr, inc_sectionPhi,
      inc_sectionChi, R.map_mul_map, smul_sub]
    rw [← hrhs]; simp only [sub_mul, mul_sub, map_add, map_sub]; abel

/-- Bundled $2$-cocycle $(\chi^s, \Phi^s) \in Z^2_{\mathrm{mRBA}}((A, R), (M, S))$ associated to a
linear section $s$ of $\pi$. -/
noncomputable def sectionCocycle {R : ModifiedRotaBaxterOp κ A}
    {M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀}
    (ext : AbelianExtension R M.op) (s : A →ₗ[k] ext.E)
    (hs : ext.π.toLinearMap.comp s = LinearMap.id)
    (hm : ext.sectionBimodule s hs = M) : mRBACocycles R M 2 :=
  ⟨(sectionChi ext s hs, sectionPhi ext s hs), sectionCocycle_mem ext s hs hm⟩

private lemma sectionCocycle_fst_apply {R : ModifiedRotaBaxterOp κ A}
    {M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀}
    (ext : AbelianExtension R M.op) (s : A →ₗ[k] ext.E)
    (hs : ext.π.toLinearMap.comp s = LinearMap.id) (hm : ext.sectionBimodule s hs = M)
    (v : Fin 2 → A) : (sectionCocycle ext s hs hm).1.1 v = sectionChi ext s hs v := rfl
private lemma sectionCocycle_snd_apply {R : ModifiedRotaBaxterOp κ A}
    {M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀}
    (ext : AbelianExtension R M.op) (s : A →ₗ[k] ext.E)
    (hs : ext.π.toLinearMap.comp s = LinearMap.id) (hm : ext.sectionBimodule s hs = M)
    (v : Fin 1 → A) : (sectionCocycle ext s hs hm).1.2 v = sectionPhi ext s hs v := rfl

/-- The cohomology class $[(\chi^s, \Phi^s)] \in H^2_{\mathrm{mRBA}}((A, R), (M, S))$ is
independent of the choice of linear section $s$. -/
theorem hmRBA_mk_sectionCocycle_eq_of_sections {R : ModifiedRotaBaxterOp κ A}
    {M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀}
    (ext : AbelianExtension R M.op) {s₁ s₂ : A →ₗ[k] ext.E}
    (hs₁ : ext.π.toLinearMap.comp s₁ = LinearMap.id)
    (hs₂ : ext.π.toLinearMap.comp s₂ = LinearMap.id)
    (hm₁ : ext.sectionBimodule s₁ hs₁ = M) (hm₂ : ext.sectionBimodule s₂ hs₂ = M) :
    HmRBA.mk R M 2 (sectionCocycle ext s₁ hs₁ hm₁) =
      HmRBA.mk R M 2 (sectionCocycle ext s₂ hs₂ hm₂) := by
  rw [HmRBA.mk_eq_mk_iff, mRBATwoCoboundary_iff_exists_snd_zero]
  have hpi_diff (a : A) : ext.π (s₁ a - s₂ a) = 0 := by
    rw [map_sub, sub_eq_zero]; exact (LinearMap.congr_fun hs₁ a).trans
      (LinearMap.congr_fun hs₂ a).symm
  let θ : A →ₗ[k] M₀ :=
    { toFun := fun a ↦ ext.retract (s₁ a - s₂ a) (hpi_diff a)
      map_add' := fun _ _ ↦ ext.inc_injective (by simp [map_add]; abel)
      map_smul' := fun _ _ ↦ ext.inc_injective (by simp [smul_sub]) }
  have hs1 (x : A) : s₁ x = s₂ x + ext.inc (θ x) :=
    (eq_add_of_sub_eq (ext.inc_retract (s₁ x - s₂ x) (hpi_diff x)).symm).trans (add_comm _ _)
  have hl := inc_lsmul_of_eq ext s₂ hs₂ hm₂; have hr := inc_rsmul_of_eq ext s₂ hs₂ hm₂
  refine ⟨(hochschildCochainOneEquiv k A M₀).symm θ, Prod.ext (MultilinearMap.ext fun v ↦ ?_)
    (MultilinearMap.ext fun v ↦ ?_)⟩
  · have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hv, mRBADiff_succ_apply, hochschildDiff_one_apply]
    simp only [hochschildCochainOneEquiv_symm_apply]
    apply ext.inc_injective
    change ext.inc (M.lsmul (v 0) (θ (v 1)) - θ (v 0 * v 1) + M.rsmul (θ (v 0)) (v 1)) =
      ext.inc (sectionChi ext s₁ hs₁ ![v 0, v 1] - sectionChi ext s₂ hs₂ ![v 0, v 1])
    simp only [map_add, map_sub, hl, hr, inc_sectionChi, hs1, add_mul, mul_add, ext.inc_mul_inc,
      add_zero]; abel
  · have hv : v = fun _ ↦ v 0 := by ext i; fin_cases i; rfl
    rw [hv, mRBADiff_succ_apply]
    simp only [Prod.snd_sub, sub_apply, neg_apply, map_zero, neg_zero, zero_sub,
      psiMap_one_apply R M _ (v 0), sectionCocycle_snd_apply,
      hochschildCochainOneEquiv_symm_apply]
    apply ext.inc_injective
    simp only [map_neg, map_sub, ext.U_inc, inc_sectionPhi, map_add, hs1]; abel

/-- Under an isomorphism $\varphi : (E, U) \xrightarrow{\sim} (E', U')$, pushing forward a section
$s$ to $s' = \varphi \circ s$ yields the exact same $2$-cocycle $(\chi^{s'}, \Phi^{s'}) =
(\chi^s, \Phi^s)$. -/
theorem sectionCocycle_iso {R : ModifiedRotaBaxterOp κ A}
    {M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀}
    {ext₁ ext₂ : AbelianExtension R M.op} (φ : AbelianExtension.Iso ext₁ ext₂)
    (s : A →ₗ[k] ext₁.E) (hs : ext₁.π.toLinearMap.comp s = LinearMap.id)
    (hm₁ : ext₁.sectionBimodule s hs = M) :
    let s' := φ.equiv.toLinearMap.comp s
    let hs' := φ.pi_comp_section hs
    let hm₂ : ext₂.sectionBimodule s' hs' = M := (φ.sectionBimodule_eq s hs).trans hm₁
    sectionCocycle ext₂ s' hs' hm₂ = sectionCocycle ext₁ s hs hm₁ := by
  intro s' hs' hm₂; apply Subtype.ext
  refine Prod.ext (MultilinearMap.ext fun v ↦ ?_) (MultilinearMap.ext fun v ↦ ?_)
  · have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    exact ext₂.inc_injective (by
      rw [hv, sectionCocycle_fst_apply, sectionCocycle_fst_apply, inc_sectionChi, ← φ.comp_inc,
        inc_sectionChi]; simp [s'])
  · have hv : v = fun _ ↦ v 0 := by ext i; fin_cases i; rfl
    exact ext₂.inc_injective (by
      rw [hv, sectionCocycle_snd_apply, sectionCocycle_snd_apply, inc_sectionPhi, ← φ.comp_inc,
        inc_sectionPhi, map_sub]
      simp only [s', LinearMap.comp_apply, LinearEquiv.coe_coe,
        ModifiedRotaBaxterEquiv.toLinearEquiv_apply]
      rw [← ModifiedRotaBaxterOp.toLinearMap_apply ext₂.U, φ.equiv.map_op,
        ModifiedRotaBaxterOp.toLinearMap_apply])

end SectionCocycle

section OmegaAndEquiv

variable {k : Type u} {A : Type v} {M₀ : Type w}
  [Field k] [NonUnitalRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
  [AddCommGroup M₀] [Module k M₀] {κ : k}

private noncomputable def sectionCocycleOfExt {R : ModifiedRotaBaxterOp κ A}
    {M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀} (e : AbelianExtensionWithBimodule R M) :
    mRBACocycles R M 2 :=
  let s := Classical.choose e.ext.exists_section
  let hs := Classical.choose_spec e.ext.exists_section
  sectionCocycle e.ext s hs ((e.ext.inducedBimodule_eq_of_section s hs).symm.trans
    e.inducedBimodule_eq)

private lemma hmRBA_mk_sectionCocycleOfExt_eq {R : ModifiedRotaBaxterOp κ A}
    {M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀}
    (e : AbelianExtensionWithBimodule R M) (s : A →ₗ[k] e.ext.E)
    (hs : e.ext.π.toLinearMap.comp s = LinearMap.id) :
    HmRBA.mk R M 2 (sectionCocycleOfExt e) =
      HmRBA.mk R M 2 (sectionCocycle e.ext s hs
        ((e.ext.inducedBimodule_eq_of_section s hs).symm.trans e.inducedBimodule_eq)) :=
  hmRBA_mk_sectionCocycle_eq_of_sections e.ext _ hs
    ((e.ext.inducedBimodule_eq_of_section _ _).symm.trans e.inducedBimodule_eq)
    ((e.ext.inducedBimodule_eq_of_section s hs).symm.trans e.inducedBimodule_eq)

variable (R : ModifiedRotaBaxterOp κ A) (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀)

/-- Classification map $\Omega : \mathrm{Ext}((A, R), (M, S)) \to H^2_{\mathrm{mRBA}}((A, R),
(M, S))$ sending an extension class $[(E, U)]$ to $[(\chi^s, \Phi^s)]$ for any section $s$. -/
noncomputable def omega : Ext R M → HmRBA R M 2 :=
  Quotient.lift (fun e ↦ HmRBA.mk R M 2 (sectionCocycleOfExt e)) fun e₁ e₂ ⟨φ⟩ ↦ by
    obtain ⟨s, hs⟩ := e₁.ext.exists_section
    have hm₁ := (e₁.ext.inducedBimodule_eq_of_section s hs).symm.trans e₁.inducedBimodule_eq
    rw [hmRBA_mk_sectionCocycleOfExt_eq e₁ s hs,
      hmRBA_mk_sectionCocycleOfExt_eq e₂ (φ.equiv.toLinearMap.comp s) (φ.pi_comp_section hs)]
    exact congrArg (HmRBA.mk R M 2) (sectionCocycle_iso φ s hs hm₁).symm

theorem omega_mk_eq (e : AbelianExtensionWithBimodule R M) (s : A →ₗ[k] e.ext.E)
    (hs : e.ext.π.toLinearMap.comp s = LinearMap.id) :
    omega R M (Ext.mk R M e) = HmRBA.mk R M 2 (sectionCocycle e.ext s hs
      ((e.ext.inducedBimodule_eq_of_section s hs).symm.trans e.inducedBimodule_eq)) :=
  hmRBA_mk_sectionCocycleOfExt_eq e s hs

/-- $\Omega \circ \Upsilon = \mathrm{id}$ on $H^2_{\mathrm{mRBA}}((A, R), (M, S))$. -/
theorem omega_upsilon (c : HmRBA R M 2) : omega R M (upsilon R M c) = c := by
  obtain ⟨z, rfl⟩ := HmRBA.mk_surjective R M 2 c
  let s : A →ₗ[k] (twistedExtensionWithBimodule z).ext.E := twistedSection z
  have hs : (twistedExtensionWithBimodule z).ext.π.toLinearMap.comp s = LinearMap.id :=
    twistedExtension_pi_comp_twistedSection z
  rw [upsilon_mk, omega_mk_eq R M (twistedExtensionWithBimodule z) s hs]
  congr 1; apply Subtype.ext
  refine Prod.ext (MultilinearMap.ext fun v ↦ ?_) (MultilinearMap.ext fun v ↦ ?_)
  · have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    exact (twistedExtensionWithBimodule z).ext.inc_injective (by
      rw [hv, sectionCocycle_fst_apply, inc_sectionChi]
      refine (?_ : (⟨v 0, 0⟩ * ⟨v 1, 0⟩ - ⟨v 0 * v 1, 0⟩ :
          TwistedSemidirect M.toBimodule (toHochschildCocycle z)) = ⟨0, z.1.1 ![v 0, v 1]⟩)
      apply TwistedSemidirect.ext <;> simp)
  · have hv : v = fun _ ↦ v 0 := by ext i; fin_cases i; rfl
    exact (twistedExtensionWithBimodule z).ext.inc_injective (by
      rw [hv, sectionCocycle_snd_apply, inc_sectionPhi]
      refine (?_ : twistedOp z ⟨v 0, 0⟩ - ⟨R (v 0), 0⟩ = ⟨0, z.1.2 (fun _ ↦ v 0)⟩)
      apply TwistedSemidirect.ext <;> simp)

/-- $\Upsilon \circ \Omega = \mathrm{id}$ on $\mathrm{Ext}((A, R), (M, S))$. -/
theorem upsilon_omega (x : Ext R M) : upsilon R M (omega R M x) = x := by
  obtain ⟨e, rfl⟩ := Ext.mk_surjective R M x
  obtain ⟨s, hs⟩ := e.ext.exists_section
  have hm := (e.ext.inducedBimodule_eq_of_section s hs).symm.trans e.inducedBimodule_eq
  let z := sectionCocycle e.ext s hs hm
  rw [omega_mk_eq R M e s hs, upsilon_mk]
  apply Ext.sound R M; dsimp only [twistedExtensionWithBimodule]
  have hpi (a : A) : e.ext.π (s a) = a := LinearMap.congr_fun hs a
  have hker (y : e.ext.E) : e.ext.π (y - s (e.ext.π y)) = 0 := by rw [map_sub, hpi, sub_self]
  let φLin : TwistedSemidirect M.toBimodule (toHochschildCocycle z) ≃ₗ[k] e.ext.E :=
    { toFun := fun p ↦ s p.fst + e.ext.inc p.snd
      map_add' := fun _ _ ↦ by dsimp; rw [map_add, map_add]; abel
      map_smul' := fun _ _ ↦ by dsimp; rw [map_smul, map_smul, smul_add]
      invFun := fun y ↦ ⟨e.ext.π y, e.ext.retract (y - s (e.ext.π y)) (hker y)⟩
      left_inv := fun p ↦ by apply TwistedSemidirect.ext <;> simp [hpi]
      right_inv := fun y ↦ by dsimp; rw [AbelianExtension.inc_retract, add_sub_cancel] }
  have hl := inc_lsmul_of_eq e.ext s hs hm; have hr := inc_rsmul_of_eq e.ext s hs hm
  refine ⟨⟨⟨φLin, fun p₁ p₂ ↦ ?_, fun p ↦ ?_⟩, fun u ↦ ?_, fun p ↦ ?_⟩⟩
  · have hchi : z.1.1 ![p₁.fst, p₂.fst] = sectionChi e.ext s hs ![p₁.fst, p₂.fst] := rfl
    change s (p₁.fst * p₂.fst) + e.ext.inc (M.lsmul p₁.fst p₂.snd + M.rsmul p₁.snd p₂.fst +
        z.1.1 ![p₁.fst, p₂.fst]) = (s p₁.fst + e.ext.inc p₁.snd) * (s p₂.fst + e.ext.inc p₂.snd)
    simp only [map_add, hl, hr, hchi, inc_sectionChi, add_mul, mul_add, e.ext.inc_mul_inc,
      add_zero]; abel
  · change e.ext.U (s p.fst + e.ext.inc p.snd) =
      s (R p.fst) + e.ext.inc (M.op p.snd + sectionPhi e.ext s hs (fun _ ↦ p.fst))
    simp only [map_add, e.ext.U_inc, inc_sectionPhi]; abel
  · change s 0 + e.ext.inc u.val = e.ext.i u
    rw [map_zero, zero_add, AbelianExtension.inc_apply]; exact congrArg e.ext.i (by cases u; rfl)
  · change e.ext.π (s p.fst + e.ext.inc p.snd) = p.fst; rw [map_add, hpi, e.ext.pi_inc, add_zero]

/-- Theorem 5.2 (Main Classification Theorem): for any modified Rota–Baxter algebra $(A, R)$ of
weight $\kappa$ over a field $k$ and any bimodule $(M, S)$ over $(A, R)$, there is a canonical
bijection $\mathrm{Ext}((A, R), (M, S)) \simeq H^2_{\mathrm{mRBA}}((A, R), (M, S))$. -/
noncomputable def extEquivHmRBA : Ext R M ≃ HmRBA R M 2 where
  toFun := omega R M; invFun := upsilon R M
  left_inv := upsilon_omega R M; right_inv := omega_upsilon R M

@[grind =] lemma extEquivHmRBA_apply (x : Ext R M) :
    extEquivHmRBA R M x = omega R M x := by rfl
@[grind =] lemma extEquivHmRBA_symm_apply (c : HmRBA R M 2) :
    (extEquivHmRBA R M).symm c = upsilon R M c := by rfl

end OmegaAndEquiv

end ClassificationTheorem

section DualNumberBenchmark

/-- Modified Rota–Baxter operator $(a, b) \mapsto (0, a)$ of weight $0$ on `DualNumber ℚ`. -/
@[expose] def dualEpsOp : ModifiedRotaBaxterOp (0 : ℚ) (DualNumber ℚ) :=
  ModifiedRotaBaxterOp.ofIsModifiedRotaBaxterOp (RotaBaxter.dualEpsOp ℚ) fun x y ↦ by
    simpa only [zero_smul, add_zero] using
      (RotaBaxter.isRotaBaxterOperator_dualEpsOp ℚ).map_mul_map x y

lemma dualEpsOp_def :
    dualEpsOp = ModifiedRotaBaxterOp.ofIsModifiedRotaBaxterOp (RotaBaxter.dualEpsOp ℚ)
      fun x y ↦ by simpa only [zero_smul, add_zero] using
        (RotaBaxter.isRotaBaxterOperator_dualEpsOp ℚ).map_mul_map x y := rfl

lemma dualEpsOp_apply (x : DualNumber ℚ) : dualEpsOp x = RotaBaxter.dualEpsOp ℚ x := rfl
@[simp, grind =] lemma dualEpsOp_fst (x : DualNumber ℚ) : (dualEpsOp x).fst = 0 :=
  RotaBaxter.dualEpsOp_fst ℚ x
@[simp, grind =] lemma dualEpsOp_snd (x : DualNumber ℚ) : (dualEpsOp x).snd = x.fst :=
  RotaBaxter.dualEpsOp_snd ℚ x

/-- Standard multiplication bimodule $(\mathbb{Q}, 0)$ over $(\mathbb{Q}, 0)$ of weight $0$. -/
@[expose] def dualZeroBimodule :
    ModifiedRotaBaxterBimodule (0 : ℚ) (0 : ModifiedRotaBaxterOp (0 : ℚ) ℚ).toLinearMap ℚ :=
  ModifiedRotaBaxterBimodule.ofIsModifiedRotaBaxterBimodule
    (RotaBaxter.Bimodule.adjoint ℚ ℚ) (0 : ℚ →ₗ[ℚ] ℚ)
    ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

@[simp, grind =] lemma dualZeroBimodule_lsmul (a u : ℚ) :
    dualZeroBimodule.lsmul a u = a * u := rfl
@[simp, grind =] lemma dualZeroBimodule_rsmul (u a : ℚ) :
    dualZeroBimodule.rsmul u a = u * a := rfl
@[simp, grind =] lemma dualZeroBimodule_op :
    dualZeroBimodule.op = (0 : ℚ →ₗ[ℚ] ℚ) := rfl

/-- Non-split abelian extension $0 \to (\mathbb{Q}, 0) \to (\mathbb{Q}[\varepsilon],
\mathrm{dualEpsOp}) \to (\mathbb{Q}, 0) \to 0$. -/
@[expose] def dualEpsExtension :
    AbelianExtension (0 : ModifiedRotaBaxterOp (0 : ℚ) ℚ) (0 : ℚ →ₗ[ℚ] ℚ) where
  E := DualNumber ℚ; U := dualEpsOp
  i := ModifiedRotaBaxterHom.ofIsModifiedRotaBaxterHom
    ((TrivSqZeroExt.inrHom ℚ ℚ).comp (toTrivialMul ℚ ℚ).symm.toLinearMap)
    ⟨fun _ _ ↦ by simp, fun _ ↦ by
      simp only [ModifiedRotaBaxterOp.toLinearMap_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, TrivSqZeroExt.inrHom_apply, toTrivialMul_symm_trivialMulOp,
        LinearMap.zero_apply, TrivSqZeroExt.inr_zero]
      exact TrivSqZeroExt.ext (dualEpsOp_fst _)
        ((dualEpsOp_snd _).trans (TrivSqZeroExt.fst_inr ℚ _))⟩
  π := ModifiedRotaBaxterHom.ofIsModifiedRotaBaxterHom (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap
    ⟨fun x y ↦ map_mul (TrivSqZeroExt.fstHom ℚ ℚ ℚ) x y, fun _ ↦ by simp [dualEpsOp_fst]⟩
  i_injective := (TrivSqZeroExt.inr_injective (R := ℚ) (M := ℚ)).comp
    (toTrivialMul ℚ ℚ).symm.injective
  π_surjective a := ⟨TrivSqZeroExt.inl a, TrivSqZeroExt.fst_inl (M := ℚ) a⟩
  exact x := ⟨fun hx ↦ ⟨⟨x.snd⟩, TrivSqZeroExt.ext hx.symm rfl⟩,
    fun h ↦ by rcases h with ⟨t, rfl⟩; exact TrivSqZeroExt.fst_inr ℚ t.val⟩

/-- Split abelian extension $0 \to (\mathbb{Q}, 0) \to (\mathbb{Q}[\varepsilon], 0) \to
(\mathbb{Q}, 0) \to 0$ on `DualNumber ℚ`. -/
@[expose] def splitDualExtension :
    AbelianExtension (0 : ModifiedRotaBaxterOp (0 : ℚ) ℚ) (0 : ℚ →ₗ[ℚ] ℚ) where
  E := DualNumber ℚ; U := 0
  i := ModifiedRotaBaxterHom.ofIsModifiedRotaBaxterHom
    ((TrivSqZeroExt.inrHom ℚ ℚ).comp (toTrivialMul ℚ ℚ).symm.toLinearMap)
    ⟨fun _ _ ↦ by simp, fun _ ↦ by simp⟩
  π := ModifiedRotaBaxterHom.ofIsModifiedRotaBaxterHom (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap
    ⟨fun x y ↦ map_mul (TrivSqZeroExt.fstHom ℚ ℚ ℚ) x y, fun _ ↦ rfl⟩
  i_injective := (TrivSqZeroExt.inr_injective (R := ℚ) (M := ℚ)).comp
    (toTrivialMul ℚ ℚ).symm.injective
  π_surjective a := ⟨TrivSqZeroExt.inl a, TrivSqZeroExt.fst_inl (M := ℚ) a⟩
  exact x := ⟨fun hx ↦ ⟨⟨x.snd⟩, TrivSqZeroExt.ext hx.symm rfl⟩,
    fun h ↦ by rcases h with ⟨t, rfl⟩; exact TrivSqZeroExt.fst_inr ℚ t.val⟩

private def dualSection : ℚ →ₗ[ℚ] DualNumber ℚ := Algebra.linearMap ℚ (DualNumber ℚ)

private lemma dualSection_mul_sub (a b : ℚ) :
    dualSection a * dualSection b - dualSection (a * b) = 0 := by
  change TrivSqZeroExt.inl a * TrivSqZeroExt.inl b - TrivSqZeroExt.inl (a * b) = 0
  rw [TrivSqZeroExt.inl_mul_inl, sub_self]

private lemma dualSection_lsmul (a u : ℚ) :
    dualSection a * TrivSqZeroExt.inr u = TrivSqZeroExt.inr (a * u) := by
  change TrivSqZeroExt.inl a * TrivSqZeroExt.inr u = TrivSqZeroExt.inr (a * u)
  rw [TrivSqZeroExt.inl_mul_inr, smul_eq_mul]

private lemma dualSection_rsmul (u a : ℚ) :
    TrivSqZeroExt.inr u * dualSection a = TrivSqZeroExt.inr (u * a) := by
  change TrivSqZeroExt.inr u * TrivSqZeroExt.inl a = TrivSqZeroExt.inr (u * a)
  rw [TrivSqZeroExt.inr_mul_inl, op_smul_eq_mul]

/-- The induced bimodule on $(\mathbb{Q}, 0)$ for `dualEpsExtension` is `dualZeroBimodule`. -/
theorem dualEpsExtension_inducedBimodule :
    dualEpsExtension.inducedBimodule = dualZeroBimodule := by
  let s : ℚ →ₗ[ℚ] dualEpsExtension.E := dualSection
  have hs : dualEpsExtension.π.toLinearMap.comp s = LinearMap.id :=
    LinearMap.ext fun a ↦ TrivSqZeroExt.fst_inl (M := ℚ) a
  rw [dualEpsExtension.inducedBimodule_eq_of_section s hs]
  refine ModifiedRotaBaxterBimodule.ext
    (LinearMap.ext fun a ↦ LinearMap.ext fun u ↦ dualEpsExtension.inc_injective (by
      rw [AbelianExtension.sectionBimodule_lsmul_apply, AbelianExtension.inc_sectionLsmul,
        dualZeroBimodule_lsmul]; exact dualSection_lsmul a u))
    (LinearMap.ext fun u ↦ LinearMap.ext fun a ↦ dualEpsExtension.inc_injective (by
      rw [AbelianExtension.sectionBimodule_rsmul_apply, AbelianExtension.inc_sectionRsmul,
        dualZeroBimodule_rsmul]; exact dualSection_rsmul u a)) rfl

/-- The induced bimodule on $(\mathbb{Q}, 0)$ for `splitDualExtension` is `dualZeroBimodule`. -/
theorem splitDualExtension_inducedBimodule :
    splitDualExtension.inducedBimodule = dualZeroBimodule := by
  let s : ℚ →ₗ[ℚ] splitDualExtension.E := dualSection
  have hs : splitDualExtension.π.toLinearMap.comp s = LinearMap.id :=
    LinearMap.ext fun a ↦ TrivSqZeroExt.fst_inl (M := ℚ) a
  rw [splitDualExtension.inducedBimodule_eq_of_section s hs]
  refine ModifiedRotaBaxterBimodule.ext
    (LinearMap.ext fun a ↦ LinearMap.ext fun u ↦ splitDualExtension.inc_injective (by
      rw [AbelianExtension.sectionBimodule_lsmul_apply, AbelianExtension.inc_sectionLsmul,
        dualZeroBimodule_lsmul]; exact dualSection_lsmul a u))
    (LinearMap.ext fun u ↦ LinearMap.ext fun a ↦ splitDualExtension.inc_injective (by
      rw [AbelianExtension.sectionBimodule_rsmul_apply, AbelianExtension.inc_sectionRsmul,
        dualZeroBimodule_rsmul]; exact dualSection_rsmul u a)) rfl

/-- `dualEpsExtension` bundled with its induced bimodule `dualZeroBimodule`. -/
@[expose] def dualEpsExtensionWithBimodule :
    AbelianExtensionWithBimodule (0 : ModifiedRotaBaxterOp (0 : ℚ) ℚ) dualZeroBimodule where
  ext := dualEpsExtension; inducedBimodule_eq := dualEpsExtension_inducedBimodule

/-- `splitDualExtension` bundled with its induced bimodule `dualZeroBimodule`. -/
@[expose] def splitDualExtensionWithBimodule :
    AbelianExtensionWithBimodule (0 : ModifiedRotaBaxterOp (0 : ℚ) ℚ) dualZeroBimodule where
  ext := splitDualExtension; inducedBimodule_eq := splitDualExtension_inducedBimodule

/-- The $2$-cocycle $(0, \mathrm{id}_{\mathbb{Q}}) \in Z^2_{\mathrm{mRBA}}((\mathbb{Q}, 0),
(\mathbb{Q}, 0))$. -/
def dualEpsCocycle :
    mRBACocycles (0 : ModifiedRotaBaxterOp (0 : ℚ) ℚ) dualZeroBimodule 2 :=
  ⟨(0, (hochschildCochainOneEquiv ℚ ℚ ℚ).symm LinearMap.id), by
    rw [mRBATwoCocycle_iff]; exact ⟨fun _ _ _ ↦ by simp, fun _ _ ↦ by simp⟩⟩

/-- The cohomology class $[(0, \mathrm{id}_{\mathbb{Q}})] \in
H^2_{\mathrm{mRBA}}((\mathbb{Q}, 0), (\mathbb{Q}, 0))$ is nonzero. -/
theorem hmRBA_mk_dualEpsCocycle_ne_zero :
    HmRBA.mk (0 : ModifiedRotaBaxterOp (0 : ℚ) ℚ) dualZeroBimodule 2 dualEpsCocycle ≠ 0 := by
  intro h; rw [HmRBA.mk_eq_zero_iff, mRBATwoCoboundary_iff_exists_snd_zero] at h
  obtain ⟨θ₁, hθ₁⟩ := h
  have h2 := congrArg (fun p : MRBACochain (0 : ModifiedRotaBaxterOp (0 : ℚ) ℚ)
      dualZeroBimodule 2 ↦ p.2 (fun _ ↦ (1 : ℚ))) hθ₁
  rw [mRBADiff_succ_apply] at h2
  simp only [neg_apply, map_zero, neg_zero, zero_sub, psiMap_one_apply _ _ θ₁ 1] at h2
  have hzero : θ₁ (fun _ ↦ 0) = 0 := (hochschildCochainOneEquiv ℚ ℚ ℚ θ₁).map_zero
  change -(θ₁ (fun _ ↦ 0) - 0) = (1 : ℚ) at h2
  rw [hzero, sub_zero, neg_zero] at h2; exact zero_ne_one h2

/-- The classification map $\Omega$ sends the `DualNumber ℚ` extension to the nonzero class
$[(0, \mathrm{id}_{\mathbb{Q}})]$. -/
theorem omega_dualEpsExtension_eq :
    omega (0 : ModifiedRotaBaxterOp (0 : ℚ) ℚ) dualZeroBimodule
        (Ext.mk _ _ dualEpsExtensionWithBimodule) =
      HmRBA.mk (0 : ModifiedRotaBaxterOp (0 : ℚ) ℚ) dualZeroBimodule 2 dualEpsCocycle := by
  let s : ℚ →ₗ[ℚ] dualEpsExtensionWithBimodule.ext.E := dualSection
  have hs : dualEpsExtensionWithBimodule.ext.π.toLinearMap.comp s = LinearMap.id :=
    LinearMap.ext fun a ↦ TrivSqZeroExt.fst_inl (M := ℚ) a
  rw [omega_mk_eq _ _ dualEpsExtensionWithBimodule s hs]
  congr 1; apply Subtype.ext
  refine Prod.ext (MultilinearMap.ext fun v ↦ ?_) (MultilinearMap.ext fun v ↦ ?_)
  · have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    exact dualEpsExtensionWithBimodule.ext.inc_injective (by
      rw [hv, sectionCocycle_fst_apply, inc_sectionChi]
      change dualSection (v 0) * dualSection (v 1) - dualSection (v 0 * v 1) =
        dualEpsExtensionWithBimodule.ext.inc (0 : ℚ)
      rw [map_zero]; exact dualSection_mul_sub (v 0) (v 1))
  · have hv : v = fun _ ↦ v 0 := by ext i; fin_cases i; rfl
    exact dualEpsExtensionWithBimodule.ext.inc_injective (by
      rw [hv, sectionCocycle_snd_apply, inc_sectionPhi]
      refine (?_ : dualEpsOp (TrivSqZeroExt.inl (v 0)) - TrivSqZeroExt.inl (0 : ℚ) =
        TrivSqZeroExt.inr (v 0))
      rw [TrivSqZeroExt.inl_zero, sub_zero]
      exact TrivSqZeroExt.ext (dualEpsOp_fst _) (dualEpsOp_snd _))

/-- The classification map $\Omega$ sends the split `DualNumber ℚ` extension to $0$. -/
theorem omega_splitDualExtension_eq :
    omega (0 : ModifiedRotaBaxterOp (0 : ℚ) ℚ) dualZeroBimodule
        (Ext.mk _ _ splitDualExtensionWithBimodule) = 0 := by
  let s : ℚ →ₗ[ℚ] splitDualExtensionWithBimodule.ext.E := dualSection
  have hs : splitDualExtensionWithBimodule.ext.π.toLinearMap.comp s = LinearMap.id :=
    LinearMap.ext fun a ↦ TrivSqZeroExt.fst_inl (M := ℚ) a
  rw [omega_mk_eq _ _ splitDualExtensionWithBimodule s hs,
    ← map_zero (HmRBA.mk (0 : ModifiedRotaBaxterOp (0 : ℚ) ℚ) dualZeroBimodule 2)]
  congr 1; apply Subtype.ext
  refine Prod.ext (MultilinearMap.ext fun v ↦ ?_) (MultilinearMap.ext fun v ↦ ?_)
  · have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    exact splitDualExtensionWithBimodule.ext.inc_injective (by
      rw [hv, sectionCocycle_fst_apply, inc_sectionChi]
      change dualSection (v 0) * dualSection (v 1) - dualSection (v 0 * v 1) =
        splitDualExtensionWithBimodule.ext.inc (0 : ℚ)
      rw [map_zero]; exact dualSection_mul_sub (v 0) (v 1))
  · have hv : v = fun _ ↦ v 0 := by ext i; fin_cases i; rfl
    exact splitDualExtensionWithBimodule.ext.inc_injective (by
      rw [hv, sectionCocycle_snd_apply, inc_sectionPhi]
      change (0 : ModifiedRotaBaxterOp (0 : ℚ) (DualNumber ℚ)) (dualSection (v 0)) -
        dualSection 0 = splitDualExtensionWithBimodule.ext.inc (0 : ℚ)
      simp only [ModifiedRotaBaxterOp.zero_apply, map_zero, sub_self]; rfl)

/-- `dualEpsExtension` is not isomorphic as an abelian extension to `splitDualExtension`. -/
theorem dualEpsExtension_not_iso_splitDualExtension :
    IsEmpty (AbelianExtension.Iso dualEpsExtension splitDualExtension) := by
  refine ⟨fun φ ↦ ?_⟩
  have h1 : dualEpsExtension.U (1 : DualNumber ℚ) = dualEpsExtension.inc (1 : ℚ) :=
    TrivSqZeroExt.ext rfl rfl
  have h3 := φ.equiv.map_op (1 : DualNumber ℚ)
  change (0 : DualNumber ℚ) = φ.equiv (dualEpsExtension.U (1 : DualNumber ℚ)) at h3
  rw [h1, φ.comp_inc] at h3
  exact one_ne_zero (congrArg TrivSqZeroExt.snd (h3.symm : TrivSqZeroExt.inr (1 : ℚ) = 0))

/-- `dualEpsExtension` is not isomorphic as an abelian extension to the split semidirect
extension `twistedExtension 0`. -/
theorem dualEpsExtension_not_iso_twistedZero :
    IsEmpty (AbelianExtension.Iso dualEpsExtension
      (twistedExtension (0 : mRBACocycles (0 : ModifiedRotaBaxterOp (0 : ℚ) ℚ)
        dualZeroBimodule 2))) := by
  refine ⟨fun φ ↦ ?_⟩
  let z0 : mRBACocycles (0 : ModifiedRotaBaxterOp (0 : ℚ) ℚ) dualZeroBimodule 2 := 0
  let x : TwistedSemidirect dualZeroBimodule.toBimodule (toHochschildCocycle z0) :=
    φ.equiv (1 : DualNumber ℚ)
  have h1 : dualEpsExtension.U (1 : DualNumber ℚ) = dualEpsExtension.inc (1 : ℚ) :=
    TrivSqZeroExt.ext rfl rfl
  have h0 : twistedOp z0 x = 0 :=
    TwistedSemidirect.ext (ModifiedRotaBaxterOp.zero_apply _) (by simp [z0])
  have h3 := φ.equiv.map_op (1 : DualNumber ℚ)
  change twistedOp z0 x = φ.equiv (dualEpsExtension.U (1 : DualNumber ℚ)) at h3
  rw [h0, h1, φ.comp_inc] at h3
  change (0 : TwistedSemidirect dualZeroBimodule.toBimodule (toHochschildCocycle z0)) =
    ⟨0, (1 : ℚ)⟩ at h3
  exact one_ne_zero (congrArg TwistedSemidirect.snd h3.symm)

/-- The extension classes of `dualEpsExtensionWithBimodule` and `splitDualExtensionWithBimodule`
are distinct in `Ext`. -/
theorem ext_mk_dualEpsExtension_ne_split :
    Ext.mk _ _ dualEpsExtensionWithBimodule ≠ Ext.mk _ _ splitDualExtensionWithBimodule := by
  intro h; rw [Ext.mk_eq_mk_iff] at h
  exact dualEpsExtension_not_iso_splitDualExtension.false h.some

/-- `HmRBA (0 : ModifiedRotaBaxterOp (0 : ℚ) ℚ) dualZeroBimodule 2` is nontrivial. -/
theorem nontrivial_hmRBA_dualZeroBimodule :
    Nontrivial (HmRBA (0 : ModifiedRotaBaxterOp (0 : ℚ) ℚ) dualZeroBimodule 2) :=
  ⟨⟨HmRBA.mk _ _ 2 dualEpsCocycle, 0, hmRBA_mk_dualEpsCocycle_ne_zero⟩⟩

/-- `Ext (0 : ModifiedRotaBaxterOp (0 : ℚ) ℚ) dualZeroBimodule` is nontrivial. -/
theorem nontrivial_ext_dualZeroBimodule :
    Nontrivial (Ext (0 : ModifiedRotaBaxterOp (0 : ℚ) ℚ) dualZeroBimodule) :=
  ⟨⟨Ext.mk _ _ dualEpsExtensionWithBimodule, Ext.mk _ _ splitDualExtensionWithBimodule,
    ext_mk_dualEpsExtension_ne_split⟩⟩

end DualNumberBenchmark

end Papers.arxiv_2207_02273
