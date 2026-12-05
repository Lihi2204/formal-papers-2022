module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Militaru, "Crossed products of
   4-algebras. Applications", arXiv:2204.09474, https://arxiv.org/abs/2204.09474, DOI:
   https://doi.org/10.1016/j.jalgebra.2022.10.002. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09474.NonAbelianCohomology

/-!
# Scalar Crossed Flags, $\mathrm{H}^2_\lambda(A, k)$, and Single-Product Algebras

Section 3a of G. Militaru, *Crossed products of $4$-algebras. Applications*
(`main.tex`, lines 740–849): `\prlabel{cohocflag}`,
`\colabel{hoccal1ab}`, and `\exlabel{calcexp}`. All results hold under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2204_09474

open FourAlgebra

/-! ### 1. Scalar crossed flags `CF(A)` and `A_{(λ, f)}` (`\prlabel{cohocflag}`) -/

section ScalarFlagDefs
variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
/-- Scalar `A`-action `a ▷ x = lam a * x` on `R` induced by `lam : A →ₗ[R] R`. -/
def scalarFlagAct (lam : A →ₗ[R] R) : A →ₗ[R] R →ₗ[R] R := (LinearMap.mul R R).comp lam
theorem scalarFlagAct_def (lam : A →ₗ[R] R) :
    scalarFlagAct lam = (LinearMap.mul R R).comp lam := by rfl
@[simp, grind =] theorem scalarFlagAct_apply (lam : A →ₗ[R] R) (a : A) (x : R) :
    scalarFlagAct lam a x = lam a * x := by rfl
private theorem act_eval_eq (act : A →ₗ[R] R →ₗ[R] R) (a : A) (x : R) :
    act a x = act a 1 * x := by
  calc act a x = act a (x • (1 : R)) := by simp
    _ = act a 1 * x := by rw [map_smul, smul_eq_mul, mul_comm]
private def actToScalar (act : A →ₗ[R] R →ₗ[R] R) : A →ₗ[R] R := act.flip 1
private theorem scalarFlagAct_actToScalar (act : A →ₗ[R] R →ₗ[R] R) :
    scalarFlagAct (actToScalar act) = act :=
  LinearMap.ext fun a ↦ LinearMap.ext fun x ↦ (act_eval_eq act a x).symm
private theorem actToScalar_scalarFlagAct (lam : A →ₗ[R] R) :
    actToScalar (scalarFlagAct lam) = lam := by ext a; simp [actToScalar]
end ScalarFlagDefs

section ScalarFlagPairs
variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
/-- Compatibility conditions (`\eqlabel{coflag11}`) for `(lam, f)` in `CF(A)`. -/
def IsScalarFlagPair (lam : A →ₗ[R] R) (f : A →ₗ[R] A →ₗ[R] R) : Prop :=
  (∀ a b : A, f a b = f b a) ∧
    (∀ a : A, f (a * a) (a * a) + (2 : R) • (lam (a * a) * f a a) = 0) ∧
    (∀ a : A, lam a * lam (a * a) = 0)
theorem isScalarFlagPair_def (lam : A →ₗ[R] R) (f : A →ₗ[R] A →ₗ[R] R) : IsScalarFlagPair lam f =
    ((∀ a b : A, f a b = f b a) ∧ (∀ a : A, f (a * a) (a * a) + (2 : R) • (lam (a * a) * f a a)
      = 0) ∧ (∀ a : A, lam a * lam (a * a) = 0)) := by rfl
@[simp, grind =] theorem isScalarFlagPair_iff (lam : A →ₗ[R] R) (f : A →ₗ[R] A →ₗ[R] R) :
    IsScalarFlagPair lam f ↔ (∀ a b : A, f a b = f b a) ∧
      (∀ a : A, f (a * a) (a * a) + (2 : R) • (lam (a * a) * f a a) = 0) ∧
      (∀ a : A, lam a * lam (a * a) = 0) := Iff.rfl
end ScalarFlagPairs

/-- The set `CF(A)` of all scalar crossed flag pairs `(lam, f)` for `A`. -/
def scalarFlags (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A] :
    Set ((A →ₗ[R] R) × (A →ₗ[R] A →ₗ[R] R)) := {p | IsScalarFlagPair p.1 p.2}
theorem scalarFlags_def (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] : scalarFlags R A = {p | IsScalarFlagPair p.1 p.2} := by rfl
@[simp, grind =] theorem mem_scalarFlags_iff (R A : Type*) [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] (p : (A →ₗ[R] R) × (A →ₗ[R] A →ₗ[R] R)) :
    p ∈ scalarFlags R A ↔ IsScalarFlagPair p.1 p.2 := Iff.rfl

private theorem cancel_two_smul_scalar {R V : Type*} [Semiring R] [Invertible (2 : R)]
    [AddCommMonoid V] [Module R V] {x : V} (hx : (2 : R) • x = 0) : x = 0 := by
  rw [← one_smul R x, ← invOf_mul_self (2 : R), mul_smul, hx, smul_zero]

/-- Over any reduced commutative ring `R`, the only `4`-algebra multiplication on `R` is `0`. -/
theorem isFourAlgMul_eq_zero_of_isReduced {R : Type*} [CommRing R] [IsReduced R]
    (mulV : R →ₗ[R] R →ₗ[R] R) (hmul : IsFourAlgMul mulV) : mulV = 0 := by
  have hm (x y : R) : mulV x y = x * y * mulV 1 1 := by
    calc mulV x y = mulV (x • (1 : R)) (y • (1 : R)) := by simp
      _ = y • x • mulV 1 1 := by simp only [map_smul, LinearMap.smul_apply]
      _ = x * y * mulV 1 1 := by simp only [smul_eq_mul]; ring
  have h4 := ((isFourAlgMul_iff mulV).mp hmul).2 1
  rw [hm (mulV 1 1) (mulV 1 1)] at h4
  have hcube : (mulV 1 1) ^ 3 = 0 := by simpa [pow_succ, pow_two] using h4
  exact LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by
    simp [hm x y, IsNilpotent.eq_zero ⟨3, hcube⟩]

/-- Equivalence between `IsCrossedTriple (scalarFlagAct lam) f 0` and `IsScalarFlagPair lam f`. -/
theorem isCrossedTriple_scalarFlagAct_iff {R A : Type*} [CommRing R] [Invertible (2 : R)]
    [NonUnitalNonAssocRing A] [Module R A] (lam : A →ₗ[R] R) (f : A →ₗ[R] A →ₗ[R] R) :
    IsCrossedTriple (scalarFlagAct lam) f (0 : R →ₗ[R] R →ₗ[R] R) ↔ IsScalarFlagPair lam f := by
  rw [abelianKernel_isCrossedTriple_iff, isModule_iff, isScalarFlagPair_iff]
  refine ⟨fun ⟨hm, hs, h2⟩ ↦ ⟨hs, fun a ↦ by simpa using h2 a,
      fun a ↦ by simpa [mul_comm] using hm a 1⟩,
    fun ⟨hs, h2, h3⟩ ↦ ⟨fun a _ ↦ by
      simp only [scalarFlagAct_apply]
      rw [← mul_assoc, mul_comm (lam (a * a)) (lam a), h3 a, zero_mul],
      hs, fun a ↦ by simpa using h2 a⟩⟩

section ScalarCrossedSystemEquiv
variable {R A : Type*} [CommRing R] [IsReduced R] [Invertible (2 : R)]
  [NonUnitalNonAssocRing A] [Module R A]
/-- Bijection `\prlabel{cohocflag}` between `CS(A, R)` and `CF(A)` over any reduced commutative
ring `R` with `2` invertible (covering every field `k` with `Invertible (2 : k)`). -/
def crossedSystemsScalarEquiv : crossedSystems R A R ≃ scalarFlags R A where
  toFun c :=
    have hm0 := isFourAlgMul_eq_zero_of_isReduced c.1.2.2
      ((isCrossedTriple_iff _ _ _).mp ((mem_crossedSystems_iff R A R c.1).mp c.2)).1.1
    ⟨(actToScalar c.1.1, c.1.2.1), (mem_scalarFlags_iff R A _).mpr <|
      (isCrossedTriple_scalarFlagAct_iff _ _).mp (by
        have hc0 := (mem_crossedSystems_iff R A R c.1).mp c.2
        rwa [scalarFlagAct_actToScalar, ← hm0])⟩
  invFun p := ⟨(scalarFlagAct p.1.1, p.1.2, 0), (mem_crossedSystems_iff R A R _).mpr
    ((isCrossedTriple_scalarFlagAct_iff _ _).mpr ((mem_scalarFlags_iff R A p.1).mp p.2))⟩
  left_inv c := Subtype.ext <| by
    have hm0 := isFourAlgMul_eq_zero_of_isReduced c.1.2.2
      ((isCrossedTriple_iff _ _ _).mp ((mem_crossedSystems_iff R A R c.1).mp c.2)).1.1
    rcases c with ⟨⟨_, _, _⟩, _⟩
    exact Prod.ext (scalarFlagAct_actToScalar _) (Prod.ext rfl hm0.symm)
  right_inv p := Subtype.ext <| Prod.ext (actToScalar_scalarFlagAct _) rfl
@[simp, grind =] theorem crossedSystemsScalarEquiv_apply_fst_apply (c : crossedSystems R A R)
    (a : A) : (crossedSystemsScalarEquiv c).1.1 a = c.1.1 a 1 := by rfl
@[simp, grind =] theorem crossedSystemsScalarEquiv_apply_snd (c : crossedSystems R A R) :
    (crossedSystemsScalarEquiv c).1.2 = c.1.2.1 := by rfl
@[simp, grind =] theorem crossedSystemsScalarEquiv_symm_apply_fst (p : scalarFlags R A) :
    ((crossedSystemsScalarEquiv (R := R) (A := A)).symm p).1.1 = scalarFlagAct p.1.1 := by rfl
@[simp, grind =] theorem crossedSystemsScalarEquiv_symm_apply_snd (p : scalarFlags R A) :
    ((crossedSystemsScalarEquiv (R := R) (A := A)).symm p).1.2 = (p.1.2, 0) := by rfl
end ScalarCrossedSystemEquiv

/-- The scalar crossed extension `A_{(λ, f)} := CrossedProduct (scalarFlagAct λ) f 0`. -/
abbrev ScalarExt {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
    (lam : A →ₗ[R] R) (f : A →ₗ[R] A →ₗ[R] R) : Type _ :=
  CrossedProduct (scalarFlagAct lam) f (0 : R →ₗ[R] R →ₗ[R] R)
/-- Explicit multiplication law in `A_{(λ, f)}` (`\eqlabel{patratnul}`). -/
theorem scalarExt_mul {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
    (lam : A →ₗ[R] R) (f : A →ₗ[R] A →ₗ[R] R) (x y : R) (a b : A) :
    (⟨x, a⟩ * ⟨y, b⟩ : ScalarExt lam f) = ⟨lam a * y + lam b * x + f a b, a * b⟩ := by
  ext <;> simp [CrossedProduct.mul_fst, CrossedProduct.mul_snd, scalarFlagAct_apply]
/-- A scalar crossed flag pair `(lam, f)` equips `ScalarExt lam f` with a `4`-algebra
structure. -/
theorem IsScalarFlagPair.isFourAlgebra {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [IsFourAlgebra A] {lam : A →ₗ[R] R} {f : A →ₗ[R] A →ₗ[R] R}
    (hp : IsScalarFlagPair lam f) : IsFourAlgebra (ScalarExt lam f) := by
  refine IsCrossedTriple.isFourAlgebra_crossedProduct ((isCrossedTriple_iff _ _ _).mpr
    ⟨⟨(isFourAlgMul_iff _).mpr ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩, hp.1⟩,
      fun a ↦ by simpa using hp.2.1 a, fun a _ ↦ ?_⟩)
  simp only [LinearMap.zero_apply, map_zero, zero_add, add_zero, smul_zero, scalarFlagAct_apply]
  rw [← mul_assoc, mul_comm (lam (a * a)) (lam a), hp.2.2 a, zero_mul, smul_zero]
/-- `ScalarExt lam f` is a `4`-algebra iff `IsScalarFlagPair lam f` when `2` is invertible. -/
theorem isFourAlgebra_scalarExt_iff {R A : Type*} [CommRing R] [Invertible (2 : R)]
    [NonUnitalNonAssocRing A] [Module R A] [IsFourAlgebra A] (lam : A →ₗ[R] R)
    (f : A →ₗ[R] A →ₗ[R] R) : IsFourAlgebra (ScalarExt lam f) ↔ IsScalarFlagPair lam f :=
  (isFourAlgebra_crossedProduct_iff (scalarFlagAct lam) f (0 : R →ₗ[R] R →ₗ[R] R)).trans
    (isCrossedTriple_scalarFlagAct_iff lam f)
/-- Basis `{g, eᵢ | i ∈ ι}` of `ScalarExt lam f` attached to `b` (`\eqlabel{primaalg}`). -/
noncomputable def scalarExtBasis {R A ι : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] (lam : A →ₗ[R] R) (f : A →ₗ[R] A →ₗ[R] R) (b : Module.Basis ι R A) :
    Module.Basis (Unit ⊕ ι) R (ScalarExt lam f) :=
  ((Module.Basis.singleton Unit R).prod b).map
    { toFun := fun p ↦ ⟨p.1, p.2⟩, invFun := fun u ↦ (u.fst, u.snd), left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp, grind =] theorem scalarExtBasis_inl {R A ι : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] (lam : A →ₗ[R] R) (f : A →ₗ[R] A →ₗ[R] R)
    (b : Module.Basis ι R A) : scalarExtBasis lam f b (Sum.inl ()) = ⟨1, 0⟩ := by
  simp [scalarExtBasis]
@[simp, grind =] theorem scalarExtBasis_inr {R A ι : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] (lam : A →ₗ[R] R) (f : A →ₗ[R] A →ₗ[R] R)
    (b : Module.Basis ι R A) (i : ι) : scalarExtBasis lam f b (Sum.inr i) = ⟨0, b i⟩ := by
  simp [scalarExtBasis]
/-- Basis multiplication rules (`\eqlabel{primaalg}`) in `ScalarExt lam f`. -/
theorem scalarExt_basis_mul {R A ι : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] (lam : A →ₗ[R] R) (f : A →ₗ[R] A →ₗ[R] R) (b : ι → A) :
    let g : ScalarExt lam f := ⟨1, 0⟩; let e : ι → ScalarExt lam f := fun i ↦ ⟨0, b i⟩
    g * g = 0 ∧ (∀ i : ι, e i * g = lam (b i) • g ∧ g * e i = lam (b i) • g) ∧
      (∀ i j : ι, e i * e j = ⟨0, b i * b j⟩ + f (b i) (b j) • g) :=
  ⟨by ext <;> simp, fun _ ↦ ⟨by ext <;> simp [scalarExt_mul], by ext <;> simp [scalarExt_mul]⟩,
    fun _ _ ↦ by ext <;> simp [scalarExt_mul]⟩

private def transportEquiv {R A V₁ V₂ : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] [AddCommMonoid V₁] [Module R V₁] [AddCommMonoid V₂] [Module R V₂]
    (e : V₁ ≃ₗ[R] V₂) {act : A →ₗ[R] V₁ →ₗ[R] V₁} {f : A →ₗ[R] A →ₗ[R] V₁}
    {mulV : V₁ →ₗ[R] V₁ →ₗ[R] V₁} {act' : A →ₗ[R] V₂ →ₗ[R] V₂} {f' : A →ₗ[R] A →ₗ[R] V₂}
    {m' : V₂ →ₗ[R] V₂ →ₗ[R] V₂} (ha : ∀ a x, e (act a x) = act' a (e x))
    (hf : ∀ a b, e (f a b) = f' a b) (hm : ∀ x y, e (mulV x y) = m' (e x) (e y)) :
    CrossedProduct act f mulV ≃ₙₐ[R] CrossedProduct act' f' m' where
  toFun u := ⟨e u.fst, u.snd⟩; invFun u := ⟨e.symm u.fst, u.snd⟩
  left_inv u := CrossedProduct.ext (e.symm_apply_apply u.fst) rfl
  right_inv u := CrossedProduct.ext (e.apply_symm_apply u.fst) rfl
  map_mul' _ _ := CrossedProduct.ext (by simp [CrossedProduct.mul_fst, ha, hf, hm]) rfl
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- Surjection with 1-dimensional kernel (`\prlabel{cohocflag}`, lines 760–762): over `[Field k]`
with `2` invertible, a `4`-algebra `B` admits a surjective `π : B →ₙₐ[k] A` with
`finrank k (ker π) = 1` iff `B ≃ₙₐ[k] CrossedProduct (scalarFlagAct p.1.1) p.1.2 0`. -/
theorem exists_surjective_finrank_ker_eq_one_iff_scalarExt {k A B : Type*} [Field k]
    [Invertible (2 : k)] [NonUnitalNonAssocRing A] [Module k A] [IsFourAlgebra A]
    [NonUnitalNonAssocRing B] [Module k B] [IsScalarTower k B B] [SMulCommClass k B B]
    [IsFourAlgebra B] :
    (∃ π : B →ₙₐ[k] A, Function.Surjective π ∧
        Module.finrank k (LinearMap.ker (π : B →ₗ[k] A)) = 1) ↔
      ∃ p : scalarFlags k A,
        Nonempty (B ≃ₙₐ[k] CrossedProduct (scalarFlagAct p.1.1) p.1.2 0) := by
  constructor
  · rintro ⟨π, hπ, hdim⟩
    obtain ⟨act, f, hCT, e, _⟩ := surjection_crossedProduct_isomorphism π hπ
    have : Module.Finite k (LinearMap.ker (π : B →ₗ[k] A)) :=
      Module.finite_of_finrank_pos (by omega)
    let eKer : LinearMap.ker (π : B →ₗ[k] A) ≃ₗ[k] k :=
      (Module.finBasisOfFinrankEq k _ hdim).equivFun.trans (LinearEquiv.funUnique (Fin 1) k k)
    let act' := ((LinearEquiv.refl k A).arrowCongr (eKer.arrowCongr eKer)) act
    let f' := ((LinearEquiv.refl k A).arrowCongr ((LinearEquiv.refl k A).arrowCongr eKer)) f
    let m' := (eKer.arrowCongr (eKer.arrowCongr eKer)) (mulKer π)
    let c : crossedSystems k A k := ⟨(act', f', m'), (mem_crossedSystems_iff _ _ _ _).mpr
      ((isFourAlgebra_crossedProduct_iff _ _ _).mp ((isFourAlgebra_congr (transportEquiv eKer
        (act' := act') (f' := f') (m' := m') (by simp [act', LinearEquiv.arrowCongr_apply])
        (by simp [f', LinearEquiv.arrowCongr_apply])
        (by simp [m', LinearEquiv.arrowCongr_apply]))).mp hCT.isFourAlgebra_crossedProduct))⟩
    let p := crossedSystemsScalarEquiv c
    have hc : (crossedSystemsScalarEquiv (R := k) (A := A)).symm p = c :=
      crossedSystemsScalarEquiv.symm_apply_apply c
    have ha : act' = scalarFlagAct p.1.1 := congrArg (fun q : _ ↦ q.1.1) hc.symm
    have hf : f' = p.1.2 := congrArg (fun q : _ ↦ q.1.2.1) hc.symm
    have hm : m' = 0 := congrArg (fun q : _ ↦ q.1.2.2) hc.symm
    exact ⟨p, ⟨e.symm.trans (transportEquiv eKer
      (fun a x ↦ by rw [← ha]; simp [act', LinearEquiv.arrowCongr_apply])
      (fun a b ↦ by rw [← hf]; simp [f', LinearEquiv.arrowCongr_apply])
      (fun x y ↦ by rw [← hm]; simp [m', LinearEquiv.arrowCongr_apply]))⟩⟩
  · rintro ⟨p, ⟨e⟩⟩
    let π := CrossedProduct.sndHom.comp e.toNonUnitalAlgHom
    refine ⟨π, CrossedProduct.sndHom_surjective.comp e.surjective, ?_⟩
    let eK : k ≃ₗ[k] LinearMap.ker (π : B →ₗ[k] A) :=
      { toFun := fun x ↦ ⟨e.symm ⟨x, 0⟩, by simp [π]⟩, invFun := fun u ↦ (e u.1).fst,
        left_inv := fun _ ↦ by simp,
        right_inv := fun ⟨_, hu⟩ ↦ Subtype.ext <|
          e.injective (CrossedProduct.ext (by simp) (by simpa [π] using hu.symm)),
        map_add' := fun x y ↦ Subtype.ext (by
          change e.symm ⟨x + y, 0⟩ = e.symm ⟨x, 0⟩ + e.symm ⟨y, 0⟩
          rw [← map_add]; congr 1; ext <;> simp),
        map_smul' := fun c x ↦ Subtype.ext (by
          change e.symm ⟨c • x, 0⟩ = c • e.symm ⟨x, 0⟩
          rw [← map_smul]; congr 1; ext <;> simp) }
    rw [← eK.finrank_eq, Module.finrank_self]

/-! ### 2. Scalar cohomology `H²_λ(A, k)` and `GH²(A, k)` (`\colabel{hoccal1ab}`) -/

section ScalarFlagEquivDefs
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
/-- Equivalence relation `≈` on `scalarFlags R A` (`\eqlabel{flagrel}`). -/
def IsScalarFlagEquiv (p p' : scalarFlags R A) : Prop := p.1.1 = p'.1.1 ∧ ∃ r : A →ₗ[R] R,
  ∀ a b : A, p.1.2 a b = p'.1.2 a b + p'.1.1 a * r b + p'.1.1 b * r a - r (a * b)
theorem isScalarFlagEquiv_def (p p' : scalarFlags R A) : IsScalarFlagEquiv p p' =
    (p.1.1 = p'.1.1 ∧ ∃ r : A →ₗ[R] R, ∀ a b : A,
      p.1.2 a b = p'.1.2 a b + p'.1.1 a * r b + p'.1.1 b * r a - r (a * b)) := by rfl
@[simp, grind =] theorem isScalarFlagEquiv_iff (p p' : scalarFlags R A) :
    IsScalarFlagEquiv p p' ↔ p.1.1 = p'.1.1 ∧ ∃ r : A →ₗ[R] R, ∀ a b : A,
      p.1.2 a b = p'.1.2 a b + p'.1.1 a * r b + p'.1.1 b * r a - r (a * b) := Iff.rfl
/-- `IsScalarFlagEquiv` is an equivalence relation on `scalarFlags R A`. -/
theorem equivalence_isScalarFlagEquiv : Equivalence (IsScalarFlagEquiv (R := R) (A := A)) :=
  ⟨fun _ ↦ ⟨rfl, 0, fun _ _ ↦ by simp⟩,
   fun ⟨h, r, hr⟩ ↦ ⟨h.symm, -r, fun a b ↦ by simp only [LinearMap.neg_apply, h, hr a b]; ring⟩,
   fun ⟨h1, r₁, hr₁⟩ ⟨h2, r₂, hr₂⟩ ↦ ⟨h1.trans h2, r₁ + r₂, fun a b ↦ by
     have ha := hr₁ a b; simp only [LinearMap.add_apply, h2] at ha ⊢; rw [ha, hr₂ a b]; ring⟩⟩
end ScalarFlagEquivDefs

/-- Setoid of cohomologous scalar crossed flags on `scalarFlags R A`. -/
def scalarFlagsSetoid (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A] :
    Setoid (scalarFlags R A) := ⟨IsScalarFlagEquiv, equivalence_isScalarFlagEquiv⟩
@[simp, grind =] theorem scalarFlagsSetoid_r {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] (p₁ p₂ : scalarFlags R A) :
    (scalarFlagsSetoid R A).r p₁ p₂ ↔ IsScalarFlagEquiv p₁ p₂ := Iff.rfl

section ScalarCocycleDefs
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
/-- Predicate that `f : A →ₗ[R] A →ₗ[R] R` is a symmetric `λ`-cocycle. -/
def IsScalarCocycle (lam : A →ₗ[R] R) (f : A →ₗ[R] A →ₗ[R] R) : Prop :=
  (∀ a b : A, f a b = f b a) ∧ ∀ a : A, f (a * a) (a * a) + (2 : R) • (lam (a * a) * f a a) = 0
theorem isScalarCocycle_def (lam : A →ₗ[R] R) (f : A →ₗ[R] A →ₗ[R] R) :
    IsScalarCocycle lam f = ((∀ a b : A, f a b = f b a) ∧
      ∀ a : A, f (a * a) (a * a) + (2 : R) • (lam (a * a) * f a a) = 0) := by rfl
@[simp, grind =] theorem isScalarCocycle_iff (lam : A →ₗ[R] R) (f : A →ₗ[R] A →ₗ[R] R) :
    IsScalarCocycle lam f ↔ (∀ a b : A, f a b = f b a) ∧
      ∀ a : A, f (a * a) (a * a) + (2 : R) • (lam (a * a) * f a a) = 0 := Iff.rfl
end ScalarCocycleDefs

/-- The set `Z²_λ(A, R)` of symmetric `λ`-cocycles for `lam : A →ₗ[R] R`. -/
def ScalarCocycleSet (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    (lam : A →ₗ[R] R) : Set (A →ₗ[R] A →ₗ[R] R) := {f | IsScalarCocycle lam f}
theorem scalarCocycleSet_def (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    (lam : A →ₗ[R] R) : ScalarCocycleSet R A lam = {f | IsScalarCocycle lam f} := by rfl
@[simp, grind =] theorem mem_scalarCocycleSet_iff {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] (lam : A →ₗ[R] R) (f : A →ₗ[R] A →ₗ[R] R) :
    f ∈ ScalarCocycleSet R A lam ↔ IsScalarCocycle lam f := Iff.rfl

section ScalarCocycleEquivDefs
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
/-- Equivalence `f ≈^λ f'` on `ScalarCocycleSet R A lam` (`\eqlabel{flagrelb}`). -/
def IsScalarCocycleEquiv (lam : A →ₗ[R] R) (f f' : ScalarCocycleSet R A lam) : Prop :=
  ∃ r : A →ₗ[R] R, ∀ a b : A, f.1 a b = f'.1 a b + lam a * r b + lam b * r a - r (a * b)
theorem isScalarCocycleEquiv_def (lam : A →ₗ[R] R) (f f' : ScalarCocycleSet R A lam) :
    IsScalarCocycleEquiv lam f f' = (∃ r : A →ₗ[R] R,
      ∀ a b : A, f.1 a b = f'.1 a b + lam a * r b + lam b * r a - r (a * b)) := by rfl
@[simp, grind =] theorem isScalarCocycleEquiv_iff (lam : A →ₗ[R] R)
    (f f' : ScalarCocycleSet R A lam) : IsScalarCocycleEquiv lam f f' ↔ ∃ r : A →ₗ[R] R,
      ∀ a b : A, f.1 a b = f'.1 a b + lam a * r b + lam b * r a - r (a * b) := Iff.rfl
/-- `IsScalarCocycleEquiv lam` is an equivalence relation on `ScalarCocycleSet R A lam`. -/
theorem equivalence_isScalarCocycleEquiv (lam : A →ₗ[R] R) :
    Equivalence (IsScalarCocycleEquiv (R := R) (A := A) lam) :=
  ⟨fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩,
   fun ⟨r, hr⟩ ↦ ⟨-r, fun a b ↦ by simp only [LinearMap.neg_apply, hr a b]; ring⟩,
   fun ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ ↦
     ⟨r₁ + r₂, fun a b ↦ by simp only [LinearMap.add_apply, hr₁ a b, hr₂ a b]; ring⟩⟩
end ScalarCocycleEquivDefs

/-- Setoid of `λ`-cohomologous cocycles on `ScalarCocycleSet R A lam`. -/
def scalarCocycleSetoid (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    (lam : A →ₗ[R] R) : Setoid (ScalarCocycleSet R A lam) :=
  ⟨IsScalarCocycleEquiv lam, equivalence_isScalarCocycleEquiv lam⟩
@[simp, grind =] theorem scalarCocycleSetoid_r {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] (lam : A →ₗ[R] R) (f₁ f₂ : ScalarCocycleSet R A lam) :
    (scalarCocycleSetoid R A lam).r f₁ f₂ ↔ IsScalarCocycleEquiv lam f₁ f₂ := Iff.rfl

/-- Second scalar cohomology group `\mathrm{H}^2_{\lambda}(A, R)` (lines 810–811). -/
@[expose] def H2Scalar (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    (lam : A →ₗ[R] R) : Type _ := Quotient (scalarCocycleSetoid R A lam)
theorem h2Scalar_mk_eq_iff {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    (lam : A →ₗ[R] R) (f₁ f₂ : ScalarCocycleSet R A lam) :
    Quotient.mk (scalarCocycleSetoid R A lam) f₁ =
      Quotient.mk (scalarCocycleSetoid R A lam) f₂ ↔ IsScalarCocycleEquiv lam f₁ f₂ :=
  Quotient.eq (r := scalarCocycleSetoid R A lam)

section ScalarDecomposition
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
/-- Decomposition `CF(A) / ≈ ≃ ∐_{λ} H²_λ(A, R)`
(`\colabel{hoccal1ab}`, `\eqlabel{astaedefol}`). -/
def scalarFlagsQuotientEquivSigma :
    Quotient (scalarFlagsSetoid R A) ≃
      Σ lam : {lam : A →ₗ[R] R // ∀ a : A, lam a * lam (a * a) = 0}, H2Scalar R A lam.1 where
  toFun := Quotient.lift
    (fun p ↦ have hp := (isScalarFlagPair_iff _ _).mp ((mem_scalarFlags_iff R A p.1).mp p.2)
      ⟨⟨p.1.1, hp.2.2⟩, Quotient.mk (scalarCocycleSetoid R A p.1.1) ⟨p.1.2,
        (mem_scalarCocycleSet_iff _ _).mpr ((isScalarCocycle_iff _ _).mpr ⟨hp.1, hp.2.1⟩)⟩⟩)
    (fun p₁ p₂ h ↦ by
      obtain ⟨hlam, r, hr⟩ := (isScalarFlagEquiv_iff p₁ p₂).mp ((scalarFlagsSetoid_r p₁ p₂).mp h)
      rcases p₁ with ⟨⟨_, _⟩, _⟩; rcases p₂ with ⟨⟨_, _⟩, _⟩
      dsimp only at hlam hr ⊢; subst hlam; exact congrArg _ (Quotient.sound ⟨r, hr⟩))
  invFun s := Quotient.lift
    (fun f ↦ have hf := (isScalarCocycle_iff _ _).mp ((mem_scalarCocycleSet_iff s.1.1 f.1).mp f.2)
      Quotient.mk (scalarFlagsSetoid R A) ⟨(s.1.1, f.1),
        (mem_scalarFlags_iff R A _).mpr ((isScalarFlagPair_iff _ _).mpr ⟨hf.1, hf.2, s.1.2⟩)⟩)
    (fun _ _ h ↦ Quotient.sound ((scalarFlagsSetoid_r _ _).mpr
      ⟨rfl, (isScalarCocycleEquiv_iff _ _ _).mp ((scalarCocycleSetoid_r s.1.1 _ _).mp h)⟩)) s.2
  left_inv := Quotient.ind fun _ ↦ rfl
  right_inv s := by rcases s with ⟨_, q⟩; exact Quotient.inductionOn q fun _ ↦ rfl

variable [IsReduced R] [Invertible (2 : R)]
/-- Characterization of `IsCohomologous` on `crossedSystems R A R` via
`crossedSystemsScalarEquiv` (`\eqlabel{flagrel}`). -/
theorem isCohomologous_iff_isScalarFlagEquiv (c₁ c₂ : crossedSystems R A R) :
    IsCohomologous c₁ c₂ ↔
      IsScalarFlagEquiv (crossedSystemsScalarEquiv c₁) (crossedSystemsScalarEquiv c₂) := by
  have hm1 : c₁.1.2.2 = 0 := isFourAlgMul_eq_zero_of_isReduced _
    ((isCrossedTriple_iff _ _ _).mp ((mem_crossedSystems_iff R A R c₁.1).mp c₁.2)).1.1
  have hm2 : c₂.1.2.2 = 0 := isFourAlgMul_eq_zero_of_isReduced _
    ((isCrossedTriple_iff _ _ _).mp ((mem_crossedSystems_iff R A R c₂.1).mp c₂.2)).1.1
  rw [isCohomologous_iff, isScalarFlagEquiv_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨_, r, hact, hf⟩
    refine ⟨LinearMap.ext fun a ↦ by simpa [hm2] using hact a 1, r, fun a b ↦ ?_⟩
    have h := hf a b; rw [hm2, LinearMap.zero_apply, LinearMap.zero_apply, add_zero,
      act_eval_eq _ a (r b), act_eval_eq _ b (r a)] at h; exact h
  · rintro ⟨hlam, r, hf⟩; refine ⟨hm1.trans hm2.symm, r, fun a x ↦ ?_, fun a b ↦ ?_⟩
    · simp only [hm2, LinearMap.zero_apply, add_zero]
      have ha1 : c₁.1.1 a 1 = c₂.1.1 a 1 := LinearMap.congr_fun hlam a
      rw [act_eval_eq c₁.1.1 a x, act_eval_eq c₂.1.1 a x, ha1]
    · rw [hm2, LinearMap.zero_apply, LinearMap.zero_apply, add_zero,
        act_eval_eq _ a (r b), act_eval_eq _ b (r a)]; exact hf a b
/-- Isomorphism `GH²(A, R) ≃ CF(A) / ≈` (`\colabel{hoccal1ab}`). -/
def globalH2EquivScalarFlagsQuotient : GlobalH2 R A R ≃ Quotient (scalarFlagsSetoid R A) where
  toFun := Quotient.lift
    (fun c ↦ Quotient.mk (scalarFlagsSetoid R A) (crossedSystemsScalarEquiv c))
    (fun c₁ c₂ h ↦ Quotient.sound ((scalarFlagsSetoid_r _ _).mpr
      ((isCohomologous_iff_isScalarFlagEquiv c₁ c₂).mp ((crossedSystemsSetoid_r c₁ c₂).mp h))))
  invFun := Quotient.lift
    (fun p ↦ Quotient.mk (crossedSystemsSetoid R A R) (crossedSystemsScalarEquiv.symm p))
    (fun p₁ p₂ h ↦ Quotient.sound ((crossedSystemsSetoid_r _ _).mpr <| by
      rw [isCohomologous_iff_isScalarFlagEquiv, crossedSystemsScalarEquiv.apply_symm_apply,
        crossedSystemsScalarEquiv.apply_symm_apply]; exact (scalarFlagsSetoid_r p₁ p₂).mp h))
  left_inv := Quotient.ind fun c ↦ congrArg _ (crossedSystemsScalarEquiv.symm_apply_apply c)
  right_inv := Quotient.ind fun p ↦ congrArg _ (crossedSystemsScalarEquiv.apply_symm_apply p)
@[simp, grind =] theorem globalH2EquivScalarFlagsQuotient_apply (c : crossedSystems R A R) :
    globalH2EquivScalarFlagsQuotient (Quotient.mk (crossedSystemsSetoid R A R) c) =
      Quotient.mk (scalarFlagsSetoid R A) (crossedSystemsScalarEquiv c) := by rfl
@[simp, grind =] theorem globalH2EquivScalarFlagsQuotient_symm_apply (p : scalarFlags R A) :
    (globalH2EquivScalarFlagsQuotient (R := R) (A := A)).symm
        (Quotient.mk (scalarFlagsSetoid R A) p) =
      Quotient.mk (crossedSystemsSetoid R A R) (crossedSystemsScalarEquiv.symm p) := by rfl
/-- Main scalar cohomology decomposition (`\colabel{hoccal1ab}`, `\eqlabel{astaedefol}`):
`GH²(A, R) ≃ ∐_{λ} H²_λ(A, R)` over `λ : A →ₗ[R] R` with `∀ a, λ a * λ (a * a) = 0`. -/
def globalH2ScalarEquiv : GlobalH2 R A R ≃
    Σ lam : {lam : A →ₗ[R] R // ∀ a : A, lam a * lam (a * a) = 0}, H2Scalar R A lam.1 :=
  globalH2EquivScalarFlagsQuotient.trans scalarFlagsQuotientEquivSigma
@[simp] theorem globalH2ScalarEquiv_apply (q : GlobalH2 R A R) :
    globalH2ScalarEquiv q =
      scalarFlagsQuotientEquivSigma (globalH2EquivScalarFlagsQuotient q) := by rfl
@[simp] theorem globalH2ScalarEquiv_symm_apply
    (s : Σ lam : {lam : A →ₗ[R] R // ∀ a : A, lam a * lam (a * a) = 0}, H2Scalar R A lam.1) :
    (globalH2ScalarEquiv (R := R) (A := A)).symm s =
      globalH2EquivScalarFlagsQuotient.symm (scalarFlagsQuotientEquivSigma.symm s) := by rfl
end ScalarDecomposition

/-! ### 3. Single-product algebra example (`\exlabel{calcexp}`) -/

section SingleProductExample
private theorem zero_ne_last_fin (n : ℕ) [NeZero n] : (0 : Fin (n + 1)) ≠ Fin.last n :=
  fun h ↦ NeZero.ne n (by simpa [Fin.ext_iff] using h.symm)
private theorem zero_ne_one_fin (n : ℕ) [NeZero n] : (0 : Fin (n + 1)) ≠ 1 := fun h ↦ by
  have hv := congrArg Fin.val h; simp [Nat.mod_eq_of_lt (Nat.succ_lt_succ (NeZero.pos n))] at hv

section SingleProdBasic
variable (R : Type*) [CommRing R] (n : ℕ)
/-- Bilinear multiplication on `Fin (n + 1) → R` with `e₀ * e₁ = e₁ * e₀ = e_n` and all other
basis products zero (`\exlabel{calcexp}`). -/
def singleProdMul : (Fin (n + 1) → R) →ₗ[R] (Fin (n + 1) → R) →ₗ[R] (Fin (n + 1) → R) :=
  (LinearMap.proj 0).smulRight ((LinearMap.proj 1).smulRight (Pi.single (Fin.last n) 1)) +
    (LinearMap.proj 1).smulRight ((LinearMap.proj 0).smulRight (Pi.single (Fin.last n) 1))
@[simp, grind =] theorem singleProdMul_apply (x y : Fin (n + 1) → R) :
    singleProdMul R n x y = (x 0 * y 1 + x 1 * y 0) • Pi.single (Fin.last n) 1 := by
  simp [singleProdMul, add_smul, smul_smul, mul_comm]
/-- The `(n + 1)`-dimensional single-product `4`-algebra
`LinearMap.BilinAlg (singleProdMul R n)`. -/
abbrev singleProdAlg : Type _ := LinearMap.BilinAlg (singleProdMul R n)
/-- For every commutative ring `R` and `n ≥ 1`, `singleProdAlg R n` is a `4`-algebra. -/
theorem isFourAlgebra_singleProdAlg [NeZero n] : IsFourAlgebra (singleProdAlg R n) := by
  rw [isFourAlgebra_bilinAlg_iff, isFourAlgMul_iff]
  refine ⟨fun x y ↦ by simp only [singleProdMul_apply]; congr 1; ring,
    fun x ↦ by simp [singleProdMul_apply, zero_ne_last_fin n]⟩
/-- Standard basis element `eᵢ = δᵢ` of `singleProdAlg R n` for `i : Fin (n + 1)`. -/
def singleProdBasis (i : Fin (n + 1)) : singleProdAlg R n := ⟨Pi.single i 1⟩
theorem singleProdBasis_def (i : Fin (n + 1)) : singleProdBasis R n i = ⟨Pi.single i 1⟩ := by rfl
@[simp, grind =] theorem singleProdBasis_val (i : Fin (n + 1)) :
    (singleProdBasis R n i).val = Pi.single i 1 := by rfl
/-- The elements `singleProdBasis R n i` form an `R`-basis of `singleProdAlg R n`. -/
noncomputable def singleProdAlgBasis : Module.Basis (Fin (n + 1)) R (singleProdAlg R n) :=
  (Pi.basisFun R (Fin (n + 1))).map (LinearMap.toBilinAlg (singleProdMul R n))
@[simp, grind =] theorem singleProdAlgBasis_apply (i : Fin (n + 1)) :
    singleProdAlgBasis R n i = singleProdBasis R n i := by
  apply LinearMap.BilinAlg.ext; simp [singleProdAlgBasis, singleProdBasis, Pi.basisFun_apply]
@[simp] theorem singleProdBasis_mul_zero_one [NeZero n] :
    singleProdBasis R n 0 * singleProdBasis R n 1 = singleProdBasis R n (Fin.last n) := by
  apply LinearMap.BilinAlg.ext
  simp [LinearMap.BilinAlg.mul_val, zero_ne_one_fin n, (zero_ne_one_fin n).symm]
@[simp] theorem singleProdBasis_mul_one_zero [NeZero n] :
    singleProdBasis R n 1 * singleProdBasis R n 0 = singleProdBasis R n (Fin.last n) := by
  apply LinearMap.BilinAlg.ext
  simp [LinearMap.BilinAlg.mul_val, zero_ne_one_fin n, (zero_ne_one_fin n).symm]
theorem singleProdBasis_mul_eq_zero {i j : Fin (n + 1)}
    (hij : ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))) :
    singleProdBasis R n i * singleProdBasis R n j = 0 := by
  apply LinearMap.BilinAlg.ext
  have hp1 : (Pi.single i (1 : R) : Fin (n + 1) → R) 0 *
      (Pi.single j (1 : R) : Fin (n + 1) → R) 1 = 0 := by
    rcases not_and_or.mp (fun h ↦ hij (Or.inl h)) with h | h <;> simp [Ne.symm h]
  have hp2 : (Pi.single i (1 : R) : Fin (n + 1) → R) 1 *
      (Pi.single j (1 : R) : Fin (n + 1) → R) 0 = 0 := by
    rcases not_and_or.mp (fun h ↦ hij (Or.inr h)) with h | h <;> simp [Ne.symm h]
  simp [LinearMap.BilinAlg.mul_val, hp1, hp2]
end SingleProdBasic

theorem singleProdAlg_eq_sum_basis {R : Type*} [CommRing R] {n : ℕ} (a : singleProdAlg R n) :
    a = ∑ i : Fin (n + 1), a.val i • singleProdBasis R n i := by
  apply (LinearMap.ofBilinAlg (singleProdMul R n)).injective
  rw [map_sum]; ext j; simp [LinearMap.ofBilinAlg_apply, map_smul, Pi.single_apply]

/-- The vector space `Sym_{n+1}^0(R)` of `(n + 1) × (n + 1)` symmetric matrices with
`(Fin.last n, Fin.last n)`-entry equal to `0`. -/
@[ext] structure SymZeroMatrix (R : Type*) [Zero R] (n : ℕ) where
  /-- Underlying `(n + 1) × (n + 1)` matrix. -/ val : Matrix (Fin (n + 1)) (Fin (n + 1)) R
  /-- Symmetry condition `valᵀ = val`. -/ isSymm : val.IsSymm
  /-- Vanishing `(last n, last n)` entry. -/ last_last : val (Fin.last n) (Fin.last n) = 0
/-- Zero element `0` in `SymZeroMatrix R n`. -/
instance instZeroSymZeroMatrix {R : Type*} [Zero R] {n : ℕ} : Zero (SymZeroMatrix R n) :=
  ⟨⟨0, Matrix.ext fun _ _ ↦ rfl, rfl⟩⟩
/-- Inhabited instance on `SymZeroMatrix R n`. -/
instance instInhabitedSymZeroMatrix {R : Type*} [Zero R] {n : ℕ} :
    Inhabited (SymZeroMatrix R n) := ⟨0⟩
@[simp, grind =] theorem SymZeroMatrix.zero_val {R : Type*} [Zero R] {n : ℕ} :
    (0 : SymZeroMatrix R n).val = 0 := by rfl
/-- Pointwise addition on `SymZeroMatrix R n`. -/
instance instAddSymZeroMatrix {R : Type*} [AddZeroClass R] {n : ℕ} :
    Add (SymZeroMatrix R n) :=
  ⟨fun M N ↦ ⟨M.val + N.val, Matrix.ext fun i j ↦ by simp [M.isSymm.apply, N.isSymm.apply],
    by simp [M.last_last, N.last_last]⟩⟩
@[simp, grind =] theorem SymZeroMatrix.add_val {R : Type*} [AddZeroClass R] {n : ℕ}
    (M N : SymZeroMatrix R n) : (M + N).val = M.val + N.val := by rfl
/-- Pointwise negation on `SymZeroMatrix R n`. -/
instance instNegSymZeroMatrix {R : Type*} [NegZeroClass R] {n : ℕ} :
    Neg (SymZeroMatrix R n) :=
  ⟨fun M ↦ ⟨-M.val, Matrix.ext fun i j ↦ by simp [M.isSymm.apply], by simp [M.last_last]⟩⟩
@[simp, grind =] theorem SymZeroMatrix.neg_val {R : Type*} [NegZeroClass R] {n : ℕ}
    (M : SymZeroMatrix R n) : (-M).val = -M.val := by rfl
/-- Pointwise subtraction on `SymZeroMatrix R n`. -/
instance instSubSymZeroMatrix {R : Type*} [AddGroup R] {n : ℕ} :
    Sub (SymZeroMatrix R n) :=
  ⟨fun M N ↦ ⟨M.val - N.val, Matrix.ext fun i j ↦ by simp [M.isSymm.apply, N.isSymm.apply],
    by simp [M.last_last, N.last_last]⟩⟩
@[simp, grind =] theorem SymZeroMatrix.sub_val {R : Type*} [AddGroup R] {n : ℕ}
    (M N : SymZeroMatrix R n) : (M - N).val = M.val - N.val := by rfl
/-- Scalar multiplication on `SymZeroMatrix R n`. -/
instance instSMulSymZeroMatrix {S R : Type*} [Zero R] [SMulZeroClass S R] {n : ℕ} :
    SMul S (SymZeroMatrix R n) :=
  ⟨fun c M ↦ ⟨c • M.val, Matrix.ext fun i j ↦ by simp [M.isSymm.apply],
    by simp [M.last_last]⟩⟩
@[simp, grind =] theorem SymZeroMatrix.smul_val {S R : Type*} [Zero R] [SMulZeroClass S R]
    {n : ℕ} (c : S) (M : SymZeroMatrix R n) : (c • M).val = c • M.val := by rfl
/-- Additive commutative monoid structure on `SymZeroMatrix R n`. -/
instance instAddCommMonoidSymZeroMatrix {R : Type*} [AddCommMonoid R] {n : ℕ} :
    AddCommMonoid (SymZeroMatrix R n) where
  add_assoc _ _ _ := SymZeroMatrix.ext (add_assoc _ _ _)
  zero_add _ := SymZeroMatrix.ext (zero_add _)
  add_zero _ := SymZeroMatrix.ext (add_zero _)
  nsmul := (· • ·)
  nsmul_zero _ := SymZeroMatrix.ext (zero_smul _ _)
  nsmul_succ k _ := SymZeroMatrix.ext (succ_nsmul _ k)
  add_comm _ _ := SymZeroMatrix.ext (add_comm _ _)
/-- Additive commutative group structure on `SymZeroMatrix R n`. -/
instance instAddCommGroupSymZeroMatrix {R : Type*} [AddCommGroup R] {n : ℕ} :
    AddCommGroup (SymZeroMatrix R n) :=
  { instAddCommMonoidSymZeroMatrix (R := R) (n := n) with
    neg := Neg.neg
    sub := Sub.sub
    sub_eq_add_neg _ _ := SymZeroMatrix.ext (sub_eq_add_neg _ _)
    zsmul := (· • ·)
    zsmul_zero' _ := SymZeroMatrix.ext (zero_smul _ _)
    zsmul_succ' k M := SymZeroMatrix.ext (by
      change ((k : ℤ) + 1) • M.val = (k : ℤ) • M.val + M.val; rw [add_zsmul, one_zsmul])
    zsmul_neg' k M := SymZeroMatrix.ext (by
      change Int.negSucc k • M.val = -(((k : ℤ) + 1) • M.val)
      rw [negSucc_zsmul, ← natCast_zsmul, Nat.cast_add, Nat.cast_one])
    neg_add_cancel _ := SymZeroMatrix.ext (neg_add_cancel _) }
/-- `S`-module structure on `SymZeroMatrix R n` for any `[Semiring S]` acting on `R`. -/
instance instModuleSymZeroMatrix {S R : Type*} [Semiring S] [AddCommMonoid R] [Module S R]
    {n : ℕ} : Module S (SymZeroMatrix R n) where
  one_smul _ := SymZeroMatrix.ext (one_smul _ _)
  mul_smul _ _ _ := SymZeroMatrix.ext (mul_smul _ _ _)
  smul_zero _ := SymZeroMatrix.ext (smul_zero _)
  smul_add _ _ _ := SymZeroMatrix.ext (smul_add _ _ _)
  add_smul _ _ _ := SymZeroMatrix.ext (add_smul _ _ _)
  zero_smul _ := SymZeroMatrix.ext (zero_smul _ _)

/-- Extend `v : Fin n → R` to `Fin (n + 1) → R` by `0` at `Fin.last n`. -/
def singleProdLamExtend {R : Type*} [Zero R] {n : ℕ} (v : Fin n → R) : Fin (n + 1) → R :=
  Fin.lastCases 0 v
@[simp, grind =] theorem singleProdLamExtend_castSucc {R : Type*} [Zero R] {n : ℕ} (v : Fin n → R)
    (t : Fin n) : singleProdLamExtend v t.castSucc = v t := Fin.lastCases_castSucc t
@[simp, grind =] theorem singleProdLamExtend_last {R : Type*} [Zero R] {n : ℕ}
    (v : Fin n → R) : singleProdLamExtend v (Fin.last n) = 0 := Fin.lastCases_last

section SingleProdBilinear
variable (R : Type*) [CommRing R] (n : ℕ)
/-- Functional `singleProdAlg R n →ₗ[R] R` sending `e_t ↦ v t` (`t < n`) and `e_last ↦ 0`. -/
def singleProdLamOfVec (v : Fin n → R) : singleProdAlg R n →ₗ[R] R where
  toFun a := ∑ t : Fin n, a.val t.castSucc * v t
  map_add' _ _ := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [mul_assoc, Finset.mul_sum]
theorem singleProdLamOfVec_apply (v : Fin n → R) (a : singleProdAlg R n) :
    singleProdLamOfVec R n v a = ∑ t : Fin n, a.val t.castSucc * v t := by rfl
@[simp] theorem singleProdLamOfVec_basis (v : Fin n → R) (i : Fin (n + 1)) :
    singleProdLamOfVec R n v (singleProdBasis R n i) = singleProdLamExtend v i := by
  rw [singleProdLamOfVec_apply]
  exact Fin.lastCases (by simp [Fin.castSucc_ne_last])
    (fun t ↦ by simp [Pi.single_apply, Fin.castSucc_inj]) i
/-- Bilinear form on `singleProdAlg R n` associated to an `(n + 1) × (n + 1)` matrix `M`. -/
def singleProdBilinOfMatrix (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    singleProdAlg R n →ₗ[R] singleProdAlg R n →ₗ[R] R :=
  (Matrix.toBilin' M).compl₁₂ (LinearMap.ofBilinAlg (singleProdMul R n)).toLinearMap
    (LinearMap.ofBilinAlg (singleProdMul R n)).toLinearMap
theorem singleProdBilinOfMatrix_apply (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (a b : singleProdAlg R n) : singleProdBilinOfMatrix R n M a b =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), a.val i * M i j * b.val j := by
  simp only [singleProdBilinOfMatrix, LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.ofBilinAlg_apply, Matrix.toBilin'_apply', dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp] theorem singleProdBilinOfMatrix_basis (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i j : Fin (n + 1)) :
    singleProdBilinOfMatrix R n M (singleProdBasis R n i) (singleProdBasis R n j) = M i j := by
  rw [singleProdBilinOfMatrix_apply]; simp [Pi.single_apply]
end SingleProdBilinear

private theorem singleProdAlg_sq_eq {R : Type*} [CommRing R] {n : ℕ} (a : singleProdAlg R n) :
    a * a = ((2 : R) * a.val 0 * a.val 1) • singleProdBasis R n (Fin.last n) := by
  apply LinearMap.BilinAlg.ext; simp [LinearMap.BilinAlg.mul_val]; congr 1; ring
private theorem singleProdBilin_symm_of_matrix {R : Type*} [CommRing R] {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hM : M.IsSymm) (a b : singleProdAlg R n) :
    singleProdBilinOfMatrix R n M a b = singleProdBilinOfMatrix R n M b a := by
  rw [singleProdBilinOfMatrix_apply, singleProdBilinOfMatrix_apply, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hM.apply i j]; ring
private theorem singleProdBilin_eq_of_entries {R : Type*} [CommRing R] {n : ℕ}
    (f : singleProdAlg R n →ₗ[R] singleProdAlg R n →ₗ[R] R) : singleProdBilinOfMatrix R n
      (Matrix.of fun i j ↦ f (singleProdBasis R n i) (singleProdBasis R n j)) = f := by
  refine LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ ?_
  conv_lhs => rw [singleProdAlg_eq_sum_basis a, singleProdAlg_eq_sum_basis b]
  conv_rhs => rw [singleProdAlg_eq_sum_basis a, singleProdAlg_eq_sum_basis b]
  simp [Finset.mul_sum]

/-- Characterization of scalar crossed flags on `singleProdAlg R n` over any reduced commutative
ring `R` with `2` invertible (`\exlabel{calcexp}`). -/
theorem isScalarFlagPair_singleProdAlg_iff {R : Type*} [CommRing R] [IsReduced R]
    [Invertible (2 : R)] {n : ℕ} [NeZero n] (lam : singleProdAlg R n →ₗ[R] R)
    (f : singleProdAlg R n →ₗ[R] singleProdAlg R n →ₗ[R] R) :
    IsScalarFlagPair lam f ↔ (∀ a b : singleProdAlg R n, f a b = f b a) ∧
      f (singleProdBasis R n (Fin.last n)) (singleProdBasis R n (Fin.last n)) = 0 ∧
      lam (singleProdBasis R n (Fin.last n)) = 0 := by
  rw [isScalarFlagPair_iff]; constructor
  · rintro ⟨hsymm, h2, h3⟩
    let e0 := singleProdBasis R n 0; let e1 := singleProdBasis R n 1
    let eL := singleProdBasis R n (Fin.last n); have h10 := (zero_ne_one_fin n).symm
    have hsq (a : singleProdAlg R n) : lam a * ((2 : R) * a.val 0 * a.val 1 * lam eL) = 0 := by
      have ha := h3 a; rwa [singleProdAlg_sq_eq, map_smul, smul_eq_mul] at ha
    have hlam_last : lam eL = 0 := by
      refine IsNilpotent.eq_zero ⟨2, cancel_two_smul_scalar (R := R) ?_⟩
      have ha : (lam e0 + lam e1) * ((2 : R) * lam eL) = 0 := by
        simpa [e0, e1, h10, map_add, smul_eq_mul] using hsq (e0 + e1)
      by_cases h1L : (1 : Fin (n + 1)) = Fin.last n
      · have he1L : lam e1 = lam eL := by simp [e1, eL, h1L]
        have hb : (lam e0 - lam eL) * (-(2 : R) * lam eL) = 0 := by
          simpa [e0, e1, h10, he1L, map_sub, smul_eq_mul] using hsq (e0 - e1)
        rw [he1L] at ha; exact cancel_two_smul_scalar (R := R)
          (by simp only [smul_eq_mul]; linear_combination ha + hb)
      · have hb : (lam e0 + lam e1 + lam eL) * ((2 : R) * lam eL) = 0 := by
          simpa [e0, e1, eL, h10, (zero_ne_last_fin n).symm, Ne.symm h1L, map_add,
            smul_eq_mul] using hsq (e0 + e1 + eL)
        rw [smul_eq_mul]; linear_combination hb - ha
    have ha0 : (e0 + e1) * (e0 + e1) = (2 : R) • eL := by
      rw [singleProdAlg_sq_eq]; simp [e0, e1, eL, h10]
    have hf4 := h2 (e0 + e1)
    simp only [ha0, map_smul, LinearMap.smul_apply, smul_eq_mul, hlam_last, mul_zero, zero_mul,
      add_zero] at hf4
    exact ⟨hsymm, cancel_two_smul_scalar (R := R) (cancel_two_smul_scalar (R := R)
      (by simpa only [smul_eq_mul] using hf4)), hlam_last⟩
  · rintro ⟨hsymm, hf_last, hlam_last⟩
    exact ⟨hsymm,
      fun _ ↦ by simp [singleProdAlg_sq_eq, map_smul, smul_eq_mul, hf_last, hlam_last],
      fun _ ↦ by simp [singleProdAlg_sq_eq, map_smul, smul_eq_mul, hlam_last]⟩

section SingleProdFlagsEquiv
variable (R : Type*) [CommRing R] [IsReduced R] [Invertible (2 : R)] (n : ℕ) [NeZero n]
/-- Explicit bijection `CF(singleProdAlg R n) ≃ (Fin n → R) × SymZeroMatrix R n`
(`\exlabel{calcexp}`). -/
def scalarFlagsSingleProdAlgEquiv :
    scalarFlags R (singleProdAlg R n) ≃ (Fin n → R) × SymZeroMatrix R n where
  toFun p :=
    have hp := (isScalarFlagPair_singleProdAlg_iff p.1.1 p.1.2).mp
      ((mem_scalarFlags_iff R (singleProdAlg R n) p.1).mp p.2)
    (fun t ↦ p.1.1 (singleProdBasis R n t.castSucc),
      ⟨Matrix.of fun i j ↦ p.1.2 (singleProdBasis R n i) (singleProdBasis R n j),
        Matrix.ext fun _ _ ↦ hp.1 _ _, hp.2.1⟩)
  invFun q := ⟨(singleProdLamOfVec R n q.1, singleProdBilinOfMatrix R n q.2.val),
    (mem_scalarFlags_iff R (singleProdAlg R n) _).mpr
      ((isScalarFlagPair_singleProdAlg_iff _ _).mpr ⟨singleProdBilin_symm_of_matrix q.2.isSymm,
        by rw [singleProdBilinOfMatrix_basis]; exact q.2.last_last, by simp⟩)⟩
  left_inv p := Subtype.ext <| by
    have hp := (isScalarFlagPair_singleProdAlg_iff p.1.1 p.1.2).mp
      ((mem_scalarFlags_iff R (singleProdAlg R n) p.1).mp p.2)
    refine Prod.ext (LinearMap.ext fun a ↦ ?_) (singleProdBilin_eq_of_entries p.1.2)
    conv_rhs => rw [singleProdAlg_eq_sum_basis a]
    simp [Fin.sum_univ_castSucc, hp.2.2, singleProdLamOfVec_apply]
  right_inv q := by ext <;> simp
@[simp, grind =] theorem scalarFlagsSingleProdAlgEquiv_apply_fst
    (p : scalarFlags R (singleProdAlg R n)) (t : Fin n) :
    (scalarFlagsSingleProdAlgEquiv R n p).1 t = p.1.1 (singleProdBasis R n t.castSucc) := by rfl
@[simp, grind =] theorem scalarFlagsSingleProdAlgEquiv_apply_snd_val
    (p : scalarFlags R (singleProdAlg R n)) (i j : Fin (n + 1)) :
    (scalarFlagsSingleProdAlgEquiv R n p).2.val i j =
      p.1.2 (singleProdBasis R n i) (singleProdBasis R n j) := by rfl
@[simp, grind =] theorem scalarFlagsSingleProdAlgEquiv_symm_apply_fst
    (q : (Fin n → R) × SymZeroMatrix R n) :
    ((scalarFlagsSingleProdAlgEquiv R n).symm q).1.1 = singleProdLamOfVec R n q.1 := by rfl
@[simp, grind =] theorem scalarFlagsSingleProdAlgEquiv_symm_apply_snd
    (q : (Fin n → R) × SymZeroMatrix R n) :
    ((scalarFlagsSingleProdAlgEquiv R n).symm q).1.2 =
      singleProdBilinOfMatrix R n q.2.val := by rfl
end SingleProdFlagsEquiv

section SingleProdSymZeroEquivDefs
variable {R : Type*} [CommRing R] {n : ℕ} (lam : Fin n → R)
/-- Equivalence relation `≈_λ` on `SymZeroMatrix R n` (`\exlabel{calcexp}`, lines 844–848). -/
def SingleProdSymZeroEquiv (M M' : SymZeroMatrix R n) : Prop :=
  ∃ r : singleProdAlg R n →ₗ[R] R, ∀ i j : Fin (n + 1),
    M.val i j = M'.val i j + singleProdLamExtend lam i * r (singleProdBasis R n j) +
      singleProdLamExtend lam j * r (singleProdBasis R n i) -
      r (singleProdBasis R n i * singleProdBasis R n j)
theorem singleProdSymZeroEquiv_def (M M' : SymZeroMatrix R n) :
    SingleProdSymZeroEquiv lam M M' = (∃ r : singleProdAlg R n →ₗ[R] R, ∀ i j : Fin (n + 1),
      M.val i j = M'.val i j + singleProdLamExtend lam i * r (singleProdBasis R n j) +
        singleProdLamExtend lam j * r (singleProdBasis R n i) -
        r (singleProdBasis R n i * singleProdBasis R n j)) := by rfl
@[simp, grind =] theorem singleProdSymZeroEquiv_iff (M M' : SymZeroMatrix R n) :
    SingleProdSymZeroEquiv lam M M' ↔ ∃ r : singleProdAlg R n →ₗ[R] R, ∀ i j : Fin (n + 1),
      M.val i j = M'.val i j + singleProdLamExtend lam i * r (singleProdBasis R n j) +
        singleProdLamExtend lam j * r (singleProdBasis R n i) -
        r (singleProdBasis R n i * singleProdBasis R n j) := Iff.rfl
/-- `SingleProdSymZeroEquiv lam` is an equivalence relation on `SymZeroMatrix R n`. -/
theorem equivalence_singleProdSymZeroEquiv :
    Equivalence (SingleProdSymZeroEquiv (R := R) (n := n) lam) :=
  ⟨fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩,
   fun ⟨r, hr⟩ ↦ ⟨-r, fun i j ↦ by simp only [LinearMap.neg_apply, hr i j]; ring⟩,
   fun ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ ↦
     ⟨r₁ + r₂, fun i j ↦ by simp only [LinearMap.add_apply, hr₁ i j, hr₂ i j]; ring⟩⟩
end SingleProdSymZeroEquivDefs

/-- Setoid of `≈_λ`-equivalent matrices in `SymZeroMatrix R n`. -/
def singleProdSymZeroSetoid (R : Type*) [CommRing R] (n : ℕ) (lam : Fin n → R) :
    Setoid (SymZeroMatrix R n) :=
  ⟨SingleProdSymZeroEquiv lam, equivalence_singleProdSymZeroEquiv lam⟩
@[simp] theorem singleProdSymZeroSetoid_r (R : Type*) [CommRing R] (n : ℕ)
    (lam : Fin n → R) (M₁ M₂ : SymZeroMatrix R n) :
    (singleProdSymZeroSetoid R n lam).r M₁ M₂ ↔ SingleProdSymZeroEquiv lam M₁ M₂ := Iff.rfl

section SingleProdGlobalH2
variable (R : Type*) [CommRing R] [IsReduced R] [Invertible (2 : R)] (n : ℕ) [NeZero n]
private def symZeroMatrixEquivScalarCocycle (lam : Fin n → R) :
    SymZeroMatrix R n ≃ ScalarCocycleSet R (singleProdAlg R n) (singleProdLamOfVec R n lam) where
  toFun M := ⟨singleProdBilinOfMatrix R n M.val, (mem_scalarCocycleSet_iff _ _).mpr
    ⟨singleProdBilin_symm_of_matrix M.isSymm,
      fun _ ↦ by simp [singleProdAlg_sq_eq, map_smul, smul_eq_mul, M.last_last]⟩⟩
  invFun f :=
    have hf := (mem_scalarCocycleSet_iff _ _).mp f.2
    have hfp : IsScalarFlagPair (singleProdLamOfVec R n lam) f.1 := (isScalarFlagPair_iff _ _).mpr
      ⟨hf.1, hf.2, fun _ ↦ by rw [singleProdAlg_sq_eq, map_smul, smul_eq_mul]; simp⟩
    ⟨Matrix.of fun i j ↦ f.1 (singleProdBasis R n i) (singleProdBasis R n j),
      Matrix.ext fun _ _ ↦ hf.1 _ _, ((isScalarFlagPair_singleProdAlg_iff _ _).mp hfp).2.1⟩
  left_inv M := by ext _ _; simp
  right_inv f := Subtype.ext (singleProdBilin_eq_of_entries f.1)
private theorem singleProdSymZeroEquiv_iff_isScalarCocycleEquiv (lam : Fin n → R)
    (M₁ M₂ : SymZeroMatrix R n) : SingleProdSymZeroEquiv lam M₁ M₂ ↔
      IsScalarCocycleEquiv (singleProdLamOfVec R n lam)
        (symZeroMatrixEquivScalarCocycle R n lam M₁)
        (symZeroMatrixEquivScalarCocycle R n lam M₂) := by
  rw [singleProdSymZeroEquiv_iff, isScalarCocycleEquiv_iff]
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨r, fun a b ↦ ?_⟩, fun ⟨r, hr⟩ ↦ ⟨r, fun i j ↦ by
    simpa [symZeroMatrixEquivScalarCocycle] using
      hr (singleProdBasis R n i) (singleProdBasis R n j)⟩⟩
  rw [mul_comm (singleProdLamOfVec R n lam b) (r a)]
  conv_lhs => rw [singleProdAlg_eq_sum_basis a, singleProdAlg_eq_sum_basis b]
  conv_rhs => rw [singleProdAlg_eq_sum_basis a, singleProdAlg_eq_sum_basis b]
  simp only [symZeroMatrixEquivScalarCocycle, Equiv.coe_fn_mk, Subtype.coe_mk, map_sum,
    map_smul, smul_eq_mul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, singleProdBilinOfMatrix_basis,
    singleProdLamOfVec_basis, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hr j i]; ring
/-- Fiberwise cohomology equivalence
`H²_{λ}(singleProdAlg R n, R) ≃ Sym_{n+1}^0(R) / ≈_λ` (`\exlabel{calcexp}`). -/
def h2ScalarSingleProdEquiv (lam : Fin n → R) :
    H2Scalar R (singleProdAlg R n) (singleProdLamOfVec R n lam) ≃
      Quotient (singleProdSymZeroSetoid R n lam) where
  toFun := Quotient.lift
    (fun f ↦ Quotient.mk _ ((symZeroMatrixEquivScalarCocycle R n lam).symm f))
    (fun _ _ h ↦ Quotient.sound <| (singleProdSymZeroSetoid_r R n lam _ _).mpr <|
      (singleProdSymZeroEquiv_iff_isScalarCocycleEquiv R n lam _ _).mpr <| by
        simpa only [Equiv.apply_symm_apply] using (scalarCocycleSetoid_r _ _ _).mp h)
  invFun := Quotient.lift (fun M ↦ Quotient.mk _ (symZeroMatrixEquivScalarCocycle R n lam M))
    (fun _ _ h ↦ Quotient.sound <| (scalarCocycleSetoid_r _ _ _).mpr <|
      (singleProdSymZeroEquiv_iff_isScalarCocycleEquiv R n lam _ _).mp
        ((singleProdSymZeroSetoid_r R n lam _ _).mp h))
  left_inv := Quotient.ind fun f ↦ congrArg _ (Equiv.apply_symm_apply _ f)
  right_inv := Quotient.ind fun M ↦ congrArg _ (Equiv.symm_apply_apply _ M)
private def singleProdLamSubtypeEquiv :
    {lam : singleProdAlg R n →ₗ[R] R // ∀ a : singleProdAlg R n, lam a * lam (a * a) = 0} ≃
      (Fin n → R) where
  toFun lam t := lam.1 (singleProdBasis R n t.castSucc)
  invFun v :=
    ⟨singleProdLamOfVec R n v, fun _ ↦ by rw [singleProdAlg_sq_eq, map_smul, smul_eq_mul]; simp⟩
  left_inv lam := Subtype.ext <| by
    have hlam_last : lam.1 (singleProdBasis R n (Fin.last n)) = 0 :=
      ((isScalarFlagPair_singleProdAlg_iff lam.1 0).mp
        ((isScalarFlagPair_iff _ _).mpr ⟨fun _ _ ↦ rfl, fun _ ↦ by simp, lam.2⟩)).2.2
    ext a; conv_rhs => rw [singleProdAlg_eq_sum_basis a]
    simp [Fin.sum_univ_castSucc, hlam_last, singleProdLamOfVec_apply]
  right_inv v := by ext t; simp
/-- Explicit calculation of `GH²(singleProdAlg R n, R)` (`\exlabel{calcexp}`,
`\eqlabel{astaedefolbb}`): `GH²(singleProdAlg R n, R) ≃ ∐_{λ ∈ R^n} Sym_{n+1}^0(R) / ≈_λ`. -/
def globalH2SingleProdAlgEquiv :
    GlobalH2 R (singleProdAlg R n) R ≃
      Σ lam : Fin n → R, Quotient (singleProdSymZeroSetoid R n lam) :=
  globalH2ScalarEquiv.trans (Equiv.sigmaCongr (singleProdLamSubtypeEquiv R n) fun lam ↦
    (Equiv.cast (congrArg (H2Scalar R (singleProdAlg R n))
      (congrArg Subtype.val ((singleProdLamSubtypeEquiv R n).left_inv lam)).symm)).trans
      (h2ScalarSingleProdEquiv R n (singleProdLamSubtypeEquiv R n lam)))
end SingleProdGlobalH2

/-! ### 4. Nontriviality witnesses at `n = 2` over `ℚ` -/

section SingleProdWitnessRat
/-- Nontrivial symmetric matrix in `Sym_3^0(ℚ)` with `(0, 0)`-entry `1` and all other entries
zero. -/
def witnessSingleProdSymZeroRat : SymZeroMatrix ℚ 2 :=
  ⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (1 : ℚ) else 0,
    Matrix.ext fun _ _ ↦ by simp [and_comm], by simp⟩
/-- `witnessSingleProdSymZeroRat` and `0` are not `≈_0`-equivalent in `Sym_3^0(ℚ)`. -/
theorem witnessSingleProdSymZeroRat_not_equiv_zero :
    ¬ SingleProdSymZeroEquiv (0 : Fin 2 → ℚ) witnessSingleProdSymZeroRat 0 := by
  rintro ⟨r, hr⟩; have h00 := hr 0 0
  have hlam : singleProdLamExtend (0 : Fin 2 → ℚ) 0 = 0 := singleProdLamExtend_castSucc 0 0
  rw [singleProdBasis_mul_eq_zero ℚ 2 (i := 0) (j := 0) (by simp), hlam] at h00
  simp [witnessSingleProdSymZeroRat] at h00
/-- `Sym_3^0(ℚ) / ≈_0` is nontrivial (has at least two distinct cohomology classes). -/
theorem nontrivial_singleProdSymZeroQuot_rat :
    Nontrivial (Quotient (singleProdSymZeroSetoid ℚ 2 0)) :=
  ⟨⟨Quotient.mk _ witnessSingleProdSymZeroRat, Quotient.mk _ 0,
    fun h ↦ witnessSingleProdSymZeroRat_not_equiv_zero (Quotient.eq.mp h)⟩⟩
/-- `H²_0(singleProdAlg ℚ 2, ℚ)` is nontrivial. -/
theorem nontrivial_h2Scalar_singleProdAlg_rat :
    Nontrivial (H2Scalar ℚ (singleProdAlg ℚ 2) 0) := by
  have he0 : singleProdLamOfVec ℚ 2 (0 : Fin 2 → ℚ) = 0 := by ext; simp [singleProdLamOfVec_apply]
  let e' := (Equiv.cast (congrArg (H2Scalar ℚ (singleProdAlg ℚ 2)) he0.symm)).trans
    (h2ScalarSingleProdEquiv ℚ 2 0)
  obtain ⟨x, y, hxy⟩ := nontrivial_singleProdSymZeroQuot_rat.exists_pair_ne
  exact ⟨⟨e'.symm x, e'.symm y, fun h ↦ hxy (e'.symm.injective h)⟩⟩
/-- `GH²(singleProdAlg ℚ 2, ℚ)` is nontrivial. -/
theorem nontrivial_globalH2_singleProdAlg_rat :
    Nontrivial (GlobalH2 ℚ (singleProdAlg ℚ 2) ℚ) := by
  let e := globalH2SingleProdAlgEquiv ℚ 2
  obtain ⟨x, y, hxy⟩ := nontrivial_singleProdSymZeroQuot_rat.exists_pair_ne
  exact ⟨⟨e.symm ⟨0, x⟩, e.symm ⟨0, y⟩,
    fun h ↦ hxy <| eq_of_heq (Sigma.ext_iff.mp (e.symm.injective h)).2⟩⟩
/-- Witness of a scalar crossed flag in `CF(singleProdAlg ℚ 2)` with `λ ≠ 0` and `f ≠ 0`. -/
theorem exists_nonzero_lam_scalarFlag_singleProdAlg_rat :
    ∃ p : scalarFlags ℚ (singleProdAlg ℚ 2), p.1.1 ≠ 0 ∧ p.1.2 ≠ 0 := by
  refine ⟨(scalarFlagsSingleProdAlgEquiv ℚ 2).symm (fun _ ↦ 1, witnessSingleProdSymZeroRat),
    fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have h := LinearMap.congr_fun h1 (singleProdBasis ℚ 2 0)
    simp only [scalarFlagsSingleProdAlgEquiv_symm_apply_fst, singleProdLamOfVec_basis,
      LinearMap.zero_apply] at h
    change singleProdLamExtend (fun _ ↦ (1 : ℚ)) (0 : Fin 2).castSucc = 0 at h
    rw [singleProdLamExtend_castSucc] at h; norm_num at h
  · have h := LinearMap.congr_fun (LinearMap.congr_fun h2 (singleProdBasis ℚ 2 0))
      (singleProdBasis ℚ 2 0)
    simp [witnessSingleProdSymZeroRat] at h
end SingleProdWitnessRat

end SingleProductExample

end Papers.arxiv_2204_09474
