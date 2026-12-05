module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Militaru, "On the structure and
   classification of Bernstein algebras", arXiv:2203.13627, https://arxiv.org/abs/2203.13627,
   DOI: https://doi.org/10.1142/s0219498825501774. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_13627.Structure
public import Mathlib.LinearAlgebra.Dimension.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Tactic.Abel

/-!
# Automorphism Groups and Classification of Bernstein Algebras

This module formalizes the explicit description of the automorphism group of a semidirect product
Bernstein algebra (including the trivial, constant, and unit cases), the equivalence relation on
Bernstein operators, and the general classification theorems for Bernstein algebras, normal
Bernstein algebras, and Bernstein algebras with a prescribed bar-ideal from G. Militaru, *On the
structure and classification of Bernstein algebras* (`arXiv:2203.13627`).

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2203_13627

open NonAssocRing

/-! ### Private Algebraic and Cardinal Helpers -/

section Helpers

private def linearEquivOfNonUnitalAlgEquiv {k V W : Type*} [Field k]
    [NonUnitalNonAssocRing V] [Module k V] [NonUnitalNonAssocRing W] [Module k W]
    (f : V ≃ₙₐ[k] W) : V ≃ₗ[k] W where
  toFun := f
  invFun := f.symm
  left_inv := f.left_inv
  right_inv := f.right_inv
  map_add' := map_add f
  map_smul' c x := by simp

private def conjEndOfAlgEquiv {k V W : Type*} [Field k]
    [NonUnitalNonAssocRing V] [Module k V] [NonUnitalNonAssocRing W] [Module k W]
    (e : V ≃ₙₐ[k] W) (Ω : Module.End k V) : Module.End k W where
  toFun y := e (Ω (e.symm y))
  map_add' x y := by rw [map_add, map_add, map_add]
  map_smul' c x := by simp

private theorem conjEndOfAlgEquiv_isBernsteinOperator {k V W : Type*} [Field k]
    [NonUnitalNonAssocCommRing V] [Module k V] [NonUnitalNonAssocCommRing W] [Module k W]
    (e : V ≃ₙₐ[k] W) {Ω : Module.End k V} (hΩ : IsBernsteinOperator Ω) :
    IsBernsteinOperator (conjEndOfAlgEquiv e Ω) := by
  rw [isBernsteinOperator_iff]
  refine ⟨?_, fun y => ⟨?_, ?_⟩⟩
  · ext y
    change e (Ω (e.symm (e (Ω (e.symm y))))) = e (Ω (e.symm y))
    rw [e.symm_apply_apply, hΩ.idem_apply]
  · change (y * y) * e (Ω (e.symm y)) = 0
    have hy : y * y = e (e.symm y * e.symm y) := by rw [map_mul, e.apply_symm_apply]
    rw [hy, ← map_mul, hΩ.sq_mul_apply, map_zero]
  · change e (Ω (e.symm y)) * e (Ω (e.symm y)) + e (Ω (e.symm (y * y))) = y * y
    rw [← map_mul, map_mul e.symm, ← map_add, hΩ.apply_sq_add_apply_sq, map_mul,
      e.apply_symm_apply]

private theorem conjEndOfAlgEquiv_isNormalBernsteinOperator {k V W : Type*} [Field k]
    [NonUnitalNonAssocCommRing V] [Module k V] [NonUnitalNonAssocCommRing W] [Module k W]
    (e : V ≃ₙₐ[k] W) {Ω : Module.End k V} (hΩ : IsNormalBernsteinOperator Ω) :
    IsNormalBernsteinOperator (conjEndOfAlgEquiv e Ω) := by
  rw [isNormalBernsteinOperator_iff]
  refine ⟨?_, fun x y => ⟨?_, ?_⟩⟩
  · ext y
    change e (Ω (e.symm (e (Ω (e.symm y))))) = e (Ω (e.symm y))
    rw [e.symm_apply_apply, hΩ.idem_apply]
  · change e (Ω (e.symm (x * x))) = 0
    rw [map_mul e.symm, hΩ.apply_sq, map_zero]
  · change e (Ω (e.symm x)) * y = x * y
    have hy : y = e (e.symm y) := (e.apply_symm_apply y).symm
    conv_lhs => rw [hy]
    rw [← map_mul, hΩ.apply_mul, map_mul, e.apply_symm_apply, e.apply_symm_apply]

private def semidirectBaricEquivOfAlgEquiv {k V W : Type*} [Field k]
    [NonUnitalNonAssocCommRing V] [Module k V]
    [NonUnitalNonAssocCommRing W] [Module k W] [IsScalarTower k W W] [SMulCommClass k W W]
    [NeZero (2 : k)] (e : V ≃ₙₐ[k] W) (Ω : Module.End k V) :
    BaricEquiv (SemidirectBernstein.weightProj Ω)
      (SemidirectBernstein.weightProj (conjEndOfAlgEquiv e Ω)) :=
  semidirectEquivOfPair (0 : W) e
    (fun x => by
      change e (Ω x) - e (Ω (e.symm (e x))) = (2 : k) • (e x * 0)
      rw [e.symm_apply_apply, sub_self, mul_zero, smul_zero])
    (by
      change e (Ω (e.symm 0)) = 0 - 0 * 0
      simp)

private def baricKerWeightProjEquiv {k V : Type*} [Field k]
    [NonUnitalNonAssocRing V] [Module k V] (Ω : Module.End k V) :
    baricKer (SemidirectBernstein.weightProj Ω) ≃ₙₐ[k] V where
  toFun p := p.1.fst
  invFun x :=
    ⟨SemidirectBernstein.basisElem Ω x,
      mem_baricKer.mpr (SemidirectBernstein.weightProj_basisElem Ω x)⟩
  left_inv p := by
    apply Subtype.ext
    apply SemidirectBernstein.ext
    · exact SemidirectBernstein.fst_basisElem Ω p.1.fst
    · have hp : p.1.snd = 0 := by
        simpa only [SemidirectBernstein.weightProj_apply] using mem_baricKer.mp p.2
      rw [SemidirectBernstein.snd_basisElem, hp]
  right_inv x := SemidirectBernstein.fst_basisElem Ω x
  map_mul' p q := by
    have hp : p.1.snd = 0 := by
      simpa only [SemidirectBernstein.weightProj_apply] using mem_baricKer.mp p.2
    have hq : q.1.snd = 0 := by
      simpa only [SemidirectBernstein.weightProj_apply] using mem_baricKer.mp q.2
    change (p.1 * q.1).fst = p.1.fst * q.1.fst
    rw [SemidirectBernstein.fst_mul, hp, hq]
    simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem cardinal_one_add_cancel.{u} {c d : Cardinal.{u}} (h : 1 + d = 1 + c) : d = c := by
  by_cases hc : c < Cardinal.aleph0
  · obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp hc
    by_cases hd : d < Cardinal.aleph0
    · obtain ⟨m, rfl⟩ := Cardinal.lt_aleph0.mp hd
      have hnat : ((1 + m : ℕ) : Cardinal.{u}) = ((1 + n : ℕ) : Cardinal.{u}) := by
        simpa only [Nat.cast_add, Nat.cast_one] using h
      exact congrArg Nat.cast (Nat.add_left_cancel (Nat.cast_injective hnat))
    · have hge : Cardinal.aleph0 ≤ d := not_lt.mp hd
      have h1d : 1 + d = d := by
        rw [add_comm]
        exact Cardinal.add_eq_left hge (le_trans Cardinal.one_le_aleph0 hge)
      have h1n : (1 : Cardinal.{u}) + (n : Cardinal.{u}) < Cardinal.aleph0 :=
        Cardinal.add_lt_aleph0 Cardinal.one_lt_aleph0 hc
      exact absurd (h1d.symm.trans h) (ne_of_gt (lt_of_lt_of_le h1n hge))
  · have hge_c : Cardinal.aleph0 ≤ c := not_lt.mp hc
    have h1c : 1 + c = c := by
      rw [add_comm]
      exact Cardinal.add_eq_left hge_c (le_trans Cardinal.one_le_aleph0 hge_c)
    by_cases hd : d < Cardinal.aleph0
    · have h1d : (1 : Cardinal.{u}) + d < Cardinal.aleph0 :=
        Cardinal.add_lt_aleph0 Cardinal.one_lt_aleph0 hd
      exact absurd (h.trans h1c) (ne_of_lt (lt_of_lt_of_le h1d hge_c))
    · have hge_d : Cardinal.aleph0 ≤ d := not_lt.mp hd
      have h1d : 1 + d = d := by
        rw [add_comm]
        exact Cardinal.add_eq_left hge_d (le_trans Cardinal.one_le_aleph0 hge_d)
      rw [← h1d, h, h1c]

end Helpers

/-! ### Automorphism Group of a Semidirect Product Bernstein Algebra -/

section AutomorphismGroup

variable {k V : Type*} [Field k] [NonUnitalNonAssocCommRing V] [Module k V]

/-- The subgroup `A(V, ·, Ω)` of `AffineSemidirect k V` consisting of pairs `(v, f)` where `f`
is an algebra automorphism of `(V, ·)`, `Ω v = v - v * v`, and
`f (Ω x) - Ω (f x) = (2 : k) • (f x * v)` for all `x : V`. -/
def bernsteinAutSubgroup (Ω : Module.End k V) : Subgroup (AffineSemidirect k V) where
  carrier :=
    {p : AffineSemidirect k V |
      (∀ x y : V, p.lin (x * y) = p.lin x * p.lin y) ∧
        Ω p.vec = p.vec - p.vec * p.vec ∧
        (∀ x : V, p.lin (Ω x) - Ω (p.lin x) = (2 : k) • (p.lin x * p.vec))}
  one_mem' := by
    refine ⟨fun x y => by simp, ?_, fun x => ?_⟩
    · simp
    · simp
  mul_mem' {q p} hq hp := by
    rcases hq with ⟨hq_mul, hq_vec, hq_comm⟩
    rcases hp with ⟨hp_mul, hp_vec, hp_comm⟩
    refine ⟨fun x y => ?_, ?_, fun x => ?_⟩
    · simp only [AffineSemidirect.lin_mul, mul_apply_eq_comp, hp_mul, hq_mul]
    · rw [AffineSemidirect.vec_mul, map_add, hq_vec]
      have hΩqv : Ω (q.lin p.vec) = q.lin (Ω p.vec) - (2 : k) • (q.lin p.vec * q.vec) :=
        eq_sub_of_add_eq' (eq_add_of_sub_eq (hq_comm p.vec)).symm
      rw [hΩqv, hp_vec, map_sub, hq_mul, add_mul, mul_add, mul_add, mul_comm q.vec (q.lin p.vec),
        two_smul]
      abel
    · rw [AffineSemidirect.lin_mul, AffineSemidirect.vec_mul]
      simp only [mul_apply_eq_comp]
      have hp' : p.lin (Ω x) = Ω (p.lin x) + (2 : k) • (p.lin x * p.vec) :=
        eq_add_of_sub_eq' (hp_comm x)
      rw [hp', map_add, map_smul, hq_mul, mul_add, smul_add]
      have hq' := hq_comm (p.lin x)
      rw [← hq']
      abel
  inv_mem' {p} hp := by
    rcases hp with ⟨hp_mul, hp_vec, hp_comm⟩
    have hsymm_mul : ∀ x y : V, p.lin.symm (x * y) = p.lin.symm x * p.lin.symm y := fun x y => by
      apply p.lin.injective
      rw [hp_mul, p.lin.apply_symm_apply, p.lin.apply_symm_apply, p.lin.apply_symm_apply]
    have hsymm_comm :
        ∀ x : V, p.lin.symm (Ω x) - Ω (p.lin.symm x) =
          (2 : k) • (p.lin.symm x * (-p.lin.symm p.vec)) := fun x => by
      have h1 := hp_comm (p.lin.symm x)
      rw [p.lin.apply_symm_apply] at h1
      have h2 := congrArg p.lin.symm h1
      rw [map_sub, p.lin.symm_apply_apply, map_smul, hsymm_mul] at h2
      rw [mul_neg, smul_neg, ← h2, neg_sub]
    have hinv_eq : ∀ x : V, p.lin⁻¹ x = p.lin.symm x := fun _ => rfl
    refine ⟨fun x y => ?_, ?_, fun x => ?_⟩
    · rw [AffineSemidirect.lin_inv, hinv_eq, hinv_eq, hinv_eq]
      exact hsymm_mul x y
    · rw [AffineSemidirect.vec_inv, map_neg]
      have hv := hsymm_comm p.vec
      rw [hp_vec, map_sub, hsymm_mul, mul_neg, smul_neg, two_smul] at hv
      have hΩpv : Ω (p.lin.symm p.vec) =
          p.lin.symm p.vec + p.lin.symm p.vec * p.lin.symm p.vec := by
        have h1 : p.lin.symm p.vec - p.lin.symm p.vec * p.lin.symm p.vec =
            -(p.lin.symm p.vec * p.lin.symm p.vec + p.lin.symm p.vec * p.lin.symm p.vec) +
              Ω (p.lin.symm p.vec) := eq_add_of_sub_eq hv
        have h2 : Ω (p.lin.symm p.vec) =
            (p.lin.symm p.vec - p.lin.symm p.vec * p.lin.symm p.vec) -
              (-(p.lin.symm p.vec * p.lin.symm p.vec + p.lin.symm p.vec * p.lin.symm p.vec)) :=
          eq_sub_of_add_eq' h1.symm
        rw [h2]
        abel
      rw [hΩpv, neg_mul_neg]
      abel
    · rw [AffineSemidirect.lin_inv, AffineSemidirect.vec_inv, hinv_eq, hinv_eq]
      exact hsymm_comm x

/-- Membership criterion for `bernsteinAutSubgroup Ω`. -/
@[simp]
theorem mem_bernsteinAutSubgroup (Ω : Module.End k V) (p : AffineSemidirect k V) :
    p ∈ bernsteinAutSubgroup Ω ↔
      (∀ x y : V, p.lin (x * y) = p.lin x * p.lin y) ∧
        Ω p.vec = p.vec - p.vec * p.vec ∧
        (∀ x : V, p.lin (Ω x) - Ω (p.lin x) = (2 : k) • (p.lin x * p.vec)) := by
  rfl

/-- Group isomorphism between `bernsteinAutSubgroup Ω` and the baric automorphism group of
`SemidirectBernstein k V Ω`. -/
def bernsteinAutEquiv [IsScalarTower k V V] [SMulCommClass k V V] [NeZero (2 : k)]
    (Ω : Module.End k V) :
    bernsteinAutSubgroup Ω ≃* BaricAut (SemidirectBernstein.weightProj Ω) where
  toFun p :=
    let f : V ≃ₙₐ[k] V :=
      { toFun := p.1.lin
        invFun := p.1.lin.symm
        left_inv := p.1.lin.left_inv
        right_inv := p.1.lin.right_inv
        map_mul' := p.2.1
        map_add' := p.1.lin.map_add
        map_smul' := p.1.lin.map_smul }
    semidirectEquivOfPair p.1.vec f p.2.2.2 p.2.2.1
  invFun ψ :=
    let q := baricEquivEquivCompatibleEquiv Ω Ω ψ
    ⟨AffineSemidirect.mk q.1.1 (linearEquivOfNonUnitalAlgEquiv q.1.2), by
      rw [mem_bernsteinAutSubgroup, AffineSemidirect.lin_mk, AffineSemidirect.vec_mk]
      exact ⟨fun x y => map_mul q.1.2 x y, q.2.2, q.2.1⟩⟩
  left_inv p := by
    apply Subtype.ext
    apply AffineSemidirect.ext
    · rw [AffineSemidirect.vec_mk, baricEquivEquivCompatibleEquiv_apply_fst]
      change (semidirectEquivOfPair p.1.vec _ p.2.2.2 p.2.2.1
        (SemidirectBernstein.distinguishedElem Ω)).fst = p.1.vec
      simp
    · ext x
      rw [AffineSemidirect.lin_mk]
      change (baricEquivEquivCompatibleEquiv Ω Ω _).1.2 x = p.1.lin x
      rw [baricEquivEquivCompatibleEquiv_apply_snd_apply]
      change (semidirectEquivOfPair p.1.vec _ p.2.2.2 p.2.2.1
        (SemidirectBernstein.basisElem Ω x)).fst = p.1.lin x
      simp
  right_inv ψ := by
    apply BaricEquiv.ext
    intro p
    let q := baricEquivEquivCompatibleEquiv Ω Ω ψ
    have hlin : (AffineSemidirect.mk q.1.1 (linearEquivOfNonUnitalAlgEquiv q.1.2)).lin =
        linearEquivOfNonUnitalAlgEquiv q.1.2 := AffineSemidirect.lin_mk _ _
    have hvec : (AffineSemidirect.mk q.1.1 (linearEquivOfNonUnitalAlgEquiv q.1.2)).vec = q.1.1 :=
      AffineSemidirect.vec_mk _ _
    change (semidirectEquivOfPair
        (AffineSemidirect.mk q.1.1 (linearEquivOfNonUnitalAlgEquiv q.1.2)).vec _ _ _ p) = ψ p
    rw [semidirectEquivOfPair_apply]
    have hback := congrArg (fun φ => φ p)
      ((baricEquivEquivCompatibleEquiv Ω Ω).symm_apply_apply ψ)
    rw [baricEquivEquivCompatibleEquiv_symm_apply, semidirectEquivOfPair_apply] at hback
    rw [← hback]
    ext
    · change (AffineSemidirect.mk q.1.1 (linearEquivOfNonUnitalAlgEquiv q.1.2)).lin p.fst +
          p.snd • (AffineSemidirect.mk q.1.1 (linearEquivOfNonUnitalAlgEquiv q.1.2)).vec =
        q.1.2 p.fst + p.snd • q.1.1
      rw [hlin, hvec]
      rfl
    · rfl
  map_mul' q p := by
    apply BaricEquiv.ext
    intro x
    rw [BaricAut.mul_apply]
    simp only [semidirectEquivOfPair_apply]
    ext
    · change (q.1 * p.1).lin x.fst + x.snd • (q.1 * p.1).vec =
        q.1.lin (p.1.lin x.fst + x.snd • p.1.vec) + x.snd • q.1.vec
      rw [AffineSemidirect.lin_mul, AffineSemidirect.vec_mul, mul_apply_eq_comp, map_add,
        map_smul, smul_add]
      abel
    · rfl

/-- Evaluating `bernsteinAutEquiv Ω p` on `q` yields `⟨p.1.lin q.fst + q.snd • p.1.vec, q.snd⟩`. -/
@[simp, grind =]
theorem bernsteinAutEquiv_apply [IsScalarTower k V V] [SMulCommClass k V V] [NeZero (2 : k)]
    (Ω : Module.End k V) (p : bernsteinAutSubgroup Ω) (q : SemidirectBernstein k V Ω) :
    bernsteinAutEquiv Ω p q = ⟨p.1.lin q.fst + q.snd • p.1.vec, q.snd⟩ := by
  exact semidirectEquivOfPair_apply _ _ _ _ q

end AutomorphismGroup

/-! ### Automorphism Groups of Trivial, Constant, and Unit Bernstein Algebras -/

section TrivialAutomorphisms

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- On the zero algebra `ZeroAlg k V`, membership in `bernsteinAutSubgroup Ω` simplifies to
`Ω p.vec = p.vec` and `p.lin.toLinearMap * Ω = Ω * p.lin.toLinearMap`. -/
theorem mem_bernsteinAutSubgroup_zeroAlg_iff (Ω : Module.End k (ZeroAlg k V))
    (p : AffineSemidirect k (ZeroAlg k V)) :
    p ∈ bernsteinAutSubgroup Ω ↔
      Ω p.vec = p.vec ∧ p.lin.toLinearMap * Ω = Ω * p.lin.toLinearMap := by
  rw [mem_bernsteinAutSubgroup]
  constructor
  · rintro ⟨_, hvec, hcomm⟩
    refine ⟨by simpa using hvec, ?_⟩
    ext x
    have hx := hcomm x
    simp only [ZeroAlg.mul_eq_zero, smul_zero, sub_eq_zero] at hx
    exact congrArg ZeroAlg.val hx
  · rintro ⟨hvec, hcomm⟩
    refine ⟨fun _ _ => by simp, by simpa using hvec, fun x => ?_⟩
    simp only [ZeroAlg.mul_eq_zero, smul_zero, sub_eq_zero]
    exact DFunLike.congr_fun hcomm x

/-- Conjugation of an endomorphism `Ω : Module.End k V` along `ZeroAlg.linearEquiv k V` to an
endomorphism of `ZeroAlg k V`. -/
def ZeroAlg.conjEnd (Ω : Module.End k V) : Module.End k (ZeroAlg k V) where
  toFun x := ⟨Ω x.val⟩
  map_add' x y := by
    ext
    exact map_add Ω x.val y.val
  map_smul' c x := by
    ext
    exact map_smul Ω c x.val

/-- The underlying vector of `ZeroAlg.conjEnd Ω x` is `Ω x.val`. -/
@[simp, grind =]
theorem ZeroAlg.conjEnd_apply_val (Ω : Module.End k V) (x : ZeroAlg k V) :
    (ZeroAlg.conjEnd Ω x).val = Ω x.val := by
  rfl

/-- Subgroup of `AffineSemidirect k V` consisting of pairs `(v, f)` with `Ω v = v` and
`f * Ω = Ω * f`. -/
def trivialAutSubgroup (Ω : Module.End k V) : Subgroup (AffineSemidirect k V) where
  carrier :=
    {p : AffineSemidirect k V | Ω p.vec = p.vec ∧ p.lin.toLinearMap * Ω = Ω * p.lin.toLinearMap}
  one_mem' := by
    refine ⟨by simp, ?_⟩
    ext x
    simp
  mul_mem' {q p} hq hp := by
    rcases hq with ⟨hqv, hql⟩
    rcases hp with ⟨hpv, hpl⟩
    refine ⟨?_, ?_⟩
    · rw [AffineSemidirect.vec_mul, map_add, hqv]
      have hcomm := DFunLike.congr_fun hql p.vec
      change q.lin (Ω p.vec) = Ω (q.lin p.vec) at hcomm
      rw [← hcomm, hpv]
    · ext x
      rw [AffineSemidirect.lin_mul]
      have hq' := DFunLike.congr_fun hql (p.lin x)
      have hp' := DFunLike.congr_fun hpl x
      change (q.lin * p.lin) (Ω x) = Ω ((q.lin * p.lin) x)
      rw [mul_apply_eq_comp, mul_apply_eq_comp]
      change p.lin (Ω x) = Ω (p.lin x) at hp'
      change q.lin (Ω (p.lin x)) = Ω (q.lin (p.lin x)) at hq'
      rw [hp', hq']
  inv_mem' {p} hp := by
    rcases hp with ⟨hpv, hpl⟩
    have hinv : ∀ x : V, p.lin.symm (Ω x) = Ω (p.lin.symm x) := fun x => by
      apply p.lin.injective
      have h := DFunLike.congr_fun hpl (p.lin.symm x)
      change p.lin (Ω (p.lin.symm x)) = Ω (p.lin (p.lin.symm x)) at h
      rw [p.lin.apply_symm_apply] at h ⊢
      exact h.symm
    have hinv_eq : ∀ x : V, p.lin⁻¹ x = p.lin.symm x := fun _ => rfl
    refine ⟨?_, ?_⟩
    · rw [AffineSemidirect.vec_inv, map_neg, ← hinv, hpv]
    · ext x
      rw [AffineSemidirect.lin_inv]
      change p.lin⁻¹ (Ω x) = Ω (p.lin⁻¹ x)
      rw [hinv_eq, hinv_eq]
      exact hinv x

/-- Membership criterion for `trivialAutSubgroup Ω`. -/
@[simp]
theorem mem_trivialAutSubgroup (Ω : Module.End k V) (p : AffineSemidirect k V) :
    p ∈ trivialAutSubgroup Ω ↔
      Ω p.vec = p.vec ∧ p.lin.toLinearMap * Ω = Ω * p.lin.toLinearMap := by
  rfl

private def linearEquivZeroAlgConj : (V ≃ₗ[k] V) ≃* (ZeroAlg k V ≃ₗ[k] ZeroAlg k V) where
  toFun f := (ZeroAlg.linearEquiv k V).trans (f.trans (ZeroAlg.linearEquiv k V).symm)
  invFun g := (ZeroAlg.linearEquiv k V).symm.trans (g.trans (ZeroAlg.linearEquiv k V))
  left_inv f := by
    ext x
    simp
  right_inv g := by
    ext x
    simp
  map_mul' f g := by
    ext x
    simp [mul_apply_eq_comp]

private theorem linearEquivZeroAlgConj_apply_val (f : V ≃ₗ[k] V) (x : ZeroAlg k V) :
    (linearEquivZeroAlgConj f x).val = f x.val := by
  simp [linearEquivZeroAlgConj]

private theorem linearEquivZeroAlgConj_symm_apply (g : ZeroAlg k V ≃ₗ[k] ZeroAlg k V) (x : V) :
    linearEquivZeroAlgConj.symm g x = (g ⟨x⟩).val := by
  simp [linearEquivZeroAlgConj]

private def affineSemidirectZeroAlgEquiv :
    AffineSemidirect k V ≃* AffineSemidirect k (ZeroAlg k V) where
  toFun p := AffineSemidirect.mk ⟨p.vec⟩ (linearEquivZeroAlgConj p.lin)
  invFun q := AffineSemidirect.mk q.vec.val (linearEquivZeroAlgConj.symm q.lin)
  left_inv p := by
    apply AffineSemidirect.ext
    · rw [AffineSemidirect.vec_mk, AffineSemidirect.vec_mk]
    · rw [AffineSemidirect.lin_mk, AffineSemidirect.lin_mk,
        linearEquivZeroAlgConj.symm_apply_apply]
  right_inv q := by
    apply AffineSemidirect.ext
    · rw [AffineSemidirect.vec_mk, AffineSemidirect.vec_mk, ZeroAlg.mk_val]
    · rw [AffineSemidirect.lin_mk, AffineSemidirect.lin_mk,
        linearEquivZeroAlgConj.apply_symm_apply]
  map_mul' q p := by
    apply AffineSemidirect.ext
    · rw [AffineSemidirect.vec_mk, AffineSemidirect.vec_mul, AffineSemidirect.vec_mul,
        AffineSemidirect.vec_mk, AffineSemidirect.vec_mk, AffineSemidirect.lin_mk]
      ext
      rw [ZeroAlg.val_add, linearEquivZeroAlgConj_apply_val]
    · rw [AffineSemidirect.lin_mk, AffineSemidirect.lin_mul, AffineSemidirect.lin_mul,
        AffineSemidirect.lin_mk, AffineSemidirect.lin_mk, map_mul]

private theorem affineSemidirectZeroAlgEquiv_vec (p : AffineSemidirect k V) :
    (affineSemidirectZeroAlgEquiv p).vec = ⟨p.vec⟩ :=
  AffineSemidirect.vec_mk _ _

private theorem affineSemidirectZeroAlgEquiv_lin (p : AffineSemidirect k V) :
    (affineSemidirectZeroAlgEquiv p).lin = linearEquivZeroAlgConj p.lin :=
  AffineSemidirect.lin_mk _ _

private theorem affineSemidirectZeroAlgEquiv_symm_vec (q : AffineSemidirect k (ZeroAlg k V)) :
    (affineSemidirectZeroAlgEquiv.symm q).vec = q.vec.val :=
  AffineSemidirect.vec_mk _ _

private theorem affineSemidirectZeroAlgEquiv_symm_lin (q : AffineSemidirect k (ZeroAlg k V)) :
    (affineSemidirectZeroAlgEquiv.symm q).lin = linearEquivZeroAlgConj.symm q.lin :=
  AffineSemidirect.lin_mk _ _

/-- Group isomorphism identifying `trivialAutSubgroup Ω` with the baric automorphism group of
the trivial Bernstein algebra associated to `ZeroAlg.conjEnd Ω`. -/
def trivialBernsteinAutEquiv [NeZero (2 : k)] (Ω : Module.End k V) :
    trivialAutSubgroup Ω ≃*
      BaricAut (SemidirectBernstein.weightProj (ZeroAlg.conjEnd Ω)) :=
  let subEquiv : trivialAutSubgroup Ω ≃* bernsteinAutSubgroup (ZeroAlg.conjEnd Ω) :=
    { toFun := fun p =>
        ⟨affineSemidirectZeroAlgEquiv p.1, by
          rw [mem_bernsteinAutSubgroup_zeroAlg_iff, affineSemidirectZeroAlgEquiv_vec,
            affineSemidirectZeroAlgEquiv_lin]
          refine ⟨?_, ?_⟩
          · ext
            exact p.2.1
          · ext x
            change (linearEquivZeroAlgConj p.1.lin (ZeroAlg.conjEnd Ω x)).val =
              (ZeroAlg.conjEnd Ω (linearEquivZeroAlgConj p.1.lin x)).val
            rw [linearEquivZeroAlgConj_apply_val, ZeroAlg.conjEnd_apply_val,
              ZeroAlg.conjEnd_apply_val, linearEquivZeroAlgConj_apply_val]
            exact DFunLike.congr_fun p.2.2 x.val⟩
      invFun := fun q =>
        ⟨affineSemidirectZeroAlgEquiv.symm q.1, by
          have hq := (mem_bernsteinAutSubgroup_zeroAlg_iff (ZeroAlg.conjEnd Ω) q.1).mp q.2
          rw [mem_trivialAutSubgroup, affineSemidirectZeroAlgEquiv_symm_vec,
            affineSemidirectZeroAlgEquiv_symm_lin]
          refine ⟨?_, ?_⟩
          · exact congrArg ZeroAlg.val hq.1
          · ext x
            change linearEquivZeroAlgConj.symm q.1.lin (Ω x) =
              Ω (linearEquivZeroAlgConj.symm q.1.lin x)
            rw [linearEquivZeroAlgConj_symm_apply, linearEquivZeroAlgConj_symm_apply]
            exact congrArg ZeroAlg.val (DFunLike.congr_fun hq.2 ⟨x⟩)⟩
      left_inv := fun p => Subtype.ext (affineSemidirectZeroAlgEquiv.symm_apply_apply p.1)
      right_inv := fun q => Subtype.ext (affineSemidirectZeroAlgEquiv.apply_symm_apply q.1)
      map_mul' := fun p q => Subtype.ext (affineSemidirectZeroAlgEquiv.map_mul p.1 q.1) }
  subEquiv.trans (bernsteinAutEquiv (ZeroAlg.conjEnd Ω))

/-- The baric automorphism group of the constant Bernstein algebra `B_0(V, 0)` is isomorphic
to `GL_k(V)`. -/
def constantBernsteinAutEquiv [NeZero (2 : k)] :
    BaricAut (SemidirectBernstein.weightProj (0 : Module.End k (ZeroAlg k V))) ≃* (V ≃ₗ[k] V) :=
  let proj : bernsteinAutSubgroup (0 : Module.End k (ZeroAlg k V)) ≃*
      (ZeroAlg k V ≃ₗ[k] ZeroAlg k V) :=
    { toFun := fun p => p.1.lin
      invFun := fun f =>
        ⟨AffineSemidirect.mk 0 f, by
          rw [mem_bernsteinAutSubgroup_zeroAlg_iff]
          simp⟩
      left_inv := fun p => by
        apply Subtype.ext
        apply AffineSemidirect.ext
        · have hp := (mem_bernsteinAutSubgroup_zeroAlg_iff 0 p.1).mp p.2
          rw [AffineSemidirect.vec_mk]
          simpa using hp.1
        · exact AffineSemidirect.lin_mk 0 p.1.lin
      right_inv := fun f => AffineSemidirect.lin_mk 0 f
      map_mul' := fun p q => AffineSemidirect.lin_mul p.1 q.1 }
  ((bernsteinAutEquiv (0 : Module.End k (ZeroAlg k V))).symm.trans proj).trans
    linearEquivZeroAlgConj.symm

/-- The baric automorphism group of the unit Bernstein algebra `B_0(V, id)` is isomorphic to
the affine semidirect product `(V, +) ⋊ GL_k(V)`. -/
def unitBernsteinAutEquiv [NeZero (2 : k)] :
    BaricAut (SemidirectBernstein.weightProj (LinearMap.id : Module.End k (ZeroAlg k V))) ≃*
      AffineSemidirect k V :=
  let forget : bernsteinAutSubgroup (LinearMap.id : Module.End k (ZeroAlg k V)) ≃*
      AffineSemidirect k (ZeroAlg k V) :=
    { toFun := fun p => p.1
      invFun := fun p =>
        ⟨p, by
          rw [mem_bernsteinAutSubgroup_zeroAlg_iff]
          refine ⟨rfl, ?_⟩
          ext x
          rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  ((bernsteinAutEquiv (LinearMap.id : Module.End k (ZeroAlg k V))).symm.trans forget).trans
    affineSemidirectZeroAlgEquiv.symm

end TrivialAutomorphisms

/-! ### Equivalence of Bernstein Operators -/

section OperatorEquivalence

/-- A baric algebra isomorphism between two semidirect product Bernstein algebras induces an
algebra isomorphism between their underlying 4-algebras. -/
def nonUnitalAlgEquivOfSemidirectBaricEquiv {k V W : Type*} [Field k]
    [NonUnitalNonAssocRing V] [Module k V] [NonUnitalNonAssocRing W] [Module k W]
    {Ω : Module.End k V} {Ω' : Module.End k W}
    (ψ : BaricEquiv (SemidirectBernstein.weightProj Ω) (SemidirectBernstein.weightProj Ω')) :
    V ≃ₙₐ[k] W where
  toFun x := (ψ (SemidirectBernstein.basisElem Ω x)).fst
  invFun y := (ψ.symm (SemidirectBernstein.basisElem Ω' y)).fst
  left_inv x := by
    dsimp only
    have hbasis : ψ (SemidirectBernstein.basisElem Ω x) =
        SemidirectBernstein.basisElem Ω' (ψ (SemidirectBernstein.basisElem Ω x)).fst := by
      apply SemidirectBernstein.ext
      · exact (SemidirectBernstein.fst_basisElem Ω' _).symm
      · have hw := ψ.map_weight (SemidirectBernstein.basisElem Ω x)
        rw [SemidirectBernstein.weightProj_apply, SemidirectBernstein.weightProj_apply,
          SemidirectBernstein.snd_basisElem] at hw
        rw [hw, SemidirectBernstein.snd_basisElem]
    rw [← hbasis, ψ.symm_apply_apply, SemidirectBernstein.fst_basisElem]
  right_inv y := by
    dsimp only
    have hbasis : ψ.symm (SemidirectBernstein.basisElem Ω' y) =
        SemidirectBernstein.basisElem Ω (ψ.symm (SemidirectBernstein.basisElem Ω' y)).fst := by
      apply SemidirectBernstein.ext
      · exact (SemidirectBernstein.fst_basisElem Ω _).symm
      · have hw := ψ.symm.map_weight (SemidirectBernstein.basisElem Ω' y)
        rw [SemidirectBernstein.weightProj_apply, SemidirectBernstein.weightProj_apply,
          SemidirectBernstein.snd_basisElem] at hw
        rw [hw, SemidirectBernstein.snd_basisElem]
    rw [← hbasis, ψ.apply_symm_apply, SemidirectBernstein.fst_basisElem]
  map_mul' x y := by
    have hwx : (ψ (SemidirectBernstein.basisElem Ω x)).snd = 0 := by
      have hw := ψ.map_weight (SemidirectBernstein.basisElem Ω x)
      simpa only [SemidirectBernstein.weightProj_apply, SemidirectBernstein.snd_basisElem] using hw
    have hwy : (ψ (SemidirectBernstein.basisElem Ω y)).snd = 0 := by
      have hw := ψ.map_weight (SemidirectBernstein.basisElem Ω y)
      simpa only [SemidirectBernstein.weightProj_apply, SemidirectBernstein.snd_basisElem] using hw
    have hmul := congrArg SemidirectBernstein.fst
      (ψ.map_mul (SemidirectBernstein.basisElem Ω x) (SemidirectBernstein.basisElem Ω y))
    rw [SemidirectBernstein.basisElem_mul_basisElem, SemidirectBernstein.fst_mul, hwx, hwy] at hmul
    simpa using hmul
  map_add' x y := by
    have hadd : SemidirectBernstein.basisElem Ω (x + y) =
        SemidirectBernstein.basisElem Ω x + SemidirectBernstein.basisElem Ω y := by
      ext <;> simp
    rw [hadd, ψ.map_add, SemidirectBernstein.fst_add]
  map_smul' c x := by
    have hsmul : SemidirectBernstein.basisElem Ω (c • x) =
        c • SemidirectBernstein.basisElem Ω x := by
      ext <;> simp
    rw [hsmul, ψ.map_smul, SemidirectBernstein.fst_smul]

/-- Evaluating `nonUnitalAlgEquivOfSemidirectBaricEquiv ψ` at `x`. -/
@[simp, grind =]
theorem nonUnitalAlgEquivOfSemidirectBaricEquiv_apply {k V W : Type*} [Field k]
    [NonUnitalNonAssocRing V] [Module k V] [NonUnitalNonAssocRing W] [Module k W]
    {Ω : Module.End k V} {Ω' : Module.End k W}
    (ψ : BaricEquiv (SemidirectBernstein.weightProj Ω) (SemidirectBernstein.weightProj Ω'))
    (x : V) :
    nonUnitalAlgEquivOfSemidirectBaricEquiv ψ x =
      (ψ (SemidirectBernstein.basisElem Ω x)).fst := by
  rfl

variable {k V : Type*} [Field k] [NonUnitalNonAssocCommRing V] [Module k V]

/-- Two endomorphisms `Ω, Ω' : Module.End k V` are equivalent (`Ω ≈ Ω'`) if there exist `v₀ : V`
and `f : V ≃ₙₐ[k] V` such that `Ω' x = f (Ω (f.symm x)) - (2 : k) • (x * v₀)` for all `x : V`
and `Ω' v₀ = v₀ - v₀ * v₀`. -/
def BernsteinOpEquiv (Ω Ω' : Module.End k V) : Prop :=
  ∃ (v₀ : V) (f : V ≃ₙₐ[k] V),
    (∀ x : V, Ω' x = f (Ω (f.symm x)) - (2 : k) • (x * v₀)) ∧ Ω' v₀ = v₀ - v₀ * v₀

/-- Characterization of `BernsteinOpEquiv`. -/
theorem bernsteinOpEquiv_iff (Ω Ω' : Module.End k V) :
    BernsteinOpEquiv Ω Ω' ↔
      ∃ (v₀ : V) (f : V ≃ₙₐ[k] V),
        (∀ x : V, Ω' x = f (Ω (f.symm x)) - (2 : k) • (x * v₀)) ∧ Ω' v₀ = v₀ - v₀ * v₀ := by
  rfl

/-- Two operators `Ω` and `Ω'` are equivalent in the sense of `BernsteinOpEquiv` if and only if
their semidirect product Bernstein algebras are barically isomorphic. -/
theorem bernsteinOpEquiv_iff_nonempty_baricEquiv [IsScalarTower k V V] [SMulCommClass k V V]
    [NeZero (2 : k)] (Ω Ω' : Module.End k V) :
    BernsteinOpEquiv Ω Ω' ↔
      Nonempty
        (BaricEquiv (SemidirectBernstein.weightProj Ω) (SemidirectBernstein.weightProj Ω')) := by
  constructor
  · rintro ⟨v₀, f, h1, h2⟩
    refine ⟨semidirectEquivOfPair v₀ f (fun x => ?_) h2⟩
    have hx := h1 (f x)
    rw [f.symm_apply_apply] at hx
    exact sub_eq_of_eq_add' (eq_add_of_sub_eq hx.symm)
  · rintro ⟨ψ⟩
    let q := baricEquivEquivCompatibleEquiv Ω Ω' ψ
    refine ⟨q.1.1, q.1.2, fun x => ?_, q.2.2⟩
    have hx := q.2.1 (q.1.2.symm x)
    rw [q.1.2.apply_symm_apply] at hx
    exact eq_sub_of_add_eq' (eq_add_of_sub_eq hx).symm

/-- `BernsteinOpEquiv` is an equivalence relation on `Module.End k V`. -/
theorem bernsteinOpEquiv_equivalence [IsScalarTower k V V] [SMulCommClass k V V]
    [NeZero (2 : k)] : Equivalence (BernsteinOpEquiv (k := k) (V := V)) := by
  refine ⟨fun Ω => ?_, fun {Ω Ω'} h => ?_, fun {Ω₁ Ω₂ Ω₃} h₁₂ h₂₃ => ?_⟩
  · exact (bernsteinOpEquiv_iff_nonempty_baricEquiv Ω Ω).mpr ⟨BaricEquiv.refl _⟩
  · obtain ⟨ψ⟩ := (bernsteinOpEquiv_iff_nonempty_baricEquiv Ω Ω').mp h
    exact (bernsteinOpEquiv_iff_nonempty_baricEquiv Ω' Ω).mpr ⟨ψ.symm⟩
  · obtain ⟨ψ₁₂⟩ := (bernsteinOpEquiv_iff_nonempty_baricEquiv Ω₁ Ω₂).mp h₁₂
    obtain ⟨ψ₂₃⟩ := (bernsteinOpEquiv_iff_nonempty_baricEquiv Ω₂ Ω₃).mp h₂₃
    exact (bernsteinOpEquiv_iff_nonempty_baricEquiv Ω₁ Ω₃).mpr ⟨ψ₁₂.trans ψ₂₃⟩

end OperatorEquivalence

section OperatorQuotients

variable (k V : Type*) [Field k] [NonUnitalNonAssocCommRing V] [Module k V]
  [IsScalarTower k V V] [SMulCommClass k V V] [NeZero (2 : k)]

/-- The setoid on `bernsteinOperators k V` induced by `BernsteinOpEquiv`. -/
def bernsteinOpSetoid : Setoid ↥(bernsteinOperators k V) where
  r Ω Ω' := BernsteinOpEquiv Ω.1 Ω'.1
  iseqv :=
    let e := bernsteinOpEquiv_equivalence (k := k) (V := V)
    ⟨fun Ω => e.refl Ω.1, fun h => e.symm h, fun h₁ h₂ => e.trans h₁ h₂⟩

/-- The setoid on `normalBernsteinOperators k V` induced by `BernsteinOpEquiv`. -/
def normalBernsteinOpSetoid : Setoid ↥(normalBernsteinOperators k V) where
  r Ω Ω' := BernsteinOpEquiv Ω.1 Ω'.1
  iseqv :=
    let e := bernsteinOpEquiv_equivalence (k := k) (V := V)
    ⟨fun Ω => e.refl Ω.1, fun h => e.symm h, fun h₁ h₂ => e.trans h₁ h₂⟩

/-- The quotient `BO(V, ·) / ≈` of Bernstein operators on `V` modulo `BernsteinOpEquiv`. -/
abbrev BernsteinOpQuotient :=
  Quotient (bernsteinOpSetoid k V)

/-- The quotient `NBO(V, ·) / ≈` of normal Bernstein operators on `V` modulo `BernsteinOpEquiv`. -/
abbrev NormalBernsteinOpQuotient :=
  Quotient (normalBernsteinOpSetoid k V)

/-- Two classes in `BernsteinOpQuotient k V` are equal if and only if their representatives are
equivalent under `BernsteinOpEquiv`. -/
@[simp]
theorem bernsteinOpQuotient_eq_iff (Ω Ω' : ↥(bernsteinOperators k V)) :
    (Quotient.mk (bernsteinOpSetoid k V) Ω = Quotient.mk (bernsteinOpSetoid k V) Ω') ↔
      BernsteinOpEquiv Ω.1 Ω'.1 :=
  Quotient.eq (r := bernsteinOpSetoid k V)

/-- Two classes in `NormalBernsteinOpQuotient k V` are equal if and only if their representatives
are equivalent under `BernsteinOpEquiv`. -/
@[simp]
theorem normalBernsteinOpQuotient_eq_iff (Ω Ω' : ↥(normalBernsteinOperators k V)) :
    (Quotient.mk (normalBernsteinOpSetoid k V) Ω =
      Quotient.mk (normalBernsteinOpSetoid k V) Ω') ↔ BernsteinOpEquiv Ω.1 Ω'.1 :=
  Quotient.eq (r := normalBernsteinOpSetoid k V)

end OperatorQuotients

/-! ### Classification of Bernstein Algebras and Normal Bernstein Algebras -/

section Classification

universe u

/-- The dimension (rank) of `SemidirectBernstein k V Ω` equals `1 + Module.rank k V`. -/
theorem rank_semidirectBernstein {k V : Type u} [Field k] [NonUnitalNonAssocRing V] [Module k V]
    (Ω : Module.End k V) :
    Module.rank k (SemidirectBernstein k V Ω) = 1 + Module.rank k V := by
  rw [(SemidirectBernstein.linearEquivProd Ω).rank_eq, rank_prod', CommSemiring.rank_self,
    add_comm]

/-- A commutative 4-algebra over `k` of `k`-dimension `c`. -/
structure FourAlgOfRank (k : Type u) [Field k] (c : Cardinal.{u}) where
  /-- The underlying type of the 4-algebra. -/
  carrier : Type u
  /-- The commutative non-associative ring structure on `carrier`. -/
  [ring : NonUnitalNonAssocCommRing carrier]
  /-- The `k`-module structure on `carrier`. -/
  [mod : Module k carrier]
  /-- Left scalar compatibility on `carrier`. -/
  [tower : IsScalarTower k carrier carrier]
  /-- Right scalar compatibility on `carrier`. -/
  [smulComm : SMulCommClass k carrier carrier]
  /-- The 4-algebra identity `(x * x) * (x * x) = 0`. -/
  isFour : IsFourAlgebra carrier
  /-- The dimension of `carrier` over `k` is `c`. -/
  rank_eq : Module.rank k carrier = c

attribute [local instance] FourAlgOfRank.ring FourAlgOfRank.mod FourAlgOfRank.tower
  FourAlgOfRank.smulComm

/-- Isomorphism setoid on `FourAlgOfRank k c`. -/
def fourAlgSetoid (k : Type u) [Field k] (c : Cardinal.{u}) : Setoid (FourAlgOfRank k c) where
  r A B := Nonempty (A.carrier ≃ₙₐ[k] B.carrier)
  iseqv :=
    ⟨fun A => ⟨NonUnitalAlgEquiv.refl k A.carrier⟩,
     fun ⟨e⟩ => ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩

/-- Isomorphism classes of `k`-4-algebras of dimension `c`. -/
abbrev FourAlgTypes (k : Type u) [Field k] (c : Cardinal.{u}) :=
  Quotient (fourAlgSetoid k c)

/-- A Bernstein algebra over `k` of `k`-dimension `c`. -/
structure BernsteinAlgOfRank (k : Type u) [Field k] (c : Cardinal.{u}) where
  /-- The underlying type of the Bernstein algebra. -/
  carrier : Type u
  /-- The commutative non-associative ring structure on `carrier`. -/
  [ring : NonUnitalNonAssocCommRing carrier]
  /-- The `k`-module structure on `carrier`. -/
  [mod : Module k carrier]
  /-- Left scalar compatibility on `carrier`. -/
  [tower : IsScalarTower k carrier carrier]
  /-- Right scalar compatibility on `carrier`. -/
  [smulComm : SMulCommClass k carrier carrier]
  /-- The weight homomorphism `ω : carrier →ₙₐ[k] k`. -/
  weight : carrier →ₙₐ[k] k
  /-- Proof that `weight` is a Bernstein weight. -/
  isBernstein : IsBernsteinWeight weight
  /-- The dimension of `carrier` over `k` is `c`. -/
  rank_eq : Module.rank k carrier = c

attribute [local instance] BernsteinAlgOfRank.ring BernsteinAlgOfRank.mod BernsteinAlgOfRank.tower
  BernsteinAlgOfRank.smulComm

/-- Baric isomorphism setoid on `BernsteinAlgOfRank k c`. -/
def bernsteinAlgSetoid (k : Type u) [Field k] (c : Cardinal.{u}) :
    Setoid (BernsteinAlgOfRank k c) where
  r A B := Nonempty (BaricEquiv A.weight B.weight)
  iseqv :=
    ⟨fun A => ⟨BaricEquiv.refl A.weight⟩,
     fun ⟨e⟩ => ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩

/-- Isomorphism classes of Bernstein algebras over `k` of dimension `c`. -/
abbrev BernsteinTypes (k : Type u) [Field k] (c : Cardinal.{u}) :=
  Quotient (bernsteinAlgSetoid k c)

/-- A normal Bernstein algebra over `k` of `k`-dimension `c`. -/
structure NormalBernsteinAlgOfRank (k : Type u) [Field k] (c : Cardinal.{u}) where
  /-- The underlying type of the normal Bernstein algebra. -/
  carrier : Type u
  /-- The commutative non-associative ring structure on `carrier`. -/
  [ring : NonUnitalNonAssocCommRing carrier]
  /-- The `k`-module structure on `carrier`. -/
  [mod : Module k carrier]
  /-- Left scalar compatibility on `carrier`. -/
  [tower : IsScalarTower k carrier carrier]
  /-- Right scalar compatibility on `carrier`. -/
  [smulComm : SMulCommClass k carrier carrier]
  /-- The weight homomorphism `ω : carrier →ₙₐ[k] k`. -/
  weight : carrier →ₙₐ[k] k
  /-- Proof that `weight` is a normal Bernstein weight. -/
  isNormal : IsNormalBernsteinWeight weight
  /-- The dimension of `carrier` over `k` is `c`. -/
  rank_eq : Module.rank k carrier = c

attribute [local instance] NormalBernsteinAlgOfRank.ring NormalBernsteinAlgOfRank.mod
  NormalBernsteinAlgOfRank.tower NormalBernsteinAlgOfRank.smulComm

/-- Baric isomorphism setoid on `NormalBernsteinAlgOfRank k c`. -/
def normalBernsteinAlgSetoid (k : Type u) [Field k] (c : Cardinal.{u}) :
    Setoid (NormalBernsteinAlgOfRank k c) where
  r A B := Nonempty (BaricEquiv A.weight B.weight)
  iseqv :=
    ⟨fun A => ⟨BaricEquiv.refl A.weight⟩,
     fun ⟨e⟩ => ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩

/-- Isomorphism classes of normal Bernstein algebras over `k` of dimension `c`. -/
abbrev NormalBernsteinTypes (k : Type u) [Field k] (c : Cardinal.{u}) :=
  Quotient (normalBernsteinAlgSetoid k c)

variable {k : Type u} [Field k] {c : Cardinal.{u}}

private def semidirectBernsteinAlgOfRank [NeZero (2 : k)] (V : FourAlgOfRank k c)
    (Ω : ↥(bernsteinOperators k V.carrier)) : BernsteinAlgOfRank k (1 + c) where
  carrier := SemidirectBernstein k V.carrier Ω.1
  weight := SemidirectBernstein.weightProj Ω.1
  isBernstein := isBernsteinWeight_weightProj_of V.isFour (mem_bernsteinOperators.mp Ω.2)
  rank_eq := by rw [rank_semidirectBernstein, V.rank_eq]

/-- The classifying map sending a pair `(T, [Ω])` (a 4-algebra isomorphism class `T` of dimension
`c` and an equivalence class of Bernstein operators on `Quotient.out T`) to the isomorphism class
of the semidirect product Bernstein algebra `V ⋊_{(·, Ω)} k` of dimension `1 + c`. -/
noncomputable def classifyingMap [NeZero (2 : k)] :
    (Σ T : FourAlgTypes k c, BernsteinOpQuotient k (Quotient.out T).carrier) →
      BernsteinTypes k (1 + c) :=
  fun ⟨T, q⟩ =>
    Quotient.liftOn q
      (fun Ω => Quotient.mk (bernsteinAlgSetoid k (1 + c))
        (semidirectBernsteinAlgOfRank (Quotient.out T) Ω))
      (fun Ω₁ Ω₂ h => by
        apply Quotient.sound
        exact (bernsteinOpEquiv_iff_nonempty_baricEquiv Ω₁.1 Ω₂.1).mp h)

/-- Over an infinite field of characteristic not `2`, the classifying map for Bernstein algebras of
dimension `1 + c` is bijective. -/
theorem classifyingMap_bijective [Infinite k] [NeZero (2 : k)] :
    Function.Bijective (classifyingMap (k := k) (c := c)) := by
  constructor
  · rintro ⟨T₁, q₁⟩ ⟨T₂, q₂⟩ h
    have hT : T₁ = T₂ := by
      revert h
      refine Quotient.inductionOn₂ q₁ q₂ fun Ω₁ Ω₂ h => ?_
      have hbar : Nonempty (BaricEquiv (SemidirectBernstein.weightProj Ω₁.1)
          (SemidirectBernstein.weightProj Ω₂.1)) :=
        Quotient.exact (s := bernsteinAlgSetoid k (1 + c)) h
      obtain ⟨ψ⟩ := hbar
      have hrel : (fourAlgSetoid k c).r (Quotient.out T₁) (Quotient.out T₂) :=
        ⟨nonUnitalAlgEquivOfSemidirectBaricEquiv ψ⟩
      rw [← Quotient.out_eq T₁, ← Quotient.out_eq T₂]
      exact Quotient.sound hrel
    subst hT
    congr 1
    revert h
    refine Quotient.inductionOn₂ q₁ q₂ fun Ω₁ Ω₂ h => ?_
    have hbar : Nonempty (BaricEquiv (SemidirectBernstein.weightProj Ω₁.1)
        (SemidirectBernstein.weightProj Ω₂.1)) :=
      Quotient.exact (s := bernsteinAlgSetoid k (1 + c)) h
    exact Quotient.sound ((bernsteinOpEquiv_iff_nonempty_baricEquiv Ω₁.1 Ω₂.1).mpr hbar)
  · intro x
    refine Quotient.inductionOn x fun A => ?_
    obtain ⟨hfour, Ω₀, ψ₀, hΩ₀, _⟩ := structure_bernstein A.isBernstein
    have hrank : Module.rank k (baricKer A.weight) = c := by
      apply cardinal_one_add_cancel
      rw [← rank_semidirectBernstein Ω₀,
        (linearEquivOfNonUnitalAlgEquiv ψ₀.toNonUnitalAlgEquiv).rank_eq, A.rank_eq]
    let K : FourAlgOfRank k c :=
      { carrier := ↥(baricKer A.weight)
        isFour := hfour
        rank_eq := hrank }
    let T : FourAlgTypes k c := Quotient.mk (fourAlgSetoid k c) K
    have hout : (fourAlgSetoid k c).r K (Quotient.out T) :=
      Quotient.exact (s := fourAlgSetoid k c) (Quotient.out_eq T).symm
    obtain ⟨e⟩ := hout
    let Ω : Module.End k (Quotient.out T).carrier := conjEndOfAlgEquiv e Ω₀
    have hΩ : Ω ∈ bernsteinOperators k (Quotient.out T).carrier :=
      mem_bernsteinOperators.mpr (conjEndOfAlgEquiv_isBernsteinOperator e hΩ₀)
    refine ⟨⟨T, Quotient.mk (bernsteinOpSetoid k (Quotient.out T).carrier) ⟨Ω, hΩ⟩⟩, ?_⟩
    apply Quotient.sound
    exact ⟨(semidirectBaricEquivOfAlgEquiv e Ω₀).symm.trans ψ₀⟩

/-- Explicit bijection classifying all Bernstein algebras of dimension `1 + c` over an infinite
field of characteristic not `2`. -/
noncomputable def classifyingEquiv [Infinite k] [NeZero (2 : k)] :
    (Σ T : FourAlgTypes k c, BernsteinOpQuotient k (Quotient.out T).carrier) ≃
      BernsteinTypes k (1 + c) :=
  Equiv.ofBijective (classifyingMap (k := k) (c := c))
    (classifyingMap_bijective (k := k) (c := c))

private def semidirectNormalBernsteinAlgOfRank [NeZero (2 : k)] (V : FourAlgOfRank k c)
    (Ω : ↥(normalBernsteinOperators k V.carrier)) : NormalBernsteinAlgOfRank k (1 + c) where
  carrier := SemidirectBernstein k V.carrier Ω.1
  weight := SemidirectBernstein.weightProj Ω.1
  isNormal :=
    (isNormalBernsteinWeight_weightProj_iff Ω.1).mpr
      ⟨V.isFour, mem_normalBernsteinOperators.mp Ω.2⟩
  rank_eq := by rw [rank_semidirectBernstein, V.rank_eq]

/-- The classifying map for normal Bernstein algebras of dimension `1 + c`. -/
noncomputable def normalClassifyingMap [NeZero (2 : k)] :
    (Σ T : FourAlgTypes k c, NormalBernsteinOpQuotient k (Quotient.out T).carrier) →
      NormalBernsteinTypes k (1 + c) :=
  fun ⟨T, q⟩ =>
    Quotient.liftOn q
      (fun Ω => Quotient.mk (normalBernsteinAlgSetoid k (1 + c))
        (semidirectNormalBernsteinAlgOfRank (Quotient.out T) Ω))
      (fun Ω₁ Ω₂ h => by
        apply Quotient.sound
        exact (bernsteinOpEquiv_iff_nonempty_baricEquiv Ω₁.1 Ω₂.1).mp h)

/-- Over any field of characteristic not `2`, the classifying map for normal Bernstein algebras of
dimension `1 + c` is bijective. -/
theorem normalClassifyingMap_bijective [NeZero (2 : k)] :
    Function.Bijective (normalClassifyingMap (k := k) (c := c)) := by
  constructor
  · rintro ⟨T₁, q₁⟩ ⟨T₂, q₂⟩ h
    have hT : T₁ = T₂ := by
      revert h
      refine Quotient.inductionOn₂ q₁ q₂ fun Ω₁ Ω₂ h => ?_
      have hbar : Nonempty (BaricEquiv (SemidirectBernstein.weightProj Ω₁.1)
          (SemidirectBernstein.weightProj Ω₂.1)) :=
        Quotient.exact (s := normalBernsteinAlgSetoid k (1 + c)) h
      obtain ⟨ψ⟩ := hbar
      have hrel : (fourAlgSetoid k c).r (Quotient.out T₁) (Quotient.out T₂) :=
        ⟨nonUnitalAlgEquivOfSemidirectBaricEquiv ψ⟩
      rw [← Quotient.out_eq T₁, ← Quotient.out_eq T₂]
      exact Quotient.sound hrel
    subst hT
    congr 1
    revert h
    refine Quotient.inductionOn₂ q₁ q₂ fun Ω₁ Ω₂ h => ?_
    have hbar : Nonempty (BaricEquiv (SemidirectBernstein.weightProj Ω₁.1)
        (SemidirectBernstein.weightProj Ω₂.1)) :=
      Quotient.exact (s := normalBernsteinAlgSetoid k (1 + c)) h
    exact Quotient.sound ((bernsteinOpEquiv_iff_nonempty_baricEquiv Ω₁.1 Ω₂.1).mpr hbar)
  · intro x
    refine Quotient.inductionOn x fun A => ?_
    obtain ⟨hfour, Ω₀, ψ₀, hΩ₀, _⟩ := structure_normalBernstein A.isNormal
    have hrank : Module.rank k (baricKer A.weight) = c := by
      apply cardinal_one_add_cancel
      rw [← rank_semidirectBernstein Ω₀,
        (linearEquivOfNonUnitalAlgEquiv ψ₀.toNonUnitalAlgEquiv).rank_eq, A.rank_eq]
    let K : FourAlgOfRank k c :=
      { carrier := ↥(baricKer A.weight)
        isFour := hfour
        rank_eq := hrank }
    let T : FourAlgTypes k c := Quotient.mk (fourAlgSetoid k c) K
    have hout : (fourAlgSetoid k c).r K (Quotient.out T) :=
      Quotient.exact (s := fourAlgSetoid k c) (Quotient.out_eq T).symm
    obtain ⟨e⟩ := hout
    let Ω : Module.End k (Quotient.out T).carrier := conjEndOfAlgEquiv e Ω₀
    have hΩ : Ω ∈ normalBernsteinOperators k (Quotient.out T).carrier :=
      mem_normalBernsteinOperators.mpr (conjEndOfAlgEquiv_isNormalBernsteinOperator e hΩ₀)
    refine ⟨⟨T, Quotient.mk (normalBernsteinOpSetoid k (Quotient.out T).carrier) ⟨Ω, hΩ⟩⟩, ?_⟩
    apply Quotient.sound
    exact ⟨(semidirectBaricEquivOfAlgEquiv e Ω₀).symm.trans ψ₀⟩

/-- Explicit bijection classifying all normal Bernstein algebras of dimension `1 + c` over any
field of characteristic not `2`. -/
noncomputable def normalClassifyingEquiv [NeZero (2 : k)] :
    (Σ T : FourAlgTypes k c, NormalBernsteinOpQuotient k (Quotient.out T).carrier) ≃
      NormalBernsteinTypes k (1 + c) :=
  Equiv.ofBijective (normalClassifyingMap (k := k) (c := c))
    (normalClassifyingMap_bijective (k := k) (c := c))

end Classification

/-! ### Classification of Bernstein Algebras with a Fixed Bar-Ideal -/

section FixedBaricKer

universe u

/-- A Bernstein algebra over `k` whose bar-ideal `baricKer weight` is isomorphic to `V`. -/
structure BernsteinAlgWithBaricKer (k V : Type u) [Field k]
    [NonUnitalNonAssocCommRing V] [Module k V] where
  /-- The underlying type of the Bernstein algebra. -/
  carrier : Type u
  /-- The commutative non-associative ring structure on `carrier`. -/
  [ring : NonUnitalNonAssocCommRing carrier]
  /-- The `k`-module structure on `carrier`. -/
  [mod : Module k carrier]
  /-- Left scalar compatibility on `carrier`. -/
  [tower : IsScalarTower k carrier carrier]
  /-- Right scalar compatibility on `carrier`. -/
  [smulComm : SMulCommClass k carrier carrier]
  /-- The weight homomorphism `ω : carrier →ₙₐ[k] k`. -/
  weight : carrier →ₙₐ[k] k
  /-- Proof that `weight` is a Bernstein weight. -/
  isBernstein : IsBernsteinWeight weight
  /-- Proof that the bar-ideal is isomorphic to `V` as a `k`-algebra. -/
  ker_equiv : Nonempty (baricKer weight ≃ₙₐ[k] V)

attribute [local instance] BernsteinAlgWithBaricKer.ring BernsteinAlgWithBaricKer.mod
  BernsteinAlgWithBaricKer.tower BernsteinAlgWithBaricKer.smulComm

/-- Baric isomorphism setoid on `BernsteinAlgWithBaricKer k V`. -/
def bernsteinWithBaricKerSetoid (k V : Type u) [Field k]
    [NonUnitalNonAssocCommRing V] [Module k V] : Setoid (BernsteinAlgWithBaricKer k V) where
  r A B := Nonempty (BaricEquiv A.weight B.weight)
  iseqv :=
    ⟨fun A => ⟨BaricEquiv.refl A.weight⟩,
     fun ⟨e⟩ => ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩

/-- Isomorphism classes of Bernstein algebras over `k` with bar-ideal isomorphic to `V`. -/
abbrev BernsteinTypesWithBaricKer (k V : Type u) [Field k]
    [NonUnitalNonAssocCommRing V] [Module k V] :=
  Quotient (bernsteinWithBaricKerSetoid k V)

variable {k V : Type u} [Field k] [NonUnitalNonAssocCommRing V] [Module k V]
  [IsScalarTower k V V] [SMulCommClass k V V]

private def semidirectWithBaricKer [NeZero (2 : k)] (hV : IsFourAlgebra V)
    (Ω : ↥(bernsteinOperators k V)) : BernsteinAlgWithBaricKer k V where
  carrier := SemidirectBernstein k V Ω.1
  weight := SemidirectBernstein.weightProj Ω.1
  isBernstein := isBernsteinWeight_weightProj_of hV (mem_bernsteinOperators.mp Ω.2)
  ker_equiv := ⟨baricKerWeightProjEquiv Ω.1⟩

/-- The classifying map sending an equivalence class of Bernstein operators on a fixed 4-algebra
`V` to the isomorphism class of `SemidirectBernstein k V Ω` with bar-ideal isomorphic to `V`. -/
noncomputable def fiberClassifyingMap [NeZero (2 : k)] (hV : IsFourAlgebra V) :
    BernsteinOpQuotient k V → BernsteinTypesWithBaricKer k V :=
  Quotient.lift
    (fun Ω => Quotient.mk (bernsteinWithBaricKerSetoid k V) (semidirectWithBaricKer hV Ω))
    (fun Ω₁ Ω₂ h => by
      apply Quotient.sound
      exact (bernsteinOpEquiv_iff_nonempty_baricEquiv Ω₁.1 Ω₂.1).mp h)

/-- Over an infinite field of characteristic not `2`, the quotient `BO(V, ·) / ≈` bijectively
classifies all Bernstein algebras whose bar-ideal is isomorphic to `V`. -/
theorem fiberClassifyingMap_bijective [Infinite k] [NeZero (2 : k)] (hV : IsFourAlgebra V) :
    Function.Bijective (fiberClassifyingMap (k := k) (V := V) hV) := by
  constructor
  · intro q₁ q₂ h
    revert h
    refine Quotient.inductionOn₂ q₁ q₂ fun Ω₁ Ω₂ h => ?_
    have hbar : Nonempty (BaricEquiv (SemidirectBernstein.weightProj Ω₁.1)
        (SemidirectBernstein.weightProj Ω₂.1)) :=
      Quotient.exact (s := bernsteinWithBaricKerSetoid k V) h
    exact Quotient.sound ((bernsteinOpEquiv_iff_nonempty_baricEquiv Ω₁.1 Ω₂.1).mpr hbar)
  · intro x
    refine Quotient.inductionOn x fun A => ?_
    obtain ⟨_, Ω₀, ψ₀, hΩ₀, _⟩ := structure_bernstein A.isBernstein
    obtain ⟨e⟩ := A.ker_equiv
    let Ω : Module.End k V := conjEndOfAlgEquiv e Ω₀
    have hΩ : Ω ∈ bernsteinOperators k V :=
      mem_bernsteinOperators.mpr (conjEndOfAlgEquiv_isBernsteinOperator e hΩ₀)
    refine ⟨Quotient.mk (bernsteinOpSetoid k V) ⟨Ω, hΩ⟩, ?_⟩
    apply Quotient.sound
    exact ⟨(semidirectBaricEquivOfAlgEquiv e Ω₀).symm.trans ψ₀⟩

/-- Explicit bijection between `BO(V, ·) / ≈` and isomorphism classes of Bernstein algebras whose
bar-ideal is isomorphic to `V`. -/
noncomputable def fiberClassifyingEquiv [Infinite k] [NeZero (2 : k)] (hV : IsFourAlgebra V) :
    BernsteinOpQuotient k V ≃ BernsteinTypesWithBaricKer k V :=
  Equiv.ofBijective (fiberClassifyingMap (k := k) (V := V) hV)
    (fiberClassifyingMap_bijective (k := k) (V := V) hV)

end FixedBaricKer

end Papers.arxiv_2203_13627
