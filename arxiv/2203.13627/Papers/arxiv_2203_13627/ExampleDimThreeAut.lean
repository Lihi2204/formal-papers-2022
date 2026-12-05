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

public import Papers.arxiv_2203_13627.ExampleDimThree

import Mathlib.Tactic.Ring

/-!
# Automorphism Groups for the Three-Dimensional Non-Abelian 4-Algebra Example

This module completes the automorphism group computations for the three 4-dimensional Bernstein
algebras `V ⋊_{(·, Ω_i)} k` (`i = 1, 2, 3`) from G. Militaru, *On the structure and classification
of Bernstein algebras* (`arXiv:2203.13627`), where `(V, ·) = ExDimThreeAlg k`:

* `baricAutOmega1Equiv`: `BaricAut (SemidirectBernstein.weightProj omega1) ≃* ExDimThreeAut1 k`,
  where `ExDimThreeAut1 k` is `k × kˣ × kˣ` with multiplication
  `(v, a, c) * (v', a', c') = (v + v' * c, a * a', c * c')`.
* `baricAutOmega2EquivAlgAut` and `baricAutOmega2Equiv`:
  `BaricAut (SemidirectBernstein.weightProj omega2) ≃* ExDimThreeAlgAut k` and
  `BaricAut (SemidirectBernstein.weightProj omega2) ≃* exDimThreeMatrixSubgroup k`.
* `baricAutOmega3Equiv`: `BaricAut (SemidirectBernstein.weightProj omega3) ≃* ExDimThreeAut3 k`,
  where `ExDimThreeAut3 k` is `k × kˣ` with multiplication
  `(v, a) * (v', a') = (v + v' * a, a * a')`.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2203_13627

open NonAssocRing

/-- The group `k × kˣ × kˣ` with multiplication
`(v, a, c) * (v', a', c') = (v + v' * c, a * a', c * c')`. -/
@[ext]
structure ExDimThreeAut1 (k : Type*) [Field k] where
  /-- Translation parameter `v ∈ k`. -/
  v : k
  /-- First diagonal scaling parameter `a ∈ kˣ`. -/
  a : kˣ
  /-- Second diagonal scaling parameter `c ∈ kˣ`. -/
  c : kˣ

/-- The group `k × kˣ` with multiplication `(v, a) * (v', a') = (v + v' * a, a * a')`. -/
@[ext]
structure ExDimThreeAut3 (k : Type*) [Field k] where
  /-- Translation parameter `v ∈ k`. -/
  v : k
  /-- Diagonal scaling parameter `a ∈ kˣ`. -/
  a : kˣ

section ThreeBernsteinAutGroups

variable {k : Type*} [Field k]

namespace ExDimThreeAut1

/-- Group structure on `ExDimThreeAut1 k`. -/
instance instGroup : Group (ExDimThreeAut1 k) where
  one := ⟨0, 1, 1⟩
  mul x y := ⟨x.v + y.v * (x.c : k), x.a * y.a, x.c * y.c⟩
  inv x := ⟨-(x.v * ((x.c⁻¹ : kˣ) : k)), x.a⁻¹, x.c⁻¹⟩
  mul_assoc x y z := by
    apply ExDimThreeAut1.ext
    · change (x.v + y.v * (x.c : k)) + z.v * ((x.c * y.c : kˣ) : k) =
        x.v + (y.v + z.v * (y.c : k)) * (x.c : k)
      rw [Units.val_mul]; ring
    · exact mul_assoc x.a y.a z.a
    · exact mul_assoc x.c y.c z.c
  one_mul x := by
    apply ExDimThreeAut1.ext
    · change 0 + x.v * ((1 : kˣ) : k) = x.v; simp
    · exact one_mul x.a
    · exact one_mul x.c
  mul_one x := by
    apply ExDimThreeAut1.ext
    · change x.v + 0 * (x.c : k) = x.v; simp
    · exact mul_one x.a
    · exact mul_one x.c
  inv_mul_cancel x := by
    apply ExDimThreeAut1.ext
    · change -(x.v * ((x.c⁻¹ : kˣ) : k)) + x.v * ((x.c⁻¹ : kˣ) : k) = 0
      exact neg_add_cancel _
    · exact inv_mul_cancel x.a
    · exact inv_mul_cancel x.c

/-- Translation component of a product in `ExDimThreeAut1 k`. -/
@[simp, grind =]
theorem mul_v (x y : ExDimThreeAut1 k) : (x * y).v = x.v + y.v * (x.c : k) := by rfl

/-- First unit component of a product in `ExDimThreeAut1 k`. -/
@[simp, grind =]
theorem mul_a (x y : ExDimThreeAut1 k) : (x * y).a = x.a * y.a := by rfl

/-- Second unit component of a product in `ExDimThreeAut1 k`. -/
@[simp, grind =]
theorem mul_c (x y : ExDimThreeAut1 k) : (x * y).c = x.c * y.c := by rfl

end ExDimThreeAut1

namespace ExDimThreeAut3

/-- Group structure on `ExDimThreeAut3 k`. -/
instance instGroup : Group (ExDimThreeAut3 k) where
  one := ⟨0, 1⟩
  mul x y := ⟨x.v + y.v * (x.a : k), x.a * y.a⟩
  inv x := ⟨-(x.v * ((x.a⁻¹ : kˣ) : k)), x.a⁻¹⟩
  mul_assoc x y z := by
    apply ExDimThreeAut3.ext
    · change (x.v + y.v * (x.a : k)) + z.v * ((x.a * y.a : kˣ) : k) =
        x.v + (y.v + z.v * (y.a : k)) * (x.a : k)
      rw [Units.val_mul]; ring
    · exact mul_assoc x.a y.a z.a
  one_mul x := by
    apply ExDimThreeAut3.ext
    · change 0 + x.v * ((1 : kˣ) : k) = x.v; simp
    · exact one_mul x.a
  mul_one x := by
    apply ExDimThreeAut3.ext
    · change x.v + 0 * (x.a : k) = x.v; simp
    · exact mul_one x.a
  inv_mul_cancel x := by
    apply ExDimThreeAut3.ext
    · change -(x.v * ((x.a⁻¹ : kˣ) : k)) + x.v * ((x.a⁻¹ : kˣ) : k) = 0
      exact neg_add_cancel _
    · exact inv_mul_cancel x.a

/-- Translation component of a product in `ExDimThreeAut3 k`. -/
@[simp, grind =]
theorem mul_v (x y : ExDimThreeAut3 k) : (x * y).v = x.v + y.v * (x.a : k) := by rfl

/-- Unit component of a product in `ExDimThreeAut3 k`. -/
@[simp, grind =]
theorem mul_a (x y : ExDimThreeAut3 k) : (x * y).a = x.a * y.a := by rfl

end ExDimThreeAut3

private def algEquivOfAutSubgroupElem {Ω : Module.End k (ExDimThreeAlg k)}
    (p : bernsteinAutSubgroup Ω) : ExDimThreeAlg k ≃ₙₐ[k] ExDimThreeAlg k where
  toFun := p.1.lin
  invFun := p.1.lin.symm
  left_inv := p.1.lin.left_inv
  right_inv := p.1.lin.right_inv
  map_mul' := ((mem_bernsteinAutSubgroup Ω p.1).mp p.2).1
  map_add' := p.1.lin.map_add
  map_smul' := p.1.lin.map_smul

private theorem algEquivOfAutSubgroupElem_apply {Ω : Module.End k (ExDimThreeAlg k)}
    (p : bernsteinAutSubgroup Ω) (x : ExDimThreeAlg k) :
    algEquivOfAutSubgroupElem p x = p.1.lin x := rfl

private def linearEquivOfParams (a c : kˣ) (b : k) :
    ExDimThreeAlg k ≃ₗ[k] ExDimThreeAlg k where
  toFun := exDimThreeAutOfParams a c b
  invFun := (exDimThreeAutOfParams a c b).symm
  left_inv := (exDimThreeAutOfParams a c b).left_inv
  right_inv := (exDimThreeAutOfParams a c b).right_inv
  map_add' := map_add (exDimThreeAutOfParams a c b)
  map_smul' := map_smul (exDimThreeAutOfParams a c b)

private theorem linearEquivOfParams_apply (a c : kˣ) (b : k) (x : ExDimThreeAlg k) :
    linearEquivOfParams a c b x = exDimThreeAutOfParams a c b x := rfl

private theorem linearEquivOfParams_map_mul (a c : kˣ) (b : k) (u w : ExDimThreeAlg k) :
    linearEquivOfParams a c b (u * w) =
      linearEquivOfParams a c b u * linearEquivOfParams a c b w :=
  map_mul (exDimThreeAutOfParams a c b) u w

private theorem bernsteinAutSubgroup_omega1_decomp [NeZero (2 : k)]
    (p : bernsteinAutSubgroup (omega1 (k := k))) :
    ∃ (v : k) (a c : kˣ),
      p.1.vec = ⟨0, 0, v⟩ ∧ p.1.lin = linearEquivOfParams a c 0 := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
  have hp := (mem_bernsteinAutSubgroup (omega1 (k := k)) p.1).mp p.2
  obtain ⟨⟨a, c, b⟩, hf, _⟩ := exDimThreeAut_exists_unique (algEquivOfAutSubgroupElem p)
  have hlin : ∀ x, p.1.lin x = exDimThreeAutOfParams a c b x := fun x => DFunLike.congr_fun hf x
  have hv1 : p.1.vec.c1 = 0 := by simpa using (congrArg ExDimThreeAlg.c1 hp.2.1).symm
  have he2 := hp.2.2 ExDimThreeAlg.e2
  have hv0 : p.1.vec.c0 = 0 := by
    have h := congrArg ExDimThreeAlg.c0 he2
    simp only [hlin, omegaFamily1_apply, exDimThreeAutOfParams_apply, ExDimThreeAlg.e2_c0,
      ExDimThreeAlg.e2_c1, ExDimThreeAlg.e2_c2, ExDimThreeAlg.sub_c0, ExDimThreeAlg.smul_c0,
      ExDimThreeAlg.mul_c0, mul_zero, add_zero, sub_self, zero_mul, one_mul, zero_add] at h
    exact (mul_eq_zero.mp h.symm).resolve_left h2
  have hb0 : b = 0 := by
    have h := congrArg ExDimThreeAlg.c2 he2
    simp only [hlin, omegaFamily1_apply, exDimThreeAutOfParams_apply, ExDimThreeAlg.e2_c0,
      ExDimThreeAlg.e2_c1, ExDimThreeAlg.e2_c2, ExDimThreeAlg.sub_c2, ExDimThreeAlg.smul_c2,
      ExDimThreeAlg.mul_c2, mul_zero, add_zero, mul_one, zero_sub, neg_eq_zero] at h
    simpa using h
  refine ⟨p.1.vec.c2, a, c, by ext <;> first | exact hv0 | exact hv1 | rfl, ?_⟩
  ext x
  · change (p.1.lin x).c0 = (linearEquivOfParams a c 0 x).c0
    rw [hlin, hb0, linearEquivOfParams_apply]
  · change (p.1.lin x).c1 = (linearEquivOfParams a c 0 x).c1
    rw [hlin, hb0, linearEquivOfParams_apply]
  · change (p.1.lin x).c2 = (linearEquivOfParams a c 0 x).c2
    rw [hlin, hb0, linearEquivOfParams_apply]

/-- Group isomorphism between `BaricAut (SemidirectBernstein.weightProj omega1)` and
`ExDimThreeAut1 k` over a field of characteristic not `2`. -/
def baricAutOmega1Equiv [NeZero (2 : k)] :
    BaricAut (SemidirectBernstein.weightProj (omega1 (k := k))) ≃* ExDimThreeAut1 k :=
  let subEquiv : ExDimThreeAut1 k ≃* bernsteinAutSubgroup (omega1 (k := k)) :=
    { toFun := fun x =>
        ⟨AffineSemidirect.mk ⟨0, 0, x.v⟩ (linearEquivOfParams x.a x.c 0), by
          rw [mem_bernsteinAutSubgroup, AffineSemidirect.vec_mk, AffineSemidirect.lin_mk]
          refine ⟨linearEquivOfParams_map_mul x.a x.c 0, by ext <;> simp, fun u => ?_⟩
          ext <;> simp [linearEquivOfParams_apply]⟩
      invFun := fun p =>
        have ha : (p.1.lin ExDimThreeAlg.e1).c0 ≠ 0 := by
          obtain ⟨v, a, c, _, hlin⟩ := bernsteinAutSubgroup_omega1_decomp p
          rw [hlin, linearEquivOfParams_apply]; simp [a.ne_zero]
        have hc : (p.1.lin ExDimThreeAlg.e3).c2 ≠ 0 := by
          obtain ⟨v, a, c, _, hlin⟩ := bernsteinAutSubgroup_omega1_decomp p
          rw [hlin, linearEquivOfParams_apply]; simp [c.ne_zero]
        ⟨p.1.vec.c2, Units.mk0 (p.1.lin ExDimThreeAlg.e1).c0 ha,
          Units.mk0 (p.1.lin ExDimThreeAlg.e3).c2 hc⟩
      left_inv := fun x => by
        apply ExDimThreeAut1.ext
        · simp [AffineSemidirect.vec_mk]
        · apply Units.ext; simp [AffineSemidirect.lin_mk, linearEquivOfParams_apply]
        · apply Units.ext; simp [AffineSemidirect.lin_mk, linearEquivOfParams_apply]
      right_inv := fun p => by
        obtain ⟨v, a, c, hvec, hlin⟩ := bernsteinAutSubgroup_omega1_decomp p
        apply Subtype.ext
        apply AffineSemidirect.ext
        · dsimp only
          rw [AffineSemidirect.vec_mk, hvec]
        · dsimp only
          rw [AffineSemidirect.lin_mk]
          have ha_eq : Units.mk0 (p.1.lin ExDimThreeAlg.e1).c0
              (by obtain ⟨v', a', c', _, hlin'⟩ := bernsteinAutSubgroup_omega1_decomp p
                  rw [hlin', linearEquivOfParams_apply]; simp [a'.ne_zero]) = a := by
            apply Units.ext; rw [Units.val_mk0, hlin, linearEquivOfParams_apply]; simp
          have hc_eq : Units.mk0 (p.1.lin ExDimThreeAlg.e3).c2
              (by obtain ⟨v', a', c', _, hlin'⟩ := bernsteinAutSubgroup_omega1_decomp p
                  rw [hlin', linearEquivOfParams_apply]; simp [c'.ne_zero]) = c := by
            apply Units.ext; rw [Units.val_mk0, hlin, linearEquivOfParams_apply]; simp
          rw [ha_eq, hc_eq, hlin]
      map_mul' := fun x y => by
        apply Subtype.ext
        apply AffineSemidirect.ext
        · dsimp only
          rw [AffineSemidirect.vec_mk, Subgroup.coe_mul, AffineSemidirect.vec_mul]
          simp only [AffineSemidirect.vec_mk, AffineSemidirect.lin_mk, linearEquivOfParams_apply]
          ext <;> simp [mul_comm]
        · dsimp only
          rw [AffineSemidirect.lin_mk, Subgroup.coe_mul, AffineSemidirect.lin_mul]
          simp only [AffineSemidirect.lin_mk]
          ext u
          · change (linearEquivOfParams (x.a * y.a) (x.c * y.c) 0 u).c0 =
              (linearEquivOfParams x.a x.c 0 (linearEquivOfParams y.a y.c 0 u)).c0
            simp [linearEquivOfParams_apply, mul_assoc]
          · change (linearEquivOfParams (x.a * y.a) (x.c * y.c) 0 u).c1 =
              (linearEquivOfParams x.a x.c 0 (linearEquivOfParams y.a y.c 0 u)).c1
            simp [linearEquivOfParams_apply]
          · change (linearEquivOfParams (x.a * y.a) (x.c * y.c) 0 u).c2 =
              (linearEquivOfParams x.a x.c 0 (linearEquivOfParams y.a y.c 0 u)).c2
            simp [linearEquivOfParams_apply, mul_assoc] }
  (bernsteinAutEquiv (omega1 (k := k))).symm.trans subEquiv.symm

private theorem bernsteinAutSubgroup_omega2_vec [NeZero (2 : k)]
    (p : bernsteinAutSubgroup (omega2 (k := k))) : p.1.vec = 0 := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne (2 : k)
  have hp := (mem_bernsteinAutSubgroup (omega2 (k := k)) p.1).mp p.2
  obtain ⟨⟨a, c, b⟩, hf, _⟩ := exDimThreeAut_exists_unique (algEquivOfAutSubgroupElem p)
  have hlin : ∀ x, p.1.lin x = exDimThreeAutOfParams a c b x := fun x => DFunLike.congr_fun hf x
  have hv1 : p.1.vec.c1 = 0 := by simpa using (congrArg ExDimThreeAlg.c1 hp.2.1).symm
  have hv2 : p.1.vec.c2 = 0 := by simpa using (congrArg ExDimThreeAlg.c2 hp.2.1).symm
  have hv0 : p.1.vec.c0 = 0 := by
    have h := congrArg ExDimThreeAlg.c0 (hp.2.2 ExDimThreeAlg.e2)
    simp only [hlin, omegaFamily2_apply, exDimThreeAutOfParams_apply, ExDimThreeAlg.e2_c0,
      ExDimThreeAlg.e2_c1, ExDimThreeAlg.e2_c2, ExDimThreeAlg.smul_c0,
      ExDimThreeAlg.mul_c0, mul_zero, add_zero, sub_self, zero_mul, one_mul, zero_add] at h
    exact (mul_eq_zero.mp h.symm).resolve_left h2
  ext
  · exact hv0
  · exact hv1
  · exact hv2

/-- Group isomorphism between `BaricAut (SemidirectBernstein.weightProj omega2)` and
`ExDimThreeAlgAut k` over a field of characteristic not `2`. -/
def baricAutOmega2EquivAlgAut [NeZero (2 : k)] :
    BaricAut (SemidirectBernstein.weightProj (omega2 (k := k))) ≃* ExDimThreeAlgAut k :=
  let subEquiv : bernsteinAutSubgroup (omega2 (k := k)) ≃* ExDimThreeAlgAut k :=
    { toFun := fun p => ⟨algEquivOfAutSubgroupElem p⟩
      invFun := fun f =>
        let linF : ExDimThreeAlg k ≃ₗ[k] ExDimThreeAlg k :=
          { toFun := f.toEquiv
            invFun := f.toEquiv.symm
            left_inv := f.toEquiv.left_inv
            right_inv := f.toEquiv.right_inv
            map_add' := map_add f.toEquiv
            map_smul' := map_smul f.toEquiv }
        ⟨AffineSemidirect.mk 0 linF, by
          rw [mem_bernsteinAutSubgroup, AffineSemidirect.vec_mk, AffineSemidirect.lin_mk]
          obtain ⟨⟨a, c, b⟩, hf, _⟩ := exDimThreeAut_exists_unique f.toEquiv
          refine ⟨fun u w => map_mul f.toEquiv u w, by ext <;> simp, fun u => ?_⟩
          change f.toEquiv (omega2 u) - omega2 (f.toEquiv u) = (2 : k) • (f.toEquiv u * 0)
          rw [hf]; ext <;> simp⟩
      left_inv := fun p => by
        apply Subtype.ext
        apply AffineSemidirect.ext
        · dsimp only
          rw [AffineSemidirect.vec_mk, bernsteinAutSubgroup_omega2_vec p]
        · dsimp only
          rw [AffineSemidirect.lin_mk]
          apply LinearEquiv.ext
          intro x
          exact algEquivOfAutSubgroupElem_apply p x
      right_inv := fun f => by
        apply ExDimThreeAlgAut.ext
        apply NonUnitalAlgEquiv.ext
        intro x
        dsimp only
        rw [algEquivOfAutSubgroupElem_apply, AffineSemidirect.lin_mk]
        rfl
      map_mul' := fun q p => by
        apply ExDimThreeAlgAut.ext
        ext x
        · change ((q * p).1.lin x).c0 = (q.1.lin (p.1.lin x)).c0
          rw [Subgroup.coe_mul, AffineSemidirect.lin_mul]; rfl
        · change ((q * p).1.lin x).c1 = (q.1.lin (p.1.lin x)).c1
          rw [Subgroup.coe_mul, AffineSemidirect.lin_mul]; rfl
        · change ((q * p).1.lin x).c2 = (q.1.lin (p.1.lin x)).c2
          rw [Subgroup.coe_mul, AffineSemidirect.lin_mul]; rfl }
  (bernsteinAutEquiv (omega2 (k := k))).symm.trans subEquiv

/-- Group isomorphism between `BaricAut (SemidirectBernstein.weightProj omega2)` and
`exDimThreeMatrixSubgroup k` over a field of characteristic not `2`. -/
def baricAutOmega2Equiv [NeZero (2 : k)] :
    BaricAut (SemidirectBernstein.weightProj (omega2 (k := k))) ≃* exDimThreeMatrixSubgroup k :=
  baricAutOmega2EquivAlgAut.trans exDimThreeAlgAutEquivMatrix

private theorem bernsteinAutSubgroup_omega3_decomp [NeZero (2 : k)]
    (p : bernsteinAutSubgroup (omega3 (k := k))) :
    ∃ (v : k) (a : kˣ),
      p.1.vec = ⟨v, 0, 0⟩ ∧ p.1.lin = linearEquivOfParams a a (-(2 : k) * v) := by
  have hp := (mem_bernsteinAutSubgroup (omega3 (k := k)) p.1).mp p.2
  obtain ⟨⟨a, c, b⟩, hf, _⟩ := exDimThreeAut_exists_unique (algEquivOfAutSubgroupElem p)
  have hlin : ∀ x, p.1.lin x = exDimThreeAutOfParams a c b x := fun x => DFunLike.congr_fun hf x
  have hv1 : p.1.vec.c1 = 0 := by simpa using (congrArg ExDimThreeAlg.c1 hp.2.1).symm
  have hv2 : p.1.vec.c2 = 0 := by simpa using (congrArg ExDimThreeAlg.c2 hp.2.1).symm
  have hb : b = -(2 : k) * p.1.vec.c0 := by
    have h := congrArg ExDimThreeAlg.c0 (hp.2.2 ExDimThreeAlg.e2)
    simp only [hlin, omegaFamily2_apply, exDimThreeAutOfParams_apply, ExDimThreeAlg.e2_c0,
      ExDimThreeAlg.e2_c1, ExDimThreeAlg.e2_c2, ExDimThreeAlg.sub_c0, ExDimThreeAlg.smul_c0,
      ExDimThreeAlg.mul_c0, mul_zero, add_zero, zero_add, one_mul, zero_mul, zero_sub] at h
    linear_combination -h
  have hc : c = a := by
    have h := congrArg ExDimThreeAlg.c0 (hp.2.2 ExDimThreeAlg.e3)
    simp only [hlin, omegaFamily2_apply, exDimThreeAutOfParams_apply, ExDimThreeAlg.e3_c0,
      ExDimThreeAlg.e3_c1, ExDimThreeAlg.e3_c2, ExDimThreeAlg.sub_c0, ExDimThreeAlg.smul_c0,
      ExDimThreeAlg.mul_c0, mul_zero, add_zero, zero_add, one_mul, mul_one, zero_mul] at h
    exact Units.ext (sub_eq_zero.mp h).symm
  refine ⟨p.1.vec.c0, a, by ext <;> first | rfl | exact hv1 | exact hv2, ?_⟩
  ext x
  · change (p.1.lin x).c0 = (linearEquivOfParams a a (-(2 : k) * p.1.vec.c0) x).c0
    rw [hlin, hc, hb, linearEquivOfParams_apply]
  · change (p.1.lin x).c1 = (linearEquivOfParams a a (-(2 : k) * p.1.vec.c0) x).c1
    rw [hlin, hc, hb, linearEquivOfParams_apply]
  · change (p.1.lin x).c2 = (linearEquivOfParams a a (-(2 : k) * p.1.vec.c0) x).c2
    rw [hlin, hc, hb, linearEquivOfParams_apply]

/-- Group isomorphism between `BaricAut (SemidirectBernstein.weightProj omega3)` and
`ExDimThreeAut3 k` over a field of characteristic not `2`. -/
def baricAutOmega3Equiv [NeZero (2 : k)] :
    BaricAut (SemidirectBernstein.weightProj (omega3 (k := k))) ≃* ExDimThreeAut3 k :=
  let subEquiv : ExDimThreeAut3 k ≃* bernsteinAutSubgroup (omega3 (k := k)) :=
    { toFun := fun x =>
        ⟨AffineSemidirect.mk ⟨x.v, 0, 0⟩ (linearEquivOfParams x.a x.a (-(2 : k) * x.v)), by
          rw [mem_bernsteinAutSubgroup, AffineSemidirect.vec_mk, AffineSemidirect.lin_mk]
          refine ⟨linearEquivOfParams_map_mul x.a x.a (-(2 : k) * x.v),
            by ext <;> simp, fun u => ?_⟩
          ext
          · simp [linearEquivOfParams_apply]; ring
          · simp [linearEquivOfParams_apply]
          · simp [linearEquivOfParams_apply]⟩
      invFun := fun p =>
        have ha : (p.1.lin ExDimThreeAlg.e1).c0 ≠ 0 := by
          obtain ⟨v, a, _, hlin⟩ := bernsteinAutSubgroup_omega3_decomp p
          rw [hlin, linearEquivOfParams_apply]; simp [a.ne_zero]
        ⟨p.1.vec.c0, Units.mk0 (p.1.lin ExDimThreeAlg.e1).c0 ha⟩
      left_inv := fun x => by
        apply ExDimThreeAut3.ext
        · simp [AffineSemidirect.vec_mk]
        · apply Units.ext; simp [AffineSemidirect.lin_mk, linearEquivOfParams_apply]
      right_inv := fun p => by
        obtain ⟨v, a, hvec, hlin⟩ := bernsteinAutSubgroup_omega3_decomp p
        apply Subtype.ext
        apply AffineSemidirect.ext
        · dsimp only
          rw [AffineSemidirect.vec_mk, hvec]
        · dsimp only
          rw [AffineSemidirect.lin_mk]
          have ha_eq : Units.mk0 (p.1.lin ExDimThreeAlg.e1).c0
              (by obtain ⟨v', a', _, hlin'⟩ := bernsteinAutSubgroup_omega3_decomp p
                  rw [hlin', linearEquivOfParams_apply]; simp [a'.ne_zero]) = a := by
            apply Units.ext; rw [Units.val_mk0, hlin, linearEquivOfParams_apply]; simp
          rw [ha_eq, hvec, hlin]
      map_mul' := fun x y => by
        apply Subtype.ext
        apply AffineSemidirect.ext
        · dsimp only
          rw [AffineSemidirect.vec_mk, Subgroup.coe_mul, AffineSemidirect.vec_mul]
          simp only [AffineSemidirect.vec_mk, AffineSemidirect.lin_mk, linearEquivOfParams_apply]
          ext <;> simp [mul_comm]
        · dsimp only
          rw [AffineSemidirect.lin_mk, Subgroup.coe_mul, AffineSemidirect.lin_mul]
          simp only [AffineSemidirect.lin_mk]
          ext u
          · change (linearEquivOfParams (x.a * y.a) (x.a * y.a)
                (-(2 : k) * (x.v + y.v * (x.a : k))) u).c0 =
              (linearEquivOfParams x.a x.a (-(2 : k) * x.v)
                (linearEquivOfParams y.a y.a (-(2 : k) * y.v) u)).c0
            simp [linearEquivOfParams_apply, mul_assoc]
          · change (linearEquivOfParams (x.a * y.a) (x.a * y.a)
                (-(2 : k) * (x.v + y.v * (x.a : k))) u).c1 =
              (linearEquivOfParams x.a x.a (-(2 : k) * x.v)
                (linearEquivOfParams y.a y.a (-(2 : k) * y.v) u)).c1
            simp [linearEquivOfParams_apply]
          · change (linearEquivOfParams (x.a * y.a) (x.a * y.a)
                (-(2 : k) * (x.v + y.v * (x.a : k))) u).c2 =
              (linearEquivOfParams x.a x.a (-(2 : k) * x.v)
                (linearEquivOfParams y.a y.a (-(2 : k) * y.v) u)).c2
            simp [linearEquivOfParams_apply]; ring }
  (bernsteinAutEquiv (omega3 (k := k))).symm.trans subEquiv.symm

end ThreeBernsteinAutGroups

end Papers.arxiv_2203_13627
