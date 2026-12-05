module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Bartoli, Giovanni Zini, Ferdinando
   Zullo, "Non-minimum tensor rank Gabidulin codes", arXiv:2201.08242,
   https://arxiv.org/abs/2201.08242, DOI: https://doi.org/10.1016/j.laa.2022.06.012. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_08242.TablePolyVec
public import Mathlib.FieldTheory.Finite.Basic

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Explicit Finite Fields for Table 1 Certificates

This module defines the irreducible defining polynomials and explicit `AdjoinRoot` models for
$\mathbb{F}_4$, $\mathbb{F}_{2^3}$, $\mathbb{F}_{2^4}$, $\mathbb{F}_{3^4}$, $\mathbb{F}_{5^4}$,
and $\mathbb{F}_{4^4} \cong \mathbb{F}_{2^8}$, together with their `Fintype`, `Module.Finite`,
and `Algebra F4 E4_4` instances, dimension and cardinality formulas, generator bases, power
reductions, and multiplicative-order certificates, all proved under standard Lean axioms.

## Main declarations

* Irreducible defining polynomials: `polyF2_2`, `polyF2_3`, `polyF2_4`, `polyF3_4`, `polyF5_4`,
  `polyF2_8`.
* Field abbreviations: `F4`, `E2_3`, `E2_4`, `E3_4`, `E5_4`, `E4_4`, and tower `algebraF4E4`.
* Primitive generators and spans: `omegaF4`, `xi2_3`, `xi2_4`, `xi3_4`, `xi5_4`, `xi4_4`,
  `span_pow_xi2_3` through `span_pow_xi4_4`.
* Computable reduction vectors and power/order certificates: `m2_3` through `m2_8`,
  `root_pow_m2_3` through `root_pow_m2_8`, `finiteField_pow_card_sub_one_xi2_3` through
  `finiteField_pow_card_sub_one_xi4_4`, and `orderOf_xi2_3` through `orderOf_xi4_4`.

## Source correspondence

* `arXiv:2201.08242` (`main.tex`, Section 5 ,
  Table 1 , `main.tex:490–526`): field models and minimal polynomials in column
  $\mathrm{MinPol}(\xi)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_08242

open Polynomial

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-! ### 1. Defining Polynomials and Irreducibility Proofs -/

section Irreducibles

private def evalPoly2_8 (mList : List ℕ) : List ℕ :=
  let d := mList.length
  let x := nvecShiftX 2 mList (nvecOne d)
  let p2 := nvecMul 2 mList x x
  let p3 := nvecMul 2 mList p2 x
  let p4 := nvecMul 2 mList p2 p2
  let p8 := nvecMul 2 mList p4 p4
  nvecAdd 2 p8 (nvecAdd 2 p4 (nvecAdd 2 p3 (nvecAdd 2 p2 (nvecOne d))))

private lemma evalPoly2_8_check :
    (∀ a : Fin 2, evalPoly2_8 [a.val] ≠ nvecZero 1) ∧
    (∀ a b : Fin 2, evalPoly2_8 [a.val, b.val] ≠ nvecZero 2) ∧
    (∀ a b c : Fin 2, evalPoly2_8 [a.val, b.val, c.val] ≠ nvecZero 3) ∧
    (∀ a b c d : Fin 2, evalPoly2_8 [a.val, b.val, c.val, d.val] ≠ nvecZero 4) := by
  decide

private lemma mem_nvecAdd_lt {p : ℕ} (hp : 0 < p) :
    ∀ (u v : List ℕ) {x : ℕ}, x ∈ nvecAdd p u v → x < p
  | [], _, _, hx => by simp [nvecAdd] at hx
  | _ :: _, [], _, hx => by simp [nvecAdd] at hx
  | _ :: as, _ :: bs, x, hx => by
    rw [nvecAdd, List.zipWith_cons_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.mod_lt _ hp
    · exact mem_nvecAdd_lt hp as bs hx

private lemma evalPoly2_8_spec {q : (ZMod 2)[X]} (hq : q.Monic) (hd : 0 < q.natDegree) :
    let mList := List.ofFn fun i : Fin q.natDegree ↦ (-q.coeff i.val).val
    listToRoot q (evalPoly2_8 mList) =
      AdjoinRoot.root q ^ 8 + AdjoinRoot.root q ^ 4 + AdjoinRoot.root q ^ 3 +
        AdjoinRoot.root q ^ 2 + 1 := by
  intro mList
  have hm : mList.length = q.natDegree := by simp [mList]
  have hroot : AdjoinRoot.root q ^ q.natDegree = listToRoot q mList :=
    root_pow_natDegree_eq_listToRoot hq rfl
  let x := nvecShiftX 2 mList (nvecOne mList.length)
  let p2 := nvecMul 2 mList x x
  let p3 := nvecMul 2 mList p2 x
  let p4 := nvecMul 2 mList p2 p2
  let p8 := nvecMul 2 mList p4 p4
  have hmpos : 0 < mList.length := hm ▸ hd
  have h1len : (nvecOne mList.length).length = q.natDegree := by
    rw [nvecOne_length hmpos, hm]
  have hxLen : x.length = q.natDegree :=
    (nvecShiftX_length (p := 2) (by rw [nvecOne_length hmpos])).trans hm
  have hx : listToRoot q x = AdjoinRoot.root q := by
    rw [listToRoot_shiftX hd hm h1len hroot, listToRoot_one q hmpos, mul_one]
  have hp2Len : p2.length = q.natDegree := nvecMul_length 2 hm hxLen
  have hp2 : listToRoot q p2 = AdjoinRoot.root q ^ 2 := by
    rw [listToRoot_mul hd hm hxLen hroot, hx, sq]
  have hp3Len : p3.length = q.natDegree := nvecMul_length 2 hm hxLen
  have hp3 : listToRoot q p3 = AdjoinRoot.root q ^ 3 := by
    rw [listToRoot_mul hd hm hxLen hroot, hp2, hx]; ring
  have hp4Len : p4.length = q.natDegree := nvecMul_length 2 hm hp2Len
  have hp4 : listToRoot q p4 = AdjoinRoot.root q ^ 4 := by
    rw [listToRoot_mul hd hm hp2Len hroot, hp2]; ring
  have hp8Len : p8.length = q.natDegree := nvecMul_length 2 hm hp4Len
  have hp8 : listToRoot q p8 = AdjoinRoot.root q ^ 8 := by
    rw [listToRoot_mul hd hm hp4Len hroot, hp4]; ring
  dsimp only [evalPoly2_8]
  rw [listToRoot_add q (hp8Len.trans (by
    rw [nvecAdd_length (hp4Len.trans (by
      rw [nvecAdd_length (hp3Len.trans (by
        rw [nvecAdd_length (hp2Len.trans h1len.symm), hp2Len])), hp3Len])), hp4Len]))]
  rw [listToRoot_add q (hp4Len.trans (by
    rw [nvecAdd_length (hp3Len.trans (by
      rw [nvecAdd_length (hp2Len.trans h1len.symm), hp2Len])), hp3Len]))]
  rw [listToRoot_add q (hp3Len.trans (by
    rw [nvecAdd_length (hp2Len.trans h1len.symm), hp2Len]))]
  rw [listToRoot_add q (hp2Len.trans h1len.symm)]
  rw [hp8, hp4, hp3, hp2, listToRoot_one q hmpos]
  ring

private lemma evalPoly2_8_lt {mList : List ℕ} (hm : 0 < mList.length) :
    (evalPoly2_8 mList).length = mList.length ∧ ∀ x ∈ evalPoly2_8 mList, x < 2 := by
  let d := mList.length
  let x := nvecShiftX 2 mList (nvecOne d)
  let p2 := nvecMul 2 mList x x
  let p3 := nvecMul 2 mList p2 x
  let p4 := nvecMul 2 mList p2 p2
  let p8 := nvecMul 2 mList p4 p4
  have h1len : (nvecOne d).length = d := nvecOne_length hm
  have hxLen : x.length = d := nvecShiftX_length (p := 2) h1len
  have hp2Len : p2.length = d := nvecMul_length 2 rfl hxLen
  have hp3Len : p3.length = d := nvecMul_length 2 rfl hxLen
  have hp4Len : p4.length = d := nvecMul_length 2 rfl hp2Len
  have hp8Len : p8.length = d := nvecMul_length 2 rfl hp4Len
  refine ⟨?_, ?_⟩
  · dsimp only [evalPoly2_8]
    rw [nvecAdd_length (hp8Len.trans (by
      rw [nvecAdd_length (hp4Len.trans (by
        rw [nvecAdd_length (hp3Len.trans (by
          rw [nvecAdd_length (hp2Len.trans h1len.symm), hp2Len])), hp3Len])), hp4Len])), hp8Len]
  · intro y hy
    dsimp only [evalPoly2_8] at hy
    exact mem_nvecAdd_lt (by omega) _ _ hy

/-- The irreducible polynomial $X^2 + X + 1 \in \mathbb{F}_2[X]$ defining $\mathbb{F}_4$. -/
noncomputable def polyF2_2 : (ZMod 2)[X] := X ^ 2 + X + 1

/-- The irreducible polynomial $X^3 + X + 1 \in \mathbb{F}_2[X]$ defining $\mathbb{F}_{2^3}$. -/
noncomputable def polyF2_3 : (ZMod 2)[X] := X ^ 3 + X + 1

/-- The irreducible polynomial $X^4 + X + 1 \in \mathbb{F}_2[X]$ defining $\mathbb{F}_{2^4}$. -/
noncomputable def polyF2_4 : (ZMod 2)[X] := X ^ 4 + X + 1

/-- The irreducible polynomial $X^4 - X^3 - 1 \in \mathbb{F}_3[X]$ defining $\mathbb{F}_{3^4}$. -/
noncomputable def polyF3_4 : (ZMod 3)[X] := X ^ 4 - X ^ 3 - 1

/-- The irreducible polynomial $X^4 + 4X^2 + 4X + 2 \in \mathbb{F}_5[X]$ defining
$\mathbb{F}_{5^4}$. -/
noncomputable def polyF5_4 : (ZMod 5)[X] := X ^ 4 + 4 * X ^ 2 + 4 * X + 2

/-- The irreducible polynomial $X^8 + X^4 + X^3 + X^2 + 1 \in \mathbb{F}_2[X]$ defining
$\mathbb{F}_{4^4} \cong \mathbb{F}_{2^8}$. -/
noncomputable def polyF2_8 : (ZMod 2)[X] := X ^ 8 + X ^ 4 + X ^ 3 + X ^ 2 + 1

/-- Monicity of `polyF2_2`. -/
theorem polyF2_2_monic : polyF2_2.Monic := by
  have h : (X + 1 : (ZMod 2)[X]).natDegree < 2 := by compute_degree!
  rw [show polyF2_2 = X ^ 2 + (X + 1) from by rw [polyF2_2]; ring]
  exact adjoinRoot_monic_of_lt h

/-- Monicity of `polyF2_3`. -/
theorem polyF2_3_monic : polyF2_3.Monic := by
  have h : (X + 1 : (ZMod 2)[X]).natDegree < 3 := by compute_degree!
  rw [show polyF2_3 = X ^ 3 + (X + 1) from by rw [polyF2_3]; ring]
  exact adjoinRoot_monic_of_lt h

/-- Monicity of `polyF2_4`. -/
theorem polyF2_4_monic : polyF2_4.Monic := by
  have h : (X + 1 : (ZMod 2)[X]).natDegree < 4 := by compute_degree!
  rw [show polyF2_4 = X ^ 4 + (X + 1) from by rw [polyF2_4]; ring]
  exact adjoinRoot_monic_of_lt h

/-- Monicity of `polyF3_4`. -/
theorem polyF3_4_monic : polyF3_4.Monic := by
  have h : (-X ^ 3 - 1 : (ZMod 3)[X]).natDegree < 4 := by compute_degree!
  rw [show polyF3_4 = X ^ 4 + (-X ^ 3 - 1) from by rw [polyF3_4]; ring]
  exact adjoinRoot_monic_of_lt h

/-- Monicity of `polyF5_4`. -/
theorem polyF5_4_monic : polyF5_4.Monic := by
  have h : (4 * X ^ 2 + 4 * X + 2 : (ZMod 5)[X]).natDegree < 4 := by compute_degree!
  rw [show polyF5_4 = X ^ 4 + (4 * X ^ 2 + 4 * X + 2) from by rw [polyF5_4]; ring]
  exact adjoinRoot_monic_of_lt h

/-- Monicity of `polyF2_8`. -/
theorem polyF2_8_monic : polyF2_8.Monic := by
  have h : (X ^ 4 + X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]).natDegree < 8 := by compute_degree!
  rw [show polyF2_8 = X ^ 8 + (X ^ 4 + X ^ 3 + X ^ 2 + 1) from by rw [polyF2_8]; ring]
  exact adjoinRoot_monic_of_lt h

/-- Degree of `polyF2_2`. -/
theorem polyF2_2_natDegree : polyF2_2.natDegree = 2 := by rw [polyF2_2]; compute_degree!
/-- Degree of `polyF2_3`. -/
theorem polyF2_3_natDegree : polyF2_3.natDegree = 3 := by rw [polyF2_3]; compute_degree!
/-- Degree of `polyF2_4`. -/
theorem polyF2_4_natDegree : polyF2_4.natDegree = 4 := by rw [polyF2_4]; compute_degree!
/-- Degree of `polyF3_4`. -/
theorem polyF3_4_natDegree : polyF3_4.natDegree = 4 := by rw [polyF3_4]; compute_degree!
/-- Degree of `polyF5_4`. -/
theorem polyF5_4_natDegree : polyF5_4.natDegree = 4 := by rw [polyF5_4]; compute_degree!
/-- Degree of `polyF2_8`. -/
theorem polyF2_8_natDegree : polyF2_8.natDegree = 8 := by rw [polyF2_8]; compute_degree!

private lemma irreducible_polyF2_2 : Irreducible polyF2_2 := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · simp [polyF2_2_natDegree]
  · intro x hx
    rw [IsRoot, polyF2_2] at hx
    simp only [eval_add, eval_pow, eval_X, eval_one] at hx
    revert x hx; decide

private lemma irreducible_polyF2_3 : Irreducible polyF2_3 := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · simp [polyF2_3_natDegree]
  · intro x hx
    rw [IsRoot, polyF2_3] at hx
    simp only [eval_add, eval_pow, eval_X, eval_one] at hx
    revert x hx; decide

private lemma irreducible_polyF2_4 : Irreducible polyF2_4 := by
  have h : polyF2_4 = X ^ 4 + C (0 : ZMod 2) * X ^ 3 + C 0 * X ^ 2 + C 1 * X + C 1 := by
    rw [polyF2_4]; simp
  rw [h]
  exact irreducible_deg_four_of_check 0 0 1 1 (by decide) (by decide)

private lemma irreducible_polyF3_4 : Irreducible polyF3_4 := by
  have h : polyF3_4 = X ^ 4 + C (2 : ZMod 3) * X ^ 3 + C 0 * X ^ 2 + C 0 * X + C 2 := by
    rw [polyF3_4]
    simp only [map_zero, zero_mul, add_zero]
    rw [show (2 : ZMod 3) = -1 from by decide, map_neg, map_one]
    ring
  rw [h]
  exact irreducible_deg_four_of_check 2 0 0 2 (by decide) (by decide)

private lemma irreducible_polyF5_4 : Irreducible polyF5_4 := by
  have h : polyF5_4 = X ^ 4 + C (0 : ZMod 5) * X ^ 3 + C 4 * X ^ 2 + C 4 * X + C 2 := by
    rw [polyF5_4]
    simp only [map_zero, zero_mul, add_zero, map_ofNat]
  rw [h]
  exact irreducible_deg_four_of_check 0 4 4 2 (by decide) (by decide)

private lemma irreducible_polyF2_8 : Irreducible polyF2_8 := by
  have hne1 : polyF2_8 ≠ 1 := fun hc ↦ by have hdeg := polyF2_8_natDegree; simp [hc] at hdeg
  rw [polyF2_8_monic.irreducible_iff_lt_natDegree_lt hne1]
  intro q hq hqdeg hdvd
  rw [polyF2_8_natDegree, show (8 / 2 : ℕ) = 4 by decide, Finset.mem_Ioc] at hqdeg
  have hq0 : 0 < q.natDegree := hqdeg.1
  have hm0 : AdjoinRoot.mk q polyF2_8 = 0 := AdjoinRoot.mk_eq_zero.mpr hdvd
  have hroot0 : AdjoinRoot.root q ^ 8 + AdjoinRoot.root q ^ 4 + AdjoinRoot.root q ^ 3 +
      AdjoinRoot.root q ^ 2 + 1 = 0 := by
    simpa [polyF2_8, AdjoinRoot.mk_X] using hm0
  let mList := List.ofFn fun i : Fin q.natDegree ↦ (-q.coeff i.val).val
  have hmLen : mList.length = q.natDegree := by simp [mList]
  have hspec := evalPoly2_8_spec hq hq0
  dsimp only at hspec
  rw [hroot0] at hspec
  obtain ⟨heLen, heLt⟩ := evalPoly2_8_lt (hmLen ▸ hq0)
  have hzero := listToRoot_eq_zero_imp hq rfl (heLen.trans hmLen) heLt hspec
  have h14 : q.natDegree = 1 ∨ q.natDegree = 2 ∨ q.natDegree = 3 ∨ q.natDegree = 4 := by omega
  rcases h14 with hd | hd | hd | hd
  · let a0 : Fin 2 := ⟨(-q.coeff 0).val, ZMod.val_lt _⟩
    have hm1 : mList = [a0.val] := by simp [mList, hd, List.ofFn_succ, List.ofFn_zero, a0]
    rw [hm1] at hzero; exact evalPoly2_8_check.1 a0 (by simpa [hd] using hzero)
  · let a0 : Fin 2 := ⟨(-q.coeff 0).val, ZMod.val_lt _⟩
    let a1 : Fin 2 := ⟨(-q.coeff 1).val, ZMod.val_lt _⟩
    have hm2 : mList = [a0.val, a1.val] := by
      simp [mList, hd, List.ofFn_succ, List.ofFn_zero, a0, a1]
    rw [hm2] at hzero; exact evalPoly2_8_check.2.1 a0 a1 (by simpa [hd] using hzero)
  · let a0 : Fin 2 := ⟨(-q.coeff 0).val, ZMod.val_lt _⟩
    let a1 : Fin 2 := ⟨(-q.coeff 1).val, ZMod.val_lt _⟩
    let a2 : Fin 2 := ⟨(-q.coeff 2).val, ZMod.val_lt _⟩
    have hm3 : mList = [a0.val, a1.val, a2.val] := by
      simp [mList, hd, List.ofFn_succ, List.ofFn_zero, a0, a1, a2]
    rw [hm3] at hzero; exact evalPoly2_8_check.2.2.1 a0 a1 a2 (by simpa [hd] using hzero)
  · let a0 : Fin 2 := ⟨(-q.coeff 0).val, ZMod.val_lt _⟩
    let a1 : Fin 2 := ⟨(-q.coeff 1).val, ZMod.val_lt _⟩
    let a2 : Fin 2 := ⟨(-q.coeff 2).val, ZMod.val_lt _⟩
    let a3 : Fin 2 := ⟨(-q.coeff 3).val, ZMod.val_lt _⟩
    have hm4 : mList = [a0.val, a1.val, a2.val, a3.val] := by
      simp [mList, hd, List.ofFn_succ, List.ofFn_zero, a0, a1, a2, a3]
    rw [hm4] at hzero; exact evalPoly2_8_check.2.2.2 a0 a1 a2 a3 (by simpa [hd] using hzero)

instance instFactIrreduciblePolyF2_2 : Fact (Irreducible polyF2_2) := ⟨irreducible_polyF2_2⟩
instance instFactIrreduciblePolyF2_3 : Fact (Irreducible polyF2_3) := ⟨irreducible_polyF2_3⟩
instance instFactIrreduciblePolyF2_4 : Fact (Irreducible polyF2_4) := ⟨irreducible_polyF2_4⟩
instance instFactIrreduciblePolyF3_4 : Fact (Irreducible polyF3_4) := ⟨irreducible_polyF3_4⟩
instance instFactIrreduciblePolyF5_4 : Fact (Irreducible polyF5_4) := ⟨irreducible_polyF5_4⟩
instance instFactIrreduciblePolyF2_8 : Fact (Irreducible polyF2_8) := ⟨irreducible_polyF2_8⟩

end Irreducibles

/-! ### 2. Explicit Field Models, Dimensions, and Extensions -/

section FieldModels

/-- Explicit model of $\mathbb{F}_4$ as `AdjoinRoot polyF2_2`. -/
abbrev F4 : Type := AdjoinRoot polyF2_2
/-- Explicit model of $\mathbb{F}_{2^3}$ as `AdjoinRoot polyF2_3`. -/
abbrev E2_3 : Type := AdjoinRoot polyF2_3
/-- Explicit model of $\mathbb{F}_{2^4}$ as `AdjoinRoot polyF2_4`. -/
abbrev E2_4 : Type := AdjoinRoot polyF2_4
/-- Explicit model of $\mathbb{F}_{3^4}$ as `AdjoinRoot polyF3_4`. -/
abbrev E3_4 : Type := AdjoinRoot polyF3_4
/-- Explicit model of $\mathbb{F}_{5^4}$ as `AdjoinRoot polyF5_4`. -/
abbrev E5_4 : Type := AdjoinRoot polyF5_4
/-- Explicit model of $\mathbb{F}_{4^4} \cong \mathbb{F}_{2^8}$ as `AdjoinRoot polyF2_8`. -/
abbrev E4_4 : Type := AdjoinRoot polyF2_8

noncomputable instance instFiniteDimensionalF4 : Module.Finite (ZMod 2) F4 :=
  polyF2_2_monic.finite_adjoinRoot
noncomputable instance instFintypeF4 : Fintype F4 :=
  let _ : Finite F4 := Module.finite_of_finite (ZMod 2)
  Fintype.ofFinite F4
noncomputable instance instDecidableEqF4 : DecidableEq F4 := Classical.decEq F4

noncomputable instance instFiniteDimensionalE2_3 : Module.Finite (ZMod 2) E2_3 :=
  polyF2_3_monic.finite_adjoinRoot
noncomputable instance instFintypeE2_3 : Fintype E2_3 :=
  let _ : Finite E2_3 := Module.finite_of_finite (ZMod 2)
  Fintype.ofFinite E2_3

noncomputable instance instFiniteDimensionalE2_4 : Module.Finite (ZMod 2) E2_4 :=
  polyF2_4_monic.finite_adjoinRoot
noncomputable instance instFintypeE2_4 : Fintype E2_4 :=
  let _ : Finite E2_4 := Module.finite_of_finite (ZMod 2)
  Fintype.ofFinite E2_4

noncomputable instance instFiniteDimensionalE3_4 : Module.Finite (ZMod 3) E3_4 :=
  polyF3_4_monic.finite_adjoinRoot
noncomputable instance instFintypeE3_4 : Fintype E3_4 :=
  let _ : Finite E3_4 := Module.finite_of_finite (ZMod 3)
  Fintype.ofFinite E3_4

noncomputable instance instFiniteDimensionalE5_4 : Module.Finite (ZMod 5) E5_4 :=
  polyF5_4_monic.finite_adjoinRoot
noncomputable instance instFintypeE5_4 : Fintype E5_4 :=
  let _ : Finite E5_4 := Module.finite_of_finite (ZMod 5)
  Fintype.ofFinite E5_4

noncomputable instance instFiniteDimensionalZMod2E4_4 : Module.Finite (ZMod 2) E4_4 :=
  polyF2_8_monic.finite_adjoinRoot
noncomputable instance instFintypeE4_4 : Fintype E4_4 :=
  let _ : Finite E4_4 := Module.finite_of_finite (ZMod 2)
  Fintype.ofFinite E4_4

/-- Distinguished root $\omega$ of $X^2 + X + 1$ in `F4`. -/
noncomputable def omegaF4 : F4 := AdjoinRoot.root polyF2_2
/-- Distinguished primitive element $\xi$ of `E2_3` over $\mathbb{F}_2$. -/
noncomputable def xi2_3 : E2_3 := AdjoinRoot.root polyF2_3
/-- Distinguished primitive element $\xi$ of `E2_4` over $\mathbb{F}_2$. -/
noncomputable def xi2_4 : E2_4 := AdjoinRoot.root polyF2_4
/-- Distinguished primitive element $\xi$ of `E3_4` over $\mathbb{F}_3$. -/
noncomputable def xi3_4 : E3_4 := AdjoinRoot.root polyF3_4
/-- Distinguished primitive element $\xi$ of `E5_4` over $\mathbb{F}_5$. -/
noncomputable def xi5_4 : E5_4 := AdjoinRoot.root polyF5_4
/-- Distinguished primitive element $\xi$ of `E4_4` over $\mathbb{F}_4$. -/
noncomputable def xi4_4 : E4_4 := AdjoinRoot.root polyF2_8

/-- Unfolding equality for `omegaF4`. -/
theorem omegaF4_def : omegaF4 = AdjoinRoot.root polyF2_2 := by rw [omegaF4]
/-- Unfolding equality for `xi2_3`. -/
theorem xi2_3_def : xi2_3 = AdjoinRoot.root polyF2_3 := by rw [xi2_3]
/-- Unfolding equality for `xi2_4`. -/
theorem xi2_4_def : xi2_4 = AdjoinRoot.root polyF2_4 := by rw [xi2_4]
/-- Unfolding equality for `xi3_4`. -/
theorem xi3_4_def : xi3_4 = AdjoinRoot.root polyF3_4 := by rw [xi3_4]
/-- Unfolding equality for `xi5_4`. -/
theorem xi5_4_def : xi5_4 = AdjoinRoot.root polyF5_4 := by rw [xi5_4]
/-- Unfolding equality for `xi4_4`. -/
theorem xi4_4_def : xi4_4 = AdjoinRoot.root polyF2_8 := by rw [xi4_4]

/-- The defining quadratic relation $\omega^2 + \omega + 1 = 0$ in `F4`. -/
theorem omegaF4_sq_add_add_one : omegaF4 ^ 2 + omegaF4 + 1 = 0 := by
  have h0 : (X ^ 2 + X + 1 : (ZMod 2)[X]).eval₂ (AdjoinRoot.of polyF2_2)
      (AdjoinRoot.root polyF2_2) = 0 := by
    rw [← polyF2_2]; exact AdjoinRoot.eval₂_root polyF2_2
  rw [omegaF4_def]
  simpa only [eval₂_add, eval₂_pow, eval₂_X, eval₂_one] using h0

/-- Degree of `F4` over `ZMod 2` equals `2`. -/
theorem finrank_F4 : Module.finrank (ZMod 2) F4 = 2 := by
  rw [finrank_adjoinRoot_eq_natDegree polyF2_2_monic, polyF2_2_natDegree]
/-- Cardinality of `F4` equals `4`. -/
theorem card_F4 : Fintype.card F4 = 4 := by
  rw [Module.card_eq_pow_finrank (K := ZMod 2), finrank_F4, ZMod.card]; norm_num
/-- Degree of `E2_3` over `ZMod 2` equals `3`. -/
theorem finrank_E2_3 : Module.finrank (ZMod 2) E2_3 = 3 := by
  rw [finrank_adjoinRoot_eq_natDegree polyF2_3_monic, polyF2_3_natDegree]
/-- Cardinality of `E2_3` equals `8`. -/
theorem card_E2_3 : Fintype.card E2_3 = 8 := by
  rw [Module.card_eq_pow_finrank (K := ZMod 2), finrank_E2_3, ZMod.card]; norm_num
/-- Degree of `E2_4` over `ZMod 2` equals `4`. -/
theorem finrank_E2_4 : Module.finrank (ZMod 2) E2_4 = 4 := by
  rw [finrank_adjoinRoot_eq_natDegree polyF2_4_monic, polyF2_4_natDegree]
/-- Cardinality of `E2_4` equals `16`. -/
theorem card_E2_4 : Fintype.card E2_4 = 16 := by
  rw [Module.card_eq_pow_finrank (K := ZMod 2), finrank_E2_4, ZMod.card]; norm_num
/-- Degree of `E3_4` over `ZMod 3` equals `4`. -/
theorem finrank_E3_4 : Module.finrank (ZMod 3) E3_4 = 4 := by
  rw [finrank_adjoinRoot_eq_natDegree polyF3_4_monic, polyF3_4_natDegree]
/-- Cardinality of `E3_4` equals `81`. -/
theorem card_E3_4 : Fintype.card E3_4 = 81 := by
  rw [Module.card_eq_pow_finrank (K := ZMod 3), finrank_E3_4, ZMod.card]; norm_num
/-- Degree of `E5_4` over `ZMod 5` equals `4`. -/
theorem finrank_E5_4 : Module.finrank (ZMod 5) E5_4 = 4 := by
  rw [finrank_adjoinRoot_eq_natDegree polyF5_4_monic, polyF5_4_natDegree]
/-- Cardinality of `E5_4` equals `625`. -/
theorem card_E5_4 : Fintype.card E5_4 = 625 := by
  rw [Module.card_eq_pow_finrank (K := ZMod 5), finrank_E5_4, ZMod.card]; norm_num
/-- Degree of `E4_4` over `ZMod 2` equals `8`. -/
theorem finrank_ZMod2_E4_4 : Module.finrank (ZMod 2) E4_4 = 8 := by
  rw [finrank_adjoinRoot_eq_natDegree polyF2_8_monic, polyF2_8_natDegree]
/-- Cardinality of `E4_4` equals `256`. -/
theorem card_E4_4 : Fintype.card E4_4 = 256 := by
  rw [Module.card_eq_pow_finrank (K := ZMod 2), finrank_ZMod2_E4_4, ZMod.card]; norm_num

/-- Reduction vector of `X^3` modulo `polyF2_3` over `ZMod 2`. -/
@[expose] def m2_3 : List ℕ := [1, 1, 0]
/-- Reduction vector of `X^4` modulo `polyF2_4` over `ZMod 2`. -/
@[expose] def m2_4 : List ℕ := [1, 1, 0, 0]
/-- Reduction vector of `X^4` modulo `polyF3_4` over `ZMod 3`. -/
@[expose] def m3_4 : List ℕ := [1, 0, 0, 1]
/-- Reduction vector of `X^4` modulo `polyF5_4` over `ZMod 5`. -/
@[expose] def m5_4 : List ℕ := [3, 1, 1, 0]
/-- Reduction vector of `X^8` modulo `polyF2_8` over `ZMod 2`. -/
@[expose] def m2_8 : List ℕ := [1, 0, 1, 1, 1, 0, 0, 0]

/-- Power-reduction identity in `E2_3`. -/
theorem root_pow_m2_3 : AdjoinRoot.root polyF2_3 ^ 3 = listToRoot polyF2_3 m2_3 := by
  have h0 : (X ^ 3 + X + 1 : (ZMod 2)[X]).eval₂ (AdjoinRoot.of polyF2_3)
      (AdjoinRoot.root polyF2_3) = 0 := by
    rw [← polyF2_3]; exact AdjoinRoot.eval₂_root polyF2_3
  simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_one] at h0
  have h2 : (2 : E2_3) = 0 := by
    rw [← map_ofNat (AdjoinRoot.of polyF2_3) 2, (by decide : (2 : ZMod 2) = 0), map_zero]
  have heq : AdjoinRoot.root polyF2_3 ^ 3 = AdjoinRoot.root polyF2_3 + 1 := by
    linear_combination h0 - (AdjoinRoot.root polyF2_3 + 1) * h2
  rw [heq]; simp [m2_3]; ring

/-- Power-reduction identity in `E2_4`. -/
theorem root_pow_m2_4 : AdjoinRoot.root polyF2_4 ^ 4 = listToRoot polyF2_4 m2_4 := by
  have h0 : (X ^ 4 + X + 1 : (ZMod 2)[X]).eval₂ (AdjoinRoot.of polyF2_4)
      (AdjoinRoot.root polyF2_4) = 0 := by
    rw [← polyF2_4]; exact AdjoinRoot.eval₂_root polyF2_4
  simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_one] at h0
  have h2 : (2 : E2_4) = 0 := by
    rw [← map_ofNat (AdjoinRoot.of polyF2_4) 2, (by decide : (2 : ZMod 2) = 0), map_zero]
  have heq : AdjoinRoot.root polyF2_4 ^ 4 = AdjoinRoot.root polyF2_4 + 1 := by
    linear_combination h0 - (AdjoinRoot.root polyF2_4 + 1) * h2
  rw [heq]; simp [m2_4]; ring

/-- Power-reduction identity in `E3_4`. -/
theorem root_pow_m3_4 : AdjoinRoot.root polyF3_4 ^ 4 = listToRoot polyF3_4 m3_4 := by
  have h0 : (X ^ 4 - X ^ 3 - 1 : (ZMod 3)[X]).eval₂ (AdjoinRoot.of polyF3_4)
      (AdjoinRoot.root polyF3_4) = 0 := by
    rw [← polyF3_4]; exact AdjoinRoot.eval₂_root polyF3_4
  simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_one] at h0
  have heq : AdjoinRoot.root polyF3_4 ^ 4 = AdjoinRoot.root polyF3_4 ^ 3 + 1 := by
    linear_combination h0
  rw [heq]; simp [m3_4]; ring

/-- Power-reduction identity in `E5_4`. -/
theorem root_pow_m5_4 : AdjoinRoot.root polyF5_4 ^ 4 = listToRoot polyF5_4 m5_4 := by
  have h0 : (X ^ 4 + 4 * X ^ 2 + 4 * X + 2 : (ZMod 5)[X]).eval₂ (AdjoinRoot.of polyF5_4)
      (AdjoinRoot.root polyF5_4) = 0 := by
    rw [← polyF5_4]; exact AdjoinRoot.eval₂_root polyF5_4
  simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_ofNat] at h0
  have h5 : (5 : E5_4) = 0 := by
    rw [← map_ofNat (AdjoinRoot.of polyF5_4) 5, (by decide : (5 : ZMod 5) = 0), map_zero]
  have heq : AdjoinRoot.root polyF5_4 ^ 4 =
      3 + AdjoinRoot.root polyF5_4 + AdjoinRoot.root polyF5_4 ^ 2 := by
    linear_combination h0 - (1 + AdjoinRoot.root polyF5_4 + AdjoinRoot.root polyF5_4 ^ 2) * h5
  rw [heq]
  simp only [m5_4, listToRoot_cons, listToRoot_nil, Nat.cast_ofNat, Nat.cast_one, map_one,
    Nat.cast_zero, map_zero, mul_zero, add_zero]
  rw [← map_ofNat (AdjoinRoot.of polyF5_4) 3]
  ring

/-- Power-reduction identity in `E4_4`. -/
theorem root_pow_m2_8 : AdjoinRoot.root polyF2_8 ^ 8 = listToRoot polyF2_8 m2_8 := by
  have h0 : (X ^ 8 + X ^ 4 + X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]).eval₂ (AdjoinRoot.of polyF2_8)
      (AdjoinRoot.root polyF2_8) = 0 := by
    rw [← polyF2_8]; exact AdjoinRoot.eval₂_root polyF2_8
  simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_one] at h0
  have h2 : (2 : E4_4) = 0 := by
    rw [← map_ofNat (AdjoinRoot.of polyF2_8) 2, (by decide : (2 : ZMod 2) = 0), map_zero]
  have heq : AdjoinRoot.root polyF2_8 ^ 8 =
      1 + AdjoinRoot.root polyF2_8 ^ 2 + AdjoinRoot.root polyF2_8 ^ 3 +
        AdjoinRoot.root polyF2_8 ^ 4 := by
    linear_combination h0 -
      (1 + AdjoinRoot.root polyF2_8 ^ 2 + AdjoinRoot.root polyF2_8 ^ 3 +
        AdjoinRoot.root polyF2_8 ^ 4) * h2
  rw [heq]; simp [m2_8]; ring

/-- Embedding identity $(\xi^{85})^2 + \xi^{85} + 1 = 0$ inside `E4_4`. -/
theorem xi4_4_pow_85_root : (xi4_4 ^ 85) ^ 2 + xi4_4 ^ 85 + 1 = 0 := by
  have hcheck :
      let w := nvecPow 2 m2_8 (xList 8) 85
      nvecAdd 2 (nvecMul 2 m2_8 w w) (nvecAdd 2 w (nvecOne 8)) = nvecZero 8 := by decide
  have hm : m2_8.length = 8 := rfl
  have hxLen : (xList 8).length = 8 := rfl
  have hx : listToRoot polyF2_8 (xList 8) = xi4_4 := by rw [listToRoot_xList, xi4_4_def]
  have hw := listToRoot_pow (by omega) hm hxLen root_pow_m2_8 (e := 85) (by omega)
  rw [hx] at hw
  have h0 := congrArg (listToRoot polyF2_8) hcheck
  have hwLen : (nvecPow 2 m2_8 (xList 8) 85).length = 8 := nvecPow_length 2 (by omega) hm hxLen 85
  have hsqLen : (nvecMul 2 m2_8 (nvecPow 2 m2_8 (xList 8) 85)
      (nvecPow 2 m2_8 (xList 8) 85)).length = 8 := nvecMul_length 2 hm hwLen
  have h1Len : (nvecOne 8).length = 8 := rfl
  rw [listToRoot_add polyF2_8 (hsqLen.trans (by rw [nvecAdd_length (hwLen.trans h1Len.symm),
    hwLen])), listToRoot_add polyF2_8 (hwLen.trans h1Len.symm),
    listToRoot_mul (by omega) hm hwLen root_pow_m2_8, hw, listToRoot_one polyF2_8 (by omega),
    listToRoot_zero] at h0
  simpa [sq, add_assoc] using h0

/-- `F4`-algebra structure on `E4_4` sending `omegaF4 ↦ xi4_4 ^ 85`. -/
noncomputable instance algebraF4E4 : Algebra F4 E4_4 :=
  RingHom.toAlgebra (AdjoinRoot.liftAlgHom polyF2_2 (Algebra.ofId (ZMod 2) E4_4) (xi4_4 ^ 85) <| by
    rw [polyF2_2]; simpa using xi4_4_pow_85_root).toRingHom

/-- Compatibility of the scalar tower `ZMod 2 → F4 → E4_4`. -/
instance isScalarTower_ZMod2_F4_E4 : IsScalarTower (ZMod 2) F4 E4_4 :=
  IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap (ZMod 2) E4_4 r =
      (AdjoinRoot.liftAlgHom polyF2_2 (Algebra.ofId (ZMod 2) E4_4) (xi4_4 ^ 85) _)
        (algebraMap (ZMod 2) F4 r)
    exact ((AdjoinRoot.liftAlgHom polyF2_2 (Algebra.ofId (ZMod 2) E4_4) (xi4_4 ^ 85) _).commutes
      r).symm

noncomputable instance instFiniteDimensionalE4_4 : Module.Finite F4 E4_4 :=
  Module.Finite.of_restrictScalars_finite (ZMod 2) F4 E4_4

/-- Evaluation of `algebraMap F4 E4_4 omegaF4` as `xi4_4 ^ 85`. -/
@[simp]
theorem algebraMap_omegaF4 : algebraMap F4 E4_4 omegaF4 = xi4_4 ^ 85 := by
  change (AdjoinRoot.liftAlgHom polyF2_2 (Algebra.ofId (ZMod 2) E4_4) (xi4_4 ^ 85) _)
    omegaF4 = xi4_4 ^ 85
  rw [omegaF4_def]
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

/-- Degree of `E4_4` over `F4` equals `4`. -/
theorem finrank_E4_4 : Module.finrank F4 E4_4 = 4 := by
  have hmul := Module.finrank_mul_finrank (ZMod 2) F4 E4_4
  rw [finrank_F4, finrank_ZMod2_E4_4] at hmul; omega

end FieldModels

/-! ### 3. Non-Vanishing, Spanning Bases, and Multiplicative Orders -/

section GeneratorsAndOrders

private lemma adjoinRoot_root_ne_zero {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    [Fact (Irreducible f)] (h0 : f.coeff 0 ≠ 0) : AdjoinRoot.root f ≠ 0 := by
  intro h
  have hev := AdjoinRoot.eval₂_root f
  rw [h, Polynomial.eval₂_at_zero] at hev
  exact h0 ((AdjoinRoot.of f).injective (by simpa using hev))

/-- Non-vanishing of `xi2_3` in `E2_3`. -/
theorem xi2_3_ne_zero : xi2_3 ≠ 0 := by
  rw [xi2_3_def]; exact adjoinRoot_root_ne_zero (by rw [polyF2_3]; simp)

/-- Non-vanishing of `xi2_4` in `E2_4`. -/
theorem xi2_4_ne_zero : xi2_4 ≠ 0 := by
  rw [xi2_4_def]; exact adjoinRoot_root_ne_zero (by rw [polyF2_4]; simp)

/-- Non-vanishing of `xi3_4` in `E3_4`. -/
theorem xi3_4_ne_zero : xi3_4 ≠ 0 := by
  rw [xi3_4_def]; exact adjoinRoot_root_ne_zero (by rw [polyF3_4]; simp)

/-- Non-vanishing of `xi5_4` in `E5_4`. -/
theorem xi5_4_ne_zero : xi5_4 ≠ 0 := by
  rw [xi5_4_def]
  exact adjoinRoot_root_ne_zero (by
    rw [polyF5_4]
    simp only [coeff_add, coeff_X_pow, OfNat.zero_ne_ofNat, ↓reduceIte, coeff_ofNat_mul,
      mul_zero, add_zero, coeff_X_zero, coeff_ofNat_zero, zero_add, ne_eq]
    decide)

/-- Non-vanishing of `xi4_4` in `E4_4`. -/
theorem xi4_4_ne_zero : xi4_4 ≠ 0 := by
  rw [xi4_4_def]; exact adjoinRoot_root_ne_zero (by rw [polyF2_8]; simp)

/-- The powers $1, \xi, \xi^2$ span `E2_3` over `ZMod 2`. -/
theorem span_pow_xi2_3 :
    Submodule.span (ZMod 2) (Set.range fun l : Fin 3 ↦ xi2_3 ^ l.val) = ⊤ := by
  simp_rw [xi2_3_def]; exact span_pow_adjoinRoot_eq_top polyF2_3_monic polyF2_3_natDegree

/-- The powers $1, \xi, \xi^2, \xi^3$ span `E2_4` over `ZMod 2`. -/
theorem span_pow_xi2_4 :
    Submodule.span (ZMod 2) (Set.range fun l : Fin 4 ↦ xi2_4 ^ l.val) = ⊤ := by
  simp_rw [xi2_4_def]; exact span_pow_adjoinRoot_eq_top polyF2_4_monic polyF2_4_natDegree

/-- The powers $1, \xi, \xi^2, \xi^3$ span `E3_4` over `ZMod 3`. -/
theorem span_pow_xi3_4 :
    Submodule.span (ZMod 3) (Set.range fun l : Fin 4 ↦ xi3_4 ^ l.val) = ⊤ := by
  simp_rw [xi3_4_def]; exact span_pow_adjoinRoot_eq_top polyF3_4_monic polyF3_4_natDegree

/-- The powers $1, \xi, \xi^2, \xi^3$ span `E5_4` over `ZMod 5`. -/
theorem span_pow_xi5_4 :
    Submodule.span (ZMod 5) (Set.range fun l : Fin 4 ↦ xi5_4 ^ l.val) = ⊤ := by
  simp_rw [xi5_4_def]; exact span_pow_adjoinRoot_eq_top polyF5_4_monic polyF5_4_natDegree

/-- The powers $1, \xi, \xi^2, \xi^3$ span `E4_4` over `F4`. -/
theorem span_pow_xi4_4 :
    Submodule.span F4 (Set.range fun l : Fin 4 ↦ xi4_4 ^ l.val) = ⊤ := by
  have hli : LinearIndependent F4 (fun l : Fin 4 ↦ xi4_4 ^ l.val) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let b2 := (AdjoinRoot.powerBasis' polyF2_2_monic).basis
    have hdim2 : (AdjoinRoot.powerBasis' polyF2_2_monic).dim = 2 := by
      rw [AdjoinRoot.powerBasis'_dim, polyF2_2_natDegree]
    let a : Fin 4 → ZMod 2 := fun l ↦ b2.repr (c l) (Fin.cast hdim2.symm 0)
    let b : Fin 4 → ZMod 2 := fun l ↦ b2.repr (c l) (Fin.cast hdim2.symm 1)
    have hc_decomp : ∀ l : Fin 4,
        c l = algebraMap (ZMod 2) F4 (a l) + algebraMap (ZMod 2) F4 (b l) * omegaF4 := by
      intro l
      have hrep := (b2.sum_repr (c l)).symm
      rw [← Equiv.sum_comp (finCongr hdim2.symm)] at hrep
      conv_lhs => rw [hrep]
      rw [Fin.sum_univ_two]
      simp only [finCongr_apply, b2, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen,
        Fin.val_cast, Fin.val_zero, pow_zero, Fin.val_one, pow_one, Algebra.smul_def,
        AdjoinRoot.algebraMap_eq, omegaF4_def, a, b, mul_one]
    have h8sum : ∑ l : Fin 4, a l • xi4_4 ^ l.val +
        ∑ l : Fin 4, b l • (xi4_4 ^ 85 * xi4_4 ^ l.val) = 0 := by
      calc ∑ l : Fin 4, a l • xi4_4 ^ l.val + ∑ l : Fin 4, b l • (xi4_4 ^ 85 * xi4_4 ^ l.val)
          = ∑ l : Fin 4, ((algebraMap (ZMod 2) F4 (a l) +
              algebraMap (ZMod 2) F4 (b l) * omegaF4) • xi4_4 ^ l.val) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            simp only [Algebra.smul_def, map_add, map_mul, algebraMap_omegaF4,
              ← IsScalarTower.algebraMap_apply (ZMod 2) F4 E4_4]
            ring
        _ = ∑ l : Fin 4, c l • xi4_4 ^ l.val :=
            Finset.sum_congr rfl fun l _ ↦ by rw [← hc_decomp l]
        _ = 0 := hc
    let b8 := (AdjoinRoot.powerBasis' polyF2_8_monic).basis
    have hdim8 : (AdjoinRoot.powerBasis' polyF2_8_monic).dim = 8 := by
      rw [AdjoinRoot.powerBasis'_dim, polyF2_8_natDegree]
    have hb_top : ∀ j : Fin 4,
        (b8.coord ⟨j.val + 4, by rw [hdim8]; omega⟩)
          (∑ l : Fin 4, b l • (xi4_4 ^ 85 * xi4_4 ^ l.val)) = 0 := by
      intro j
      have hj := congrArg (b8.coord ⟨j.val + 4, by rw [hdim8]; omega⟩) h8sum
      rw [map_add, map_zero] at hj
      have ha0 : (b8.coord ⟨j.val + 4, by rw [hdim8]; omega⟩)
          (∑ l : Fin 4, a l • xi4_4 ^ l.val) = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        rw [map_smul, show xi4_4 ^ l.val = b8 ⟨l.val, by rw [hdim8]; omega⟩ from by
          simp [b8, xi4_4_def, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen],
          b8.coord_apply, b8.repr_self, Finsupp.single_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by simp [Fin.ext_iff]; omega)),
          smul_zero]
      rwa [ha0, zero_add] at hj
    have hw_pow : ∀ l : Fin 4, xi4_4 ^ 85 * xi4_4 ^ l.val =
        listToRoot polyF2_8 (nvecPow 2 m2_8 (xList 8) (85 + l.val)) := by
      intro l
      have hlt : 85 + l.val < 2 ^ 20 := by have := l.isLt; omega
      rw [xi4_4_def, ← pow_add, ← listToRoot_xList polyF2_8 8,
        ← listToRoot_pow (d := 8) (by omega) rfl (xList_length (by omega)) root_pow_m2_8 hlt]
    have hcoord : ∀ l j : Fin 4,
        b8.coord ⟨j.val + 4, by rw [hdim8]; omega⟩ (xi4_4 ^ 85 * xi4_4 ^ l.val) =
          (((nvecPow 2 m2_8 (xList 8) (85 + l.val))[j.val + 4]! : ℕ) : ZMod 2) := by
      intro l j
      rw [hw_pow l, listToRoot_eq_sum (d := 8) polyF2_8 _
        (nvecPow_length 2 (d := 8) (by omega) rfl (xList_length (by omega)) (85 + l.val))]
      rw [map_sum, Finset.sum_eq_single ⟨j.val + 4, by have := j.isLt; omega⟩]
      · have hself :
            AdjoinRoot.of polyF2_8
                (((nvecPow 2 m2_8 (xList 8) (85 + l.val))[j.val + 4]! : ℕ) : ZMod 2) *
              AdjoinRoot.root polyF2_8 ^ (⟨j.val + 4, by have := j.isLt; omega⟩ : Fin 8).val =
            (((nvecPow 2 m2_8 (xList 8) (85 + l.val))[j.val + 4]! : ℕ) : ZMod 2) •
              b8 ⟨j.val + 4, by rw [hdim8]; have := j.isLt; omega⟩ := by
          simp [b8, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen, Algebra.smul_def,
            AdjoinRoot.algebraMap_eq]
        rw [hself, map_smul, b8.coord_apply, b8.repr_self, Finsupp.single_apply,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), smul_eq_mul, mul_one]
      · intro i _ hne
        have hi : ∀ c : ZMod 2, AdjoinRoot.of polyF2_8 c * AdjoinRoot.root polyF2_8 ^ i.val =
            c • b8 ⟨i.val, by rw [hdim8]; omega⟩ := fun c ↦ by
          simp [b8, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen, Algebra.smul_def,
            AdjoinRoot.algebraMap_eq]
        rw [hi _, map_smul, b8.coord_apply, b8.repr_self, Finsupp.single_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.ext (by simpa [Fin.ext_iff] using h)) hne),
          smul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hb_sys : ∀ j : Fin 4, ∑ l : Fin 4, b l *
        (((nvecPow 2 m2_8 (xList 8) (85 + l.val))[j.val + 4]! : ℕ) : ZMod 2) = 0 := by
      intro j
      have h := hb_top j
      rw [map_sum] at h
      simpa only [map_smul, smul_eq_mul, hcoord] using h
    have hb_zero : ∀ l : Fin 4, b l = 0 := by
      have hcheck : ∀ b0 b1 b2 b3 : ZMod 2,
          (let bv : Fin 4 → ZMod 2 := ![b0, b1, b2, b3]
           ∀ j : Fin 4, ∑ l : Fin 4, bv l *
             (((nvecPow 2 m2_8 (xList 8) (85 + l.val))[j.val + 4]! : ℕ) : ZMod 2) = 0) →
          b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0 := by decide
      have hres := hcheck (b 0) (b 1) (b 2) (b 3) fun j ↦ by
        simpa [Fin.sum_univ_four] using hb_sys j
      intro l; fin_cases l <;> simp [hres]
    have ha_sum : ∑ l : Fin 4, a l • xi4_4 ^ l.val = 0 := by
      simpa [hb_zero] using h8sum
    have ha_zero : ∀ l : Fin 4, a l = 0 := fun l ↦ by
      have hl := congrArg (b8.coord ⟨l.val, by rw [hdim8]; omega⟩) ha_sum
      rw [map_sum, map_zero, Finset.sum_eq_single l] at hl
      · rw [map_smul, show xi4_4 ^ l.val = b8 ⟨l.val, by rw [hdim8]; omega⟩ from by
          simp [b8, xi4_4_def, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen],
          b8.coord_apply, b8.repr_self, Finsupp.single_apply,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), smul_eq_mul, mul_one] at hl
        exact hl
      · intro j _ hne
        rw [map_smul, show xi4_4 ^ j.val = b8 ⟨j.val, by rw [hdim8]; omega⟩ from by
          simp [b8, xi4_4_def, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen],
          b8.coord_apply, b8.repr_self, Finsupp.single_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.ext (by simpa [Fin.ext_iff] using h)) hne),
          smul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    intro l
    rw [hc_decomp l, ha_zero l, hb_zero l]
    simp
  exact LinearIndependent.span_eq_top_of_card_eq_finrank hli
    (by rw [Fintype.card_fin, finrank_E4_4])

/-- Fermat's little theorem in `E2_3`: `xi2_3 ^ 7 = 1`. -/
theorem finiteField_pow_card_sub_one_xi2_3 : xi2_3 ^ 7 = 1 := by
  simpa [card_E2_3] using FiniteField.pow_card_sub_one_eq_one xi2_3 xi2_3_ne_zero

/-- Fermat's little theorem in `E2_4`: `xi2_4 ^ 15 = 1`. -/
theorem finiteField_pow_card_sub_one_xi2_4 : xi2_4 ^ 15 = 1 := by
  simpa [card_E2_4] using FiniteField.pow_card_sub_one_eq_one xi2_4 xi2_4_ne_zero

/-- Fermat's little theorem in `E3_4`: `xi3_4 ^ 80 = 1`. -/
theorem finiteField_pow_card_sub_one_xi3_4 : xi3_4 ^ 80 = 1 := by
  simpa [card_E3_4] using FiniteField.pow_card_sub_one_eq_one xi3_4 xi3_4_ne_zero

/-- Fermat's little theorem in `E5_4`: `xi5_4 ^ 624 = 1`. -/
theorem finiteField_pow_card_sub_one_xi5_4 : xi5_4 ^ 624 = 1 := by
  simpa [card_E5_4] using FiniteField.pow_card_sub_one_eq_one xi5_4 xi5_4_ne_zero

/-- Fermat's little theorem in `E4_4`: `xi4_4 ^ 255 = 1`. -/
theorem finiteField_pow_card_sub_one_xi4_4 : xi4_4 ^ 255 = 1 := by
  simpa [card_E4_4] using FiniteField.pow_card_sub_one_eq_one xi4_4 xi4_4_ne_zero

private lemma root_pow_ne_one_of_nvec {p d : ℕ} [hp : Fact p.Prime] {f : (ZMod p)[X]}
    (hf : f.Monic) (hdeg : f.natDegree = d) (hd : 2 ≤ d)
    {mList : List ℕ} (hm : mList.length = d)
    (hroot : AdjoinRoot.root f ^ d = listToRoot f mList)
    {e : ℕ} (he : e < 2 ^ 20)
    (hcheck : nvecAdd p (nvecPow p mList (xList d) e) (nvecSmul p (p - 1) (nvecOne d)) ≠
      nvecZero d) :
    AdjoinRoot.root f ^ e ≠ 1 := by
  intro hpow
  let diff := nvecAdd p (nvecPow p mList (xList d) e) (nvecSmul p (p - 1) (nvecOne d))
  have hd0 : 0 < d := by omega
  have h1len : (nvecOne d).length = d := nvecOne_length hd0
  have hplen : (nvecPow p mList (xList d) e).length = d :=
    nvecPow_length p hd0 hm (xList_length hd) e
  have hslen : (nvecSmul p (p - 1) (nvecOne d)).length = d := by rw [nvecSmul_length, h1len]
  have hdlen : diff.length = d := by rw [nvecAdd_length (hplen.trans hslen.symm), hplen]
  have hlt : ∀ x ∈ diff, x < p := fun x hx ↦ mem_nvecAdd_lt hp.out.pos _ _ hx
  have h0 : listToRoot f diff = 0 := by
    dsimp only [diff]
    rw [listToRoot_add f (hplen.trans hslen.symm),
      listToRoot_pow hd0 hm (xList_length hd) hroot he, listToRoot_xList, hpow,
      listToRoot_smul, listToRoot_one f hd0, mul_one]
    have hp1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub hp.out.one_lt.le, ZMod.natCast_self, Nat.cast_one, zero_sub]
    rw [hp1, map_neg, map_one, add_neg_cancel]
  exact hcheck (listToRoot_eq_zero_imp hf hdeg hdlen hlt h0)

private lemma orderOf_adjoinRoot_eq {p d N : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    (hf : f.Monic) (hdeg : f.natDegree = d) (hd : 2 ≤ d)
    {mList : List ℕ} (hm : mList.length = d)
    (hroot : AdjoinRoot.root f ^ d = listToRoot f mList)
    (hN : 0 < N) (hNlt : N < 2 ^ 20) (hpow : AdjoinRoot.root f ^ N = 1) (ps : List ℕ)
    (hfac : ∀ r : ℕ, r.Prime → r ∣ N → r ∈ ps)
    (hcheck : ps.all (fun r ↦
      nvecAdd p (nvecPow p mList (xList d) (N / r)) (nvecSmul p (p - 1) (nvecOne d)) !=
        nvecZero d) = true) :
    orderOf (AdjoinRoot.root f) = N := by
  have hdvd : orderOf (AdjoinRoot.root f) ∣ N := orderOf_dvd_of_pow_eq_one hpow
  have hle : orderOf (AdjoinRoot.root f) ≤ N := Nat.le_of_dvd hN hdvd
  by_contra hneN
  have hlt : orderOf (AdjoinRoot.root f) < N := lt_of_le_of_ne hle hneN
  have hpos : 0 < orderOf (AdjoinRoot.root f) :=
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨N, hN, hpow⟩).orderOf_pos
  have hq1 : 1 < N / orderOf (AdjoinRoot.root f) := by
    have hqpos : 0 < N / orderOf (AdjoinRoot.root f) := Nat.div_pos hle hpos
    by_contra hle1
    have hqeq : N / orderOf (AdjoinRoot.root f) = 1 := by omega
    have hmul := Nat.mul_div_cancel' hdvd
    rw [hqeq, mul_one] at hmul
    exact hneN hmul
  let r := (N / orderOf (AdjoinRoot.root f)).minFac
  have hrp : r.Prime := Nat.minFac_prime hq1.ne'
  have hmul : orderOf (AdjoinRoot.root f) * r ∣ N :=
    Nat.mul_dvd_of_dvd_div hdvd (Nat.minFac_dvd _)
  have hrN : r ∣ N := dvd_trans (dvd_mul_left r _) hmul
  have hord_div : orderOf (AdjoinRoot.root f) ∣ N / r := Nat.dvd_div_of_mul_dvd (by rwa [mul_comm])
  have hmem := hfac r hrp hrN
  have hne : nvecAdd p (nvecPow p mList (xList d) (N / r)) (nvecSmul p (p - 1) (nvecOne d)) ≠
      nvecZero d := by
    have hmem_chk := List.all_eq_true.mp hcheck r hmem
    simpa [bne_iff_ne] using hmem_chk
  have hpow_ne := root_pow_ne_one_of_nvec hf hdeg hd hm hroot
    (lt_of_le_of_lt (Nat.div_le_self N r) hNlt) hne
  exact hpow_ne (orderOf_dvd_iff_pow_eq_one.mp hord_div)

/-- Exact multiplicative order `7` for `xi2_3`. -/
theorem orderOf_xi2_3 : orderOf xi2_3 = 7 := by
  rw [xi2_3_def]
  exact orderOf_adjoinRoot_eq polyF2_3_monic polyF2_3_natDegree (by decide) rfl root_pow_m2_3
    (by omega) (by omega) (by rw [← xi2_3_def]; exact finiteField_pow_card_sub_one_xi2_3) [7]
    (fun r hr hdvd ↦ by
      simp only [List.mem_singleton]
      exact (Nat.prime_seven.eq_one_or_self_of_dvd r hdvd).resolve_left hr.ne_one)
    (by decide)

/-- Exact multiplicative order `15` for `xi2_4`. -/
theorem orderOf_xi2_4 : orderOf xi2_4 = 15 := by
  rw [xi2_4_def]
  exact orderOf_adjoinRoot_eq polyF2_4_monic polyF2_4_natDegree (by decide) rfl root_pow_m2_4
    (by omega) (by omega) (by rw [← xi2_4_def]; exact finiteField_pow_card_sub_one_xi2_4) [3, 5]
    (fun r hr hdvd ↦ by
      rw [show (15 : ℕ) = 3 * 5 from rfl, hr.dvd_mul] at hdvd
      simp only [List.mem_cons]
      rcases hdvd with h | h
      · exact Or.inl ((Nat.prime_three.eq_one_or_self_of_dvd r h).resolve_left hr.ne_one)
      · exact Or.inr (Or.inl ((Nat.prime_five.eq_one_or_self_of_dvd r h).resolve_left hr.ne_one)))
    (by decide)

/-- Exact multiplicative order `80` for `xi3_4`. -/
theorem orderOf_xi3_4 : orderOf xi3_4 = 80 := by
  rw [xi3_4_def]
  exact orderOf_adjoinRoot_eq polyF3_4_monic polyF3_4_natDegree (by decide) rfl root_pow_m3_4
    (by omega) (by omega) (by rw [← xi3_4_def]; exact finiteField_pow_card_sub_one_xi3_4) [2, 5]
    (fun r hr hdvd ↦ by
      rw [show (80 : ℕ) = 2 ^ 4 * 5 from rfl, hr.dvd_mul] at hdvd
      simp only [List.mem_cons]
      rcases hdvd with h | h
      · exact Or.inl ((Nat.prime_two.eq_one_or_self_of_dvd r
          (hr.dvd_of_dvd_pow h)).resolve_left hr.ne_one)
      · exact Or.inr (Or.inl ((Nat.prime_five.eq_one_or_self_of_dvd r h).resolve_left hr.ne_one)))
    (by decide)

/-- Exact multiplicative order `624` for `xi5_4`. -/
theorem orderOf_xi5_4 : orderOf xi5_4 = 624 := by
  rw [xi5_4_def]
  exact orderOf_adjoinRoot_eq polyF5_4_monic polyF5_4_natDegree (by decide) rfl root_pow_m5_4
    (by omega) (by omega) (by rw [← xi5_4_def]; exact finiteField_pow_card_sub_one_xi5_4)
    [2, 3, 13]
    (fun r hr hdvd ↦ by
      rw [show (624 : ℕ) = 2 ^ 4 * (3 * 13) from rfl, hr.dvd_mul] at hdvd
      simp only [List.mem_cons]
      rcases hdvd with h | h
      · exact Or.inl ((Nat.prime_two.eq_one_or_self_of_dvd r
          (hr.dvd_of_dvd_pow h)).resolve_left hr.ne_one)
      · rcases hr.dvd_mul.mp h with h3 | h13
        · exact Or.inr (Or.inl ((Nat.prime_three.eq_one_or_self_of_dvd r h3).resolve_left
            hr.ne_one))
        · have hp13 : Nat.Prime 13 := by decide
          exact Or.inr (Or.inr (Or.inl ((hp13.eq_one_or_self_of_dvd r h13).resolve_left
            hr.ne_one))))
    (by decide)

/-- Exact multiplicative order `255` for `xi4_4`. -/
theorem orderOf_xi4_4 : orderOf xi4_4 = 255 := by
  rw [xi4_4_def]
  exact orderOf_adjoinRoot_eq polyF2_8_monic polyF2_8_natDegree (by decide) rfl root_pow_m2_8
    (by omega) (by omega) (by rw [← xi4_4_def]; exact finiteField_pow_card_sub_one_xi4_4)
    [3, 5, 17]
    (fun r hr hdvd ↦ by
      rw [show (255 : ℕ) = 3 * (5 * 17) from rfl, hr.dvd_mul] at hdvd
      simp only [List.mem_cons]
      rcases hdvd with h3 | h
      · exact Or.inl ((Nat.prime_three.eq_one_or_self_of_dvd r h3).resolve_left hr.ne_one)
      · rcases hr.dvd_mul.mp h with h5 | h17
        · exact Or.inr (Or.inl ((Nat.prime_five.eq_one_or_self_of_dvd r h5).resolve_left
            hr.ne_one))
        · have hp17 : Nat.Prime 17 := by decide
          exact Or.inr (Or.inr (Or.inl ((hp17.eq_one_or_self_of_dvd r h17).resolve_left
            hr.ne_one))))
    (by decide)

end GeneratorsAndOrders

end Papers.arxiv_2201_08242
