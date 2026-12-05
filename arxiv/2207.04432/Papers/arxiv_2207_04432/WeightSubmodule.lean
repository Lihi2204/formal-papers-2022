/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yikun Zhou, Yilan Tan, Limeng Xia, "Simple
   weight modules for Yangian $\mathrm{Y}(\mathfrak{sl}_{2})$", arXiv:2207.04432,
   https://arxiv.org/abs/2207.04432, DOI: https://doi.org/10.1142/s0219498824502347. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Papers.arxiv_2207_04432.Preliminary

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.Tactic.Ring

/-!
# Weight Decomposition of $\mathrm{Y}(\mathfrak{sl}_{2})$-Submodules

This auxiliary module provides Lagrange interpolation along $H_0$ showing that every
$\mathrm{Y}(\mathfrak{sl}_{2})$-submodule $V \le U$ of a weight module $U$ over $\mathbb{C}$
contains every weight component of each of its elements (`submodule_mem_weight_component`).
-/

public section

namespace Papers.arxiv_2207_04432

open Yangian

section WeightSubmodules

variable {U : Type*} [AddCommGroup U] [Module ℂ U] [Module YangianSl2 U]
  [IsScalarTower ℂ YangianSl2 U]

private lemma aeval_h0_weightVec (P : Polynomial ℂ) {μ : ℂ} {u : U}
    (hu : u ∈ sl2WeightSpace U μ) :
    (Polynomial.aeval (sl2H 0) P) • u = (P.eval μ) • u := by
  have hh0 : sl2H 0 • u = μ • u := (mem_sl2WeightSpace_iff (V := U)).mp hu
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [map_add, add_smul, ihP, ihQ, Polynomial.eval_add, add_smul]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_assoc]
    have hpow : sl2H 0 ^ n • u = μ ^ n • u := by
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [pow_succ, mul_smul, hh0, ← algebraMap_smul YangianSl2, ← mul_smul,
          ← Algebra.commutes, mul_smul, algebraMap_smul, ihn, smul_smul, ← pow_succ']
    rw [hpow, smul_smul]

/-- Any $\mathbb{C}$-subspace $V \le U$ of a weight module $U$ invariant under $H_0$
contains the $\nu$-weight component of every element $x \in V$. -/
theorem submodule_mem_weight_component_of_h0 (hW : IsSl2WeightModule U)
    (V : Submodule ℂ U) (hV_h0 : ∀ y ∈ V, sl2H 0 • y ∈ V) {x : U} (hx : x ∈ V) (ν : ℂ) :
    (let _ : DirectSum.Decomposition (sl2WeightSpace U) :=
       ((isSl2WeightModule_iff U).mp hW).chooseDecomposition
     ((DirectSum.decompose (sl2WeightSpace U)) x ν : U)) ∈ V := by
  classical
  have hV_poly : ∀ (P : Polynomial ℂ) {y : U}, y ∈ V → (Polynomial.aeval (sl2H 0) P) • y ∈ V := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P Q ihP ihQ =>
      intro y hy
      rw [map_add, add_smul]
      exact V.add_mem (ihP hy) (ihQ hy)
    | monomial n c =>
      intro y hy
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        smul_assoc]
      refine V.smul_mem c ?_
      induction n generalizing y with
      | zero => simpa using hy
      | succ n ihn =>
        rw [pow_succ, mul_smul]
        exact ihn (hV_h0 y hy)
  have hgoal : ∀ [DirectSum.Decomposition (sl2WeightSpace U)],
      (DirectSum.decompose (sl2WeightSpace U) x ν : U) ∈ V := by
    intro _
    let d := DirectSum.decompose (sl2WeightSpace U) x
    by_cases hν : ν ∈ d.support
    · let P : Polynomial ℂ := ∏ μ ∈ d.support.erase ν, (Polynomial.X - Polynomial.C μ)
      have hact : (Polynomial.aeval (sl2H 0) P) • x ∈ V := hV_poly P hx
      have hsum : (Polynomial.aeval (sl2H 0) P) • x = (P.eval ν) • (d ν : U) := by
        conv_lhs => rw [← DirectSum.sum_support_decompose (sl2WeightSpace U) x]
        rw [Finset.smul_sum]
        rw [Finset.sum_eq_single ν]
        · exact aeval_h0_weightVec P (d ν).2
        · intro μ hμ hμν
          rw [aeval_h0_weightVec P (d μ).2]
          have hmem : μ ∈ d.support.erase ν := Finset.mem_erase.mpr ⟨hμν, hμ⟩
          have hev : P.eval μ = 0 := by
            simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_C]
            exact Finset.prod_eq_zero hmem (sub_self μ)
          rw [hev, zero_smul]
        · intro hnot; exact absurd hν hnot
      rw [hsum] at hact
      have hPν : P.eval ν ≠ 0 := by
        simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, Finset.prod_ne_zero_iff]
        intro μ hμ
        exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hμ).symm
      have hinv := V.smul_mem (P.eval ν)⁻¹ hact
      rwa [smul_smul, inv_mul_cancel₀ hPν, one_smul] at hinv
    · have hd0 : d ν = 0 := DFinsupp.notMem_support_iff.mp hν
      change (d ν : U) ∈ V
      rw [hd0, Submodule.coe_zero]
      exact V.zero_mem
  exact @hgoal (((isSl2WeightModule_iff U).mp hW).chooseDecomposition)

/-- Any $\mathrm{Y}(\mathfrak{sl}_{2})$-submodule $V \le U$ of a weight module $U$
contains the $\nu$-weight component of every element $x \in V$. -/
theorem submodule_mem_weight_component (hW : IsSl2WeightModule U)
    (V : Submodule YangianSl2 U) {x : U} (hx : x ∈ V) (ν : ℂ) :
    (let _ : DirectSum.Decomposition (sl2WeightSpace U) :=
       ((isSl2WeightModule_iff U).mp hW).chooseDecomposition
     ((DirectSum.decompose (sl2WeightSpace U)) x ν : U)) ∈ V :=
  submodule_mem_weight_component_of_h0 hW (V.restrictScalars ℂ)
    (fun _ hy ↦ V.smul_mem (sl2H 0) hy) hx ν

end WeightSubmodules

end Papers.arxiv_2207_04432
