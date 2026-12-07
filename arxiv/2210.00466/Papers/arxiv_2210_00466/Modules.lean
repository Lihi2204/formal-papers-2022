module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Zhao, Bo Hou, "The cohomology of
   left-symmetric conformal algebra and its applications", arXiv:2210.00466,
   https://arxiv.org/abs/2210.00466. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00466.ConformalAlgebra
public import Mathlib.Algebra.NonAssoc.PreLie.Basic

/-!
# Two-Variable Conformal Calculus and Examples of Left-Symmetric Conformal Algebras

This module develops two-variable conformal polynomial extraction (`polyModTwoEquiv`,
`ofMvTwoConformal`, `evalMapAt_ofMvTwoConformal`) and formalizes the canonical examples of
left-symmetric conformal algebras from Section 3 of Zhao and Hou (*The cohomology of
left-symmetric conformal algebra and its applications*, `arXiv:2210.00466`), under standard Lean
axioms:

1. **Two-variable conformal polynomial bridge**: `polyModTwoEquiv`, `chomEvalAt`,
   `ofMvTwoConformal`, `evalMapAt_ofMvTwoConformal`, `evalOnePolyAt_poly_smul`,
   `evalOnePolyAt_aeval_shiftMul`.
2. **Rank-one left-symmetric conformal algebras** (Example 3.2 (`main.tex:251`)):
   `RankOneLeftSymm`, `rankOneLprod`, `rankOneLeftSymmAlg`.
3. **Current left-symmetric conformal algebras** (Example 3.3): `CurrentLeftSymm`,
   `currentLprod`, and `CurrentLeftSymm.instLeftSymmetricConformalAlgebra` over Mathlib's
   canonical `LeftPreLieRing` / `LeftPreLieAlgebra` carriers.

## Main declarations

- `Papers.arxiv_2210_00466.polyModTwoEquiv`, `Papers.arxiv_2210_00466.chomEvalAt`,
  `Papers.arxiv_2210_00466.ofMvTwoConformal`,
  `Papers.arxiv_2210_00466.evalMapAt_ofMvTwoConformal`
- `Papers.arxiv_2210_00466.RankOneLeftSymm`, `Papers.arxiv_2210_00466.rankOneLprod`,
  `Papers.arxiv_2210_00466.rankOneLeftSymmAlg`
- `Papers.arxiv_2210_00466.CurrentLeftSymm`, `Papers.arxiv_2210_00466.currentLprod`,
  `Papers.arxiv_2210_00466.CurrentLeftSymm.instLeftSymmetricConformalAlgebra`
-/

public section

noncomputable section

open Polynomial TensorProduct

namespace Papers.arxiv_2210_00466

section TwoVarPoly

variable (K M : Type*) [CommRing K] [AddCommGroup M] [Module K M]
  [Module K[X] M] [IsScalarTower K K[X] M]

/-- Canonical $K$-linear equivalence identifying `PolynomialModule K (PolynomialModule K M)`
with `MvPolynomial (Fin 2) K ⊗[K] M` (`X 0` is the outer variable, `X 1` is the inner variable). -/
def polyModTwoEquiv :
    PolynomialModule K (PolynomialModule K M) ≃ₗ[K] (MvPolynomial (Fin 2) K ⊗[K] M) := by
  classical
  refine
    { toFun :=
        evalPolyEnd (polyEndHom K M (Fin 2) (MvPolynomial.X 0))
          (evalOnePolyAt K M (Fin 2) (MvPolynomial.X 1))
      invFun :=
        let mulInner : Module.End K (PolynomialModule K (PolynomialModule K M)) :=
          PolynomialModule.map K (lambdaMul K M)
        let mulOuter : Module.End K (PolynomialModule K (PolynomialModule K M)) :=
          lambdaMul K (PolynomialModule K M)
        TensorProduct.lift <| LinearMap.mk₂ K
          (fun (q : MvPolynomial (Fin 2) K) (m : M) ↦
            ∑ e ∈ q.support, q.coeff e • (mulOuter ^ e 0) ((mulInner ^ e 1)
              (PolynomialModule.single K 0 (PolynomialModule.single K 0 m))))
          (fun q₁ q₂ m ↦ by
            have hsub : (q₁ + q₂).support ⊆ q₁.support ∪ q₂.support := MvPolynomial.support_add
            rw [Finset.sum_subset hsub (fun e _ he ↦ by
              rw [MvPolynomial.notMem_support_iff] at he; rw [he, zero_smul])]
            have hadd : ∀ e : Fin 2 →₀ ℕ,
                (q₁ + q₂).coeff e = q₁.coeff e + q₂.coeff e := fun e ↦ rfl
            simp only [hadd, add_smul, Finset.sum_add_distrib]
            congr 1
            · rw [← Finset.sum_subset Finset.subset_union_left (fun e _ he ↦ by
                rw [MvPolynomial.notMem_support_iff] at he; rw [he, zero_smul])]
            · rw [← Finset.sum_subset Finset.subset_union_right (fun e _ he ↦ by
                rw [MvPolynomial.notMem_support_iff] at he; rw [he, zero_smul])])
          (fun r q m ↦ by
            rw [Finset.sum_subset MvPolynomial.support_smul (fun e _ he ↦ by
              rw [MvPolynomial.notMem_support_iff] at he; rw [he, zero_smul])]
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            have hsmul : (r • q).coeff e = r * q.coeff e := rfl
            rw [hsmul, mul_smul])
          (fun q m₁ m₂ ↦ by
            simp only [PolynomialModule.single_add, map_add, smul_add, Finset.sum_add_distrib])
          (fun r q m ↦ by
            simp only [PolynomialModule.single_smul, map_smul, smul_comm _ r, Finset.smul_sum])
      left_inv := fun P ↦ by
        induction P using PolynomialModule.induction_linear with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy]
        | single j Q =>
          induction Q using PolynomialModule.induction_linear with
          | zero => simp
          | add u v hu hv =>
            simp only [PolynomialModule.single_add, map_add] at hu hv ⊢
            rw [hu, hv]
          | single m y =>
            rw [evalPolyEnd_single, evalOnePolyAt_single, ← map_pow,
              ← mul_apply_eq_comp, ← map_mul]
            have htmul :
                polyEndHom K M (Fin 2) (MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ m) (1 ⊗ₜ[K] y) =
                  (MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ m) ⊗ₜ[K] y := by
              have hmap : MvPolynomial.map (algebraMap K K[X])
                  (MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ m) =
                  (MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ m : MvPolynomial (Fin 2) K[X]) := by
                simp
              rw [← hmap, polyEndHom_map_algebraMap, smul_tmul', smul_eq_mul, mul_one]
            have hmon : (MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ m : MvPolynomial (Fin 2) K) =
                MvPolynomial.monomial (Finsupp.single 0 j + Finsupp.single 1 m) 1 := by
              rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
                MvPolynomial.monomial_mul_monomial, one_mul]
            rw [htmul, TensorProduct.lift.tmul, LinearMap.mk₂_apply, hmon]
            rcases eq_or_ne (1 : K) 0 with h10 | h10
            · have hzero : ∀ x : PolynomialModule K (PolynomialModule K M), x = 0 := fun x ↦ by
                rw [← one_smul K x, h10, zero_smul]
              exact (hzero _).trans (hzero _).symm
            · simp only [MvPolynomial.support_monomial, h10, ↓reduceIte, Finset.sum_singleton,
                MvPolynomial.coeff_monomial, one_smul, Finsupp.add_apply, Finsupp.single_eq_same,
                ne_eq, zero_ne_one, not_false_eq_true, Finsupp.single_eq_of_ne, add_zero,
                one_ne_zero, zero_add]
              have hinner : ∀ k : ℕ,
                  ((PolynomialModule.map K (lambdaMul K M)) ^ k)
                    (PolynomialModule.single K 0 (PolynomialModule.single K 0 y)) =
                  PolynomialModule.single K 0 (PolynomialModule.single K k y) := by
                intro k
                induction k with
                | zero => simp
                | succ k ih =>
                  rw [pow_succ', mul_apply_eq_comp, ih, PolynomialModule.map_single,
                    lambdaMul_apply, ← Polynomial.monomial_one_one_eq_X,
                    PolynomialModule.monomial_smul_single, one_smul, add_comm]
              have houter : ∀ k : ℕ,
                  ((lambdaMul K (PolynomialModule K M)) ^ k)
                    (PolynomialModule.single K 0 (PolynomialModule.single K m y)) =
                  PolynomialModule.single K k (PolynomialModule.single K m y) := by
                intro k
                induction k with
                | zero => simp
                | succ k ih =>
                  rw [pow_succ', mul_apply_eq_comp, ih, lambdaMul_apply,
                    ← Polynomial.monomial_one_one_eq_X, PolynomialModule.monomial_smul_single,
                    one_smul, add_comm]
              rw [hinner, houter]
      right_inv := fun (v : MvPolynomial (Fin 2) K ⊗[K] M) ↦ by
        induction v using TensorProduct.inductionOn with
        | tmul q y =>
          rw [TensorProduct.lift.tmul, LinearMap.mk₂_apply]
          induction q using MvPolynomial.induction_on' with
          | add q₁ q₂ h₁ h₂ =>
            have hsub : (q₁ + q₂).support ⊆ q₁.support ∪ q₂.support := MvPolynomial.support_add
            rw [Finset.sum_subset hsub (fun e _ he ↦ by
              rw [MvPolynomial.notMem_support_iff] at he; rw [he, zero_smul])]
            have hadd : ∀ e : Fin 2 →₀ ℕ,
                (q₁ + q₂).coeff e = q₁.coeff e + q₂.coeff e := fun e ↦ rfl
            simp only [hadd, add_smul, Finset.sum_add_distrib, map_add, add_tmul]
            congr 1
            · rw [← Finset.sum_subset Finset.subset_union_left (fun e _ he ↦ by
                rw [MvPolynomial.notMem_support_iff] at he; rw [he, zero_smul])]
              exact h₁
            · rw [← Finset.sum_subset Finset.subset_union_right (fun e _ he ↦ by
                rw [MvPolynomial.notMem_support_iff] at he; rw [he, zero_smul])]
              exact h₂
          | monomial e c =>
            by_cases hc : c = 0
            · subst hc; simp
            · simp only [MvPolynomial.support_monomial, hc, ↓reduceIte, Finset.sum_singleton,
                MvPolynomial.coeff_monomial, map_smul]
              have heq : (e : Fin 2 →₀ ℕ) = Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) := by
                ext i; fin_cases i <;> simp
              have hmon : (MvPolynomial.monomial e c : MvPolynomial (Fin 2) K) =
                  c • (MvPolynomial.X 0 ^ e 0 *
                    MvPolynomial.X 1 ^ e 1 : MvPolynomial (Fin 2) K) := by
                conv_lhs => rw [heq]
                rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
                  MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.smul_monomial,
                  smul_eq_mul, mul_one]
              rw [hmon, smul_tmul]
              have hinner :
                  ((PolynomialModule.map K (lambdaMul K M)) ^ e 1)
                    (PolynomialModule.single K 0 (PolynomialModule.single K 0 y)) =
                  PolynomialModule.single K 0 (PolynomialModule.single K (e 1) y) := by
                induction e 1 with
                | zero => simp
                | succ k ih =>
                  rw [pow_succ', mul_apply_eq_comp, ih, PolynomialModule.map_single,
                    lambdaMul_apply, ← Polynomial.monomial_one_one_eq_X,
                    PolynomialModule.monomial_smul_single, one_smul, add_comm]
              have houter :
                  ((lambdaMul K (PolynomialModule K M)) ^ e 0)
                    (PolynomialModule.single K 0 (PolynomialModule.single K (e 1) y)) =
                  PolynomialModule.single K (e 0) (PolynomialModule.single K (e 1) y) := by
                induction e 0 with
                | zero => simp
                | succ k ih =>
                  rw [pow_succ', mul_apply_eq_comp, ih, lambdaMul_apply,
                    ← Polynomial.monomial_one_one_eq_X, PolynomialModule.monomial_smul_single,
                    one_smul, add_comm]
              rw [hinner, houter, evalPolyEnd_single, evalOnePolyAt_single, ← map_pow,
                ← mul_apply_eq_comp, ← map_mul]
              have hmap : MvPolynomial.map (algebraMap K K[X])
                  (MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1) =
                  (MvPolynomial.X 0 ^ e 0 *
                    MvPolynomial.X 1 ^ e 1 : MvPolynomial (Fin 2) K[X]) := by
                simp
              rw [← hmap, polyEndHom_map_algebraMap]
              simp only [smul_tmul', smul_eq_mul, mul_one, smul_tmul]
        | add x y hx hy => rw [map_add, map_add, hx, hy]
      map_add' := fun x y ↦ map_add _ x y
      map_smul' := fun r x ↦ map_smul _ r x }

theorem polyModTwoEquiv_single (j m : ℕ) (y : M) :
    polyModTwoEquiv K M (PolynomialModule.single K j (PolynomialModule.single K m y)) =
      (MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ m) ⊗ₜ[K] y := by
  dsimp only [polyModTwoEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [evalPolyEnd_single, evalOnePolyAt_single, ← map_pow,
    ← mul_apply_eq_comp, ← map_mul]
  have hmap : MvPolynomial.map (algebraMap K K[X])
      (MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ m) =
      (MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ m : MvPolynomial (Fin 2) K[X]) := by simp
  rw [← hmap, polyEndHom_map_algebraMap, smul_tmul', smul_eq_mul, mul_one]

theorem polyModTwoEquiv_map_shiftMul (P : PolynomialModule K (PolynomialModule K M)) :
    polyModTwoEquiv K M (PolynomialModule.map K (shiftMul K M) P) =
      polyEndHom K M (Fin 2) (MvPolynomial.C Polynomial.X + MvPolynomial.X 1)
        (polyModTwoEquiv K M P) := by
  induction P using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single j Q =>
    dsimp only [polyModTwoEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [PolynomialModule.map_single, evalPolyEnd_single,
      evalPolyEnd_single, evalOnePolyAt_shiftMul, ← map_pow, ← mul_apply_eq_comp,
      ← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_comm]

theorem polyModTwoEquiv_symm_polyEndHom_shift (v : MvPolynomial (Fin 2) K ⊗[K] M) :
    (polyModTwoEquiv K M).symm
        (polyEndHom K M (Fin 2) (MvPolynomial.C Polynomial.X + MvPolynomial.X 1) v) =
      PolynomialModule.map K (shiftMul K M) ((polyModTwoEquiv K M).symm v) := by
  apply (polyModTwoEquiv K M).injective
  rw [LinearEquiv.apply_symm_apply, polyModTwoEquiv_map_shiftMul, LinearEquiv.apply_symm_apply]

/-- Linear evaluation map `f ↦ f b` on `ConformalLinearMap K M₁ M`. -/
@[expose] def chomEvalAt {M₁ : Type*} [AddCommGroup M₁] [Module K M₁] [Module K[X] M₁]
    [IsScalarTower K K[X] M₁] (b : M₁) :
    ConformalLinearMap K M₁ M →ₗ[K] PolynomialModule K M where
  toFun f := f b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem chomEvalAt_apply {M₁ : Type*} [AddCommGroup M₁] [Module K M₁] [Module K[X] M₁]
    [IsScalarTower K K[X] M₁] (b : M₁) (f : ConformalLinearMap K M₁ M) :
    chomEvalAt K M b f = f b := rfl

/-- Construct a conformal polynomial `PolynomialModule K (ConformalLinearMap K M₁ M)` from a
two-variable specification `G : M₁ →ₗ[K] (MvPolynomial (Fin 2) K ⊗[K] M)` satisfying
`G (∂ b) = (∂ + X 1) G b`. -/
def ofMvTwoConformal {M₁ : Type*} [AddCommGroup M₁] [Module K M₁] [Module K[X] M₁]
    [IsScalarTower K K[X] M₁] [Module.Finite K[X] M₁]
    (G : M₁ →ₗ[K] (MvPolynomial (Fin 2) K ⊗[K] M))
    (hG : ∀ b : M₁, G ((Polynomial.X : K[X]) • b) =
      polyEndHom K M (Fin 2) (MvPolynomial.C Polynomial.X + MvPolynomial.X 1) (G b)) :
    PolynomialModule K (ConformalLinearMap K M₁ M) :=
  ConformalLinearMap.ofConformalPolyCoeff
    ((polyModTwoEquiv K M).symm.toLinearMap.comp G)
    (fun b ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [hG b, polyModTwoEquiv_symm_polyEndHom_shift])

private lemma polyMod_eq_sum_single {N : Type*} [AddCommGroup N] [Module K N]
    (P : PolynomialModule K N) :
    P = ∑ j ∈ P.coeff.support, PolynomialModule.single K j (P.coeff j) := by
  induction P using PolynomialModule.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [PolynomialModule.coeff_add, Finsupp.add_apply, PolynomialModule.single_add]
    rw [Finset.sum_subset (Finsupp.support_add (g₁ := x.coeff) (g₂ := y.coeff))
      (fun j _ hj ↦ by
        rw [Finsupp.notMem_support_iff] at hj
        rw [← PolynomialModule.single_add, ← Finsupp.add_apply, hj, PolynomialModule.single_zero])]
    rw [Finset.sum_add_distrib]
    have hx' :
        ∑ j ∈ x.coeff.support ∪ y.coeff.support, PolynomialModule.single K j (x.coeff j) = x := by
      rw [← Finset.sum_subset Finset.subset_union_left (fun j _ hj ↦ by
        rw [Finsupp.notMem_support_iff] at hj; rw [hj, PolynomialModule.single_zero])]
      exact hx.symm
    have hy' :
        ∑ j ∈ x.coeff.support ∪ y.coeff.support, PolynomialModule.single K j (y.coeff j) = y := by
      rw [← Finset.sum_subset Finset.subset_union_right (fun j _ hj ↦ by
        rw [Finsupp.notMem_support_iff] at hj; rw [hj, PolynomialModule.single_zero])]
      exact hy.symm
    rw [hx', hy']
  | single k n =>
    by_cases hn : n = 0
    · subst hn; simp
    · have hsupp : (PolynomialModule.single K k n).coeff.support = {k} := by
        ext j
        simp [PolynomialModule.coeff_single, hn]
      rw [hsupp, Finset.sum_singleton, PolynomialModule.coeff_single, Finsupp.single_eq_same]

theorem evalMapAt_ofMvTwoConformal_base {M₁ : Type*} [AddCommGroup M₁] [Module K M₁]
    [Module K[X] M₁] [IsScalarTower K K[X] M₁] [Module.Finite K[X] M₁]
    (G : M₁ →ₗ[K] (MvPolynomial (Fin 2) K ⊗[K] M))
    (hG : ∀ b : M₁, G ((Polynomial.X : K[X]) • b) =
      polyEndHom K M (Fin 2) (MvPolynomial.C Polynomial.X + MvPolynomial.X 1) (G b))
    (b : M₁) :
    evalMapAt K M (Fin 2) (MvPolynomial.X 1) (chomEvalAt K M b)
        (evalOnePolyAt K (ConformalLinearMap K M₁ M) (Fin 2) (MvPolynomial.X 0)
          (ofMvTwoConformal K M G hG)) =
      G b := by
  let F := ofMvTwoConformal K M G hG
  have hF : F = ∑ j ∈ F.coeff.support, PolynomialModule.single K j (F.coeff j) :=
    polyMod_eq_sum_single K F
  have hterm : ∀ j : ℕ,
      evalMapAt K M (Fin 2) (MvPolynomial.X 1) (chomEvalAt K M b)
          (evalOnePolyAt K (ConformalLinearMap K M₁ M) (Fin 2) (MvPolynomial.X 0)
            (PolynomialModule.single K j (F.coeff j))) =
        polyModTwoEquiv K M
          (PolynomialModule.single K j (((polyModTwoEquiv K M).symm (G b)).coeff j)) := by
    intro j
    rw [evalOnePolyAt_single]
    have hmap : MvPolynomial.map (algebraMap K K[X]) (MvPolynomial.X 0 ^ j) =
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) K[X]) ^ j := by simp
    rw [← hmap, polyEndHom_map_algebraMap, smul_tmul', smul_eq_mul, mul_one, evalMapAt_tmul,
      chomEvalAt_apply]
    have hcoeff : (F.coeff j) b = ((polyModTwoEquiv K M).symm (G b)).coeff j :=
      ConformalLinearMap.ofConformalPolyCoeff_coeff _ _ j b
    rw [hcoeff]
    set Q := ((polyModTwoEquiv K M).symm (G b)).coeff j
    have hQ : Q = ∑ m ∈ Q.coeff.support, PolynomialModule.single K m (Q.coeff m) :=
      polyMod_eq_sum_single K Q
    have hsing : PolynomialModule.single K j Q =
        ∑ m ∈ Q.coeff.support,
          PolynomialModule.single K j (PolynomialModule.single K m (Q.coeff m)) := by
      conv_lhs => rw [hQ]
      induction Q.coeff.support using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, PolynomialModule.single_add, ih]
    conv_lhs => rw [hQ]
    rw [hsing]
    simp only [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [evalOnePolyAt_single, polyModTwoEquiv_single]
    have hmap1 : MvPolynomial.map (algebraMap K K[X]) (MvPolynomial.X 1 ^ m) =
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) K[X]) ^ m := by simp
    rw [← hmap1, polyEndHom_map_algebraMap, smul_tmul', smul_eq_mul, mul_one, smul_tmul',
      smul_eq_mul]
  calc
    evalMapAt K M (Fin 2) (MvPolynomial.X 1) (chomEvalAt K M b)
        (evalOnePolyAt K (ConformalLinearMap K M₁ M) (Fin 2) (MvPolynomial.X 0) F)
      = ∑ j ∈ F.coeff.support,
          evalMapAt K M (Fin 2) (MvPolynomial.X 1) (chomEvalAt K M b)
            (evalOnePolyAt K (ConformalLinearMap K M₁ M) (Fin 2) (MvPolynomial.X 0)
              (PolynomialModule.single K j (F.coeff j))) := by
        conv_lhs => rw [hF]
        simp only [map_sum]
    _ = ∑ j ∈ F.coeff.support,
          polyModTwoEquiv K M
            (PolynomialModule.single K j (((polyModTwoEquiv K M).symm (G b)).coeff j)) := by
        refine Finset.sum_congr rfl fun j _ ↦ hterm j
    _ = polyModTwoEquiv K M
          (∑ j ∈ F.coeff.support,
            PolynomialModule.single K j (((polyModTwoEquiv K M).symm (G b)).coeff j)) := by
        rw [map_sum]
    _ = G b := by
        have hsupp : (((polyModTwoEquiv K M).symm (G b)).coeff.support) ⊆ F.coeff.support := by
          intro j hj
          rw [Finsupp.mem_support_iff] at hj ⊢
          intro h0
          apply hj
          have hcoeff := ConformalLinearMap.ofConformalPolyCoeff_coeff
            ((polyModTwoEquiv K M).symm.toLinearMap.comp G)
            (fun x ↦ by
              simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
              rw [hG x, polyModTwoEquiv_symm_polyEndHom_shift]) j b
          change (F.coeff j) b = ((polyModTwoEquiv K M).symm (G b)).coeff j at hcoeff
          rw [h0, ConformalLinearMap.zero_apply] at hcoeff
          exact hcoeff.symm
        have hsum :
            ∑ j ∈ F.coeff.support,
              PolynomialModule.single K j (((polyModTwoEquiv K M).symm (G b)).coeff j) =
            ((polyModTwoEquiv K M).symm (G b)) := by
          rw [← Finset.sum_subset hsupp (fun j _ hj ↦ by
            rw [Finsupp.notMem_support_iff] at hj
            simp [hj])]
          exact (polyMod_eq_sum_single K ((polyModTwoEquiv K M).symm (G b))).symm
        rw [hsum, LinearEquiv.apply_symm_apply]

theorem evalMapAt_ofMvTwoConformal {M₁ : Type*} [AddCommGroup M₁] [Module K M₁]
    [Module K[X] M₁] [IsScalarTower K K[X] M₁] [Module.Finite K[X] M₁]
    {σ : Type*} (G : M₁ →ₗ[K] (MvPolynomial (Fin 2) K ⊗[K] M))
    (hG : ∀ b : M₁, G ((Polynomial.X : K[X]) • b) =
      polyEndHom K M (Fin 2) (MvPolynomial.C Polynomial.X + MvPolynomial.X 1) (G b))
    (p q : MvPolynomial σ K[X]) (hq : substPartial K (-p) q = q) (b : M₁) :
    evalMapAt K M σ p (chomEvalAt K M b)
        (evalOnePolyAt K (ConformalLinearMap K M₁ M) σ q (ofMvTwoConformal K M G hG)) =
      polySubst K M (fun i : Fin 2 ↦ if i = 0 then q else p) (G b) := by
  let g : Fin 2 → MvPolynomial σ K[X] := fun i ↦ if i = 0 then q else p
  have hanti : ∀ f : ConformalLinearMap K M₁ M,
      chomEvalAt K M b ((Polynomial.X : K[X]) • f) =
        -((Polynomial.X : K[X]) • chomEvalAt K M b f) := fun f ↦ f.partial_smul_apply b
  have hid := polySubst_evalMapAt_evalOnePolyAt_anticonformal_eq K g
    (MvPolynomial.X 1) (MvPolynomial.X 0) p q (chomEvalAt K M b) hanti
    (by simp [g]) (by simp only [substPartial_X, polySubstAlg_X, g]; simp [hq])
    (ofMvTwoConformal K M G hG)
  rw [evalMapAt_ofMvTwoConformal_base K M G hG b] at hid
  exact hid.symm

theorem evalOnePolyAt_poly_smul {σ : Type*} (p : MvPolynomial σ K[X]) (f : K[X])
    (P : PolynomialModule K M) :
    evalOnePolyAt K M σ p (f • P) =
      polyEndHom K M σ (Polynomial.aeval p f) (evalOnePolyAt K M σ p P) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ =>
    simp only [add_smul, map_add, h₁, h₂, LinearMap.add_apply]
  | monomial n r =>
    have hpow : ∀ (k : ℕ) (Q : PolynomialModule K M),
        evalOnePolyAt K M σ p ((Polynomial.X : K[X]) ^ k • Q) =
          polyEndHom K M σ (p ^ k) (evalOnePolyAt K M σ p Q) := by
      intro k Q
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_smul, evalOnePolyAt_X_smul, ih, pow_succ', map_mul,
          mul_apply_eq_comp]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_eq_algebraMap, mul_smul,
      IsScalarTower.algebraMap_smul, map_smul, hpow]
    simp only [map_mul, map_pow, Polynomial.aeval_X, AlgHom.commutes, Module.algebraMap_end_apply,
      mul_apply_eq_comp]

theorem evalOnePolyAt_aeval_shiftMul {σ : Type*} (p : MvPolynomial σ K[X]) (f : K[X])
    (P : PolynomialModule K M) :
    evalOnePolyAt K M σ p (Polynomial.aeval (shiftMul K M) f P) =
      polyEndHom K M σ (Polynomial.aeval (MvPolynomial.C Polynomial.X + p) f)
        (evalOnePolyAt K M σ p P) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | monomial n r =>
    have hpow : ∀ (k : ℕ) (Q : PolynomialModule K M),
        evalOnePolyAt K M σ p ((shiftMul K M ^ k) Q) =
          polyEndHom K M σ ((MvPolynomial.C Polynomial.X + p) ^ k)
            (evalOnePolyAt K M σ p Q) := by
      intro k Q
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, evalOnePolyAt_shiftMul, ih, pow_succ', map_mul,
          mul_apply_eq_comp]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_eq_algebraMap, map_mul,
      mul_apply_eq_comp, map_pow, Polynomial.aeval_X, AlgHom.commutes,
      Module.algebraMap_end_apply, map_smul, hpow]
    simp only [map_mul, map_pow, Polynomial.aeval_X, AlgHom.commutes, Module.algebraMap_end_apply,
      mul_apply_eq_comp]

end TwoVarPoly

section ExamplesAlgebra

/-- The free rank-one $K[\partial]$-module $K[\partial]a \cong K[X]$ underlying Example 3.2
(Example 3.2, `main.tex:251`). -/
abbrev RankOneLeftSymm (K : Type*) [CommRing K] := K[X]

/-- Generator product $1_\lambda 1 = (\partial + \lambda + c) \cdot 1$ for `RankOneLeftSymm`. -/
@[expose] def rankOneGenProd (K : Type*) [CommRing K] (c : K) :
    PolynomialModule K (RankOneLeftSymm K) :=
  PolynomialModule.single K 0 (Polynomial.X + Polynomial.C c) + PolynomialModule.single K 1 1

theorem rankOneGenProd_def (K : Type*) [CommRing K] (c : K) :
    rankOneGenProd K c =
      PolynomialModule.single K 0 (Polynomial.X + Polynomial.C c) +
        PolynomialModule.single K 1 1 := rfl

/-- The $K$-bilinear $\lambda$-product on `RankOneLeftSymm K` extending
$1_\lambda 1 = (\partial + \lambda + c) \cdot 1$ by conformal sesquilinearity. -/
@[expose] def rankOneLprod (K : Type*) [CommRing K] (c : K) :
    RankOneLeftSymm K →ₗ[K] RankOneLeftSymm K →ₗ[K] PolynomialModule K (RankOneLeftSymm K) :=
  LinearMap.mk₂ K
    (fun p q ↦ (p.comp (-Polynomial.X)) •
      Polynomial.aeval (shiftMul K (RankOneLeftSymm K)) q (rankOneGenProd K c))
    (fun p₁ p₂ q ↦ by rw [Polynomial.add_comp, add_smul])
    (fun r p q ↦ by
      rw [Polynomial.smul_eq_C_mul, Polynomial.mul_comp, Polynomial.C_comp,
        ← Polynomial.smul_eq_C_mul, smul_assoc])
    (fun p q₁ q₂ ↦ by rw [map_add, LinearMap.add_apply, smul_add])
    (fun r p q ↦ by rw [map_smul, LinearMap.smul_apply, smul_comm])

@[simp]
theorem rankOneLprod_apply (K : Type*) [CommRing K] (c : K) (p q : RankOneLeftSymm K) :
    rankOneLprod K c p q =
      (p.comp (-Polynomial.X)) •
        Polynomial.aeval (shiftMul K (RankOneLeftSymm K)) q (rankOneGenProd K c) := rfl

private lemma evalOnePolyAt_rankOneLprod {σ : Type*} (K : Type*) [CommRing K] (c : K)
    (ξ : MvPolynomial σ K[X]) (p q : RankOneLeftSymm K) :
    evalOnePolyAt K (RankOneLeftSymm K) σ ξ (rankOneLprod K c p q) =
      polyEndHom K (RankOneLeftSymm K) σ
        (Polynomial.aeval (-ξ) p * Polynomial.aeval (MvPolynomial.C Polynomial.X + ξ) q *
          (MvPolynomial.C Polynomial.X + ξ + MvPolynomial.C (Polynomial.C c)))
        (1 ⊗ₜ[K] (1 : RankOneLeftSymm K)) := by
  have hgen :
      evalOnePolyAt K (RankOneLeftSymm K) σ ξ (rankOneGenProd K c) =
        polyEndHom K (RankOneLeftSymm K) σ
          (MvPolynomial.C Polynomial.X + ξ + MvPolynomial.C (Polynomial.C c))
          (1 ⊗ₜ[K] (1 : RankOneLeftSymm K)) := by
    simp only [rankOneGenProd, map_add, evalOnePolyAt_single, pow_zero, pow_one, map_one,
      one_apply_eq_self, polyEndHom_C_tmul, smul_eq_mul, mul_one, LinearMap.add_apply]
    rw [tmul_add]
    abel
  rw [rankOneLprod_apply, evalOnePolyAt_poly_smul, evalOnePolyAt_aeval_shiftMul, hgen,
    Polynomial.aeval_comp, Polynomial.aeval_neg, Polynomial.aeval_X, ← mul_apply_eq_comp,
    ← mul_apply_eq_comp, ← map_mul, ← map_mul]

private lemma substPartial_aeval {σ : Type*} (K : Type*) [CommRing K]
    (ξ η : MvPolynomial σ K[X]) (p : K[X]) :
    substPartial K ξ (Polynomial.aeval η p) = Polynomial.aeval (substPartial K ξ η) p := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | monomial n c => simp [Polynomial.C_eq_algebraMap]

/-- Example 3.2 (`main.tex:251`): the rank-one free $K[\partial]$-module $K[\partial]a$ with
$a_\lambda a = (\partial + \lambda + c)a$ is a left-symmetric conformal algebra. -/
@[expose, instance_reducible]
def rankOneLeftSymmAlg (K : Type*) [CommRing K] (c : K) :
    LeftSymmetricConformalAlgebra K (RankOneLeftSymm K) where
  lprod := rankOneLprod K c
  lprod_partial_left p q := by
    simp only [rankOneLprod_apply, smul_eq_mul, Polynomial.mul_comp, Polynomial.X_comp,
      neg_mul, neg_smul, mul_smul]
  lprod_partial_right p q := by
    simp only [rankOneLprod_apply, smul_eq_mul, map_mul, Polynomial.aeval_X,
      mul_apply_eq_comp, shiftMul_smul]
  lprod_assoc_symm p q r := by
    have hanti : ∀ s : RankOneLeftSymm K,
        (rankOneLprod K c).flip r ((Polynomial.X : K[X]) • s) =
          -((Polynomial.X : K[X]) • (rankOneLprod K c).flip r s) := by
      intro s
      simp only [LinearMap.flip_apply, rankOneLprod_apply, smul_eq_mul, Polynomial.mul_comp,
        Polynomial.X_comp, neg_mul, neg_smul, mul_smul]
    have hconf : ∀ t s : RankOneLeftSymm K,
        rankOneLprod K c t ((Polynomial.X : K[X]) • s) = shiftMul _ _ (rankOneLprod K c t s) := by
      intro t s
      simp only [rankOneLprod_apply, smul_eq_mul, map_mul, Polynomial.aeval_X,
        mul_apply_eq_comp, shiftMul_smul]
    have ht1 :
        evalMapAt K (RankOneLeftSymm K) (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
            ((rankOneLprod K c).flip r)
            (evalOnePolyAt K (RankOneLeftSymm K) (Fin 2) (MvPolynomial.X 0)
              (rankOneLprod K c p q)) =
          polyEndHom K (RankOneLeftSymm K) (Fin 2)
            (Polynomial.aeval (-MvPolynomial.X 0) p * Polynomial.aeval (-MvPolynomial.X 1) q *
              Polynomial.aeval
                (MvPolynomial.C Polynomial.X + MvPolynomial.X 0 + MvPolynomial.X 1) r *
              (-MvPolynomial.X 1 + MvPolynomial.C (Polynomial.C c)) *
              (MvPolynomial.C Polynomial.X + MvPolynomial.X 0 + MvPolynomial.X 1 +
                MvPolynomial.C (Polynomial.C c)))
            (1 ⊗ₜ[K] (1 : RankOneLeftSymm K)) := by
      rw [evalOnePolyAt_rankOneLprod, evalMapAt_polyEndHom_of_anticonformal K _ _ hanti,
        evalMapAt_one_tmul]
      change polyEndHom _ _ _ _ (evalOnePolyAt _ _ _ _ (rankOneLprod K c 1 r)) = _
      rw [evalOnePolyAt_rankOneLprod, ← mul_apply_eq_comp, ← map_mul]
      congr 2
      simp only [map_mul, map_add, map_neg, substPartial_aeval, substPartial_C, substPartial_X,
        Polynomial.aeval_X, Polynomial.aeval_one, one_mul]
      simp only [Polynomial.C_eq_algebraMap, AlgHom.commutes,
        IsScalarTower.algebraMap_apply K K[X] (MvPolynomial (Fin 2) K[X]),
        MvPolynomial.algebraMap_eq]
      ring
    have ht2 :
        evalMapAt K (RankOneLeftSymm K) (Fin 2) (MvPolynomial.X 0) (rankOneLprod K c p)
            (evalOnePolyAt K (RankOneLeftSymm K) (Fin 2) (MvPolynomial.X 1)
              (rankOneLprod K c q r)) =
          polyEndHom K (RankOneLeftSymm K) (Fin 2)
            (Polynomial.aeval (-MvPolynomial.X 0) p * Polynomial.aeval (-MvPolynomial.X 1) q *
              Polynomial.aeval
                (MvPolynomial.C Polynomial.X + MvPolynomial.X 0 + MvPolynomial.X 1) r *
              (MvPolynomial.C Polynomial.X + MvPolynomial.X 0 + MvPolynomial.C (Polynomial.C c)) *
              (MvPolynomial.C Polynomial.X + MvPolynomial.X 0 + MvPolynomial.X 1 +
                MvPolynomial.C (Polynomial.C c)))
            (1 ⊗ₜ[K] (1 : RankOneLeftSymm K)) := by
      rw [evalOnePolyAt_rankOneLprod, evalMapAt_polyEndHom_of_conformal K _ _ (hconf p),
        evalMapAt_one_tmul, evalOnePolyAt_rankOneLprod, ← mul_apply_eq_comp, ← map_mul]
      congr 2
      simp only [map_mul, map_add, map_neg, substPartial_aeval, substPartial_C, substPartial_X,
        Polynomial.aeval_X, Polynomial.aeval_one, mul_one]
      simp only [Polynomial.C_eq_algebraMap, AlgHom.commutes,
        IsScalarTower.algebraMap_apply K K[X] (MvPolynomial (Fin 2) K[X]),
        MvPolynomial.algebraMap_eq]
      ring
    have ht3 :
        evalMapAt K (RankOneLeftSymm K) (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
            ((rankOneLprod K c).flip r)
            (evalOnePolyAt K (RankOneLeftSymm K) (Fin 2) (MvPolynomial.X 1)
              (rankOneLprod K c q p)) =
          polyEndHom K (RankOneLeftSymm K) (Fin 2)
            (Polynomial.aeval (-MvPolynomial.X 1) q * Polynomial.aeval (-MvPolynomial.X 0) p *
              Polynomial.aeval
                (MvPolynomial.C Polynomial.X + MvPolynomial.X 0 + MvPolynomial.X 1) r *
              (-MvPolynomial.X 0 + MvPolynomial.C (Polynomial.C c)) *
              (MvPolynomial.C Polynomial.X + MvPolynomial.X 0 + MvPolynomial.X 1 +
                MvPolynomial.C (Polynomial.C c)))
            (1 ⊗ₜ[K] (1 : RankOneLeftSymm K)) := by
      rw [evalOnePolyAt_rankOneLprod, evalMapAt_polyEndHom_of_anticonformal K _ _ hanti,
        evalMapAt_one_tmul]
      change polyEndHom _ _ _ _ (evalOnePolyAt _ _ _ _ (rankOneLprod K c 1 r)) = _
      rw [evalOnePolyAt_rankOneLprod, ← mul_apply_eq_comp, ← map_mul]
      congr 2
      simp only [map_mul, map_add, map_neg, substPartial_aeval, substPartial_C, substPartial_X,
        Polynomial.aeval_X, Polynomial.aeval_one, one_mul]
      simp only [Polynomial.C_eq_algebraMap, AlgHom.commutes,
        IsScalarTower.algebraMap_apply K K[X] (MvPolynomial (Fin 2) K[X]),
        MvPolynomial.algebraMap_eq]
      ring
    have ht4 :
        evalMapAt K (RankOneLeftSymm K) (Fin 2) (MvPolynomial.X 1) (rankOneLprod K c q)
            (evalOnePolyAt K (RankOneLeftSymm K) (Fin 2) (MvPolynomial.X 0)
              (rankOneLprod K c p r)) =
          polyEndHom K (RankOneLeftSymm K) (Fin 2)
            (Polynomial.aeval (-MvPolynomial.X 1) q * Polynomial.aeval (-MvPolynomial.X 0) p *
              Polynomial.aeval
                (MvPolynomial.C Polynomial.X + MvPolynomial.X 0 + MvPolynomial.X 1) r *
              (MvPolynomial.C Polynomial.X + MvPolynomial.X 1 + MvPolynomial.C (Polynomial.C c)) *
              (MvPolynomial.C Polynomial.X + MvPolynomial.X 0 + MvPolynomial.X 1 +
                MvPolynomial.C (Polynomial.C c)))
            (1 ⊗ₜ[K] (1 : RankOneLeftSymm K)) := by
      rw [evalOnePolyAt_rankOneLprod, evalMapAt_polyEndHom_of_conformal K _ _ (hconf q),
        evalMapAt_one_tmul, evalOnePolyAt_rankOneLprod, ← mul_apply_eq_comp, ← map_mul]
      congr 2
      simp only [map_mul, map_add, map_neg, substPartial_aeval, substPartial_C, substPartial_X,
        Polynomial.aeval_X, Polynomial.aeval_one, mul_one]
      simp only [Polynomial.C_eq_algebraMap, AlgHom.commutes,
        IsScalarTower.algebraMap_apply K K[X] (MvPolynomial (Fin 2) K[X]),
        MvPolynomial.algebraMap_eq]
      ring
    rw [ht1, ht2, ht3, ht4, ← LinearMap.sub_apply, ← LinearMap.sub_apply, ← map_sub, ← map_sub]
    congr 2
    ring

/-- Underlying $K[\partial]$-module $\mathrm{Cur}\,A_0 = K[X] \otimes_K A_0$ of the current
left-symmetric conformal algebra (Example 3.3). -/
@[ext]
structure CurrentLeftSymm (K A₀ : Type*) [CommRing K] [AddCommGroup A₀] [Module K A₀] where
  /-- Underlying tensor element in `K[X] ⊗[K] A₀`. -/
  val : K[X] ⊗[K] A₀

namespace CurrentLeftSymm

section Instances

variable {K A₀ : Type*} [CommRing K] [AddCommGroup A₀] [Module K A₀]

instance : Zero (CurrentLeftSymm K A₀) := ⟨⟨0⟩⟩
instance : Inhabited (CurrentLeftSymm K A₀) := ⟨⟨0⟩⟩
instance : Add (CurrentLeftSymm K A₀) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance : Neg (CurrentLeftSymm K A₀) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance : Sub (CurrentLeftSymm K A₀) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance : SMul ℕ (CurrentLeftSymm K A₀) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance : SMul ℤ (CurrentLeftSymm K A₀) := ⟨fun z x ↦ ⟨z • x.val⟩⟩
instance : SMul K (CurrentLeftSymm K A₀) := ⟨fun r x ↦ ⟨r • x.val⟩⟩
instance : SMul K[X] (CurrentLeftSymm K A₀) := ⟨fun p x ↦ ⟨p • x.val⟩⟩

@[simp] theorem zero_val : (0 : CurrentLeftSymm K A₀).val = 0 := rfl
@[simp] theorem add_val (x y : CurrentLeftSymm K A₀) : (x + y).val = x.val + y.val := rfl
@[simp] theorem neg_val (x : CurrentLeftSymm K A₀) : (-x).val = -x.val := rfl
@[simp] theorem sub_val (x y : CurrentLeftSymm K A₀) : (x - y).val = x.val - y.val := rfl
@[simp] theorem smul_val (r : K) (x : CurrentLeftSymm K A₀) : (r • x).val = r • x.val := rfl
@[simp] theorem poly_smul_val (p : K[X]) (x : CurrentLeftSymm K A₀) :
    (p • x).val = p • x.val := rfl

instance instAddCommGroup : AddCommGroup (CurrentLeftSymm K A₀) :=
  Function.Injective.addCommGroup CurrentLeftSymm.val
    (fun x y h ↦ by cases x; cases y; cases h; rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleK : Module K (CurrentLeftSymm K A₀) where
  one_smul x := by ext; exact one_smul _ _
  mul_smul r s x := by ext; exact mul_smul _ _ _
  smul_zero r := by ext; exact smul_zero _
  smul_add r x y := by ext; exact smul_add _ _ _
  add_smul r s x := by ext; exact add_smul _ _ _
  zero_smul x := by ext; exact zero_smul _ _

instance instModulePoly : Module K[X] (CurrentLeftSymm K A₀) where
  one_smul x := by ext; exact one_smul _ _
  mul_smul p q x := by ext; exact mul_smul _ _ _
  smul_zero p := by ext; exact smul_zero _
  smul_add p x y := by ext; exact smul_add _ _ _
  add_smul p q x := by ext; exact add_smul _ _ _
  zero_smul x := by ext; exact zero_smul _ _

instance instIsScalarTower : IsScalarTower K K[X] (CurrentLeftSymm K A₀) where
  smul_assoc r p x := by ext; exact smul_assoc _ _ _

end Instances

/-- Canonical $K[\partial]$-linear equivalence `CurrentLeftSymm K A₀ ≃ₗ[K[X]] (K[X] ⊗[K] A₀)`. -/
@[expose] def equiv (K A₀ : Type*) [CommRing K] [AddCommGroup A₀] [Module K A₀] :
    CurrentLeftSymm K A₀ ≃ₗ[K[X]] (K[X] ⊗[K] A₀) where
  toFun x := x.val
  invFun t := ⟨t⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section API

variable {K A₀ : Type*} [CommRing K] [AddCommGroup A₀] [Module K A₀]

@[simp] theorem equiv_apply (x : CurrentLeftSymm K A₀) : equiv K A₀ x = x.val := rfl
@[simp] theorem equiv_symm_apply (t : K[X] ⊗[K] A₀) : (equiv K A₀).symm t = ⟨t⟩ := rfl

/-- Pure tensor element `⟨p ⊗ₜ[K] a⟩` in `CurrentLeftSymm K A₀`. -/
@[expose] def tmul (p : K[X]) (a : A₀) : CurrentLeftSymm K A₀ := ⟨p ⊗ₜ[K] a⟩

@[simp] theorem tmul_val (p : K[X]) (a : A₀) :
    (tmul p a : CurrentLeftSymm K A₀).val = p ⊗ₜ[K] a := rfl

@[simp] theorem smul_tmul (p q : K[X]) (a : A₀) :
    p • (tmul q a : CurrentLeftSymm K A₀) = tmul (p * q) a := by
  ext; exact TensorProduct.smul_tmul' p q a

@[elab_as_elim]
theorem induction_on {motive : CurrentLeftSymm K A₀ → Prop}
    (x : CurrentLeftSymm K A₀)
    (tmul : ∀ (p : K[X]) (a : A₀), motive (CurrentLeftSymm.tmul p a))
    (add : ∀ x y : CurrentLeftSymm K A₀, motive x → motive y → motive (x + y)) :
    motive x := by
  rcases x with ⟨t⟩
  induction t using TensorProduct.inductionOn with
  | tmul p a => exact tmul p a
  | add t₁ t₂ h₁ h₂ => exact add ⟨t₁⟩ ⟨t₂⟩ h₁ h₂

end API

end CurrentLeftSymm

/-- The $K$-bilinear $\lambda$-product on `CurrentLeftSymm K A₀` extending
$(1 \otimes a)_\lambda (1 \otimes b) = 1 \otimes (a \cdot b)$ by conformal sesquilinearity,
for any `LeftPreLieAlgebra K A₀`. -/
@[expose]
def currentLprod (K A₀ : Type*) [CommRing K] [LeftPreLieRing A₀] [LeftPreLieAlgebra K A₀] :
    CurrentLeftSymm K A₀ →ₗ[K] CurrentLeftSymm K A₀ →ₗ[K]
      PolynomialModule K (CurrentLeftSymm K A₀) :=
  let eqK := (CurrentLeftSymm.equiv K A₀).toLinearMap.restrictScalars K
  let inner (p : K[X]) (a : A₀) :
      CurrentLeftSymm K A₀ →ₗ[K] PolynomialModule K (CurrentLeftSymm K A₀) :=
    (TensorProduct.lift <| LinearMap.mk₂ K
      (fun (q : K[X]) (b : A₀) ↦
        (p.comp (-Polynomial.X)) •
          Polynomial.aeval (shiftMul K (CurrentLeftSymm K A₀)) q
            (PolynomialModule.single K 0 (CurrentLeftSymm.tmul 1 (a * b))))
      (fun _ _ _ ↦ by rw [map_add, LinearMap.add_apply, smul_add])
      (fun _ _ _ ↦ by rw [map_smul, LinearMap.smul_apply, smul_comm])
      (fun _ b₁ b₂ ↦ by
        rw [mul_add]
        have hadd : (CurrentLeftSymm.tmul (1 : K[X]) (a * b₁ + a * b₂) :
            CurrentLeftSymm K A₀) =
            CurrentLeftSymm.tmul 1 (a * b₁) + CurrentLeftSymm.tmul 1 (a * b₂) := by
          ext; simp [tmul_add]
        rw [hadd, PolynomialModule.single_add, map_add, smul_add])
      (fun r _ b ↦ by
        have hsmul : (CurrentLeftSymm.tmul (1 : K[X]) (a * (r • b)) :
            CurrentLeftSymm K A₀) =
            r • CurrentLeftSymm.tmul 1 (a * b) := by
          ext; simp [mul_smul_comm, tmul_smul]
        rw [hsmul, PolynomialModule.single_smul, map_smul, smul_comm])).comp eqK
  have hinner : ∀ (p : K[X]) (a : A₀) (q : K[X]) (b : A₀),
      inner p a (CurrentLeftSymm.tmul q b) =
        (p.comp (-Polynomial.X)) •
          Polynomial.aeval (shiftMul K (CurrentLeftSymm K A₀)) q
            (PolynomialModule.single K 0 (CurrentLeftSymm.tmul 1 (a * b))) := by
    intro p a q b
    dsimp only [inner, LinearMap.comp_apply, eqK, LinearMap.coe_restrictScalars,
      LinearEquiv.coe_coe, CurrentLeftSymm.equiv_apply, CurrentLeftSymm.tmul_val]
    rw [TensorProduct.lift.tmul, LinearMap.mk₂_apply]
  (TensorProduct.lift <| LinearMap.mk₂ K inner
    (fun p₁ p₂ a ↦ LinearMap.ext fun y ↦ by
      induction y using CurrentLeftSymm.induction_on with
      | tmul q b => simp [hinner, Polynomial.add_comp, add_smul]
      | add y₁ y₂ hy₁ hy₂ => simp only [map_add, LinearMap.add_apply, hy₁, hy₂])
    (fun r p a ↦ LinearMap.ext fun y ↦ by
      induction y using CurrentLeftSymm.induction_on with
      | tmul q b =>
        simp only [LinearMap.smul_apply, hinner]
        rw [Polynomial.smul_eq_C_mul, Polynomial.mul_comp, Polynomial.C_comp,
          ← Polynomial.smul_eq_C_mul, smul_assoc]
      | add y₁ y₂ hy₁ hy₂ =>
        simp only [map_add, LinearMap.smul_apply, hy₁, hy₂])
    (fun p a₁ a₂ ↦ LinearMap.ext fun y ↦ by
      induction y using CurrentLeftSymm.induction_on with
      | tmul q b =>
        have hadd : (CurrentLeftSymm.tmul (1 : K[X]) ((a₁ + a₂) * b) :
            CurrentLeftSymm K A₀) =
            CurrentLeftSymm.tmul 1 (a₁ * b) + CurrentLeftSymm.tmul 1 (a₂ * b) := by
          ext; simp [add_mul, tmul_add]
        simp only [LinearMap.add_apply, hinner, hadd, PolynomialModule.single_add, map_add,
          smul_add]
      | add y₁ y₂ hy₁ hy₂ =>
        simp only [map_add, LinearMap.add_apply, hy₁, hy₂])
    (fun r p a ↦ LinearMap.ext fun y ↦ by
      induction y using CurrentLeftSymm.induction_on with
      | tmul q b =>
        have hsmul : (CurrentLeftSymm.tmul (1 : K[X]) ((r • a) * b) :
            CurrentLeftSymm K A₀) =
            r • CurrentLeftSymm.tmul 1 (a * b) := by
          ext; simp [smul_mul_assoc, tmul_smul]
        rw [LinearMap.smul_apply, hinner, hinner, hsmul, PolynomialModule.single_smul, map_smul,
          smul_comm]
      | add y₁ y₂ hy₁ hy₂ =>
        simp only [map_add, LinearMap.smul_apply, hy₁, hy₂])).comp eqK

@[simp]
theorem currentLprod_tmul (K A₀ : Type*) [CommRing K] [LeftPreLieRing A₀] [LeftPreLieAlgebra K A₀]
    (p q : K[X]) (a b : A₀) :
    currentLprod K A₀ (CurrentLeftSymm.tmul p a) (CurrentLeftSymm.tmul q b) =
      (p.comp (-Polynomial.X)) •
        Polynomial.aeval (shiftMul K (CurrentLeftSymm K A₀)) q
          (PolynomialModule.single K 0 (CurrentLeftSymm.tmul 1 (a * b))) := by
  dsimp only [currentLprod, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
    LinearEquiv.coe_coe, CurrentLeftSymm.equiv_apply, CurrentLeftSymm.tmul_val]
  rw [TensorProduct.lift.tmul, LinearMap.mk₂_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, LinearEquiv.coe_coe, CurrentLeftSymm.equiv_apply,
    CurrentLeftSymm.tmul_val, TensorProduct.lift.tmul, LinearMap.mk₂_apply]

private lemma evalOnePolyAt_currentLprod {σ : Type*} (K A₀ : Type*) [CommRing K]
    [LeftPreLieRing A₀] [LeftPreLieAlgebra K A₀]
    (ξ : MvPolynomial σ K[X]) (p q : K[X]) (a b : A₀) :
    evalOnePolyAt K (CurrentLeftSymm K A₀) σ ξ
        (currentLprod K A₀ (CurrentLeftSymm.tmul p a) (CurrentLeftSymm.tmul q b)) =
      polyEndHom K (CurrentLeftSymm K A₀) σ
        (Polynomial.aeval (-ξ) p * Polynomial.aeval (MvPolynomial.C Polynomial.X + ξ) q)
        (1 ⊗ₜ[K] (CurrentLeftSymm.tmul 1 (a * b))) := by
  rw [currentLprod_tmul, evalOnePolyAt_poly_smul, evalOnePolyAt_aeval_shiftMul,
    evalOnePolyAt_single_zero, Polynomial.aeval_comp, Polynomial.aeval_neg, Polynomial.aeval_X,
    ← mul_apply_eq_comp, ← map_mul]

private lemma trilinear_tensor_eq {K S M₁ M₂ M₃ N : Type*} [CommRing K] [CommRing S] [Algebra K S]
    [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    [AddCommGroup M₃] [Module K M₃] [AddCommGroup N] [Module K N]
    (F G : (S ⊗[K] M₁) →ₗ[K] (S ⊗[K] M₂) →ₗ[K] (S ⊗[K] M₃) →ₗ[K] N)
    (h : ∀ (p : S) (a : M₁) (q : S) (b : M₂) (r : S) (c : M₃),
      F (p ⊗ₜ[K] a) (q ⊗ₜ[K] b) (r ⊗ₜ[K] c) = G (p ⊗ₜ[K] a) (q ⊗ₜ[K] b) (r ⊗ₜ[K] c))
    (x : S ⊗[K] M₁) (y : S ⊗[K] M₂) (z : S ⊗[K] M₃) :
    F x y z = G x y z := by
  have h1 : ∀ (p q : S) (a : M₁) (b : M₂),
      F (p ⊗ₜ[K] a) (q ⊗ₜ[K] b) z = G (p ⊗ₜ[K] a) (q ⊗ₜ[K] b) z := by
    intro p q a b
    induction z using TensorProduct.inductionOn with
    | tmul r c => exact h p a q b r c
    | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
  have h2 : ∀ (p : S) (a : M₁),
      F (p ⊗ₜ[K] a) y z = G (p ⊗ₜ[K] a) y z := by
    intro p a
    induction y using TensorProduct.inductionOn with
    | tmul q b => exact h1 p q a b
    | add y₁ y₂ hy₁ hy₂ => simp only [map_add, LinearMap.add_apply, hy₁, hy₂]
  induction x using TensorProduct.inductionOn with
  | tmul p a => exact h2 p a
  | add x₁ x₂ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂]

private lemma trilinear_current_eq {K A₀ N : Type*} [CommRing K] [AddCommGroup A₀] [Module K A₀]
    [AddCommGroup N] [Module K N]
    (F G : CurrentLeftSymm K A₀ →ₗ[K] CurrentLeftSymm K A₀ →ₗ[K] CurrentLeftSymm K A₀ →ₗ[K] N)
    (h : ∀ (p : K[X]) (a : A₀) (q : K[X]) (b : A₀) (r : K[X]) (c : A₀),
      F (CurrentLeftSymm.tmul p a) (CurrentLeftSymm.tmul q b) (CurrentLeftSymm.tmul r c) =
        G (CurrentLeftSymm.tmul p a) (CurrentLeftSymm.tmul q b) (CurrentLeftSymm.tmul r c))
    (x y z : CurrentLeftSymm K A₀) :
    F x y z = G x y z := by
  induction x using CurrentLeftSymm.induction_on with
  | tmul p a =>
    induction y using CurrentLeftSymm.induction_on with
    | tmul q b =>
      induction z using CurrentLeftSymm.induction_on with
      | tmul r c => exact h p a q b r c
      | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
    | add y₁ y₂ hy₁ hy₂ => simp only [map_add, LinearMap.add_apply, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂]

private def currentAssocLhs (K A₀ : Type*) [CommRing K] [LeftPreLieRing A₀]
    [LeftPreLieAlgebra K A₀] :
    CurrentLeftSymm K A₀ →ₗ[K] CurrentLeftSymm K A₀ →ₗ[K] CurrentLeftSymm K A₀ →ₗ[K]
      (MvPolynomial (Fin 2) K ⊗[K] CurrentLeftSymm K A₀) where
  toFun x' :=
    { toFun := fun y' ↦
        { toFun := fun z' ↦
            evalMapAt K (CurrentLeftSymm K A₀) (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
                ((currentLprod K A₀).flip z')
                (evalOnePolyAt K (CurrentLeftSymm K A₀) (Fin 2) (MvPolynomial.X 0)
                  (currentLprod K A₀ x' y')) -
              evalMapAt K (CurrentLeftSymm K A₀) (Fin 2) (MvPolynomial.X 0)
                (currentLprod K A₀ x')
                (evalOnePolyAt K (CurrentLeftSymm K A₀) (Fin 2) (MvPolynomial.X 1)
                  (currentLprod K A₀ y' z'))
          map_add' := fun z₁ z₂ ↦ by
            have hfl : (currentLprod K A₀).flip (z₁ + z₂) =
                (currentLprod K A₀).flip z₁ + (currentLprod K A₀).flip z₂ :=
              LinearMap.ext fun u ↦ by simp
            rw [hfl, evalMapAt_add_left, map_add, map_add, map_add]
            abel
          map_smul' := fun r z' ↦ by
            have hfl : (currentLprod K A₀).flip (r • z') = r • (currentLprod K A₀).flip z' :=
              LinearMap.ext fun u ↦ by simp
            simp only [RingHom.id_apply, hfl, evalMapAt_smul_left, map_smul, smul_sub] }
      map_add' := fun y₁ y₂ ↦ LinearMap.ext fun z' ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply]
        abel
      map_smul' := fun r y' ↦ LinearMap.ext fun z' ↦ by
        simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, map_smul,
          LinearMap.smul_apply, smul_sub] }
  map_add' x₁ x₂ := LinearMap.ext fun y' ↦ LinearMap.ext fun z' ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply, evalMapAt_add_left]
    abel
  map_smul' r x' := LinearMap.ext fun y' ↦ LinearMap.ext fun z' ↦ by
    simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_apply,
      evalMapAt_smul_left, smul_sub]

private def currentAssocRhs (K A₀ : Type*) [CommRing K] [LeftPreLieRing A₀]
    [LeftPreLieAlgebra K A₀] :
    CurrentLeftSymm K A₀ →ₗ[K] CurrentLeftSymm K A₀ →ₗ[K] CurrentLeftSymm K A₀ →ₗ[K]
      (MvPolynomial (Fin 2) K ⊗[K] CurrentLeftSymm K A₀) where
  toFun x' :=
    { toFun := fun y' ↦
        { toFun := fun z' ↦
            evalMapAt K (CurrentLeftSymm K A₀) (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
                ((currentLprod K A₀).flip z')
                (evalOnePolyAt K (CurrentLeftSymm K A₀) (Fin 2) (MvPolynomial.X 1)
                  (currentLprod K A₀ y' x')) -
              evalMapAt K (CurrentLeftSymm K A₀) (Fin 2) (MvPolynomial.X 1)
                (currentLprod K A₀ y')
                (evalOnePolyAt K (CurrentLeftSymm K A₀) (Fin 2) (MvPolynomial.X 0)
                  (currentLprod K A₀ x' z'))
          map_add' := fun z₁ z₂ ↦ by
            have hfl : (currentLprod K A₀).flip (z₁ + z₂) =
                (currentLprod K A₀).flip z₁ + (currentLprod K A₀).flip z₂ :=
              LinearMap.ext fun u ↦ by simp
            rw [hfl, evalMapAt_add_left, map_add, map_add, map_add]
            abel
          map_smul' := fun r z' ↦ by
            have hfl : (currentLprod K A₀).flip (r • z') = r • (currentLprod K A₀).flip z' :=
              LinearMap.ext fun u ↦ by simp
            simp only [RingHom.id_apply, hfl, evalMapAt_smul_left, map_smul, smul_sub] }
      map_add' := fun y₁ y₂ ↦ LinearMap.ext fun z' ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply,
          evalMapAt_add_left]
        abel
      map_smul' := fun r y' ↦ LinearMap.ext fun z' ↦ by
        simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, map_smul,
          LinearMap.smul_apply, evalMapAt_smul_left, smul_sub] }
  map_add' x₁ x₂ := LinearMap.ext fun y' ↦ LinearMap.ext fun z' ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply]
    abel
  map_smul' r x' := LinearMap.ext fun y' ↦ LinearMap.ext fun z' ↦ by
    simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, map_smul,
      LinearMap.smul_apply, smul_sub]

/-- Example 3.3: the current left-symmetric conformal algebra
$\mathrm{Cur}\,A_0 = K[X] \otimes_K A_0$ over a left-symmetric (left pre-Lie) algebra $A_0$. -/
instance CurrentLeftSymm.instLeftSymmetricConformalAlgebra (K A₀ : Type*) [CommRing K]
    [LeftPreLieRing A₀] [LeftPreLieAlgebra K A₀] :
    LeftSymmetricConformalAlgebra K (CurrentLeftSymm K A₀) where
  lprod := currentLprod K A₀
  lprod_partial_left x y := by
    induction x using CurrentLeftSymm.induction_on with
    | tmul p a =>
      induction y using CurrentLeftSymm.induction_on with
      | tmul q b =>
        rw [CurrentLeftSymm.smul_tmul, currentLprod_tmul, currentLprod_tmul,
          Polynomial.mul_comp, Polynomial.X_comp, neg_mul, neg_smul, mul_smul]
      | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂, smul_add, neg_add]
    | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, smul_add, neg_add]
  lprod_partial_right x y := by
    induction x using CurrentLeftSymm.induction_on with
    | tmul p a =>
      induction y using CurrentLeftSymm.induction_on with
      | tmul q b =>
        rw [CurrentLeftSymm.smul_tmul, currentLprod_tmul, currentLprod_tmul, map_mul,
          Polynomial.aeval_X, mul_apply_eq_comp, shiftMul_smul]
      | add y₁ y₂ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]
    | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  lprod_assoc_symm x y z := by
    have hanti : ∀ (w u : CurrentLeftSymm K A₀),
        (currentLprod K A₀).flip w ((Polynomial.X : K[X]) • u) =
          -((Polynomial.X : K[X]) • (currentLprod K A₀).flip w u) := by
      intro w u
      induction u using CurrentLeftSymm.induction_on with
      | tmul p a =>
        induction w using CurrentLeftSymm.induction_on with
        | tmul q b =>
          rw [LinearMap.flip_apply, LinearMap.flip_apply, CurrentLeftSymm.smul_tmul,
            currentLprod_tmul, currentLprod_tmul, Polynomial.mul_comp, Polynomial.X_comp,
            neg_mul, neg_smul, mul_smul]
        | add w₁ w₂ h₁ h₂ =>
          simp only [LinearMap.flip_apply, map_add, LinearMap.add_apply] at h₁ h₂ ⊢
          rw [h₁, h₂, smul_add, neg_add]
      | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂, smul_add, neg_add]
    have hconf : ∀ (u w : CurrentLeftSymm K A₀),
        currentLprod K A₀ u ((Polynomial.X : K[X]) • w) = shiftMul _ _ (currentLprod K A₀ u w) := by
      intro u w
      induction u using CurrentLeftSymm.induction_on with
      | tmul p a =>
        induction w using CurrentLeftSymm.induction_on with
        | tmul q b =>
          rw [CurrentLeftSymm.smul_tmul, currentLprod_tmul, currentLprod_tmul, map_mul,
            Polynomial.aeval_X, mul_apply_eq_comp, shiftMul_smul]
        | add w₁ w₂ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]
      | add u₁ u₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    refine trilinear_current_eq (currentAssocLhs K A₀) (currentAssocRhs K A₀)
      (fun p a q b r c ↦ ?_) x y z
    change evalMapAt K (CurrentLeftSymm K A₀) (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
          ((currentLprod K A₀).flip (CurrentLeftSymm.tmul r c))
          (evalOnePolyAt K (CurrentLeftSymm K A₀) (Fin 2) (MvPolynomial.X 0)
            (currentLprod K A₀ (CurrentLeftSymm.tmul p a) (CurrentLeftSymm.tmul q b))) -
        evalMapAt K (CurrentLeftSymm K A₀) (Fin 2) (MvPolynomial.X 0)
          (currentLprod K A₀ (CurrentLeftSymm.tmul p a))
          (evalOnePolyAt K (CurrentLeftSymm K A₀) (Fin 2) (MvPolynomial.X 1)
            (currentLprod K A₀ (CurrentLeftSymm.tmul q b) (CurrentLeftSymm.tmul r c))) =
      evalMapAt K (CurrentLeftSymm K A₀) (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
          ((currentLprod K A₀).flip (CurrentLeftSymm.tmul r c))
          (evalOnePolyAt K (CurrentLeftSymm K A₀) (Fin 2) (MvPolynomial.X 1)
            (currentLprod K A₀ (CurrentLeftSymm.tmul q b) (CurrentLeftSymm.tmul p a))) -
        evalMapAt K (CurrentLeftSymm K A₀) (Fin 2) (MvPolynomial.X 1)
          (currentLprod K A₀ (CurrentLeftSymm.tmul q b))
          (evalOnePolyAt K (CurrentLeftSymm K A₀) (Fin 2) (MvPolynomial.X 0)
            (currentLprod K A₀ (CurrentLeftSymm.tmul p a) (CurrentLeftSymm.tmul r c)))
    let P : MvPolynomial (Fin 2) K[X] :=
      Polynomial.aeval (-MvPolynomial.X 0) p * Polynomial.aeval (-MvPolynomial.X 1) q *
        Polynomial.aeval (MvPolynomial.C Polynomial.X + MvPolynomial.X 0 + MvPolynomial.X 1) r
    have htmulSub : ∀ u v : A₀,
        (CurrentLeftSymm.tmul (1 : K[X]) u - CurrentLeftSymm.tmul 1 v :
            CurrentLeftSymm K A₀) =
          CurrentLeftSymm.tmul 1 (u - v) := fun u v ↦ by ext; simp [tmul_sub]
    have ht1 :
        evalMapAt K (CurrentLeftSymm K A₀) (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
            ((currentLprod K A₀).flip (CurrentLeftSymm.tmul r c))
            (evalOnePolyAt K (CurrentLeftSymm K A₀) (Fin 2) (MvPolynomial.X 0)
              (currentLprod K A₀ (CurrentLeftSymm.tmul p a) (CurrentLeftSymm.tmul q b))) =
          polyEndHom K (CurrentLeftSymm K A₀) (Fin 2) P
            (1 ⊗ₜ[K] (CurrentLeftSymm.tmul 1 ((a * b) * c))) := by
      rw [evalOnePolyAt_currentLprod, evalMapAt_polyEndHom_of_anticonformal K _ _ (hanti _),
        evalMapAt_one_tmul]
      change polyEndHom _ _ _ _
        (evalOnePolyAt _ _ _ _ (currentLprod K A₀ (CurrentLeftSymm.tmul 1 _)
          (CurrentLeftSymm.tmul r c))) = _
      rw [evalOnePolyAt_currentLprod, ← mul_apply_eq_comp, ← map_mul]
      congr 2
      simp only [P, map_mul, map_add, map_neg, substPartial_aeval, substPartial_C, substPartial_X,
        Polynomial.aeval_X, Polynomial.aeval_one, one_mul]
      ring
    have ht2 :
        evalMapAt K (CurrentLeftSymm K A₀) (Fin 2) (MvPolynomial.X 0)
            (currentLprod K A₀ (CurrentLeftSymm.tmul p a))
            (evalOnePolyAt K (CurrentLeftSymm K A₀) (Fin 2) (MvPolynomial.X 1)
              (currentLprod K A₀ (CurrentLeftSymm.tmul q b) (CurrentLeftSymm.tmul r c))) =
          polyEndHom K (CurrentLeftSymm K A₀) (Fin 2) P
            (1 ⊗ₜ[K] (CurrentLeftSymm.tmul 1 (a * (b * c)))) := by
      rw [evalOnePolyAt_currentLprod, evalMapAt_polyEndHom_of_conformal K _ _ (hconf _),
        evalMapAt_one_tmul, evalOnePolyAt_currentLprod, ← mul_apply_eq_comp, ← map_mul]
      congr 2
      simp only [P, map_mul, map_add, map_neg, substPartial_aeval, substPartial_C, substPartial_X,
        Polynomial.aeval_X, Polynomial.aeval_one, mul_one]
      ring
    have ht3 :
        evalMapAt K (CurrentLeftSymm K A₀) (Fin 2) (MvPolynomial.X 0 + MvPolynomial.X 1)
            ((currentLprod K A₀).flip (CurrentLeftSymm.tmul r c))
            (evalOnePolyAt K (CurrentLeftSymm K A₀) (Fin 2) (MvPolynomial.X 1)
              (currentLprod K A₀ (CurrentLeftSymm.tmul q b) (CurrentLeftSymm.tmul p a))) =
          polyEndHom K (CurrentLeftSymm K A₀) (Fin 2) P
            (1 ⊗ₜ[K] (CurrentLeftSymm.tmul 1 ((b * a) * c))) := by
      rw [evalOnePolyAt_currentLprod, evalMapAt_polyEndHom_of_anticonformal K _ _ (hanti _),
        evalMapAt_one_tmul]
      change polyEndHom _ _ _ _
        (evalOnePolyAt _ _ _ _ (currentLprod K A₀ (CurrentLeftSymm.tmul 1 _)
          (CurrentLeftSymm.tmul r c))) = _
      rw [evalOnePolyAt_currentLprod, ← mul_apply_eq_comp, ← map_mul]
      congr 2
      simp only [P, map_mul, map_add, map_neg, substPartial_aeval, substPartial_C, substPartial_X,
        Polynomial.aeval_X, Polynomial.aeval_one, one_mul]
      ring
    have ht4 :
        evalMapAt K (CurrentLeftSymm K A₀) (Fin 2) (MvPolynomial.X 1)
            (currentLprod K A₀ (CurrentLeftSymm.tmul q b))
            (evalOnePolyAt K (CurrentLeftSymm K A₀) (Fin 2) (MvPolynomial.X 0)
              (currentLprod K A₀ (CurrentLeftSymm.tmul p a) (CurrentLeftSymm.tmul r c))) =
          polyEndHom K (CurrentLeftSymm K A₀) (Fin 2) P
            (1 ⊗ₜ[K] (CurrentLeftSymm.tmul 1 (b * (a * c)))) := by
      rw [evalOnePolyAt_currentLprod, evalMapAt_polyEndHom_of_conformal K _ _ (hconf _),
        evalMapAt_one_tmul, evalOnePolyAt_currentLprod, ← mul_apply_eq_comp, ← map_mul]
      congr 2
      simp only [P, map_mul, map_add, map_neg, substPartial_aeval, substPartial_C, substPartial_X,
        Polynomial.aeval_X, Polynomial.aeval_one, mul_one]
      ring
    have hassoc : (a * b) * c - a * (b * c) = (b * a) * c - b * (a * c) :=
      LeftPreLieRing.assoc_symm a b c
    rw [ht1, ht2, ht3, ht4, ← map_sub, ← map_sub, ← tmul_sub, ← tmul_sub, htmulSub, htmulSub,
      hassoc]

end ExamplesAlgebra

section CurrentBilinHelpers

/-- Bilinear current $\lambda$-action extending `(tmul p u)_\lambda (tmul q v)` from a
$K$-bilinear pairing `act : U →ₗ[K] V →ₗ[K] W`. -/
@[expose]
def currentBilinAction {K U V W : Type*} [CommRing K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (act : U →ₗ[K] V →ₗ[K] W) :
    CurrentLeftSymm K U →ₗ[K] CurrentLeftSymm K V →ₗ[K]
      PolynomialModule K (CurrentLeftSymm K W) :=
  let eqU := (CurrentLeftSymm.equiv K U).toLinearMap.restrictScalars K
  let eqV := (CurrentLeftSymm.equiv K V).toLinearMap.restrictScalars K
  let inner (p : K[X]) (u : U) :
      CurrentLeftSymm K V →ₗ[K] PolynomialModule K (CurrentLeftSymm K W) :=
    (TensorProduct.lift <| LinearMap.mk₂ K
      (fun (q : K[X]) (v : V) ↦
        (p.comp (-Polynomial.X)) •
          Polynomial.aeval (shiftMul K (CurrentLeftSymm K W)) q
            (PolynomialModule.single K 0 (CurrentLeftSymm.tmul 1 (act u v))))
      (fun _ _ _ ↦ by rw [map_add, LinearMap.add_apply, smul_add])
      (fun _ _ _ ↦ by rw [map_smul, LinearMap.smul_apply, smul_comm])
      (fun _ v₁ v₂ ↦ by
        have hadd : (CurrentLeftSymm.tmul (1 : K[X]) (act u (v₁ + v₂)) :
            CurrentLeftSymm K W) =
            CurrentLeftSymm.tmul 1 (act u v₁) + CurrentLeftSymm.tmul 1 (act u v₂) := by
          ext; simp [map_add, tmul_add]
        rw [hadd, PolynomialModule.single_add, map_add, smul_add])
      (fun r _ v ↦ by
        have hsmul : (CurrentLeftSymm.tmul (1 : K[X]) (act u (r • v)) :
            CurrentLeftSymm K W) =
            r • CurrentLeftSymm.tmul 1 (act u v) := by
          ext; simp [map_smul, tmul_smul]
        rw [hsmul, PolynomialModule.single_smul, map_smul, smul_comm])).comp eqV
  have hinner : ∀ (p : K[X]) (u : U) (q : K[X]) (v : V),
      inner p u (CurrentLeftSymm.tmul q v) =
        (p.comp (-Polynomial.X)) •
          Polynomial.aeval (shiftMul K (CurrentLeftSymm K W)) q
            (PolynomialModule.single K 0 (CurrentLeftSymm.tmul 1 (act u v))) := by
    intro p u q v
    dsimp only [inner, LinearMap.comp_apply, eqV, LinearMap.coe_restrictScalars,
      LinearEquiv.coe_coe, CurrentLeftSymm.equiv_apply, CurrentLeftSymm.tmul_val]
    rw [TensorProduct.lift.tmul, LinearMap.mk₂_apply]
  (TensorProduct.lift <| LinearMap.mk₂ K inner
    (fun p₁ p₂ u ↦ LinearMap.ext fun y ↦ by
      induction y using CurrentLeftSymm.induction_on with
      | tmul q v => simp [hinner, Polynomial.add_comp, add_smul]
      | add y₁ y₂ hy₁ hy₂ => simp only [map_add, LinearMap.add_apply, hy₁, hy₂])
    (fun r p u ↦ LinearMap.ext fun y ↦ by
      induction y using CurrentLeftSymm.induction_on with
      | tmul q v =>
        simp only [LinearMap.smul_apply, hinner]
        rw [Polynomial.smul_eq_C_mul, Polynomial.mul_comp, Polynomial.C_comp,
          ← Polynomial.smul_eq_C_mul, smul_assoc]
      | add y₁ y₂ hy₁ hy₂ =>
        simp only [map_add, LinearMap.smul_apply, hy₁, hy₂])
    (fun p u₁ u₂ ↦ LinearMap.ext fun y ↦ by
      induction y using CurrentLeftSymm.induction_on with
      | tmul q v =>
        have hadd : (CurrentLeftSymm.tmul (1 : K[X]) (act (u₁ + u₂) v) :
            CurrentLeftSymm K W) =
            CurrentLeftSymm.tmul 1 (act u₁ v) + CurrentLeftSymm.tmul 1 (act u₂ v) := by
          ext; simp [map_add, tmul_add]
        rw [LinearMap.add_apply, hinner, hinner, hinner, hadd, PolynomialModule.single_add,
          map_add, smul_add]
      | add y₁ y₂ hy₁ hy₂ =>
        simp only [map_add, LinearMap.add_apply, hy₁, hy₂])
    (fun r p u ↦ LinearMap.ext fun y ↦ by
      induction y using CurrentLeftSymm.induction_on with
      | tmul q v =>
        have hsmul : (CurrentLeftSymm.tmul (1 : K[X]) (act (r • u) v) :
            CurrentLeftSymm K W) =
            r • CurrentLeftSymm.tmul 1 (act u v) := by
          ext; simp [map_smul, tmul_smul]
        rw [LinearMap.smul_apply, hinner, hinner, hsmul, PolynomialModule.single_smul, map_smul,
          smul_comm]
      | add y₁ y₂ hy₁ hy₂ =>
        simp only [map_add, LinearMap.smul_apply, hy₁, hy₂])).comp eqU

@[simp]
theorem currentBilinAction_tmul {K U V W : Type*} [CommRing K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (act : U →ₗ[K] V →ₗ[K] W) (p q : K[X]) (u : U) (v : V) :
    currentBilinAction act (CurrentLeftSymm.tmul p u) (CurrentLeftSymm.tmul q v) =
      (p.comp (-Polynomial.X)) •
        Polynomial.aeval (shiftMul K (CurrentLeftSymm K W)) q
          (PolynomialModule.single K 0 (CurrentLeftSymm.tmul 1 (act u v))) := by
  dsimp only [currentBilinAction, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
    LinearEquiv.coe_coe, CurrentLeftSymm.equiv_apply, CurrentLeftSymm.tmul_val]
  rw [TensorProduct.lift.tmul, LinearMap.mk₂_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, LinearEquiv.coe_coe, CurrentLeftSymm.equiv_apply,
    CurrentLeftSymm.tmul_val, TensorProduct.lift.tmul, LinearMap.mk₂_apply]

lemma evalOnePolyAt_currentBilin {σ : Type*} (K U V W : Type*) [CommRing K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (act : U →ₗ[K] V →ₗ[K] W) (ξ : MvPolynomial σ K[X]) (p q : K[X]) (u : U) (v : V) :
    evalOnePolyAt K (CurrentLeftSymm K W) σ ξ
        (currentBilinAction act (CurrentLeftSymm.tmul p u) (CurrentLeftSymm.tmul q v)) =
      polyEndHom K (CurrentLeftSymm K W) σ
        (Polynomial.aeval (-ξ) p * Polynomial.aeval (MvPolynomial.C Polynomial.X + ξ) q)
        (1 ⊗ₜ[K] (CurrentLeftSymm.tmul 1 (act u v))) := by
  rw [currentBilinAction_tmul, evalOnePolyAt_poly_smul, evalOnePolyAt_aeval_shiftMul,
    evalOnePolyAt_single_zero, Polynomial.aeval_comp, Polynomial.aeval_neg, Polynomial.aeval_X,
    ← mul_apply_eq_comp, ← map_mul]

/-- Left $\partial$-sesquilinearity of `currentBilinAction`. -/
lemma currentBilin_partial_left {K U V W : Type*} [CommRing K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (act : U →ₗ[K] V →ₗ[K] W) (x : CurrentLeftSymm K U) (y : CurrentLeftSymm K V) :
    currentBilinAction act ((Polynomial.X : K[X]) • x) y =
      -((Polynomial.X : K[X]) • currentBilinAction act x y) := by
  induction x using CurrentLeftSymm.induction_on with
  | tmul p u =>
    induction y using CurrentLeftSymm.induction_on with
    | tmul q v =>
      rw [CurrentLeftSymm.smul_tmul, currentBilinAction_tmul, currentBilinAction_tmul,
        Polynomial.mul_comp, Polynomial.X_comp, neg_mul, neg_smul, mul_smul]
    | add y₁ y₂ h₁ h₂ =>
      simp only [map_add, h₁, h₂, smul_add, neg_add]
  | add _ _ h₁ h₂ =>
    rw [smul_add, map_add, LinearMap.add_apply, h₁, h₂, map_add, LinearMap.add_apply, smul_add,
      neg_add]

/-- Right $\partial$-sesquilinearity of `currentBilinAction`. -/
lemma currentBilin_partial_right {K U V W : Type*} [CommRing K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (act : U →ₗ[K] V →ₗ[K] W) (x : CurrentLeftSymm K U) (y : CurrentLeftSymm K V) :
    currentBilinAction act x ((Polynomial.X : K[X]) • y) =
      shiftMul K (CurrentLeftSymm K W) (currentBilinAction act x y) := by
  induction x using CurrentLeftSymm.induction_on with
  | tmul p u =>
    induction y using CurrentLeftSymm.induction_on with
    | tmul q v =>
      rw [CurrentLeftSymm.smul_tmul, currentBilinAction_tmul, currentBilinAction_tmul, map_mul,
        Polynomial.aeval_X, mul_apply_eq_comp, shiftMul_smul]
    | add y₁ y₂ h₁ h₂ =>
      simp only [smul_add, map_add, h₁, h₂]
  | add _ _ h₁ h₂ => rw [map_add, LinearMap.add_apply, LinearMap.add_apply, h₁, h₂, map_add]

end CurrentBilinHelpers

end Papers.arxiv_2210_00466
