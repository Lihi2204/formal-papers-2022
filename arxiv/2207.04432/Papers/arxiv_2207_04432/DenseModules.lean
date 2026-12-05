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

public import Papers.arxiv_2207_04432.DenseRecurrences

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Dense Modules $V(\mu, \tau, b_\mu)$ for $\mathrm{Y}(\mathfrak{sl}_{2})$

This module formalizes the explicit construction and properties of the dense modules
$V(\mu, \tau, b_\mu)$ from Section 3 (`Remark 3.2`) of Zhou, Tan, and Xia (`arXiv:2207.04432`):

- `DenseModule μ τ bμ hμ`: Carrier type with $\mathbb{Z}$-indexed basis `DenseModule.basis`,
  canonical `Module YangianSl2` and `IsScalarTower ℂ YangianSl2` instances via
  `DenseModule.evalAlgHom` and `Yangian.liftSl2FromLow`.
- Generator actions on basis vectors (`DenseModule.xPlus_zero_basis`,
  `DenseModule.xMinus_zero_basis`, `DenseModule.h_zero_basis`, `DenseModule.h_one_basis`).
- Weight-space characterization (`DenseModule.weightSpace_eq_span`,
  `DenseModule.isWeightModule_and_oneDim`), simplicity (`DenseModule.isSimpleModule`),
  infinite-dimensionality (`DenseModule.infinite_dimensional`), and uniqueness up to
  $\mathrm{Y}(\mathfrak{sl}_{2})$-module isomorphism (`DenseModule.iso_of_dense_basis`).
- Joint non-vacuity witness (`DenseModule.nonvacuity`) at $\mu = \frac{1}{2}$, $\tau = 0$,
  $b_\mu = 0$.
-/

public section

namespace Papers.arxiv_2207_04432

open Yangian

section ExplicitDenseModule

/-- **Remark 3.2**: The explicit dense $\mathrm{Y}(\mathfrak{sl}_{2})$-module
$V(\mu, \tau, b_\mu)$ ($\mu \neq 0$) with basis $\{v_{\mu+2k} \mid k \in \mathbb{Z}\}$. -/
@[ext]
structure DenseModule (μ τ bμ : ℂ) (hμ : μ ≠ 0) : Type where
  /-- Coordinate vector in `ℤ →₀ ℂ`. -/
  toFinsupp : ℤ →₀ ℂ

namespace DenseModule

variable {μ τ bμ : ℂ} {hμ : μ ≠ 0}

noncomputable instance : AddCommGroup (DenseModule μ τ bμ hμ) where
  add u v := ⟨u.toFinsupp + v.toFinsupp⟩
  zero := ⟨0⟩
  neg u := ⟨-u.toFinsupp⟩
  sub u v := ⟨u.toFinsupp - v.toFinsupp⟩
  add_assoc u v w := congrArg mk (add_assoc u.toFinsupp v.toFinsupp w.toFinsupp)
  zero_add u := congrArg mk (zero_add u.toFinsupp)
  add_zero u := congrArg mk (add_zero u.toFinsupp)
  nsmul n u := ⟨n • u.toFinsupp⟩
  zsmul n u := ⟨n • u.toFinsupp⟩
  neg_add_cancel u := congrArg mk (neg_add_cancel u.toFinsupp)
  add_comm u v := congrArg mk (add_comm u.toFinsupp v.toFinsupp)
  sub_eq_add_neg u v := congrArg mk (sub_eq_add_neg u.toFinsupp v.toFinsupp)
  nsmul_zero u := congrArg mk (zero_nsmul u.toFinsupp)
  nsmul_succ n u := congrArg mk (succ_nsmul u.toFinsupp n)
  zsmul_zero' u := congrArg mk (zero_zsmul u.toFinsupp)
  zsmul_succ' n u := congrArg mk (SubNegMonoid.zsmul_succ' n u.toFinsupp)
  zsmul_neg' n u := congrArg mk (SubNegMonoid.zsmul_neg' n u.toFinsupp)

noncomputable instance : Module ℂ (DenseModule μ τ bμ hμ) where
  smul c u := ⟨c • u.toFinsupp⟩
  one_smul u := congrArg mk (one_smul ℂ u.toFinsupp)
  mul_smul c d u := congrArg mk (mul_smul c d u.toFinsupp)
  smul_zero c := congrArg mk (smul_zero c)
  smul_add c u v := congrArg mk (smul_add c u.toFinsupp v.toFinsupp)
  add_smul c d u := congrArg mk (add_smul c d u.toFinsupp)
  zero_smul u := congrArg mk (zero_smul ℂ u.toFinsupp)

/-- Linear equivalence identifying `DenseModule μ τ bμ hμ` with `ℤ →₀ ℂ`. -/
def equivFinsupp : DenseModule μ τ bμ hμ ≃ₗ[ℂ] (ℤ →₀ ℂ) where
  toFun := toFinsupp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (μ τ bμ hμ) in
/-- Standard $\mathbb{C}$-basis $\{v_{\mu+2k} \mid k \in \mathbb{Z}\}$ of
$V(\mu, \tau, b_\mu)$. -/
noncomputable def basis : Module.Basis ℤ ℂ (DenseModule μ τ bμ hμ) :=
  Module.Basis.ofRepr equivFinsupp

private lemma basis_ext {f g : Module.End ℂ (DenseModule μ τ bμ hμ)}
    (h : ∀ k : ℤ, f (basis μ τ bμ hμ k) = g (basis μ τ bμ hμ k)) : f = g :=
  (basis μ τ bμ hμ).ext h

private lemma basis_sum_repr {ι M : Type*} [AddCommGroup M] [Module ℂ M]
    (B : Module.Basis ι ℂ M) (x : M) :
    (∑ i ∈ (B.repr x).support, B.repr x i • B i) = x := by
  have h := B.linearCombination_repr x
  rwa [Finsupp.linearCombination_apply] at h

private lemma denseCoeffB_e18 {μ τ bμ : ℂ} (hμ : μ ≠ 0) (k : ℤ) :
    denseCoeffB μ τ bμ k - 2 * denseCoeffB μ τ bμ (k - 1) + denseCoeffB μ τ bμ (k - 2) = 6 := by
  simp only [denseCoeffB_def, aCoeff_def]
  field_simp [hμ]
  push_cast
  ring

private lemma denseCoeffB_mid {μ τ bμ : ℂ} (hμ : μ ≠ 0) (k : ℤ) :
    denseCoeffB μ τ bμ k = -aCoeff τ (μ + 2 * (k : ℂ)) +
      ((μ + 2 * (k : ℂ)) / 2) *
        (denseCoeffB μ τ bμ k - denseCoeffB μ τ bμ (k - 1) - 2 * (μ + 2 * (k : ℂ)) + 2) := by
  simp only [denseCoeffB_def, aCoeff_def]
  field_simp [hμ]
  push_cast
  ring

variable (μ τ bμ hμ) in
private noncomputable def e0End : Module.End ℂ (DenseModule μ τ bμ hμ) :=
  (basis μ τ bμ hμ).constr ℂ fun k ↦ aCoeff τ (μ + 2 * (k : ℂ)) • basis μ τ bμ hμ (k + 1)

variable (μ τ bμ hμ) in
private noncomputable def f0End : Module.End ℂ (DenseModule μ τ bμ hμ) :=
  (basis μ τ bμ hμ).constr ℂ fun k ↦ basis μ τ bμ hμ (k - 1)

variable (μ τ bμ hμ) in
private noncomputable def h0End : Module.End ℂ (DenseModule μ τ bμ hμ) :=
  (basis μ τ bμ hμ).constr ℂ fun k ↦ (μ + 2 * (k : ℂ)) • basis μ τ bμ hμ k

variable (μ τ bμ hμ) in
private noncomputable def tEnd : Module.End ℂ (DenseModule μ τ bμ hμ) :=
  (basis μ τ bμ hμ).constr ℂ fun k ↦
    (denseCoeffB μ τ bμ k - ((1 : ℂ) / 2) * (μ + 2 * (k : ℂ)) ^ 2) • basis μ τ bμ hμ k

private lemma e0End_basis (k : ℤ) :
    e0End μ τ bμ hμ (basis μ τ bμ hμ k) =
      aCoeff τ (μ + 2 * (k : ℂ)) • basis μ τ bμ hμ (k + 1) :=
  (basis μ τ bμ hμ).constr_basis ℂ _ k

private lemma f0End_basis (k : ℤ) :
    f0End μ τ bμ hμ (basis μ τ bμ hμ k) = basis μ τ bμ hμ (k - 1) :=
  (basis μ τ bμ hμ).constr_basis ℂ _ k

private lemma h0End_basis (k : ℤ) :
    h0End μ τ bμ hμ (basis μ τ bμ hμ k) = (μ + 2 * (k : ℂ)) • basis μ τ bμ hμ k :=
  (basis μ τ bμ hμ).constr_basis ℂ _ k

private lemma tEnd_basis (k : ℤ) :
    tEnd μ τ bμ hμ (basis μ τ bμ hμ k) =
      (denseCoeffB μ τ bμ k - ((1 : ℂ) / 2) * (μ + 2 * (k : ℂ)) ^ 2) •
        basis μ τ bμ hμ k :=
  (basis μ τ bμ hμ).constr_basis ℂ _ k

private lemma e1End_basis (k : ℤ) :
    (((1 : ℂ) / 2) • (tEnd μ τ bμ hμ * e0End μ τ bμ hμ -
        e0End μ τ bμ hμ * tEnd μ τ bμ hμ)) (basis μ τ bμ hμ k) =
      (((1 : ℂ) / 2) * aCoeff τ (μ + 2 * (k : ℂ)) *
        (denseCoeffB μ τ bμ (k + 1) - denseCoeffB μ τ bμ k - 2 * (μ + 2 * (k : ℂ)) - 2)) •
        basis μ τ bμ hμ (k + 1) := by
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp,
    e0End_basis, map_smul, tEnd_basis, smul_smul, ← sub_smul]
  congr 1
  push_cast
  ring

private lemma f1End_basis (k : ℤ) :
    (-(((1 : ℂ) / 2) • (tEnd μ τ bμ hμ * f0End μ τ bμ hμ -
        f0End μ τ bμ hμ * tEnd μ τ bμ hμ))) (basis μ τ bμ hμ k) =
      (-((1 : ℂ) / 2) *
        (denseCoeffB μ τ bμ (k - 1) - denseCoeffB μ τ bμ k + 2 * (μ + 2 * (k : ℂ)) - 2)) •
        basis μ τ bμ hμ (k - 1) := by
  simp only [LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    mul_apply_eq_comp, f0End_basis, tEnd_basis, map_smul, ← sub_smul]
  rw [smul_smul, ← neg_smul]
  congr 1
  push_cast
  ring

private lemma h1End_basis (k : ℤ) :
    (let e1 := ((1 : ℂ) / 2) • (tEnd μ τ bμ hμ * e0End μ τ bμ hμ -
        e0End μ τ bμ hμ * tEnd μ τ bμ hμ)
     e1 * f0End μ τ bμ hμ - f0End μ τ bμ hμ * e1) (basis μ τ bμ hμ k) =
      denseCoeffB μ τ bμ k • basis μ τ bμ hμ k := by
  dsimp only
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, f0End_basis, e1End_basis, map_smul]
  have hk1 : k - 1 + 1 = k := sub_add_cancel k 1
  have hk2 : k + 1 - 1 = k := add_sub_cancel_right k 1
  rw [hk1, hk2, ← sub_smul]
  congr 1
  have hashift : aCoeff τ (μ + 2 * ((k - 1 : ℤ) : ℂ)) =
      aCoeff τ (μ + 2 * (k : ℂ)) + (μ + 2 * (k : ℂ)) := by
    have h := aCoeff_shift τ (μ + 2 * (k : ℂ))
    have heq : μ + 2 * (k : ℂ) - 2 = μ + 2 * ((k - 1 : ℤ) : ℂ) := by push_cast; ring
    rwa [heq] at h
  have hmid := denseCoeffB_mid (μ := μ) (τ := τ) (bμ := bμ) hμ k
  have he18 := denseCoeffB_e18 (μ := μ) (τ := τ) (bμ := bμ) hμ (k + 1)
  have hk1' : k + 1 - 1 = k := add_sub_cancel_right k 1
  have hk2' : k + 1 - 2 = k - 1 := by ring
  rw [hk1', hk2'] at he18
  rw [hashift]
  push_cast
  linear_combination -hmid - ((1 : ℂ) / 2) * aCoeff τ (μ + 2 * (k : ℂ)) * he18

variable (μ τ bμ hμ) in
/-- **Remark 3.2**: The $\mathrm{Y}(\mathfrak{sl}_{2})$-algebra representation on
$V(\mu, \tau, b_\mu)$ for $\mu \neq 0$, constructed via the low-degree generator
presentation (`Yangian.liftSl2FromLow`). -/
noncomputable def evalAlgHom :
    YangianSl2 →ₐ[ℂ] Module.End ℂ (DenseModule μ τ bμ hμ) :=
  Yangian.liftSl2FromLow (e0End μ τ bμ hμ) (f0End μ τ bμ hμ) (h0End μ τ bμ hμ) (tEnd μ τ bμ hμ)
    (basis_ext fun k ↦ by
      simp only [mul_apply_eq_comp, h0End_basis, tEnd_basis, map_smul, smul_smul]
      rw [mul_comm])
    (basis_ext fun k ↦ by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp,
        e0End_basis, h0End_basis, map_smul, smul_smul, ← sub_smul]
      congr 1; push_cast; ring)
    (basis_ext fun k ↦ by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp,
        f0End_basis, h0End_basis, map_smul, ← sub_smul]
      congr 1; push_cast; ring)
    (basis_ext fun k ↦ by
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, f0End_basis, e0End_basis,
        h0End_basis, map_smul]
      have hk1 : k - 1 + 1 = k := sub_add_cancel k 1
      have hk2 : k + 1 - 1 = k := add_sub_cancel_right k 1
      rw [hk1, hk2, ← sub_smul]
      congr 1
      have h := aCoeff_shift τ (μ + 2 * (k : ℂ))
      have heq : μ + 2 * (k : ℂ) - 2 = μ + 2 * ((k - 1 : ℤ) : ℂ) := by push_cast; ring
      rw [heq] at h
      linear_combination h)
    (basis_ext fun k ↦ by
      rw [LinearMap.sub_apply,
        show ((((1 : ℂ) / 2) • (tEnd μ τ bμ hμ * e0End μ τ bμ hμ -
              e0End μ τ bμ hμ * tEnd μ τ bμ hμ)) * f0End μ τ bμ hμ -
            f0End μ τ bμ hμ * (((1 : ℂ) / 2) • (tEnd μ τ bμ hμ * e0End μ τ bμ hμ -
              e0End μ τ bμ hμ * tEnd μ τ bμ hμ))) (basis μ τ bμ hμ k) =
          (let e1 := ((1 : ℂ) / 2) • (tEnd μ τ bμ hμ * e0End μ τ bμ hμ -
            e0End μ τ bμ hμ * tEnd μ τ bμ hμ)
           e1 * f0End μ τ bμ hμ - f0End μ τ bμ hμ * e1) (basis μ τ bμ hμ k) from rfl,
        h1End_basis k]
      simp only [LinearMap.smul_apply, mul_apply_eq_comp, sq, h0End_basis, map_smul, smul_smul,
        tEnd_basis, ← sub_smul])
    (basis_ext fun k ↦ by
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, e0End_basis, e1End_basis,
        map_smul, smul_smul, ← sub_smul, sq]
      congr 1
      have hk11 : k + 1 + 1 = k + 2 := by ring
      rw [hk11]
      have he18 := denseCoeffB_e18 (μ := μ) (τ := τ) (bμ := bμ) hμ (k + 2)
      have hk1 : k + 2 - 1 = k + 1 := by ring
      have hk2 : k + 2 - 2 = k := by ring
      rw [hk1, hk2] at he18
      push_cast at he18 ⊢
      linear_combination ((1 : ℂ) / 2) * aCoeff τ (μ + 2 * (k : ℂ)) *
        aCoeff τ (μ + 2 * ((k : ℂ) + 1)) * he18)
    (basis_ext fun k ↦ by
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, f0End_basis, f1End_basis,
        map_smul, ← sub_smul]
      have hk12 : k - 1 - 1 = k - 2 := by ring
      have hneg1 : -(basis μ τ bμ hμ (k - 2)) = (-1 : ℂ) • basis μ τ bμ hμ (k - 2) := by simp
      rw [hk12, LinearMap.neg_apply, sq, mul_apply_eq_comp, f0End_basis, f0End_basis,
        hk12, hneg1]
      congr 1
      have he18 := denseCoeffB_e18 (μ := μ) (τ := τ) (bμ := bμ) hμ k
      push_cast at he18 ⊢
      linear_combination -((1 : ℂ) / 2) * he18)
    (basis_ext fun k ↦ by
      set e1 := ((1 : ℂ) / 2) • (tEnd μ τ bμ hμ * e0End μ τ bμ hμ -
        e0End μ τ bμ hμ * tEnd μ τ bμ hμ)
      set e2 := ((1 : ℂ) / 2) • (tEnd μ τ bμ hμ * e1 - e1 * tEnd μ τ bμ hμ)
      have he2_diag : ∀ m : ℤ, ∃ c : ℂ,
          e2 (basis μ τ bμ hμ m) = c • basis μ τ bμ hμ (m + 1) := by
        intro m
        have he1_m := e1End_basis (μ := μ) (τ := τ) (bμ := bμ) (hμ := hμ) m
        refine ⟨(1 / 2) *
          ((denseCoeffB μ τ bμ (m + 1) - ((1 : ℂ) / 2) * (μ + 2 * ((m + 1 : ℤ) : ℂ)) ^ 2) -
            (denseCoeffB μ τ bμ m - ((1 : ℂ) / 2) * (μ + 2 * (m : ℂ)) ^ 2)) *
          (((1 : ℂ) / 2) * aCoeff τ (μ + 2 * (m : ℂ)) *
            (denseCoeffB μ τ bμ (m + 1) - denseCoeffB μ τ bμ m -
              2 * (μ + 2 * (m : ℂ)) - 2)), ?_⟩
        simp only [e2, LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp]
        have he1_m' : e1 (basis μ τ bμ hμ m) = _ := he1_m
        rw [he1_m', tEnd_basis, map_smul, map_smul, tEnd_basis, he1_m', smul_smul, smul_smul,
          ← sub_smul, smul_smul]
        congr 1; push_cast; ring
      rcases he2_diag (k - 1) with ⟨c1, hc1⟩
      rcases he2_diag k with ⟨c2, hc2⟩
      have hh2_k : (e2 * f0End μ τ bμ hμ - f0End μ τ bμ hμ * e2) (basis μ τ bμ hμ k) =
          (c1 - c2) • basis μ τ bμ hμ k := by
        simp only [LinearMap.sub_apply, mul_apply_eq_comp, f0End_basis, hc1, hc2, map_smul]
        have hk1 : k - 1 + 1 = k := sub_add_cancel k 1
        have hk2 : k + 1 - 1 = k := add_sub_cancel_right k 1
        rw [hk1, hk2, ← sub_smul]
      have hh1_k : (e1 * f0End μ τ bμ hμ - f0End μ τ bμ hμ * e1) (basis μ τ bμ hμ k) =
          denseCoeffB μ τ bμ k • basis μ τ bμ hμ k := h1End_basis k
      simp only [mul_apply_eq_comp]
      rw [hh1_k, hh2_k, map_smul, map_smul, hh2_k, hh1_k, smul_smul, smul_smul, mul_comm])

noncomputable instance : Module YangianSl2 (DenseModule μ τ bμ hμ) :=
  Module.compHom (DenseModule μ τ bμ hμ) (evalAlgHom μ τ bμ hμ).toRingHom

instance : IsScalarTower ℂ YangianSl2 (DenseModule μ τ bμ hμ) where
  smul_assoc c y u := by
    change (evalAlgHom μ τ bμ hμ (c • y)) u = c • (evalAlgHom μ τ bμ hμ y) u
    rw [map_smul, LinearMap.smul_apply]

theorem xPlus_zero_basis (k : ℤ) :
    sl2E 0 • basis μ τ bμ hμ k = aCoeff τ (μ + 2 * (k : ℂ)) • basis μ τ bμ hμ (k + 1) := by
  change (evalAlgHom μ τ bμ hμ (sl2E 0)) (basis μ τ bμ hμ k) = _
  dsimp only [evalAlgHom]
  rw [Yangian.liftSl2FromLow_sl2E_zero]
  exact e0End_basis k

theorem xMinus_zero_basis (k : ℤ) :
    sl2F 0 • basis μ τ bμ hμ k = basis μ τ bμ hμ (k - 1) := by
  change (evalAlgHom μ τ bμ hμ (sl2F 0)) (basis μ τ bμ hμ k) = _
  dsimp only [evalAlgHom]
  rw [Yangian.liftSl2FromLow_sl2F_zero]
  exact f0End_basis k

theorem h_zero_basis (k : ℤ) :
    sl2H 0 • basis μ τ bμ hμ k = (μ + 2 * (k : ℂ)) • basis μ τ bμ hμ k := by
  change (evalAlgHom μ τ bμ hμ (sl2H 0)) (basis μ τ bμ hμ k) = _
  dsimp only [evalAlgHom]
  rw [Yangian.liftSl2FromLow_sl2H_zero]
  exact h0End_basis k

theorem h_one_basis (k : ℤ) :
    sl2H 1 • basis μ τ bμ hμ k = denseCoeffB μ τ bμ k • basis μ τ bμ hμ k := by
  change (evalAlgHom μ τ bμ hμ (sl2H 1)) (basis μ τ bμ hμ k) = _
  dsimp only [evalAlgHom]
  rw [Yangian.liftSl2FromLow_sl2H_one]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, sq, tEnd_basis,
    h0End_basis, map_smul, smul_smul, ← add_smul]
  congr 1; ring

/-- The weight space of weight $\mu + 2k$ in $V(\mu, \tau, b_\mu)$ is spanned by
$v_{\mu+2k}$. -/
theorem weightSpace_eq_span (μ τ bμ : ℂ) (hμ : μ ≠ 0) (k : ℤ) :
    sl2WeightSpace (DenseModule μ τ bμ hμ) (μ + 2 * (k : ℂ)) =
      Submodule.span ℂ {basis μ τ bμ hμ k} := by
  apply le_antisymm
  · intro x hx
    rw [← basis_sum_repr (basis μ τ bμ hμ) x]
    have h0 : ∀ j : ℤ, sl2H 0 • basis μ τ bμ hμ j =
        (μ + 2 * (j : ℂ)) • basis μ τ bμ hμ j :=
      fun j ↦ h_zero_basis j
    have hyc : ∀ (y : YangianSl2) (c : ℂ) (u : DenseModule μ τ bμ hμ),
        y • (c • u) = c • (y • u) := fun y c u ↦
      (evalAlgHom μ τ bμ hμ y).map_smul c u
    have hcoord : ∀ m ∈ ((basis μ τ bμ hμ).repr x).support, m ≠ k →
        (basis μ τ bμ hμ).repr x m = 0 := by
      intro m hm hmk
      have h_eq := hx
      rw [Yangian.mem_sl2WeightSpace_iff] at h_eq
      conv_lhs at h_eq => rw [← basis_sum_repr (basis μ τ bμ hμ) x]
      rw [Finset.smul_sum] at h_eq
      have hc := congr_arg ((basis μ τ bμ hμ).coord m) h_eq
      rw [map_sum, map_smul, Finset.sum_eq_single m] at hc
      · simp only [Module.Basis.coord_apply] at hc
        rw [hyc, h0, LinearEquiv.map_smul, LinearEquiv.map_smul, Module.Basis.repr_self,
          Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one] at hc
        have hne : μ + 2 * (m : ℂ) ≠ μ + 2 * (k : ℂ) := by
          intro heq'
          have hmk' : (m : ℂ) = (k : ℂ) := by linear_combination heq' / 2
          exact hmk (Int.cast_injective hmk')
        have hzero : ((μ + 2 * (m : ℂ)) - (μ + 2 * (k : ℂ))) *
            (basis μ τ bμ hμ).repr x m = 0 := by linear_combination hc
        exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)
      · intro i _ him
        simp only [Module.Basis.coord_apply]
        rw [hyc, h0, LinearEquiv.map_smul, LinearEquiv.map_smul, Module.Basis.repr_self,
          Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_eq_of_ne (Ne.symm him),
          smul_zero, smul_zero]
      · intro hnot; exact absurd hm hnot
    rw [Finset.sum_eq_single k (fun m hm hmk ↦ by rw [hcoord m hm hmk, zero_smul])
      (fun hk ↦ by rw [Finsupp.notMem_support_iff.mp hk, zero_smul])]
    exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
  · rw [Submodule.span_singleton_le_iff_mem, Yangian.mem_sl2WeightSpace_iff]
    exact h_zero_basis k

/-- Every `DenseModule μ τ bμ hμ` ($\mu \neq 0$) is a weight module whose weight space of
weight $\mu + 2k$ is 1-dimensional. -/
theorem isWeightModule_and_oneDim :
    IsSl2WeightModule (DenseModule μ τ bμ hμ) ∧
      ∀ k : ℤ,
        Module.finrank ℂ (sl2WeightSpace (DenseModule μ τ bμ hμ) (μ + 2 * (k : ℂ))) = 1 := by
  have hmem : ∀ k : ℤ,
      basis μ τ bμ hμ k ∈ sl2WeightSpace (DenseModule μ τ bμ hμ) (μ + 2 * (k : ℂ)) := by
    intro k
    rw [Yangian.mem_sl2WeightSpace_iff]
    exact h_zero_basis k
  have hsup : (⨆ ν : ℂ, sl2WeightSpace (DenseModule μ τ bμ hμ) ν) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [← basis_sum_repr (basis μ τ bμ hμ) x]
    refine sum_mem fun k _ ↦ ?_
    exact Submodule.mem_iSup_of_mem (μ + 2 * (k : ℂ))
      ((sl2WeightSpace _ _).smul_mem _ (hmem k))
  refine ⟨?_, fun k ↦ ?_⟩
  · have hint : DirectSum.IsInternal (sl2WeightSpace (DenseModule μ τ bμ hμ)) :=
      DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
        (Yangian.sl2WeightSpace_iSupIndep _) hsup
    exact (Yangian.isSl2WeightModule_iff (DenseModule μ τ bμ hμ)).mpr hint
  · rw [weightSpace_eq_span μ τ bμ hμ k]
    exact finrank_span_singleton ((basis μ τ bμ hμ).ne_zero k)

/-- **Remark 3.2**: When $\tau \neq (\mu + 2k + 1)^2$ for all $k \in \mathbb{Z}$
(equivalently $a_{\mu+2k} \neq 0$ for all $k \in \mathbb{Z}$), $V(\mu, \tau, b_\mu)$ is a
simple $\mathrm{Y}(\mathfrak{sl}_{2})$-module. -/
theorem isSimpleModule (ha : ∀ k : ℤ, aCoeff τ (μ + 2 * (k : ℂ)) ≠ 0) :
    IsSimpleModule YangianSl2 (DenseModule μ τ bμ hμ) := by
  have halg : ∀ (c : ℂ) (u : DenseModule μ τ bμ hμ),
      algebraMap ℂ YangianSl2 c • u = c • u := fun c u ↦
    algebraMap_smul YangianSl2 c u
  have hyc : ∀ (y : YangianSl2) (c : ℂ) (u : DenseModule μ τ bμ hμ),
      y • (c • u) = c • (y • u) := fun y c u ↦
    (evalAlgHom μ τ bμ hμ y).map_smul c u
  refine
    { exists_pair_ne := ⟨⊥, ⊤, fun h ↦
        (basis μ τ bμ hμ).ne_zero 0 ((Submodule.mem_bot YangianSl2).mp (h ▸ Submodule.mem_top))⟩
      eq_bot_or_eq_top := fun W ↦ ?_ }
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    rw [eq_top_iff]
    obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have h_basis_in : ∀ k : ℤ, basis μ τ bμ hμ k ∈ W := by
      have hex_one : ∃ k₀ : ℤ, basis μ τ bμ hμ k₀ ∈ W := by
        have hsupp_ne : x.toFinsupp.support.Nonempty :=
          Finsupp.support_nonempty_iff.mpr fun h0 ↦ hx0 (DenseModule.ext h0)
        let kmax := x.toFinsupp.support.max' hsupp_ne
        have hkmax_mem : kmax ∈ x.toFinsupp.support := Finset.max'_mem _ _
        have hc_ne : x.toFinsupp kmax ≠ 0 := Finsupp.mem_support_iff.mp hkmax_mem
        let S : List ℤ := (x.toFinsupp.support.erase kmax).toList
        let op (m : ℤ) : YangianSl2 := sl2H 0 - algebraMap ℂ YangianSl2 (μ + 2 * (m : ℂ))
        have hop_basis : ∀ (m j : ℤ),
            op m • basis μ τ bμ hμ j = (2 * ((j : ℂ) - (m : ℂ))) • basis μ τ bμ hμ j := by
          intro m j
          dsimp only [op]
          rw [sub_smul, h_zero_basis, halg, ← sub_smul]
          congr 1; ring
        have hprod_basis : ∀ (L : List ℤ) (j : ℤ),
            (L.map op).prod • basis μ τ bμ hμ j =
              (L.map fun m : ℤ ↦ 2 * ((j : ℂ) - (m : ℂ))).prod • basis μ τ bμ hμ j := by
          intro L
          induction L with
          | nil => intro j; simp
          | cons a L ih =>
            intro j
            simp only [List.map_cons, List.prod_cons]
            rw [mul_smul, ih, hyc, hop_basis, smul_smul, mul_comm]
        let P : YangianSl2 := (S.map op).prod
        let c : ℂ := (S.map fun m : ℤ ↦ 2 * ((kmax : ℂ) - (m : ℂ))).prod
        have hcP_ne : c ≠ 0 := by
          refine List.prod_ne_zero ?_
          intro h0
          rcases List.mem_map.mp h0 with ⟨m, hm, hm0⟩
          have hmk : m ≠ kmax := (Finset.mem_erase.mp (Finset.mem_toList.mp hm)).1
          have hsub : (kmax : ℂ) - (m : ℂ) ≠ 0 :=
            sub_ne_zero.mpr (fun h ↦ hmk (Int.cast_injective h).symm)
          exact mul_ne_zero two_ne_zero hsub hm0
        have hPx_eq : P • x = (x.toFinsupp kmax * c) • basis μ τ bμ hμ kmax := by
          conv_lhs => rw [← basis_sum_repr (basis μ τ bμ hμ) x, Finset.smul_sum]
          simp only [P, hyc, hprod_basis, smul_smul]
          rw [Finset.sum_eq_single kmax]
          · rfl
          · intro m hm hmk
            have hmS : m ∈ S := Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hmk, hm⟩)
            have hmem0 : (0 : ℂ) ∈ S.map fun i : ℤ ↦ 2 * ((m : ℂ) - (i : ℂ)) :=
              List.mem_map.mpr ⟨m, hmS, by ring⟩
            have hprod0 : (S.map fun i : ℤ ↦ 2 * ((m : ℂ) - (i : ℂ))).prod = 0 :=
              List.prod_eq_zero hmem0
            rw [hprod0, mul_zero, zero_smul]
          · intro hk; exact absurd hkmax_mem hk
        have hmem_smul : (x.toFinsupp kmax * c) • basis μ τ bμ hμ kmax ∈ W := by
          rw [← hPx_eq]
          exact W.smul_mem P hxW
        have hmem_inv :
            (x.toFinsupp kmax * c)⁻¹ • ((x.toFinsupp kmax * c) • basis μ τ bμ hμ kmax) ∈ W := by
          rw [← halg]
          exact W.smul_mem _ hmem_smul
        rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero hc_ne hcP_ne), one_smul] at hmem_inv
        exact ⟨kmax, hmem_inv⟩
      rcases hex_one with ⟨k₀, hk₀⟩
      intro k
      rcases le_total k k₀ with hle | hge
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hle)
        have hpow : ∀ m : ℕ, basis μ τ bμ hμ (k₀ - (m : ℤ)) ∈ W := by
          intro m
          induction m with
          | zero => simpa using hk₀
          | succ m ihm =>
            have h1 := W.smul_mem (sl2F 0) ihm
            rw [xMinus_zero_basis] at h1
            have heq : k₀ - (m : ℤ) - 1 = k₀ - ((m + 1 : ℕ) : ℤ) := by push_cast; ring
            rwa [heq] at h1
        have heq : k₀ - (n : ℤ) = k := by omega
        simpa [heq] using hpow n
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hge)
        have hpow : ∀ m : ℕ, basis μ τ bμ hμ (k₀ + (m : ℤ)) ∈ W := by
          intro m
          induction m with
          | zero => simpa using hk₀
          | succ m ihm =>
            have h1 := W.smul_mem (sl2E 0) ihm
            rw [xPlus_zero_basis] at h1
            have h2 := W.smul_mem (algebraMap ℂ YangianSl2
              (aCoeff τ (μ + 2 * ((k₀ + (m : ℤ) : ℤ) : ℂ)))⁻¹) h1
            rw [halg, smul_smul, inv_mul_cancel₀ (ha _), one_smul] at h2
            have heq : k₀ + (m : ℤ) + 1 = k₀ + ((m + 1 : ℕ) : ℤ) := by push_cast; ring
            rwa [heq] at h2
        have heq : k₀ + (n : ℤ) = k := by omega
        simpa [heq] using hpow n
    intro y _
    rw [← basis_sum_repr (basis μ τ bμ hμ) y]
    refine sum_mem fun k _ ↦ ?_
    rw [← halg]
    exact W.smul_mem _ (h_basis_in k)

/-- Every `DenseModule μ τ bμ hμ` is infinite-dimensional over $\mathbb{C}$. -/
theorem infinite_dimensional : ¬ Module.Finite ℂ (DenseModule μ τ bμ hμ) := by
  intro hfin
  exact @not_finite ℤ _
    (@Finite.of_fintype ℤ (FiniteDimensional.fintypeBasisIndex (basis μ τ bμ hμ)))

/-- Uniqueness up to $\mathrm{Y}(\mathfrak{sl}_{2})$-module isomorphism (Section 3 &
Theorem 1.1(4)): any $\mathrm{Y}(\mathfrak{sl}_{2})$-module $V$ with an
$\mathfrak{sl}_{2}$-dense basis $\{v_{\mu+2k}\}$ ($\mu \neq 0$) on which $H_1$ acts
diagonally is isomorphic to $V(\mu, \tau, b_\mu)$. -/
noncomputable def iso_of_dense_basis {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module YangianSl2 V] [IsScalarTower ℂ YangianSl2 V]
    {μ τ : ℂ} (hμ : μ ≠ 0) {B : Module.Basis ℤ ℂ V} (hB : IsSl2DenseBasis μ τ B)
    (b : ℤ → ℂ) (hb : ∀ k : ℤ, sl2H 1 • B k = b k • B k) :
    V ≃ₗ[YangianSl2] DenseModule μ τ (b 0) hμ := by
  have ⟨hxm, hxp, hh0, _⟩ := (isSl2DenseBasis_iff μ τ B).mp hB
  let e : V ≃ₗ[ℂ] DenseModule μ τ (b 0) hμ :=
    B.equiv (basis μ τ (b 0) hμ) (Equiv.refl ℤ)
  have he_basis : ∀ k : ℤ, e (B k) = basis μ τ (b 0) hμ k := fun k ↦
    B.equiv_apply k _ _
  have hycV : ∀ (y : YangianSl2) (c : ℂ) (v : V), y • (c • v) = c • (y • v) := fun y c v ↦ by
    rw [← algebraMap_smul YangianSl2 c v, ← mul_smul, ← Algebra.commutes, mul_smul,
      algebraMap_smul]
  have hyc : ∀ (y : YangianSl2) (c : ℂ) (u : DenseModule μ τ (b 0) hμ),
      y • (c • u) = c • (y • u) := fun y c u ↦
    (evalAlgHom μ τ (b 0) hμ y).map_smul c u
  have halg : ∀ (c : ℂ) (u : DenseModule μ τ (b 0) hμ),
      algebraMap ℂ YangianSl2 c • u = c • u := fun c u ↦
    algebraMap_smul YangianSl2 c u
  have he_y : ∀ (a : YangianSl2) (v : V), e (a • v) = a • e v := by
    intro a
    have ha_mem :
        a ∈ Algebra.adjoin ℂ ({sl2E 0, sl2F 0, sl2H 0, sl2H 1} : Set YangianSl2) := by
      rw [lemma2_4_adjoin_lowGenerators]
      exact Algebra.mem_top
    induction ha_mem using Algebra.adjoin_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      intro v
      rw [← basis_sum_repr B v, Finset.smul_sum, map_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hycV, e.map_smul, e.map_smul, hyc, he_basis]
      congr 1
      rcases hx with rfl | rfl | rfl | rfl
      · rw [hxp, map_smul, he_basis, xPlus_zero_basis]
      · rw [hxm, he_basis, xMinus_zero_basis]
      · rw [hh0, map_smul, he_basis, h_zero_basis]
      · rw [hb, map_smul, he_basis, h_one_basis, proposition3_1_closed_form hμ hB b hb k]
    | algebraMap c =>
      intro v
      rw [algebraMap_smul, e.map_smul, halg]
    | add x y _ _ ihx ihy =>
      intro v
      rw [add_smul, map_add, ihx v, ihy v, add_smul]
    | mul x y _ _ ihx ihy =>
      intro v
      rw [mul_smul, ihx (y • v), ihy v, mul_smul]
  exact
    { toFun := e
      map_add' := e.map_add'
      map_smul' := he_y
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv }

/-- Joint non-vacuity witness for Remark 3.2 at $\mu = \frac{1}{2}$, $\tau = 0$, $b_\mu = 0$:
the parameters satisfy $a_{\mu + 2k} \neq 0$ for all $k \in \mathbb{Z}$, and
$V(\frac{1}{2}, 0, 0)$ is an infinite-dimensional simple weight module with 1-dimensional
weight spaces. -/
theorem nonvacuity :
    ∃ (μ τ bμ : ℂ) (hμ : μ ≠ 0),
      (∀ k : ℤ, aCoeff τ (μ + 2 * (k : ℂ)) ≠ 0) ∧
      IsSl2WeightModule (DenseModule μ τ bμ hμ) ∧
      IsSimpleModule YangianSl2 (DenseModule μ τ bμ hμ) ∧
      ¬ Module.Finite ℂ (DenseModule μ τ bμ hμ) ∧
      ∀ k : ℤ,
        Module.finrank ℂ (sl2WeightSpace (DenseModule μ τ bμ hμ) (μ + 2 * (k : ℂ))) = 1 := by
  have hμ : ((1 : ℂ) / 2) ≠ 0 := by norm_num
  have ha : ∀ k : ℤ, aCoeff 0 ((1 : ℂ) / 2 + 2 * (k : ℂ)) ≠ 0 := by
    intro k hk
    rw [aCoeff_def] at hk
    have hsq : ((1 : ℂ) / 2 + 2 * (k : ℂ) + 1) ^ 2 = 0 := by linear_combination -4 * hk
    have hlin : (1 : ℂ) / 2 + 2 * (k : ℂ) + 1 = 0 := sq_eq_zero_iff.mp hsq
    have hcast : ((4 * k + 3 : ℤ) : ℂ) = 0 := by
      push_cast
      linear_combination 2 * hlin
    have hz : 4 * k + 3 = 0 := Int.cast_eq_zero.mp hcast
    omega
  refine ⟨(1 : ℂ) / 2, 0, 0, hμ, ha, ?_, ?_, ?_, ?_⟩
  · exact (isWeightModule_and_oneDim (μ := (1 : ℂ) / 2) (τ := 0) (bμ := 0) (hμ := hμ)).1
  · exact isSimpleModule ha
  · exact infinite_dimensional
  · exact (isWeightModule_and_oneDim (μ := (1 : ℂ) / 2) (τ := 0) (bμ := 0) (hμ := hμ)).2

end DenseModule

end ExplicitDenseModule

end Papers.arxiv_2207_04432
