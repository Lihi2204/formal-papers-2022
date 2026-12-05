module

/- Source paper attribution (adapted work):
   Adapted from: Kyung Soo Rim, "Analytic Implicit Functions", arXiv:2207.04605 (v1),
   https://arxiv.org/abs/2207.04605.
   Copyright (c) 2022 Kyung Soo Rim, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author or licensors is implied.
   See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2207_04605.Defs
public import Papers.arxiv_2207_04605.VandermondeTensor
public import Papers.arxiv_2207_04605.PolynomialImplicit

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity

/-!
# Equispaced Histopolation Operator, Monomial Error Bounds, and Power-Series Tails

Formalization of the equispaced multivariate histopolation operator for Section 4 (`\label{aif}`)
of Kyung Soo Rim's *Analytic Implicit Functions* (`arXiv:2207.04605v1`), exponential monomial
convergence via the equispaced nodal polynomial and Cauchy circle integrals, and the repaired
multivariate power-series tail estimate.

## Main declarations

* `histoCoeffs`, `histoPoly`, `continuous_histoPoly`, `setIntegral_gridBlock_histoPoly`,
  `histoPoly_eq_of_setIntegral_eq`, `histoPoly_smul`, `histoPoly_add`, `histoPoly_finset_sum`,
  `hasSum_histoPoly`, `histoPoly_tsum`, `histoPoly_comp_affine`: $n$D equispaced histopolation.
* `histoPoly1D`, `continuous_histoPoly1D`, `setIntegral_Icc_histoPoly1D`,
  `histoPoly1D_eq_of_setIntegral_Icc_eq`, `histoPoly_prod`, `histoPoly1D_pow_eq_of_lt`,
  `histoPoly_monomial_eq_of_lt`: 1D histopolation, tensor-product factorization, and exactness.
* `equiNode`, `equiNodalPoly`, `abs_eval_equiNodalPoly_le`, `abs_eval_derivative_equiNodalPoly_le`,
  `eval_equiNodalPoly_le_norm`, `eval_equiNodalPoly_ge`, `abs_eval_equiNodalPoly_div_norm_le`,
  `abs_eval_derivative_equiNodalPoly_div_norm_le`: equispaced nodal polynomial bounds.
* `norm_histoPoly1D_pow_sub_le`, `exists_histoPoly1D_pow_bound`, `exists_histoPoly_monomial_bound`,
  `summable_abs_mul_pow_sum`, `powerSeries_tail_bound`: monomial errors and repaired tail bound.

## Source correspondence & errata

Corresponds to `Implicit_function_theorem2022-v12_final.tex`, Section 4 (lines 955–1020). In
display `\eqref{vanish of tail}` (lines 983–991), `{β | ∃ k, N ≤ β_k}` is reduced to
`{β | N ≤ β_1}` without summing over the `n` coordinates and `C` is dropped between lines 987 and
988; `powerSeries_tail_bound` proves the repaired bound `n * C * ((1 + δ) / δ) ^ n * (1 + δ)⁻¹ ^ N`.
-/

public section

open MeasureTheory Set Filter Polynomial
open scoped ENNReal Topology Real

namespace Papers.arxiv_2207_04605

/-! ### Equispaced $n$D and 1D Histopolation Operators -/

section HistopolationOperator

variable {n : ℕ}

/-- Coefficient tensor of the $n$-dimensional equispaced histopolant of `g` on `boxRect ξ η`
centered at `a` with grid shape `N`. -/
noncomputable def histoCoeffs (ξ η a : Fin n → ℝ) (N : Fin n → ℕ)
    (g : (Fin n → ℝ) → ℝ) : (∀ k, Fin (N k)) → ℝ :=
  hadamardTensor (weightTensor N)
    (contractAllModes (fun k ↦ (diffVandermonde (ξ k) (η k) (a k) (N k))⁻¹)
      (fun α ↦ ∫ x in gridBlock ξ η N α, g x))

theorem histoCoeffs_def (ξ η a : Fin n → ℝ) (N : Fin n → ℕ) (g : (Fin n → ℝ) → ℝ) :
    histoCoeffs ξ η a N g =
      hadamardTensor (weightTensor N)
        (contractAllModes (fun k ↦ (diffVandermonde (ξ k) (η k) (a k) (N k))⁻¹)
          (fun α ↦ ∫ x in gridBlock ξ η N α, g x)) := by rfl

/-- The $n$-dimensional equispaced polynomial histopolant of `g` on `boxRect ξ η` centered at `a`
with grid shape `N`. -/
noncomputable def histoPoly (ξ η a : Fin n → ℝ) (N : Fin n → ℕ)
    (g : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  evalGridPoly N (histoCoeffs ξ η a N g) a

theorem histoPoly_def (ξ η a : Fin n → ℝ) (N : Fin n → ℕ) (g : (Fin n → ℝ) → ℝ) :
    histoPoly ξ η a N g = evalGridPoly N (histoCoeffs ξ η a N g) a := by rfl

/-- Continuity of `histoPoly ξ η a N g` on `Fin n → ℝ`. -/
theorem continuous_histoPoly (ξ η a : Fin n → ℝ) (N : Fin n → ℕ) (g : (Fin n → ℝ) → ℝ) :
    Continuous (histoPoly ξ η a N g) := by
  rw [histoPoly_def]; exact continuous_evalGridPoly N (histoCoeffs ξ η a N g) a

/-- On a non-degenerate grid, `histoPoly ξ η a N g` reproduces the integral of `g` over every
grid block `gridBlock ξ η N α`. -/
theorem setIntegral_gridBlock_histoPoly {ξ η a : Fin n → ℝ} {N : Fin n → ℕ}
    (hξη : ∀ k, ξ k < η k) (hN : ∀ k, 0 < N k) (g : (Fin n → ℝ) → ℝ) (α : ∀ k, Fin (N k)) :
    ∫ x in gridBlock ξ η N α, histoPoly ξ η a N g x = ∫ x in gridBlock ξ η N α, g x := by
  rw [histoPoly_def, histoCoeffs_def]
  exact setIntegral_gridBlock_evalGridPoly_hadamardTensor_inv hξη hN
    (fun γ ↦ ∫ x in gridBlock ξ η N γ, g x) α

/-- Uniqueness of the equispaced histopolant from its grid-block integrals. -/
theorem histoPoly_eq_of_setIntegral_eq {ξ η a : Fin n → ℝ} {N : Fin n → ℕ}
    {g : (Fin n → ℝ) → ℝ} {c : (∀ k, Fin (N k)) → ℝ}
    (hξη : ∀ k, ξ k < η k) (hN : ∀ k, 0 < N k)
    (h : ∀ α : ∀ k, Fin (N k),
      ∫ x in gridBlock ξ η N α, evalGridPoly N c a x = ∫ x in gridBlock ξ η N α, g x) :
    histoPoly ξ η a N g = evalGridPoly N c a := by
  have hc : c = histoCoeffs ξ η a N g := by
    rw [histoCoeffs_def]; exact eq_hadamardTensor_inv_of_setIntegral_gridBlock_eq hξη hN h
  rw [histoPoly_def, ← hc]

private theorem histoPoly_eq_sum_sum (ξ η a : Fin n → ℝ) (N : Fin n → ℕ)
    (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    histoPoly ξ η a N g x =
      ∑ β : (∀ k, Fin (N k)), ∑ α : (∀ k, Fin (N k)),
        (weightTensor N β *
          (∏ k : Fin n, (diffVandermonde (ξ k) (η k) (a k) (N k))⁻¹ (β k) (α k)) *
          (∏ k : Fin n, (x k - a k) ^ (β k : ℕ))) * (∫ y in gridBlock ξ η N α, g y) := by
  rw [histoPoly_def, evalGridPoly_def]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [histoCoeffs_def, hadamardTensor_apply, contractAllModes_eq_sum_prod, Finset.mul_sum,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Scalar homogeneity of `histoPoly`. -/
theorem histoPoly_smul (ξ η a : Fin n → ℝ) (N : Fin n → ℕ)
    (r : ℝ) (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    histoPoly ξ η a N (fun y ↦ r * g y) x = r * histoPoly ξ η a N g x := by
  simp_rw [histoPoly_eq_sum_sum, integral_const_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Additivity of `histoPoly` on functions integrable on `boxRect ξ η`. -/
theorem histoPoly_add {ξ η a : Fin n → ℝ} {N : Fin n → ℕ}
    {g₁ g₂ : (Fin n → ℝ) → ℝ} (hξη : ∀ k, ξ k ≤ η k) (hN : ∀ k, 0 < N k)
    (hg₁ : IntegrableOn g₁ (boxRect ξ η) volume) (hg₂ : IntegrableOn g₂ (boxRect ξ η) volume)
    (x : Fin n → ℝ) :
    histoPoly ξ η a N (fun y ↦ g₁ y + g₂ y) x =
      histoPoly ξ η a N g₁ x + histoPoly ξ η a N g₂ x := by
  simp_rw [histoPoly_eq_sum_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  have hsub := gridBlock_subset_boxRect hξη hN α
  rw [integral_add (hg₁.mono_set hsub) (hg₂.mono_set hsub), mul_add]

/-- Finite-sum linearity of `histoPoly` on functions integrable on `boxRect ξ η`. -/
theorem histoPoly_finset_sum {ι : Type*} {ξ η a : Fin n → ℝ} {N : Fin n → ℕ}
    (hξη : ∀ k, ξ k ≤ η k) (hN : ∀ k, 0 < N k) (s : Finset ι) (g : ι → (Fin n → ℝ) → ℝ)
    (hg : ∀ i ∈ s, IntegrableOn (g i) (boxRect ξ η) volume) (x : Fin n → ℝ) :
    histoPoly ξ η a N (fun y ↦ ∑ i ∈ s, g i y) x = ∑ i ∈ s, histoPoly ξ η a N (g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [histoPoly_eq_sum_sum]
  | @insert i t hit ih =>
    simp_rw [Finset.sum_insert hit]
    rw [histoPoly_add hξη hN (hg i (Finset.mem_insert_self i t))
        (integrable_finsetSum t fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)]

/-- Term-by-term `HasSum` interchange for `histoPoly` on a countable family with summable `L¹`
norms over `boxRect ξ η`. -/
theorem hasSum_histoPoly {ι : Type*} [Countable ι] {ξ η a : Fin n → ℝ} {N : Fin n → ℕ}
    {g : ι → (Fin n → ℝ) → ℝ} (hξη : ∀ k, ξ k ≤ η k) (hN : ∀ k, 0 < N k)
    (hg_int : ∀ i : ι, IntegrableOn (g i) (boxRect ξ η) volume)
    (hg_sum : Summable fun i : ι ↦ ∫ y in boxRect ξ η, ‖g i y‖) (x : Fin n → ℝ) :
    HasSum (fun i ↦ histoPoly ξ η a N (g i) x) (histoPoly ξ η a N (fun y ↦ ∑' i, g i y) x) := by
  have hblock : ∀ α : ∀ k, Fin (N k),
      HasSum (fun i ↦ ∫ y in gridBlock ξ η N α, g i y) (∫ y in gridBlock ξ η N α, ∑' i, g i y) :=
    fun α ↦
      have hsub := gridBlock_subset_boxRect hξη hN α
      hasSum_integral_of_summable_integral_norm (fun i ↦ (hg_int i).mono_set hsub)
        (Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
          (fun i ↦ setIntegral_mono_set (hg_int i).norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (Eventually.of_forall fun _ hx ↦ hsub hx)) hg_sum)
  simp_rw [histoPoly_eq_sum_sum]
  exact hasSum_sum fun _ _ ↦ hasSum_sum fun α _ ↦ (hblock α).mul_left _

/-- Term-by-term `tsum` interchange for `histoPoly` on a countable family with summable `L¹` norms
over `boxRect ξ η`. -/
theorem histoPoly_tsum {ι : Type*} [Countable ι] {ξ η a : Fin n → ℝ} {N : Fin n → ℕ}
    {g : ι → (Fin n → ℝ) → ℝ} (hξη : ∀ k, ξ k ≤ η k) (hN : ∀ k, 0 < N k)
    (hg_int : ∀ i : ι, IntegrableOn (g i) (boxRect ξ η) volume)
    (hg_sum : Summable fun i : ι ↦ ∫ y in boxRect ξ η, ‖g i y‖) (x : Fin n → ℝ) :
    histoPoly ξ η a N (fun y ↦ ∑' i, g i y) x = ∑' i, histoPoly ξ η a N (g i) x :=
  (hasSum_histoPoly hξη hN hg_int hg_sum x).tsum_eq.symm

private theorem setIntegral_gridBlock_comp_affine {a r : Fin n → ℝ} {N : Fin n → ℕ}
    (hr : ∀ k, 0 < r k) (h : (Fin n → ℝ) → ℝ) (α : ∀ k, Fin (N k)) :
    ∫ y in gridBlock (fun k ↦ a k - r k) (fun k ↦ a k + r k) N α,
        h (fun k ↦ (y k - a k) / r k) =
      (∏ k : Fin n, r k) * ∫ u in gridBlock (fun _ ↦ -1) (fun _ ↦ 1) N α, h u := by
  let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    ⟨⟨fun u k ↦ a k + r k * u k, fun y k ↦ (y k - a k) / r k,
        fun u ↦ funext fun k ↦ by field_simp [(hr k).ne']; ring,
        fun y ↦ funext fun k ↦ by field_simp [(hr k).ne']; ring⟩,
      (continuous_pi fun k ↦ by fun_prop :
        Continuous fun u : Fin n → ℝ ↦ fun k ↦ a k + r k * u k).measurable,
      (continuous_pi fun k ↦ by fun_prop :
        Continuous fun y : Fin n → ℝ ↦ fun k ↦ (y k - a k) / r k).measurable⟩
  have hvol_eq : ENNReal.ofReal (∏ k : Fin n, r k) • (volume.map e) = (volume : Measure _) := by
    rw [volume_pi]; refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [smul_apply, smul_eq_mul, Measure.map_apply e.measurable (.univ_pi hs)]
    have hpre : e ⁻¹' (Set.univ.pi s) =
        Set.univ.pi fun k ↦ (fun t : ℝ ↦ a k + r k * t) ⁻¹' s k := by ext u; simp [e]
    rw [hpre, Measure.pi_pi, ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ (hr k).le),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hmap1 : (volume : Measure ℝ).map (fun t : ℝ ↦ a k + r k * t) =
        ENNReal.ofReal (r k)⁻¹ • (volume : Measure ℝ) := by
      change (volume : Measure ℝ).map ((fun t ↦ a k + t) ∘ (fun t ↦ r k * t)) = _
      rw [← Measure.map_map (measurable_const_add (a k)) (measurable_const_mul (r k)),
        Real.map_volume_mul_left (hr k).ne', abs_of_pos (inv_pos.mpr (hr k)),
        Measure.map_smul, Measure.IsAddLeftInvariant.map_add_left_eq_self]
      exact (measurable_const_add (a k)).aemeasurable
    rw [← Measure.map_apply (by fun_prop : Measurable fun t : ℝ ↦ a k + r k * t) (hs k), hmap1,
      smul_apply, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (hr k).le,
      mul_inv_cancel₀ (hr k).ne', ENNReal.ofReal_one, one_mul]
  have hmem : ∀ u, e u ∈ gridBlock (fun k ↦ a k - r k) (fun k ↦ a k + r k) N α ↔
      u ∈ gridBlock (fun _ ↦ -1) (fun _ ↦ 1) N α := fun u ↦ by
    simp only [gridBlock_def, mem_boxRect, gridStep_def, show ∀ k, e u k = a k + r k * u k from
      fun _ ↦ rfl]
    refine forall_congr' fun k ↦ ?_
    have hpt : ∀ t : ℝ, a k - r k + t * ((a k + r k - (a k - r k)) / (N k : ℝ)) =
        a k + r k * (-1 + t * ((1 - -1) / (N k : ℝ))) := fun t ↦ by ring
    rw [hpt, hpt]
    constructor <;> intro ⟨hl, hu⟩ <;> exact ⟨by nlinarith [hr k], by nlinarith [hr k]⟩
  conv_lhs =>
    rw [← integral_indicator (by rw [gridBlock_def]; exact measurableSet_boxRect _ _), ← hvol_eq,
      integral_smul_measure, ENNReal.toReal_ofReal (Finset.prod_nonneg fun k _ ↦ (hr k).le),
      smul_eq_mul, integral_map_equiv]
  rw [← integral_indicator (by rw [gridBlock_def]; exact measurableSet_boxRect _ _)]
  refine congrArg ((∏ k : Fin n, r k) * ·)
    (congrArg (fun f : (Fin n → ℝ) → ℝ ↦ ∫ u, f u) (_root_.funext fun u ↦ ?_))
  by_cases hu : u ∈ gridBlock (fun _ ↦ -1) (fun _ ↦ 1) N α
  · rw [indicator_of_mem ((hmem u).mpr hu), indicator_of_mem hu]; exact congrArg h (e.left_inv u)
  · rw [indicator_of_notMem (mt (hmem u).mp hu), indicator_of_notMem hu]

/-- Affine invariance of `histoPoly` under coordinatewise translation and positive dilation from
`[-1, 1]^n` to `∏ k, [a k - r k, a k + r k]`. -/
theorem histoPoly_comp_affine {a r : Fin n → ℝ} {N : Fin n → ℕ}
    (hr : ∀ k, 0 < r k) (hN : ∀ k, 0 < N k) (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    histoPoly (fun k ↦ a k - r k) (fun k ↦ a k + r k) a N
        (fun y ↦ g (fun k ↦ (y k - a k) / r k)) x =
      histoPoly (fun _ ↦ -1) (fun _ ↦ 1) 0 N g (fun k ↦ (x k - a k) / r k) := by
  let c' : (∀ k, Fin (N k)) → ℝ := fun β ↦
    histoCoeffs (fun _ ↦ -1) (fun _ ↦ 1) 0 N g β / ∏ k : Fin n, (r k) ^ (β k : ℕ)
  have heval : ∀ y : Fin n → ℝ,
      evalGridPoly N c' a y =
        histoPoly (fun _ ↦ -1) (fun _ ↦ 1) 0 N g (fun k ↦ (y k - a k) / r k) := fun y ↦ by
    rw [histoPoly_def, evalGridPoly_def, evalGridPoly_def]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp only [c', Pi.zero_apply, sub_zero, div_pow, Finset.prod_div_distrib]; ring
  have heq : histoPoly (fun k ↦ a k - r k) (fun k ↦ a k + r k) a N
      (fun y ↦ g (fun k ↦ (y k - a k) / r k)) = evalGridPoly N c' a := by
    refine histoPoly_eq_of_setIntegral_eq (fun k ↦ by linarith [hr k]) hN fun α ↦ ?_
    simp_rw [heval]
    rw [setIntegral_gridBlock_comp_affine hr, setIntegral_gridBlock_comp_affine hr]
    exact congrArg _ (setIntegral_gridBlock_histoPoly (fun _ ↦ by norm_num) hN g α)
  rw [heq, heval]

/-- One-dimensional equispaced polynomial histopolant on `[l, r]` centered at `a` with `M`
uniform subintervals. -/
noncomputable def histoPoly1D (l r a : ℝ) (M : ℕ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  histoPoly ![l] ![r] ![a] ![M] (fun x ↦ h (x 0)) ![t]

theorem histoPoly1D_def (l r a : ℝ) (M : ℕ) (h : ℝ → ℝ) (t : ℝ) :
    histoPoly1D l r a M h t = histoPoly ![l] ![r] ![a] ![M] (fun x ↦ h (x 0)) ![t] := by rfl

/-- Continuity of the 1D equispaced histopolant `histoPoly1D l r a M h`. -/
theorem continuous_histoPoly1D (l r a : ℝ) (M : ℕ) (h : ℝ → ℝ) :
    Continuous (histoPoly1D l r a M h) := by
  have hcomp : histoPoly1D l r a M h =
      (histoPoly ![l] ![r] ![a] ![M] (fun x ↦ h (x 0))) ∘ (fun t : ℝ ↦ ![t]) :=
    funext fun t ↦ histoPoly1D_def l r a M h t
  rw [hcomp]
  exact (continuous_histoPoly _ _ _ _ _).comp
    (continuous_pi fun i ↦ by fin_cases i; exact continuous_id)

private def finOneEquiv (M : ℕ) : (∀ k : Fin 1, Fin (![M] k)) ≃ Fin M where
  toFun α := α 0
  invFun j k := Fin.cases j (fun i ↦ Fin.elim0 i) k
  left_inv _ := funext fun k ↦ Fin.cases rfl (fun i ↦ Fin.elim0 i) k
  right_inv _ := rfl

private theorem setIntegral_gridBlock_one {l r : ℝ} {M : ℕ} (f : ℝ → ℝ)
    (α : ∀ k : Fin 1, Fin (![M] k)) :
    ∫ x in gridBlock ![l] ![r] ![M] α, f (x 0) =
      ∫ t in Icc (l + (α 0 : ℝ) * ((r - l) / (M : ℝ)))
        (l + ((α 0 : ℝ) + 1) * ((r - l) / (M : ℝ))), f t := by
  have hprod : (fun x : Fin 1 → ℝ ↦ f (x 0)) = fun x ↦ ∏ k : Fin 1, f (x k) := by ext x; simp
  rw [hprod, gridBlock_def, setIntegral_boxRect_prod]; simp [gridStep_def]

/-- Integral reproduction of `histoPoly1D` on each of the `M` uniform subintervals of `[l, r]`. -/
theorem setIntegral_Icc_histoPoly1D {l r a : ℝ} {M : ℕ} (hlr : l < r) (hM : 0 < M)
    (h : ℝ → ℝ) (j : Fin M) :
    ∫ t in Icc (l + (j : ℝ) * ((r - l) / (M : ℝ)))
        (l + ((j : ℝ) + 1) * ((r - l) / (M : ℝ))), histoPoly1D l r a M h t =
      ∫ t in Icc (l + (j : ℝ) * ((r - l) / (M : ℝ)))
        (l + ((j : ℝ) + 1) * ((r - l) / (M : ℝ))), h t := by
  let α : ∀ k : Fin 1, Fin (![M] k) := (finOneEquiv M).symm j
  have h1 : ∀ x : Fin 1 → ℝ, histoPoly1D l r a M h (x 0) =
      histoPoly ![l] ![r] ![a] ![M] (fun y ↦ h (y 0)) x := fun x ↦ by
    rw [histoPoly1D_def]; congr 1; ext k; fin_cases k; rfl
  have h2 := setIntegral_gridBlock_histoPoly (ξ := ![l]) (η := ![r]) (a := ![a]) (N := ![M])
    (fun k ↦ by fin_cases k; exact hlr) (fun k ↦ by fin_cases k; exact hM) (fun y ↦ h (y 0)) α
  have hα0 : α 0 = j := rfl
  rw [← hα0, ← setIntegral_gridBlock_one (histoPoly1D l r a M h) α,
    ← setIntegral_gridBlock_one h α]
  simpa only [h1] using h2

/-- Uniqueness for `histoPoly1D`: any univariate polynomial `p` of degree `< M` matching the
subinterval integrals of `h` equals `histoPoly1D l r a M h` everywhere. -/
theorem histoPoly1D_eq_of_setIntegral_Icc_eq {l r a : ℝ} {M : ℕ} {h : ℝ → ℝ} {p : ℝ[X]}
    (hlr : l < r) (hM : 0 < M) (hp : p.natDegree < M)
    (hint : ∀ j : Fin M,
      ∫ t in Icc (l + (j : ℝ) * ((r - l) / (M : ℝ)))
          (l + ((j : ℝ) + 1) * ((r - l) / (M : ℝ))), p.eval t =
        ∫ t in Icc (l + (j : ℝ) * ((r - l) / (M : ℝ)))
          (l + ((j : ℝ) + 1) * ((r - l) / (M : ℝ))), h t) (t : ℝ) :
    histoPoly1D l r a M h t = p.eval t := by
  let q : ℝ[X] := p.comp (X + C a)
  have hq_deg : q.natDegree < M :=
    (Polynomial.natDegree_comp_le.trans_eq (by rw [Polynomial.natDegree_X_add_C, mul_one])).trans_lt
      hp
  let c : (∀ k : Fin 1, Fin (![M] k)) → ℝ := fun β ↦ q.coeff (β 0 : ℕ)
  have heval : ∀ x : Fin 1 → ℝ, evalGridPoly ![M] c ![a] x = p.eval (x 0) := fun x ↦ by
    rw [evalGridPoly_def,
      Fintype.sum_equiv (finOneEquiv M) _ (fun j : Fin M ↦ q.coeff (j : ℕ) * (x 0 - a) ^ (j : ℕ))
        (fun β ↦ by simp only [Fin.prod_univ_one]; rfl),
      Fin.sum_univ_eq_sum_range (fun m ↦ q.coeff m * (x 0 - a) ^ m) M,
      ← Polynomial.eval_eq_sum_range' hq_deg, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, sub_add_cancel]
  have heq : histoPoly ![l] ![r] ![a] ![M] (fun y ↦ h (y 0)) = evalGridPoly ![M] c ![a] := by
    refine histoPoly_eq_of_setIntegral_eq (fun k ↦ by fin_cases k; exact hlr)
      (fun k ↦ by fin_cases k; exact hM) fun α ↦ ?_
    simp_rw [heval]
    rw [setIntegral_gridBlock_one (fun s ↦ p.eval s) α, setIntegral_gridBlock_one h α]
    exact hint (α 0)
  rw [histoPoly1D_def, heq, heval]; rfl

/-- Tensor-product factorization of `histoPoly` on separable functions `∏ k, h k (y k)`. -/
theorem histoPoly_prod {ξ η a : Fin n → ℝ} {N : Fin n → ℕ}
    (hξη : ∀ k, ξ k < η k) (hN : ∀ k, 0 < N k) (h : Fin n → ℝ → ℝ) (x : Fin n → ℝ) :
    histoPoly ξ η a N (fun y ↦ ∏ k : Fin n, h k (y k)) x =
      ∏ k : Fin n, histoPoly1D (ξ k) (η k) (a k) (N k) (h k) (x k) := by
  let c1 : ∀ k : Fin n, Fin (N k) → ℝ := fun k j ↦
    histoCoeffs ![ξ k] ![η k] ![a k] ![N k] (fun u ↦ h k (u 0)) ((finOneEquiv (N k)).symm j)
  have h1d : ∀ k t, histoPoly1D (ξ k) (η k) (a k) (N k) (h k) t =
      ∑ j : Fin (N k), c1 k j * (t - a k) ^ (j : ℕ) := fun k t ↦ by
    rw [histoPoly1D_def, histoPoly_def, evalGridPoly_def]
    refine Fintype.sum_equiv (finOneEquiv (N k)) _ _ fun β ↦ ?_
    have hsymm : (finOneEquiv (N k)).symm (finOneEquiv (N k) β) = β :=
      (finOneEquiv (N k)).left_inv β
    change histoCoeffs ![ξ k] ![η k] ![a k] ![N k] (fun u ↦ h k (u 0)) β *
        (∏ r : Fin 1, (![t] r - ![a k] r) ^ (β r : ℕ)) =
      c1 k (finOneEquiv (N k) β) * (t - a k) ^ (β 0 : ℕ)
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero, c1, hsymm]
  let c : (∀ k, Fin (N k)) → ℝ := fun β ↦ ∏ k : Fin n, c1 k (β k)
  have heval : ∀ y : Fin n → ℝ,
      evalGridPoly N c a y = ∏ k : Fin n, histoPoly1D (ξ k) (η k) (a k) (N k) (h k) (y k) :=
    fun y ↦ by simp_rw [h1d, Fintype.prod_sum, Finset.prod_mul_distrib, evalGridPoly_def, c]
  have heq : histoPoly ξ η a N (fun y ↦ ∏ k : Fin n, h k (y k)) = evalGridPoly N c a := by
    refine histoPoly_eq_of_setIntegral_eq hξη hN fun α ↦ ?_
    simp_rw [heval]; rw [gridBlock_def, setIntegral_boxRect_prod, setIntegral_boxRect_prod]
    exact Finset.prod_congr rfl fun k _ ↦ by
      simpa [gridStep_def] using setIntegral_Icc_histoPoly1D (hξη k) (hN k) (h k) (α k)
  rw [heq, heval]

/-- Exactness of 1D equispaced histopolation on monomials `t ^ m` of degree `m < M`. -/
theorem histoPoly1D_pow_eq_of_lt {l r : ℝ} {M m : ℕ} (hlr : l < r) (hm : m < M) (t : ℝ) :
    histoPoly1D l r 0 M (fun s ↦ s ^ m) t = t ^ m := by
  simpa using histoPoly1D_eq_of_setIntegral_Icc_eq (a := 0) (h := fun s ↦ s ^ m)
    (p := Polynomial.X ^ m) hlr (Nat.lt_of_le_of_lt (Nat.zero_le _) hm)
    (by simpa [Polynomial.natDegree_X_pow] using hm) (fun _ ↦ by simp) t

/-- Exactness of $n$D equispaced histopolation on monomials `∏ k, (y k) ^ (β k)` whenever
`∀ k, β k < N k`. -/
theorem histoPoly_monomial_eq_of_lt {ξ η : Fin n → ℝ} {N β : Fin n → ℕ}
    (hξη : ∀ k, ξ k < η k) (hβ : ∀ k, β k < N k) (x : Fin n → ℝ) :
    histoPoly ξ η 0 N (fun y ↦ ∏ k : Fin n, (y k) ^ (β k)) x = ∏ k : Fin n, (x k) ^ (β k) := by
  rw [histoPoly_prod (h := fun k t ↦ t ^ (β k)) hξη
    (fun k ↦ Nat.lt_of_le_of_lt (Nat.zero_le _) (hβ k))]
  exact Finset.prod_congr rfl fun k _ ↦ histoPoly1D_pow_eq_of_lt (hξη k) (hβ k) (x k)

end HistopolationOperator

/-! ### 1D Equispaced Nodal Polynomial Bounds -/

section EquispacedNodal

/-- Equispaced grid node `-1 + 2 j / N` on `[-1, 1]` for `j : Fin (N + 1)`. -/
noncomputable def equiNode (N : ℕ) (j : Fin (N + 1)) : ℝ :=
  -1 + (2 * (j : ℝ)) / (N : ℝ)

theorem equiNode_def (N : ℕ) (j : Fin (N + 1)) :
    equiNode N j = -1 + (2 * (j : ℝ)) / (N : ℝ) := by rfl

/-- Reflection symmetry `equiNode N (Fin.rev j) = -equiNode N j`. -/
theorem equiNode_rev {N : ℕ} (hN : 0 < N) (j : Fin (N + 1)) :
    equiNode N (Fin.rev j) = -equiNode N j := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [equiNode_def, equiNode_def, Fin.val_rev, Nat.add_sub_add_right,
    Nat.cast_sub (Nat.le_of_lt_succ j.isLt)]
  field_simp [hN0]; ring

/-- Every equispaced node lies in `[-1, 1]`. -/
theorem equiNode_mem_Icc {N : ℕ} (hN : 0 < N) (j : Fin (N + 1)) :
    equiNode N j ∈ Icc (-1 : ℝ) 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hj_le : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  rw [equiNode_def]
  exact ⟨by linarith [show 0 ≤ (2 * (j : ℝ)) / (N : ℝ) by positivity],
    by linarith [(div_le_iff₀ hNpos).mpr (by linarith : 2 * (j : ℝ) ≤ 2 * (N : ℝ))]⟩

private theorem equiNode_injective {N : ℕ} (hN : 0 < N) : Function.Injective (equiNode N) := by
  intro i j hij
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [equiNode_def, equiNode_def] at hij
  have h1 : 2 * (i : ℝ) = 2 * (j : ℝ) := (div_left_inj₀ hN0).mp (by linarith)
  exact Fin.ext (by exact_mod_cast (by linarith : (i : ℝ) = (j : ℝ)))

/-- Equispaced nodal polynomial `ω_N(X) = ∏ j : Fin (N + 1), (X - C (equiNode N j))`. -/
noncomputable def equiNodalPoly (N : ℕ) : ℝ[X] :=
  ∏ j : Fin (N + 1), (Polynomial.X - Polynomial.C (equiNode N j))

theorem equiNodalPoly_def (N : ℕ) :
    equiNodalPoly N = ∏ j : Fin (N + 1), (Polynomial.X - Polynomial.C (equiNode N j)) := by rfl

@[simp]
theorem eval_equiNodalPoly (N : ℕ) (x : ℝ) :
    (equiNodalPoly N).eval x = ∏ j : Fin (N + 1), (x - equiNode N j) := by
  rw [equiNodalPoly_def, eval_prod]; simp

private theorem le_choose_succ_of_le {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    N + 1 ≤ (N + 1).choose m := by
  induction N generalizing m with
  | zero => omega
  | succ N ih =>
    rcases eq_or_lt_of_le hm1 with rfl | hm_gt
    · simp
    · rcases eq_or_lt_of_le hmN with rfl | hm_lt
      · rw [Nat.choose_succ_self_right]
      · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        rw [Nat.choose_succ_succ, Nat.succ_eq_add_one]
        have := Nat.choose_pos (n := N + 1) (k := m') (by omega)
        have := ih (m := m' + 1) (by omega) (by omega)
        omega

private theorem factorial_mul_factorial_le {N k : ℕ} (hk : k < N) :
    (k + 1).factorial * (N - k).factorial ≤ N.factorial := by
  have hch := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hk.le)
  rw [Nat.succ_sub_succ] at hch
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos N)
  calc (N + 1) * ((k + 1).factorial * (N - k).factorial)
      ≤ (N + 1).choose (k + 1) * ((k + 1).factorial * (N - k).factorial) :=
        Nat.mul_le_mul_right _ (le_choose_succ_of_le (Nat.succ_pos k) hk)
    _ = (N + 1) * N.factorial := by rw [← mul_assoc, hch, Nat.factorial_succ]

private theorem exists_equiNode_interval {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ∃ k : Fin N, equiNode N k.castSucc ≤ x ∧ x ≤ equiNode N k.succ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let t : ℝ := (x + 1) * (N : ℝ) / 2
  have ht_def : 2 * t = (x + 1) * (N : ℝ) := by dsimp only [t]; ring
  have ht0 : 0 ≤ t := by nlinarith [hx.1, ht_def]
  have htN : t ≤ (N : ℝ) := by nlinarith [hx.2, ht_def]
  by_cases htop : t = (N : ℝ)
  · refine ⟨⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩, ?_, ?_⟩
    · rw [equiNode_def, Fin.val_castSucc, Nat.cast_sub hN, Nat.cast_one]
      have hx1 : x = 1 := by nlinarith [htop, hNpos, ht_def]
      have hdiv : (2 * ((N : ℝ) - 1)) / (N : ℝ) = 2 - 2 / (N : ℝ) := by field_simp [hNpos.ne']
      rw [hx1, hdiv]; linarith [show 0 ≤ 2 / (N : ℝ) by positivity]
    · rw [equiNode_def, Fin.val_succ,
        show (((N - 1 : ℕ) + 1 : ℕ) : ℝ) = (N : ℝ) by exact_mod_cast Nat.sub_add_cancel hN,
        mul_div_cancel_right₀ _ hNpos.ne']
      linarith [hx.2]
  · refine ⟨⟨⌊t⌋₊, (Nat.floor_lt ht0).mpr (lt_of_le_of_ne htN htop)⟩, ?_, ?_⟩
    · rw [equiNode_def, Fin.val_castSucc]
      linarith [(div_le_iff₀ hNpos).mpr (by nlinarith [Nat.floor_le ht0, ht_def] :
        2 * (⌊t⌋₊ : ℝ) ≤ (x + 1) * (N : ℝ))]
    · rw [equiNode_def, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      linarith [(le_div_iff₀ hNpos).mpr (by nlinarith [(Nat.lt_floor_add_one t).le, ht_def] :
        (x + 1) * (N : ℝ) ≤ 2 * ((⌊t⌋₊ : ℝ) + 1))]

private theorem prod_equiNode_dist_le {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (s : Finset (Fin (N + 1))) :
    ∏ j ∈ s, |x - equiNode N j| ≤ (2 / (N : ℝ)) ^ s.card * (N.factorial : ℝ) := by
  obtain ⟨k, hkl, hku⟩ := exists_equiNode_interval hN hx
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let d : Fin (N + 1) → ℕ := fun j ↦ if j.1 ≤ k.1 then k.1 + 1 - j.1 else j.1 - k.1
  have hmono : ∀ {a b : Fin (N + 1)}, a.1 ≤ b.1 → equiNode N a ≤ equiNode N b := fun {a b} hab ↦ by
    rw [equiNode_def, equiNode_def]
    have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    linarith [div_le_div_of_nonneg_right (by linarith : 2 * (a : ℝ) ≤ 2 * (b : ℝ)) hNpos.le]
  have hfactor : ∀ j : Fin (N + 1), |x - equiNode N j| ≤ (2 / (N : ℝ)) * (d j : ℝ) := fun j ↦ by
    dsimp only [d]; split_ifs with hjk
    · rw [abs_of_nonneg (sub_nonneg.mpr ((hmono hjk).trans hkl))]
      have : equiNode N k.succ - equiNode N j = (2 / (N : ℝ)) * ((k.1 + 1 - j.1 : ℕ) : ℝ) := by
        rw [equiNode_def, equiNode_def, Fin.val_succ, Nat.cast_sub (by omega), Nat.cast_add,
          Nat.cast_one]; ring
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr (hku.trans
          (hmono (by simp only [Fin.val_succ]; omega : k.succ.1 ≤ j.1)))), neg_sub]
      have : equiNode N j - equiNode N k.castSucc = (2 / (N : ℝ)) * ((j.1 - k.1 : ℕ) : ℝ) := by
        rw [equiNode_def, equiNode_def, Fin.val_castSucc, Nat.cast_sub (by omega)]; ring
      linarith
  have hprod_d : (∏ j ∈ s, d j) ≤ N.factorial := by
    have huniv : ∏ j : Fin (N + 1), d j = (k.1 + 1).factorial * (N - k.1).factorial := by
      rw [Fin.prod_univ_eq_prod_range (fun m ↦ if m ≤ k.1 then k.1 + 1 - m else m - k.1) (N + 1),
        ← Finset.prod_range_mul_prod_Ico _ (Nat.succ_le_succ k.isLt.le)]
      congr 1
      · rw [Finset.prod_congr rfl (g := fun m ↦ (k.1 + 1 - 1 - m) + 1) fun m hm ↦ by
          simp only [Finset.mem_range] at hm; simp [Nat.le_of_lt_succ hm]; omega,
          Finset.prod_range_reflect (fun m ↦ m + 1) (k.1 + 1),
          Finset.prod_range_add_one_eq_factorial]
      · rw [← Finset.prod_range_add_one_eq_factorial (N - k.1)]
        exact Finset.prod_bij (fun m _ ↦ m - (k.1 + 1))
          (fun m hm ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hm ⊢; omega)
          (fun m₁ hm₁ m₂ hm₂ h ↦ by simp only [Finset.mem_Ico] at hm₁ hm₂; omega)
          (fun b hb ↦ ⟨b + (k.1 + 1),
            by simp only [Finset.mem_Ico, Finset.mem_range] at hb ⊢; omega, by omega⟩)
          (fun m hm ↦ by
            simp only [Finset.mem_Ico] at hm
            have hnot : ¬ m ≤ k.1 := by omega
            simp only [hnot, ↓reduceIte]; omega)
    exact ((Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ s)
      fun j _ _ ↦ by dsimp only [d]; split_ifs <;> omega).trans_eq huniv).trans
      (factorial_mul_factorial_le k.isLt)
  calc ∏ j ∈ s, |x - equiNode N j|
      ≤ ∏ j ∈ s, ((2 / (N : ℝ)) * (d j : ℝ)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun j _ ↦ hfactor j)
    _ = (2 / (N : ℝ)) ^ s.card * ((∏ j ∈ s, d j : ℕ) : ℝ) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.cast_prod]
    _ ≤ (2 / (N : ℝ)) ^ s.card * (N.factorial : ℝ) := by gcongr

/-- Upper bound `|ω_N(x)| ≤ (2 / N) ^ (N + 1) * N!` on `[-1, 1]`. -/
theorem abs_eval_equiNodalPoly_le {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |(equiNodalPoly N).eval x| ≤ (2 / (N : ℝ)) ^ (N + 1) * (N.factorial : ℝ) := by
  rw [eval_equiNodalPoly, Finset.abs_prod]; simpa using prod_equiNode_dist_le hN hx Finset.univ

/-- Upper bound `|ω_N'(x)| ≤ (N + 1) * (2 / N) ^ N * N!` on `[-1, 1]`. -/
theorem abs_eval_derivative_equiNodalPoly_le {N : ℕ} (hN : 0 < N)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |(equiNodalPoly N).derivative.eval x| ≤
      ((N : ℝ) + 1) * (2 / (N : ℝ)) ^ N * (N.factorial : ℝ) := by
  have hnod : equiNodalPoly N = Lagrange.nodal Finset.univ (equiNode N) := by
    rw [equiNodalPoly_def, Lagrange.nodal_eq]
  rw [hnod, Lagrange.derivative_nodal, eval_finsetSum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i : Fin (N + 1), |(Lagrange.nodal (Finset.univ.erase i) (equiNode N)).eval x|
      ≤ ∑ _i : Fin (N + 1), (2 / (N : ℝ)) ^ N * (N.factorial : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [Lagrange.eval_nodal, Finset.abs_prod]
          simpa using prod_equiNode_dist_le hN hx (Finset.univ.erase i)
    _ = ((N : ℝ) + 1) * (2 / (N : ℝ)) ^ N * (N.factorial : ℝ) := by simp [mul_assoc]

/-- Circle lower bound `ω_N(r) ≤ ‖ω_N(z)‖` for `‖z‖ = r > 1`. -/
theorem eval_equiNodalPoly_le_norm {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : 1 < r)
    {z : ℂ} (hz : ‖z‖ = r) :
    (equiNodalPoly N).eval r ≤ ‖((equiNodalPoly N).map (algebraMap ℝ ℂ)).eval z‖ := by
  have hωC : ((equiNodalPoly N).map (algebraMap ℝ ℂ)).eval z =
      ∏ j : Fin (N + 1), (z - (equiNode N j : ℂ)) := by
    rw [equiNodalPoly_def, Polynomial.map_prod, eval_prod]; simp
  have hrevC : ∏ j : Fin (N + 1), (z - (equiNode N j : ℂ)) =
      ∏ j : Fin (N + 1), (z + (equiNode N j : ℂ)) :=
    Fintype.prod_equiv Fin.revPerm _ _ fun j ↦ by
      change z - (equiNode N j : ℂ) = z + (equiNode N (Fin.rev j) : ℂ)
      rw [equiNode_rev hN j, Complex.ofReal_neg]; ring
  have hrevR : ∏ j : Fin (N + 1), (r - equiNode N j) = ∏ j : Fin (N + 1), (r + equiNode N j) :=
    Fintype.prod_equiv Fin.revPerm _ _ fun j ↦ by
      change r - equiNode N j = r + equiNode N (Fin.rev j); rw [equiNode_rev hN j]; ring
  have hsq_le : ((equiNodalPoly N).eval r) ^ 2 ≤
      ‖((equiNodalPoly N).map (algebraMap ℝ ℂ)).eval z‖ ^ 2 := by
    have hR : ((equiNodalPoly N).eval r) ^ 2 = ∏ j : Fin (N + 1), (r ^ 2 - (equiNode N j) ^ 2) := by
      rw [sq, eval_equiNodalPoly]; conv_lhs => arg 2; rw [hrevR]
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ by ring
    have hC : ‖((equiNodalPoly N).map (algebraMap ℝ ℂ)).eval z‖ ^ 2 =
        ∏ j : Fin (N + 1), ‖z ^ 2 - (equiNode N j : ℂ) ^ 2‖ := by
      rw [sq, ← norm_mul, hωC]; conv_lhs => arg 1; arg 2; rw [hrevC]
      rw [← Finset.prod_mul_distrib, norm_prod]
      exact Finset.prod_congr rfl fun _ _ ↦ by congr 1; ring
    rw [hR, hC]
    refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
    · have hm := equiNode_mem_Icc hN j; nlinarith [hm.1, hm.2]
    · have h1 := norm_sub_norm_le (z ^ 2) ((equiNode N j : ℂ) ^ 2)
      simp only [norm_pow, hz, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1; exact h1
  have hpos : 0 ≤ (equiNodalPoly N).eval r := by
    rw [eval_equiNodalPoly]
    exact Finset.prod_nonneg fun j _ ↦ by linarith [(equiNode_mem_Icc hN j).2]
  nlinarith [norm_nonneg (((equiNodalPoly N).map (algebraMap ℝ ℂ)).eval z)]

/-- Factor-by-factor lower bound on `ω_N(r)` for `r > 1`. -/
theorem eval_equiNodalPoly_ge {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : 1 < r) :
    (r - 1) * (2 / (N : ℝ)) ^ N * (N.factorial : ℝ) * (1 + (r - 1) / 2) ^ N ≤
      (equiNodalPoly N).eval r := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [eval_equiNodalPoly]
  have hrev : ∏ j : Fin (N + 1), (r - equiNode N j) =
      ∏ j : Fin (N + 1), ((r - 1) + (2 * (j : ℝ)) / (N : ℝ)) :=
    (Fintype.prod_equiv Fin.revPerm _ _ fun j ↦ by
      change (r - 1) + (2 * (j : ℝ)) / (N : ℝ) = r - equiNode N (Fin.rev j)
      rw [equiNode_rev hN j, equiNode_def]; ring).symm
  rw [hrev, Fin.prod_univ_succ,
    show r - 1 + 2 * ((0 : Fin (N + 1)) : ℝ) / (N : ℝ) = r - 1 by simp,
    mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  have hfac : (N.factorial : ℝ) = ∏ j : Fin N, ((j : ℝ) + 1) := by
    rw [Fin.prod_univ_eq_prod_range (fun m ↦ (m : ℝ) + 1) N]
    exact_mod_cast (Finset.prod_range_add_one_eq_factorial N).symm
  have hpow : ∀ c : ℝ, c ^ N = ∏ _j : Fin N, c := fun c ↦ by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← mul_assoc, hfac, hpow (2 / (N : ℝ)), hpow (1 + (r - 1) / 2),
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
  simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
  have hj_div : ((j : ℝ) + 1) / (N : ℝ) ≤ 1 :=
    (div_le_one hNpos).mpr (by exact_mod_cast Nat.succ_le_of_lt j.isLt)
  have hmul : 2 / (N : ℝ) * ((j : ℝ) + 1) * (1 + (r - 1) / 2) =
      (((j : ℝ) + 1) / (N : ℝ)) * (r - 1) + 2 * ((j : ℝ) + 1) / (N : ℝ) := by ring
  rw [hmul]; nlinarith

private theorem div_norm_equiNodalPoly_le {N : ℕ} (hN : 0 < N) {r a c : ℝ} (hr : 1 < r)
    {z : ℂ} (hz : ‖z‖ = r) (hc : 0 ≤ c) (ha : a ≤ c * (2 / (N : ℝ)) ^ N * (N.factorial : ℝ)) :
    a / ‖((equiNodalPoly N).map (algebraMap ℝ ℂ)).eval z‖ ≤
      (c / (r - 1)) * (1 + (r - 1) / 2)⁻¹ ^ N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hfac : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hbase : 0 < 1 + (r - 1) / 2 := by linarith
  have hr1 : 0 < r - 1 := by linarith
  refine (div_le_div₀ (by positivity) ha (by positivity)
    ((eval_equiNodalPoly_ge hN hr).trans (eval_equiNodalPoly_le_norm hN hr hz))).trans_eq ?_
  rw [inv_pow]
  have h2N : (2 / (N : ℝ)) ^ N ≠ 0 := by positivity
  field_simp [hNpos.ne', hfac.ne', hbase.ne', hr1.ne', h2N]

/-- Quotient bound `|ω_N(x)| / ‖ω_N(z)‖ ≤ (2 / (N * (r - 1))) * (1 + (r - 1) / 2)⁻¹ ^ N`. -/
theorem abs_eval_equiNodalPoly_div_norm_le {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : 1 < r)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) {z : ℂ} (hz : ‖z‖ = r) :
    |(equiNodalPoly N).eval x| / ‖((equiNodalPoly N).map (algebraMap ℝ ℂ)).eval z‖ ≤
      (2 / ((N : ℝ) * (r - 1))) * (1 + (r - 1) / 2)⁻¹ ^ N := by
  have h := div_norm_equiNodalPoly_le hN hr hz (c := 2 / (N : ℝ)) (by positivity)
    ((abs_eval_equiNodalPoly_le hN hx).trans_eq (by rw [pow_succ']))
  simpa [div_div] using h

/-- Quotient bound `|ω_N'(x)| / ‖ω_N(z)‖ ≤ ((N + 1) / (r - 1)) * (1 + (r - 1) / 2)⁻¹ ^ N`. -/
theorem abs_eval_derivative_equiNodalPoly_div_norm_le {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : 1 < r)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) {z : ℂ} (hz : ‖z‖ = r) :
    |(equiNodalPoly N).derivative.eval x| / ‖((equiNodalPoly N).map (algebraMap ℝ ℂ)).eval z‖ ≤
      (((N : ℝ) + 1) / (r - 1)) * (1 + (r - 1) / 2)⁻¹ ^ N :=
  div_norm_equiNodalPoly_le hN hr hz (by positivity) (abs_eval_derivative_equiNodalPoly_le hN hx)

end EquispacedNodal

/-! ### Cauchy Integral Representation and 1D Monomial Histopolation Error -/

section MonomialError1D

private theorem sub_ne_zero_of_sphere_ball {r : ℝ} {z w : ℂ}
    (hz : z ∈ Metric.sphere 0 r) (hw : w ∈ Metric.ball 0 r) : z - w ≠ 0 := fun h ↦ by
  rw [sub_eq_zero.mp h] at hz; simp only [Metric.mem_sphere, Metric.mem_ball] at hz hw; linarith

private theorem circleIntegral_sub_inv_eq {r : ℝ} {w : ℂ} (hw : w ∈ Metric.ball 0 r) :
    (∮ z in C(0, r), (z - w)⁻¹) = 2 * π * Complex.I := by
  simpa only [smul_eq_mul, mul_one] using
    (differentiableOn_const (1 : ℂ)).circleIntegral_sub_inv_smul hw

private theorem circleIntegrable_inv_sub_pow {r : ℝ} (hr : 0 ≤ r) {w : ℂ}
    (hw : w ∈ Metric.ball 0 r) (k : ℕ) :
    CircleIntegrable (fun z : ℂ ↦ ((z - w) ^ k)⁻¹) 0 r :=
  (((continuousOn_id.sub continuousOn_const).pow k).inv₀ fun _ hz ↦
    pow_ne_zero k (sub_ne_zero_of_sphere_ball hz hw)).circleIntegrable hr

private theorem circleIntegral_inv_pow_mul_inv_eq_zero {r : ℝ} (hr : 0 ≤ r) {x w : ℂ}
    (hx : x ∈ Metric.ball 0 r) (hw : w ∈ Metric.ball 0 r) (k : ℕ) (hk : k = 1 ∨ k = 2) :
    (∮ z in C(0, r), ((z - x) ^ k)⁻¹ * (z - w)⁻¹) = 0 := by
  by_cases hxw : x = w
  · subst hxw
    have hc : EqOn (fun z : ℂ ↦ ((z - x) ^ k)⁻¹ * (z - x)⁻¹)
        (fun z ↦ (z - x) ^ (-((k + 1 : ℕ) : ℤ))) (Metric.sphere 0 r) := fun _ _ ↦ by
      dsimp only; rw [← mul_inv, ← pow_succ, zpow_neg, zpow_natCast]
    rw [circleIntegral.integral_congr hr hc]
    exact circleIntegral.integral_sub_zpow_of_ne (by rcases hk with rfl | rfl <;> decide) 0 x r
  · have hxw' : x - w ≠ 0 := sub_ne_zero.mpr hxw
    have hintx : CircleIntegrable (fun z : ℂ ↦ (z - x)⁻¹) 0 r := by
      simpa only [pow_one] using circleIntegrable_inv_sub_pow hr hx 1
    have hintw : CircleIntegrable (fun z : ℂ ↦ (z - w)⁻¹) 0 r := by
      simpa only [pow_one] using circleIntegrable_inv_sub_pow hr hw 1
    rcases hk with rfl | rfl
    · have hc : EqOn (fun z : ℂ ↦ ((z - x) ^ 1)⁻¹ * (z - w)⁻¹)
          (fun z ↦ (x - w)⁻¹ * ((z - x)⁻¹ - (z - w)⁻¹)) (Metric.sphere 0 r) := fun z hz ↦ by
        dsimp only
        field_simp [sub_ne_zero_of_sphere_ball hz hx, sub_ne_zero_of_sphere_ball hz hw, hxw']; ring
      rw [circleIntegral.integral_congr hr hc, circleIntegral.integral_const_mul,
        circleIntegral.integral_sub hintx hintw, circleIntegral_sub_inv_eq hx,
        circleIntegral_sub_inv_eq hw, sub_self, mul_zero]
    · have hc : EqOn (fun z : ℂ ↦ ((z - x) ^ 2)⁻¹ * (z - w)⁻¹)
          (fun z ↦ (x - w)⁻¹ * (z - x) ^ (-2 : ℤ) -
            ((x - w) ^ 2)⁻¹ * ((z - x)⁻¹ - (z - w)⁻¹)) (Metric.sphere 0 r) := fun z hz ↦ by
        dsimp only; rw [zpow_neg, zpow_two, ← sq]
        field_simp [sub_ne_zero_of_sphere_ball hz hx, sub_ne_zero_of_sphere_ball hz hw, hxw']; ring
      have hint1 : CircleIntegrable (fun z : ℂ ↦ (x - w)⁻¹ * (z - x) ^ (-2 : ℤ)) 0 r :=
        (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).zpow₀ (-2)
          fun _ hz ↦ Or.inl (sub_ne_zero_of_sphere_ball hz hx))).circleIntegrable hr
      have hint2 : CircleIntegrable (fun z : ℂ ↦ ((x - w) ^ 2)⁻¹ * ((z - x)⁻¹ - (z - w)⁻¹)) 0 r :=
        (continuousOn_const.mul
          (((continuousOn_id.sub continuousOn_const).inv₀ fun _ hz ↦
              sub_ne_zero_of_sphere_ball hz hx).sub
            ((continuousOn_id.sub continuousOn_const).inv₀ fun _ hz ↦
              sub_ne_zero_of_sphere_ball hz hw))).circleIntegrable hr
      rw [circleIntegral.integral_congr hr hc, circleIntegral.integral_sub hint1 hint2,
        circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
        circleIntegral.integral_sub_zpow_of_ne (by decide) 0 x r,
        circleIntegral.integral_sub hintx hintw, circleIntegral_sub_inv_eq hx,
        circleIntegral_sub_inv_eq hw]
      simp

private theorem circleIntegral_poly_div_nodal_eq_zero {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : 1 < r)
    {P : ℂ[X]} (hP : P.degree < (N + 1 : ℕ)) {x : ℂ} (hx : x ∈ Metric.ball 0 r)
    (k : ℕ) (hk : k = 1 ∨ k = 2) :
    (∮ z in C(0, r),
        P.eval z / ((z - x) ^ k * ((equiNodalPoly N).map (algebraMap ℝ ℂ)).eval z)) = 0 := by
  let v : Fin (N + 1) → ℂ := fun j ↦ (equiNode N j : ℂ)
  have hv_inj : Set.InjOn v (Finset.univ : Finset (Fin (N + 1))) := fun i _ j _ hij ↦
    equiNode_injective hN (Complex.ofReal_injective hij)
  have hv_ball : ∀ j, v j ∈ Metric.ball (0 : ℂ) r := fun j ↦ by
    simpa [Metric.mem_ball, v] using (abs_le.mpr (equiNode_mem_Icc hN j)).trans_lt hr
  have hc : EqOn
      (fun z ↦ P.eval z / ((z - x) ^ k * ((equiNodalPoly N).map (algebraMap ℝ ℂ)).eval z))
      (fun z ↦ ∑ j : Fin (N + 1), (Lagrange.nodalWeight Finset.univ v j * P.eval (v j)) *
        (((z - x) ^ k)⁻¹ * (z - v j)⁻¹)) (Metric.sphere 0 r) := fun z hz ↦ by
    dsimp only
    have hzne : ∀ j ∈ (Finset.univ : Finset (Fin (N + 1))), z ≠ v j := fun j _ ↦
      sub_ne_zero.mp (sub_ne_zero_of_sphere_ball hz (hv_ball j))
    have hdiv : P.eval z / ((equiNodalPoly N).map (algebraMap ℝ ℂ)).eval z =
        ∑ j : Fin (N + 1), Lagrange.nodalWeight Finset.univ v j * (z - v j)⁻¹ * P.eval (v j) := by
      rw [show (equiNodalPoly N).map (algebraMap ℝ ℂ) = Lagrange.nodal Finset.univ v by
        rw [equiNodalPoly_def, Polynomial.map_prod, Lagrange.nodal_eq]; simp [v]]
      conv_lhs => rw [show P = Lagrange.interpolate Finset.univ v (fun j ↦ P.eval (v j)) from
        Lagrange.eq_interpolate hv_inj (by simpa using hP)]
      rw [Lagrange.eval_interpolate_not_at_node _ hzne,
        mul_div_cancel_left₀ _ (Lagrange.eval_nodal_not_at_node hzne)]
    rw [mul_comm ((z - x) ^ k), div_mul_eq_div_div, hdiv, div_eq_inv_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [circleIntegral.integral_congr (by linarith) hc, circleIntegral.integral_fun_sum]
  · refine Finset.sum_eq_zero fun j _ ↦ by
      rw [circleIntegral.integral_const_mul,
        circleIntegral_inv_pow_mul_inv_eq_zero (by linarith) hx (hv_ball j) k hk, mul_zero]
  · exact fun j _ ↦ (continuousOn_const.mul
      ((((continuousOn_id.sub continuousOn_const).pow k).inv₀ fun _ hz ↦
          pow_ne_zero k (sub_ne_zero_of_sphere_ball hz hx)).mul
        ((continuousOn_id.sub continuousOn_const).inv₀ fun _ hz ↦
          sub_ne_zero_of_sphere_ball hz (hv_ball j)))).circleIntegrable (by linarith)

private theorem histoPoly1D_pow_factorization {N : ℕ} (hN : 0 < N) (m : ℕ) :
    ∃ (P q : ℝ[X]), P.degree < (N + 1 : ℕ) ∧
      Polynomial.C (1 / ((m : ℝ) + 1)) * Polynomial.X ^ (m + 1) - P = equiNodalPoly N * q ∧
      (∀ t : ℝ, histoPoly1D (-1) 1 0 N (fun s ↦ s ^ m) t - t ^ m =
        -((equiNodalPoly N).derivative.eval t * q.eval t +
          (equiNodalPoly N).eval t * q.derivative.eval t)) := by
  let F : ℝ[X] := Polynomial.C (1 / ((m : ℝ) + 1)) * Polynomial.X ^ (m + 1)
  have hF_deriv : F.derivative = Polynomial.X ^ m := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X_pow, ← mul_assoc, ← Polynomial.C_mul]
    simp [(by positivity : ((m : ℝ) + 1) ≠ 0)]
  have hv_inj : Set.InjOn (equiNode N) (Finset.univ : Finset (Fin (N + 1))) :=
    fun i _ j _ h ↦ equiNode_injective hN h
  let P : ℝ[X] := Lagrange.interpolate Finset.univ (equiNode N) (fun j ↦ F.eval (equiNode N j))
  have hP_deg_lt : P.degree < (N + 1 : ℕ) := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Lagrange.degree_interpolate_lt (r := fun j ↦ F.eval (equiNode N j)) hv_inj
  have hPd_natDeg : P.derivative.natDegree < N := by
    rcases eq_or_ne P 0 with h0 | h0
    · simpa [h0] using hN
    · have hP_nat : P.natDegree ≤ N := by
        rw [Polynomial.degree_eq_natDegree h0] at hP_deg_lt
        exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hP_deg_lt)
      rcases eq_or_ne P.natDegree 0 with hd0 | hd0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.derivative_C,
          Polynomial.natDegree_zero]; exact hN
      · exact (Polynomial.natDegree_derivative_le P).trans_lt
          ((Nat.sub_lt (Nat.pos_of_ne_zero hd0) Nat.one_pos).trans_le hP_nat)
  have hhisto : ∀ t : ℝ, histoPoly1D (-1) 1 0 N (fun s ↦ s ^ m) t = P.derivative.eval t :=
    fun t ↦ histoPoly1D_eq_of_setIntegral_Icc_eq (by norm_num) hN hPd_natDeg (fun j ↦ by
      have hl : -1 + (j : ℝ) * ((1 - -1) / (N : ℝ)) = equiNode N j.castSucc := by
        rw [equiNode_def, Fin.val_castSucc]; ring
      have hu : -1 + ((j : ℝ) + 1) * ((1 - -1) / (N : ℝ)) = equiNode N j.succ := by
        rw [equiNode_def, Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
      have hlu : equiNode N j.castSucc ≤ equiNode N j.succ := by
        rw [equiNode_def, equiNode_def, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
        have : -1 + 2 * ((j : ℝ) + 1) / (N : ℝ) - (-1 + 2 * (j : ℝ) / (N : ℝ)) = 2 / (N : ℝ) := by
          ring
        linarith [show 0 ≤ 2 / (N : ℝ) by positivity]
      rw [hl, hu, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlu,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlu,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ P.hasDerivAt s)
          (P.derivative.differentiable.continuous.intervalIntegrable _ _),
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ ↦ by simpa [hF_deriv] using F.hasDerivAt s)
          ((continuous_pow m).intervalIntegrable _ _),
        Lagrange.eval_interpolate_at_node _ hv_inj (Finset.mem_univ _),
        Lagrange.eval_interpolate_at_node _ hv_inj (Finset.mem_univ _)]) t
  obtain ⟨q, hq_eq⟩ : equiNodalPoly N ∣ F - P := by
    rw [equiNodalPoly_def]
    refine Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (sub_ne_zero.mpr fun h ↦ hij (equiNode_injective hN h)).isUnit) fun j _ ↦ by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, eval_sub,
        Lagrange.eval_interpolate_at_node _ hv_inj (Finset.mem_univ _), sub_self]
  refine ⟨P, q, hP_deg_lt, hq_eq, fun t ↦ ?_⟩
  have h1 := congrArg (fun p : ℝ[X] ↦ p.derivative.eval t) hq_eq
  simp only [derivative_sub, hF_deriv, derivative_mul, eval_sub, eval_pow, eval_X, eval_add,
    eval_mul] at h1
  rw [hhisto t]; linarith

/-- Explicit 1D monomial error bound on `[-1, 1]` for equispaced histopolation with `N ≥ 1`
subintervals and any Cauchy contour radius `r > 1`. -/
theorem norm_histoPoly1D_pow_sub_le {r : ℝ} (hr : 1 < r) {N : ℕ} (hN : 0 < N)
    (m : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |histoPoly1D (-1) 1 0 N (fun t ↦ t ^ m) x - x ^ m| ≤
      ((r ^ 2 / (r - 1) ^ 2) * ((N : ℝ) + 1) + (2 * r ^ 2 / (r - 1) ^ 3)) *
        r ^ m * (1 + (r - 1) / 2)⁻¹ ^ N := by
  obtain ⟨P, q, hP_deg_lt, hq_eq, herr_eq⟩ := histoPoly1D_pow_factorization hN m
  let FC : ℂ[X] := (Polynomial.C (1 / ((m : ℝ) + 1)) * Polynomial.X ^ (m + 1)).map (algebraMap ℝ ℂ)
  let PC : ℂ[X] := P.map (algebraMap ℝ ℂ)
  let ωC : ℂ[X] := (equiNodalPoly N).map (algebraMap ℝ ℂ)
  let qC : ℂ[X] := q.map (algebraMap ℝ ℂ)
  have hqC_eq : FC - PC = ωC * qC := by
    simpa [FC, PC, ωC, qC] using congrArg (Polynomial.map (algebraMap ℝ ℂ)) hq_eq
  have hx_ball : (x : ℂ) ∈ Metric.ball 0 r := by
    simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_le.mpr hx).trans_lt hr
  have hω_pos : 0 < (equiNodalPoly N).eval r := by
    have := Nat.cast_pos (α := ℝ).mpr hN
    have := Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos N)
    have : 0 < r - 1 := by linarith
    have : 0 < 1 + (r - 1) / 2 := by linarith
    exact (by positivity :
      0 < (r - 1) * (2 / (N : ℝ)) ^ N * (N.factorial : ℝ) * (1 + (r - 1) / 2) ^ N).trans_le
      (eval_equiNodalPoly_ge hN hr)
  have hωC_ne : ∀ z ∈ Metric.sphere (0 : ℂ) r, ωC.eval z ≠ 0 := fun z hz ↦
    norm_pos_iff.mp (hω_pos.trans_le
      (eval_equiNodalPoly_le_norm hN hr (by simpa [Metric.mem_sphere] using hz)))
  have heval_map : ∀ (p : ℝ[X]) (y : ℝ),
      (p.map (algebraMap ℝ ℂ)).eval (y : ℂ) = ((Polynomial.eval y p : ℝ) : ℂ) := fun p y ↦ by
    rw [Polynomial.eval_map]; exact (Polynomial.hom_eval₂ p (RingHom.id ℝ) (algebraMap ℝ ℂ) y).symm
  have hcauchy : ∀ k : ℕ, k = 0 ∨ k = 1 →
      ‖iteratedDeriv k (fun z ↦ qC.eval z) (x : ℂ)‖ ≤
        r ^ (m + 2) / ((r - 1) ^ (k + 1) * (equiNodalPoly N).eval r) := fun k hk ↦ by
    have h1 := (qC.differentiable.differentiableOn).circleIntegral_one_div_sub_pow_smul k hx_ball
    rw [show (k.factorial : ℂ) = 1 by rcases hk with rfl | rfl <;> simp, div_one] at h1
    have hcongr : EqOn (fun z ↦ (1 / (z - (x : ℂ)) ^ (k + 1)) • qC.eval z)
        (fun z ↦ FC.eval z / ((z - (x : ℂ)) ^ (k + 1) * ωC.eval z) -
          PC.eval z / ((z - (x : ℂ)) ^ (k + 1) * ωC.eval z)) (Metric.sphere 0 r) := fun z hz ↦ by
      dsimp only
      rw [smul_eq_mul, ← sub_div, show FC.eval z - PC.eval z = ωC.eval z * qC.eval z by
        simpa using congrArg (Polynomial.eval z) hqC_eq]
      field_simp [pow_ne_zero (k + 1) (sub_ne_zero_of_sphere_ball hz hx_ball), hωC_ne z hz]
    have hint : ∀ R : ℂ[X],
        CircleIntegrable (fun z ↦ R.eval z / ((z - (x : ℂ)) ^ (k + 1) * ωC.eval z)) 0 r :=
      fun R ↦ (R.differentiable.continuous.continuousOn.div
        (((continuousOn_id.sub continuousOn_const).pow (k + 1)).mul
          ωC.differentiable.continuous.continuousOn)
        fun z hz ↦ mul_ne_zero (pow_ne_zero _ (sub_ne_zero_of_sphere_ball hz hx_ball))
          (hωC_ne z hz)).circleIntegrable (by linarith)
    rw [circleIntegral.integral_congr (by linarith) hcongr,
      circleIntegral.integral_sub (hint FC) (hint PC),
      circleIntegral_poly_div_nodal_eq_zero hN hr (P := PC)
        (Polynomial.degree_map_le.trans_lt hP_deg_lt) hx_ball (k + 1)
        (by rcases hk with rfl | rfl <;> simp),
      sub_zero] at h1
    rw [← inv_smul_smul₀
      (by simp [Real.pi_ne_zero, Complex.I_ne_zero] : (2 * π * Complex.I : ℂ) ≠ 0)
      (iteratedDeriv k (fun z ↦ qC.eval z) (x : ℂ)), ← h1]
    refine (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (by linarith)
      (C := r ^ (m + 1) / ((r - 1) ^ (k + 1) * (equiNodalPoly N).eval r)) fun z hz ↦ ?_).trans_eq
      (by rw [pow_succ, pow_succ]; ring)
    have hzr : ‖z‖ = r := by simpa [Metric.mem_sphere] using hz
    have hF_le : ‖FC.eval z‖ ≤ r ^ (m + 1) := by
      rw [show FC.eval z = ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * z ^ (m + 1) by simp [FC], norm_mul,
        Complex.norm_real, Real.norm_eq_abs, norm_pow, hzr, abs_of_pos (by positivity)]
      exact (mul_le_mul_of_nonneg_right (div_le_one_of_le₀ (by linarith) (by positivity))
        (by positivity)).trans_eq (one_mul _)
    have hzx_ge : r - 1 ≤ ‖z - (x : ℂ)‖ := by
      have h2 := norm_sub_norm_le z (x : ℂ)
      rw [hzr, Complex.norm_real, Real.norm_eq_abs] at h2; linarith [abs_le.mpr hx]
    rw [norm_div, norm_mul, norm_pow]
    exact div_le_div₀ (by positivity) hF_le (mul_pos (pow_pos (by linarith) _) hω_pos)
      (mul_le_mul (pow_le_pow_left₀ (by linarith) hzx_ge _)
        (eval_equiNodalPoly_le_norm hN hr hzr) hω_pos.le (by positivity))
  have hq_bound : |q.eval x| ≤ r ^ (m + 2) / ((r - 1) * (equiNodalPoly N).eval r) := by
    have h := hcauchy 0 (Or.inl rfl)
    rwa [iteratedDeriv_zero, heval_map q x, Complex.norm_real, Real.norm_eq_abs, pow_one] at h
  have hqd_bound : |q.derivative.eval x| ≤
      r ^ (m + 2) / ((r - 1) ^ 2 * (equiNodalPoly N).eval r) := by
    have h := hcauchy 1 (Or.inr rfl)
    rwa [iteratedDeriv_one, qC.deriv, Polynomial.derivative_map, heval_map q.derivative x,
      Complex.norm_real, Real.norm_eq_abs] at h
  have hnorm_r : ‖ωC.eval (r : ℂ)‖ = (equiNodalPoly N).eval r := by
    rw [heval_map (equiNodalPoly N) r, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hω_pos]
  have hω_div : |(equiNodalPoly N).eval x| / (equiNodalPoly N).eval r ≤
      (2 / (r - 1)) * (1 + (r - 1) / 2)⁻¹ ^ N := by
    have h1 := abs_eval_equiNodalPoly_div_norm_le hN hr hx (z := (r : ℂ))
      (by simp [abs_of_pos (by linarith : 0 < r)])
    rw [hnorm_r] at h1
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact h1.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by nlinarith)) (by positivity))
  have hωd_div : |(equiNodalPoly N).derivative.eval x| / (equiNodalPoly N).eval r ≤
      (((N : ℝ) + 1) / (r - 1)) * (1 + (r - 1) / 2)⁻¹ ^ N := by
    have h1 := abs_eval_derivative_equiNodalPoly_div_norm_le hN hr hx (z := (r : ℂ))
      (by simp [abs_of_pos (by linarith : 0 < r)])
    rwa [hnorm_r] at h1
  have hr1 : r - 1 ≠ 0 := by linarith
  rw [herr_eq x, abs_neg]
  refine ((abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])).trans ?_
  calc |(equiNodalPoly N).derivative.eval x| * |q.eval x| +
          |(equiNodalPoly N).eval x| * |q.derivative.eval x|
      ≤ |(equiNodalPoly N).derivative.eval x| *
            (r ^ (m + 2) / ((r - 1) * (equiNodalPoly N).eval r)) +
          |(equiNodalPoly N).eval x| *
            (r ^ (m + 2) / ((r - 1) ^ 2 * (equiNodalPoly N).eval r)) := by gcongr
    _ = (|(equiNodalPoly N).derivative.eval x| / (equiNodalPoly N).eval r) *
            (r ^ (m + 2) / (r - 1)) +
          (|(equiNodalPoly N).eval x| / (equiNodalPoly N).eval r) *
            (r ^ (m + 2) / (r - 1) ^ 2) := by field_simp [hω_pos.ne', hr1]
    _ ≤ ((((N : ℝ) + 1) / (r - 1)) * (1 + (r - 1) / 2)⁻¹ ^ N) * (r ^ (m + 2) / (r - 1)) +
          ((2 / (r - 1)) * (1 + (r - 1) / 2)⁻¹ ^ N) * (r ^ (m + 2) / (r - 1) ^ 2) := by gcongr
    _ = ((r ^ 2 / (r - 1) ^ 2) * ((N : ℝ) + 1) + (2 * r ^ 2 / (r - 1) ^ 3)) *
          r ^ m * (1 + (r - 1) / 2)⁻¹ ^ N := by rw [pow_add]; field_simp [hr1]

private theorem one_add_mul_le_pow_self {δ : ℝ} (hδ : 0 ≤ δ) (N : ℕ) :
    1 + (N : ℝ) * δ ≤ (1 + δ) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.cast_add, Nat.cast_one, pow_succ]; nlinarith [show 0 ≤ (N : ℝ) * δ * δ by positivity]

/-- Uniform exponential 1D monomial convergence and stability bound on `[-1, 1]`. -/
theorem exists_histoPoly1D_pow_bound {r : ℝ} (hr : 1 < r) :
    ∃ K > 0, ∃ q ∈ Ioo (0 : ℝ) 1,
      ∀ {N : ℕ}, 0 < N → ∀ (m : ℕ) {x : ℝ}, x ∈ Icc (-1 : ℝ) 1 →
        |histoPoly1D (-1) 1 0 N (fun t ↦ t ^ m) x - x ^ m| ≤ K * r ^ m * q ^ N ∧
          |histoPoly1D (-1) 1 0 N (fun t ↦ t ^ m) x| ≤ (1 + K) * r ^ m := by
  let ρ : ℝ := (1 + (r - 1) / 2)⁻¹
  have hρ_pos : 0 < ρ := inv_pos.mpr (by linarith)
  have hρ_lt : ρ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  let q : ℝ := (ρ + 1) / 2
  have hq_mem : q ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp only [q]; linarith, by dsimp only [q]; linarith⟩
  let δ : ℝ := (q - ρ) / ρ
  have hδ_pos : 0 < δ := div_pos (by dsimp only [q]; linarith) hρ_pos
  let K : ℝ := (r ^ 2 / (r - 1) ^ 2) * (1 + 1 / δ) + (2 * r ^ 2 / (r - 1) ^ 3)
  have hr1 : 0 < r - 1 := by linarith
  refine ⟨K, by dsimp only [K]; positivity, q, hq_mem, fun {N} hN m {x} hx ↦ ?_⟩
  have hN_lin : ((N : ℝ) + 1) * ρ ^ N ≤ (1 + 1 / δ) * q ^ N := by
    have hq_eq : q = ρ * (1 + δ) := by dsimp only [δ]; field_simp [hρ_pos.ne']; ring
    have hlin : (N : ℝ) + 1 ≤ (1 + 1 / δ) * (1 + δ) ^ N := by
      have : (1 + 1 / δ) * (1 + (N : ℝ) * δ) = ((N : ℝ) + 1) + ((N : ℝ) * δ + 1 / δ) := by
        field_simp [hδ_pos.ne']; ring
      exact (by linarith [show 0 ≤ (N : ℝ) * δ + 1 / δ by positivity] :
        (N : ℝ) + 1 ≤ (1 + 1 / δ) * (1 + (N : ℝ) * δ)).trans
        (mul_le_mul_of_nonneg_left (one_add_mul_le_pow_self hδ_pos.le N) (by positivity))
    exact (mul_le_mul_of_nonneg_right hlin (by positivity)).trans_eq (by rw [hq_eq, mul_pow]; ring)
  have herr : |histoPoly1D (-1) 1 0 N (fun t ↦ t ^ m) x - x ^ m| ≤ K * r ^ m * q ^ N := by
    refine (norm_histoPoly1D_pow_sub_le hr hN m hx).trans ?_
    have hρq : ρ ^ N ≤ q ^ N := pow_le_pow_left₀ hρ_pos.le (by dsimp only [q]; linarith) N
    have h1 : ((r ^ 2 / (r - 1) ^ 2) * ((N : ℝ) + 1) + (2 * r ^ 2 / (r - 1) ^ 3)) * ρ ^ N ≤
        K * q ^ N := by
      have h2 : ((r ^ 2 / (r - 1) ^ 2) * ((N : ℝ) + 1) + (2 * r ^ 2 / (r - 1) ^ 3)) * ρ ^ N =
          (r ^ 2 / (r - 1) ^ 2) * (((N : ℝ) + 1) * ρ ^ N) + (2 * r ^ 2 / (r - 1) ^ 3) * ρ ^ N := by
        ring
      rw [h2]
      exact (add_le_add (mul_le_mul_of_nonneg_left hN_lin (by positivity))
        (mul_le_mul_of_nonneg_left hρq (by positivity))).trans_eq (by dsimp only [K]; ring)
    nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ r) m]
  refine ⟨herr, ?_⟩
  have hxm : |x ^ m| ≤ r ^ m := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg x) ((abs_le.mpr hx).trans hr.le) m
  have hKq : K * r ^ m * q ^ N ≤ K * r ^ m * 1 :=
    mul_le_mul_of_nonneg_left (pow_le_one₀ hq_mem.1.le hq_mem.2.le) (by dsimp only [K]; positivity)
  have htri : |histoPoly1D (-1) 1 0 N (fun t ↦ t ^ m) x| ≤
      |histoPoly1D (-1) 1 0 N (fun t ↦ t ^ m) x - x ^ m| + |x ^ m| := by
    simpa [sub_add_cancel] using abs_add_le
      (histoPoly1D (-1) 1 0 N (fun t ↦ t ^ m) x - x ^ m) (x ^ m)
  linarith

end MonomialError1D

/-! ### $n$D Monomial Error Bound and Power-Series Tail Estimate -/

section MultivariateErrorAndTail

private theorem abs_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a b M ε : ι → ℝ) (ha : ∀ i ∈ s, |a i| ≤ M i) (hb : ∀ i ∈ s, |b i| ≤ M i)
    (hab : ∀ i ∈ s, |a i - b i| ≤ ε i) (hM : ∀ i ∈ s, 0 ≤ M i) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, (∏ j ∈ s.erase i, M j) * ε i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hxt ih =>
    rw [Finset.prod_insert hxt, Finset.prod_insert hxt, Finset.sum_insert hxt,
      Finset.erase_insert hxt]
    have hpa : |∏ i ∈ t, a i| ≤ ∏ i ∈ t, M i := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i hi ↦
        ha i (Finset.mem_insert_of_mem hi)
    have hsplit : a x * ∏ i ∈ t, a i - b x * ∏ i ∈ t, b i =
        (a x - b x) * ∏ i ∈ t, a i + b x * (∏ i ∈ t, a i - ∏ i ∈ t, b i) := by ring
    calc |a x * ∏ i ∈ t, a i - b x * ∏ i ∈ t, b i|
        ≤ |a x - b x| * |∏ i ∈ t, a i| + |b x| * |∏ i ∈ t, a i - ∏ i ∈ t, b i| := by
          rw [hsplit, ← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ ε x * (∏ i ∈ t, M i) + M x * (∑ i ∈ t, (∏ j ∈ t.erase i, M j) * ε i) :=
          add_le_add (mul_le_mul (hab x (Finset.mem_insert_self x t)) hpa (abs_nonneg _)
              (le_trans (abs_nonneg _) (hab x (Finset.mem_insert_self x t))))
            (mul_le_mul (hb x (Finset.mem_insert_self x t))
              (ih (fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))
                (fun i hi ↦ hb i (Finset.mem_insert_of_mem hi))
                (fun i hi ↦ hab i (Finset.mem_insert_of_mem hi))
                (fun i hi ↦ hM i (Finset.mem_insert_of_mem hi)))
              (abs_nonneg _) (hM x (Finset.mem_insert_self x t)))
      _ = (∏ j ∈ t, M j) * ε x + ∑ i ∈ t, (∏ j ∈ (insert x t).erase i, M j) * ε i := by
          rw [mul_comm (ε x), Finset.mul_sum]; congr 1
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hxi : x ≠ i := fun h ↦ hxt (h ▸ hi)
          rw [Finset.erase_insert_of_ne hxi,
            Finset.prod_insert (fun h ↦ hxt (Finset.mem_of_mem_erase h)), mul_assoc]

/-- Exponential convergence of $n$-dimensional equispaced histopolation on all monomials `x^β`
over `[-1, 1]^n`. -/
theorem exists_histoPoly_monomial_bound {n : ℕ} {r : ℝ} (hr : 1 < r) :
    ∃ K > 0, ∃ q ∈ Ioo (0 : ℝ) 1,
      ∀ {N : ℕ}, 0 < N → ∀ (β : Fin n → ℕ) {x : Fin n → ℝ},
        x ∈ boxRect (fun _ ↦ -1) (fun _ ↦ 1) →
        |histoPoly (fun _ ↦ -1) (fun _ ↦ 1) 0 (fun _ ↦ N)
            (fun y ↦ ∏ k : Fin n, (y k) ^ (β k)) x -
          ∏ k : Fin n, (x k) ^ (β k)| ≤ K * r ^ (∑ k : Fin n, β k) * q ^ N := by
  obtain ⟨K₁, hK₁_pos, q, hq_mem, h1d⟩ := exists_histoPoly1D_pow_bound hr
  let K : ℝ := ((n : ℝ) + 1) * (1 + K₁) ^ n * K₁
  refine ⟨K, by positivity, q, hq_mem, fun {N} hN β {x} hx ↦ ?_⟩
  rw [histoPoly_prod (h := fun k t ↦ t ^ (β k)) (fun _ ↦ by norm_num) (fun _ ↦ hN)]
  simp only [Pi.zero_apply]
  have hx_mem : ∀ k, x k ∈ Icc (-1 : ℝ) 1 := fun k ↦ mem_boxRect.mp hx k
  have hq0 : 0 ≤ q := hq_mem.1.le
  refine ((abs_prod_sub_prod_le Finset.univ
    (fun k ↦ histoPoly1D (-1) 1 0 N (fun t ↦ t ^ (β k)) (x k)) (fun k ↦ (x k) ^ (β k))
    (fun k ↦ (1 + K₁) * r ^ (β k)) (fun k ↦ K₁ * r ^ (β k) * q ^ N)
    (fun k _ ↦ (h1d hN (β k) (hx_mem k)).2)
    (fun k _ ↦ by
      have h1 : |(x k) ^ (β k)| ≤ r ^ (β k) := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ((abs_le.mpr (hx_mem k)).trans hr.le) _
      nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ r) (β k)])
    (fun k _ ↦ (h1d hN (β k) (hx_mem k)).1) (fun _ _ ↦ by positivity)).trans
    (Finset.sum_le_sum fun k _ ↦
      (?_ : _ ≤ (1 + K₁) ^ n * K₁ * r ^ (∑ j : Fin n, β j) * q ^ N))).trans ?_
  · have hprod_r : (∏ j ∈ Finset.univ.erase k, r ^ (β j)) * r ^ (β k) = r ^ (∑ j : Fin n, β j) := by
      rw [mul_comm, Finset.mul_prod_erase Finset.univ (fun j ↦ r ^ (β j)) (Finset.mem_univ k),
        Finset.prod_pow_eq_pow_sum]
    rw [Finset.prod_mul_distrib, Finset.prod_const,
      show (1 + K₁) ^ (Finset.univ.erase k).card * (∏ j ∈ Finset.univ.erase k, r ^ β j) *
          (K₁ * r ^ β k * q ^ N) =
        (1 + K₁) ^ (n - 1) * (K₁ * r ^ (∑ j : Fin n, β j) * q ^ N) by simp [← hprod_r]; ring]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (Nat.sub_le n 1))
      (by positivity)).trans_eq (by ring)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hnn : 0 ≤ (1 + K₁) ^ n * K₁ * r ^ (∑ j : Fin n, β j) * q ^ N := by positivity
    dsimp only [K]; nlinarith

private theorem hasSum_prod_pow {n : ℕ} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    HasSum (fun β : Fin n → ℕ ↦ ∏ k : Fin n, a ^ (β k)) ((1 - a)⁻¹ ^ n) := by
  induction n with
  | zero =>
    rw [show (fun β : Fin 0 → ℕ ↦ ∏ k : Fin 0, a ^ (β k)) = fun _ ↦ 1 by ext β; simp, pow_zero]
    have h := hasSum_fintype (fun _ : Fin 0 → ℕ ↦ (1 : ℝ))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul] at h; exact h
  | succ n ih =>
    have h1d : HasSum (fun m : ℕ ↦ a ^ m) (1 - a)⁻¹ := hasSum_geometric_of_lt_one ha0 ha1
    have hsm : Summable (fun p : ℕ × (Fin n → ℕ) ↦ a ^ p.1 * ∏ k : Fin n, a ^ (p.2 k)) :=
      summable_mul_of_summable_norm (f := fun m : ℕ ↦ a ^ m)
        (g := fun β : Fin n → ℕ ↦ ∏ k : Fin n, a ^ (β k)) h1d.summable.norm ih.summable.norm
    let e : (Fin (n + 1) → ℕ) ≃ ℕ × (Fin n → ℕ) :=
      { toFun := fun β ↦ (β 0, fun k ↦ β k.succ), invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun β ↦ funext fun k ↦ Fin.cases rfl (fun _ ↦ rfl) k
        right_inv := fun p ↦ Prod.ext rfl (funext fun _ ↦ rfl) }
    rw [pow_succ']
    exact (e.hasSum_iff.mpr (HasSum.mul h1d ih hsm)).congr_fun fun β ↦ by
      simp [e, Fin.prod_univ_succ]

/-- Absolute summability of a multivariate power series on any polydisc of radius `r < 1 + δ`
under the Cauchy coefficient bound `|c β| * (1 + δ) ^ (∑ k, β k) ≤ C`. -/
theorem summable_abs_mul_pow_sum {n : ℕ} {δ C r : ℝ} (hδ : 0 < δ)
    (hr0 : 0 ≤ r) (hr : r < 1 + δ) {c : (Fin n → ℕ) → ℝ}
    (hc : ∀ β : Fin n → ℕ, |c β| * (1 + δ) ^ (∑ k : Fin n, β k) ≤ C) :
    Summable fun β : Fin n → ℕ ↦ |c β| * r ^ (∑ k : Fin n, β k) := by
  let a : ℝ := r / (1 + δ)
  refine Summable.of_nonneg_of_le (fun β ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr0 _))
    (fun β ↦ ?_) ((hasSum_prod_pow (div_nonneg hr0 (by linarith))
      ((div_lt_one (by linarith)).mpr hr)).summable.mul_left C)
  have hcb : |c β| ≤ C / (1 + δ) ^ (∑ k : Fin n, β k) := (le_div_iff₀ (by positivity)).mpr (hc β)
  calc |c β| * r ^ (∑ k : Fin n, β k)
      ≤ (C / (1 + δ) ^ (∑ k : Fin n, β k)) * r ^ (∑ k : Fin n, β k) :=
        mul_le_mul_of_nonneg_right hcb (pow_nonneg hr0 _)
    _ = C * ∏ k : Fin n, a ^ (β k) := by rw [Finset.prod_pow_eq_pow_sum, div_pow]; ring

private theorem tsum_indicator_coord_ge {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (N : ℕ) (k₀ : Fin n) :
    ∑' β : Fin n → ℕ, Set.indicator {β : Fin n → ℕ | N ≤ β k₀} (fun β ↦ ∏ k : Fin n, q ^ (β k)) β =
      (1 - q)⁻¹ ^ n * q ^ N := by
  let e : (Fin n → ℕ) ≃ ({β : Fin n → ℕ | N ≤ β k₀} : Set (Fin n → ℕ)) :=
    { toFun := fun γ ↦ ⟨Function.update γ k₀ (γ k₀ + N), by simp⟩
      invFun := fun β ↦ Function.update β.1 k₀ (β.1 k₀ - N)
      left_inv := fun γ ↦ funext fun k ↦ by by_cases hk : k = k₀ <;> simp [hk]
      right_inv := fun β ↦ Subtype.ext <| funext fun k ↦ by
        by_cases hk : k = k₀
        · subst hk; simp [Nat.sub_add_cancel β.2]
        · simp [hk] }
  rw [← tsum_subtype {β : Fin n → ℕ | N ≤ β k₀} (fun β ↦ ∏ k : Fin n, q ^ (β k)), ← e.tsum_eq]
  have hterm : ∀ γ : Fin n → ℕ, ∏ k : Fin n, q ^ ((e γ).1 k) = (∏ k : Fin n, q ^ (γ k)) * q ^ N :=
    fun γ ↦ by
      rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ q ^ ((e γ).1 k)) (Finset.mem_univ k₀),
        ← Finset.mul_prod_erase Finset.univ (fun k ↦ q ^ (γ k)) (Finset.mem_univ k₀)]
      have her : ∏ k ∈ Finset.univ.erase k₀, q ^ ((e γ).1 k) =
          ∏ k ∈ Finset.univ.erase k₀, q ^ (γ k) :=
        Finset.prod_congr rfl fun k hk ↦ by
          simp [e, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      have hself : q ^ ((e γ).1 k₀) = q ^ (γ k₀) * q ^ N := by
        change q ^ (Function.update γ k₀ (γ k₀ + N) k₀) = _; rw [Function.update_self, pow_add]
      rw [her, hself]; ring
  simp_rw [hterm, tsum_mul_right, (hasSum_prod_pow hq0 hq1).tsum_eq]

/-- Repaired multivariate power-series tail estimate on `[-1, 1]^n`: if
`|c β| * (1 + δ) ^ (∑ k, β k) ≤ C` for all `β`, then the tail over all multi-indices with
`∃ k, N ≤ β k` is bounded by `n * C * ((1 + δ) / δ) ^ n * (1 + δ)⁻¹ ^ N`. -/
theorem powerSeries_tail_bound {n : ℕ} {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    {c : (Fin n → ℕ) → ℝ} (hc : ∀ β : Fin n → ℕ, |c β| * (1 + δ) ^ (∑ k : Fin n, β k) ≤ C)
    (N : ℕ) {x : Fin n → ℝ} (hx : x ∈ boxRect (fun _ ↦ -1) (fun _ ↦ 1)) :
    ∑' β : {β : Fin n → ℕ // ∃ k : Fin n, N ≤ β k},
        |c β.1| * |∏ k : Fin n, (x k) ^ (β.1 k)| ≤
      (n : ℝ) * C * ((1 + δ) / δ) ^ n * (1 + δ)⁻¹ ^ N := by
  classical
  let q : ℝ := (1 + δ)⁻¹
  have hq0 : 0 ≤ q := inv_nonneg.mpr (by linarith)
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hsum_q : Summable fun β : Fin n → ℕ ↦ ∏ k : Fin n, q ^ (β k) :=
    (hasSum_prod_pow hq0 hq1).summable
  have hprod_nn : ∀ β : Fin n → ℕ, 0 ≤ ∏ k : Fin n, q ^ (β k) :=
    fun _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg hq0 _
  have hT_sum : ∀ k₀ : Fin n, Summable fun β : Fin n → ℕ ↦
      C * Set.indicator {β : Fin n → ℕ | N ≤ β k₀} (fun β ↦ ∏ k : Fin n, q ^ (β k)) β := fun k₀ ↦
    (Summable.of_nonneg_of_le (fun _ ↦ Set.indicator_nonneg (fun β _ ↦ hprod_nn β) _)
      (fun β ↦ Set.indicator_le_self' (fun γ _ ↦ hprod_nn γ) β) hsum_q).mul_left C
  have hterm_le : ∀ β : Fin n → ℕ,
      |c β| * |∏ k : Fin n, (x k) ^ (β k)| ≤ C * ∏ k : Fin n, q ^ (β k) := fun β ↦ by
    have hpx : |∏ k : Fin n, (x k) ^ (β k)| ≤ 1 := by
      rw [Finset.abs_prod]; exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr (mem_boxRect.mp hx k))
    have hcb : |c β| ≤ C * ∏ k : Fin n, q ^ (β k) := by
      simpa [q, div_eq_mul_inv, inv_pow, Finset.prod_pow_eq_pow_sum] using
        (le_div_iff₀ (by positivity)).mpr (hc β)
    exact (mul_le_mul_of_nonneg_left hpx (abs_nonneg _)).trans (by rwa [mul_one])
  have hpwise : ∀ β : Fin n → ℕ,
      Set.indicator {β : Fin n → ℕ | ∃ k : Fin n, N ≤ β k}
        (fun β ↦ |c β| * |∏ k : Fin n, (x k) ^ (β k)|) β ≤
      ∑ k₀ : Fin n, C * Set.indicator {β : Fin n → ℕ | N ≤ β k₀}
        (fun β ↦ ∏ k : Fin n, q ^ (β k)) β := fun β ↦ by
    by_cases hβ : ∃ k : Fin n, N ≤ β k
    · rw [Set.indicator_of_mem hβ]; obtain ⟨k₀, hk₀⟩ := hβ
      have hs := Finset.single_le_sum
        (f := fun k₁ : Fin n ↦
          C * Set.indicator {β : Fin n → ℕ | N ≤ β k₁} (fun β ↦ ∏ k : Fin n, q ^ (β k)) β)
        (fun _ _ ↦ mul_nonneg hC (Set.indicator_nonneg (fun γ _ ↦ hprod_nn γ) _))
        (Finset.mem_univ k₀)
      rw [Set.indicator_of_mem hk₀] at hs; exact (hterm_le β).trans hs
    · rw [Set.indicator_of_notMem hβ]
      exact Finset.sum_nonneg fun _ _ ↦
        mul_nonneg hC (Set.indicator_nonneg (fun γ _ ↦ hprod_nn γ) _)
  have hdom : Summable fun β : Fin n → ℕ ↦ ∑ k₀ : Fin n,
      C * Set.indicator {β : Fin n → ℕ | N ≤ β k₀} (fun β ↦ ∏ k : Fin n, q ^ (β k)) β :=
    (hasSum_sum fun k₀ _ ↦ (hT_sum k₀).hasSum).summable
  change ∑' β : ({β : Fin n → ℕ | ∃ k : Fin n, N ≤ β k} : Set (Fin n → ℕ)),
      |c β.1| * |∏ k : Fin n, (x k) ^ (β.1 k)| ≤ _
  rw [tsum_subtype {β : Fin n → ℕ | ∃ k : Fin n, N ≤ β k}
    (fun β ↦ |c β| * |∏ k : Fin n, (x k) ^ (β k)|)]
  refine ((Summable.of_nonneg_of_le (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _)
    hpwise hdom).tsum_le_tsum hpwise hdom).trans_eq ?_
  rw [Summable.tsum_finsetSum fun k₀ _ ↦ hT_sum k₀]
  have hgeom : (1 - q)⁻¹ = (1 + δ) / δ := by
    dsimp only [q]; field_simp [hδ.ne', (by linarith : (1 : ℝ) + δ ≠ 0)]; ring
  simp_rw [tsum_mul_left, tsum_indicator_coord_ge hq0 hq1 N, hgeom,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end MultivariateErrorAndTail

end Papers.arxiv_2207_04605
