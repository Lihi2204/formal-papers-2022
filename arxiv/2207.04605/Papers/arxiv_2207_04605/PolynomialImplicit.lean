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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2207_04605.Defs
public import Papers.arxiv_2207_04605.VandermondeTensor

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Polynomial Implicit Functions

Formalization of Section 3 (`\label{pif}`) of Kyung Soo Rim's *Analytic Implicit Functions*
(`arXiv:2207.04605v1`), constructing exact tensor-contraction formulas for polynomial implicit
functions without differentiability, together with the $C^1$ polynomial implicit function corollary
and the bivariate surface factorization example.

## Main declarations

* `cellData`, `polyCoeffTensor`,
  `evalGridPoly`, `gridMvPoly`,
  `shiftedCoeffs`: cell integral data `d_α`, the difference-Vandermonde
  polynomial coefficient tensor, evaluation of shifted grid polynomials, their `MvPolynomial`
  counterpart, and canonical shifted Taylor coefficients.
* `setIntegral_boxRect_prod`, `setIntegral_gridBlock_monomial`,
  `setIntegral_gridBlock_evalGridPoly`: fundamental integration identities over
  compact rectangles and uniform grid blocks.
* `eq_hadamardTensor_inv_of_setIntegral_gridBlock_eq`,
  `setIntegral_gridBlock_evalGridPoly_hadamardTensor_inv`,
  `eq_of_eqOn_boxRect_evalGridPoly`,
  `eq_of_gridMvPoly_eq`: linear-algebraic inversion and uniqueness of polynomial
  coefficients from grid-block integrals.
* `cellData_eq_setIntegral_of_hasOrientedUniqueRootOn`,
  `cellData_eq_setIntegral_of_hasSingleJumpOn`: identification of `cellData`
  with the grid-block integral of the implicit function.
* `polyCoeffTensor_of_integral_eq`,
  `polyCoeffTensor_eq_shiftedCoeffs_of_hasOrientedUniqueRootOn`,
  `polyCoeffTensor_eq_shiftedCoeffs_of_hasSingleJumpOn`,
  `theorem_polynomial_solution`,
  `theorem_polynomial_solution_of_hasSingleJumpOn`,
  `polyCoeffTensor_eq_zero_of_degreeOf_lt`,
  `polyCoeffTensor_indep_of_partition`,
  `corollary_poly_ift`: polynomial implicit function reconstruction, vanishing of
  higher-degree tensor components, partition-size independence, and the $C^1$ polynomial corollary.
* `ex31F`, `ex31F_eq_factor`,
  `ex31_roots_and_derivs`, `ex31_first_hasSingleJumpOn`,
  `ex31_first_polyCoeffTensor`, `ex31_second_hasSingleJumpOn`,
  `ex31_second_polyCoeffTensor`: exact algebraic factorization and coefficient
  tensor verification for the cubic/quartic surface example.

## Source correspondence

* `Implicit_function_theorem2022-v12_final.tex`, Section 3 (`\label{pif}`, lines 624–937):
  `cellData` (`\eqref{data}`), `cellData_eq_setIntegral_of_hasSingleJumpOn` (`\eqref{2nd data}`),
  `polyCoeffTensor` (`\eqref{1st coefficients in poly}`), `setIntegral_gridBlock_evalGridPoly`
  (`\eqref{evaluation in poly}` and `\eqref{evaluation poly in matrix}`),
  `theorem_polynomial_solution` (`\label{polynomial solution}`),
  `polyCoeffTensor_eq_zero_of_degreeOf_lt` and `polyCoeffTensor_indep_of_partition` (lines 661–663
  and 716–725), `corollary_poly_ift` (`\label{poly ift}`), and Example 3.1 (lines 739–936).

## Formalization notes

Minor typographical note: the caption of Figure 1 (`Implicit_function_theorem2022-v12_final.tex`,
line 931) writes `(2, 0, -1)` for the first root `(2, 0, -2)` of `f = 0` from line 748.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2207_04605

/-! ### Cell Data, Coefficient Tensor, and Shifted Polynomials -/

section CellDataAndPolyEval

variable {n : ℕ}

/-- Cell integral data `d_α` associated to a grid block `gridBlock ξ η N α` on
`boxRect ξ η × [c, d]`:
`((1 + n_y(f)) / 2) |R_α| d + ((1 - n_y(f)) / 2) |R_α| c - n_y(f) v_{R_α × [c, d]}`. -/
noncomputable def cellData (f : (Fin n → ℝ) × ℝ → ℝ) (ξ η : Fin n → ℝ) (c d : ℝ)
    (N : Fin n → ℕ) (α : ∀ k, Fin (N k)) : ℝ :=
  ((1 + jumpOrientation f ξ η c d) / 2) * volume.real (gridBlock ξ η N α) * d +
    ((1 - jumpOrientation f ξ η c d) / 2) * volume.real (gridBlock ξ η N α) * c -
    jumpOrientation f ξ η c d * volumeElement f (gridBlock ξ η N α) c d

theorem cellData_def (f : (Fin n → ℝ) × ℝ → ℝ) (ξ η : Fin n → ℝ) (c d : ℝ)
    (N : Fin n → ℕ) (α : ∀ k, Fin (N k)) :
    cellData f ξ η c d N α =
      ((1 + jumpOrientation f ξ η c d) / 2) * volume.real (gridBlock ξ η N α) * d +
        ((1 - jumpOrientation f ξ η c d) / 2) * volume.real (gridBlock ξ η N α) * c -
        jumpOrientation f ξ η c d * volumeElement f (gridBlock ξ η N α) c d :=
  rfl

/-- Polynomial implicit function coefficient tensor centered at `a`:
`W ∘ contractAllModes (fun k ↦ (V_{N_k})⁻¹) (cellData f ξ η c d N)`. -/
noncomputable def polyCoeffTensor (f : (Fin n → ℝ) × ℝ → ℝ) (ξ η a : Fin n → ℝ) (c d : ℝ)
    (N : Fin n → ℕ) : (∀ k, Fin (N k)) → ℝ :=
  hadamardTensor (weightTensor N)
    (contractAllModes (fun k ↦ (diffVandermonde (ξ k) (η k) (a k) (N k))⁻¹)
      (cellData f ξ η c d N))

theorem polyCoeffTensor_def (f : (Fin n → ℝ) × ℝ → ℝ) (ξ η a : Fin n → ℝ) (c d : ℝ)
    (N : Fin n → ℕ) :
    polyCoeffTensor f ξ η a c d N =
      hadamardTensor (weightTensor N)
        (contractAllModes (fun k ↦ (diffVandermonde (ξ k) (η k) (a k) (N k))⁻¹)
          (cellData f ξ η c d N)) :=
  rfl

/-- Evaluation of the shifted multivariate polynomial `∑ β, c β * ∏ k, (x k - a k)^(β k)` on
`Fin n → ℝ`. -/
noncomputable def evalGridPoly (N : Fin n → ℕ) (c : (∀ k, Fin (N k)) → ℝ)
    (a x : Fin n → ℝ) : ℝ :=
  ∑ β : (∀ k, Fin (N k)), c β * ∏ k : Fin n, (x k - a k) ^ (β k : ℕ)

theorem evalGridPoly_def (N : Fin n → ℕ) (c : (∀ k, Fin (N k)) → ℝ) (a x : Fin n → ℝ) :
    evalGridPoly N c a x =
      ∑ β : (∀ k, Fin (N k)), c β * ∏ k : Fin n, (x k - a k) ^ (β k : ℕ) :=
  rfl

/-- Continuity of `evalGridPoly N c a` on `Fin n → ℝ`. -/
theorem continuous_evalGridPoly (N : Fin n → ℕ) (c : (∀ k, Fin (N k)) → ℝ) (a : Fin n → ℝ) :
    Continuous (evalGridPoly N c a) := by
  unfold evalGridPoly
  fun_prop

/-- Integrability of `evalGridPoly N c a` over any compact rectangle `boxRect ξ η`. -/
theorem integrableOn_evalGridPoly_boxRect (N : Fin n → ℕ) (c : (∀ k, Fin (N k)) → ℝ)
    (a ξ η : Fin n → ℝ) :
    IntegrableOn (evalGridPoly N c a) (boxRect ξ η) volume :=
  ((continuous_evalGridPoly N c a).continuousOn).integrableOn_compact (isCompact_boxRect ξ η)

/-- Formal `MvPolynomial (Fin n) ℝ` representation of a shifted grid polynomial centered at `a`. -/
noncomputable def gridMvPoly (N : Fin n → ℕ) (c : (∀ k, Fin (N k)) → ℝ)
    (a : Fin n → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ β : (∀ k, Fin (N k)),
    MvPolynomial.C (c β) * ∏ k : Fin n, (MvPolynomial.X k - MvPolynomial.C (a k)) ^ (β k : ℕ)

theorem gridMvPoly_def (N : Fin n → ℕ) (c : (∀ k, Fin (N k)) → ℝ) (a : Fin n → ℝ) :
    gridMvPoly N c a =
      ∑ β : (∀ k, Fin (N k)),
        MvPolynomial.C (c β) *
          ∏ k : Fin n, (MvPolynomial.X k - MvPolynomial.C (a k)) ^ (β k : ℕ) :=
  rfl

@[simp]
theorem eval_gridMvPoly (N : Fin n → ℕ) (c : (∀ k, Fin (N k)) → ℝ) (a x : Fin n → ℝ) :
    MvPolynomial.eval x (gridMvPoly N c a) = evalGridPoly N c a x := by
  simp only [gridMvPoly_def, evalGridPoly_def, map_sum, map_mul, map_prod, map_pow, map_sub,
    MvPolynomial.eval_C, MvPolynomial.eval_X]

/-- When all partition sizes `N k` are positive, `gridMvPoly N c a` has degree strictly less
than `N k` in each variable `k`. -/
theorem degreeOf_gridMvPoly_lt (N : Fin n → ℕ) (c : (∀ k, Fin (N k)) → ℝ) (a : Fin n → ℝ)
    (hN : ∀ k, 0 < N k) (k : Fin n) :
    (gridMvPoly N c a).degreeOf k < N k := by
  classical
  rw [gridMvPoly_def]
  refine (MvPolynomial.degreeOf_sum_le k Finset.univ _).trans_lt ?_
  rw [Finset.sup_lt_iff (hN k)]
  intro β _
  refine (MvPolynomial.degreeOf_C_mul_le _ k _).trans_lt ?_
  refine (MvPolynomial.degreeOf_prod_le k Finset.univ _).trans_lt ?_
  calc
    ∑ j : Fin n, ((MvPolynomial.X j - MvPolynomial.C (a j) : MvPolynomial (Fin n) ℝ) ^
        (β j : ℕ)).degreeOf k
        ≤ ∑ j : Fin n, (β j : ℕ) *
            (MvPolynomial.X j - MvPolynomial.C (a j) : MvPolynomial (Fin n) ℝ).degreeOf k :=
          Finset.sum_le_sum fun j _ ↦ MvPolynomial.degreeOf_pow_le k _ _
    _ ≤ ∑ j : Fin n, (β j : ℕ) * (if k = j then 1 else 0) := by
          refine Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ ?_
          refine (MvPolynomial.degreeOf_sub_le k _ _).trans ?_
          rw [MvPolynomial.degreeOf_X, MvPolynomial.degreeOf_C]
          simp
    _ = (β k : ℕ) := by simp
    _ < N k := (β k).isLt

/-- Canonical shifted Taylor coefficients of `p : MvPolynomial (Fin n) ℝ` around center `a`,
obtained from the `β`-coefficient of `p(X + a)`. -/
noncomputable def shiftedCoeffs (p : MvPolynomial (Fin n) ℝ) (a : Fin n → ℝ)
    (N : Fin n → ℕ) : (∀ k, Fin (N k)) → ℝ :=
  fun β ↦
    (MvPolynomial.aeval (fun k ↦ MvPolynomial.X k + MvPolynomial.C (a k)) p).coeff
      (Finsupp.equivFunOnFinite.symm fun k ↦ (β k : ℕ))

theorem shiftedCoeffs_def (p : MvPolynomial (Fin n) ℝ) (a : Fin n → ℝ)
    (N : Fin n → ℕ) (β : ∀ k, Fin (N k)) :
    shiftedCoeffs p a N β =
      (MvPolynomial.aeval (fun k ↦ MvPolynomial.X k + MvPolynomial.C (a k)) p).coeff
        (Finsupp.equivFunOnFinite.symm fun k ↦ (β k : ℕ)) :=
  rfl

private theorem degreeOf_aeval_add_C_le (p : MvPolynomial (Fin n) ℝ) (a : Fin n → ℝ) (k : Fin n) :
    (MvPolynomial.aeval (fun j ↦ MvPolynomial.X j + MvPolynomial.C (a j)) p).degreeOf k ≤
      p.degreeOf k := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (MvPolynomial.degreeOf_sum_le k p.support _).trans ?_
  rw [Finset.sup_le_iff]
  intro m hm
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.degreeOf_C_mul_le _ k _).trans ?_
  rw [Finsupp.prod, map_prod]
  refine (MvPolynomial.degreeOf_prod_le k m.support _).trans ?_
  calc
    ∑ j ∈ m.support,
        (MvPolynomial.aeval (fun r ↦ MvPolynomial.X r + MvPolynomial.C (a r))
          ((MvPolynomial.X j : MvPolynomial (Fin n) ℝ) ^ m j)).degreeOf k
        ≤ ∑ j ∈ m.support, m j *
            (MvPolynomial.X j + MvPolynomial.C (a j) : MvPolynomial (Fin n) ℝ).degreeOf k := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [map_pow, MvPolynomial.aeval_X]
          exact MvPolynomial.degreeOf_pow_le k _ _
    _ ≤ ∑ j ∈ m.support, m j * (if k = j then 1 else 0) := by
          refine Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ ?_
          refine (MvPolynomial.degreeOf_add_le k _ _).trans ?_
          rw [MvPolynomial.degreeOf_X, MvPolynomial.degreeOf_C]
          simp
    _ ≤ m k := by
          by_cases hk : k ∈ m.support
          · rw [Finset.sum_eq_single k]
            · simp
            · intro j _ hjk
              simp [hjk.symm]
            · intro hk'
              exact absurd hk hk'
          · rw [Finset.sum_eq_zero]
            · exact Nat.zero_le _
            · intro j hj
              have hne : k ≠ j := fun h ↦ hk (h ▸ hj)
              simp [hne]
    _ ≤ p.degreeOf k := MvPolynomial.monomial_le_degreeOf k hm

/-- Any entry `shiftedCoeffs p a N β` whose index exceeds `p.degreeOf k` in some coordinate `k`
vanishes. -/
theorem shiftedCoeffs_eq_zero_of_degreeOf_lt (p : MvPolynomial (Fin n) ℝ) (a : Fin n → ℝ)
    (N : Fin n → ℕ) {β : ∀ k, Fin (N k)} (hβ : ∃ k, p.degreeOf k < (β k : ℕ)) :
    shiftedCoeffs p a N β = 0 := by
  obtain ⟨k, hk⟩ := hβ
  let q := MvPolynomial.aeval (fun j ↦ MvPolynomial.X j + MvPolynomial.C (a j)) p
  have hq : q.degreeOf k < (β k : ℕ) := (degreeOf_aeval_add_C_le p a k).trans_lt hk
  have hnot : (Finsupp.equivFunOnFinite.symm fun j ↦ (β j : ℕ)) ∉ q.support := by
    refine MvPolynomial.notMem_support_of_degreeOf_lt k ?_
    simpa [Finsupp.coe_equivFunOnFinite_symm] using hq
  rw [shiftedCoeffs_def]
  exact MvPolynomial.notMem_support_iff.mp hnot

/-- Shifted Taylor coefficients are invariant under enlarging the grid shape `N ≤ N'`. -/
theorem shiftedCoeffs_castLE (p : MvPolynomial (Fin n) ℝ) (a : Fin n → ℝ)
    {N N' : Fin n → ℕ} (hNN' : ∀ k, N k ≤ N' k) (β : ∀ k, Fin (N k)) :
    shiftedCoeffs p a N β = shiftedCoeffs p a N' (fun k ↦ Fin.castLE (hNN' k) (β k)) := by
  simp [shiftedCoeffs_def]

/-- Reconstruction of any multivariate polynomial `p` satisfying `∀ k, p.degreeOf k < N k` as
`gridMvPoly N (shiftedCoeffs p a N) a`. -/
theorem gridMvPoly_shiftedCoeffs {p : MvPolynomial (Fin n) ℝ} {a : Fin n → ℝ} {N : Fin n → ℕ}
    (hp : ∀ k, p.degreeOf k < N k) :
    gridMvPoly N (shiftedCoeffs p a N) a = p := by
  classical
  let q := MvPolynomial.aeval (fun j ↦ MvPolynomial.X j + MvPolynomial.C (a j)) p
  let φ : (∀ k, Fin (N k)) → (Fin n →₀ ℕ) :=
    fun β ↦ Finsupp.equivFunOnFinite.symm fun k ↦ (β k : ℕ)
  have hφ_inj : Function.Injective φ := by
    intro β₁ β₂ h
    ext k
    have hk := DFunLike.congr_fun h k
    simpa [φ, Finsupp.coe_equivFunOnFinite_symm] using hk
  have hsub : q.support ⊆ Finset.univ.image φ := by
    intro m hm
    have hm_lt : ∀ k, m k < N k := fun k ↦
      (MvPolynomial.monomial_le_degreeOf k hm).trans_lt
        ((degreeOf_aeval_add_C_le p a k).trans_lt (hp k))
    refine Finset.mem_image.mpr ⟨fun k ↦ ⟨m k, hm_lt k⟩, Finset.mem_univ _, ?_⟩
    ext k
    simp [φ]
  have hq_sum : q = ∑ β : (∀ k, Fin (N k)),
      MvPolynomial.C (shiftedCoeffs p a N β) * ∏ k : Fin n, MvPolynomial.X k ^ (β k : ℕ) := by
    calc
      q = ∑ m ∈ q.support, MvPolynomial.monomial m (q.coeff m) := q.as_sum
      _ = ∑ m ∈ Finset.univ.image φ, MvPolynomial.monomial m (q.coeff m) := by
          refine Finset.sum_subset hsub ?_
          intro m _ hm_not
          rw [MvPolynomial.notMem_support_iff.mp hm_not, map_zero]
      _ = ∑ β : (∀ k, Fin (N k)), MvPolynomial.monomial (φ β) (q.coeff (φ β)) :=
          Finset.sum_image fun β₁ _ β₂ _ h ↦ hφ_inj h
      _ = ∑ β : (∀ k, Fin (N k)),
            MvPolynomial.C (shiftedCoeffs p a N β) *
              ∏ k : Fin n, MvPolynomial.X k ^ (β k : ℕ) := by
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [MvPolynomial.monomial_eq, shiftedCoeffs_def]
          congr 1
          rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          simp [φ]
  have hcomp :
      MvPolynomial.aeval (fun j ↦ MvPolynomial.X j - MvPolynomial.C (a j)) q = p := by
    change ((MvPolynomial.aeval (fun j ↦ MvPolynomial.X j - MvPolynomial.C (a j))).comp
      (MvPolynomial.aeval (fun j ↦ MvPolynomial.X j + MvPolynomial.C (a j)))) p = p
    have hcomp_id :
        (MvPolynomial.aeval (fun j ↦ MvPolynomial.X j - MvPolynomial.C (a j))).comp
          (MvPolynomial.aeval (fun j ↦ MvPolynomial.X j + MvPolynomial.C (a j))) =
          AlgHom.id ℝ (MvPolynomial (Fin n) ℝ) := by
      apply MvPolynomial.algHom_ext
      intro j
      simp
    rw [hcomp_id, AlgHom.id_apply]
  conv_rhs => rw [← hcomp, hq_sum]
  rw [map_sum, gridMvPoly_def]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  simp [MvPolynomial.algebraMap_eq]

/-- Pointwise evaluation identity `evalGridPoly N (shiftedCoeffs p a N) a x = p.eval x` when
`∀ k, p.degreeOf k < N k`. -/
theorem evalGridPoly_shiftedCoeffs {p : MvPolynomial (Fin n) ℝ} {a : Fin n → ℝ} {N : Fin n → ℕ}
    (hp : ∀ k, p.degreeOf k < N k) (x : Fin n → ℝ) :
    evalGridPoly N (shiftedCoeffs p a N) a x = p.eval x := by
  rw [← eval_gridMvPoly, gridMvPoly_shiftedCoeffs hp]

end CellDataAndPolyEval

/-! ### Grid-Block Polynomial Integration and Coefficient Inversion -/

section GridPolynomialIntegration

private theorem setIntegral_Icc_sub_pow (l r a : ℝ) (hlr : l ≤ r) (m : ℕ) :
    ∫ t in Icc l r, (t - a) ^ m = ((r - a) ^ (m + 1) - (l - a) ^ (m + 1)) / ((m : ℝ) + 1) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlr,
    intervalIntegral.integral_comp_sub_right (fun t ↦ t ^ m) a, integral_pow]

/-- Set integral of a separable product over a compact rectangle `boxRect l r` factors as the
product of 1D set integrals over `[l k, r k]`. -/
theorem setIntegral_boxRect_prod {n : ℕ} (l r : Fin n → ℝ) (h : Fin n → ℝ → ℝ) :
    ∫ x in boxRect l r, ∏ k : Fin n, h k (x k) =
      ∏ k : Fin n, ∫ t in Icc (l k) (r k), h k t := by
  rw [boxRect_def, volume_pi, Measure.restrict_pi_pi]
  exact MeasureTheory.integral_fin_nat_prod_eq_prod h

/-- Exact evaluation of `∫_{R_α} ∏_k (x_k - a_k)^{β_k} dx` in terms of `diffVandermonde` entries
and `weightTensor`. -/
theorem setIntegral_gridBlock_monomial {n : ℕ} {ξ η a : Fin n → ℝ} {N : Fin n → ℕ}
    (hξη : ∀ k, ξ k ≤ η k) (α β : ∀ k, Fin (N k)) :
    ∫ x in gridBlock ξ η N α, ∏ k : Fin n, (x k - a k) ^ (β k : ℕ) =
      (∏ k : Fin n, diffVandermonde (ξ k) (η k) (a k) (N k) (α k) (β k)) /
        weightTensor N β := by
  rw [gridBlock_def, setIntegral_boxRect_prod _ _ (fun k t ↦ (t - a k) ^ (β k : ℕ)),
    weightTensor_apply, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hstep : 0 ≤ gridStep ξ η N k := gridStep_nonneg hξη N k
  rw [setIntegral_Icc_sub_pow _ _ _ (by linarith), diffVandermonde_apply, gridStep_def]

/-- Fundamental matrix-tensor integration identity: integrating `evalGridPoly N c a` over
`gridBlock ξ η N α` yields the `α`-entry of
`contractAllModes (fun k ↦ diffVandermonde ...) (c / weightTensor N)`. -/
theorem setIntegral_gridBlock_evalGridPoly {n : ℕ} {ξ η a : Fin n → ℝ} {N : Fin n → ℕ}
    (hξη : ∀ k, ξ k ≤ η k) (c : (∀ k, Fin (N k)) → ℝ) (α : ∀ k, Fin (N k)) :
    ∫ x in gridBlock ξ η N α, evalGridPoly N c a x =
      contractAllModes (fun k ↦ diffVandermonde (ξ k) (η k) (a k) (N k))
        (fun β ↦ c β / weightTensor N β) α := by
  have hint : ∀ β ∈ (Finset.univ : Finset (∀ k, Fin (N k))),
      IntegrableOn (fun x ↦ c β * ∏ k : Fin n, (x k - a k) ^ (β k : ℕ))
        (gridBlock ξ η N α) volume := by
    intro β _
    refine ContinuousOn.integrableOn_compact (isCompact_boxRect _ _) ?_
    fun_prop
  simp_rw [evalGridPoly_def]
  rw [integral_finsetSum _ hint, contractAllModes_eq_sum_prod]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [integral_const_mul, setIntegral_gridBlock_monomial hξη α β]
  ring

/-- Linear-algebraic inversion: any coefficient tensor `c` whose grid-block integrals of
`evalGridPoly N c a` match a data tensor `D` on a non-degenerate partition is uniquely recovered by
`hadamardTensor (weightTensor N) (contractAllModes (fun k ↦ (V_{N_k})⁻¹) D)`. -/
theorem eq_hadamardTensor_inv_of_setIntegral_gridBlock_eq {n : ℕ} {ξ η a : Fin n → ℝ}
    {N : Fin n → ℕ} (hξη : ∀ k, ξ k < η k) (hN : ∀ k, 0 < N k)
    {c D : (∀ k, Fin (N k)) → ℝ}
    (hD : ∀ α, ∫ x in gridBlock ξ η N α, evalGridPoly N c a x = D α) :
    c = hadamardTensor (weightTensor N)
      (contractAllModes (fun k ↦ (diffVandermonde (ξ k) (η k) (a k) (N k))⁻¹) D) := by
  have hcontract :
      contractAllModes (fun k ↦ diffVandermonde (ξ k) (η k) (a k) (N k))
        (fun β ↦ c β / weightTensor N β) = D := by
    ext α
    rw [← setIntegral_gridBlock_evalGridPoly (fun k ↦ (hξη k).le) c α, hD α]
  have hunit : ∀ k, IsUnit (diffVandermonde (ξ k) (η k) (a k) (N k)).det :=
    fun k ↦ isUnit_det_diffVandermonde (hξη k) (a k) (hN k)
  have hdiv :
      (fun β ↦ c β / weightTensor N β) =
        contractAllModes (fun k ↦ (diffVandermonde (ξ k) (η k) (a k) (N k))⁻¹) D := by
    rw [← hcontract, contractAllModes_inv_left _ hunit]
  ext β
  have hβ := congrFun hdiv β
  rw [hadamardTensor_apply, ← hβ, mul_div_cancel₀ _ (weightTensor_ne_zero N β)]

/-- Converse integral identity: defining `c` via `hadamardTensor (weightTensor N)` and inverse
difference-Vandermonde contractions of `D` reproduces `D α` as the integral of `evalGridPoly`
over every grid block `gridBlock ξ η N α`. -/
theorem setIntegral_gridBlock_evalGridPoly_hadamardTensor_inv {n : ℕ} {ξ η a : Fin n → ℝ}
    {N : Fin n → ℕ} (hξη : ∀ k, ξ k < η k) (hN : ∀ k, 0 < N k)
    (D : (∀ k, Fin (N k)) → ℝ) (α : ∀ k, Fin (N k)) :
    ∫ x in gridBlock ξ η N α,
        evalGridPoly N
          (hadamardTensor (weightTensor N)
            (contractAllModes (fun k ↦ (diffVandermonde (ξ k) (η k) (a k) (N k))⁻¹) D))
          a x = D α := by
  rw [setIntegral_gridBlock_evalGridPoly (fun k ↦ (hξη k).le)]
  have hsimp :
      (fun β ↦
        hadamardTensor (weightTensor N)
          (contractAllModes (fun k ↦ (diffVandermonde (ξ k) (η k) (a k) (N k))⁻¹) D) β /
          weightTensor N β) =
        contractAllModes (fun k ↦ (diffVandermonde (ξ k) (η k) (a k) (N k))⁻¹) D := by
    ext β
    rw [hadamardTensor_apply, mul_div_cancel_left₀ _ (weightTensor_ne_zero N β)]
  rw [hsimp, contractAllModes_inv_right _ fun k ↦ isUnit_det_diffVandermonde (hξη k) (a k) (hN k)]

/-- Uniqueness of shifted grid polynomial coefficients on a non-degenerate rectangle
`boxRect ξ η`. -/
theorem eq_of_eqOn_boxRect_evalGridPoly {n : ℕ} {ξ η a : Fin n → ℝ} {N : Fin n → ℕ}
    (hξη : ∀ k, ξ k < η k) (hN : ∀ k, 0 < N k) {c₁ c₂ : (∀ k, Fin (N k)) → ℝ}
    (heq : ∀ x ∈ boxRect ξ η, evalGridPoly N c₁ a x = evalGridPoly N c₂ a x) :
    c₁ = c₂ := by
  let D : (∀ k, Fin (N k)) → ℝ := fun α ↦ ∫ x in gridBlock ξ η N α, evalGridPoly N c₂ a x
  have h1 : ∀ α, ∫ x in gridBlock ξ η N α, evalGridPoly N c₁ a x = D α := fun α ↦ by
    refine setIntegral_congr_fun (measurableSet_boxRect _ _) fun x hx ↦ ?_
    exact heq x (gridBlock_subset_boxRect (fun k ↦ (hξη k).le) hN α hx)
  have h2 : ∀ α, ∫ x in gridBlock ξ η N α, evalGridPoly N c₂ a x = D α := fun _ ↦ rfl
  rw [eq_hadamardTensor_inv_of_setIntegral_gridBlock_eq hξη hN h1,
    eq_hadamardTensor_inv_of_setIntegral_gridBlock_eq hξη hN h2]

/-- Uniqueness of coefficients in `gridMvPoly N c a` when all partition sizes `N k` are
positive. -/
theorem eq_of_gridMvPoly_eq {n : ℕ} {N : Fin n → ℕ} (hN : ∀ k, 0 < N k)
    {c₁ c₂ : (∀ k, Fin (N k)) → ℝ} {a : Fin n → ℝ}
    (heq : gridMvPoly N c₁ a = gridMvPoly N c₂ a) :
    c₁ = c₂ := by
  refine eq_of_eqOn_boxRect_evalGridPoly (ξ := fun _ ↦ 0) (η := fun _ ↦ 1) (a := a)
    (fun _ ↦ zero_lt_one) hN fun x _ ↦ ?_
  rw [← eval_gridMvPoly, ← eval_gridMvPoly, heq]

end GridPolynomialIntegration

/-! ### From Single Jump Discontinuity to Cell Integral Data -/

section IntegralDataBridge

private theorem cross_sign_mul_sub_pos {X : Type*} {f : X × ℝ → ℝ} {c d : ℝ} {x : X}
    {s y₀ : ℝ} (hcd : c < d) (hy₀ : y₀ ∈ Icc c d) (hcross : IsOrientedCrossAt f c d x s y₀) :
    0 < s * (f (x, d) - f (x, c)) := by
  have hfc_nonpos : s * f (x, c) ≤ 0 := by
    rcases eq_or_lt_of_le hy₀.1 with rfl | hcy
    · rw [hcross.2.2.1, mul_zero]
    · exact (hcross.2.1 c ⟨le_rfl, hcy⟩).le
  have hfd_nonneg : 0 ≤ s * f (x, d) := by
    rcases eq_or_lt_of_le hy₀.2 with rfl | hyd
    · rw [hcross.2.2.1, mul_zero]
    · exact (hcross.2.2.2 d ⟨hyd, le_rfl⟩).le
  rcases eq_or_lt_of_le hy₀.1 with hcy | hcy
  · have hyd : y₀ < d := hcy ▸ hcd
    have hfd_pos : 0 < s * f (x, d) := hcross.2.2.2 d ⟨hyd, le_rfl⟩
    linarith
  · have hfc_neg : s * f (x, c) < 0 := hcross.2.1 c ⟨le_rfl, hcy⟩
    linarith

private theorem pointwiseJumpSign_eq_jumpOrientation_on_boxRect {n : ℕ}
    {f : (Fin n → ℝ) × ℝ → ℝ} {ξ η : Fin n → ℝ} {c d : ℝ}
    (hξη : ∀ k, ξ k ≤ η k) (hf : ContinuousOn f (boxRect ξ η ×ˢ Icc c d))
    (hroot : HasOrientedUniqueRootOn f (boxRect ξ η) c d) :
    ∀ x ∈ boxRect ξ η, pointwiseJumpSign f c d x = jumpOrientation f ξ η c d := by
  have hcd : c < d := hroot.1
  have hξ_mem : ξ ∈ boxRect ξ η := left_mem_boxRect hξη
  obtain ⟨yξ, hyξ, sξ, hcrossξ⟩ := hroot.2 ξ hξ_mem
  have hsξ_eq : jumpOrientation f ξ η c d = sξ :=
    pointwiseJumpSign_eq_of_isOrientedCrossAt hcd hyξ hcrossξ
  have hsξ_pos : 0 < sξ * (f (ξ, d) - f (ξ, c)) :=
    cross_sign_mul_sub_pos hcd hyξ hcrossξ
  intro x hx_mem
  obtain ⟨yx, hyx, sx, hcrossx⟩ := hroot.2 x hx_mem
  have hsx_eq : pointwiseJumpSign f c d x = sx :=
    pointwiseJumpSign_eq_of_isOrientedCrossAt hcd hyx hcrossx
  rw [hsx_eq, hsξ_eq]
  by_contra hne
  have hsx_opp : sx = -sξ := by
    rcases hcrossξ.1 with rfl | rfl <;> rcases hcrossx.1 with rfl | rfl <;> simp_all
  have hx_neg : sξ * (f (x, d) - f (x, c)) < 0 := by
    have h := cross_sign_mul_sub_pos hcd hyx hcrossx
    rw [hsx_opp, neg_mul] at h
    linarith
  let γ : ℝ → Fin n → ℝ := fun t ↦ (1 - t) • ξ + t • x
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ boxRect ξ η := by
    intro t ht
    exact (convex_boxRect ξ η) hξ_mem hx_mem (sub_nonneg.mpr ht.2) ht.1 (by ring)
  let ψ : ℝ → ℝ := fun t ↦ sξ * (f (γ t, d) - f (γ t, c))
  have hγ_cont : Continuous γ := by fun_prop
  have hψ_cont : ContinuousOn ψ (Icc 0 1) := by
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.sub ?_ ?_)
    · refine hf.comp (hγ_cont.continuousOn.prodMk continuousOn_const) fun t ht ↦ ?_
      exact ⟨hγ_mem t ht, ⟨hcd.le, le_rfl⟩⟩
    · refine hf.comp (hγ_cont.continuousOn.prodMk continuousOn_const) fun t ht ↦ ?_
      exact ⟨hγ_mem t ht, ⟨le_rfl, hcd.le⟩⟩
  have hψ0 : ψ 0 = sξ * (f (ξ, d) - f (ξ, c)) := by simp [ψ, γ]
  have hψ1 : ψ 1 = sξ * (f (x, d) - f (x, c)) := by simp [ψ, γ]
  obtain ⟨t₀, ht₀, hψt₀⟩ := intermediate_value_Icc' zero_le_one hψ_cont
    (show (0 : ℝ) ∈ Icc (ψ 1) (ψ 0) from ⟨hψ1 ▸ hx_neg.le, hψ0 ▸ hsξ_pos.le⟩)
  have hz_mem : γ t₀ ∈ boxRect ξ η := hγ_mem t₀ ht₀
  obtain ⟨yz, hyz, sz, hcrossz⟩ := hroot.2 (γ t₀) hz_mem
  have hz_pos : 0 < sz * (f (γ t₀, d) - f (γ t₀, c)) :=
    cross_sign_mul_sub_pos hcd hyz hcrossz
  have hsξ_ne : sξ ≠ 0 := by rcases hcrossξ.1 with rfl | rfl <;> norm_num
  have hdiff_zero : f (γ t₀, d) - f (γ t₀, c) = 0 := (mul_eq_zero.mp hψt₀).resolve_left hsξ_ne
  rw [hdiff_zero, mul_zero] at hz_pos
  exact lt_irrefl 0 hz_pos

private theorem integrableOn_heavisideY_prod_of_continuousOn {n : ℕ}
    {f : (Fin n → ℝ) × ℝ → ℝ} {ξ η : Fin n → ℝ} {c d : ℝ} {R' : Set (Fin n → ℝ)}
    (hR'_sub : R' ⊆ boxRect ξ η) (hR'_meas : MeasurableSet R') (hR'_fin : volume R' ≠ ⊤)
    (hf : ContinuousOn f (boxRect ξ η ×ˢ Icc c d)) :
    IntegrableOn (fun p : (Fin n → ℝ) × ℝ ↦ heavisideY f p.1 p.2) (R' ×ˢ Icc c d) volume := by
  let S : Set ((Fin n → ℝ) × ℝ) := R' ×ˢ Icc c d
  let μ : Measure ((Fin n → ℝ) × ℝ) := volume.restrict S
  have hS_sub : S ⊆ boxRect ξ η ×ˢ Icc c d := Set.prod_mono hR'_sub Subset.rfl
  have hS_meas : MeasurableSet S := hR'_meas.prod measurableSet_Icc
  have hf_aem : AEMeasurable f μ := ((hf.mono hS_sub).aestronglyMeasurable hS_meas).aemeasurable
  let f₀ := hf_aem.mk f
  have hf_ae : f =ᵐ[μ] f₀ := hf_aem.ae_eq_mk
  have hm_meas : Measurable (fun p : (Fin n → ℝ) × ℝ ↦ if 0 ≤ f₀ p then (1 : ℝ) else 0) :=
    Measurable.ite (hf_aem.measurable_mk measurableSet_Ici) measurable_const measurable_const
  have hae_eq : (fun p : (Fin n → ℝ) × ℝ ↦ heavisideY f p.1 p.2) =ᵐ[μ]
      fun p : (Fin n → ℝ) × ℝ ↦ if 0 ≤ f₀ p then (1 : ℝ) else 0 := by
    filter_upwards [hf_ae] with p hp
    simp only [heavisideY_def, hp]
  have haes : AEStronglyMeasurable (fun p : (Fin n → ℝ) × ℝ ↦ heavisideY f p.1 p.2) μ :=
    hm_meas.aestronglyMeasurable.congr hae_eq.symm
  have hS_lt_top : volume S < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top hR'_fin.lt_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  have hfin : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hS_lt_top⟩
  refine (memLp_top_of_bound haes 1 (Eventually.of_forall fun p ↦ ?_)).integrable le_top
  rw [Real.norm_eq_abs, abs_of_nonneg (heavisideY_nonneg f p.1 p.2)]
  exact heavisideY_le_one f p.1 p.2

private theorem setIntegral_Icc_heavisideY_of_isOrientedCrossAt {X : Type*}
    {f : X × ℝ → ℝ} {c d : ℝ} {x : X} {s y₀ : ℝ}
    (hy₀ : y₀ ∈ Icc c d) (hcross : IsOrientedCrossAt f c d x s y₀) :
    (s = 1 → ∫ y in Icc c d, heavisideY f x y = d - y₀) ∧
      (s = -1 → ∫ y in Icc c d, heavisideY f x y = y₀ - c) := by
  constructor
  · intro hs
    subst hs
    have hcongr : EqOn (heavisideY f x) ((Icc y₀ d).indicator (fun _ ↦ (1 : ℝ))) (Icc c d) := by
      intro y hy
      by_cases hyy₀ : y < y₀
      · have hneg : f (x, y) < 0 := by simpa using hcross.2.1 y ⟨hy.1, hyy₀⟩
        rw [heavisideY_of_neg hneg, Set.indicator_of_notMem]
        exact fun h ↦ not_le.mpr hyy₀ h.1
      · have hyge : y₀ ≤ y := not_lt.mp hyy₀
        have hnonneg : 0 ≤ f (x, y) := by
          rcases eq_or_lt_of_le hyge with rfl | hgt
          · exact le_of_eq hcross.2.2.1.symm
          · exact (by simpa using hcross.2.2.2 y ⟨hgt, hy.2⟩ : 0 < f (x, y)).le
        rw [heavisideY_of_nonneg hnonneg, Set.indicator_of_mem]
        exact ⟨hyge, hy.2⟩
    rw [setIntegral_congr_fun measurableSet_Icc hcongr,
      setIntegral_indicator measurableSet_Icc,
      inter_eq_self_of_subset_right (Icc_subset_Icc hy₀.1 le_rfl),
      setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hy₀.2)]
  · intro hs
    subst hs
    have hcongr : EqOn (heavisideY f x) ((Icc c y₀).indicator (fun _ ↦ (1 : ℝ))) (Icc c d) := by
      intro y hy
      by_cases hyy₀ : y ≤ y₀
      · have hnonneg : 0 ≤ f (x, y) := by
          rcases eq_or_lt_of_le hyy₀ with rfl | hlt
          · exact le_of_eq hcross.2.2.1.symm
          · have hneg : (-1 : ℝ) * f (x, y) < 0 := hcross.2.1 y ⟨hy.1, hlt⟩
            linarith
        rw [heavisideY_of_nonneg hnonneg, Set.indicator_of_mem]
        exact ⟨hy.1, hyy₀⟩
      · have hygt : y₀ < y := not_le.mp hyy₀
        have hneg : f (x, y) < 0 := by
          have hpos : 0 < (-1 : ℝ) * f (x, y) := hcross.2.2.2 y ⟨hygt, hy.2⟩
          linarith
        rw [heavisideY_of_neg hneg, Set.indicator_of_notMem]
        exact fun h ↦ not_le.mpr hygt h.2
    rw [setIntegral_congr_fun measurableSet_Icc hcongr,
      setIntegral_indicator measurableSet_Icc,
      inter_eq_self_of_subset_right (Icc_subset_Icc le_rfl hy₀.2),
      setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hy₀.1)]

/-- Under `HasOrientedUniqueRootOn` and continuity of `f` on `boxRect ξ η × [c, d]`, the cell
data `cellData f ξ η c d N α` equals `∫_{gridBlock ξ η N α} g dx`. -/
theorem cellData_eq_setIntegral_of_hasOrientedUniqueRootOn {n : ℕ}
    {f : (Fin n → ℝ) × ℝ → ℝ} {ξ η : Fin n → ℝ} {c d : ℝ} {N : Fin n → ℕ}
    {g : (Fin n → ℝ) → ℝ} (hξη : ∀ k, ξ k ≤ η k) (hN : ∀ k, 0 < N k)
    (hf : ContinuousOn f (boxRect ξ η ×ˢ Icc c d))
    (hroot : HasOrientedUniqueRootOn f (boxRect ξ η) c d)
    (hg_int : IntegrableOn g (boxRect ξ η) volume)
    (hg : ∀ x ∈ boxRect ξ η, g x ∈ Icc c d ∧ f (x, g x) = 0)
    (α : ∀ k, Fin (N k)) :
    cellData f ξ η c d N α = ∫ x in gridBlock ξ η N α, g x := by
  let Rα := gridBlock ξ η N α
  have hRα_sub : Rα ⊆ boxRect ξ η := gridBlock_subset_boxRect hξη hN α
  have hRα_meas : MeasurableSet Rα := measurableSet_boxRect _ _
  have hRα_fin : volume Rα ≠ ⊤ := by
    dsimp only [Rα]
    rw [gridBlock_def, volume_boxRect]
    exact (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top).ne
  have hvol_int :
      IntegrableOn (fun p : (Fin n → ℝ) × ℝ ↦ heavisideY f p.1 p.2) (Rα ×ˢ Icc c d) volume :=
    integrableOn_heavisideY_prod_of_continuousOn hRα_sub hRα_meas hRα_fin hf
  have hvol_fubini :
      volumeElement f Rα c d = ∫ x in Rα, ∫ y in Icc c d, heavisideY f x y := by
    rw [volumeElement_def, Measure.volume_eq_prod]
    exact setIntegral_prod (fun p : (Fin n → ℝ) × ℝ ↦ heavisideY f p.1 p.2)
      (by rwa [← Measure.volume_eq_prod])
  have hg_int_Rα : IntegrableOn g Rα volume := hg_int.mono_set hRα_sub
  have hs_const : ∀ x ∈ boxRect ξ η, pointwiseJumpSign f c d x = jumpOrientation f ξ η c d :=
    pointwiseJumpSign_eq_jumpOrientation_on_boxRect hξη hf hroot
  have hξ_mem : ξ ∈ boxRect ξ η := left_mem_boxRect hξη
  obtain ⟨yξ, hyξ, s₀, hcrossξ⟩ := hroot.2 ξ hξ_mem
  have hs₀_eq : jumpOrientation f ξ η c d = s₀ :=
    pointwiseJumpSign_eq_of_isOrientedCrossAt hroot.1 hyξ hcrossξ
  have hcross_gx : ∀ x ∈ Rα, IsOrientedCrossAt f c d x s₀ (g x) := by
    intro x hx
    have hx_box : x ∈ boxRect ξ η := hRα_sub hx
    obtain ⟨yx, hyx, sx, hcrossx⟩ := hroot.2 x hx_box
    have hsx : sx = s₀ := by
      have h1 := pointwiseJumpSign_eq_of_isOrientedCrossAt hroot.1 hyx hcrossx
      rw [← h1, hs_const x hx_box, hs₀_eq]
    have huniq : yx = g x := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpos := hcrossx.2.2.2 (g x) ⟨hlt, (hg x hx_box).1.2⟩
        rw [(hg x hx_box).2, mul_zero] at hpos
        exact lt_irrefl 0 hpos
      · have hneg := hcrossx.2.1 (g x) ⟨(hg x hx_box).1.1, hgt⟩
        rw [(hg x hx_box).2, mul_zero] at hneg
        exact lt_irrefl 0 hneg
    rwa [hsx, huniq] at hcrossx
  have hfin_Rα : IsFiniteMeasure (volume.restrict Rα) := by
    dsimp only [Rα]
    rw [gridBlock_def]
    exact isFiniteMeasure_restrict_boxRect _ _
  have hconst_d : IntegrableOn (fun _ : Fin n → ℝ ↦ d) Rα volume := integrableOn_const
  have hconst_c : IntegrableOn (fun _ : Fin n → ℝ ↦ c) Rα volume := integrableOn_const
  rw [cellData_def, hs₀_eq, hvol_fubini]
  rcases hcrossξ.1 with rfl | rfl
  · have hinner : EqOn (fun x ↦ ∫ y in Icc c d, heavisideY f x y) (fun x ↦ d - g x) Rα := by
      intro x hx
      exact (setIntegral_Icc_heavisideY_of_isOrientedCrossAt (hg x (hRα_sub hx)).1
        (hcross_gx x hx)).1 rfl
    rw [setIntegral_congr_fun hRα_meas hinner, integral_sub hconst_d hg_int_Rα,
      setIntegral_const, smul_eq_mul]
    ring
  · have hinner : EqOn (fun x ↦ ∫ y in Icc c d, heavisideY f x y) (fun x ↦ g x - c) Rα := by
      intro x hx
      exact (setIntegral_Icc_heavisideY_of_isOrientedCrossAt (hg x (hRα_sub hx)).1
        (hcross_gx x hx)).2 rfl
    rw [setIntegral_congr_fun hRα_meas hinner, integral_sub hg_int_Rα hconst_c,
      setIntegral_const, smul_eq_mul]
    ring

/-- Under `HasSingleJumpOn` and continuity of `f` on `boxRect ξ η × [c, d]`,
`cellData f ξ η c d N α` equals `∫_{gridBlock ξ η N α} g dx`. -/
theorem cellData_eq_setIntegral_of_hasSingleJumpOn {n : ℕ}
    {f : (Fin n → ℝ) × ℝ → ℝ} {ξ η : Fin n → ℝ} {c d : ℝ} {N : Fin n → ℕ}
    {g : (Fin n → ℝ) → ℝ} (hξη : ∀ k, ξ k ≤ η k) (hN : ∀ k, 0 < N k)
    (hf : ContinuousOn f (boxRect ξ η ×ˢ Icc c d))
    (hjump : HasSingleJumpOn f (boxRect ξ η) c d)
    (hg_int : IntegrableOn g (boxRect ξ η) volume)
    (hg : ∀ x ∈ boxRect ξ η, g x ∈ Icc c d ∧ f (x, g x) = 0)
    (α : ∀ k, Fin (N k)) :
    cellData f ξ η c d N α = ∫ x in gridBlock ξ η N α, g x :=
  cellData_eq_setIntegral_of_hasOrientedUniqueRootOn hξη hN hf hjump.hasOrientedUniqueRootOn
    hg_int hg α

end IntegralDataBridge

/-! ### Polynomial Implicit Function Theorems (Theorem 3.2 and Corollary 3.2.1) -/

section PolynomialSolutions

/-- Pure integral reconstruction: if `g` agrees with a multivariate polynomial `p` of degree `< N k`
in each coordinate on `boxRect ξ η` and `cellData f ξ η c d N α = ∫_{R_α} g dx` for all `α`, then
`polyCoeffTensor f ξ η a c d N` equals `shiftedCoeffs p a N` and `evalGridPoly` reproduces `p`
everywhere (and `g` on `boxRect ξ η`). -/
theorem polyCoeffTensor_of_integral_eq {n : ℕ} {f : (Fin n → ℝ) × ℝ → ℝ}
    {ξ η a : Fin n → ℝ} {c d : ℝ} {N : Fin n → ℕ}
    {g : (Fin n → ℝ) → ℝ} {p : MvPolynomial (Fin n) ℝ}
    (hξη : ∀ k, ξ k < η k) (hp_deg : ∀ k, p.degreeOf k < N k)
    (hg_eq : ∀ x ∈ boxRect ξ η, p.eval x = g x)
    (hcell : ∀ α : ∀ k, Fin (N k), cellData f ξ η c d N α = ∫ x in gridBlock ξ η N α, g x) :
    polyCoeffTensor f ξ η a c d N = shiftedCoeffs p a N ∧
      (∀ x : Fin n → ℝ, p.eval x = evalGridPoly N (polyCoeffTensor f ξ η a c d N) a x) ∧
      (∀ x ∈ boxRect ξ η, g x = evalGridPoly N (polyCoeffTensor f ξ η a c d N) a x) := by
  have hN : ∀ k, 0 < N k := fun k ↦ Nat.lt_of_le_of_lt (Nat.zero_le _) (hp_deg k)
  have hD : ∀ α, ∫ x in gridBlock ξ η N α, evalGridPoly N (shiftedCoeffs p a N) a x =
      cellData f ξ η c d N α := by
    intro α
    rw [hcell α]
    refine setIntegral_congr_fun (measurableSet_boxRect _ _) fun x hx ↦ ?_
    rw [evalGridPoly_shiftedCoeffs hp_deg,
      hg_eq x (gridBlock_subset_boxRect (fun k ↦ (hξη k).le) hN α hx)]
  have hcoeff : polyCoeffTensor f ξ η a c d N = shiftedCoeffs p a N := by
    rw [polyCoeffTensor_def]
    exact (eq_hadamardTensor_inv_of_setIntegral_gridBlock_eq hξη hN hD).symm
  refine ⟨hcoeff, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hcoeff, evalGridPoly_shiftedCoeffs hp_deg]
  · rw [← hg_eq x hx, hcoeff, evalGridPoly_shiftedCoeffs hp_deg]

/-- Coefficient tensor identity under `HasOrientedUniqueRootOn`:
`polyCoeffTensor f ξ η a c d N = shiftedCoeffs p a N`. -/
theorem polyCoeffTensor_eq_shiftedCoeffs_of_hasOrientedUniqueRootOn {n : ℕ}
    {f : (Fin n → ℝ) × ℝ → ℝ} {ξ η a : Fin n → ℝ} {c d : ℝ} {N : Fin n → ℕ}
    {p : MvPolynomial (Fin n) ℝ}
    (hξη : ∀ k, ξ k < η k) (hp_deg : ∀ k, p.degreeOf k < N k)
    (hf : ContinuousOn f (boxRect ξ η ×ˢ Icc c d))
    (hroot : HasOrientedUniqueRootOn f (boxRect ξ η) c d)
    (hp : ∀ x ∈ boxRect ξ η, p.eval x ∈ Icc c d ∧ f (x, p.eval x) = 0) :
    polyCoeffTensor f ξ η a c d N = shiftedCoeffs p a N := by
  have hN : ∀ k, 0 < N k := fun k ↦ Nat.lt_of_le_of_lt (Nat.zero_le _) (hp_deg k)
  have hp_int : IntegrableOn (fun x ↦ p.eval x) (boxRect ξ η) volume := by
    have hcont : Continuous (fun x ↦ p.eval x) := by
      have heq : (fun x ↦ p.eval x) = evalGridPoly N (shiftedCoeffs p a N) a := by
        ext x
        exact (evalGridPoly_shiftedCoeffs hp_deg x).symm
      rw [heq]
      exact continuous_evalGridPoly N (shiftedCoeffs p a N) a
    exact hcont.continuousOn.integrableOn_compact (isCompact_boxRect ξ η)
  have hcell : ∀ α, cellData f ξ η c d N α = ∫ x in gridBlock ξ η N α, p.eval x :=
    cellData_eq_setIntegral_of_hasOrientedUniqueRootOn (fun k ↦ (hξη k).le) hN hf hroot hp_int hp
  exact (polyCoeffTensor_of_integral_eq hξη hp_deg (fun _ _ ↦ rfl) hcell).1

/-- Coefficient tensor identity under `HasSingleJumpOn`:
`polyCoeffTensor f ξ η a c d N = shiftedCoeffs p a N`. -/
theorem polyCoeffTensor_eq_shiftedCoeffs_of_hasSingleJumpOn {n : ℕ}
    {f : (Fin n → ℝ) × ℝ → ℝ} {ξ η a : Fin n → ℝ} {c d : ℝ} {N : Fin n → ℕ}
    {p : MvPolynomial (Fin n) ℝ}
    (hξη : ∀ k, ξ k < η k) (hp_deg : ∀ k, p.degreeOf k < N k)
    (hf : ContinuousOn f (boxRect ξ η ×ˢ Icc c d))
    (hjump : HasSingleJumpOn f (boxRect ξ η) c d)
    (hp : ∀ x ∈ boxRect ξ η, p.eval x ∈ Icc c d ∧ f (x, p.eval x) = 0) :
    polyCoeffTensor f ξ η a c d N = shiftedCoeffs p a N :=
  polyCoeffTensor_eq_shiftedCoeffs_of_hasOrientedUniqueRootOn hξη hp_deg hf
    hjump.hasOrientedUniqueRootOn hp

/-- Boundary-inclusive `HasOrientedUniqueRootOn` polynomial implicit function reconstruction:
if `g` agrees with a multivariate polynomial `p` of degree `< N k` in each variable on
`boxRect ξ η` and satisfies `g x ∈ [c, d]` and `f (x, g x) = 0`, then for any center `a`,
`g x = evalGridPoly N (polyCoeffTensor f ξ η a c d N) a x` for all `x ∈ boxRect ξ η`. -/
theorem theorem_polynomial_solution {n : ℕ} {f : (Fin n → ℝ) × ℝ → ℝ}
    {ξ η a : Fin n → ℝ} {c d : ℝ} {N : Fin n → ℕ}
    {g : (Fin n → ℝ) → ℝ} {p : MvPolynomial (Fin n) ℝ}
    (hξη : ∀ k, ξ k < η k) (hp_deg : ∀ k, p.degreeOf k < N k)
    (hf : ContinuousOn f (boxRect ξ η ×ˢ Icc c d))
    (hroot : HasOrientedUniqueRootOn f (boxRect ξ η) c d)
    (hg : ∀ x ∈ boxRect ξ η, p.eval x = g x ∧ g x ∈ Icc c d ∧ f (x, g x) = 0) :
    ∀ x ∈ boxRect ξ η, g x = evalGridPoly N (polyCoeffTensor f ξ η a c d N) a x := by
  have hp : ∀ x ∈ boxRect ξ η, p.eval x ∈ Icc c d ∧ f (x, p.eval x) = 0 := by
    intro x hx
    obtain ⟨hpeq, hmem, hfzero⟩ := hg x hx
    rw [hpeq]
    exact ⟨hmem, hfzero⟩
  have hcoeff := polyCoeffTensor_eq_shiftedCoeffs_of_hasOrientedUniqueRootOn
    (a := a) hξη hp_deg hf hroot hp
  intro x hx
  rw [← (hg x hx).1, hcoeff, evalGridPoly_shiftedCoeffs hp_deg]

/-- Interior single-jump (`HasSingleJumpOn`) polynomial implicit function reconstruction. -/
theorem theorem_polynomial_solution_of_hasSingleJumpOn {n : ℕ} {f : (Fin n → ℝ) × ℝ → ℝ}
    {ξ η a : Fin n → ℝ} {c d : ℝ} {N : Fin n → ℕ}
    {g : (Fin n → ℝ) → ℝ} {p : MvPolynomial (Fin n) ℝ}
    (hξη : ∀ k, ξ k < η k) (hp_deg : ∀ k, p.degreeOf k < N k)
    (hf : ContinuousOn f (boxRect ξ η ×ˢ Icc c d))
    (hjump : HasSingleJumpOn f (boxRect ξ η) c d)
    (hg : ∀ x ∈ boxRect ξ η, p.eval x = g x ∧ g x ∈ Icc c d ∧ f (x, g x) = 0) :
    ∀ x ∈ boxRect ξ η, g x = evalGridPoly N (polyCoeffTensor f ξ η a c d N) a x :=
  theorem_polynomial_solution hξη hp_deg hf hjump.hasOrientedUniqueRootOn hg

/-- Vanishing of higher-degree entries of `polyCoeffTensor`: if `p.degreeOf k < (β k : ℕ)` for
some coordinate `k`, then `polyCoeffTensor f ξ η a c d N β = 0`. -/
theorem polyCoeffTensor_eq_zero_of_degreeOf_lt {n : ℕ} {f : (Fin n → ℝ) × ℝ → ℝ}
    {ξ η a : Fin n → ℝ} {c d : ℝ} {N : Fin n → ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hξη : ∀ k, ξ k < η k) (hp_deg : ∀ k, p.degreeOf k < N k)
    (hf : ContinuousOn f (boxRect ξ η ×ˢ Icc c d))
    (hroot : HasOrientedUniqueRootOn f (boxRect ξ η) c d)
    (hp : ∀ x ∈ boxRect ξ η, p.eval x ∈ Icc c d ∧ f (x, p.eval x) = 0)
    {β : ∀ k, Fin (N k)} (hβ : ∃ k, p.degreeOf k < (β k : ℕ)) :
    polyCoeffTensor f ξ η a c d N β = 0 := by
  rw [polyCoeffTensor_eq_shiftedCoeffs_of_hasOrientedUniqueRootOn hξη hp_deg hf hroot hp]
  exact shiftedCoeffs_eq_zero_of_degreeOf_lt p a N hβ

/-- Partition-size independence of `polyCoeffTensor`: enlarging `N` to `N'` (`N ≤ N'`) leaves
every component indexed by `β : ∀ k, Fin (N k)` unchanged and fills all newly added entries with
`0`. -/
theorem polyCoeffTensor_indep_of_partition {n : ℕ} {f : (Fin n → ℝ) × ℝ → ℝ}
    {ξ η a : Fin n → ℝ} {c d : ℝ} {N N' : Fin n → ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hξη : ∀ k, ξ k < η k) (hp_deg : ∀ k, p.degreeOf k < N k) (hNN' : ∀ k, N k ≤ N' k)
    (hf : ContinuousOn f (boxRect ξ η ×ˢ Icc c d))
    (hroot : HasOrientedUniqueRootOn f (boxRect ξ η) c d)
    (hp : ∀ x ∈ boxRect ξ η, p.eval x ∈ Icc c d ∧ f (x, p.eval x) = 0) :
    (∀ β : ∀ k, Fin (N k),
      polyCoeffTensor f ξ η a c d N β =
        polyCoeffTensor f ξ η a c d N' (fun k ↦ Fin.castLE (hNN' k) (β k))) ∧
      (∀ β' : ∀ k, Fin (N' k), (∃ k, N k ≤ (β' k : ℕ)) →
        polyCoeffTensor f ξ η a c d N' β' = 0) := by
  have hp_deg' : ∀ k, p.degreeOf k < N' k := fun k ↦ (hp_deg k).trans_le (hNN' k)
  have h1 := polyCoeffTensor_eq_shiftedCoeffs_of_hasOrientedUniqueRootOn
    (a := a) hξη hp_deg hf hroot hp
  have h2 := polyCoeffTensor_eq_shiftedCoeffs_of_hasOrientedUniqueRootOn
    (a := a) hξη hp_deg' hf hroot hp
  refine ⟨fun β ↦ ?_, fun β' ⟨k, hk⟩ ↦ ?_⟩
  · rw [h1, h2, shiftedCoeffs_castLE p a hNN' β]
  · rw [h2]
    exact shiftedCoeffs_eq_zero_of_degreeOf_lt p a N' ⟨k, (hp_deg k).trans_le hk⟩

/-- Local `C^1` polynomial implicit function reconstruction: if `f` is `C^1` at `(a, b)` with
`∂_y f (a, b) ≠ 0`, and a multivariate polynomial `p` satisfies `p.eval a = b` and
`f (x, p.eval x) = 0` near `a` (which in particular yields `f (a, b) = 0`), then there exists a
compact rectangle `boxRect ξ η × [c, d]` containing `(a, b)` in its interior on which
`HasSingleJumpOn f (boxRect ξ η) c d` holds and
`p.eval x = evalGridPoly N (polyCoeffTensor f ξ η a c d N) a x` for every `N` with
`∀ k, p.degreeOf k < N k`. -/
theorem corollary_poly_ift {n : ℕ} {f : (Fin n → ℝ) × ℝ → ℝ} {a : Fin n → ℝ} {b : ℝ}
    {p : MvPolynomial (Fin n) ℝ}
    (hf : ContDiffAt ℝ 1 f (a, b))
    (hderiv : deriv (fun y ↦ f (a, y)) b ≠ 0)
    (hp_eval : p.eval a = b) (hp_zero : ∀ᶠ x in 𝓝 a, f (x, p.eval x) = 0) :
    ∃ ξ η : Fin n → ℝ, ∃ c d : ℝ,
      (∀ k, ξ k < a k ∧ a k < η k) ∧ c < b ∧ b < d ∧
      ContinuousOn f (boxRect ξ η ×ˢ Icc c d) ∧
      HasSingleJumpOn f (boxRect ξ η) c d ∧
      ∀ (N : Fin n → ℕ), (∀ k, p.degreeOf k < N k) →
        ∀ x ∈ boxRect ξ η, p.eval x = evalGridPoly N (polyCoeffTensor f ξ η a c d N) a x := by
  obtain ⟨f', u, hu_nhds, hf'_cont, hf_fderiv⟩ := contDiffAt_one_iff.mp hf
  have hderiv_ab : HasDerivAt (fun y ↦ f (a, y)) (f' (a, b) (0, 1)) b :=
    (hf_fderiv (a, b) (mem_of_mem_nhds hu_nhds)).comp_hasDerivAt b
      ((hasDerivAt_const b a).prodMk (hasDerivAt_id b))
  have hderiv_eq : deriv (fun y ↦ f (a, y)) b = f' (a, b) (0, 1) := hderiv_ab.deriv
  let s : ℝ := if 0 < f' (a, b) (0, 1) then 1 else -1
  have hs_cases : s = 1 ∨ s = -1 := by
    by_cases h : 0 < f' (a, b) (0, 1) <;> simp [s, h]
  have hs_pos : 0 < s * f' (a, b) (0, 1) := by
    have hne : f' (a, b) (0, 1) ≠ 0 := hderiv_eq ▸ hderiv
    by_cases h : 0 < f' (a, b) (0, 1)
    · simp [s, h]
    · have hlt : f' (a, b) (0, 1) < 0 := lt_of_le_of_ne (not_lt.mp h) hne
      simp [s, h]
      linarith
  have hcont_sf' : ContinuousWithinAt (fun z ↦ s * f' z (0, 1)) u (a, b) := by
    refine ContinuousWithinAt.mul continuousWithinAt_const ?_
    exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : Fin n → ℝ), (1 : ℝ))).continuous.comp_continuousOn
      hf'_cont).continuousWithinAt (mem_of_mem_nhds hu_nhds)
  have hpos_nhds : {z | z ∈ u ∧ 0 < s * f' z (0, 1)} ∈ 𝓝 (a, b) := by
    have h1 : {z | 0 < s * f' z (0, 1)} ∈ 𝓝 (a, b) := by
      have hca : ContinuousAt (fun z ↦ s * f' z (0, 1)) (a, b) :=
        hcont_sf'.continuousAt hu_nhds
      exact hca.eventually (Ioi_mem_nhds hs_pos)
    exact Filter.inter_mem hu_nhds h1
  obtain ⟨U₀, hU₀, V₀, hV₀, hUV⟩ := mem_nhds_prod_iff.mp hpos_nhds
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.mem_nhds_iff.mp hV₀
  let δ : ℝ := δ₁ / 2
  have hδ_pos : 0 < δ := half_pos hδ₁_pos
  let c : ℝ := b - δ
  let d : ℝ := b + δ
  have hcb : c < b := by linarith
  have hbd : b < d := by linarith
  have hIcc_V₀ : Icc c d ⊆ V₀ := by
    intro y hy
    apply hδ₁_ball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp only [c, d, δ] at hy
    constructor <;> linarith [hy.1, hy.2, hδ₁_pos]
  have hp_cont : Continuous (fun x ↦ p.eval x) := by
    have heq : (fun x ↦ p.eval x) =
        evalGridPoly (fun k ↦ p.degreeOf k + 1)
          (shiftedCoeffs p a (fun k ↦ p.degreeOf k + 1)) a := by
      ext x
      exact (evalGridPoly_shiftedCoeffs (fun k ↦ Nat.lt_succ_self _) x).symm
    rw [heq]
    exact continuous_evalGridPoly _ _ a
  have hp_Ioo : ∀ᶠ x in 𝓝 a, p.eval x ∈ Ioo c d := by
    have hmem : p.eval a ∈ Ioo c d := hp_eval.symm ▸ ⟨hcb, hbd⟩
    exact hp_cont.continuousAt.eventually (Ioo_mem_nhds hmem.1 hmem.2)
  have hx_nhds : ∀ᶠ x in 𝓝 a, x ∈ U₀ ∧ f (x, p.eval x) = 0 ∧ p.eval x ∈ Ioo c d :=
    (Filter.eventually_mem_set.mpr hU₀).and (hp_zero.and hp_Ioo)
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.mem_nhds_iff.mp hx_nhds
  let r : ℝ := ε / 2
  have hr_pos : 0 < r := half_pos hε_pos
  have hr_lt : r < ε := half_lt_self hε_pos
  let ξ : Fin n → ℝ := fun k ↦ a k - r
  let η : Fin n → ℝ := fun k ↦ a k + r
  have hbox_sub_ball : boxRect ξ η ⊆ Metric.ball a ε := by
    intro x hx
    rw [mem_boxRect] at hx
    rw [Metric.mem_ball]
    refine ((dist_pi_le_iff hr_pos.le).mpr fun k ↦ ?_).trans_lt hr_lt
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [(hx k).1], by linarith [(hx k).2]⟩
  have hcont_f : ContinuousOn f (boxRect ξ η ×ˢ Icc c d) := by
    intro z hz
    have hz_UV : (z.1, z.2) ∈ U₀ ×ˢ V₀ :=
      ⟨(hε_ball (hbox_sub_ball hz.1)).1, hIcc_V₀ hz.2⟩
    have hz_u : z ∈ u := (hUV hz_UV).1
    exact (hf_fderiv z hz_u).continuousAt.continuousWithinAt
  have hjump : HasSingleJumpOn f (boxRect ξ η) c d := by
    refine ⟨lt_trans hcb hbd, fun x hx ↦ ?_⟩
    have hx_prop := hε_ball (hbox_sub_ball hx)
    have hmono : StrictMonoOn (fun t ↦ s * f (x, t)) (Icc c d) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc c d) ?_ ?_
      · refine ContinuousOn.mul continuousOn_const ?_
        exact hcont_f.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht ↦ ⟨hx, ht⟩)
      · intro y hy
        have hy_Icc : y ∈ Icc c d := interior_subset hy
        have hxy_UV : (x, y) ∈ U₀ ×ˢ V₀ := ⟨hx_prop.1, hIcc_V₀ hy_Icc⟩
        have hzu : (x, y) ∈ u := (hUV hxy_UV).1
        have hz_pos : 0 < s * f' (x, y) (0, 1) := (hUV hxy_UV).2
        have hdy : HasDerivAt (fun t ↦ s * f (x, t)) (s * f' (x, y) (0, 1)) y := by
          have hfy : HasDerivAt (fun t ↦ f (x, t)) (f' (x, y) (0, 1)) y :=
            (hf_fderiv (x, y) hzu).comp_hasDerivAt y
              ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
          simpa using hfy.const_mul s
        rw [hdy.deriv]
        exact hz_pos
    refine ⟨p.eval x, hx_prop.2.2, s, hs_cases, ?_, hx_prop.2.1, ?_⟩
    · intro y hy
      have hy_Icc : y ∈ Icc c d := ⟨hy.1, le_trans hy.2.le hx_prop.2.2.2.le⟩
      have hlt := hmono hy_Icc (Ioo_subset_Icc_self hx_prop.2.2) hy.2
      dsimp only at hlt
      rwa [hx_prop.2.1, mul_zero] at hlt
    · intro y hy
      have hy_Icc : y ∈ Icc c d := ⟨le_trans hx_prop.2.2.1.le hy.1.le, hy.2⟩
      have hlt := hmono (Ioo_subset_Icc_self hx_prop.2.2) hy_Icc hy.1
      dsimp only at hlt
      rwa [hx_prop.2.1, mul_zero] at hlt
  refine ⟨ξ, η, c, d, fun k ↦ ⟨by linarith, by linarith⟩, hcb, hbd, hcont_f, hjump, ?_⟩
  intro N hN x hx
  have hξη : ∀ k, ξ k < η k := fun k ↦ by linarith
  refine theorem_polynomial_solution_of_hasSingleJumpOn hξη hN hcont_f hjump
    (fun z hz ↦ ⟨rfl, Ioo_subset_Icc_self (hε_ball (hbox_sub_ball hz)).2.2,
      (hε_ball (hbox_sub_ball hz)).2.1⟩) x hx

end PolynomialSolutions

/-! ### Example 3.1: Cubic/Quartic Surface Factorization and Coefficient Tensors -/

section Example31

/-- Defining quartic-cubic surface `f(x, y, z)` for the two-variable implicit polynomial
example. -/
noncomputable def ex31F (p : (Fin 2 → ℝ) × ℝ) : ℝ :=
  let x := p.1 0
  let y := p.1 1
  let z := p.2
  (1 / 2 : ℝ) * x ^ 4 + (1 / 2 : ℝ) * x ^ 3 * y + (1 / 2 : ℝ) * x ^ 3 +
    2 * x ^ 2 * y + (1 / 2 : ℝ) * x ^ 2 * z + (1 / 2 : ℝ) * x * y ^ 2 -
    (1 / 2 : ℝ) * x * y * z + (3 / 2 : ℝ) * x * y - (1 / 2 : ℝ) * x * z +
    x + (3 / 2 : ℝ) * y ^ 2 - (1 / 2 : ℝ) * y * z + 2 * y - z ^ 2 + 3 * z - 2

/-- First quadratic factor `f₁(x, y, z)` in the surface factorization. -/
noncomputable def ex31F1 (p : (Fin 2 → ℝ) × ℝ) : ℝ :=
  let x := p.1 0
  let y := p.1 1
  let z := p.2
  (5 / 2 : ℝ) * (x - 2) + (5 / 2 : ℝ) * y + z + 2 +
    (1 / 2 : ℝ) * (x - 2) ^ 2 + (1 / 2 : ℝ) * (x - 2) * y

/-- Second quadratic factor `f₂(x, y, z)` in the surface factorization. -/
noncomputable def ex31F2 (p : (Fin 2 → ℝ) × ℝ) : ℝ :=
  let x := p.1 0
  let y := p.1 1
  let z := p.2
  2 * (x - 1) + (y - 1) - z + 4 + (x - 1) ^ 2

/-- First explicit polynomial branch `g₁(x, y)` centered at `(2, 0)`. -/
noncomputable def ex31G1 (x : Fin 2 → ℝ) : ℝ :=
  -2 - (5 / 2 : ℝ) * (x 0 - 2) - (5 / 2 : ℝ) * x 1 -
    (1 / 2 : ℝ) * (x 0 - 2) ^ 2 - (1 / 2 : ℝ) * (x 0 - 2) * x 1

/-- Second explicit polynomial branch `g₂(x, y)` centered at `(1, 1)`. -/
noncomputable def ex31G2 (x : Fin 2 → ℝ) : ℝ :=
  4 + 2 * (x 0 - 1) + (x 1 - 1) + (x 0 - 1) ^ 2

/-- `MvPolynomial` representation of the first branch `ex31G1`. -/
noncomputable def ex31P1 : MvPolynomial (Fin 2) ℝ :=
  -MvPolynomial.C 2 - MvPolynomial.C (5 / 2) * (MvPolynomial.X 0 - MvPolynomial.C 2) -
    MvPolynomial.C (5 / 2) * MvPolynomial.X 1 -
    MvPolynomial.C (1 / 2) * (MvPolynomial.X 0 - MvPolynomial.C 2) ^ 2 -
    MvPolynomial.C (1 / 2) * (MvPolynomial.X 0 - MvPolynomial.C 2) * MvPolynomial.X 1

/-- `MvPolynomial` representation of the second branch `ex31G2`. -/
noncomputable def ex31P2 : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C 4 + MvPolynomial.C 2 * (MvPolynomial.X 0 - MvPolynomial.C 1) +
    (MvPolynomial.X 1 - MvPolynomial.C 1) + (MvPolynomial.X 0 - MvPolynomial.C 1) ^ 2

/-- Relation `ex31F1 (x, z) = z - ex31G1 x`. -/
theorem ex31F1_eq (x : Fin 2 → ℝ) (z : ℝ) : ex31F1 (x, z) = z - ex31G1 x := by
  simp only [ex31F1, ex31G1]
  ring

/-- Relation `ex31F2 (x, z) = ex31G2 x - z`. -/
theorem ex31F2_eq (x : Fin 2 → ℝ) (z : ℝ) : ex31F2 (x, z) = ex31G2 x - z := by
  simp only [ex31F2, ex31G2]
  ring

/-- Exact polynomial factorization `ex31F = ex31F1 * ex31F2`. -/
theorem ex31F_eq_mul (x : Fin 2 → ℝ) (z : ℝ) : ex31F (x, z) = ex31F1 (x, z) * ex31F2 (x, z) := by
  simp only [ex31F, ex31F1, ex31F2]
  ring

/-- Factored root form `ex31F (x, z) = (z - ex31G1 x) * (ex31G2 x - z)`. -/
theorem ex31F_eq_factor (x : Fin 2 → ℝ) (z : ℝ) :
    ex31F (x, z) = (z - ex31G1 x) * (ex31G2 x - z) := by
  rw [ex31F_eq_mul, ex31F1_eq, ex31F2_eq]

@[simp]
theorem eval_ex31P1 (x : Fin 2 → ℝ) : ex31P1.eval x = ex31G1 x := by
  simp only [ex31P1, ex31G1, map_sub, map_neg, map_mul, map_pow, MvPolynomial.eval_C,
    MvPolynomial.eval_X]

@[simp]
theorem eval_ex31P2 (x : Fin 2 → ℝ) : ex31P2.eval x = ex31G2 x := by
  simp only [ex31P2, ex31G2, map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_C,
    MvPolynomial.eval_X]

private theorem degreeOf_ex31P1_lt (k : Fin 2) : ex31P1.degreeOf k < 3 := by
  classical
  have hX0 : ∀ j : Fin 2,
      (MvPolynomial.X 0 - MvPolynomial.C 2 : MvPolynomial (Fin 2) ℝ).degreeOf j ≤
        if j = 0 then 1 else 0 := fun j ↦ by
    refine (MvPolynomial.degreeOf_sub_le j _ _).trans ?_
    rw [MvPolynomial.degreeOf_X, MvPolynomial.degreeOf_C]
    simp
  have hX1 : ∀ j : Fin 2, (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).degreeOf j =
      if j = 1 then 1 else 0 := fun j ↦ MvPolynomial.degreeOf_X j 1
  have hdeg_le : ∀ j : Fin 2, ex31P1.degreeOf j ≤ 2 := by
    intro j
    rw [ex31P1]
    refine (MvPolynomial.degreeOf_sub_le j _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.degreeOf_sub_le j _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.degreeOf_sub_le j _ _).trans (max_le ?_ ?_)
        · refine (MvPolynomial.degreeOf_sub_le j _ _).trans (max_le ?_ ?_)
          · rw [MvPolynomial.degreeOf_neg, MvPolynomial.degreeOf_C]
            omega
          · have h := (MvPolynomial.degreeOf_C_mul_le _ j (5 / 2 : ℝ)).trans (hX0 j)
            fin_cases j <;> simp at h ⊢ <;> omega
        · have h := (MvPolynomial.degreeOf_C_mul_le _ j (5 / 2 : ℝ)).trans (by rw [hX1 j])
          fin_cases j <;> simp at h ⊢ <;> omega
      · have h := (MvPolynomial.degreeOf_C_mul_le _ j (1 / 2 : ℝ)).trans
          ((MvPolynomial.degreeOf_pow_le j _ 2).trans (Nat.mul_le_mul_left 2 (hX0 j)))
        fin_cases j <;> simp at h ⊢ <;> omega
    · have h := (MvPolynomial.degreeOf_mul_le j _ _).trans
        (add_le_add ((MvPolynomial.degreeOf_C_mul_le _ j (1 / 2 : ℝ)).trans (hX0 j))
          (by rw [hX1 j]))
      fin_cases j <;> simp at h ⊢ <;> omega
  exact (hdeg_le k).trans_lt (by omega)

private theorem degreeOf_ex31P2_lt (k : Fin 2) : ex31P2.degreeOf k < 4 := by
  classical
  have hX0 : ∀ j : Fin 2,
      (MvPolynomial.X 0 - MvPolynomial.C 1 : MvPolynomial (Fin 2) ℝ).degreeOf j ≤
        if j = 0 then 1 else 0 := fun j ↦ by
    refine (MvPolynomial.degreeOf_sub_le j _ _).trans ?_
    rw [MvPolynomial.degreeOf_X, MvPolynomial.degreeOf_C]
    simp
  have hX1 : ∀ j : Fin 2,
      (MvPolynomial.X 1 - MvPolynomial.C 1 : MvPolynomial (Fin 2) ℝ).degreeOf j ≤
        if j = 1 then 1 else 0 := fun j ↦ by
    refine (MvPolynomial.degreeOf_sub_le j _ _).trans ?_
    rw [MvPolynomial.degreeOf_X, MvPolynomial.degreeOf_C]
    simp
  have hdeg_le : ∀ j : Fin 2, ex31P2.degreeOf j ≤ 2 := by
    intro j
    rw [ex31P2]
    refine (MvPolynomial.degreeOf_add_le j _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.degreeOf_add_le j _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.degreeOf_add_le j _ _).trans (max_le ?_ ?_)
        · rw [MvPolynomial.degreeOf_C]
          omega
        · have h := (MvPolynomial.degreeOf_C_mul_le _ j (2 : ℝ)).trans (hX0 j)
          fin_cases j <;> simp at h ⊢ <;> omega
      · have h := hX1 j
        fin_cases j <;> simp at h ⊢ <;> omega
    · have h := (MvPolynomial.degreeOf_pow_le j _ 2).trans (Nat.mul_le_mul_left 2 (hX0 j))
      fin_cases j <;> simp at h ⊢ <;> omega
  exact (hdeg_le k).trans_lt (by omega)

/-- First neighborhood lower corner `[3/2, -1/2]`. -/
noncomputable def ex31Xi1 : Fin 2 → ℝ := ![3 / 2, -1 / 2]

/-- First neighborhood upper corner `[5/2, 1/2]`. -/
noncomputable def ex31Eta1 : Fin 2 → ℝ := ![5 / 2, 1 / 2]

/-- First expansion center `(2, 0)`. -/
noncomputable def ex31Center1 : Fin 2 → ℝ := ![2, 0]

/-- First grid partition sizes `(3, 3)`. -/
def ex31N1 : Fin 2 → ℕ := ![3, 3]

/-- Second neighborhood lower corner `[1/2, 1/2]`. -/
noncomputable def ex31Xi2 : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- Second neighborhood upper corner `[3/2, 3/2]`. -/
noncomputable def ex31Eta2 : Fin 2 → ℝ := ![3 / 2, 3 / 2]

/-- Second expansion center `(1, 1)`. -/
noncomputable def ex31Center2 : Fin 2 → ℝ := ![1, 1]

/-- Second grid partition sizes `(4, 4)`. -/
def ex31N2 : Fin 2 → ℕ := ![4, 4]

/-- Exact `3 × 3` coefficient matrix of `ex31G1` centered at `(2, 0)`. -/
noncomputable def ex31Coeff1 (α : ∀ k : Fin 2, Fin (ex31N1 k)) : ℝ :=
  match (α 0).1, (α 1).1 with
  | 0, 0 => -2
  | 0, 1 => -(5 / 2)
  | 1, 0 => -(5 / 2)
  | 1, 1 => -(1 / 2)
  | 2, 0 => -(1 / 2)
  | _, _ => 0

/-- Exact `4 × 4` coefficient matrix of `ex31G2` centered at `(1, 1)`. -/
noncomputable def ex31Coeff2 (α : ∀ k : Fin 2, Fin (ex31N2 k)) : ℝ :=
  match (α 0).1, (α 1).1 with
  | 0, 0 => 4
  | 0, 1 => 1
  | 1, 0 => 2
  | 2, 0 => 1
  | _, _ => 0

/-- Verification of the roots `(2, 0, -2)`, `(1, 1, 4)` and vertical partial derivatives
`∂_z f(2, 0, -2) = 8` and `∂_z f(1, 1, 4) = -6`. -/
theorem ex31_roots_and_derivs :
    ex31F (ex31Center1, -2) = 0 ∧
      deriv (fun z ↦ ex31F (ex31Center1, z)) (-2) = 8 ∧
      ex31F (ex31Center2, 4) = 0 ∧
      deriv (fun z ↦ ex31F (ex31Center2, z)) 4 = -6 := by
  have hd1 : deriv (fun z ↦ ex31F (ex31Center1, z)) (-2) = 8 := by
    have heq : (fun z ↦ ex31F (ex31Center1, z)) =
        (fun z : ℝ ↦ id z - (-2)) * ((fun _ : ℝ ↦ (6 : ℝ)) - id) := by
      ext z
      rw [ex31F_eq_factor]
      dsimp only [Pi.mul_apply, Pi.sub_apply, id_eq]
      norm_num [ex31G1, ex31G2, ex31Center1]
    rw [heq]
    have h := ((hasDerivAt_id (-2)).sub_const (-2 : ℝ)).mul
      ((hasDerivAt_const (-2) (6 : ℝ)).sub (hasDerivAt_id (-2)))
    rw [h.deriv]
    norm_num
  have hd2 : deriv (fun z ↦ ex31F (ex31Center2, z)) 4 = -6 := by
    have heq : (fun z ↦ ex31F (ex31Center2, z)) =
        (fun z : ℝ ↦ id z - (-2)) * ((fun _ : ℝ ↦ (4 : ℝ)) - id) := by
      ext z
      rw [ex31F_eq_factor]
      dsimp only [Pi.mul_apply, Pi.sub_apply, id_eq]
      norm_num [ex31G1, ex31G2, ex31Center2]
    rw [heq]
    have h := ((hasDerivAt_id 4).sub_const (-2 : ℝ)).mul
      ((hasDerivAt_const 4 (4 : ℝ)).sub (hasDerivAt_id 4))
    rw [h.deriv]
    norm_num
  refine ⟨?_, hd1, ?_, hd2⟩
  · rw [ex31F_eq_factor]
    norm_num [ex31G1, ex31Center1]
  · rw [ex31F_eq_factor]
    norm_num [ex31G2, ex31Center2]

private theorem ex31G1_mem_Ioo_on_R1 {x : Fin 2 → ℝ} (hx : x ∈ boxRect ex31Xi1 ex31Eta1) :
    ex31G1 x ∈ Ioo (-5) 1 ∧ 1 < ex31G2 x := by
  rw [mem_boxRect] at hx
  have hx0 := hx 0
  have hx1 := hx 1
  simp only [ex31Xi1, ex31Eta1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    at hx0 hx1
  set u : ℝ := x 0 - 2
  set v : ℝ := x 1
  have hu_abs : |u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hv_abs : |v| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
  have huv : |u * v| ≤ 1 / 4 := by
    rw [abs_mul]
    nlinarith [abs_nonneg u, abs_nonneg v]
  have huv_b : -(1 / 4 : ℝ) ≤ u * v ∧ u * v ≤ 1 / 4 := abs_le.mp huv
  have hg1_eq :
      ex31G1 x = -2 - (5 / 2) * u - (5 / 2) * v - (1 / 2) * u ^ 2 - (1 / 2) * (u * v) := by
    simp [ex31G1, u, v]
    ring
  have hg2_eq : ex31G2 x = (x 0) ^ 2 + x 1 + 2 := by
    simp [ex31G2]
    ring
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · linarith [hg1_eq, abs_le.mp hu_abs, abs_le.mp hv_abs, hu2, huv_b]
  · have h_nonneg : 0 ≤ (1 / 2) * u ^ 2 := by positivity
    linarith [hg1_eq, abs_le.mp hu_abs, abs_le.mp hv_abs, h_nonneg, huv_b]
  · nlinarith [hg2_eq, hx0.1, hx1.1]

private theorem ex31G2_mem_Ioo_on_R2 {x : Fin 2 → ℝ} (hx : x ∈ boxRect ex31Xi2 ex31Eta2) :
    ex31G2 x ∈ Ioo 2 7 ∧ ex31G1 x < 2 := by
  rw [mem_boxRect] at hx
  have hx0 := hx 0
  have hx1 := hx 1
  simp only [ex31Xi2, ex31Eta2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    at hx0 hx1
  have hg2_eq : ex31G2 x = (x 0) ^ 2 + x 1 + 2 := by
    simp [ex31G2]
    ring
  have hg1_sub : 2 - ex31G1 x =
      (1 / 2 : ℝ) * (x 0 + 1 / 2) ^ 2 + 7 / 8 + (1 / 2 : ℝ) * (x 0 + 3) * x 1 := by
    simp [ex31G1]
    ring
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> nlinarith [hg2_eq, hg1_sub, hx0.1, hx0.2, hx1.1, hx1.2]

private theorem continuousOn_ex31F (R : Set (Fin 2 → ℝ)) (c d : ℝ) :
    ContinuousOn ex31F (R ×ˢ Icc c d) := by
  refine Continuous.continuousOn ?_
  have heq : ex31F = fun p : (Fin 2 → ℝ) × ℝ ↦ (p.2 - ex31G1 p.1) * (ex31G2 p.1 - p.2) := by
    ext ⟨x, z⟩
    exact ex31F_eq_factor x z
  rw [heq]
  unfold ex31G1 ex31G2
  fun_prop

/-- First neighborhood single-jump and orientation verification on
`[1.5, 2.5] × [-0.5, 0.5] × [-5, 1]`. -/
theorem ex31_first_hasSingleJumpOn :
    HasSingleJumpOn ex31F (boxRect ex31Xi1 ex31Eta1) (-5) 1 ∧
      jumpOrientation ex31F ex31Xi1 ex31Eta1 (-5) 1 = 1 := by
  have hcross : ∀ x ∈ boxRect ex31Xi1 ex31Eta1,
      ex31G1 x ∈ Ioo (-5) 1 ∧ IsOrientedCrossAt ex31F (-5) 1 x 1 (ex31G1 x) := by
    intro x hx
    obtain ⟨hg1_mem, hg2_gt⟩ := ex31G1_mem_Ioo_on_R1 hx
    refine ⟨hg1_mem, Or.inl rfl, fun y hy ↦ ?_, ?_, fun y hy ↦ ?_⟩
    · rw [ex31F_eq_factor]
      have hy2 : 0 < ex31G2 x - y := by linarith [hy.2, hg1_mem.2, hg2_gt]
      nlinarith [hy.2]
    · rw [ex31F_eq_factor]
      ring
    · rw [ex31F_eq_factor]
      have hy2 : 0 < ex31G2 x - y := by linarith [hy.2, hg2_gt]
      nlinarith [hy.1]
  have hjump : HasSingleJumpOn ex31F (boxRect ex31Xi1 ex31Eta1) (-5) 1 :=
    ⟨by norm_num, fun x hx ↦ ⟨ex31G1 x, (hcross x hx).1, 1, (hcross x hx).2⟩⟩
  have hξ : ex31Xi1 ∈ boxRect ex31Xi1 ex31Eta1 := left_mem_boxRect fun k ↦ by
    fin_cases k <;> simp [ex31Xi1, ex31Eta1] <;> norm_num
  have horient : jumpOrientation ex31F ex31Xi1 ex31Eta1 (-5) 1 = 1 := by
    rw [jumpOrientation_def]
    exact pointwiseJumpSign_eq_of_isOrientedCrossAt (by norm_num)
      (Ioo_subset_Icc_self (hcross ex31Xi1 hξ).1) (hcross ex31Xi1 hξ).2
  exact ⟨hjump, horient⟩

/-- Second neighborhood single-jump and orientation verification on
`[0.5, 1.5] × [0.5, 1.5] × [2, 7]`. -/
theorem ex31_second_hasSingleJumpOn :
    HasSingleJumpOn ex31F (boxRect ex31Xi2 ex31Eta2) 2 7 ∧
      jumpOrientation ex31F ex31Xi2 ex31Eta2 2 7 = -1 := by
  have hcross : ∀ x ∈ boxRect ex31Xi2 ex31Eta2,
      ex31G2 x ∈ Ioo 2 7 ∧ IsOrientedCrossAt ex31F 2 7 x (-1) (ex31G2 x) := by
    intro x hx
    obtain ⟨hg2_mem, hg1_lt⟩ := ex31G2_mem_Ioo_on_R2 hx
    refine ⟨hg2_mem, Or.inr rfl, fun y hy ↦ ?_, ?_, fun y hy ↦ ?_⟩
    · rw [ex31F_eq_factor]
      have hy1 : 0 < y - ex31G1 x := by linarith [hy.1, hg1_lt]
      nlinarith [hy.2]
    · rw [ex31F_eq_factor]
      ring
    · rw [ex31F_eq_factor]
      have hy1 : 0 < y - ex31G1 x := by linarith [hy.1, hg2_mem.1, hg1_lt]
      nlinarith [hy.1]
  have hjump : HasSingleJumpOn ex31F (boxRect ex31Xi2 ex31Eta2) 2 7 :=
    ⟨by norm_num, fun x hx ↦ ⟨ex31G2 x, (hcross x hx).1, -1, (hcross x hx).2⟩⟩
  have hξ : ex31Xi2 ∈ boxRect ex31Xi2 ex31Eta2 := left_mem_boxRect fun k ↦ by
    fin_cases k <;> simp [ex31Xi2, ex31Eta2] <;> norm_num
  have horient : jumpOrientation ex31F ex31Xi2 ex31Eta2 2 7 = -1 := by
    rw [jumpOrientation_def]
    exact pointwiseJumpSign_eq_of_isOrientedCrossAt (by norm_num)
      (Ioo_subset_Icc_self (hcross ex31Xi2 hξ).1) (hcross ex31Xi2 hξ).2
  exact ⟨hjump, horient⟩

private theorem evalGridPoly_ex31Coeff1 (x : Fin 2 → ℝ) :
    evalGridPoly ex31N1 ex31Coeff1 ex31Center1 x = ex31G1 x := by
  have hN1_0 : ex31N1 0 = 3 := rfl
  have hN1_1 : ex31N1 1 = 3 := rfl
  let e : (∀ k : Fin 2, Fin (ex31N1 k)) ≃ Fin 3 × Fin 3 :=
    { toFun := fun α ↦
        (⟨(α 0).1, hN1_0 ▸ (α 0).isLt⟩, ⟨(α 1).1, hN1_1 ▸ (α 1).isLt⟩)
      invFun := fun p k ↦ match k with
        | 0 => ⟨p.1.1, hN1_0.symm ▸ p.1.isLt⟩
        | 1 => ⟨p.2.1, hN1_1.symm ▸ p.2.isLt⟩
      left_inv := fun α ↦ by
        ext k
        fin_cases k <;> rfl
      right_inv := fun p ↦ Prod.ext (Fin.ext rfl) (Fin.ext rfl) }
  rw [evalGridPoly_def]
  rw [← Fintype.sum_equiv e.symm
    (fun p : Fin 3 × Fin 3 ↦
      ex31Coeff1 (e.symm p) * ∏ k : Fin 2, (x k - ex31Center1 k) ^ ((e.symm p k : ℕ)))
    (fun α : (∀ k : Fin 2, Fin (ex31N1 k)) ↦
      ex31Coeff1 α * ∏ k : Fin 2, (x k - ex31Center1 k) ^ (α k : ℕ))
    (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, Fin.prod_univ_two]
  simp [e, ex31Coeff1, ex31Center1, ex31G1]
  ring

private theorem evalGridPoly_ex31Coeff2 (x : Fin 2 → ℝ) :
    evalGridPoly ex31N2 ex31Coeff2 ex31Center2 x = ex31G2 x := by
  have hN2_0 : ex31N2 0 = 4 := rfl
  have hN2_1 : ex31N2 1 = 4 := rfl
  let e : (∀ k : Fin 2, Fin (ex31N2 k)) ≃ Fin 4 × Fin 4 :=
    { toFun := fun α ↦
        (⟨(α 0).1, hN2_0 ▸ (α 0).isLt⟩, ⟨(α 1).1, hN2_1 ▸ (α 1).isLt⟩)
      invFun := fun p k ↦ match k with
        | 0 => ⟨p.1.1, hN2_0.symm ▸ p.1.isLt⟩
        | 1 => ⟨p.2.1, hN2_1.symm ▸ p.2.isLt⟩
      left_inv := fun α ↦ by
        ext k
        fin_cases k <;> rfl
      right_inv := fun p ↦ Prod.ext (Fin.ext rfl) (Fin.ext rfl) }
  rw [evalGridPoly_def]
  rw [← Fintype.sum_equiv e.symm
    (fun p : Fin 4 × Fin 4 ↦
      ex31Coeff2 (e.symm p) * ∏ k : Fin 2, (x k - ex31Center2 k) ^ ((e.symm p k : ℕ)))
    (fun α : (∀ k : Fin 2, Fin (ex31N2 k)) ↦
      ex31Coeff2 α * ∏ k : Fin 2, (x k - ex31Center2 k) ^ (α k : ℕ))
    (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four, Fin.prod_univ_two]
  simp [e, ex31Coeff2, ex31Center2, ex31G2]
  ring

/-- Exact verification of the `3 × 3` polynomial coefficient tensor for the first branch
`ex31G1` centered at `(2, 0)`. -/
theorem ex31_first_polyCoeffTensor :
    polyCoeffTensor ex31F ex31Xi1 ex31Eta1 ex31Center1 (-5) 1 ex31N1 = ex31Coeff1 := by
  have hξη : ∀ k, ex31Xi1 k < ex31Eta1 k := fun k ↦ by
    fin_cases k <;> simp [ex31Xi1, ex31Eta1] <;> norm_num
  have hN : ∀ k, 0 < ex31N1 k := fun k ↦ by fin_cases k <;> simp [ex31N1]
  have hdeg : ∀ k, ex31P1.degreeOf k < ex31N1 k := fun k ↦ by
    fin_cases k <;> simpa [ex31N1] using degreeOf_ex31P1_lt _
  have heq_on : ∀ x ∈ boxRect ex31Xi1 ex31Eta1,
      evalGridPoly ex31N1 (polyCoeffTensor ex31F ex31Xi1 ex31Eta1 ex31Center1 (-5) 1 ex31N1)
        ex31Center1 x = evalGridPoly ex31N1 ex31Coeff1 ex31Center1 x := by
    intro x hx
    rw [evalGridPoly_ex31Coeff1]
    refine (theorem_polynomial_solution_of_hasSingleJumpOn hξη hdeg
      (continuousOn_ex31F _ (-5) 1) ex31_first_hasSingleJumpOn.1
      (fun z hz ↦ ⟨eval_ex31P1 z, Ioo_subset_Icc_self (ex31G1_mem_Ioo_on_R1 hz).1, by
        rw [ex31F_eq_factor]
        ring⟩) x hx).symm
  exact eq_of_eqOn_boxRect_evalGridPoly hξη hN heq_on

/-- Exact verification of the `4 × 4` polynomial coefficient tensor for the second branch
`ex31G2` centered at `(1, 1)`. -/
theorem ex31_second_polyCoeffTensor :
    polyCoeffTensor ex31F ex31Xi2 ex31Eta2 ex31Center2 2 7 ex31N2 = ex31Coeff2 := by
  have hξη : ∀ k, ex31Xi2 k < ex31Eta2 k := fun k ↦ by
    fin_cases k <;> simp [ex31Xi2, ex31Eta2] <;> norm_num
  have hN : ∀ k, 0 < ex31N2 k := fun k ↦ by fin_cases k <;> simp [ex31N2]
  have hdeg : ∀ k, ex31P2.degreeOf k < ex31N2 k := fun k ↦ by
    fin_cases k <;> simpa [ex31N2] using degreeOf_ex31P2_lt _
  have heq_on : ∀ x ∈ boxRect ex31Xi2 ex31Eta2,
      evalGridPoly ex31N2 (polyCoeffTensor ex31F ex31Xi2 ex31Eta2 ex31Center2 2 7 ex31N2)
        ex31Center2 x = evalGridPoly ex31N2 ex31Coeff2 ex31Center2 x := by
    intro x hx
    rw [evalGridPoly_ex31Coeff2]
    refine (theorem_polynomial_solution_of_hasSingleJumpOn hξη hdeg
      (continuousOn_ex31F _ 2 7) ex31_second_hasSingleJumpOn.1
      (fun z hz ↦ ⟨eval_ex31P2 z, Ioo_subset_Icc_self (ex31G2_mem_Ioo_on_R2 hz).1, by
        rw [ex31F_eq_factor]
        ring⟩) x hx).symm
  exact eq_of_eqOn_boxRect_evalGridPoly hξη hN heq_on

end Example31

end Papers.arxiv_2207_04605
