module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armine Bagyan, Donald Richards,
   "Hoffmann-J{\o}rgensen Inequalities for Random Walks on the Cone of Positive Definite
   Matrices", arXiv:2206.10138, https://arxiv.org/abs/2206.10138. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10138.WishartBounds
public import PaperLib.Analysis.SpecialFunctions.LaguerreSelberg
public import PaperLib.Probability.RandomMatrix.SymmetricEigenvalueMeasure

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Wishart.Congruence

/-!
# Wishart MGF Convergence, Selberg Evaluation, Proposition 4.2, and Proposition 4.4(ii)–(iii)

This module completes the formalization of Subsection 4.2 (`\label{subsec_bounds_for_Un}`, lines
555–772) of Bagyan and Richards (`arXiv:2206.10138`):

* **Wishart step-distance MGF `ξ_1(v)` and convergence interval** (`\label{xi1}`, lines
  644–691): `wishartDistMGF`, Weyl-symmetrized representation
  via `ProbabilityTheory.lintegral_nonsingularWishartMeasure_one_eigenvalues`, the Vandermonde
  permutation bound `\label{Vandermonde_bound}`, and integrability on `[0, a - (m - 1) / 2)`.
* **Selberg integral evaluation and convergence locus** (`\label{selberg1}`, lines 693–708):
  evaluation of `selbergFactorI m a θ` via `Real.integral_laguerreSelberg_scaled` on
  `selbergValidTheta m a θ` (`0 < θ < 1` and `(2a - m - 1)(1 - θ) + 1 > 0`), plus an explicit
  divergence counterexample (`m = 2`, `a = 3 / 4`, `θ = 1 / 4`) showing why `selbergValidTheta` is
  strictly necessary when `(m - 1) / 2 < a < m / 2`.
* **Cauchy–Schwarz MGF bound and Proposition 4.2** (`\label{m_1c_mIk_bound}`, lines 584–591,
  693–725), together with **Remark 4.3(i)–(ii)**
  (lines 729–739): exponential Chernoff tail decay and the sharper geometric-sum MGF bound.
* **Proposition 4.4(ii) and Proposition 4.4(iii)** (`\label{prop_convexity}`, lines 743–767):
  strict log-convexity of `selbergFactorI m a θ` on `selbergValidTheta m a` (`0 < m`, via its
  integral representation) and joint strict convexity of `(v, θ) ↦ -v * t + c * G(v, θ)` (`c > 0`,
  `0 < m`), covering both Eq. `\label{Un_surviv_func_bound}` (`c = (n + 1) / 2`) and the literal
  Proposition 4.4(iii) statement (`c = m / 2`).

## Source correspondence

* `main.tex`, Section 4.2, lines 555–772.

## Formalization notes

* On lines 703–708, Proposition 4.2 (line 589), and Proposition 4.4(ii)
  (line 747), the Selberg integral `I_m(θ)` converges if and only if `(2a - m - 1)(1 - θ) + 1 > 0`.
  When `a ≥ m / 2`, this holds for all `θ ∈ (0, 1)`; when `(m - 1) / 2 < a < m / 2`, it restricts
  `θ` to `selbergValidTheta m a` (`erratum_selberg1_divergence_counterexample` exhibits
  divergence at `m = 2`, `a = 3 / 4`, `θ = 1 / 4`).
* On lines 741 and 749, Proposition 4.4(iii) prints `1/2 m G(v, θ)` in place of `1/2 n G(v, θ)`
  from Eq. `\label{Un_surviv_func_bound}` (line 589); `strictConvex_objective_fn` proves strict
  convexity for every `c > 0` (`m ≥ 1`), covering both `c = (n + 1) / 2` and `c = m / 2`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Papers.arxiv_2206_10138

/-! ### Wishart Orthogonal Invariance, MGF `ξ_1(v)`, and Convergence Region -/

private lemma wishartNormConst_eq_sym (m : ℕ) (a : ℝ) :
    wishartNormConst m a =
      ProbabilityTheory.symmetricEigenvalueNormConst m /
        ((Nat.factorial m : ℝ) *
          ((2 : ℝ) ^ ((m : ℝ) * (2 * a / 2)) * TauCeti.multivariateGamma m (2 * a / 2))) := by
  rw [wishartNormConst_def, ProbabilityTheory.symmetricEigenvalueNormConst_def,
    show 2 * a / 2 = a by ring]
  ring

private lemma wishartNormConst_pos (m : ℕ) {a : ℝ} (ha : ((m : ℝ) - 1) / 2 < a) :
    0 < wishartNormConst m a := by
  rw [wishartNormConst_def]
  have hden : 0 < 2 ^ ((m : ℝ) * a) * (Nat.factorial m : ℝ) *
      TauCeti.multivariateGamma m a * TauCeti.multivariateGamma m ((m : ℝ) / 2) :=
    mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _)
      (Nat.cast_pos.mpr (Nat.factorial_pos m))) (TauCeti.multivariateGamma_pos ha))
      (TauCeti.multivariateGamma_pos (by linarith))
  exact div_pos (Real.rpow_pos_of_pos Real.pi_pos _) hden

/-- Standard Wishart random matrices `Y ~ W_m(a, I_m)` are automatically orthogonally
invariant. -/
theorem isOrthogonallyInvariant_of_isWishartStd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {Y : Ω → TauCeti.PosDefMatrix m} {a : ℝ}
    (hY_meas : Measurable Y) (hW : IsWishartStd P Y a) :
    IsOrthogonallyInvariant P Y := by
  intro k
  have hk_det : (k : Matrix (Fin m) (Fin m) ℝ).det ≠ 0 := by
    have hmul : ((k : Matrix (Fin m) (Fin m) ℝ) * (k : Matrix (Fin m) (Fin m) ℝ)ᵀ).det = 1 := by
      rw [(Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp k.2, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_transpose] at hmul
    exact fun h0 ↦ by simp [h0] at hmul
  have hlaw_self : HasLaw (fun ω ↦ (Y ω).1)
      (TauCeti.Probability.nonsingularWishartMeasure (2 * a) (1 : Matrix (Fin m) (Fin m) ℝ)) P :=
    (isWishartStd_iff P Y a).mp hW
  let L := Matrix.symmetricCongruenceLinearMap (k : Matrix (Fin m) (Fin m) ℝ)
  have hL_meas : Measurable L := (LinearMap.continuous_of_finiteDimensional L).measurable
  have hconj_eq : (fun ω ↦ (orthConj k (Y ω)).1) = L ∘ (fun ω ↦ (Y ω).1) := by
    funext ω; apply Subtype.ext
    rw [Function.comp_apply, Matrix.coe_symmetricCongruenceLinearMap_apply]
    exact coe_orthConj k (Y ω)
  open TauCeti.Probability in
  have hmap_cong :
      (nonsingularWishartMeasure (2 * a) (1 : Matrix (Fin m) (Fin m) ℝ)).map L =
        nonsingularWishartMeasure (2 * a) (1 : Matrix (Fin m) (Fin m) ℝ) := by
    rw [map_symmetricCongruenceLinearMap_nonsingularWishartMeasure_of_det_ne_zero
      (2 * a) 1 hk_det, Matrix.mul_one, (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp k.2]
  have hY1_meas : Measurable (fun ω ↦ (Y ω).1) := measurable_subtype_coe.comp hY_meas
  have hZ_meas : Measurable (fun ω ↦ orthConj k (Y ω)) := (measurable_orthConj k).comp hY_meas
  have hZ1_meas : Measurable (fun ω ↦ (orthConj k (Y ω)).1) := measurable_subtype_coe.comp hZ_meas
  have hmap_sub : P.map (fun ω ↦ (orthConj k (Y ω)).1) = P.map (fun ω ↦ (Y ω).1) := by
    rw [hconj_eq, ← Measure.map_map hL_meas hY1_meas, hlaw_self.map_eq, hmap_cong]
  have hmap_val : (P.map Y).map posDefVal = (P.map (fun ω ↦ orthConj k (Y ω))).map posDefVal := by
    rw [Measure.map_map measurable_posDefVal hY_meas,
      Measure.map_map measurable_posDefVal hZ_meas]
    change P.map (Subtype.val ∘ fun ω ↦ (Y ω).1) =
      P.map (Subtype.val ∘ fun ω ↦ (orthConj k (Y ω)).1)
    rw [← Measure.map_map measurable_subtype_coe hY1_meas,
      ← Measure.map_map measurable_subtype_coe hZ1_meas, hmap_sub]
  exact ⟨hY_meas.aemeasurable, hZ_meas.aemeasurable, posDefMatrix_measure_ext hmap_val⟩

/-- Any two standard Wishart random matrices `X, Y ~ W_m(a, I_m)` have the same distribution
on `TauCeti.PosDefMatrix m`. -/
theorem identDistrib_of_isWishartStd {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {m : ℕ}
    {X : Ω₁ → TauCeti.PosDefMatrix m} {Y : Ω₂ → TauCeti.PosDefMatrix m} {a : ℝ}
    (hX : Measurable X) (hY : Measurable Y)
    (hWX : IsWishartStd P₁ X a) (hWY : IsWishartStd P₂ Y a) :
    IdentDistrib X Y P₁ P₂ := by
  have hX1 : Measurable (fun ω ↦ (X ω).1) := measurable_subtype_coe.comp hX
  have hY1 : Measurable (fun ω ↦ (Y ω).1) := measurable_subtype_coe.comp hY
  have hmap_sub : P₁.map (fun ω ↦ (X ω).1) = P₂.map (fun ω ↦ (Y ω).1) := by
    rw [((isWishartStd_iff P₁ X a).mp hWX).map_eq, ((isWishartStd_iff P₂ Y a).mp hWY).map_eq]
  have hmap_val : (P₁.map X).map posDefVal = (P₂.map Y).map posDefVal := by
    rw [Measure.map_map measurable_posDefVal hX, Measure.map_map measurable_posDefVal hY]
    change P₁.map (Subtype.val ∘ fun ω ↦ (X ω).1) = P₂.map (Subtype.val ∘ fun ω ↦ (Y ω).1)
    rw [← Measure.map_map measurable_subtype_coe hX1,
      ← Measure.map_map measurable_subtype_coe hY1, hmap_sub]
  exact ⟨hX.aemeasurable, hY.aemeasurable, posDefMatrix_measure_ext hmap_val⟩

private noncomputable def eigIndexEquiv (m : ℕ) : Fin m ≃ Fin m :=
  (Fin.castOrderIso (Fintype.card_fin m).symm).toEquiv.trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m))))

/-- Riemannian distance `d_R(I_m, A)` expressed in terms of the ordered eigenvalues
`orderedSymmetricEigenvalues m A.1`. -/
theorem riemannianDist_posDefOne_eq_orderedEigenvalues {m : ℕ} (A : TauCeti.PosDefMatrix m) :
    riemannianDist (posDefOne m) A =
      √(∑ i : Fin m, Real.log (orderedSymmetricEigenvalues m A.1 i) ^ 2) := by
  rw [riemannianDist_posDefOne_left]
  congr 1
  have heig : ∀ i : Fin m,
      orderedSymmetricEigenvalues m A.1 i = A.2.1.eigenvalues (eigIndexEquiv m i) := fun i ↦ by
    rw [orderedSymmetricEigenvalues_apply]
    exact (A.2.1.eigenvalues_apply_equivOfCardEq (i.cast (Fintype.card_fin m).symm)).symm
  have hrhs : ∑ i : Fin m, Real.log (orderedSymmetricEigenvalues m A.1 i) ^ 2 =
      ∑ j : Fin m, Real.log (A.2.1.eigenvalues j) ^ 2 := by
    rw [Finset.sum_congr rfl fun i _ ↦ by rw [heig i]]
    exact Equiv.sum_comp (eigIndexEquiv m) fun j ↦ Real.log (A.2.1.eigenvalues j) ^ 2
  exact hrhs.symm

/-- Moment-generating function `ξ_1(v) = E[exp(v d_R(I_m, X))]` of `d_R(I_m, X)` for
`X ~ W_m(a, I_m)` (Eq. `\label{xi1}`, line 652). -/
def wishartDistMGF (m : ℕ) (a v : ℝ) : ℝ :=
  ∫ A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ),
    Real.exp (v * √(∑ i : Fin m, Real.log (orderedSymmetricEigenvalues m A i) ^ 2))
    ∂(TauCeti.Probability.nonsingularWishartMeasure (2 * a) (1 : Matrix (Fin m) (Fin m) ℝ))

theorem wishartDistMGF_def (m : ℕ) (a v : ℝ) :
    wishartDistMGF m a v =
      ∫ A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ),
        Real.exp (v * √(∑ i : Fin m, Real.log (orderedSymmetricEigenvalues m A i) ^ 2))
        ∂(TauCeti.Probability.nonsingularWishartMeasure (2 * a)
          (1 : Matrix (Fin m) (Fin m) ℝ)) := by
  unfold wishartDistMGF
  rfl

private lemma measurable_eigLogDistExp (m : ℕ) (v : ℝ) :
    Measurable fun x : Fin m → ℝ ↦
      Real.exp (v * √(∑ i : Fin m, Real.log (x i) ^ 2)) :=
  Real.measurable_exp.comp (measurable_const.mul (Real.continuous_sqrt.measurable.comp
    (Finset.measurable_sum _ fun i _ ↦
      (Real.measurable_log.comp (measurable_pi_apply i)).pow_const 2)))

/-- For any random matrix `X ~ W_m(a, I_m)`, the MGF `E[exp(v d_R(I_m, X))]` equals
`wishartDistMGF m a v`. -/
theorem wishartDistMGF_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {X : Ω → TauCeti.PosDefMatrix m} {a : ℝ}
    (hX : Measurable X) (hW : IsWishartStd P X a) (v : ℝ) :
    ∫ ω, Real.exp (v * riemannianDist (posDefOne m) (X ω)) ∂P = wishartDistMGF m a v := by
  let f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) → ℝ := fun A ↦
    Real.exp (v * √(∑ i : Fin m, Real.log (orderedSymmetricEigenvalues m A i) ^ 2))
  have heq : (fun ω ↦ Real.exp (v * riemannianDist (posDefOne m) (X ω))) =
      fun ω ↦ f (X ω).1 := by
    funext ω; simp only [f, riemannianDist_posDefOne_eq_orderedEigenvalues]
  have hf_meas : Measurable f :=
    (measurable_eigLogDistExp m v).comp (measurable_orderedSymmetricEigenvalues m)
  rw [heq]
  calc ∫ ω, f (X ω).1 ∂P
      = ∫ A, f A ∂(P.map fun ω ↦ (X ω).1) :=
        (integral_map (measurable_subtype_coe.comp hX).aemeasurable
          hf_meas.aestronglyMeasurable).symm
    _ = wishartDistMGF m a v := by
        rw [((isWishartStd_iff P X a).mp hW).map_eq, ← wishartDistMGF_def]

/-- **Vandermonde permutation bound** (Eq. `\label{Vandermonde_bound}`, line 681): for any
nonnegative `x : Fin m → ℝ`,
`∏_{i < j} |x_i - x_j| ≤ ∑_{τ ∈ S_m} ∏_j x_{τ(j)}^j`. -/
theorem vandermonde_prod_abs_sub_le {m : ℕ} {x : Fin m → ℝ} (hx : ∀ i : Fin m, 0 ≤ x i) :
    (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j|) ≤
      ∑ τ : Equiv.Perm (Fin m), ∏ j : Fin m, x (τ j) ^ j.val := by
  have habs_eq :
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j|) = |(Matrix.vandermonde x).det| := by
    rw [Matrix.det_vandermonde, Finset.abs_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [Finset.abs_prod]; exact Finset.prod_congr rfl fun j _ ↦ abs_sub_comm (x i) (x j)
  rw [habs_eq, Matrix.det_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ ↦ ?_)
  simp only [Units.smul_def, zsmul_eq_mul, abs_mul, Matrix.vandermonde_apply]
  have hsgn : |(Equiv.Perm.sign τ : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  rw [hsgn, one_mul, abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hx (τ j)) _)]

private lemma integrableOn_rpow_mul_exp_sub_absLog {α c r : ℝ}
    (hc : 0 < c) (_hr : 0 ≤ r) (hα : -1 < α - r) :
    IntegrableOn (fun l : ℝ ↦ l ^ α * Real.exp (r * |Real.log l| - c * l))
      (Set.Ioi (0 : ℝ)) volume := by
  have hcont : ContinuousOn (fun l : ℝ ↦ l ^ α * Real.exp (r * |Real.log l| - c * l))
      (Set.Ioi (0 : ℝ)) :=
    (ContinuousOn.rpow continuousOn_id continuousOn_const fun _ hl ↦
      Or.inl (Set.mem_Ioi.mp hl).ne').mul (Real.continuous_exp.comp_continuousOn
      ((ContinuousOn.mul continuousOn_const (continuous_abs.comp_continuousOn
        (Real.continuousOn_log.mono fun _ hl ↦ (Set.mem_Ioi.mp hl).ne'))).sub
        (ContinuousOn.mul continuousOn_const continuousOn_id)))
  rw [(Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
  refine IntegrableOn.union ?_ ?_
  · have hint_gamma0 : IntegrableOn (fun l : ℝ ↦
        Real.exp 1 * (Real.exp (-l) * l ^ ((α - r + 1) - 1))) (Set.Ioc 0 1) volume :=
      ((Real.GammaIntegral_convergent (by linarith)).mono_set
        Set.Ioc_subset_Ioi_self).const_mul _
    have hint_rpow : IntegrableOn (fun l : ℝ ↦ l ^ (α - r)) (Set.Ioc 0 1) volume := by
      refine hint_gamma0.mono'
        ((ContinuousOn.rpow continuousOn_id continuousOn_const fun _ hl ↦
          Or.inl (Set.mem_Ioc.mp hl).1.ne').aestronglyMeasurable measurableSet_Ioc) ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun l hl ↦ ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hl.1.le _), add_sub_cancel_right]
      have hexp1 : 1 ≤ Real.exp 1 * Real.exp (-l) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [hl.2])
      nlinarith [Real.rpow_nonneg hl.1.le (α - r)]
    refine hint_rpow.mono'
      ((hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun l hl ↦ ?_
    rw [Real.norm_of_nonneg (mul_pos (Real.rpow_pos_of_pos hl.1 _) (Real.exp_pos _)).le,
      Real.rpow_def_of_pos hl.1, Real.rpow_def_of_pos hl.1,
      abs_of_nonpos (Real.log_nonpos hl.1.le hl.2), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [hl.1, hc])
  · set N : ℕ := Nat.ceil (α + r) + 1
    have hN_ge : α + r ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (Nat.le_succ _))
    set C : ℝ := (Nat.factorial (N + 2) : ℝ) / c ^ (N + 2)
    have hint_rpow : IntegrableOn (fun l : ℝ ↦ C * l ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul C
    refine hint_rpow.mono'
      ((hcont.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun l hl ↦ ?_
    have hl0 : 0 < l := zero_lt_one.trans hl
    rw [Real.norm_of_nonneg (mul_pos (Real.rpow_pos_of_pos hl0 _) (Real.exp_pos _)).le]
    have hinv_exp : Real.exp (-c * l) ≤ C * (l ^ (N + 2))⁻¹ := by
      have hexp_b := Real.pow_div_factorial_le_exp (c * l) (mul_nonneg hc.le hl0.le) (N + 2)
      have hpos_fac : (0 : ℝ) < (Nat.factorial (N + 2) : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      rw [show -c * l = -(c * l) by ring, Real.exp_neg]
      have h1 := inv_anti₀ (div_pos (pow_pos (mul_pos hc hl0) _) hpos_fac) hexp_b
      refine h1.trans_eq ?_
      simp only [C, mul_pow]
      field_simp [hpos_fac.ne', (pow_pos hc (N + 2)).ne', (pow_pos hl0 (N + 2)).ne']
    have heq_l : l ^ α * Real.exp (r * |Real.log l| - c * l) = l ^ (α + r) * Real.exp (-c * l) := by
      rw [Real.rpow_def_of_pos hl0, Real.rpow_def_of_pos hl0,
        abs_of_nonneg (Real.log_nonneg hl.le), ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have hrhs : l ^ (N : ℝ) * (C * (l ^ (N + 2))⁻¹) = C * l ^ (-2 : ℝ) := by
      rw [Real.rpow_natCast, Real.rpow_neg hl0.le, Real.rpow_two, pow_add, pow_two]
      field_simp [hl0.ne']; ring
    rw [heq_l, ← hrhs]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hl.le hN_ge) hinv_exp
      (Real.exp_nonneg _) (Real.rpow_nonneg hl0.le _)

private lemma lintegral_wishartDistMGF_lt_top (m : ℕ) {a v : ℝ}
    (ha : ((m : ℝ) - 1) / 2 < a) (hv0 : 0 ≤ v) (hv_hi : v < a - ((m : ℝ) - 1) / 2) :
    ∫⁻ A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ),
      ENNReal.ofReal
        (Real.exp (v * √(∑ i : Fin m, Real.log (orderedSymmetricEigenvalues m A i) ^ 2)))
      ∂(TauCeti.Probability.nonsingularWishartMeasure (2 * a) (1 : Matrix (Fin m) (Fin m) ℝ)) <
      ⊤ := by
  let P_dom : Set (Fin m → ℝ) := Set.univ.pi fun _ : Fin m ↦ Set.Ioi (0 : ℝ)
  let φ : (Fin m → ℝ) → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (Real.exp (v * √(∑ i : Fin m, Real.log (x i) ^ 2)))
  have hφ_meas : Measurable φ := ENNReal.measurable_ofReal.comp (measurable_eigLogDistExp m v)
  have hφ_symm : ∀ (σ : Equiv.Perm (Fin m)) (x : Fin m → ℝ), φ (x ∘ σ) = φ x := fun σ x ↦ by
    simp only [φ, Function.comp_apply, Equiv.sum_comp σ fun i ↦ Real.log (x i) ^ 2]
  have hweyl := ProbabilityTheory.lintegral_nonsingularWishartMeasure_one_eigenvalues m
    (n := 2 * a) (by linarith) hφ_meas hφ_symm
  have hexp_eq : ((2 * a - (m : ℝ) - 1) / 2) = a - ((m : ℝ) + 1) / 2 := by ring
  have hpi : (volume : Measure (Fin m → ℝ)).restrict P_dom =
      Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)) := by
    change (Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)).restrict P_dom = _
    exact Measure.restrict_pi_pi (μ := fun _ : Fin m ↦ (volume : Measure ℝ)) fun _ ↦ Set.Ioi 0
  have h1d : ∀ j : Fin m, ∫⁻ t in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (a - ((m : ℝ) + 1) / 2 + (j.val : ℝ)) *
        Real.exp (v * |Real.log t| - (1 / 2 : ℝ) * t)) < ⊤ := fun j ↦ by
    have hα : -1 < a - ((m : ℝ) + 1) / 2 + (j.val : ℝ) - v := by
      linarith [Nat.cast_nonneg (α := ℝ) j.val]
    have hfin := (integrableOn_rpow_mul_exp_sub_absLog (by norm_num : (0 : ℝ) < 1 / 2) hv0
      hα).hasFiniteIntegral
    rw [hasFiniteIntegral_iff_eNorm] at hfin
    refine lt_of_le_of_lt (setLIntegral_mono_ae (by fun_prop) ?_) hfin
    exact Filter.Eventually.of_forall fun t ht ↦ by
      rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _))]
  let F : Fin m → ℝ → ℝ≥0∞ := fun j t ↦ ENNReal.ofReal
    (t ^ (a - ((m : ℝ) + 1) / 2 + (j.val : ℝ)) *
      Real.exp (v * |Real.log t| - (1 / 2 : ℝ) * t))
  let term : Equiv.Perm (Fin m) → (Fin m → ℝ) → ℝ≥0∞ := fun τ x ↦
    ∏ j : Fin m, F j (x (τ j))
  have hterm_meas : ∀ j : Fin m, Measurable (F j) := fun _ ↦
    ENNReal.measurable_ofReal.comp ((measurable_id.pow_const _).mul
      (Real.measurable_exp.comp ((measurable_const.mul (continuous_abs.measurable.comp
        Real.measurable_log)).sub (measurable_const.mul measurable_id))))
  have hterm_int : ∀ τ : Equiv.Perm (Fin m), ∫⁻ x in P_dom, term τ x < ⊤ := fun τ ↦ by
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin m ↦ ℝ) τ.symm
    have he_eq : ∀ x : Fin m → ℝ, e x = x ∘ τ := fun x ↦ by
      funext j
      simpa [e, MeasurableEquiv.coe_piCongrLeft] using
        Equiv.piCongrLeft_apply_apply (fun _ : Fin m ↦ ℝ) τ.symm x (τ j)
    have hpre : e ⁻¹' P_dom = P_dom := by
      ext x; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, P_dom,
        he_eq, Function.comp_apply]
      exact ⟨fun h i ↦ by simpa using h (τ.symm i), fun h j ↦ h (τ j)⟩
    have hmp_rest := (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin m ↦ ℝ)
      τ.symm).restrict_preimage_emb e.measurableEmbedding P_dom
    rw [hpre] at hmp_rest
    let G : (Fin m → ℝ) → ℝ≥0∞ := fun y ↦ ∏ j : Fin m, F j (y j)
    have hG_meas : Measurable G :=
      Finset.measurable_prod _ fun j _ ↦ (hterm_meas j).comp (measurable_pi_apply j)
    have hterm_eq : (fun x : Fin m → ℝ ↦ term τ x) = fun x ↦ G (e x) := by
      funext x; simp only [term, G, he_eq, Function.comp_apply]
    have hcomp := hmp_rest.lintegral_comp hG_meas
    change ∫⁻ x in P_dom, G (e x) = ∫⁻ y in P_dom, G y at hcomp
    have hterm_val : ∫⁻ x in P_dom, term τ x =
        ∏ j : Fin m, ∫⁻ t in Set.Ioi (0 : ℝ), F j t := by
      rw [show (∫⁻ x in P_dom, term τ x) = ∫⁻ x in P_dom, G (e x) from by simp_rw [hterm_eq],
        hcomp, hpi]
      exact TauCeti.lintegral_fintype_prod_eq_prod
        (fun _ : Fin m ↦ (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) hterm_meas
    rw [hterm_val]
    exact ENNReal.prod_lt_top fun j _ ↦ h1d j
  have hdom : ∫⁻ x in P_dom, φ x * ENNReal.ofReal
      ((∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j|) *
        (∏ i : Fin m, (x i) ^ ((2 * a - (m : ℝ) - 1) / 2) * Real.exp (-(x i) / 2))) ≤
      ∑ τ : Equiv.Perm (Fin m), ∫⁻ x in P_dom, term τ x := by
    have hsum_eq : ∑ τ : Equiv.Perm (Fin m), ∫⁻ x in P_dom, term τ x =
        ∫⁻ x in P_dom, ∑ τ : Equiv.Perm (Fin m), term τ x := by
      refine (lintegral_finsetSum (Finset.univ : Finset (Equiv.Perm (Fin m))) fun τ _ ↦ ?_).symm
      exact Finset.measurable_prod _ fun j _ ↦ (hterm_meas j).comp (measurable_pi_apply (τ j))
    have hsum_meas : Measurable fun x : Fin m → ℝ ↦ ∑ τ : Equiv.Perm (Fin m), term τ x :=
      Finset.measurable_sum Finset.univ fun τ _ ↦
        Finset.measurable_prod _ fun j _ ↦ (hterm_meas j).comp (measurable_pi_apply (τ j))
    rw [hsum_eq]
    refine setLIntegral_mono_ae hsum_meas.aemeasurable ?_
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    have hx_pos : ∀ i : Fin m, 0 < x i := fun i ↦ hx i (Set.mem_univ i)
    have hsqrt_le : Real.exp (v * √(∑ i : Fin m, Real.log (x i) ^ 2)) ≤
        ∏ i : Fin m, Real.exp (v * |Real.log (x i)|) := by
      rw [← Real.exp_sum, ← Finset.mul_sum]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sqrt_sum_sq_log_le_sum_abs_log x) hv0)
    have hprod_nonneg : 0 ≤ (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j|) *
        (∏ i : Fin m, (x i) ^ ((2 * a - (m : ℝ) - 1) / 2) * Real.exp (-(x i) / 2)) :=
      mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.prod_nonneg fun i _ ↦ mul_nonneg (Real.rpow_nonneg (hx_pos i).le _)
          (Real.exp_nonneg _))
    have hreal_le :
        Real.exp (v * √(∑ i : Fin m, Real.log (x i) ^ 2)) *
          ((∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j|) *
            (∏ i : Fin m, (x i) ^ ((2 * a - (m : ℝ) - 1) / 2) * Real.exp (-(x i) / 2))) ≤
        ∑ τ : Equiv.Perm (Fin m),
          ∏ j : Fin m, (x (τ j)) ^ (a - ((m : ℝ) + 1) / 2 + (j.val : ℝ)) *
            Real.exp (v * |Real.log (x (τ j))| - (1 / 2 : ℝ) * x (τ j)) := by
      refine (mul_le_mul hsqrt_le (mul_le_mul_of_nonneg_right (vandermonde_prod_abs_sub_le
        fun i ↦ (hx_pos i).le) (Finset.prod_nonneg fun i _ ↦ mul_nonneg
        (Real.rpow_nonneg (hx_pos i).le _) (Real.exp_nonneg _))) hprod_nonneg
        (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _)).trans_eq ?_
      rw [hexp_eq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [← Equiv.prod_comp τ (fun i ↦ Real.exp (v * |Real.log (x i)|)),
        ← Equiv.prod_comp τ (fun i ↦ (x i) ^ (a - ((m : ℝ) + 1) / 2) * Real.exp (-(x i) / 2))]
      calc
        (∏ i : Fin m, Real.exp (v * |Real.log (x (τ i))|)) *
            ((∏ j : Fin m, x (τ j) ^ j.val) *
              ∏ i : Fin m, (x (τ i)) ^ (a - ((m : ℝ) + 1) / 2) * Real.exp (-(x (τ i)) / 2))
          = ∏ j : Fin m, Real.exp (v * |Real.log (x (τ j))|) *
              (x (τ j) ^ j.val * ((x (τ j)) ^ (a - ((m : ℝ) + 1) / 2) *
                Real.exp (-(x (τ j)) / 2))) := by
            simp only [Finset.prod_mul_distrib]
        _ = ∏ j : Fin m, (x (τ j)) ^ (a - ((m : ℝ) + 1) / 2 + (j.val : ℝ)) *
              Real.exp (v * |Real.log (x (τ j))| - (1 / 2 : ℝ) * x (τ j)) := by
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [← Real.rpow_natCast (x (τ j)) j.val, Real.rpow_add (hx_pos (τ j)),
              show -(x (τ j)) / 2 = -((1 / 2 : ℝ) * x (τ j)) by ring, Real.exp_sub, Real.exp_neg]
            ring
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    refine (ENNReal.ofReal_le_ofReal hreal_le).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun τ _ ↦ Finset.prod_nonneg fun j _ ↦
      mul_nonneg (Real.rpow_nonneg (hx_pos (τ j)).le _) (Real.exp_nonneg _)]
    refine Finset.sum_le_sum fun τ _ ↦ ?_
    change ENNReal.ofReal (∏ j : Fin m, _ ) ≤ term τ x
    rw [ENNReal.ofReal_prod_of_nonneg fun j _ ↦
      mul_nonneg (Real.rpow_nonneg (hx_pos (τ j)).le _) (Real.exp_nonneg _)]
  rw [hweyl, ← wishartNormConst_eq_sym]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lt_of_le_of_lt hdom (ENNReal.sum_lt_top.mpr fun τ _ ↦ hterm_int τ))

/-- **MGF convergence region `[0, a - (m - 1) / 2)`** (Eq. `\label{xi_1_convergence}`, lines
642–691): if `a > (m - 1) / 2` and `0 ≤ v < a - (m - 1) / 2`, then `exp(v d_R(I_m, X_0))` is
integrable for any `X_0 ~ W_m(a, I_m)`. -/
theorem integrable_exp_mul_riemannianDist_of_isWishartStd {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} {X₀ : Ω → TauCeti.PosDefMatrix m} {a v : ℝ}
    (hX₀ : Measurable X₀) (hW : IsWishartStd P X₀ a)
    (ha : ((m : ℝ) - 1) / 2 < a) (hv0 : 0 ≤ v) (hv_hi : v < a - ((m : ℝ) - 1) / 2) :
    Integrable (fun ω ↦ Real.exp (v * riemannianDist (posDefOne m) (X₀ ω))) P := by
  let f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) → ℝ := fun A ↦
    Real.exp (v * √(∑ i : Fin m, Real.log (orderedSymmetricEigenvalues m A i) ^ 2))
  have hf_int : Integrable f
      (TauCeti.Probability.nonsingularWishartMeasure (2 * a) (1 : Matrix (Fin m) (Fin m) ℝ)) := by
    refine ⟨((measurable_eigLogDistExp m v).comp
      (measurable_orderedSymmetricEigenvalues m)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    simpa [f, Real.eNorm_eq_ofReal (Real.exp_nonneg _)] using
      lintegral_wishartDistMGF_lt_top m ha hv0 hv_hi
  have heq : (fun ω ↦ Real.exp (v * riemannianDist (posDefOne m) (X₀ ω))) =
      f ∘ fun ω ↦ (X₀ ω).1 := by
    funext ω; simp only [f, Function.comp_apply, riemannianDist_posDefOne_eq_orderedEigenvalues]
  have hlaw_eq : P.map (fun ω ↦ (X₀ ω).1) =
      TauCeti.Probability.nonsingularWishartMeasure (2 * a) (1 : Matrix (Fin m) (Fin m) ℝ) :=
    ((isWishartStd_iff P X₀ a).mp hW).map_eq
  have hf_map : Integrable f (P.map fun ω ↦ (X₀ ω).1) := by rwa [hlaw_eq]
  rw [heq]
  exact (integrable_map_measure hf_map.aestronglyMeasurable
    (measurable_subtype_coe.comp hX₀).aemeasurable).mp hf_map

/-- For `a > (m - 1) / 2` and `0 ≤ v < a - (m - 1) / 2`, `1 ≤ ξ_1(v)`. -/
theorem one_le_wishartDistMGF {m : ℕ} {a v : ℝ}
    (ha : ((m : ℝ) - 1) / 2 < a) (hv0 : 0 ≤ v) (hv_hi : v < a - ((m : ℝ) - 1) / 2) :
    1 ≤ wishartDistMGF m a v := by
  let W := TauCeti.Probability.nonsingularWishartMeasure (2 * a) (1 : Matrix (Fin m) (Fin m) ℝ)
  have _ : IsProbabilityMeasure W :=
    TauCeti.Probability.isProbabilityMeasure_nonsingularWishartMeasure
      Matrix.PosDef.one (by linarith)
  let f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) → ℝ := fun A ↦
    Real.exp (v * √(∑ i : Fin m, Real.log (orderedSymmetricEigenvalues m A i) ^ 2))
  have hf_int : Integrable f W := by
    refine ⟨((measurable_eigLogDistExp m v).comp
      (measurable_orderedSymmetricEigenvalues m)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    simpa [f, W, Real.eNorm_eq_ofReal (Real.exp_nonneg _)] using
      lintegral_wishartDistMGF_lt_top m ha hv0 hv_hi
  have h1 : ∫ _A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ), (1 : ℝ) ∂W = 1 := by simp
  rw [wishartDistMGF_def, ← h1]
  exact integral_mono (integrable_const 1) hf_int fun _ ↦
    Real.one_le_exp (mul_nonneg hv0 (Real.sqrt_nonneg _))

/-! ### Selberg Integral Evaluation `I_m(θ)`, Convergence Locus, and Divergence Counterexample -/

/-- Exact convergence locus for the Selberg integral `I_m(θ)` (Eq. `\label{selberg1}`,
lines 703–708): `0 < θ < 1` and `(2a - m - 1)(1 - θ) + 1 > 0`. When `a ≥ m / 2`, this coincides
with `0 < θ < 1`. -/
def selbergValidTheta (m : ℕ) (a θ : ℝ) : Prop :=
  0 < θ ∧ θ < 1 ∧ 0 < (2 * a - (m : ℝ) - 1) * (1 - θ) + 1

theorem selbergValidTheta_def (m : ℕ) (a θ : ℝ) :
    selbergValidTheta m a θ ↔
      0 < θ ∧ θ < 1 ∧ 0 < (2 * a - (m : ℝ) - 1) * (1 - θ) + 1 :=
  Iff.rfl

theorem mem_selbergValidTheta_iff (m : ℕ) (a θ : ℝ) :
    θ ∈ {t : ℝ | selbergValidTheta m a t} ↔
      0 < θ ∧ θ < 1 ∧ 0 < (2 * a - (m : ℝ) - 1) * (1 - θ) + 1 :=
  Iff.rfl

theorem convex_selbergValidTheta (m : ℕ) (a : ℝ) :
    Convex ℝ {θ : ℝ | selbergValidTheta m a θ} := by
  intro θ₁ hθ₁ θ₂ hθ₂ a₁ b₁ ha₁ hb₁ hab
  obtain ⟨h10, h11, h1s⟩ := hθ₁
  obtain ⟨h20, h21, h2s⟩ := hθ₂
  rcases eq_or_lt_of_le ha₁ with rfl | ha_pos
  · simp only [zero_mul, zero_add, smul_eq_mul] at hab ⊢
    rw [hab, one_mul]; exact ⟨h20, h21, h2s⟩
  · have hlin : (2 * a - (m : ℝ) - 1) * (1 - (a₁ * θ₁ + b₁ * θ₂)) + 1 =
        a₁ * ((2 * a - (m : ℝ) - 1) * (1 - θ₁) + 1) +
          b₁ * ((2 * a - (m : ℝ) - 1) * (1 - θ₂) + 1) := by
      calc (2 * a - (m : ℝ) - 1) * (1 - (a₁ * θ₁ + b₁ * θ₂)) + 1
          = (2 * a - (m : ℝ) - 1) * ((a₁ + b₁) - (a₁ * θ₁ + b₁ * θ₂)) + (a₁ + b₁) := by rw [hab]
        _ = _ := by ring
    dsimp only [smul_eq_mul]
    refine ⟨by nlinarith [mul_pos ha_pos h10, mul_nonneg hb₁ h20.le],
      by nlinarith [mul_lt_mul_of_pos_left h11 ha_pos, mul_le_mul_of_nonneg_left h21.le hb₁], ?_⟩
    rw [hlin]
    nlinarith [mul_pos ha_pos h1s, mul_nonneg hb₁ h2s.le]

/-- When `a ≥ m / 2`, every `θ ∈ (0, 1)` satisfies `selbergValidTheta m a θ`. -/
theorem selbergValidTheta_of_ge_half {m : ℕ} {a θ : ℝ}
    (ha : (m : ℝ) / 2 ≤ a) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    selbergValidTheta m a θ := by
  refine ⟨hθ0, hθ1, ?_⟩
  have h1m : 0 < 1 - θ := sub_pos.mpr hθ1
  have hcoef : -1 ≤ 2 * a - (m : ℝ) - 1 := by linarith
  nlinarith

/-- For every `a > (m - 1) / 2`, `θ = 1 / 2` always lies in `selbergValidTheta m a`. -/
theorem selbergValidTheta_half {m : ℕ} {a : ℝ} (ha : ((m : ℝ) - 1) / 2 < a) :
    selbergValidTheta m a (1 / 2) :=
  ⟨by norm_num, by norm_num, by linarith⟩

/-- Positivity of `selbergFactorI m a θ` on `selbergValidTheta m a`. -/
theorem selbergFactorI_pos {m : ℕ} {a θ : ℝ} (hθ : selbergValidTheta m a θ) :
    0 < selbergFactorI m a θ := by
  rw [selbergFactorI_def]
  refine mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hθ.2.1) _)
    (Finset.prod_pos fun j _ ↦ mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j, hθ.2.2])))

/-- Integrability of the Selberg integrand in Eq. `\label{selberg1}` on `(0, ∞)^m` for
`selbergValidTheta m a θ`. -/
theorem integrableOn_selbergIntegrand (m : ℕ) {a θ : ℝ} (hθ : selbergValidTheta m a θ) :
    IntegrableOn
      (fun x : Fin m → ℝ ↦
        (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ 2) *
          ∏ j : Fin m, (x j) ^ ((2 * a - (m : ℝ) - 1) * (1 - θ)) * Real.exp (-(1 - θ) * x j))
      (Set.univ.pi fun _ : Fin m ↦ Set.Ioi (0 : ℝ)) volume :=
  Real.integrableOn_laguerreSelberg m (by linarith [hθ.2.2]) (sub_pos.mpr hθ.2.1)

/-- **Selberg integral evaluation** (Eq. `\label{selberg1}`, lines 703–708): for
`selbergValidTheta m a θ`, the `m`-dimensional Selberg integral equals `selbergFactorI m a θ`. -/
theorem selbergIntegral_eq_selbergFactorI (m : ℕ) {a θ : ℝ} (hθ : selbergValidTheta m a θ) :
    ∫ x in Set.univ.pi (fun _ : Fin m ↦ Set.Ioi (0 : ℝ)),
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ 2) *
        (∏ j : Fin m, (x j) ^ ((2 * a - (m : ℝ) - 1) * (1 - θ)) * Real.exp (-(1 - θ) * x j)) =
      selbergFactorI m a θ := by
  rw [selbergFactorI_def]
  exact Real.integral_laguerreSelberg_scaled m (by linarith [hθ.2.2]) (sub_pos.mpr hθ.2.1)

/-- **Erratum verification (`\label{selberg1}`, lines 703–708)**: for `m = 2`, `a = 3 / 4`, and
`θ = 1 / 4`, the standing assumptions `(m - 1) / 2 < a < m / 2` and `0 < θ < 1` hold, yet
`(2a - m - 1)(1 - θ) + 1 = -1 / 8 ≤ 0` and the Selberg integral `I_m(θ)` in `\label{selberg1}`
diverges (`¬ IntegrableOn`). -/
theorem erratum_selberg1_divergence_counterexample :
    (((2 : ℝ) - 1) / 2 < (3 / 4 : ℝ) ∧ (3 / 4 : ℝ) < (2 : ℝ) / 2) ∧
    (0 < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) < 1) ∧
    (2 * (3 / 4 : ℝ) - (2 : ℝ) - 1) * (1 - (1 / 4 : ℝ)) + 1 ≤ 0 ∧
    ¬ IntegrableOn
      (fun x : Fin 2 → ℝ ↦
        (∏ i : Fin 2, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ 2) *
          ∏ j : Fin 2,
            (x j) ^ ((2 * (3 / 4 : ℝ) - (2 : ℝ) - 1) * (1 - (1 / 4 : ℝ))) *
              Real.exp (-(1 - (1 / 4 : ℝ)) * x j))
      (Set.univ.pi fun _ : Fin 2 ↦ Set.Ioi (0 : ℝ)) volume := by
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, ?_⟩
  intro hint
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  let B : Set (ℝ × ℝ) := Set.Ioc (0 : ℝ) (1 / 2) ×ˢ Set.Ioc (1 : ℝ) 2
  have hB_sub : e ⁻¹' B ⊆ Set.univ.pi fun _ : Fin 2 ↦ Set.Ioi (0 : ℝ) := by
    intro x hx i _
    fin_cases i
    · exact hx.1.1
    · exact zero_lt_one.trans hx.2.1
  let g : ℝ × ℝ → ℝ := fun p ↦ |p.1 - p.2| ^ 2 *
    ((p.1 ^ (-9 / 8 : ℝ) * Real.exp (-3 / 4 * p.1)) *
      (p.2 ^ (-9 / 8 : ℝ) * Real.exp (-3 / 4 * p.2)))
  have heq_g : (fun x : Fin 2 → ℝ ↦
      (∏ i : Fin 2, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ 2) *
        ∏ j : Fin 2, (x j) ^ ((2 * (3 / 4 : ℝ) - (2 : ℝ) - 1) * (1 - (1 / 4 : ℝ))) *
          Real.exp (-(1 - (1 / 4 : ℝ)) * x j)) = g ∘ e := by
    funext x
    have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
    have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
    have hv : (∏ i : Fin 2, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ 2) = |x 0 - x 1| ^ 2 := by
      rw [Fin.prod_univ_two, h0, h1, Finset.prod_singleton, Finset.prod_empty, mul_one]
    simp only [Function.comp_apply, g, hv, Fin.prod_univ_two, e, MeasurableEquiv.finTwoArrow_apply]
    norm_num
  have hint_pre := hint.mono_set hB_sub
  rw [heq_g] at hint_pre
  have hmp_B := (MeasureTheory.volume_preserving_finTwoArrow ℝ).restrict_preimage_emb
    e.measurableEmbedding B
  have hint_B : IntegrableOn g B volume :=
    (hmp_B.integrable_comp_emb e.measurableEmbedding).mp hint_pre
  let c₀ : ℝ := (1 / 4 : ℝ) * (2 ^ (-9 / 8 : ℝ) * Real.exp (-3 / 2)) * Real.exp (-3 / 8)
  have hc₀_pos : 0 < c₀ := by positivity
  have hint_inv_prod : IntegrableOn (fun p : ℝ × ℝ ↦ c₀ * p.1⁻¹) B volume := by
    refine hint_B.mono' (measurable_const.mul measurable_fst.inv).aestronglyMeasurable ?_
    rw [ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
    refine Filter.Eventually.of_forall fun p hp ↦ ?_
    have hp1_pos : 0 < p.1 := hp.1.1
    have hp2_pos : 0 < p.2 := zero_lt_one.trans hp.2.1
    have hdiff : (1 / 2 : ℝ) ≤ |p.1 - p.2| := by
      have : (1 / 2 : ℝ) ≤ p.2 - p.1 := by linarith [hp.2.1, hp.1.2]
      exact this.trans ((le_abs_self _).trans (by rw [abs_sub_comm]))
    have hp1_rpow : p.1⁻¹ ≤ p.1 ^ (-9 / 8 : ℝ) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hp1_pos (by linarith [hp.1.2]) (by norm_num)
    have hp2_rpow : (2 : ℝ) ^ (-9 / 8 : ℝ) ≤ p.2 ^ (-9 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hp2_pos hp.2.2 (by norm_num)
    rw [Real.norm_of_nonneg (mul_nonneg hc₀_pos.le (inv_nonneg.mpr hp1_pos.le))]
    have hdiff_sq : (1 / 4 : ℝ) ≤ |p.1 - p.2| ^ 2 := by nlinarith
    have hexp1 : Real.exp (-3 / 8 : ℝ) ≤ Real.exp (-3 / 4 * p.1) :=
      Real.exp_le_exp.mpr (by linarith [hp.1.2])
    have hexp2 : Real.exp (-3 / 2 : ℝ) ≤ Real.exp (-3 / 4 * p.2) :=
      Real.exp_le_exp.mpr (by linarith [hp.2.2])
    have hmul1 : p.1⁻¹ * Real.exp (-3 / 8 : ℝ) ≤ p.1 ^ (-9 / 8 : ℝ) * Real.exp (-3 / 4 * p.1) :=
      mul_le_mul hp1_rpow hexp1 (Real.exp_pos _).le (Real.rpow_nonneg hp1_pos.le _)
    have hmul2 : (2 : ℝ) ^ (-9 / 8 : ℝ) * Real.exp (-3 / 2 : ℝ) ≤
        p.2 ^ (-9 / 8 : ℝ) * Real.exp (-3 / 4 * p.2) :=
      mul_le_mul hp2_rpow hexp2 (Real.exp_pos _).le (Real.rpow_nonneg hp2_pos.le _)
    have hmul12 : (p.1⁻¹ * Real.exp (-3 / 8 : ℝ)) *
          ((2 : ℝ) ^ (-9 / 8 : ℝ) * Real.exp (-3 / 2 : ℝ)) ≤
        (p.1 ^ (-9 / 8 : ℝ) * Real.exp (-3 / 4 * p.1)) *
          (p.2 ^ (-9 / 8 : ℝ) * Real.exp (-3 / 4 * p.2)) :=
      mul_le_mul hmul1 hmul2 (by positivity) (by positivity)
    calc c₀ * p.1⁻¹
        = (1 / 4 : ℝ) * ((p.1⁻¹ * Real.exp (-3 / 8 : ℝ)) *
            ((2 : ℝ) ^ (-9 / 8 : ℝ) * Real.exp (-3 / 2 : ℝ))) := by dsimp only [c₀]; ring
      _ ≤ g p := mul_le_mul hdiff_sq hmul12 (by positivity) (by positivity)
  have hint_inv_B : IntegrableOn (fun p : ℝ × ℝ ↦ p.1⁻¹) B volume := by
    have : (fun p : ℝ × ℝ ↦ p.1⁻¹) = fun p : ℝ × ℝ ↦ c₀⁻¹ * (c₀ * p.1⁻¹) := by
      funext p; field_simp [hc₀_pos.ne']
    rw [this]; exact hint_inv_prod.const_mul c₀⁻¹
  have hfin_B : ∫⁻ p in B, ‖p.1⁻¹‖ₑ < ⊤ :=
    hasFiniteIntegral_iff_eNorm.mp hint_inv_B.hasFiniteIntegral
  have hvol_12 : (volume : Measure ℝ) (Set.Ioc (1 : ℝ) 2) = 1 := by rw [Real.volume_Ioc]; norm_num
  have hfin_1d : ∫⁻ x in Set.Ioc (0 : ℝ) (1 / 2), ‖x⁻¹‖ₑ < ⊤ := by
    have hmul : ∫⁻ p in B, ‖p.1⁻¹‖ₑ =
        (∫⁻ x in Set.Ioc (0 : ℝ) (1 / 2), ‖x⁻¹‖ₑ) * ∫⁻ _y in Set.Ioc (1 : ℝ) 2, (1 : ℝ≥0∞) := by
      dsimp only [B]
      rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict (Set.Ioc (0 : ℝ) (1 / 2))
        (Set.Ioc (1 : ℝ) 2)]
      simpa using lintegral_prod_mul (μ := volume.restrict (Set.Ioc (0 : ℝ) (1 / 2)))
        (ν := volume.restrict (Set.Ioc (1 : ℝ) 2))
        (f := fun x : ℝ ↦ ‖x⁻¹‖ₑ) (g := fun _ : ℝ ↦ (1 : ℝ≥0∞))
        measurable_id.inv.eNorm.aemeasurable aemeasurable_const
    rw [lintegral_const, Measure.restrict_apply_univ, hvol_12, mul_one, mul_one] at hmul
    rwa [← hmul]
  have hint_iv : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume 0 (1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
      ⟨measurable_id.inv.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr hfin_1d⟩
  rw [intervalIntegrable_inv_iff] at hint_iv
  rcases hint_iv with h | h
  · norm_num at h
  · exact h Set.left_mem_uIcc

/-! ### Cauchy–Schwarz MGF Bound, Proposition 4.2, and Remark 4.3 -/

/-- Any `(v, θ) ∈ feasibleParamSet m a` with `selbergValidTheta m a θ` satisfies
`v < a - (m - 1) / 2`. -/
theorem feasibleParamSet_lt_half {m : ℕ} {a v θ : ℝ}
    (hp : (v, θ) ∈ feasibleParamSet m a) (hθ : selbergValidTheta m a θ) :
    v < a - ((m : ℝ) - 1) / 2 := by
  obtain ⟨_, hv_hi, _, _⟩ := (mem_feasibleParamSet_iff m a _).mp hp
  linarith [hv_hi, hθ.2.2]

private lemma prod_abs_vandermonde_sq {m : ℕ} (x : Fin m → ℝ) :
    (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j|) ^ 2 =
      ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ 2 := by
  rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun _ _ ↦ (Finset.prod_pow _ _ _).symm

/-- **Cauchy–Schwarz MGF bound** (Eqs. `\label{xi1_bound}` and `\label{m_1c_mIk_bound}`, lines
693–719): for `a > (m - 1) / 2`, `(v, θ) ∈ feasibleParamSet m a`, and `selbergValidTheta m a θ`,
`ξ_1(v) ≤ c_m [I_m(θ)]^{1/2} [K(v, θ)]^{m/2}`. -/
theorem xi1_le_wishartNormConst_mul_sqrt_selberg_mul_kernelK {m : ℕ} {a v θ : ℝ}
    (ha : ((m : ℝ) - 1) / 2 < a) (hp : (v, θ) ∈ feasibleParamSet m a)
    (hθ : selbergValidTheta m a θ) :
    wishartDistMGF m a v ≤
      wishartNormConst m a * √(selbergFactorI m a θ) * (kernelK m a v θ) ^ ((m : ℝ) / 2) := by
  obtain ⟨hv0, hv_hi, hθ0, _⟩ := (mem_feasibleParamSet_iff m a _).mp hp
  let P_dom : Set (Fin m → ℝ) := Set.univ.pi fun _ : Fin m ↦ Set.Ioi (0 : ℝ)
  have hP_meas : MeasurableSet P_dom := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
  let φ : (Fin m → ℝ) → ℝ := fun x ↦ Real.exp (v * √(∑ i : Fin m, Real.log (x i) ^ 2))
  have hφ_meas : Measurable φ := measurable_eigLogDistExp m v
  have hφ_symm : ∀ (σ : Equiv.Perm (Fin m)) (x : Fin m → ℝ), φ (x ∘ σ) = φ x := fun σ x ↦ by
    simp only [φ, Function.comp_apply, Equiv.sum_comp σ fun i ↦ Real.log (x i) ^ 2]
  have hweyl := ProbabilityTheory.integral_nonsingularWishartMeasure_one_eigenvalues m
    (n := 2 * a) (by linarith) hφ_meas hφ_symm
  rw [← wishartNormConst_eq_sym, show (2 * a - (m : ℝ) - 1) / 2 = a - ((m : ℝ) + 1) / 2 by ring]
    at hweyl
  let f : (Fin m → ℝ) → ℝ := fun x ↦
    φ x * ∏ i : Fin m, (x i) ^ ((a - ((m : ℝ) + 1) / 2) * θ) * Real.exp (-θ * x i / 2)
  let g : (Fin m → ℝ) → ℝ := fun x ↦
    (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j|) *
      ∏ i : Fin m, (x i) ^ ((a - ((m : ℝ) + 1) / 2) * (1 - θ)) * Real.exp (-(1 - θ) * x i / 2)
  have hf_meas : Measurable f := hφ_meas.mul (Finset.measurable_prod _ fun i _ ↦
    ((measurable_pi_apply i).pow_const _).mul
      (Real.measurable_exp.comp
        (((measurable_const : Measurable fun _ : Fin m → ℝ ↦ -θ).mul
          (measurable_pi_apply i)).div_const 2)))
  have hg_meas : Measurable g := Measurable.mul
    (Finset.measurable_prod _ fun i _ ↦ Finset.measurable_prod _ fun j _ ↦
      continuous_abs.measurable.comp ((measurable_pi_apply i).sub (measurable_pi_apply j)))
    (Finset.measurable_prod _ fun i _ ↦ ((measurable_pi_apply i).pow_const _).mul
      (Real.measurable_exp.comp
        (((measurable_const : Measurable fun _ : Fin m → ℝ ↦ -(1 - θ)).mul
          (measurable_pi_apply i)).div_const 2)))
  have hpi : (volume : Measure (Fin m → ℝ)).restrict P_dom =
      Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)) := by
    change (Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)).restrict P_dom = _
    exact Measure.restrict_pi_pi (μ := fun _ : Fin m ↦ (volume : Measure ℝ)) fun _ ↦ Set.Ioi 0
  let k1d : ℝ → ℝ := fun l ↦
    l ^ ((2 * a - (m : ℝ) - 1) * θ) * Real.exp (2 * v * |Real.log l| - θ * l)
  have hkprod_int : IntegrableOn (fun x : Fin m → ℝ ↦ ∏ i : Fin m, k1d (x i)) P_dom volume := by
    rw [IntegrableOn, hpi]
    exact Integrable.fintype_prod fun _ ↦
      integrableOn_rpow_mul_exp_sub_absLog hθ0 (by linarith) (by linarith)
  have hkprod_eq : ∫ x in P_dom, (∏ i : Fin m, k1d (x i)) = (kernelK m a v θ) ^ m := by
    rw [hpi, MeasureTheory.integral_fintype_prod_eq_prod (f := fun _ : Fin m ↦ k1d)]
    simp only [Finset.prod_const, Finset.card_fin, kernelK_def]
    dsimp only [k1d]
  have hf_sq_le : ∀ x ∈ P_dom, f x ^ 2 ≤ ∏ i : Fin m, k1d (x i) := fun x hx ↦ by
    have hx_pos : ∀ i : Fin m, 0 < x i := fun i ↦ hx i (Set.mem_univ i)
    have hφ_sq : φ x ^ 2 ≤ ∏ i : Fin m, Real.exp (2 * v * |Real.log (x i)|) := by
      dsimp only [φ]
      rw [sq, ← Real.exp_add, ← Real.exp_sum, ← Finset.mul_sum]
      exact Real.exp_le_exp.mpr (by nlinarith [sqrt_sum_sq_log_le_sum_abs_log x, hv0])
    have hpow_sq : (∏ i : Fin m, (x i) ^ ((a - ((m : ℝ) + 1) / 2) * θ) *
          Real.exp (-θ * x i / 2)) ^ 2 =
        ∏ i : Fin m, (x i) ^ ((2 * a - (m : ℝ) - 1) * θ) * Real.exp (-θ * x i) := by
      rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [mul_pow, ← Real.rpow_natCast ((x i) ^ _), ← Real.rpow_mul (hx_pos i).le,
        ← Real.exp_nat_mul]
      congr 2 <;> ring
    rw [mul_pow, hpow_sq]
    refine (mul_le_mul_of_nonneg_right hφ_sq (Finset.prod_nonneg fun i _ ↦
      mul_nonneg (Real.rpow_nonneg (hx_pos i).le _) (Real.exp_nonneg _))).trans_eq ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by
      simp only [k1d]; rw [mul_left_comm, ← Real.exp_add]; ring_nf
  have hf_sq_int : IntegrableOn (fun x : Fin m → ℝ ↦ f x ^ 2) P_dom volume :=
    hkprod_int.mono' (hf_meas.pow_const 2).aestronglyMeasurable ((ae_restrict_iff' hP_meas).mpr
      (Filter.Eventually.of_forall fun x hx ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hf_sq_le x hx))
  have hg_sq_eq_on : Set.EqOn (fun x : Fin m → ℝ ↦ g x ^ 2)
      (fun x : Fin m → ℝ ↦ (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ 2) *
        ∏ j : Fin m, (x j) ^ ((2 * a - (m : ℝ) - 1) * (1 - θ)) * Real.exp (-(1 - θ) * x j))
      P_dom := fun x hx ↦ by
    dsimp only [g]; rw [mul_pow, prod_abs_vandermonde_sq, ← Finset.prod_pow]; congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [mul_pow, ← Real.rpow_natCast ((x i) ^ _), ← Real.rpow_mul (hx i (Set.mem_univ i)).le,
      ← Real.exp_nat_mul]
    congr 2 <;> ring
  have hg_sq_int : IntegrableOn (fun x : Fin m → ℝ ↦ g x ^ 2) P_dom volume :=
    (integrableOn_selbergIntegrand m hθ).congr_fun (fun _ hx ↦ (hg_sq_eq_on hx).symm) hP_meas
  have hfg_eq_on : Set.EqOn
      (fun x : Fin m → ℝ ↦ φ x * ((∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j|) *
        (∏ i : Fin m, (x i) ^ (a - ((m : ℝ) + 1) / 2) * Real.exp (-(x i) / 2))))
      (fun x : Fin m → ℝ ↦ f x * g x) P_dom := fun x hx ↦ by
    have hpow_comb :
        (∏ i : Fin m, (x i) ^ ((a - ((m : ℝ) + 1) / 2) * θ) * Real.exp (-θ * x i / 2)) *
          (∏ i : Fin m, (x i) ^ ((a - ((m : ℝ) + 1) / 2) * (1 - θ)) *
            Real.exp (-(1 - θ) * x i / 2)) =
          ∏ i : Fin m, (x i) ^ (a - ((m : ℝ) + 1) / 2) * Real.exp (-(x i) / 2) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [mul_mul_mul_comm, ← Real.rpow_add (hx i (Set.mem_univ i)), ← Real.exp_add]
      congr 2 <;> ring
    dsimp only [f, g]; rw [← hpow_comb]; ring
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    ((ae_restrict_iff' hP_meas).mpr (Filter.Eventually.of_forall fun x hx ↦ mul_nonneg
      (Real.exp_nonneg _) (Finset.prod_nonneg fun i _ ↦ mul_nonneg
        (Real.rpow_nonneg (hx i (Set.mem_univ i)).le _) (Real.exp_nonneg _))))
    ((ae_restrict_iff' hP_meas).mpr (Filter.Eventually.of_forall fun x hx ↦ mul_nonneg
      (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.prod_nonneg fun i _ ↦ mul_nonneg (Real.rpow_nonneg (hx i (Set.mem_univ i)).le _)
        (Real.exp_nonneg _))))
    (by rw [ENNReal.ofReal_ofNat]; exact (memLp_two_iff_integrable_sq
      hf_meas.aestronglyMeasurable).mpr hf_sq_int)
    (by rw [ENNReal.ofReal_ofNat]; exact (memLp_two_iff_integrable_sq
      hg_meas.aestronglyMeasurable).mpr hg_sq_int)
  simp_rw [Real.rpow_two] at hcs
  have hf_int_le : (∫ x in P_dom, f x ^ 2) ^ (1 / 2 : ℝ) ≤ (kernelK m a v θ) ^ ((m : ℝ) / 2) := by
    calc (∫ x in P_dom, f x ^ 2) ^ (1 / 2 : ℝ)
        ≤ ((kernelK m a v θ) ^ m) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow
            (setIntegral_nonneg hP_meas fun x _ ↦ sq_nonneg (f x))
            ((setIntegral_mono_on hf_sq_int hkprod_int hP_meas hf_sq_le).trans_eq hkprod_eq)
            (by norm_num)
      _ = (kernelK m a v θ) ^ ((m : ℝ) / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (kernelK_pos hp).le]; ring_nf
  have hg_int_eq : (∫ x in P_dom, g x ^ 2) ^ (1 / 2 : ℝ) = √(selbergFactorI m a θ) := by
    rw [setIntegral_congr_fun hP_meas hg_sq_eq_on, selbergIntegral_eq_selbergFactorI m hθ,
      Real.sqrt_eq_rpow]
  have hfg_int_le : ∫ x in P_dom, φ x * ((∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j|) *
      (∏ i : Fin m, (x i) ^ (a - ((m : ℝ) + 1) / 2) * Real.exp (-(x i) / 2))) ≤
      √(selbergFactorI m a θ) * (kernelK m a v θ) ^ ((m : ℝ) / 2) := by
    rw [setIntegral_congr_fun hP_meas hfg_eq_on]
    have hsqrt_nonneg : 0 ≤ (∫ x in P_dom, g x ^ 2) ^ (1 / 2 : ℝ) := by
      rw [hg_int_eq]; exact Real.sqrt_nonneg _
    exact hcs.trans ((mul_le_mul_of_nonneg_right hf_int_le hsqrt_nonneg).trans_eq
      (by rw [hg_int_eq, mul_comm]))
  rw [wishartDistMGF_def, hweyl]
  exact (mul_le_mul_of_nonneg_left hfg_int_le (wishartNormConst_pos m ha).le).trans_eq (by ring)

/-- **Squared Cauchy–Schwarz MGF bound** (Eq. `\label{xi1_bound}`, line 712):
`[ξ_1(v)]^2 ≤ c_m^2 I_m(θ) [K(v, θ)]^m`. -/
theorem xi1_sq_le_selberg_mul_kernelK {m : ℕ} {a v θ : ℝ}
    (ha : ((m : ℝ) - 1) / 2 < a) (hp : (v, θ) ∈ feasibleParamSet m a)
    (hθ : selbergValidTheta m a θ) :
    (wishartDistMGF m a v) ^ 2 ≤
      (wishartNormConst m a) ^ 2 * selbergFactorI m a θ * (kernelK m a v θ) ^ m := by
  obtain ⟨hv0, _, _, _⟩ := (mem_feasibleParamSet_iff m a _).mp hp
  have h1 := one_le_wishartDistMGF ha hv0 (feasibleParamSet_lt_half hp hθ)
  have hsq := pow_le_pow_left₀ (by linarith)
    (xi1_le_wishartNormConst_mul_sqrt_selberg_mul_kernelK ha hp hθ) 2
  have hrhs :
      (wishartNormConst m a * √(selbergFactorI m a θ) * (kernelK m a v θ) ^ ((m : ℝ) / 2)) ^ 2 =
        (wishartNormConst m a) ^ 2 * selbergFactorI m a θ * (kernelK m a v θ) ^ m := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (selbergFactorI_pos hθ).le,
      ← Real.rpow_natCast ((kernelK m a v θ) ^ _), ← Real.rpow_mul (kernelK_pos hp).le,
      show ((m : ℝ) / 2) * ((2 : ℕ) : ℝ) = (m : ℝ) by push_cast; ring, Real.rpow_natCast]
  rwa [hrhs] at hsq

private lemma exp_half_objectiveG_eq {m : ℕ} {a v θ : ℝ}
    (ha : ((m : ℝ) - 1) / 2 < a) (hp : (v, θ) ∈ feasibleParamSet m a)
    (hθ : selbergValidTheta m a θ) :
    Real.exp (objectiveG m a v θ / 2) =
      wishartNormConst m a * √(selbergFactorI m a θ) * (kernelK m a v θ) ^ ((m : ℝ) / 2) := by
  rw [objectiveG_def, show (2 * Real.log (wishartNormConst m a) +
      Real.log (selbergFactorI m a θ) + (m : ℝ) * Real.log (kernelK m a v θ)) / 2 =
      Real.log (wishartNormConst m a) + (1 / 2 : ℝ) * Real.log (selbergFactorI m a θ) +
        ((m : ℝ) / 2) * Real.log (kernelK m a v θ) by ring,
    Real.exp_add, Real.exp_add, Real.exp_log (wishartNormConst_pos m ha),
    Real.sqrt_eq_rpow, Real.rpow_def_of_pos (selbergFactorI_pos hθ),
    mul_comm (Real.log (selbergFactorI m a θ)) _,
    Real.rpow_def_of_pos (kernelK_pos hp), mul_comm (Real.log (kernelK m a v θ)) _]

/-- Nonnegativity of `G(v, θ)` on the valid feasible locus (`1 ≤ exp(G(v, θ) / 2)`). -/
theorem objectiveG_nonneg {m : ℕ} {a v θ : ℝ}
    (ha : ((m : ℝ) - 1) / 2 < a) (hp : (v, θ) ∈ feasibleParamSet m a)
    (hθ : selbergValidTheta m a θ) :
    0 ≤ objectiveG m a v θ := by
  obtain ⟨hv0, _, _, _⟩ := (mem_feasibleParamSet_iff m a _).mp hp
  have h1 := one_le_wishartDistMGF ha hv0 (feasibleParamSet_lt_half hp hθ)
  have hle := xi1_le_wishartNormConst_mul_sqrt_selberg_mul_kernelK ha hp hθ
  rw [← exp_half_objectiveG_eq ha hp hθ] at hle
  linarith [Real.one_le_exp_iff.mp (h1.trans hle)]

/-- Pointwise bound in Proposition 4.2 (`\label{prop_Un_bound}`, lines 589 & 722): for any
`(v, θ) ∈ feasibleParamSet m a` with `selbergValidTheta m a θ` and any `t : ℝ`,
`Pr(U_{n+1} > t) ≤ (n + 1) exp(-v t + ((n + 1) / 2) G(v, θ))`. -/
theorem prop_Un_bound_pointwise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {X : ℕ → Ω → TauCeti.PosDefMatrix m} {a v θ : ℝ}
    (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P)
    (hW : ∀ k, IsWishartStd P (X k) a)
    (ha : ((m : ℝ) - 1) / 2 < a)
    (hp : (v, θ) ∈ feasibleParamSet m a)
    (hθ : selbergValidTheta m a θ)
    (t : ℝ) (n : ℕ) :
    P.real {ω | t < maxWalkDist (fun k ↦ X k ω) n} ≤
      ((n + 1 : ℕ) : ℝ) * Real.exp (-v * t + (((n + 1 : ℕ) : ℝ) / 2) * objectiveG m a v θ) := by
  obtain ⟨hv0, _, _, _⟩ := (mem_feasibleParamSet_iff m a _).mp hp
  have hv_lt := feasibleParamSet_lt_half hp hθ
  have hle_mgf := xi1_le_wishartNormConst_mul_sqrt_selberg_mul_kernelK ha hp hθ
  rw [← exp_half_objectiveG_eq ha hp hθ] at hle_mgf
  have hexp_pow : (Real.exp (objectiveG m a v θ / 2)) ^ (n + 1) =
      Real.exp ((((n + 1 : ℕ) : ℝ) / 2) * objectiveG m a v θ) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rcases eq_or_lt_of_le hv0 with rfl | hv_pos
  · have hG := objectiveG_nonneg ha hp hθ
    have hexp_ge : 1 ≤ Real.exp (-0 * t + (((n + 1 : ℕ) : ℝ) / 2) * objectiveG m a 0 θ) :=
      Real.one_le_exp (by rw [neg_zero, zero_mul, zero_add]; positivity)
    calc P.real {ω | t < maxWalkDist (fun k ↦ X k ω) n} ≤ 1 := measureReal_le_one
      _ ≤ ((n + 1 : ℕ) : ℝ) * 1 := by
          linarith [show (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_pos n]
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp_ge (by positivity)
  · have hchernoff := prob_maxWalkDist_gt_le_mgf hX hindep
      (fun k ↦ identDistrib_of_isWishartStd (hX k) (hX 0) (hW k) (hW 0))
      (fun k ↦ isOrthogonallyInvariant_of_isWishartStd (hX k) (hW k)) hv_pos
      (integrable_exp_mul_riemannianDist_of_isWishartStd (hX 0) (hW 0) ha hv0 hv_lt) t n
    rw [wishartDistMGF_eq_integral (hX 0) (hW 0) v] at hchernoff
    have hpow_le : (wishartDistMGF m a v) ^ (n + 1) ≤
        Real.exp ((((n + 1 : ℕ) : ℝ) / 2) * objectiveG m a v θ) := by
      rw [← hexp_pow]
      exact pow_le_pow_left₀ ((one_le_wishartDistMGF ha hv0 hv_lt).trans' zero_le_one)
        hle_mgf (n + 1)
    calc P.real {ω | t < maxWalkDist (fun k ↦ X k ω) n}
        ≤ ((n + 1 : ℕ) : ℝ) * Real.exp (-v * t) * (wishartDistMGF m a v) ^ (n + 1) := hchernoff
      _ ≤ ((n + 1 : ℕ) : ℝ) * Real.exp (-v * t) *
            Real.exp ((((n + 1 : ℕ) : ℝ) / 2) * objectiveG m a v θ) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = ((n + 1 : ℕ) : ℝ) *
            Real.exp (-v * t + (((n + 1 : ℕ) : ℝ) / 2) * objectiveG m a v θ) := by
          rw [mul_assoc, ← Real.exp_add]

/-- **Proposition 4.2** (`\label{prop_Un_bound}`, Eq. `\label{Un_surviv_func_bound}`, lines
584–591 & 720–725): for i.i.d. `X_k ~ W_m(a, I_m)` (`a > (m - 1) / 2`) and `t > 0`,
`Pr(U_{n+1} > t) ≤ (n + 1) exp(inf_{(v, θ) ∈ 𝒟 ∩ selbergValid} (-v t + ((n + 1)/2) G(v, θ)))`
(with `n + 1` steps matching 0-indexed `maxWalkDist _ n`). -/
theorem prop_Un_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {X : ℕ → Ω → TauCeti.PosDefMatrix m} {a : ℝ}
    (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P)
    (hW : ∀ k, IsWishartStd P (X k) a)
    (ha : ((m : ℝ) - 1) / 2 < a)
    {t : ℝ} (_ht : 0 < t) (n : ℕ) :
    P.real {ω | t < maxWalkDist (fun k ↦ X k ω) n} ≤
      ((n + 1 : ℕ) : ℝ) *
        Real.exp (sInf ((fun p : ℝ × ℝ ↦
          -p.1 * t + (((n + 1 : ℕ) : ℝ) / 2) * objectiveG m a p.1 p.2) ''
          {p : ℝ × ℝ | p ∈ feasibleParamSet m a ∧ selbergValidTheta m a p.2})) := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p ∈ feasibleParamSet m a ∧ selbergValidTheta m a p.2}
  let obj : ℝ × ℝ → ℝ := fun p ↦ -p.1 * t + (((n + 1 : ℕ) : ℝ) / 2) * objectiveG m a p.1 p.2
  have hS_ne : S.Nonempty := ⟨((a - ((m : ℝ) - 1) / 2) / 4, 1 / 2),
    (mem_feasibleParamSet_iff m a _).mpr ⟨by linarith, by linarith, by norm_num, by norm_num⟩,
    selbergValidTheta_half ha⟩
  by_cases hp0 : P.real {ω | t < maxWalkDist (fun k ↦ X k ω) n} = 0
  · rw [hp0]; positivity
  · have hp_pos : 0 < P.real {ω | t < maxWalkDist (fun k ↦ X k ω) n} :=
      lt_of_le_of_ne measureReal_nonneg (Ne.symm hp0)
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hle_all : ∀ y ∈ obj '' S,
        Real.log (P.real {ω | t < maxWalkDist (fun k ↦ X k ω) n} / ((n + 1 : ℕ) : ℝ)) ≤ y := by
      rintro y ⟨p, hp, rfl⟩
      have hdiv : P.real {ω | t < maxWalkDist (fun k ↦ X k ω) n} / ((n + 1 : ℕ) : ℝ) ≤
          Real.exp (obj p) :=
        (div_le_iff₀ hn_pos).mpr
          (by linarith [prop_Un_bound_pointwise hX hindep hW ha hp.1 hp.2 t n])
      simpa only [Real.log_exp] using Real.log_le_log (div_pos hp_pos hn_pos) hdiv
    have hexp := Real.exp_le_exp.mpr (le_csInf (hS_ne.image obj) hle_all)
    rw [Real.exp_log (div_pos hp_pos hn_pos)] at hexp
    exact ((div_le_iff₀ hn_pos).mp hexp).trans (by rw [mul_comm])

/-- **Proposition 4.2 for `a ≥ m / 2`** (Eq. `\label{Un_surviv_func_bound}` verbatim over
`feasibleParamSet m a`, since `selbergValidTheta m a θ` holds for all `θ ∈ (0, 1)` when
`a ≥ m / 2`). -/
theorem prop_Un_bound_of_ge_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {X : ℕ → Ω → TauCeti.PosDefMatrix m} {a : ℝ}
    (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P)
    (hW : ∀ k, IsWishartStd P (X k) a)
    (ha : (m : ℝ) / 2 ≤ a)
    {t : ℝ} (ht : 0 < t) (n : ℕ) :
    P.real {ω | t < maxWalkDist (fun k ↦ X k ω) n} ≤
      ((n + 1 : ℕ) : ℝ) *
        Real.exp (sInf ((fun p : ℝ × ℝ ↦
          -p.1 * t + (((n + 1 : ℕ) : ℝ) / 2) * objectiveG m a p.1 p.2) ''
          feasibleParamSet m a)) := by
  have hset : {p : ℝ × ℝ | p ∈ feasibleParamSet m a ∧ selbergValidTheta m a p.2} =
      feasibleParamSet m a := by
    ext p
    refine ⟨fun h ↦ h.1, fun hp ↦ ⟨hp, ?_⟩⟩
    obtain ⟨_, _, hθ0, hθ1⟩ := (mem_feasibleParamSet_iff m a _).mp hp
    exact selbergValidTheta_of_ge_half ha hθ0 hθ1
  have h := prop_Un_bound hX hindep hW (by linarith) ht n
  rwa [hset] at h

/-- **Remark 4.3(i)** (line 730): `Pr(U_{n+1} > t)` decays at least exponentially (`O(e^{-c t})`)
as `t → ∞`. -/
theorem remark_4_3_exp_decay {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {X : ℕ → Ω → TauCeti.PosDefMatrix m} {a : ℝ}
    (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P)
    (hW : ∀ k, IsWishartStd P (X k) a)
    (ha : ((m : ℝ) - 1) / 2 < a) (n : ℕ) :
    ∃ C > 0, ∃ c > 0, ∀ {t : ℝ}, 0 < t →
      P.real {ω | t < maxWalkDist (fun k ↦ X k ω) n} ≤ C * Real.exp (-c * t) := by
  let v₀ : ℝ := (a - ((m : ℝ) - 1) / 2) / 4
  let θ₀ : ℝ := 1 / 2
  have hp₀ : (v₀, θ₀) ∈ feasibleParamSet m a :=
    (mem_feasibleParamSet_iff m a _).mpr ⟨by dsimp only [v₀]; linarith,
      by dsimp only [v₀, θ₀]; linarith, by norm_num, by norm_num⟩
  let C : ℝ := ((n + 1 : ℕ) : ℝ) * Real.exp ((((n + 1 : ℕ) : ℝ) / 2) * objectiveG m a v₀ θ₀)
  refine ⟨C, by positivity, v₀, by dsimp only [v₀]; linarith, fun {t} _ ↦ ?_⟩
  refine (prop_Un_bound_pointwise hX hindep hW ha hp₀ (selbergValidTheta_half ha) t n).trans_eq ?_
  dsimp only [C]; rw [Real.exp_add]; ring

private lemma sum_range_succ_eq_Icc (B : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), B ^ (j + 1) = ∑ j ∈ Finset.Icc 1 (n + 1), B ^ j := by
  refine Finset.sum_bij (fun j _ ↦ j + 1)
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, Nat.add_le_add_right (Nat.lt_succ_iff.mp
      (Finset.mem_range.mp hj)) 1⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
      by have := Finset.mem_Icc.mp hj; omega⟩)
    (fun _ _ ↦ rfl)

/-- **Remark 4.3(ii) (MGF geometric sum bound)** (lines 733–737): for
`(v, θ) ∈ feasibleParamSet m a` and `selbergValidTheta m a θ`, letting
`B = c_m [I_m(θ)]^{1/2} [K(v, θ)]^{m/2}`, `E[exp(v U_{n+1})] ≤ ∑_{j=1}^{n+1} B^j`. -/
theorem remark_4_3_geom_sum_mgf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {X : ℕ → Ω → TauCeti.PosDefMatrix m} {a v θ : ℝ}
    (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P)
    (hW : ∀ k, IsWishartStd P (X k) a)
    (ha : ((m : ℝ) - 1) / 2 < a)
    (hp : (v, θ) ∈ feasibleParamSet m a)
    (hθ : selbergValidTheta m a θ) (n : ℕ) :
    let B : ℝ :=
      wishartNormConst m a * √(selbergFactorI m a θ) * (kernelK m a v θ) ^ ((m : ℝ) / 2)
    Integrable (fun ω ↦ Real.exp (v * maxWalkDist (fun k ↦ X k ω) n)) P ∧
      ∫ ω, Real.exp (v * maxWalkDist (fun k ↦ X k ω) n) ∂P ≤
        ∑ j ∈ Finset.Icc 1 (n + 1), B ^ j := by
  intro B
  obtain ⟨hv0, _, _, _⟩ := (mem_feasibleParamSet_iff m a _).mp hp
  have hint0 : Integrable (fun ω ↦ Real.exp (v * riemannianDist (posDefOne m) (X 0 ω))) P :=
    integrable_exp_mul_riemannianDist_of_isWishartStd (hX 0) (hW 0) ha hv0
      (feasibleParamSet_lt_half hp hθ)
  have hstep := mgf_riemannianDist_partialConeProd_le hX hindep
    (fun k ↦ identDistrib_of_isWishartStd (hX k) (hX 0) (hW k) (hW 0))
    (fun k ↦ isOrthogonallyInvariant_of_isWishartStd (hX k) (hW k)) hv0 hint0
  have hsum_int : Integrable (fun ω ↦ ∑ j ∈ Finset.range (n + 1),
      Real.exp (v * riemannianDist (posDefOne m) (partialConeProd (fun k ↦ X k ω) j))) P :=
    (integrable_finsetSum (Finset.range (n + 1)) fun j _ ↦ (hstep j).1).congr
      (Filter.Eventually.of_forall fun ω ↦ by simp)
  have hdom_max : ∀ ω, Real.exp (v * maxWalkDist (fun k ↦ X k ω) n) ≤
      ∑ j ∈ Finset.range (n + 1),
        Real.exp (v * riemannianDist (posDefOne m)
          (partialConeProd (fun k ↦ X k ω) j)) := fun ω ↦ by
    rw [maxWalkDist_eq_sup']
    obtain ⟨j, hj_mem, hj_eq⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one
      (fun j ↦ riemannianDist (posDefOne m) (partialConeProd (fun k ↦ X k ω) j))
    rw [hj_eq]
    exact Finset.single_le_sum (f := fun k ↦
      Real.exp (v * riemannianDist (posDefOne m) (partialConeProd (fun r ↦ X r ω) k)))
      (fun k _ ↦ Real.exp_nonneg _) hj_mem
  have hint_max : Integrable (fun ω ↦ Real.exp (v * maxWalkDist (fun k ↦ X k ω) n)) P :=
    hsum_int.mono' ((Real.measurable_exp.comp
      (measurable_const.mul (measurable_maxWalkDist hX n))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hdom_max ω)
  refine ⟨hint_max, ?_⟩
  have hle_B : ∫ ω, Real.exp (v * riemannianDist (posDefOne m) (X 0 ω)) ∂P ≤ B := by
    rw [wishartDistMGF_eq_integral (hX 0) (hW 0) v]
    exact xi1_le_wishartNormConst_mul_sqrt_selberg_mul_kernelK ha hp hθ
  have h_int_sum : ∫ ω, ∑ j ∈ Finset.range (n + 1),
      Real.exp (v * riemannianDist (posDefOne m) (partialConeProd (fun k ↦ X k ω) j)) ∂P =
      ∑ j ∈ Finset.range (n + 1), ∫ ω, Real.exp (v * riemannianDist (posDefOne m)
        (partialConeProd (fun k ↦ X k ω) j)) ∂P := by
    simpa only [Finset.sum_apply] using
      integral_finsetSum (Finset.range (n + 1)) fun j _ ↦ (hstep j).1
  calc ∫ ω, Real.exp (v * maxWalkDist (fun k ↦ X k ω) n) ∂P
      ≤ ∫ ω, ∑ j ∈ Finset.range (n + 1),
          Real.exp (v * riemannianDist (posDefOne m) (partialConeProd (fun k ↦ X k ω) j)) ∂P :=
        integral_mono hint_max hsum_int hdom_max
    _ = ∑ j ∈ Finset.range (n + 1), ∫ ω, Real.exp (v * riemannianDist (posDefOne m)
          (partialConeProd (fun k ↦ X k ω) j)) ∂P := h_int_sum
    _ ≤ ∑ j ∈ Finset.range (n + 1),
          (∫ ω, Real.exp (v * riemannianDist (posDefOne m) (X 0 ω)) ∂P) ^ (j + 1) :=
        Finset.sum_le_sum fun j _ ↦ (hstep j).2
    _ ≤ ∑ j ∈ Finset.range (n + 1), B ^ (j + 1) := Finset.sum_le_sum fun j _ ↦
        pow_le_pow_left₀ (integral_nonneg fun _ ↦ Real.exp_nonneg _) hle_B (j + 1)
    _ = ∑ j ∈ Finset.Icc 1 (n + 1), B ^ j := sum_range_succ_eq_Icc B n

/-- Closed-form geometric sum identity in Remark 4.3(ii) (line 736): for `B ≠ 1`,
`∑_{j=1}^{n+1} B^j = (B^{n+2} - 1) / (B - 1) - 1`. -/
theorem remark_4_3_geom_sum_eq {B : ℝ} (hB : B ≠ 1) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 (n + 1), B ^ j = (B ^ (n + 2) - 1) / (B - 1) - 1 := by
  rw [← sum_range_succ_eq_Icc]
  have hfull : ∑ j ∈ Finset.range (n + 2), B ^ j = (B ^ (n + 2) - 1) / (B - 1) :=
    geom_sum_eq hB (n + 2)
  rw [Finset.sum_range_succ' (fun j ↦ B ^ j) (n + 1), pow_zero] at hfull
  linarith

/-- **Remark 4.3(ii) (geometric-sum Chernoff tail bound)** (lines 732–739): for `v > 0`,
`Pr(U_{n+1} > t) ≤ exp(-v t) ∑_{j=1}^{n+1} B^j`. -/
theorem remark_4_3_geom_sum_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {X : ℕ → Ω → TauCeti.PosDefMatrix m} {a v θ : ℝ}
    (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P)
    (hW : ∀ k, IsWishartStd P (X k) a)
    (ha : ((m : ℝ) - 1) / 2 < a)
    (hp : (v, θ) ∈ feasibleParamSet m a) (hv_pos : 0 < v)
    (hθ : selbergValidTheta m a θ) (t : ℝ) (n : ℕ) :
    let B : ℝ :=
      wishartNormConst m a * √(selbergFactorI m a θ) * (kernelK m a v θ) ^ ((m : ℝ) / 2)
    P.real {ω | t < maxWalkDist (fun k ↦ X k ω) n} ≤
      Real.exp (-v * t) * ∑ j ∈ Finset.Icc 1 (n + 1), B ^ j := by
  intro B
  obtain ⟨hint_max, hmgf⟩ := remark_4_3_geom_sum_mgf hX hindep hW ha hp hθ n
  have hmono : P.real {ω | t < maxWalkDist (fun k ↦ X k ω) n} ≤
      P.real {ω | Real.exp (v * t) ≤ Real.exp (v * maxWalkDist (fun k ↦ X k ω) n)} :=
    measureReal_mono (fun _ hω ↦ Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_of_lt hω) hv_pos.le)) (measure_ne_top P _)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω ↦ Real.exp_nonneg _) hint_max (Real.exp (v * t))
  have hexp_pos : 0 < Real.exp (v * t) := Real.exp_pos _
  calc P.real {ω | t < maxWalkDist (fun k ↦ X k ω) n}
      ≤ (Real.exp (v * t))⁻¹ * (Real.exp (v * t) *
          P.real {ω | Real.exp (v * t) ≤ Real.exp (v * maxWalkDist (fun k ↦ X k ω) n)}) := by
        rw [inv_mul_cancel_left₀ hexp_pos.ne']; exact hmono
    _ ≤ (Real.exp (v * t))⁻¹ * ∑ j ∈ Finset.Icc 1 (n + 1), B ^ j :=
        mul_le_mul_of_nonneg_left (hmarkov.trans hmgf) (inv_nonneg.mpr hexp_pos.le)
    _ = Real.exp (-v * t) * ∑ j ∈ Finset.Icc 1 (n + 1), B ^ j := by
        rw [← Real.exp_neg, show -(v * t) = -v * t by ring]

/-! ### Proposition 4.4(ii) and Proposition 4.4(iii): Strict Convexity -/

private def selbergIntegrand (m : ℕ) (a θ : ℝ) (x : Fin m → ℝ) : ℝ :=
  (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ 2) *
    ∏ j : Fin m, (x j) ^ ((2 * a - (m : ℝ) - 1) * (1 - θ)) * Real.exp (-(1 - θ) * x j)

private lemma selbergIntegrand_nonneg {m : ℕ} {a θ : ℝ} {x : Fin m → ℝ}
    (hx : ∀ i : Fin m, 0 < x i) : 0 ≤ selbergIntegrand m a θ x :=
  mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.prod_nonneg fun i _ ↦ mul_nonneg (Real.rpow_nonneg (hx i).le _) (Real.exp_nonneg _))

private lemma selbergIntegrand_eq_exp {m : ℕ} {a θ : ℝ} {x : Fin m → ℝ}
    (hx : ∀ i : Fin m, 0 < x i) :
    selbergIntegrand m a θ x =
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ 2) *
        Real.exp ((1 - θ) * ∑ j : Fin m, ((2 * a - (m : ℝ) - 1) * Real.log (x j) - x j)) := by
  dsimp only [selbergIntegrand]; congr 1
  rw [Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [Real.rpow_def_of_pos (hx j), ← Real.exp_add]; congr 1; ring

private lemma continuousOn_finset_prod' {α ι : Type*} [TopologicalSpace α] {s : Finset ι}
    {f : ι → α → ℝ} {t : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∏ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    rw [show (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x from
      funext fun x ↦ Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_selbergIntegrand (m : ℕ) (a θ : ℝ) :
    ContinuousOn (selbergIntegrand m a θ) (Set.univ.pi fun _ : Fin m ↦ Set.Ioi (0 : ℝ)) :=
  ContinuousOn.mul (continuousOn_finset_prod' fun i _ ↦ continuousOn_finset_prod' fun j _ ↦
    ((continuous_abs.comp ((continuous_apply i).sub (continuous_apply j))).pow 2).continuousOn)
    (continuousOn_finset_prod' fun j _ ↦ (ContinuousOn.rpow (continuous_apply j).continuousOn
      continuousOn_const fun _x hx ↦ Or.inl (hx j (Set.mem_univ j)).ne').mul
      (Real.continuous_exp.comp_continuousOn
        (ContinuousOn.mul continuousOn_const (continuous_apply j).continuousOn)))

/-- **Proposition 4.4(ii)** (`\label{prop_convexity}`, line 747): for `0 < m`, `selbergFactorI m a`
is strictly log-convex on `selbergValidTheta m a` (proved via the integral representation
`\label{selberg1}`). -/
theorem strictLogConvex_selbergFactorI {m : ℕ} (hm : 0 < m) (a : ℝ) :
    StrictConvexOn ℝ {θ : ℝ | selbergValidTheta m a θ}
      (fun θ ↦ Real.log (selbergFactorI m a θ)) := by
  refine ⟨convex_selbergValidTheta m a, ?_⟩
  let P_dom : Set (Fin m → ℝ) := Set.univ.pi fun _ : Fin m ↦ Set.Ioi (0 : ℝ)
  have hP_open : IsOpen P_dom := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi
  have hP_meas : MeasurableSet P_dom := hP_open.measurableSet
  intro θ₁ hθ₁ θ₂ hθ₂ hne a₁ b₁ ha₁ hb₁ hab
  have hθt : a₁ * θ₁ + b₁ * θ₂ ∈ {θ : ℝ | selbergValidTheta m a θ} :=
    convex_selbergValidTheta m a hθ₁ hθ₂ ha₁.le hb₁.le hab
  set I₁ := selbergFactorI m a θ₁
  set I₂ := selbergFactorI m a θ₂
  set It := selbergFactorI m a (a₁ * θ₁ + b₁ * θ₂)
  have hI₁ : 0 < I₁ := selbergFactorI_pos hθ₁
  have hI₂ : 0 < I₂ := selbergFactorI_pos hθ₂
  have hIt : 0 < It := selbergFactorI_pos hθt
  let g₁ : (Fin m → ℝ) → ℝ := fun x ↦ selbergIntegrand m a θ₁ x / I₁
  let g₂ : (Fin m → ℝ) → ℝ := fun x ↦ selbergIntegrand m a θ₂ x / I₂
  have hgeom_eq : ∀ x ∈ P_dom,
      g₁ x ^ a₁ * g₂ x ^ b₁ =
        selbergIntegrand m a (a₁ * θ₁ + b₁ * θ₂) x / (I₁ ^ a₁ * I₂ ^ b₁) := by
    intro x hx
    have hx_pos : ∀ j : Fin m, 0 < x j := fun j ↦ hx j (Set.mem_univ j)
    have hV_nonneg : 0 ≤ ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ 2 :=
      Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
    simp only [g₁, g₂, Real.div_rpow (selbergIntegrand_nonneg hx_pos) hI₁.le,
      Real.div_rpow (selbergIntegrand_nonneg hx_pos) hI₂.le, div_mul_div_comm]
    congr 1
    rw [selbergIntegrand_eq_exp hx_pos, selbergIntegrand_eq_exp hx_pos,
      selbergIntegrand_eq_exp hx_pos, Real.mul_rpow hV_nonneg (Real.exp_nonneg _),
      Real.mul_rpow hV_nonneg (Real.exp_nonneg _), ← Real.exp_mul, ← Real.exp_mul]
    have hV_pow : (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ 2) ^ a₁ *
        (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ 2) ^ b₁ =
        ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ 2 := by
      rcases eq_or_lt_of_le hV_nonneg with h0 | hV_pos
      · rw [← h0, Real.zero_rpow ha₁.ne', zero_mul]
      · rw [← Real.rpow_add hV_pos, hab, Real.rpow_one]
    rw [mul_mul_mul_comm, hV_pow, ← Real.exp_add]
    congr 2
    calc ((1 - θ₁) * ∑ j : Fin m, ((2 * a - (m : ℝ) - 1) * Real.log (x j) - x j)) * a₁ +
          ((1 - θ₂) * ∑ j : Fin m, ((2 * a - (m : ℝ) - 1) * Real.log (x j) - x j)) * b₁
        = ((a₁ + b₁) - (a₁ * θ₁ + b₁ * θ₂)) *
            ∑ j : Fin m, ((2 * a - (m : ℝ) - 1) * Real.log (x j) - x j) := by ring
      _ = (1 - (a₁ * θ₁ + b₁ * θ₂)) *
            ∑ j : Fin m, ((2 * a - (m : ℝ) - 1) * Real.log (x j) - x j) := by rw [hab]
  have hpoint : ∀ x ∈ P_dom, g₁ x ^ a₁ * g₂ x ^ b₁ ≤ a₁ * g₁ x + b₁ * g₂ x := fun x hx ↦
    Real.geom_mean_le_arith_mean2_weighted ha₁.le hb₁.le
      (div_nonneg (selbergIntegrand_nonneg fun j ↦ hx j (Set.mem_univ j)) hI₁.le)
      (div_nonneg (selbergIntegrand_nonneg fun j ↦ hx j (Set.mem_univ j)) hI₂.le) hab
  have hint_g₁ : IntegrableOn g₁ P_dom volume := (integrableOn_selbergIntegrand m hθ₁).div_const I₁
  have hint_g₂ : IntegrableOn g₂ P_dom volume := (integrableOn_selbergIntegrand m hθ₂).div_const I₂
  have hint_rhs : IntegrableOn (fun x ↦ a₁ * g₁ x + b₁ * g₂ x) P_dom volume :=
    (hint_g₁.const_mul a₁).add (hint_g₂.const_mul b₁)
  have hint_lhs : IntegrableOn (fun x ↦ g₁ x ^ a₁ * g₂ x ^ b₁) P_dom volume :=
    MeasureTheory.IntegrableOn.congr_fun
      ((integrableOn_selbergIntegrand m hθt).div_const (I₁ ^ a₁ * I₂ ^ b₁))
      (fun x hx ↦ (hgeom_eq x hx).symm) hP_meas
  have hval_lhs : ∫ x in P_dom, g₁ x ^ a₁ * g₂ x ^ b₁ = It / (I₁ ^ a₁ * I₂ ^ b₁) := by
    rw [setIntegral_congr_fun hP_meas hgeom_eq, integral_div]
    dsimp only [selbergIntegrand, P_dom]
    rw [selbergIntegral_eq_selbergFactorI m hθt]
  have hval_rhs : ∫ x in P_dom, (a₁ * g₁ x + b₁ * g₂ x) = 1 := by
    rw [integral_add (hint_g₁.const_mul a₁) (hint_g₂.const_mul b₁), integral_const_mul,
      integral_const_mul]
    dsimp only [g₁, g₂, selbergIntegrand, P_dom]
    simp only [integral_div, selbergIntegral_eq_selbergFactorI m hθ₁,
      selbergIntegral_eq_selbergFactorI m hθ₂]
    have hdiv₁ : selbergFactorI m a θ₁ / I₁ = 1 := div_self hI₁.ne'
    have hdiv₂ : selbergFactorI m a θ₂ / I₂ = 1 := div_self hI₂.ne'
    rw [hdiv₁, hdiv₂]
    linarith
  have hprod_pos : 0 < I₁ ^ a₁ * I₂ ^ b₁ :=
    mul_pos (Real.rpow_pos_of_pos hI₁ _) (Real.rpow_pos_of_pos hI₂ _)
  have hIt_le : It ≤ I₁ ^ a₁ * I₂ ^ b₁ := (div_le_one hprod_pos).mp
    (by rw [← hval_lhs, ← hval_rhs]; exact setIntegral_mono_on hint_lhs hint_rhs hP_meas hpoint)
  have hIt_lt : It < I₁ ^ a₁ * I₂ ^ b₁ := by
    refine lt_of_le_of_ne hIt_le fun h_eq ↦ hne ?_
    have hint_diff : ∫ x in P_dom, ((a₁ * g₁ x + b₁ * g₂ x) - g₁ x ^ a₁ * g₂ x ^ b₁) = 0 := by
      rw [integral_sub hint_rhs hint_lhs, hval_rhs, hval_lhs, h_eq, div_self hprod_pos.ne',
        sub_self]
    have hcont_diff : ContinuousOn
        (fun x : Fin m → ℝ ↦ (a₁ * g₁ x + b₁ * g₂ x) - g₁ x ^ a₁ * g₂ x ^ b₁) P_dom :=
      ((continuousOn_const.mul ((continuousOn_selbergIntegrand m a θ₁).div_const I₁)).add
        (continuousOn_const.mul ((continuousOn_selbergIntegrand m a θ₂).div_const I₂))).sub
        ((((continuousOn_selbergIntegrand m a θ₁).div_const I₁).rpow continuousOn_const
          fun _ _ ↦ Or.inr ha₁).mul
          (((continuousOn_selbergIntegrand m a θ₂).div_const I₂).rpow continuousOn_const
            fun _ _ ↦ Or.inr hb₁))
    have hae_zero : (fun x : Fin m → ℝ ↦ (a₁ * g₁ x + b₁ * g₂ x) - g₁ x ^ a₁ * g₂ x ^ b₁)
        =ᵐ[volume.restrict P_dom] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae ((ae_restrict_iff' hP_meas).mpr
        (Filter.Eventually.of_forall fun x hx ↦ sub_nonneg.mpr (hpoint x hx)))
        (hint_rhs.sub hint_lhs)).mp hint_diff
    have hall_eq : ∀ x ∈ P_dom,
        (0 < ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ 2) → g₁ x = g₂ x := by
      intro x hx hV_pos
      have hzero : (a₁ * g₁ x + b₁ * g₂ x) - g₁ x ^ a₁ * g₂ x ^ b₁ = 0 := by
        by_contra hne_zero
        have hpos_x := lt_of_le_of_ne (sub_nonneg.mpr (hpoint x hx)) (Ne.symm hne_zero)
        obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
          ((hcont_diff.continuousAt (hP_open.mem_nhds hx)).eventually (lt_mem_nhds hpos_x))
        let U := Metric.ball x ε ∩ P_dom
        have hU_pos : (0 : ENNReal) < volume U :=
          (Metric.isOpen_ball.inter hP_open).measure_pos volume ⟨x, Metric.mem_ball_self hε, hx⟩
        have hae_U : ∀ᵐ y ∂volume, y ∈ U →
            (a₁ * g₁ y + b₁ * g₂ y) - g₁ y ^ a₁ * g₂ y ^ b₁ = 0 :=
          ((ae_restrict_iff' hP_meas).mp hae_zero).mono fun y hy hyU ↦ hy hyU.2
        have hae_not_U : ∀ᵐ y ∂volume, y ∉ U :=
          hae_U.mono fun y hy hyU ↦ (hball hyU.1).ne' (hy hyU)
        have hU_null : volume U = 0 := by
          have h1 := ae_iff.mp hae_not_U
          rwa [show {y | ¬y ∉ U} = U by ext y; simp] at h1
        exact absurd hU_null hU_pos.ne'
      have hx_pos : ∀ j : Fin m, 0 < x j := fun j ↦ hx j (Set.mem_univ j)
      have hg₁_pos : 0 < g₁ x :=
        div_pos (by rw [selbergIntegrand_eq_exp hx_pos]; exact mul_pos hV_pos (Real.exp_pos _)) hI₁
      have hg₂_pos : 0 < g₂ x :=
        div_pos (by rw [selbergIntegrand_eq_exp hx_pos]; exact mul_pos hV_pos (Real.exp_pos _)) hI₂
      have hu_eq : Real.log (g₁ x) = Real.log (g₂ x) := by
        by_contra hne_u
        have hstrict := strictConvexOn_exp.2 (Set.mem_univ (Real.log (g₁ x)))
          (Set.mem_univ (Real.log (g₂ x))) hne_u ha₁ hb₁ hab
        simp only [smul_eq_mul, Real.exp_add] at hstrict
        rw [mul_comm a₁, mul_comm b₁, Real.exp_mul, Real.exp_mul, Real.exp_log hg₁_pos,
          Real.exp_log hg₂_pos] at hstrict
        linarith
      exact Real.log_injOn_pos hg₁_pos hg₂_pos hu_eq
    let Φ : (Fin m → ℝ) → ℝ :=
      fun x ↦ ∑ j : Fin m, ((2 * a - (m : ℝ) - 1) * Real.log (x j) - x j)
    let xr : ℝ → Fin m → ℝ := fun r j ↦ r * ((j.val : ℝ) + 1)
    have hΦ_eq : ∀ {r : ℝ}, 0 < r → (θ₂ - θ₁) * Φ (xr r) = Real.log I₁ - Real.log I₂ :=
      fun {r} hr ↦ by
        have hxr_mem : xr r ∈ P_dom := fun j _ ↦ by
          change 0 < xr r j; dsimp only [xr]; positivity
        have hxr_pos : ∀ j : Fin m, 0 < xr r j := fun j ↦ hxr_mem j (Set.mem_univ j)
        have hV_pos : 0 < ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, |xr r i - xr r j| ^ 2 :=
          Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦
            sq_pos_of_ne_zero (abs_ne_zero.mpr (sub_ne_zero.mpr fun heq ↦ by
              have hij_fin : i < j := Finset.mem_Ioi.mp hj
              have hij : (i.val : ℝ) + 1 < (j.val : ℝ) + 1 := by
                exact_mod_cast Nat.succ_lt_succ hij_fin
              dsimp only [xr] at heq
              nlinarith))
        have hlog := congrArg Real.log (hall_eq (xr r) hxr_mem hV_pos)
        rw [Real.log_div (by rw [selbergIntegrand_eq_exp hxr_pos]; exact
              (mul_pos hV_pos (Real.exp_pos _)).ne') hI₁.ne',
          Real.log_div (by rw [selbergIntegrand_eq_exp hxr_pos]; exact
              (mul_pos hV_pos (Real.exp_pos _)).ne') hI₂.ne',
          selbergIntegrand_eq_exp hxr_pos, selbergIntegrand_eq_exp hxr_pos,
          Real.log_mul hV_pos.ne' (Real.exp_pos _).ne',
          Real.log_mul hV_pos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at hlog
        dsimp only [Φ]; linarith
    by_contra hθ_ne
    have hsub : θ₂ - θ₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hθ_ne)
    have h12 : Φ (xr 2) = Φ (xr 1) := mul_left_cancel₀ hsub
      (by linarith [hΦ_eq (by norm_num : (0 : ℝ) < 1), hΦ_eq (by norm_num : (0 : ℝ) < 2)])
    have h24 : Φ (xr 4) = Φ (xr 2) := mul_left_cancel₀ hsub
      (by linarith [hΦ_eq (by norm_num : (0 : ℝ) < 2), hΦ_eq (by norm_num : (0 : ℝ) < 4)])
    let S₀ : ℝ := ∑ j : Fin m, ((j.val : ℝ) + 1)
    have hS₀_pos : 0 < S₀ := by
      have hle := Finset.single_le_sum (f := fun j : Fin m ↦ ((j.val : ℝ) + 1))
        (fun j _ ↦ by positivity) (Finset.mem_univ (⟨0, hm⟩ : Fin m))
      linarith [show (1 : ℝ) ≤ (⟨0, hm⟩ : Fin m).val + 1 by simp]
    have hΦ_eval : ∀ {r : ℝ}, 0 < r →
        Φ (xr r) = (m : ℝ) * (2 * a - (m : ℝ) - 1) * Real.log r +
          (2 * a - (m : ℝ) - 1) * (∑ j : Fin m, Real.log ((j.val : ℝ) + 1)) - r * S₀ :=
      fun {r} hr ↦ by
        simp only [Φ, xr, S₀, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hlog_sum : ∑ j : Fin m, Real.log (r * ((j.val : ℝ) + 1)) =
            (m : ℝ) * Real.log r + ∑ j : Fin m, Real.log ((j.val : ℝ) + 1) := by
          simp_rw [fun j : Fin m ↦ Real.log_mul hr.ne' (by positivity : ((j.val : ℝ) + 1) ≠ 0),
            Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        rw [hlog_sum]; ring
    have he1 := hΦ_eval (by norm_num : (0 : ℝ) < 1)
    have he2 := hΦ_eval (by norm_num : (0 : ℝ) < 2)
    have he4 := hΦ_eval (by norm_num : (0 : ℝ) < 4)
    rw [Real.log_one, mul_zero, zero_add] at he1
    rw [show Real.log (4 : ℝ) = Real.log (2 * 2) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)] at he4
    linarith
  have hlog_lt := Real.log_lt_log hIt hIt_lt
  rw [Real.log_mul (Real.rpow_pos_of_pos hI₁ _).ne' (Real.rpow_pos_of_pos hI₂ _).ne',
    Real.log_rpow hI₁, Real.log_rpow hI₂] at hlog_lt
  change Real.log It < a₁ * Real.log I₁ + b₁ * Real.log I₂
  exact hlog_lt

/-- **Proposition 4.4(ii) for `a ≥ m / 2`** (line 747 verbatim on `(0, 1)`). -/
theorem strictLogConvex_selbergFactorI_of_ge_half {m : ℕ} (hm : 0 < m) {a : ℝ}
    (ha : (m : ℝ) / 2 ≤ a) :
    StrictConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (fun θ ↦ Real.log (selbergFactorI m a θ)) := by
  have hsub : Set.Ioo (0 : ℝ) 1 = {θ : ℝ | selbergValidTheta m a θ} := by
    ext θ; exact ⟨fun h ↦ selbergValidTheta_of_ge_half ha h.1 h.2, fun h ↦ ⟨h.1, h.2.1⟩⟩
  rw [hsub]
  exact strictLogConvex_selbergFactorI hm a

/-- Convexity of the combined valid parameter set
`𝒟 ∩ {(v, θ) | selbergValidTheta m a θ}`. -/
theorem convex_selbergFeasibleSet (m : ℕ) (a : ℝ) :
    Convex ℝ {p : ℝ × ℝ | p ∈ feasibleParamSet m a ∧ selbergValidTheta m a p.2} :=
  (convex_feasibleParamSet m a).inter
    ((convex_selbergValidTheta m a).linear_preimage (LinearMap.snd ℝ ℝ ℝ))

private lemma strictConvexOn_mono {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {s t : Set E} {f : E → ℝ} (hf : StrictConvexOn ℝ s f) (hts : t ⊆ s) (ht : Convex ℝ t) :
    StrictConvexOn ℝ t f :=
  ⟨ht, fun _ hx _ hy hne _ _ ha hb hab ↦ hf.2 (hts hx) (hts hy) hne ha hb hab⟩

private lemma strictConvexOn_const_mul {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} {f : E → ℝ} {c : ℝ} (hc : 0 < c) (hf : StrictConvexOn ℝ s f) :
    StrictConvexOn ℝ s (fun x ↦ c * f x) := by
  refine ⟨hf.1, fun x hx y hy hne a b ha hb hab ↦ ?_⟩
  simpa only [smul_eq_mul, mul_add, mul_left_comm] using
    mul_lt_mul_of_pos_left (hf.2 hx hy hne ha hb hab) hc

/-- **Proposition 4.4(iii) (general positive weight `c > 0`)**: for `0 < m`, `c > 0`, and `t : ℝ`,
`(v, θ) ↦ -v * t + c * G(v, θ)` is jointly strictly convex on
`𝒟 ∩ {(v, θ) | selbergValidTheta m a θ}`. -/
theorem strictConvex_objective_fn {m : ℕ} (hm : 0 < m) (a : ℝ) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    StrictConvexOn ℝ {p : ℝ × ℝ | p ∈ feasibleParamSet m a ∧ selbergValidTheta m a p.2}
      (fun p : ℝ × ℝ ↦ -p.1 * t + c * objectiveG m a p.1 p.2) := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p ∈ feasibleParamSet m a ∧ selbergValidTheta m a p.2}
  have hS_conv : Convex ℝ S := convex_selbergFeasibleSet m a
  have hK : StrictConvexOn ℝ S (fun p : ℝ × ℝ ↦ (m : ℝ) * Real.log (kernelK m a p.1 p.2)) :=
    strictConvexOn_const_mul (Nat.cast_pos.mpr hm)
      (strictConvexOn_mono (strictLogConvex_kernelK m a) (fun _ h ↦ h.1) hS_conv)
  have hI : ConvexOn ℝ S (fun p : ℝ × ℝ ↦ Real.log (selbergFactorI m a p.2)) :=
    ((strictLogConvex_selbergFactorI hm a).convexOn.comp_linearMap
      (LinearMap.snd ℝ ℝ ℝ)).subset (fun _ h ↦ h.2) hS_conv
  have hG : StrictConvexOn ℝ S (fun p : ℝ × ℝ ↦ objectiveG m a p.1 p.2) := by
    have h1 := ((convexOn_const (2 * Real.log (wishartNormConst m a)) hS_conv).add
      hI).add_strictConvexOn hK
    have heq : ((fun _ : ℝ × ℝ ↦ 2 * Real.log (wishartNormConst m a)) +
        (fun p : ℝ × ℝ ↦ Real.log (selbergFactorI m a p.2)) +
        fun p : ℝ × ℝ ↦ (m : ℝ) * Real.log (kernelK m a p.1 p.2)) =
        fun p : ℝ × ℝ ↦ objectiveG m a p.1 p.2 := by
      funext p; rw [objectiveG_def]; rfl
    rwa [heq] at h1
  have hlin : ConvexOn ℝ S (fun p : ℝ × ℝ ↦ -p.1 * t) :=
    ⟨hS_conv, fun _ _ _ _ _ _ _ _ _ ↦ by
      simp only [smul_eq_mul, Prod.fst_add, Prod.smul_fst]; exact le_of_eq (by ring)⟩
  exact hlin.add_strictConvexOn (strictConvexOn_const_mul hc hG)

/-- **Proposition 4.4(iii) for Proposition 4.2's objective** (Eq. `\label{Un_surviv_func_bound}`,
line 589): `(v, θ) ↦ -v * t + ((n + 1) / 2) * G(v, θ)` is jointly strictly convex on
`𝒟 ∩ {(v, θ) | selbergValidTheta m a θ}`. -/
theorem strictConvex_prop_Un_objective {m : ℕ} (hm : 0 < m) (a : ℝ) (n : ℕ) (t : ℝ) :
    StrictConvexOn ℝ {p : ℝ × ℝ | p ∈ feasibleParamSet m a ∧ selbergValidTheta m a p.2}
      (fun p : ℝ × ℝ ↦ -p.1 * t + (((n + 1 : ℕ) : ℝ) / 2) * objectiveG m a p.1 p.2) :=
  strictConvex_objective_fn hm a (by positivity) t

/-- **Proposition 4.4(iii) (printed `m / 2` weight)** (`\label{prop_convexity}`, line 749):
for `0 < m` and `t ≥ 0`, `(v, θ) ↦ -v * t + (m / 2) * G(v, θ)` is jointly strictly convex on
`𝒟 ∩ {(v, θ) | selbergValidTheta m a θ}`. -/
theorem strictConvex_prop_convexity_iii {m : ℕ} (hm : 0 < m) (a : ℝ) {t : ℝ} (_ht : 0 ≤ t) :
    StrictConvexOn ℝ {p : ℝ × ℝ | p ∈ feasibleParamSet m a ∧ selbergValidTheta m a p.2}
      (fun p : ℝ × ℝ ↦ -p.1 * t + ((m : ℝ) / 2) * objectiveG m a p.1 p.2) :=
  strictConvex_objective_fn hm a (by positivity) t

/-- **Proposition 4.4(iii) for `a ≥ m / 2`** (`\label{prop_convexity}` verbatim on `𝒟`). -/
theorem strictConvex_prop_convexity_iii_of_ge_half {m : ℕ} (hm : 0 < m) {a : ℝ}
    (ha : (m : ℝ) / 2 ≤ a) {t : ℝ} (ht : 0 ≤ t) :
    StrictConvexOn ℝ (feasibleParamSet m a)
      (fun p : ℝ × ℝ ↦ -p.1 * t + ((m : ℝ) / 2) * objectiveG m a p.1 p.2) := by
  have hset : {p : ℝ × ℝ | p ∈ feasibleParamSet m a ∧ selbergValidTheta m a p.2} =
      feasibleParamSet m a := by
    ext p
    refine ⟨fun h ↦ h.1, fun hp ↦ ⟨hp, ?_⟩⟩
    obtain ⟨_, _, hθ0, hθ1⟩ := (mem_feasibleParamSet_iff m a _).mp hp
    exact selbergValidTheta_of_ge_half ha hθ0 hθ1
  have h := strictConvex_prop_convexity_iii hm a ht
  rwa [hset] at h

end Papers.arxiv_2206_10138
