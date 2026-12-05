module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukang Sun, Peter Richtárik, "Improved
   Stein Variational Gradient Descent with Importance Weights", arXiv:2210.00462 (v1),
   https://arxiv.org/abs/2210.00462. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00462.Defs
public import Papers.arxiv_2210_00462.MatrixLogDet
public import Papers.arxiv_2210_00462.RKHSBounds
public import Papers.arxiv_2210_00462.PopulationCalculus
public import Papers.arxiv_2210_00462.TruncatedSteinIBP

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Discrete-Time Descent Lemma, Algorithm 1 Invariance, and Iteration Complexity

Algorithm 1 invariants, truncation cap analysis, $L$-smooth Taylor remainder bounds,
Proposition 1 (`\label{thm:main1}`, `\label{eq:descentlemma}`), and Corollary 2
(`\label{cor:descentlemmacor1}`) for *Improved Stein Variational Gradient Descent with Importance
Weights* (`arXiv:2210.00462v1`, Lukang Sun and Peter Richtárik), proved under standard Lean
axioms.

## Main declarations

* `initω_mem_stdSimplex`, `betaSVGDStep_mem_stdSimplex`, `betaSVGDStep_pos_of_pos`,
  `betaSVGDStates_mem_stdSimplex`, `betaSVGDStates_pos_of_pos`,
  `betaSVGDStep_beta_zero`, `betaSVGDAlgorithm_beta_zero`: probability simplex invariance,
  strict positivity preservation, and $\beta = 0$ SVGD reduction of Algorithm 1
  (`\label{alg:betasvgd}`).
* `rpow_max_eq_min_rpow`, `errata_truncation_cap_counterexample`: truncation cap identity
  $(\max(u, \tau))^\beta = \min(u^\beta, \tau^\beta)$ for $\beta < 0$ and counterexample
  refuting $M := 1/\tau^\beta$ (`iclr2023_conference.tex:377`).
* `lipschitzWith_gradient_of_lSmooth`, `abs_potential_sub_taylor_le_of_lSmooth`: global
  gradient Lipschitz bound and quadratic Taylor remainder bound for $L$-smooth potentials.
* `rpow_ratio_mul_integral_pos_le_one`, `integrable_pullback_ratio_rpow_of_neg`,
  `ae_log_abs_det_fderiv_popLimitMap_bounds`: Rényi normalization bound, pullback AM-GM
  integrability, and almost-everywhere Lemma 2 determinant bounds for `popLimitMap`.
* `betaSVGDPop_descent_lemma`: Proposition 1 (`\label{thm:main1}`, `\label{eq:descentlemma}`)
  discrete-time Rényi descent lemma for $\beta \in (-1, 0)$.
* `betaSVGDPop_iter_complexity`: Corollary 2 (`\label{cor:descentlemmacor1}`) $O(1/\varepsilon)$
  iteration complexity for $\beta \in (-1, 0)$.

## Source correspondence

* `iclr2023_conference.tex:319`, `353-377` (`\label{alg:betasvgd}`): Algorithm 1, $\beta = 0$
  SVGD reduction, and truncation cap.
* `iclr2023_conference.tex:424-452` (`\label{thm:main1}`, `\label{eq:descentlemma}`,
  `\label{cor:descentlemmacor1}`): Proposition 1 and Corollary 2.
* `iclr2023_conference.tex:660-837` (`\label{eq:tttt}`): proofs of Proposition 1 and
  Corollary 2.
* See `README.md#formalization-notes` for discrepancy notes on
  `iclr2023_conference.tex:377` ($M := 1/\tau^\beta$ vs. $\tau^\beta$ for $\beta < 0$,
  `errata_truncation_cap_counterexample`) and `iclr2023_conference.tex:686-687, 739-750`
  (`\label{eq:termthreemore}`, sign reversal in
  $I = \log \pi(x) - \log \pi(\phi_n(x)) = V(\phi_n(x)) - V(x)$ and
  $+\langle \nabla V, g_n \rangle$).
-/

public section

namespace Papers.arxiv_2210_00462

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Matrix InnerProductSpace

/-! ### Algorithm 1 Simplex Invariance, $\beta = 0$ Reduction, and Truncation Cap -/

section AlgorithmAndCap

/-- The uniform initialization `fun _ : Fin N ↦ (N : ℝ)⁻¹` in Algorithm 1 belongs to the
probability simplex whenever `0 < N`. -/
theorem initω_mem_stdSimplex {N : ℕ} (hN : 0 < N) :
    (fun _ : Fin N ↦ (N : ℝ)⁻¹) ∈
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin N) ↦ ⇑t.weights) := by
  rw [Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]
  refine ⟨fun _ ↦ by positivity, ?_⟩
  simp [hN.ne']

/-- Every entry of the uniform initialization in Algorithm 1 is strictly positive when `0 < N`. -/
theorem initω_pos {N : ℕ} (hN : 0 < N) (i : Fin N) : 0 < ((fun _ : Fin N ↦ (N : ℝ)⁻¹) i) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  exact inv_pos.mpr hN'

/-- One outer iteration of Algorithm 1 (`\label{alg:betasvgd}`) preserves membership of the
importance weights in `Convexity.StdSimplex`. -/
theorem betaSVGDStep_mem_stdSimplex {d N : ℕ}
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (k k_weight : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (β γ r τ : ℝ) (m g l : ℕ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {ω : Fin N → ℝ}
    (hω : ω ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin N) ↦ ⇑t.weights)) :
    (betaSVGDStep V k k_weight β γ r τ m g l (x, ω)).2 ∈
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin N) ↦ ⇑t.weights) := by
  rw [betaSVGDStep_def]; dsimp only
  split_ifs
  · exact iterate_mirrorDescentStep_mem_stdSimplex (steinMatrix V k_weight x) r (m + 1) hω
  · exact hω

/-- One outer iteration of Algorithm 1 (`\label{alg:betasvgd}`) preserves strict positivity of
simplex importance weights. -/
theorem betaSVGDStep_pos_of_pos {d N : ℕ}
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (k k_weight : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (β γ r τ : ℝ) (m g l : ℕ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {ω : Fin N → ℝ}
    (hω : ω ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin N) ↦ ⇑t.weights))
    (hpos : ∀ i, 0 < ω i) :
    ∀ i, 0 < (betaSVGDStep V k k_weight β γ r τ m g l (x, ω)).2 i := by
  rw [betaSVGDStep_def]; dsimp only
  split_ifs
  · exact iterate_mirrorDescentStep_pos_of_pos (steinMatrix V k_weight x) r (m + 1) hω hpos
  · exact hpos

/-- All iterates `l` of Algorithm 1 (`betaSVGDStates`) maintain probability-simplex weights
whenever `0 < N`. -/
theorem betaSVGDStates_mem_stdSimplex {d N : ℕ} (hN : 0 < N)
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (k k_weight : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (β γ r τ : ℝ) (m g : ℕ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) (l : ℕ) :
    (betaSVGDStates V k k_weight β γ r τ m g x₀ l).2 ∈
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin N) ↦ ⇑t.weights) := by
  induction l with
  | zero => rw [betaSVGDStates_zero]; exact initω_mem_stdSimplex hN
  | succ l ih =>
      rw [betaSVGDStates_succ]
      exact betaSVGDStep_mem_stdSimplex V k k_weight β γ r τ m g l _ ih

/-- All iterates `l` of Algorithm 1 (`betaSVGDStates`) maintain strictly positive simplex
weights whenever `0 < N`. -/
theorem betaSVGDStates_pos_of_pos {d N : ℕ} (hN : 0 < N)
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (k k_weight : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (β γ r τ : ℝ) (m g : ℕ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) (l : ℕ) :
    ∀ i, 0 < (betaSVGDStates V k k_weight β γ r τ m g x₀ l).2 i := by
  induction l with
  | zero => rw [betaSVGDStates_zero]; exact initω_pos hN
  | succ l ih =>
      rw [betaSVGDStates_succ]
      exact betaSVGDStep_pos_of_pos V k k_weight β γ r τ m g l _
        (betaSVGDStates_mem_stdSimplex hN V k k_weight β γ r τ m g x₀ l) ih

/-- At $\beta = 0$, one particle step of `betaSVGDStep` reduces to the unweighted traditional
SVGD update (`iclr2023_conference.tex:319`), independent of $\omega$ and `k_weight`. -/
theorem betaSVGDStep_beta_zero {d N : ℕ}
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (k k_weight : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ r τ : ℝ) (m g l : ℕ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (ω : Fin N → ℝ) :
    (betaSVGDStep V k k_weight 0 γ r τ m g l (x, ω)).1 = fun i ↦
      x i + γ • ∑ j : Fin N,
        (-(k (x i) (x j) • gradient V (x j)) + gradient (fun z ↦ k (x i) z) (x j)) := by
  ext i c
  rw [betaSVGDStep_def]; dsimp only
  rw [Real.rpow_zero, mul_one]

/-- At $\beta = 0$, the complete Algorithm 1 (`betaSVGDAlgorithm`) reverts to `(n + 1)` iterations
of the unweighted traditional SVGD particle update (`iclr2023_conference.tex:319`). -/
theorem betaSVGDAlgorithm_beta_zero {d N : ℕ}
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (k k_weight : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ r τ : ℝ) (n m g : ℕ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) :
    betaSVGDAlgorithm V k k_weight 0 γ r τ n m g x₀ =
      (fun x i ↦ x i + γ • ∑ j : Fin N,
        (-(k (x i) (x j) • gradient V (x j)) + gradient (fun z ↦ k (x i) z) (x j)))^[n + 1]
        x₀ := by
  let svgd : (Fin N → EuclideanSpace ℝ (Fin d)) → (Fin N → EuclideanSpace ℝ (Fin d)) :=
    fun x i ↦ x i + γ • ∑ j : Fin N,
      (-(k (x i) (x j) • gradient V (x j)) + gradient (fun z ↦ k (x i) z) (x j))
  have hloop : ∀ q : ℕ,
      (betaSVGDStates V k k_weight 0 γ r τ m g x₀ q).1 = svgd^[q] x₀ := by
    intro q
    induction q with
    | zero => simp [betaSVGDStates_zero]
    | succ q ih =>
        rw [betaSVGDStates_succ, ← Prod.mk.eta (p := betaSVGDStates V k k_weight 0 γ r τ m g x₀ q),
          betaSVGDStep_beta_zero, ih, Function.iterate_succ_apply']
  rw [betaSVGDAlgorithm_def]
  exact hloop (n + 1)

/-- Truncation cap identity for negative exponents (`iclr2023_conference.tex:377` corrected):
for $u > 0$, $\tau > 0$, and $\beta < 0$, $(\max(u, \tau))^\beta = \min(u^\beta, \tau^\beta)$
with threshold $M = \tau^\beta$. -/
theorem rpow_max_eq_min_rpow {u τ β : ℝ} (hu : 0 < u) (hτ : 0 < τ) (hβ : β < 0) :
    (max u τ) ^ β = min (u ^ β) (τ ^ β) := by
  rcases le_total u τ with h | h
  · rw [max_eq_right h, min_eq_right (Real.rpow_le_rpow_of_nonpos hu h hβ.le)]
  · rw [max_eq_left h, min_eq_left (Real.rpow_le_rpow_of_nonpos hτ h hβ.le)]

/-- Compiling counterexample refuting the threshold formula $M := 1/\tau^\beta$ printed in
`iclr2023_conference.tex:377`: for $\tau = 1/4$, $u = 1/16$, $\beta = -1/2$, we have
$\tau^\beta = 2$ and $(\max(u, \tau))^\beta = 2$, whereas $1/\tau^\beta = 1/2$ and
$\min(u^\beta, 1/\tau^\beta) = 1/2 \ne 2$. -/
theorem errata_truncation_cap_counterexample :
    let τ : ℝ := 1 / 4
    let u : ℝ := 1 / 16
    let β : ℝ := -1 / 2
    0 < τ ∧ 0 < u ∧ β < 0 ∧
      (max u τ) ^ β = 2 ∧ τ ^ β = 2 ∧ 1 / τ ^ β = 1 / 2 ∧
      (max u τ) ^ β ≠ min (u ^ β) (1 / τ ^ β) := by
  intro τ u β
  have hτ_eq : τ ^ β = 2 := by
    rw [show τ = ((2 : ℝ) ^ (2 : ℝ))⁻¹ by norm_num, Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity), ← Real.rpow_mul (by positivity)]
    norm_num [β]
  have hu_eq : u ^ β = 4 := by
    rw [show u = ((4 : ℝ) ^ (2 : ℝ))⁻¹ by norm_num, Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity), ← Real.rpow_mul (by positivity)]
    norm_num [β]
  have hmax : max u τ = τ := max_eq_right (by norm_num [u, τ])
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, hτ_eq, ?_, ?_⟩
  · rw [hmax, hτ_eq]
  · rw [hτ_eq]
  · rw [hmax, hτ_eq, hu_eq]; norm_num

end AlgorithmAndCap

/-! ### $L$-Smooth Gradient Lipschitz Bound and Taylor Remainder -/

section PotentialTaylor

/-- Operator norm of `fderiv ℝ (gradient V) x` equals the spectral norm `l2OpNorm` of
`hessianMatrix V x`. -/
theorem norm_fderiv_gradient_eq_l2OpNorm_hessian {d : ℕ}
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (gradient V) x‖ = l2OpNorm (hessianMatrix V x) := by
  rw [hessianMatrix_def, l2OpNorm_eq_norm_toEuclideanLin]
  congr 1
  apply ContinuousLinearMap.ext
  intro u
  apply PiLp.ext
  intro i
  rw [LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin_eq_toLin_orthonormal]
  have hmat :
      Matrix.toLin (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (jacobianMatrix (gradient V) x) =
        (fderiv ℝ (gradient V) x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
    rw [jacobianMatrix_def, Matrix.toLin_toMatrix]
  rw [hmat]
  rfl

/-- An $L$-smooth potential (`IsPotentialLSmooth V L`) has $L$-Lipschitz gradient. -/
theorem lipschitzWith_gradient_of_lSmooth {d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hV : IsPotentialLSmooth V L) :
    LipschitzWith L.toNNReal (gradient V) := by
  obtain ⟨hL0, hV_c2, hhess⟩ := (isPotentialLSmooth_def V L).mp hV
  have hgrad_c1 : ContDiff ℝ 1 (gradient V) := by
    rw [show gradient V = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ∘
      fderiv ℝ V from funext fun x ↦ (InnerProductSpace.toDual ℝ _).injective (by simp)]
    exact (InnerProductSpace.toDual ℝ _).symm.contDiff.comp (hV_c2.fderiv_right (by norm_num))
  rw [← lipschitzOnWith_univ]
  refine convex_univ.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
    (fun x _ ↦ (hgrad_c1.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
    fun x _ ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal L hL0,
    norm_fderiv_gradient_eq_l2OpNorm_hessian]
  exact hhess x

/-- Quadratic Taylor remainder bound for an $L$-smooth potential along a direction `v` and
step size `0 ≤ γ`:
$|V(x - \gamma v) - V(x) + \gamma \langle \nabla V(x), v \rangle| \le
\frac{L \gamma^2}{2} \|v\|^2$. -/
theorem abs_potential_sub_taylor_le_of_lSmooth {d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hV : IsPotentialLSmooth V L)
    (x v : EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : 0 ≤ γ) :
    |V (x - γ • v) - V x + γ * ⟪gradient V x, v⟫_ℝ| ≤ (L * γ ^ 2 / 2) * ‖v‖ ^ 2 := by
  obtain ⟨hL0, hV_c2, _⟩ := (isPotentialLSmooth_def V L).mp hV
  have hV_c1 : ContDiff ℝ 1 V := hV_c2.of_le (by norm_num)
  have hlip := lipschitzWith_gradient_of_lSmooth hV
  let φ : ℝ → ℝ := fun t ↦ V (x - t • v)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (-⟪gradient V (x - t • v), v⟫_ℝ) t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x - s • v) (-v) t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_sub x
    have hV_d := (hV_c1.differentiable one_ne_zero (x - t • v)).hasGradientAt.hasFDerivAt
    refine (hV_d.comp_hasDerivAt t hline).congr_deriv ?_
    simp
  have hderiv_cont : Continuous (fun t : ℝ ↦ -⟪gradient V (x - t • v), v⟫_ℝ) :=
    ((hlip.continuous.comp (continuous_const.sub (continuous_id.smul continuous_const))).inner
      continuous_const).neg
  have hftc : V (x - γ • v) - V x = ∫ t in (0 : ℝ)..γ, -⟪gradient V (x - t • v), v⟫_ℝ := by
    have h0 := (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hφ_deriv t)
      (hderiv_cont.intervalIntegrable 0 γ)).symm
    simpa [φ] using h0
  have hconst_int : γ * ⟪gradient V x, v⟫_ℝ = ∫ _t in (0 : ℝ)..γ, ⟪gradient V x, v⟫_ℝ := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hdiff_cont : Continuous (fun t : ℝ ↦ ⟪gradient V x - gradient V (x - t • v), v⟫_ℝ) :=
    ((continuous_const.sub (hlip.continuous.comp (continuous_const.sub
      (continuous_id.smul continuous_const)))).inner continuous_const)
  have hrem_eq : V (x - γ • v) - V x + γ * ⟪gradient V x, v⟫_ℝ =
      ∫ t in (0 : ℝ)..γ, ⟪gradient V x - gradient V (x - t • v), v⟫_ℝ := by
    rw [hftc, hconst_int, ← intervalIntegral.integral_add (hderiv_cont.intervalIntegrable 0 γ)
      intervalIntegrable_const]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [inner_sub_left]; ring
  rw [hrem_eq, ← Real.norm_eq_abs]
  have hnorm_le : ∀ t ∈ Ioc (0 : ℝ) γ,
      ‖⟪gradient V x - gradient V (x - t • v), v⟫_ℝ‖ ≤ (L * ‖v‖ ^ 2) * t := fun t ht ↦ by
    have hgrad_le : ‖gradient V x - gradient V (x - t • v)‖ ≤ L * (t * ‖v‖) := by
      have h1 := hlip.dist_le_mul x (x - t • v)
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL0, sub_sub_cancel, norm_smul,
        Real.norm_of_nonneg ht.1.le] at h1
      exact h1
    rw [Real.norm_eq_abs]
    calc |⟪gradient V x - gradient V (x - t • v), v⟫_ℝ|
        ≤ ‖gradient V x - gradient V (x - t • v)‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ ≤ (L * (t * ‖v‖)) * ‖v‖ := mul_le_mul_of_nonneg_right hgrad_le (norm_nonneg _)
      _ = (L * ‖v‖ ^ 2) * t := by ring
  have hbound_int : IntervalIntegrable (fun t : ℝ ↦ (L * ‖v‖ ^ 2) * t) volume 0 γ :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 γ
  have hle := intervalIntegral.norm_integral_le_of_norm_le hγ
    (Filter.Eventually.of_forall hnorm_le) hbound_int
  have hrhs : ∫ t in (0 : ℝ)..γ, (L * ‖v‖ ^ 2) * t = (L * γ ^ 2 / 2) * ‖v‖ ^ 2 := by
    have hid : ∫ t in (0 : ℝ)..γ, t = γ ^ 2 / 2 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by simp))
        (continuous_id.intervalIntegrable 0 γ)
      simpa using h
    rw [intervalIntegral.integral_const_mul, hid]
    ring
  exact hle.trans_eq hrhs

/-- Upper Taylor bound $V(x - \gamma v) - V(x) \le -\gamma \langle \nabla V(x), v\rangle +
\frac{L\gamma^2}{2}\|v\|^2$ for an $L$-smooth potential. -/
theorem potential_sub_taylor_le_of_lSmooth {d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hV : IsPotentialLSmooth V L)
    (x v : EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : 0 ≤ γ) :
    V (x - γ • v) - V x ≤ -γ * ⟪gradient V x, v⟫_ℝ + (L * γ ^ 2 / 2) * ‖v‖ ^ 2 := by
  linarith [(abs_le.1 (abs_potential_sub_taylor_le_of_lSmooth hV x v hγ)).2]

/-- Lower Taylor bound $-\gamma \langle \nabla V(x), v\rangle - \frac{L\gamma^2}{2}\|v\|^2 \le
V(x - \gamma v) - V(x)$ for an $L$-smooth potential. -/
theorem le_potential_sub_taylor_of_lSmooth {d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hV : IsPotentialLSmooth V L)
    (x v : EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : 0 ≤ γ) :
    -γ * ⟪gradient V x, v⟫_ℝ - (L * γ ^ 2 / 2) * ‖v‖ ^ 2 ≤ V (x - γ • v) - V x := by
  linarith [(abs_le.1 (abs_potential_sub_taylor_le_of_lSmooth hV x v hγ)).1]

end PotentialTaylor

/-! ### Rényi Normalization, Pullback Integrability, and Determinant Bounds -/

section DescentHelpers

/-- For $-1 < \beta < 0$ and smooth probability densities $\rho, \pi$, the normalizing integral
$\int (\rho/\pi)^\beta \rho\,dx$ satisfies $0 < \int (\rho/\pi)^\beta \rho \le 1$. -/
theorem rpow_ratio_mul_integral_pos_le_one {d : ℕ}
    {ρ π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π)
    {β : ℝ} (hβ_gt : -1 < β) (hβ_neg : β < 0) :
    0 < ∫ x, (ρ x / π x) ^ β * ρ x ∧ ∫ x, (ρ x / π x) ^ β * ρ x ≤ 1 := by
  have hint := integrable_rpow_ratio_mul_of_nonpos hρ hπ hβ_gt hβ_neg.le
  rw [← exp_mul_renyiDiv_densityMeasure hρ hπ hβ_gt hβ_neg.ne hint]
  exact ⟨Real.exp_pos _,
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hβ_neg.le ENNReal.toReal_nonneg)⟩

/-- Automatic AM-GM integrability of the pullback ratio
$(\rho(x) / (\pi(\phi(x)) |\det \mathrm{D}\phi(x)|))^\beta \rho(x)$ for $-1 < \beta < 0$ under
the contraction threshold. -/
theorem integrable_pullback_ratio_rpow_of_neg {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {ρ π : EuclideanSpace ℝ (Fin d) → ℝ} {β M B C γ : ℝ}
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π)
    (hH : IsKernelBoundedDeriv H₀ B)
    (hlog : Integrable (logRatioGrad ρ π) (densityMeasure ρ))
    (hw : HasTruncatedWeightGradBound ρ π β M C) (hM : 0 < M)
    (hγ : 0 ≤ γ)
    (hcontr : γ * ((C + M) * B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π)) < 1)
    (hβ_gt : -1 < β) (hβ_neg : β < 0) :
    let φ := popLimitMap (rkhsKernel H₀) ρ π β M γ
    Integrable (fun x ↦ (ρ x / (π (φ x) * |(fderiv ℝ φ x).det|)) ^ β * ρ x) := by
  intro φ
  have := hπ.isProbabilityMeasure
  let e := popLimitMapHomeomorph hρ hπ hH hlog hw hM hγ hcontr
  have he_eq : (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = φ :=
    funext fun x ↦ popLimitMapHomeomorph_apply hρ hπ hH hlog hw hM hγ hcontr x
  have he_lip : LipschitzWith
      (1 + γ * ((C + M) * B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π))).toNNReal e := by
    rw [he_eq]; exact lipschitzWith_popLimitMap hρ hπ hH hlog hw hM hγ
  have hae := det_fderiv_popLimitMap_pos_ae hρ hπ hH hlog hw hM hγ hcontr
  rw [ae_iff] at hae
  obtain ⟨N₀, hN₀_sub, hN₀_meas, hN₀_vol⟩ := exists_measurable_superset_of_null hae
  let S : Set (EuclideanSpace ℝ (Fin d)) := N₀ᶜ
  have hS_meas : MeasurableSet S := hN₀_meas.compl
  have hSc_vol : volume Sᶜ = 0 := by simpa [S] using hN₀_vol
  have hS_prop : ∀ x ∈ S, DifferentiableAt ℝ φ x ∧ 0 < (fderiv ℝ φ x).det := fun x hx ↦
    by_contra fun hnot ↦ hx (hN₀_sub hnot)
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ π (φ x) * |(fderiv ℝ φ x).det|
  have hq_meas : Measurable q :=
    (hπ.measurable.comp (he_eq ▸ e.continuous.measurable)).mul
      (continuous_abs.measurable.comp
        (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ φ)))
  have hq_nonneg : ∀ x, 0 ≤ q x := fun x ↦ mul_nonneg (hπ.pos _).le (abs_nonneg _)
  have himg_null : volume (e '' Sᶜ) = 0 :=
    he_lip.lipschitzOnWith.addHaar_image_eq_zero volume volume le_rfl hSc_vol
  have huniv_diff : (univ : Set (EuclideanSpace ℝ (Fin d))) \ (e '' S) ⊆ e '' Sᶜ := by
    rintro y ⟨_, hy⟩
    refine ⟨e.symm y, fun hmem ↦ hy ⟨e.symm y, hmem, e.apply_symm_apply y⟩, e.apply_symm_apply y⟩
  have hae_img : (e '' S : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume] univ := by
    rw [ae_eq_univ]
    exact measure_mono_null (fun y hy ↦ huniv_diff ⟨mem_univ y, hy⟩) himg_null
  have hchvar := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS_meas
    (fun x hx ↦ (he_eq ▸ (hS_prop x hx).1).hasFDerivAt.hasFDerivWithinAt)
    e.injective.injOn (g := fun y ↦ ENNReal.ofReal (π y))
  have hπ_univ : ∫⁻ y in (e '' S : Set (EuclideanSpace ℝ (Fin d))), ENNReal.ofReal (π y) = 1 := by
    rw [setLIntegral_congr hae_img, ← withDensity_apply _ MeasurableSet.univ,
      ← densityMeasure_def]
    exact measure_univ
  have hq_lint : ∫⁻ x, ENNReal.ofReal (q x) = 1 := by
    calc ∫⁻ x, ENNReal.ofReal (q x)
        = ∫⁻ x in S, ENNReal.ofReal (q x) :=
          ((setLIntegral_congr (ae_eq_univ.2 hSc_vol)).trans (setLIntegral_univ _)).symm
      _ = ∫⁻ x in S, ENNReal.ofReal |(fderiv ℝ e x).det| * ENNReal.ofReal (π (e x)) := by
          refine setLIntegral_congr_fun hS_meas fun x _ ↦ ?_
          rw [he_eq, ← ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
      _ = ∫⁻ y in (e '' S : Set (EuclideanSpace ℝ (Fin d))), ENNReal.ofReal (π y) := hchvar.symm
      _ = 1 := hπ_univ
  have hq_int : Integrable q volume := by
    refine ⟨hq_meas.aestronglyMeasurable, ?_⟩
    change ∫⁻ x, ‖q x‖ₑ ∂volume < ⊤
    simp_rw [Real.eNorm_eq_ofReal_abs, fun x ↦ abs_of_nonneg (hq_nonneg x), hq_lint]
    exact ENNReal.one_lt_top
  have hmeas : AEStronglyMeasurable (fun x ↦ (ρ x / q x) ^ β * ρ x) volume :=
    ((hρ.measurable.div hq_meas).pow_const β |>.mul hρ.measurable).aestronglyMeasurable
  refine (hρ.integrable.add hq_int).mono' hmeas ?_
  filter_upwards [det_fderiv_popLimitMap_pos_ae hρ hπ hH hlog hw hM hγ hcontr] with x hx
  have hqx : 0 < q x := mul_pos (hπ.pos _) (abs_pos.2 hx.2.ne')
  have hrx : 0 < ρ x := hρ.pos x
  have hnonneg : 0 ≤ (ρ x / q x) ^ β * ρ x :=
    mul_nonneg (Real.rpow_nonneg (div_pos hrx hqx).le _) hrx.le
  rw [Real.norm_of_nonneg hnonneg]
  by_cases hcmp : ρ x ≤ q x
  · have hpow : (ρ x / q x) ^ (β + 1) ≤ 1 :=
      Real.rpow_le_one (div_pos hrx hqx).le ((div_le_one hqx).2 hcmp) (by linarith)
    calc (ρ x / q x) ^ β * ρ x = (ρ x / q x) ^ (β + 1) * q x := by
          rw [Real.rpow_add (div_pos hrx hqx), Real.rpow_one]; field_simp [hqx.ne']
      _ ≤ 1 * q x := mul_le_mul_of_nonneg_right hpow hqx.le
      _ ≤ ρ x + q x := by linarith [hrx]
  · push Not at hcmp
    have hpow : (ρ x / q x) ^ β ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos ((one_le_div hqx).2 hcmp.le) hβ_neg.le
    calc (ρ x / q x) ^ β * ρ x ≤ 1 * ρ x := mul_le_mul_of_nonneg_right hpow hrx.le
      _ ≤ ρ x + q x := by linarith [hqx]

/-- Almost-everywhere Lemma 2 lower and upper bounds on
$-\log |\det \mathrm{D}\phi_n(x)|$ along $\phi_n = \mathrm{id} - \gamma g_n$
when $6 \gamma (C_5 + M) B \sqrt{I_{\mathrm{Stein}}(\rho \mid \pi)} \le 1$. -/
theorem ae_log_abs_det_fderiv_popLimitMap_bounds {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {ρ π : EuclideanSpace ℝ (Fin d) → ℝ} {β M B C5 γ : ℝ}
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π)
    (hH : IsKernelBoundedDeriv H₀ B)
    (hlog : Integrable (logRatioGrad ρ π) (densityMeasure ρ))
    (hw : HasTruncatedWeightGradBound ρ π β M C5) (hM : 0 < M)
    (hγ : 0 ≤ γ)
    (h6 : 6 * γ * (C5 + M) * B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π) ≤ 1) :
    let g := popLimitVecField (rkhsKernel H₀) ρ π β M
    let φ := popLimitMap (rkhsKernel H₀) ρ π β M γ
    let Kg := (C5 + M) * B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π)
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      frobeniusNorm (jacobianMatrix g x) ≤ Kg ∧
      γ * eucDiv g x - 5 * γ ^ 2 * Kg ^ 2 ≤ -Real.log |(fderiv ℝ φ x).det| ∧
      -Real.log |(fderiv ℝ φ x).det| ≤ γ * eucDiv g x + 5 * γ ^ 2 * Kg ^ 2 := by
  intro g φ Kg
  filter_upwards [ae_frobeniusNorm_jacobian_popLimitVecField_le hρ hπ hH hlog hw hM] with x hx
  rcases hx with ⟨hg_diff, hg_frob⟩
  let Bmat : Matrix (Fin d) (Fin d) ℝ := -jacobianMatrix g x
  have hB_frob : frobeniusNorm Bmat = frobeniusNorm (jacobianMatrix g x) := by
    simpa [Bmat, abs_neg, abs_one, one_mul] using frobeniusNorm_smul (-1 : ℝ) (jacobianMatrix g x)
  have hB_tr : Bmat.trace = -eucDiv g x := by
    simp [Bmat, Matrix.trace_neg, trace_jacobianMatrix]
  have h6B : 6 * γ * frobeniusNorm Bmat ≤ 1 := by
    rw [hB_frob]
    calc 6 * γ * frobeniusNorm (jacobianMatrix g x)
        ≤ 6 * γ * Kg := mul_le_mul_of_nonneg_left hg_frob (by positivity)
      _ = 6 * γ * (C5 + M) * B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π) := by
          dsimp [Kg]; ring
      _ ≤ 1 := h6
  have hdet_eq : (fderiv ℝ φ x).det = ((1 : Matrix (Fin d) (Fin d) ℝ) + γ • Bmat).det := by
    rw [ContinuousLinearMap.det, ← det_jacobianMatrix φ x, jacobianMatrix_popLimitMap hg_diff]
    simp [Bmat, g, sub_eq_add_neg, smul_neg]
  have hge := log_abs_det_one_add_smul_ge_of_le Bmat hγ h6B
  have hle := log_abs_det_one_add_smul_le_of_le_five Bmat hγ h6B
  rw [hB_tr, ← hdet_eq] at hge hle
  have hB_sq : frobeniusNorm Bmat ^ 2 ≤ Kg ^ 2 := by
    rw [hB_frob]
    exact pow_le_pow_left₀ (frobeniusNorm_nonneg _) hg_frob 2
  have h5_le : 5 * γ ^ 2 * frobeniusNorm Bmat ^ 2 ≤ 5 * γ ^ 2 * Kg ^ 2 :=
    mul_le_mul_of_nonneg_left hB_sq (by positivity)
  refine ⟨hg_frob, by linarith, by linarith⟩

/-- Almost-everywhere combined lower and upper bounds on
$I + II = \log(\pi(x)/\pi(\phi_n(x))) - \log |\det \mathrm{D}\phi_n(x)|$ along `popLimitMap`. -/
theorem ae_step_log_ratio_bounds {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {ρ π V : EuclideanSpace ℝ (Fin d) → ℝ} {c L β M B C5 γ : ℝ}
    (hc : 0 < c) (hV : IsPotentialLSmooth V L) (hπ_eq : ∀ x, π x = c * Real.exp (-V x))
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π)
    (hH : IsKernelBoundedDeriv H₀ B)
    (hlog : Integrable (logRatioGrad ρ π) (densityMeasure ρ))
    (hw : HasTruncatedWeightGradBound ρ π β M C5) (hM : 0 < M)
    (hγ : 0 ≤ γ)
    (h6 : 6 * γ * (C5 + M) * B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π) ≤ 1) :
    let g := popLimitVecField (rkhsKernel H₀) ρ π β M
    let φ := popLimitMap (rkhsKernel H₀) ρ π β M γ
    let I_S := steinFisherInfo (rkhsKernel H₀) ρ π
    let K₂ := ((L / 2) * M ^ 2 + 5 * (C5 + M) ^ 2) * B ^ 2 * I_S
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      γ * (-⟪gradient V x, g x⟫_ℝ + eucDiv g x) - γ ^ 2 * K₂ ≤
        Real.log (π x / π (φ x)) - Real.log |(fderiv ℝ φ x).det| ∧
      Real.log (π x / π (φ x)) - Real.log |(fderiv ℝ φ x).det| ≤
        γ * (-⟪gradient V x, g x⟫_ℝ + eucDiv g x) + γ ^ 2 * K₂ := by
  intro g φ I_S K₂
  have hB0 : 0 < B := ((isKernelBoundedDeriv_def H₀ B).mp hH).1
  have hlog_π_sub : ∀ x, Real.log (π x / π (φ x)) = V (φ x) - V x := fun x ↦ by
    rw [Real.log_div (hπ.pos x).ne' (hπ.pos (φ x)).ne', hπ_eq x, hπ_eq (φ x),
      Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_mul hc.ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp]
    ring
  have hI_bd : ∀ x,
      -γ * ⟪gradient V x, g x⟫_ℝ - (L * γ ^ 2 / 2) * (M ^ 2 * B ^ 2 * I_S) ≤ V (φ x) - V x ∧
      V (φ x) - V x ≤
      -γ * ⟪gradient V x, g x⟫_ℝ + (L * γ ^ 2 / 2) * (M ^ 2 * B ^ 2 * I_S) := fun x ↦ by
    have hg_sq : ‖g x‖ ^ 2 ≤ M ^ 2 * B ^ 2 * I_S := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_popLimitVecField_le (β := β) hρ hπ hH hlog hM x) 2
      have hI_nn := steinFisherInfo_nonneg hρ hH hlog
      rw [mul_pow, mul_pow, Real.sq_sqrt hI_nn] at h1
      exact h1.trans_eq (by ring)
    have hL_nonneg : 0 ≤ L * γ ^ 2 / 2 :=
      mul_nonneg (mul_nonneg ((isPotentialLSmooth_def V L).mp hV).1 (sq_nonneg γ)) (by norm_num)
    have hmul : (L * γ ^ 2 / 2) * ‖g x‖ ^ 2 ≤ (L * γ ^ 2 / 2) * (M ^ 2 * B ^ 2 * I_S) :=
      mul_le_mul_of_nonneg_left hg_sq hL_nonneg
    have hlo := le_potential_sub_taylor_of_lSmooth hV x (g x) hγ
    have hhi := potential_sub_taylor_le_of_lSmooth hV x (g x) hγ
    have hφx : φ x = x - γ • g x := popLimitMap_def (rkhsKernel H₀) ρ π β M γ x
    rw [hφx]
    exact ⟨by linarith, by linarith⟩
  filter_upwards [ae_log_abs_det_fderiv_popLimitMap_bounds hρ hπ hH hlog hw hM hγ h6] with x hx
  rcases hx with ⟨_, hII_lo, hII_hi⟩
  rcases hI_bd x with ⟨hI_lo, hI_hi⟩
  have hK₂_eq : (L * γ ^ 2 / 2) * (M ^ 2 * B ^ 2 * I_S) +
      5 * γ ^ 2 * ((C5 + M) * B * Real.sqrt I_S) ^ 2 = γ ^ 2 * K₂ := by
    have hI_nn := steinFisherInfo_nonneg hρ hH hlog
    rw [mul_pow, mul_pow, Real.sq_sqrt hI_nn]
    dsimp [K₂]; ring
  rw [hlog_π_sub x]
  refine ⟨by linarith, by linarith⟩

end DescentHelpers

/-! ### Proposition 1 (`\label{thm:main1}`) and Corollary 2 (`\label{cor:descentlemmacor1}`) -/

section Proposition1AndCorollary2

/-- **Proposition 1 (Descent Lemma)** (`\label{thm:main1}`, `\label{eq:descentlemma}`,
`iclr2023_conference.tex:424-440`): for $\beta \in (-1, 0)$ with
$I_{\mathrm{Stein}}(\rho_n \mid \pi) \ge 2\delta$ ($\delta > 0$) under Assumptions 1, 2, 4, and 5
and step-size bounds (428)–(430), the population-limit step $\rho_{n+1} = (\phi_n)_\# \rho_n$
satisfies
$$e^{\beta D_{\beta+1}(\rho_{n+1} \mid \pi)} - e^{\beta D_{\beta+1}(\rho_n \mid \pi)} \ge
-\beta(\beta+1)\gamma \left(\frac{1}{2} I_{\mathrm{Stein}}(\rho_n \mid \pi) - \delta\right).$$ -/
theorem betaSVGDPop_descent_lemma {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {ρ π V : EuclideanSpace ℝ (Fin d) → ℝ} {c L β M B C5 δ γ : ℝ}
    (hβ_gt : -1 < β) (hβ_neg : β < 0)
    (hδ : 0 < δ)
    (hI_ge : 2 * δ ≤ steinFisherInfo (rkhsKernel H₀) ρ π)
    (hc : 0 < c) (hV : IsPotentialLSmooth V L) (hπ_eq : ∀ x, π x = c * Real.exp (-V x))
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π)
    (hH : IsKernelBoundedDeriv H₀ B)
    (htrunc : HasTruncationApprox (rkhsKernel H₀) ρ π β δ M)
    (hw : HasTruncatedWeightGradBound ρ π β M C5)
    (hlog : Integrable (logRatioGrad ρ π) (densityMeasure ρ))
    (hint_wV : Integrable (fun x ↦ (ρ x / π x) ^ β * ρ x * ‖gradient V x‖))
    (hγ_pos : 0 < γ)
    (hγ1 : γ ≤ 1 / (6 * (C5 + M) * B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π)))
    (hγ2 : γ ≤ 2 * (β + 1) * (steinFisherInfo (rkhsKernel H₀) ρ π - δ) /
      (B ^ 2 * steinFisherInfo (rkhsKernel H₀) ρ π * (L * M ^ 2 + 10 * (C5 + M) ^ 2)))
    (hγ3 : γ ≤ (β + 1) / (B ^ 2 * (L * M ^ 2 + 10 * (C5 + M) ^ 2))) :
    let μ_next := popLimitPushforward (rkhsKernel H₀) ρ π β M γ
    Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
        μ_next (densityMeasure π)).toReal) -
      Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
        (densityMeasure ρ) (densityMeasure π)).toReal) ≥
      -β * (β + 1) * γ * ((1 / 2 : ℝ) * steinFisherInfo (rkhsKernel H₀) ρ π - δ) := by
  intro μ_next
  obtain ⟨hB0, _, _, _⟩ := (isKernelBoundedDeriv_def H₀ B).mp hH
  obtain ⟨hM, _⟩ := (hasTruncationApprox_def (rkhsKernel H₀) ρ π β δ M).mp htrunc
  obtain ⟨hC5, _⟩ := (hasTruncatedWeightGradBound_def ρ π β M C5).mp hw
  have hL0 : 0 ≤ L := ((isPotentialLSmooth_def V L).mp hV).1
  let I_S := steinFisherInfo (rkhsKernel H₀) ρ π
  have hI_pos : 0 < I_S := by change 0 < steinFisherInfo (rkhsKernel H₀) ρ π; linarith
  have h6 : 6 * γ * (C5 + M) * B * Real.sqrt I_S ≤ 1 := by
    have hden_pos : 0 < 6 * (C5 + M) * B * Real.sqrt I_S := by positivity
    calc 6 * γ * (C5 + M) * B * Real.sqrt I_S
        = γ * (6 * (C5 + M) * B * Real.sqrt I_S) := by ring
      _ ≤ (1 / (6 * (C5 + M) * B * Real.sqrt I_S)) *
            (6 * (C5 + M) * B * Real.sqrt I_S) :=
          mul_le_mul_of_nonneg_right hγ1 hden_pos.le
      _ = 1 := one_div_mul_cancel hden_pos.ne'
  have hcontr : γ * ((C5 + M) * B * Real.sqrt I_S) < 1 := by
    have hnonneg : 0 ≤ γ * ((C5 + M) * B * Real.sqrt I_S) := by positivity
    linarith [h6]
  let φ := popLimitMap (rkhsKernel H₀) ρ π β M γ
  let g := popLimitVecField (rkhsKernel H₀) ρ π β M
  have hV_c1 : ContDiff ℝ 1 V := ((isPotentialLSmooth_def V L).mp hV).2.1.of_le (by norm_num)
  have hint_w : Integrable (fun x ↦ (ρ x / π x) ^ β * ρ x) :=
    integrable_rpow_ratio_mul_of_nonpos hρ hπ hβ_gt hβ_neg.le
  have hπ_int := integrable_pullback_ratio_rpow_of_neg hρ hπ hH hlog hw hM hγ_pos.le
    hcontr hβ_gt hβ_neg
  have hcov := exp_mul_renyiDiv_popLimitMap_eq_of_neg hρ hπ hH hlog hw hM hγ_pos.le
    hcontr hβ_gt hβ_neg hπ_int
  have hμ_eq : μ_next = (densityMeasure ρ).map (popLimitMap (rkhsKernel H₀) ρ π β M γ) :=
    popLimitPushforward_def (rkhsKernel H₀) ρ π β M γ
  rw [hμ_eq, hcov]
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (ρ x / π x) ^ β * ρ x
  have hw_nn : ∀ x, 0 ≤ w x := fun x ↦
    mul_nonneg (Real.rpow_nonneg (div_pos (hρ.pos x) (hπ.pos x)).le _) (hρ.pos x).le
  have hw_meas : Measurable w :=
    ((hρ.measurable.div hπ.measurable).pow_const β).mul hρ.measurable
  let Z : ℝ := ∫ x, w x
  obtain ⟨hZ_pos, hZ_le⟩ := rpow_ratio_mul_integral_pos_le_one hρ hπ hβ_gt hβ_neg
  change 0 < Z at hZ_pos
  change Z ≤ 1 at hZ_le
  let f : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ β * (Real.log (π x / π (φ x)) - Real.log |(fderiv ℝ φ x).det|)
  let K₂ := ((L / 2) * M ^ 2 + 5 * (C5 + M) ^ 2) * B ^ 2 * I_S
  have hae_step := ae_step_log_ratio_bounds hc hV hπ_eq hρ hπ hH hlog hw hM hγ_pos.le h6
  have hae_f_hi : ∀ᵐ x ∂volume,
      β * (γ * (-⟪gradient V x, g x⟫_ℝ + eucDiv g x) + γ ^ 2 * K₂) ≤ f x := by
    filter_upwards [hae_step] with x hx
    exact mul_le_mul_of_nonpos_left hx.2 hβ_neg.le
  let Lg : ℝ := (C5 + M) * B * Real.sqrt I_S
  have hLg_nn : 0 ≤ Lg := by positivity
  have hg_lip : LipschitzWith Lg.toNNReal g :=
    lipschitzWith_popLimitVecField hρ hπ hH hlog hw hM
  have hf_meas : Measurable f := by
    let he := popLimitMapHomeomorph hρ hπ hH hlog hw hM hγ_pos.le hcontr
    have he_eq : (he : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = φ :=
      funext fun x ↦ popLimitMapHomeomorph_apply hρ hπ hH hlog hw hM hγ_pos.le hcontr x
    exact measurable_const.mul (((hπ.measurable.div (hπ.measurable.comp
      (he_eq ▸ he.continuous.measurable))).log).sub
        ((continuous_abs.measurable.comp (ContinuousLinearMap.continuous_det.measurable.comp
          (measurable_fderiv ℝ φ))).log))
  have hwf_int : Integrable (fun x ↦ w x * f x) := by
    let Mg : ℝ := M * B * Real.sqrt I_S
    have hMg_nn : 0 ≤ Mg := by positivity
    let C₁ : ℝ := |β| * (γ * Mg)
    let C₂ : ℝ := |β| * (γ * ((d : ℝ) * Lg) + γ ^ 2 * K₂)
    have hf_dom : ∀ᵐ x ∂volume, ‖w x * f x‖ ≤ C₁ * (w x * ‖gradient V x‖) + C₂ * w x := by
      filter_upwards [hae_step] with x hx
      have hdiv_le : |eucDiv g x| ≤ (d : ℝ) * Lg := by
        have htr : eucDiv g x = ∑ i : Fin d,
            fderiv ℝ g x (EuclideanSpace.basisFun (Fin d) ℝ i) i := by
          rw [← trace_jacobianMatrix, Matrix.trace]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.diag_apply, jacobianMatrix_apply]
        rw [htr]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i : Fin d, |fderiv ℝ g x (EuclideanSpace.basisFun (Fin d) ℝ i) i|
            ≤ ∑ _i : Fin d, Lg := Finset.sum_le_sum fun i _ ↦ by
              calc |fderiv ℝ g x (EuclideanSpace.basisFun (Fin d) ℝ i) i|
                  ≤ ‖fderiv ℝ g x (EuclideanSpace.basisFun (Fin d) ℝ i)‖ := by
                    simpa [Real.norm_eq_abs] using
                      PiLp.norm_apply_le (fderiv ℝ g x (EuclideanSpace.basisFun (Fin d) ℝ i)) i
                _ ≤ ‖fderiv ℝ g x‖ * ‖EuclideanSpace.basisFun (Fin d) ℝ i‖ :=
                    ContinuousLinearMap.le_opNorm _ _
                _ ≤ Lg * 1 := mul_le_mul ((norm_fderiv_le_of_lipschitz ℝ hg_lip).trans_eq
                    (Real.coe_toNNReal Lg hLg_nn))
                    (le_of_eq ((EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i))
                    (norm_nonneg _) hLg_nn
                _ = Lg := mul_one _
          _ = (d : ℝ) * Lg := by simp
      have hD_bd : |-⟪gradient V x, g x⟫_ℝ + eucDiv g x| ≤
          ‖gradient V x‖ * Mg + (d : ℝ) * Lg := by
        calc |-⟪gradient V x, g x⟫_ℝ + eucDiv g x|
            ≤ |-⟪gradient V x, g x⟫_ℝ| + |eucDiv g x| := abs_add_le _ _
          _ = |⟪gradient V x, g x⟫_ℝ| + |eucDiv g x| := by rw [abs_neg]
          _ ≤ ‖gradient V x‖ * ‖g x‖ + (d : ℝ) * Lg :=
              add_le_add (abs_real_inner_le_norm _ _) hdiv_le
          _ ≤ ‖gradient V x‖ * Mg + (d : ℝ) * Lg :=
              add_le_add (mul_le_mul_of_nonneg_left
                (norm_popLimitVecField_le (β := β) hρ hπ hH hlog hM x)
                (norm_nonneg _)) le_rfl
      have hII_abs : abs (Real.log (π x / π (φ x)) - Real.log |(fderiv ℝ φ x).det|) ≤
          γ * (‖gradient V x‖ * Mg + (d : ℝ) * Lg) + γ ^ 2 * K₂ := by
        rw [abs_le]
        have hK₂_nn : 0 ≤ γ ^ 2 * K₂ := by positivity
        have h1 : -(γ * (‖gradient V x‖ * Mg + (d : ℝ) * Lg) + γ ^ 2 * K₂) ≤
            γ * (-⟪gradient V x, g x⟫_ℝ + eucDiv g x) - γ ^ 2 * K₂ := by
          have := (abs_le.1 hD_bd).1
          nlinarith [hγ_pos.le]
        have h2 : γ * (-⟪gradient V x, g x⟫_ℝ + eucDiv g x) + γ ^ 2 * K₂ ≤
            γ * (‖gradient V x‖ * Mg + (d : ℝ) * Lg) + γ ^ 2 * K₂ := by
          have := (abs_le.1 hD_bd).2
          nlinarith [hγ_pos.le]
        exact ⟨h1.trans hx.1, hx.2.trans h2⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn x)]
      calc w x * |f x|
          = w x * (|β| * abs (Real.log (π x / π (φ x)) - Real.log |(fderiv ℝ φ x).det|)) := by
            simp only [f, abs_mul]
        _ ≤ w x * (|β| * (γ * (‖gradient V x‖ * Mg + (d : ℝ) * Lg) + γ ^ 2 * K₂)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hII_abs (abs_nonneg _)) (hw_nn x)
        _ = C₁ * (w x * ‖gradient V x‖) + C₂ * w x := by dsimp [C₁, C₂]; ring
    exact ((hint_wV.const_mul C₁).add (hint_w.const_mul C₂)).mono'
      (hw_meas.mul hf_meas).aestronglyMeasurable hf_dom
  have hwexp_eq : (fun x ↦ w x * Real.exp (f x)) =ᵐ[volume]
      fun x ↦ (ρ x / (π (φ x) * |(fderiv ℝ φ x).det|)) ^ β * ρ x := by
    filter_upwards [det_fderiv_popLimitMap_pos_ae hρ hπ hH hlog hw hM hγ_pos.le hcontr] with x hx
    have hdet_pos : 0 < |(fderiv ℝ φ x).det| := abs_pos.2 hx.2.ne'
    have hr1 : ρ x / (π (φ x) * |(fderiv ℝ φ x).det|) =
        (ρ x / π x) * (π x / (π (φ x) * |(fderiv ℝ φ x).det|)) := by
      field_simp [(hπ.pos x).ne', (hπ.pos (φ x)).ne', hdet_pos.ne']
    rw [hr1, Real.mul_rpow (div_pos (hρ.pos x) (hπ.pos x)).le
      (div_pos (hπ.pos x) (mul_pos (hπ.pos (φ x)) hdet_pos)).le,
      Real.rpow_def_of_pos (div_pos (hπ.pos x) (mul_pos (hπ.pos (φ x)) hdet_pos)), mul_comm]
    have hlog_eq : Real.log (π x / (π (φ x) * |(fderiv ℝ φ x).det|)) =
        Real.log (π x / π (φ x)) - Real.log |(fderiv ℝ φ x).det| := by
      rw [Real.log_div (hπ.pos x).ne' (mul_pos (hπ.pos (φ x)) hdet_pos).ne',
        Real.log_mul (hπ.pos (φ x)).ne' hdet_pos.ne',
        Real.log_div (hπ.pos x).ne' (hπ.pos (φ x)).ne']
      ring
    dsimp only [w, f]
    rw [hlog_eq]; ring
  have hwexp_int : Integrable (fun x ↦ w x * Real.exp (f x)) := hπ_int.congr hwexp_eq.symm
  let μ_w : Measure (EuclideanSpace ℝ (Fin d)) := densityMeasure w
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := ENNReal.ofReal Z⁻¹ • μ_w
  have hμw_univ : μ_w Set.univ = ENNReal.ofReal Z := by
    rw [show μ_w = densityMeasure w from rfl, densityMeasure_def,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint_w (ae_of_all _ hw_nn)]
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    change (ENNReal.ofReal Z⁻¹ • μ_w) Set.univ = 1
    rw [smul_apply, smul_eq_mul, hμw_univ, ← ENNReal.ofReal_mul (inv_pos.2 hZ_pos).le,
      inv_mul_cancel₀ hZ_pos.ne', ENNReal.ofReal_one]
  have hf_ν_int : Integrable f ν := by
    rw [integrable_smul_measure (ENNReal.ofReal_pos.2 (inv_pos.2 hZ_pos)).ne' ENNReal.ofReal_ne_top,
      integrable_densityMeasure_iff hw_meas hw_nn]
    simpa [smul_eq_mul] using hwf_int
  have hexpf_ν_int : Integrable (fun x ↦ Real.exp (f x)) ν := by
    rw [integrable_smul_measure (ENNReal.ofReal_pos.2 (inv_pos.2 hZ_pos)).ne' ENNReal.ofReal_ne_top,
      integrable_densityMeasure_iff hw_meas hw_nn]
    simpa [smul_eq_mul] using hwexp_int
  have hjensen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ ↦ mem_univ _) hf_ν_int hexpf_ν_int
  have hf_ν_eq : ∫ x, f x ∂ν = (∫ x, w x * f x) / Z := by
    rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.2 hZ_pos).le, smul_eq_mul,
      integral_densityMeasure hw_meas hw_nn]
    simp_rw [smul_eq_mul]; rw [div_eq_inv_mul]
  have hexpf_ν_eq : ∫ x, Real.exp (f x) ∂ν = (∫ x, w x * Real.exp (f x)) / Z := by
    rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.2 hZ_pos).le, smul_eq_mul,
      integral_densityMeasure hw_meas hw_nn]
    simp_rw [smul_eq_mul]; rw [div_eq_inv_mul]
  rw [hf_ν_eq, hexpf_ν_eq] at hjensen
  have hmain_eq :
      ∫ x, (ρ x / π x) ^ β * (Real.exp (β * (Real.log (π x / π (φ x)) -
        Real.log |(fderiv ℝ φ x).det|)) - 1) ∂(densityMeasure ρ) =
      (∫ x, w x * Real.exp (f x)) - Z := by
    rw [integral_densityMeasure hρ.measurable (fun x ↦ (hρ.pos x).le),
      ← integral_sub hwexp_int hint_w]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [w, f]; rw [smul_eq_mul]; ring
  have hibp := truncated_stein_ibp hc hV_c1 hπ_eq hρ hπ hH hw hM hlog hint_w hint_wV
  have hibp_le := truncated_stein_ibp_le hc hV_c1 hπ_eq hρ hπ hH hw htrunc hβ_gt.le hlog
    hint_w hint_wV
  let G : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -⟪gradient V x, g x⟫_ℝ + eucDiv g x
  have hG_w_int : Integrable (fun x ↦ w x * G x) := by
    have hi := (integrable_densityMeasure_iff hρ.measurable (fun x ↦ (hρ.pos x).le)).1 hibp.1
    refine hi.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [w, G]; rw [smul_eq_mul]; ring
  have hG_w_eq : ∫ x, w x * G x = ∫ x, (ρ x / π x) ^ β * G x ∂(densityMeasure ρ) := by
    rw [integral_densityMeasure hρ.measurable (fun x ↦ (hρ.pos x).le)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [w, G]; rw [smul_eq_mul]; ring
  have hwf_ge : (β * γ) * (∫ x, w x * G x) + (β * γ ^ 2 * K₂) * Z ≤ ∫ x, w x * f x := by
    have hint_rhs : Integrable (fun x ↦ (β * γ) * (w x * G x) + (β * γ ^ 2 * K₂) * w x) :=
      (hG_w_int.const_mul (β * γ)).add (hint_w.const_mul (β * γ ^ 2 * K₂))
    calc (β * γ) * (∫ x, w x * G x) + (β * γ ^ 2 * K₂) * Z
        = (β * γ) * (∫ x, w x * G x) + (β * γ ^ 2 * K₂) * (∫ x, w x) := rfl
      _ = ∫ x, ((β * γ) * (w x * G x) + (β * γ ^ 2 * K₂) * w x) := by
          rw [integral_add (hG_w_int.const_mul _) (hint_w.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ ∫ x, w x * f x := integral_mono_ae hint_rhs hwf_int (by
          filter_upwards [hae_f_hi] with x hx
          have h1 := mul_le_mul_of_nonneg_left hx (hw_nn x)
          exact h1.trans_eq' (by ring))
  have hwf_ge' : -β * (β + 1) * γ * (I_S - δ) + (β * γ ^ 2 * K₂) * Z ≤ ∫ x, w x * f x := by
    have hmul : -β * (β + 1) * γ * (I_S - δ) ≤ (β * γ) * (∫ x, w x * G x) := by
      rw [hG_w_eq]
      have h1 :=
        mul_le_mul_of_nonpos_left hibp_le (mul_nonpos_of_nonpos_of_nonneg hβ_neg.le hγ_pos.le)
      exact h1.trans_eq' (by ring)
    exact (add_le_add hmul le_rfl).trans hwf_ge
  let E : ℝ := (∫ x, w x * f x) / Z
  have hE_ge : (-β * (β + 1) * γ * (I_S - δ)) / Z + β * γ ^ 2 * K₂ ≤ E := by
    rw [div_add' _ _ _ hZ_pos.ne', div_le_div_iff_of_pos_right hZ_pos]
    exact hwf_ge'
  have hK₂_ge_bound1 : (-β) * γ ^ 2 * K₂ ≤ -β * (β + 1) * γ * (I_S - δ) := by
    let A := L * M ^ 2 + 10 * (C5 + M) ^ 2
    have hA_pos : 0 < A := by positivity
    have hden_pos : 0 < B ^ 2 * I_S * A := by positivity
    have hγ_K₂ : γ * K₂ ≤ (β + 1) * (I_S - δ) := by
      calc γ * K₂ = γ * (B ^ 2 * I_S * A / 2) := by dsimp [K₂, A]; ring
        _ ≤ (2 * (β + 1) * (I_S - δ) / (B ^ 2 * I_S * A)) * (B ^ 2 * I_S * A / 2) :=
            mul_le_mul_of_nonneg_right hγ2 (by positivity)
        _ = (β + 1) * (I_S - δ) := by field_simp [hden_pos.ne']
    have hnegβγ : 0 ≤ (-β) * γ := mul_nonneg (by linarith) hγ_pos.le
    calc (-β) * γ ^ 2 * K₂ = ((-β) * γ) * (γ * K₂) := by ring
      _ ≤ ((-β) * γ) * ((β + 1) * (I_S - δ)) := mul_le_mul_of_nonneg_left hγ_K₂ hnegβγ
      _ = -β * (β + 1) * γ * (I_S - δ) := by ring
  have hE_nonneg : 0 ≤ E := by
    have hdiv_ge : -β * (β + 1) * γ * (I_S - δ) ≤ (-β * (β + 1) * γ * (I_S - δ)) / Z := by
      rw [le_div_iff₀ hZ_pos]
      refine mul_le_of_le_one_right ?_ hZ_le
      have h1 : 0 ≤ -β := by linarith
      have h2 : 0 ≤ β + 1 := by linarith
      have h3 : 0 ≤ I_S - δ := by linarith
      positivity
    linarith [hE_ge, hK₂_ge_bound1]
  have hjensen_scaled : Z * (Real.exp E - 1) ≤ (∫ x, w x * Real.exp (f x)) - Z := by
    have h1 := mul_le_mul_of_nonneg_left hjensen hZ_pos.le
    rw [mul_div_cancel₀ _ hZ_pos.ne'] at h1
    change Z * Real.exp E ≤ ∫ x, w x * Real.exp (f x) at h1
    rw [mul_sub, mul_one]
    exact sub_le_sub_right h1 Z
  have hE_exp : Z * E ≤ Z * (Real.exp E - 1) := by
    have h1 : ∫ _t in (0 : ℝ)..E, (1 : ℝ) = E := by simp
    have h2 : ∫ t in (0 : ℝ)..E, Real.exp t = Real.exp E - 1 := by
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ Real.hasDerivAt_exp t) (Real.continuous_exp.intervalIntegrable 0 E)
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hE_nonneg
      intervalIntegrable_const (Real.continuous_exp.intervalIntegrable 0 E)
      fun t ht ↦ Real.one_le_exp ht.1
    rw [h1, h2] at hmono
    exact mul_le_mul_of_nonneg_left hmono hZ_pos.le
  have hZE_ge : -β * (β + 1) * γ * (I_S - δ) + Z * (β * γ ^ 2 * K₂) ≤ Z * E := by
    have h1 := mul_le_mul_of_nonneg_left hE_ge hZ_pos.le
    rw [mul_add, mul_div_cancel₀ _ hZ_pos.ne'] at h1
    exact h1
  have hZ_term_ge : β * γ ^ 2 * K₂ ≤ Z * (β * γ ^ 2 * K₂) := by
    have hK₂_nn : 0 ≤ K₂ := by dsimp [K₂]; positivity
    have hneg_term : β * γ ^ 2 * K₂ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hβ_neg.le (sq_nonneg γ)) hK₂_nn
    calc β * γ ^ 2 * K₂ = 1 * (β * γ ^ 2 * K₂) := (one_mul _).symm
      _ ≤ Z * (β * γ ^ 2 * K₂) := mul_le_mul_of_nonpos_right hZ_le hneg_term
  have hγ_K₂_half : γ * K₂ ≤ (β + 1) * I_S / 2 := by
    let A := L * M ^ 2 + 10 * (C5 + M) ^ 2
    have hA_pos : 0 < A := by positivity
    have hden_pos : 0 < B ^ 2 * A := by positivity
    calc γ * K₂ = (γ * (B ^ 2 * A)) * (I_S / 2) := by dsimp [K₂, A]; ring
      _ ≤ (((β + 1) / (B ^ 2 * A)) * (B ^ 2 * A)) * (I_S / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith [hI_pos])
          exact mul_le_mul_of_nonneg_right hγ3 hden_pos.le
      _ = (β + 1) * I_S / 2 := by field_simp [hden_pos.ne']
  have hquad_ge : β * (β + 1) * γ * (I_S / 2) ≤ β * γ ^ 2 * K₂ := by
    have hnegβγ : 0 ≤ (-β) * γ := mul_nonneg (by linarith) hγ_pos.le
    have h1 := mul_le_mul_of_nonneg_left hγ_K₂_half hnegβγ
    linarith
  rw [hmain_eq]
  calc -β * (β + 1) * γ * ((1 / 2 : ℝ) * I_S - δ)
      = -β * (β + 1) * γ * (I_S - δ) + β * (β + 1) * γ * (I_S / 2) := by ring
    _ ≤ -β * (β + 1) * γ * (I_S - δ) + β * γ ^ 2 * K₂ := add_le_add le_rfl hquad_ge
    _ ≤ -β * (β + 1) * γ * (I_S - δ) + Z * (β * γ ^ 2 * K₂) := add_le_add le_rfl hZ_term_ge
    _ ≤ Z * E := hZE_ge
    _ ≤ Z * (Real.exp E - 1) := hE_exp
    _ ≤ (∫ x, w x * Real.exp (f x)) - Z := hjensen_scaled

/-- **Corollary 2** (`\label{cor:descentlemmacor1}`, `iclr2023_conference.tex:447-452`): under
Assumptions 1–5 with uniform bounds `M, C5, C` and uniform step size `γ > 0`, after `N + 1`
iterations with `(N : ℝ) + 1 ≥ -2 / (β * (β + 1) * ε * γ)` (and hence also when
`(N : ℝ) ≥ -2 / (β * (β + 1) * ε * γ)`), at least one iterate satisfies
`steinFisherInfo (rkhsKernel H₀) (ρs i) π ≤ 3 * ε`. -/
theorem betaSVGDPop_iter_complexity {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {ρs : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {π V : EuclideanSpace ℝ (Fin d) → ℝ}
    {Ms C5s : ℕ → ℝ} {c L β M B C C5 ε γ : ℝ} {N : ℕ}
    (hβ_gt : -1 < β) (hβ_neg : β < 0)
    (hε : 0 < ε)
    (hc : 0 < c) (hV : IsPotentialLSmooth V L) (hπ_eq : ∀ x, π x = c * Real.exp (-V x))
    (hρs : ∀ i ≤ N, IsSmoothProbDensity (ρs i)) (hπ : IsSmoothProbDensity π)
    (hH : IsKernelBoundedDeriv H₀ B)
    (hC : HasUniformSteinFisherBound (rkhsKernel H₀) ρs π N C)
    (hM_pos : 0 < M) (hC5_nn : 0 ≤ C5)
    (hMs_le : ∀ i ≤ N, Ms i ≤ M)
    (hC5s_le : ∀ i ≤ N, C5s i ≤ C5)
    (htrunc : ∀ i ≤ N, HasTruncationApprox (rkhsKernel H₀) (ρs i) π β ε (Ms i))
    (hw : ∀ i ≤ N, HasTruncatedWeightGradBound (ρs i) π β (Ms i) (C5s i))
    (hlog : ∀ i ≤ N, Integrable (logRatioGrad (ρs i) π) (densityMeasure (ρs i)))
    (hint_wV : ∀ i ≤ N, Integrable (fun x ↦ (ρs i x / π x) ^ β * ρs i x * ‖gradient V x‖))
    (hstep : ∀ i ≤ N, densityMeasure (ρs (i + 1)) =
      popLimitPushforward (rkhsKernel H₀) (ρs i) π β (Ms i) γ)
    (hγ_pos : 0 < γ)
    (hγ1 : γ ≤ 1 / (6 * (C5 + M) * B * C))
    (hγ3 : γ ≤ (β + 1) / (B ^ 2 * (L * M ^ 2 + 10 * (C5 + M) ^ 2)))
    (hN : -2 / (β * (β + 1) * ε * γ) ≤ (N : ℝ) + 1) :
    ∃ i ≤ N, steinFisherInfo (rkhsKernel H₀) (ρs i) π ≤ 3 * ε := by
  by_contra hnone
  push Not at hnone
  have hI_ge : ∀ i ≤ N, 2 * ε ≤ steinFisherInfo (rkhsKernel H₀) (ρs i) π := fun i hi ↦ by
    linarith [hnone i hi]
  obtain ⟨hB0, _, _, _⟩ := (isKernelBoundedDeriv_def H₀ B).mp hH
  obtain ⟨hC0, hC_bd⟩ := (hasUniformSteinFisherBound_def (rkhsKernel H₀) ρs π N C).mp hC
  have hL0 : 0 ≤ L := ((isPotentialLSmooth_def V L).mp hV).1
  have hnegβ_pos : 0 < -β := by linarith
  have hβ1_pos : 0 < β + 1 := by linarith
  let D : ℕ → ℝ := fun i ↦
    Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
      (densityMeasure (ρs i)) (densityMeasure π)).toReal)
  have hstep_dec : ∀ i ≤ N, -β * (β + 1) * γ *
      ((1 / 2 : ℝ) * steinFisherInfo (rkhsKernel H₀) (ρs i) π - ε) ≤ D (i + 1) - D i := by
    intro i hi
    have hMi_pos : 0 < Ms i := ((hasTruncationApprox_def _ _ _ _ _ _).mp (htrunc i hi)).1
    have hC5i_nn : 0 ≤ C5s i := ((hasTruncatedWeightGradBound_def _ _ _ _ _).mp (hw i hi)).1
    have hIi_pos : 0 < steinFisherInfo (rkhsKernel H₀) (ρs i) π := by linarith [hI_ge i hi]
    have hγ1_i : γ ≤ 1 / (6 * (C5s i + Ms i) * B *
        Real.sqrt (steinFisherInfo (rkhsKernel H₀) (ρs i) π)) := by
      refine hγ1.trans (one_div_le_one_div_of_le (by positivity) ?_)
      have h1 : C5s i + Ms i ≤ C5 + M := add_le_add (hC5s_le i hi) (hMs_le i hi)
      have h2 := hC_bd i hi
      gcongr
    have hγ3_i : γ ≤ (β + 1) / (B ^ 2 * (L * (Ms i) ^ 2 + 10 * (C5s i + Ms i) ^ 2)) := by
      refine hγ3.trans (div_le_div_of_nonneg_left hβ1_pos.le (by positivity) ?_)
      have h1 : (Ms i) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hMi_pos.le (hMs_le i hi) 2
      have h2 : (C5s i + Ms i) ^ 2 ≤ (C5 + M) ^ 2 :=
        pow_le_pow_left₀ (add_nonneg hC5i_nn hMi_pos.le)
          (add_le_add (hC5s_le i hi) (hMs_le i hi)) 2
      gcongr
    have hγ2_i : γ ≤ 2 * (β + 1) * (steinFisherInfo (rkhsKernel H₀) (ρs i) π - ε) /
        (B ^ 2 * steinFisherInfo (rkhsKernel H₀) (ρs i) π *
          (L * (Ms i) ^ 2 + 10 * (C5s i + Ms i) ^ 2)) := by
      have hratio : 1 ≤ 2 * (steinFisherInfo (rkhsKernel H₀) (ρs i) π - ε) /
          steinFisherInfo (rkhsKernel H₀) (ρs i) π := by
        rw [le_div_iff₀ hIi_pos]; linarith [hI_ge i hi]
      have hlem : (β + 1) / (B ^ 2 * (L * (Ms i) ^ 2 + 10 * (C5s i + Ms i) ^ 2)) ≤
          2 * (β + 1) * (steinFisherInfo (rkhsKernel H₀) (ρs i) π - ε) /
            (B ^ 2 * steinFisherInfo (rkhsKernel H₀) (ρs i) π *
              (L * (Ms i) ^ 2 + 10 * (C5s i + Ms i) ^ 2)) := by
        have heq : 2 * (β + 1) * (steinFisherInfo (rkhsKernel H₀) (ρs i) π - ε) /
            (B ^ 2 * steinFisherInfo (rkhsKernel H₀) (ρs i) π *
              (L * (Ms i) ^ 2 + 10 * (C5s i + Ms i) ^ 2)) =
            (2 * (steinFisherInfo (rkhsKernel H₀) (ρs i) π - ε) /
              steinFisherInfo (rkhsKernel H₀) (ρs i) π) *
            ((β + 1) / (B ^ 2 * (L * (Ms i) ^ 2 + 10 * (C5s i + Ms i) ^ 2))) := by
          have hden1 : B ^ 2 * (L * (Ms i) ^ 2 + 10 * (C5s i + Ms i) ^ 2) ≠ 0 := by positivity
          field_simp [hIi_pos.ne', hden1]
        rw [heq]
        exact le_mul_of_one_le_left (div_nonneg hβ1_pos.le (by positivity)) hratio
      exact hγ3_i.trans hlem
    have hprop1 := betaSVGDPop_descent_lemma hβ_gt hβ_neg hε (hI_ge i hi) hc hV hπ_eq (hρs i hi)
      hπ hH (htrunc i hi) (hw i hi) (hlog i hi) (hint_wV i hi) hγ_pos hγ1_i hγ2_i hγ3_i
    change -β * (β + 1) * γ * ((1 / 2 : ℝ) * steinFisherInfo (rkhsKernel H₀) (ρs i) π - ε) ≤
      Real.exp (β * (InformationTheory.renyiDiv (ENNReal.ofReal (β + 1))
        (popLimitPushforward (rkhsKernel H₀) (ρs i) π β (Ms i) γ) (densityMeasure π)).toReal) -
      D i at hprop1
    rwa [← hstep i hi] at hprop1
  have hmul_pos : 0 < -β * (β + 1) * γ := mul_pos (mul_pos hnegβ_pos hβ1_pos) hγ_pos
  have hterm_ge : ∀ i ≤ N, -β * (β + 1) * γ * ((1 / 2 : ℝ) * ε) ≤ D (i + 1) - D i := by
    intro i hi
    have hI_diff :
        (1 / 2 : ℝ) * ε < (1 / 2 : ℝ) * steinFisherInfo (rkhsKernel H₀) (ρs i) π - ε := by
      linarith [hnone i hi]
    exact (mul_le_mul_of_nonneg_left hI_diff.le hmul_pos.le).trans (hstep_dec i hi)
  have hsum_ge : ∑ i ∈ Finset.range (N + 1), (-β * (β + 1) * γ * ((1 / 2 : ℝ) * ε)) ≤
      ∑ i ∈ Finset.range (N + 1), (D (i + 1) - D i) :=
    Finset.sum_le_sum fun i hi ↦ hterm_ge i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have htele : ∑ i ∈ Finset.range (N + 1), (D (i + 1) - D i) = D (N + 1) - D 0 :=
    Finset.sum_range_sub D (N + 1)
  have hDN_nonneg : 0 ≤ D (N + 1) := (Real.exp_pos _).le
  have hD0_le : D 0 ≤ 1 := by
    have h0 := rpow_ratio_mul_integral_pos_le_one (hρs 0 (Nat.zero_le N)) hπ hβ_gt hβ_neg
    have hint0 := integrable_rpow_ratio_mul_of_nonpos (hρs 0 (Nat.zero_le N)) hπ hβ_gt hβ_neg.le
    dsimp only [D]
    rw [exp_mul_renyiDiv_densityMeasure (hρs 0 (Nat.zero_le N)) hπ hβ_gt hβ_neg.ne hint0]
    exact h0.2
  have hdiff_lt : D (N + 1) - D 0 < D (N + 1) := by
    linarith [Real.exp_pos (β * (InformationTheory.renyiDiv
      (ENNReal.ofReal (β + 1)) (densityMeasure (ρs 0)) (densityMeasure π)).toReal)]
  have hstrict_term : ∃ i ∈ Finset.range (N + 1),
      -β * (β + 1) * γ * ((1 / 2 : ℝ) * ε) < D (i + 1) - D i := by
    refine ⟨0, Finset.mem_range.2 (Nat.succ_pos N), ?_⟩
    have hI_diff :
        (1 / 2 : ℝ) * ε < (1 / 2 : ℝ) * steinFisherInfo (rkhsKernel H₀) (ρs 0) π - ε := by
      linarith [hnone 0 (Nat.zero_le N)]
    exact (mul_lt_mul_of_pos_left hI_diff hmul_pos).trans_le (hstep_dec 0 (Nat.zero_le N))
  have hsum_lt : ∑ i ∈ Finset.range (N + 1), (-β * (β + 1) * γ * ((1 / 2 : ℝ) * ε)) <
      D (N + 1) - D 0 := by
    rw [← htele]
    exact Finset.sum_lt_sum (fun i hi ↦ hterm_ge i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      hstrict_term
  have hD_gap : D (N + 1) - D 0 ≤ 1 := by
    have hD_neg : -D 0 ≤ 0 := neg_nonpos.mpr (Real.exp_pos _).le
    linarith [show D (N + 1) ≤ 1 from by
      dsimp only [D]
      exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hβ_neg.le ENNReal.toReal_nonneg)]
  have hsum_val : ∑ _i ∈ Finset.range (N + 1), (-β * (β + 1) * γ * ((1 / 2 : ℝ) * ε)) =
      ((N : ℝ) + 1) * (-β * (β + 1) * γ * ((1 / 2 : ℝ) * ε)) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hge_one : 1 ≤ ((N : ℝ) + 1) * (-β * (β + 1) * γ * ((1 / 2 : ℝ) * ε)) := by
    have hneg_pos : 0 < -(β * (β + 1) * ε * γ) / 2 := by
      rw [show -(β * (β + 1) * ε * γ) / 2 = (-β) * (β + 1) * ε * γ / 2 by ring]
      positivity
    have hN_mul : 1 ≤ ((N : ℝ) + 1) * (-(β * (β + 1) * ε * γ) / 2) := by
      calc (1 : ℝ) = (-2 / (β * (β + 1) * ε * γ)) * (-(β * (β + 1) * ε * γ) / 2) := by
            field_simp [hβ_neg.ne, hβ1_pos.ne', hε.ne', hγ_pos.ne']
        _ ≤ ((N : ℝ) + 1) * (-(β * (β + 1) * ε * γ) / 2) :=
            mul_le_mul_of_nonneg_right hN hneg_pos.le
    exact hN_mul.trans_eq (by ring)
  rw [hsum_val] at hsum_lt
  linarith

end Proposition1AndCorollary2

end Papers.arxiv_2210_00462
