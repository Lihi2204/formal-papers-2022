module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Black, Ehsan Arabi, Dimitra
   Panagou, "Fixed-Time Parameter Adaptation for Safe Control Synthesis", arXiv:2204.10453 (v2),
   https://arxiv.org/abs/2204.10453. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10453.AdaptationBounds

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Perturbed Dynamics and Regression Schemes

This module formalizes under standard Lean axioms the perturbed control-affine dynamics, perturbed
rate-measurement residual, perturbed state-predictor Duhamel representation and auxiliary-error
bound, and the perturbed linear regression condition (`Assumption 6`) from Section 4.1 of Black,
Arabi, and Panagou, *Fixed-Time Parameter Adaptation for Safe Control Synthesis*
(`arXiv:2204.10453v1`).

## Main declarations

- **Perturbed dynamics and rate measurements**: `perturbedUncertainField`,
  `rateMeasurementVec_perturbed_eq`.
- **Perturbed state predictor**: `hasDerivWithinAt_predictorObsError_perturbed`,
  `hasDerivWithinAt_predictorAuxError_perturbed`, `predictorAuxError_perturbed_eq_integral`,
  `norm_predictorAuxError_perturbed_le`.
- **Perturbed regression assumption**: `IsPerturbedRegression`,
  `isPerturbedRegression_rateMeasurements`, `isPerturbedRegression_statePredictor`,
  `isPerturbedRegression_statePredictor_const`,
  `isPerturbedRegression_statePredictor_nonvacuous`.

## Source correspondence

- Source file: `root.tex`:
  - Section `\label{sec: Robust Adaptive Safety}` (`\eqref{eq.perturbed_nonlinear_system}`–
    `\label{ass: robust MV}`, lines 688–747, and Remark 3, lines 622–624):
    `perturbedUncertainField`, `rateMeasurementVec_perturbed_eq`,
    `hasDerivWithinAt_predictorAuxError_perturbed`, `predictorAuxError_perturbed_eq_integral`,
    `norm_predictorAuxError_perturbed_le`, `IsPerturbedRegression`,
    `isPerturbedRegression_rateMeasurements`, `isPerturbedRegression_statePredictor`,
    `isPerturbedRegression_statePredictor_const`,
    `isPerturbedRegression_statePredictor_nonvacuous`.

## Formalization notes

- In Section 4.1 (`root.tex` lines 697–718) and Remark 3 (`root.tex` lines 622–624), the state
  predictor initializes $W(0) = 0$, so $\mathcal{N}(W(0)) = \mathbb{R}^p$ whereas any nonzero
  regressor has $\mathcal{N}(\Delta(x(0))) \subsetneq \mathbb{R}^p$; accordingly,
  `isPerturbedRegression_statePredictor` formulates the predictor regression on the warm-up-shifted
  horizon $[T_w, \infty)$ ($T_w \ge 0$, instantiated for $T_w > 0$ on nonzero regressors in
  `isPerturbedRegression_statePredictor_const` and
  `isPerturbedRegression_statePredictor_nonvacuous`).
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped ComplexOrder Matrix Matrix.Norms.Elementwise NNReal

namespace Papers.arxiv_2204_10453

/-! ## Perturbed System, Rate Measurements, State Predictor, and Perturbed Regression -/

section PerturbedSystemAndPredictor

private lemma isBounded_comp_of_continuous {n : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    {F : Euc n → Y} (hF : Continuous F) {x : ℝ → Euc n} (hx : Bornology.IsBounded (x '' Ici 0)) :
    Bornology.IsBounded ((fun t ↦ F (x t)) '' Ici 0) :=
  ((Metric.isCompact_of_isClosed_isBounded isClosed_closure hx.closure).image
    hF).isBounded.subset fun _ ⟨t, ht, hxt⟩ ↦ hxt ▸ ⟨x t, subset_closure ⟨t, ht, rfl⟩, rfl⟩

private lemma integral_exp_decay {ke t : ℝ} (hke : ke ≠ 0) :
    ∫ s in (0 : ℝ)..t, Real.exp (-ke * (t - s)) = (1 - Real.exp (-ke * t)) / ke := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun τ ↦ Real.exp (-ke * (t - τ)) / ke) (Real.exp (-ke * (t - s))) s :=
    fun s _ ↦ by
      have hlin : HasDerivAt (fun τ : ℝ ↦ -ke * (t - τ)) ke s := by
        convert ((hasDerivAt_id s).const_sub t).const_mul (-ke) using 1
        · ext τ; simp
        · ring
      convert (hlin.exp).div_const ke using 1; field_simp [hke]
  have hcont : ContinuousOn (fun s ↦ Real.exp (-ke * (t - s))) (Set.uIcc 0 t) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
  simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]; ring

/-- Perturbed control-affine vector field
$f(x) + g(x) u + \Delta(x) \theta^* + d(x, t)$ subject to an additive disturbance $d$. -/
noncomputable def perturbedUncertainField {n m p : ℕ} (f : Euc n → Euc n)
    (g : Euc n → Matrix (Fin n) (Fin m) ℝ) (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ)
    (u : Euc m) (θStar : Euc p) (d : Euc n → ℝ → Euc n) (x : Euc n) (t : ℝ) : Euc n :=
  uncertainField f g Δ u θStar x + d x t

/-- Definitional equality for `perturbedUncertainField`. -/
theorem perturbedUncertainField_def {n m p : ℕ} (f : Euc n → Euc n)
    (g : Euc n → Matrix (Fin n) (Fin m) ℝ) (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ)
    (u : Euc m) (θStar : Euc p) (d : Euc n → ℝ → Euc n) (x : Euc n) (t : ℝ) :
    perturbedUncertainField f g Δ u θStar d x t = uncertainField f g Δ u θStar x + d x t := rfl

/-- Along solutions of the perturbed dynamics
$\dot{x}(t) = f(x(t)) + g(x(t))u(t) + \Delta(x(t))\theta^* + d(x(t), t)$, the rate-measurement
residual satisfies $v(t) = \Delta(x(t))\tilde{\theta}(t) + d(x(t), t)$. -/
theorem rateMeasurementVec_perturbed_eq {n m p : ℕ} {f : Euc n → Euc n}
    {g : Euc n → Matrix (Fin n) (Fin m) ℝ} {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ}
    {x xDot : ℝ → Euc n} {u : ℝ → Euc m} {θStar : Euc p} {θHat : ℝ → Euc p}
    {d : Euc n → ℝ → Euc n} {t : ℝ}
    (hode : xDot t = perturbedUncertainField f g Δ (u t) θStar d (x t) t) :
    rateMeasurementVec f g Δ x xDot u θHat t =
      (Δ (x t)).toEuclideanLin (paramError θStar (θHat t)) + d (x t) t := by
  rw [rateMeasurementVec_def, hode, perturbedUncertainField_def, uncertainField_def,
    paramError_def, map_sub]; abel

/-- Observation-error derivative
$\dot{e} = \Delta(x)\tilde{\theta} + d(x, t) - k_e e - W\dot{\hat{\theta}}$
along the perturbed state and predictor dynamics. -/
theorem hasDerivWithinAt_predictorObsError_perturbed {n m p : ℕ} {f : Euc n → Euc n}
    {g : Euc n → Matrix (Fin n) (Fin m) ℝ} {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ}
    {x z : ℝ → Euc n} {u : ℝ → Euc m} {W : ℝ → Matrix (Fin n) (Fin p) ℝ}
    {θStar : Euc p} {θHat θHatDot : ℝ → Euc p} {d : Euc n → ℝ → Euc n} {ke t : ℝ} {s : Set ℝ}
    (hx : HasDerivWithinAt x (perturbedUncertainField f g Δ (u t) θStar d (x t) t) s t)
    (hz : HasDerivWithinAt z (f (x t) + (g (x t)).toEuclideanLin (u t) +
      (Δ (x t)).toEuclideanLin (θHat t) + ke • (x t - z t) +
      (W t).toEuclideanLin (θHatDot t)) s t) :
    HasDerivWithinAt (predictorObsError x z)
      ((Δ (x t)).toEuclideanLin (paramError θStar (θHat t)) + d (x t) t -
        ke • predictorObsError x z t - (W t).toEuclideanLin (θHatDot t)) s t := by
  refine (hx.sub hz).congr_deriv ?_
  rw [perturbedUncertainField_def, uncertainField_def, predictorObsError_def, paramError_def,
    map_sub]; abel

private noncomputable def matrixEntryCLM {q p : ℕ} (i : Fin q) (j : Fin p) :
    Matrix (Fin q) (Fin p) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := (fun M ↦ M i j)
      map_add' := (fun _ _ ↦ rfl)
      map_smul' := (fun _ _ ↦ rfl) } 1
    (fun M ↦ by change ‖M i j‖ ≤ 1 * ‖M‖; rw [one_mul]; exact Matrix.norm_apply_le_norm M)

private lemma toEuclideanLin_eq_sum_single {q p : ℕ} (M : Matrix (Fin q) (Fin p) ℝ) (u : Euc p) :
    M.toEuclideanLin u =
      ∑ i : Fin q, (∑ j : Fin p, M i j * u.ofLp j) • (EuclideanSpace.single i 1 : Euc q) := by
  apply WithLp.ofLp_injective 2; ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, PiLp.ofLp_single, Pi.single_apply]
  rw [Finset.sum_eq_single i] <;> simp +contextual [eq_comm]

private lemma hasDerivWithinAt_toEuclideanLin_mul {q p : ℕ}
    {W : ℝ → Matrix (Fin q) (Fin p) ℝ} {W' : Matrix (Fin q) (Fin p) ℝ}
    {w : ℝ → Euc p} {w' : Euc p} {s : Set ℝ} {t : ℝ}
    (hW : HasDerivWithinAt W W' s t) (hw : HasDerivWithinAt w w' s t) :
    HasDerivWithinAt (fun τ ↦ (W τ).toEuclideanLin (w τ))
      (W'.toEuclideanLin (w t) + (W t).toEuclideanLin w') s t := by
  have hfun : (fun τ ↦ (W τ).toEuclideanLin (w τ)) = fun τ ↦
      ∑ i : Fin q, (∑ j : Fin p, W τ i j * (w τ).ofLp j) • (EuclideanSpace.single i 1 : Euc q) :=
    funext fun τ ↦ toEuclideanLin_eq_sum_single (W τ) (w τ)
  rw [hfun]
  have hd : HasDerivWithinAt
      (fun τ ↦ ∑ i : Fin q, (∑ j : Fin p, W τ i j * (w τ).ofLp j) •
        (EuclideanSpace.single i 1 : Euc q))
      (∑ i : Fin q, (∑ j : Fin p, (W' i j * (w t).ofLp j + W t i j * w'.ofLp j)) •
        (EuclideanSpace.single i 1 : Euc q)) s t := by
    refine HasDerivWithinAt.fun_sum fun i _ ↦ ?_
    refine (HasDerivWithinAt.fun_sum fun j _ ↦ ?_).smul_const (EuclideanSpace.single i 1)
    have h1 : HasDerivWithinAt (fun y ↦ W y i j) (W' i j) s t :=
      (matrixEntryCLM i j).hasFDerivAt.comp_hasDerivWithinAt t hW
    have h2 : HasDerivWithinAt (fun y ↦ (w y).ofLp j) (w'.ofLp j) s t :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivWithinAt t hw
    exact h1.mul h2
  refine hd.congr_deriv ?_
  rw [toEuclideanLin_eq_sum_single W' (w t), toEuclideanLin_eq_sum_single (W t) w',
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_add_distrib, add_smul]

private lemma continuousOn_finset_sum_fun {ι X E : Type*} [TopologicalSpace X]
    [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E}
    {t : Set X} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x by
      ext x; rw [Finset.sum_insert ha]]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Auxiliary-residual derivative $\dot{\xi}(t) = -k_e \xi(t) + d(x(t), t)$ along the perturbed
state, predictor, filter, and parameter-estimate trajectories. -/
theorem hasDerivWithinAt_predictorAuxError_perturbed {n m p : ℕ} {f : Euc n → Euc n}
    {g : Euc n → Matrix (Fin n) (Fin m) ℝ} {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ}
    {x z : ℝ → Euc n} {u : ℝ → Euc m} {W : ℝ → Matrix (Fin n) (Fin p) ℝ}
    {θStar : Euc p} {θHat θHatDot : ℝ → Euc p} {d : Euc n → ℝ → Euc n} {ke t : ℝ}
    (hx : HasDerivWithinAt x (perturbedUncertainField f g Δ (u t) θStar d (x t) t) (Ici t) t)
    (hz : HasDerivWithinAt z (f (x t) + (g (x t)).toEuclideanLin (u t) +
      (Δ (x t)).toEuclideanLin (θHat t) + ke • (x t - z t) +
      (W t).toEuclideanLin (θHatDot t)) (Ici t) t)
    (hW : HasDerivWithinAt W (-ke • W t + Δ (x t)) (Ici t) t)
    (hθHat : HasDerivWithinAt θHat (θHatDot t) (Ici t) t) :
    HasDerivWithinAt (predictorAuxError x z W θStar θHat)
      (-ke • predictorAuxError x z W θStar θHat t + d (x t) t) (Ici t) t := by
  have he := hasDerivWithinAt_predictorObsError_perturbed hx hz
  have hWθ := hasDerivWithinAt_toEuclideanLin_mul hW (hasDerivWithinAt_paramError θStar hθHat)
  refine (he.sub hWθ).congr_deriv ?_
  have hlin : (-ke • W t + Δ (x t)).toEuclideanLin (paramError θStar (θHat t)) =
      -(ke • (W t).toEuclideanLin (paramError θStar (θHat t))) +
        (Δ (x t)).toEuclideanLin (paramError θStar (θHat t)) := by
    apply WithLp.ofLp_injective 2; simp [Matrix.toLpLin_apply]
  rw [hlin, map_neg, predictorAuxError_def, neg_smul, smul_sub]; abel

/-- Duhamel integral representation
$\xi(t) = e^{-k_e t}\,\xi(0) + \int_0^t e^{-k_e(t - s)}\,d(x(s), s)\,\mathrm{d}s$
for the perturbed state-predictor auxiliary residual $\xi$. -/
theorem predictorAuxError_perturbed_eq_integral {n p : ℕ} {x z : ℝ → Euc n}
    {W : ℝ → Matrix (Fin n) (Fin p) ℝ} {θStar : Euc p} {θHat : ℝ → Euc p}
    {d : Euc n → ℝ → Euc n} {ke t : ℝ} (ht : 0 ≤ t)
    (hξ_cont : ContinuousOn (predictorAuxError x z W θStar θHat) (Ici 0))
    (hd_cont : ContinuousOn (fun s ↦ d (x s) s) (Ici 0))
    (hξ_deriv : ∀ s ≥ 0, HasDerivWithinAt (predictorAuxError x z W θStar θHat)
      (-ke • predictorAuxError x z W θStar θHat s + d (x s) s) (Ici s) s) :
    predictorAuxError x z W θStar θHat t =
      Real.exp (-ke * t) • predictorAuxError x z W θStar θHat 0 +
        ∫ s in (0 : ℝ)..t, Real.exp (-ke * (t - s)) • d (x s) s := by
  set ξ := predictorAuxError x z W θStar θHat
  let F : ℝ → Euc n := fun s ↦ Real.exp (ke * s) • ξ s
  let F' : ℝ → Euc n := fun s ↦ Real.exp (ke * s) • d (x s) s
  have hF_cont : ContinuousOn F (Icc 0 t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
      (hξ_cont.mono Icc_subset_Ici_self)
  have hF'_cont : ContinuousOn F' (Set.uIcc 0 t) := by
    rw [Set.uIcc_of_le ht]
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
      (hd_cont.mono Icc_subset_Ici_self)
  have hF_deriv : ∀ s ∈ Ioo 0 t, HasDerivWithinAt F (F' s) (Ioi s) s := fun s hs ↦ by
    have hexp : HasDerivWithinAt (fun τ ↦ Real.exp (ke * τ))
        (Real.exp (ke * s) * ke) (Ici s) s :=
      ((((hasDerivAt_id s).const_mul ke).exp).hasDerivWithinAt).congr_deriv (by simp)
    refine ((hexp.smul (hξ_deriv s hs.1.le)).congr_deriv ?_).mono Ioi_subset_Ici_self
    dsimp only [F']
    rw [smul_add, smul_smul, mul_neg, neg_smul, add_right_comm]; abel
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hF_cont hF_deriv
    hF'_cont.intervalIntegrable
  dsimp only [F] at hftc
  rw [mul_zero, Real.exp_zero, one_smul] at hftc
  have hsum : Real.exp (ke * t) • ξ t = ξ 0 + ∫ s in (0 : ℝ)..t, F' s :=
    sub_eq_iff_eq_add'.mp hftc.symm
  have hpull : Real.exp (-ke * t) • ∫ s in (0 : ℝ)..t, F' s =
      ∫ s in (0 : ℝ)..t, Real.exp (-ke * (t - s)) • d (x s) s := by
    rw [← intervalIntegral.integral_smul]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      dsimp only [F']; rw [smul_smul, ← Real.exp_add]; congr 2; ring
  calc ξ t = Real.exp (-ke * t) • (Real.exp (ke * t) • ξ t) := by
        rw [smul_smul, ← Real.exp_add, show -ke * t + ke * t = 0 by ring, Real.exp_zero, one_smul]
    _ = Real.exp (-ke * t) • (ξ 0 + ∫ s in (0 : ℝ)..t, F' s) := by rw [hsum]
    _ = Real.exp (-ke * t) • ξ 0 +
          ∫ s in (0 : ℝ)..t, Real.exp (-ke * (t - s)) • d (x s) s := by rw [smul_add, hpull]

/-- Under matched predictor initial conditions $z(0) = x(0)$, $W(0) = 0$, $k_e > 0$, and disturbance
bound $\|d(x(s), s)\| \le \Upsilon$ on $[0, t]$, the auxiliary error satisfies
$\|\xi(t)\| \le \Upsilon / k_e$ and $e(t) = W(t)\tilde{\theta}(t) + \xi(t)$. -/
theorem norm_predictorAuxError_perturbed_le {n p : ℕ} {x z : ℝ → Euc n}
    {W : ℝ → Matrix (Fin n) (Fin p) ℝ} {θStar : Euc p} {θHat : ℝ → Euc p}
    {d : Euc n → ℝ → Euc n} {ke Υ t : ℝ}
    (hke : 0 < ke) (ht : 0 ≤ t) (hz0 : z 0 = x 0) (hW0 : W 0 = 0)
    (hξ_cont : ContinuousOn (predictorAuxError x z W θStar θHat) (Ici 0))
    (hd_cont : ContinuousOn (fun s ↦ d (x s) s) (Ici 0))
    (hξ_deriv : ∀ s ≥ 0, HasDerivWithinAt (predictorAuxError x z W θStar θHat)
      (-ke • predictorAuxError x z W θStar θHat s + d (x s) s) (Ici s) s)
    (hd_bound : ∀ s ∈ Icc 0 t, ‖d (x s) s‖ ≤ Υ) :
    ‖predictorAuxError x z W θStar θHat t‖ ≤ Υ / ke ∧
      predictorObsError x z t =
        (W t).toEuclideanLin (paramError θStar (θHat t)) +
          predictorAuxError x z W θStar θHat t := by
  have hΥ_nn : 0 ≤ Υ := (norm_nonneg _).trans (hd_bound 0 ⟨le_rfl, ht⟩)
  have hξ0 : predictorAuxError x z W θStar θHat 0 = 0 := by
    simp [predictorAuxError_def, predictorObsError_def, hz0, hW0]
  have hsol := predictorAuxError_perturbed_eq_integral ht hξ_cont hd_cont hξ_deriv
  rw [hξ0, smul_zero, zero_add] at hsol
  refine ⟨?_, by rw [predictorAuxError_def]; abel⟩
  rw [hsol]
  have hcont_int : ContinuousOn (fun s ↦ ‖Real.exp (-ke * (t - s)) • d (x s) s‖) (Icc 0 t) :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
      continuous_id))).continuousOn.smul (hd_cont.mono Icc_subset_Ici_self)).norm
  have hcont_maj : ContinuousOn (fun s ↦ Real.exp (-ke * (t - s)) * Υ) (Icc 0 t) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
      continuous_id))).continuousOn.mul continuousOn_const
  calc ‖∫ s in (0 : ℝ)..t, Real.exp (-ke * (t - s)) • d (x s) s‖
      ≤ ∫ s in (0 : ℝ)..t, ‖Real.exp (-ke * (t - s)) • d (x s) s‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht
    _ ≤ ∫ s in (0 : ℝ)..t, Real.exp (-ke * (t - s)) * Υ := by
        refine intervalIntegral.integral_mono_on ht
          (hcont_int.intervalIntegrable_of_Icc ht)
          (hcont_maj.intervalIntegrable_of_Icc ht) fun s hs ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (hd_bound s hs) (Real.exp_pos _).le
    _ = ((1 - Real.exp (-ke * t)) / ke) * Υ := by
        rw [intervalIntegral.integral_mul_const, integral_exp_decay hke.ne']
    _ ≤ Υ / ke := by
        have h1 : 1 - Real.exp (-ke * t) ≤ 1 := by linarith [Real.exp_pos (-ke * t)]
        exact (mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hke).mpr h1) hΥ_nn).trans_eq
          (one_div_mul_eq_div ke Υ)

/-- Perturbed linear regression assumption on $(M, v, \delta)$ with disturbance bound $\Upsilon > 0$
relative to $\Delta \circ x$: $M(t)\tilde{\theta}(t) = v(t) - \delta(t)$, $\Upsilon > 0$ with
$\|\delta(t)\| \le \Upsilon$, $(v, M)$ bounded on $[0, \infty)$ when $x$ is bounded, and
$\mathcal{N}(M(t)) = \mathcal{N}(\Delta(x(t)))$ for all $t \ge 0$. -/
def IsPerturbedRegression {n q p : ℕ} (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ)
    (x : ℝ → Euc n) (M : ℝ → Matrix (Fin q) (Fin p) ℝ) (v δ : ℝ → Euc q)
    (θStar : Euc p) (θHat : ℝ → Euc p) (Υ : ℝ) : Prop :=
  (∀ t ≥ 0, (M t).toEuclideanLin (paramError θStar (θHat t)) = v t - δ t) ∧
    (0 < Υ ∧ ∀ t ≥ 0, ‖δ t‖ ≤ Υ) ∧
    ((Bornology.IsBounded (x '' Ici 0) →
      Bornology.IsBounded (v '' Ici 0) ∧ Bornology.IsBounded (M '' Ici 0)) ∧
      ∀ t ≥ 0, nullSpace (M t) = nullSpace (Δ (x t)))

/-- Definitional equality for `IsPerturbedRegression`. -/
theorem isPerturbedRegression_def {n q p : ℕ} (Δ : Euc n → Matrix (Fin n) (Fin p) ℝ)
    (x : ℝ → Euc n) (M : ℝ → Matrix (Fin q) (Fin p) ℝ) (v δ : ℝ → Euc q)
    (θStar : Euc p) (θHat : ℝ → Euc p) (Υ : ℝ) :
    IsPerturbedRegression Δ x M v δ θStar θHat Υ =
      ((∀ t ≥ 0, (M t).toEuclideanLin (paramError θStar (θHat t)) = v t - δ t) ∧
        (0 < Υ ∧ ∀ t ≥ 0, ‖δ t‖ ≤ Υ) ∧
        ((Bornology.IsBounded (x '' Ici 0) →
          Bornology.IsBounded (v '' Ici 0) ∧ Bornology.IsBounded (M '' Ici 0)) ∧
          ∀ t ≥ 0, nullSpace (M t) = nullSpace (Δ (x t)))) := rfl

@[simp, grind =]
theorem isPerturbedRegression_iff {n q p : ℕ} {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ}
    {x : ℝ → Euc n} {M : ℝ → Matrix (Fin q) (Fin p) ℝ} {v δ : ℝ → Euc q}
    {θStar : Euc p} {θHat : ℝ → Euc p} {Υ : ℝ} :
    IsPerturbedRegression Δ x M v δ θStar θHat Υ ↔
      (∀ t ≥ 0, (M t).toEuclideanLin (paramError θStar (θHat t)) = v t - δ t) ∧
        (0 < Υ ∧ ∀ t ≥ 0, ‖δ t‖ ≤ Υ) ∧
        ((Bornology.IsBounded (x '' Ici 0) →
          Bornology.IsBounded (v '' Ici 0) ∧ Bornology.IsBounded (M '' Ici 0)) ∧
          ∀ t ≥ 0, nullSpace (M t) = nullSpace (Δ (x t))) := Iff.rfl

/-- Perturbed rate measurements $M(t) = \Delta(x(t))$,
$v(t) = \dot{x}(t) - f(x(t)) - g(x(t))u(t) - \Delta(x(t))\hat{\theta}(t)$, and
$\delta(t) = d(x(t), t)$ satisfy `IsPerturbedRegression`. -/
theorem isPerturbedRegression_rateMeasurements {n m p : ℕ} {f : Euc n → Euc n}
    {g : Euc n → Matrix (Fin n) (Fin m) ℝ} {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ}
    {x xDot : ℝ → Euc n} {u : ℝ → Euc m} {θStar : Euc p} {θHat : ℝ → Euc p}
    {d : Euc n → ℝ → Euc n} {Υ : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hΔ : Continuous Δ)
    (hode : ∀ t ≥ 0, xDot t = perturbedUncertainField f g Δ (u t) θStar d (x t) t)
    (hΥ : 0 < Υ) (hd_bound : ∀ t ≥ 0, ‖d (x t) t‖ ≤ Υ)
    (hxDot : Bornology.IsBounded (x '' Ici 0) → Bornology.IsBounded (xDot '' Ici 0))
    (hu : Bornology.IsBounded (x '' Ici 0) → Bornology.IsBounded (u '' Ici 0))
    (hθHat : Bornology.IsBounded (x '' Ici 0) → Bornology.IsBounded (θHat '' Ici 0)) :
    IsPerturbedRegression Δ x (fun t ↦ Δ (x t))
      (rateMeasurementVec f g Δ x xDot u θHat) (fun t ↦ d (x t) t) θStar θHat Υ := by
  refine ⟨fun t ht ↦ ?_, ⟨hΥ, hd_bound⟩, fun hx ↦
    ⟨isBounded_rateMeasurementVec hf hg hΔ hx (hxDot hx) (hu hx) (hθHat hx),
      isBounded_comp_of_continuous hΔ hx⟩, fun _ _ ↦ rfl⟩
  rw [rateMeasurementVec_perturbed_eq (hode t ht), add_sub_cancel_right]

private lemma norm_toEuclideanLin_le {q p : ℕ} (M : Matrix (Fin q) (Fin p) ℝ) (w : Euc p) :
    ‖M.toEuclideanLin w‖ ≤ (q : ℝ) * (p : ℝ) * ‖M‖ * ‖w‖ := by
  rw [toEuclideanLin_eq_sum_single]
  refine (norm_sum_le Finset.univ _).trans ?_
  have hsingle : ∀ i : Fin q, ‖(EuclideanSpace.single i 1 : Euc q)‖ ≤ 1 := fun i ↦ by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ k : Fin q, ‖(EuclideanSpace.single i (1 : ℝ) : Euc q).ofLp k‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single i] <;> simp +contextual
    rw [hsum, Real.sqrt_one]
  have hrow : ∀ i : Fin q,
      ‖(∑ j : Fin p, M i j * w.ofLp j) • (EuclideanSpace.single i 1 : Euc q)‖ ≤
        (p : ℝ) * (‖M‖ * ‖w‖) := fun i ↦ by
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left (hsingle i) (norm_nonneg _)).trans ?_
    rw [mul_one, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j : Fin p, |M i j * w.ofLp j|
        ≤ ∑ _ : Fin p, ‖M‖ * ‖w‖ := Finset.sum_le_sum fun j _ ↦ by
          have hij : |M i j| ≤ ‖M‖ := by
            simpa [Real.norm_eq_abs] using (Matrix.norm_apply_le_norm M : ‖M i j‖ ≤ ‖M‖)
          have hwj : |w.ofLp j| ≤ ‖w‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w j
          rw [abs_mul]
          exact mul_le_mul hij hwj (abs_nonneg _) (norm_nonneg M)
      _ = (p : ℝ) * (‖M‖ * ‖w‖) := by simp
  calc ∑ i : Fin q, ‖(∑ j : Fin p, M i j * w.ofLp j) • (EuclideanSpace.single i 1 : Euc q)‖
      ≤ ∑ _ : Fin q, (p : ℝ) * (‖M‖ * ‖w‖) := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (q : ℝ) * (p : ℝ) * ‖M‖ * ‖w‖ := by simp; ring

/-- Perturbed state predictor on the post-warm-up horizon $[T_w, \infty)$ ($T_w \ge 0$):
$M(\tau) = W(T_w + \tau)$, $v(\tau) = e(T_w + \tau) = x(T_w + \tau) - z(T_w + \tau)$, and
$\delta(\tau) = \xi(T_w + \tau)$ satisfy `IsPerturbedRegression` relative to
$\tau \mapsto x(T_w + \tau)$ with perturbation bound $\Upsilon / k_e$ whenever $z(0) = x(0)$,
$W(0) = 0$, $k_e > 0$, $\hat{\theta}(T_w + \cdot)$ is bounded when $x(T_w + \cdot)$ is bounded, and
$\mathcal{N}(W(T_w + \tau)) = \mathcal{N}(\Delta(x(T_w + \tau)))$ for $\tau \ge 0$. -/
theorem isPerturbedRegression_statePredictor {n m p : ℕ} {f : Euc n → Euc n}
    {g : Euc n → Matrix (Fin n) (Fin m) ℝ} {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ}
    {x z : ℝ → Euc n} {u : ℝ → Euc m} {W : ℝ → Matrix (Fin n) (Fin p) ℝ}
    {θStar : Euc p} {θHat θHatDot : ℝ → Euc p} {d : Euc n → ℝ → Euc n} {ke Υ Tw : ℝ}
    (hTw : 0 ≤ Tw) (hke : 0 < ke) (hΥ : 0 < Υ) (hΔ : Continuous Δ)
    (hx_cont : ContinuousOn x (Ici 0)) (hz_cont : ContinuousOn z (Ici 0))
    (hW_cont : ContinuousOn W (Ici 0)) (hθHat_cont : ContinuousOn θHat (Ici 0))
    (hd_cont : ContinuousOn (fun s ↦ d (x s) s) (Ici 0))
    (hz0 : z 0 = x 0) (hW0 : W 0 = 0)
    (hx : ∀ t ≥ 0, HasDerivWithinAt x (perturbedUncertainField f g Δ (u t) θStar d (x t) t)
      (Ici t) t)
    (hz : ∀ t ≥ 0, HasDerivWithinAt z (f (x t) + (g (x t)).toEuclideanLin (u t) +
      (Δ (x t)).toEuclideanLin (θHat t) + ke • (x t - z t) +
      (W t).toEuclideanLin (θHatDot t)) (Ici t) t)
    (hW : ∀ t ≥ 0, HasDerivWithinAt W (-ke • W t + Δ (x t)) (Ici t) t)
    (hθHat : ∀ t ≥ 0, HasDerivWithinAt θHat (θHatDot t) (Ici t) t)
    (hd_bound : ∀ t ≥ 0, ‖d (x t) t‖ ≤ Υ)
    (hθHat_bdd : Bornology.IsBounded ((fun τ ↦ x (Tw + τ)) '' Ici 0) →
      Bornology.IsBounded ((fun τ ↦ θHat (Tw + τ)) '' Ici 0))
    (hnullW : ∀ τ ≥ 0, nullSpace (W (Tw + τ)) = nullSpace (Δ (x (Tw + τ)))) :
    IsPerturbedRegression Δ (fun τ ↦ x (Tw + τ)) (fun τ ↦ W (Tw + τ))
      (fun τ ↦ predictorObsError x z (Tw + τ))
      (fun τ ↦ predictorAuxError x z W θStar θHat (Tw + τ))
      θStar (fun τ ↦ θHat (Tw + τ)) (Υ / ke) := by
  let _ := Matrix.normedAddCommGroup (m := Fin n) (n := Fin p) (α := ℝ)
  let _ := Matrix.normedSpace (R := ℝ) (m := Fin n) (n := Fin p) (α := ℝ)
  have hξ_cont : ContinuousOn (predictorAuxError x z W θStar θHat) (Ici 0) := by
    have hrew : predictorAuxError x z W θStar θHat = fun t ↦ (x t - z t) -
        ∑ i : Fin n, (∑ j : Fin p, W t i j * (θStar - θHat t).ofLp j) •
          (EuclideanSpace.single i 1 : Euc n) := by
      ext t k
      simp only [predictorAuxError_def, predictorObsError_def, paramError_def,
        toEuclideanLin_eq_sum_single]
    rw [hrew]
    refine (hx_cont.sub hz_cont).sub
      (continuousOn_finset_sum_fun (Finset.univ : Finset (Fin n)) fun i _ ↦ ?_)
    have hscalar : ContinuousOn (fun t ↦ ∑ j : Fin p, W t i j * (θStar - θHat t).ofLp j)
        (Ici 0) :=
      continuousOn_finset_sum_fun (Finset.univ : Finset (Fin p)) fun j _ ↦ by
        have h1 : ContinuousOn (fun t ↦ W t i j) (Ici 0) :=
          (matrixEntryCLM i j).continuous.comp_continuousOn hW_cont
        have h2 : ContinuousOn (fun t ↦ (θStar - θHat t).ofLp j) (Ici 0) :=
          (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn
            (continuousOn_const.sub hθHat_cont)
        exact h1.mul h2
    exact hscalar.smul (continuousOn_const (c := (EuclideanSpace.single i 1 : Euc n)))
  have hξ_deriv : ∀ s ≥ 0, HasDerivWithinAt (predictorAuxError x z W θStar θHat)
      (-ke • predictorAuxError x z W θStar θHat s + d (x s) s) (Ici s) s := fun s hs ↦
    hasDerivWithinAt_predictorAuxError_perturbed (hx s hs) (hz s hs) (hW s hs) (hθHat s hs)
  have hξ_le : ∀ τ ≥ 0, ‖predictorAuxError x z W θStar θHat (Tw + τ)‖ ≤ Υ / ke := fun τ hτ ↦
    (norm_predictorAuxError_perturbed_le hke (add_nonneg hTw hτ) hz0 hW0 hξ_cont hd_cont hξ_deriv
      (fun s hs ↦ hd_bound s hs.1)).1
  refine ⟨fun τ _ ↦ by dsimp only; rw [predictorAuxError_def]; abel,
    ⟨div_pos hΥ hke, hξ_le⟩, fun hx_shift ↦ ?_, hnullW⟩
  have hx_all : Bornology.IsBounded (x '' Ici 0) := by
    have hx_init : Bornology.IsBounded (x '' Icc 0 Tw) :=
      (isCompact_Icc.image_of_continuousOn (hx_cont.mono Icc_subset_Ici_self)).isBounded
    refine (hx_init.union hx_shift).subset ?_
    rintro _ ⟨t, ht, rfl⟩
    rcases le_or_gt t Tw with htTw | htTw
    · exact Or.inl ⟨t, ⟨ht, htTw⟩, rfl⟩
    · exact Or.inr ⟨t - Tw, sub_nonneg.mpr htTw.le, by dsimp only; rw [add_sub_cancel]⟩
  have hW_shift : Bornology.IsBounded ((fun τ ↦ W (Tw + τ)) '' Ici 0) :=
    (isBounded_predictorFilter hke hΔ hx_cont hW_cont hW0 hW hx_all).subset fun _ ⟨τ, hτ, hWτ⟩ ↦
      hWτ ▸ ⟨Tw + τ, add_nonneg hTw hτ, rfl⟩
  refine ⟨?_, hW_shift⟩
  obtain ⟨R_W, hRW⟩ := hW_shift.subset_closedBall 0
  obtain ⟨R_θ, hRθ⟩ := (hθHat_bdd hx_shift).subset_closedBall 0
  set C := (n : ℝ) * (p : ℝ) * max R_W 0 * (‖θStar‖ + max R_θ 0) + Υ / ke
  refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨C, ?_⟩
  rintro _ ⟨τ, hτ, rfl⟩
  rw [mem_closedBall_zero_iff]
  have he_eq : predictorObsError x z (Tw + τ) =
      (W (Tw + τ)).toEuclideanLin (paramError θStar (θHat (Tw + τ))) +
        predictorAuxError x z W θStar θHat (Tw + τ) := by
    rw [predictorAuxError_def]; abel
  have hW_le : ‖W (Tw + τ)‖ ≤ max R_W 0 :=
    (mem_closedBall_zero_iff.mp (hRW ⟨τ, hτ, rfl⟩)).trans (le_max_left _ _)
  have hθ_le : ‖paramError θStar (θHat (Tw + τ))‖ ≤ ‖θStar‖ + max R_θ 0 := by
    rw [paramError_def]
    exact (norm_sub_le θStar (θHat (Tw + τ))).trans
      (add_le_add_right ((mem_closedBall_zero_iff.mp (hRθ ⟨τ, hτ, rfl⟩)).trans
        (le_max_left _ _)) _)
  have hprod_le : ‖(W (Tw + τ)).toEuclideanLin (paramError θStar (θHat (Tw + τ)))‖ ≤
      (n : ℝ) * (p : ℝ) * max R_W 0 * (‖θStar‖ + max R_θ 0) := by
    refine (norm_toEuclideanLin_le _ _).trans ?_
    have hnp : 0 ≤ (n : ℝ) * (p : ℝ) := by positivity
    calc (n : ℝ) * (p : ℝ) * ‖W (Tw + τ)‖ * ‖paramError θStar (θHat (Tw + τ))‖
        = ((n : ℝ) * (p : ℝ)) * (‖W (Tw + τ)‖ * ‖paramError θStar (θHat (Tw + τ))‖) := by ring
      _ ≤ ((n : ℝ) * (p : ℝ)) * (max R_W 0 * (‖θStar‖ + max R_θ 0)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hW_le hθ_le (norm_nonneg _) (le_max_right _ _)) hnp
      _ = (n : ℝ) * (p : ℝ) * max R_W 0 * (‖θStar‖ + max R_θ 0) := by ring
  dsimp only
  rw [he_eq]
  exact (norm_add_le _ _).trans (add_le_add hprod_le (hξ_le τ hτ))

/-- On any constant regressor $\Delta(x(s)) = \Delta_0$ with positive warm-up $T_w > 0$ and
$k_e > 0$, `nullSpace_predictorFilter_eq_of_const` discharges the nullspace hypothesis
automatically so the state predictor satisfies `IsPerturbedRegression` on $[T_w, \infty)$. -/
theorem isPerturbedRegression_statePredictor_const {n m p : ℕ} {f : Euc n → Euc n}
    {g : Euc n → Matrix (Fin n) (Fin m) ℝ} {Δ : Euc n → Matrix (Fin n) (Fin p) ℝ}
    {Δ₀ : Matrix (Fin n) (Fin p) ℝ}
    {x z : ℝ → Euc n} {u : ℝ → Euc m} {W : ℝ → Matrix (Fin n) (Fin p) ℝ}
    {θStar : Euc p} {θHat θHatDot : ℝ → Euc p} {d : Euc n → ℝ → Euc n} {ke Υ Tw : ℝ}
    (hTw : 0 < Tw) (hke : 0 < ke) (hΥ : 0 < Υ) (hΔ : Continuous Δ)
    (hx_cont : ContinuousOn x (Ici 0)) (hz_cont : ContinuousOn z (Ici 0))
    (hW_cont : ContinuousOn W (Ici 0)) (hθHat_cont : ContinuousOn θHat (Ici 0))
    (hd_cont : ContinuousOn (fun s ↦ d (x s) s) (Ici 0))
    (hz0 : z 0 = x 0) (hW0 : W 0 = 0)
    (hx : ∀ t ≥ 0, HasDerivWithinAt x (perturbedUncertainField f g Δ (u t) θStar d (x t) t)
      (Ici t) t)
    (hz : ∀ t ≥ 0, HasDerivWithinAt z (f (x t) + (g (x t)).toEuclideanLin (u t) +
      (Δ (x t)).toEuclideanLin (θHat t) + ke • (x t - z t) +
      (W t).toEuclideanLin (θHatDot t)) (Ici t) t)
    (hW : ∀ t ≥ 0, HasDerivWithinAt W (-ke • W t + Δ (x t)) (Ici t) t)
    (hθHat : ∀ t ≥ 0, HasDerivWithinAt θHat (θHatDot t) (Ici t) t)
    (hd_bound : ∀ t ≥ 0, ‖d (x t) t‖ ≤ Υ)
    (hθHat_bdd : Bornology.IsBounded ((fun τ ↦ x (Tw + τ)) '' Ici 0) →
      Bornology.IsBounded ((fun τ ↦ θHat (Tw + τ)) '' Ici 0))
    (hconst : ∀ s ≥ 0, Δ (x s) = Δ₀) :
    IsPerturbedRegression Δ (fun τ ↦ x (Tw + τ)) (fun τ ↦ W (Tw + τ))
      (fun τ ↦ predictorObsError x z (Tw + τ))
      (fun τ ↦ predictorAuxError x z W θStar θHat (Tw + τ))
      θStar (fun τ ↦ θHat (Tw + τ)) (Υ / ke) :=
  isPerturbedRegression_statePredictor hTw.le hke hΥ hΔ hx_cont hz_cont hW_cont hθHat_cont hd_cont
    hz0 hW0 hx hz hW hθHat hd_bound hθHat_bdd fun τ hτ ↦ by
      rw [nullSpace_predictorFilter_eq_of_const hke (add_pos_of_pos_of_nonneg hTw hτ) hΔ hx_cont
        hW_cont hW0 hW (fun s hs ↦ hconst s hs.1), hconst (Tw + τ) (add_nonneg hTw.le hτ)]

/-- Joint non-vacuity of `isPerturbedRegression_statePredictor` on a nonzero regressor ($\Delta = 1
\ne 0$), nonzero disturbance ($d = 1 \ne 0$), and nonzero parameter error ($\theta^* - \hat{\theta}
= 1 \ne 0$) with warm-up $T_w = 1 > 0$. -/
theorem isPerturbedRegression_statePredictor_nonvacuous :
    let e₁ : Euc 1 := WithLp.toLp 2 ![(1 : ℝ)]
    let Δ : Euc 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let x : ℝ → Euc 1 := fun _ ↦ 0
    let z : ℝ → Euc 1 := fun t ↦ (-2 * (1 - Real.exp (-t))) • e₁
    let W : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦ (1 - Real.exp (-t)) • 1
    let θStar : Euc 1 := e₁
    let θHat : ℝ → Euc 1 := fun _ ↦ 0
    Δ (x 0) ≠ 0 ∧ nullSpace (W 1) = ⊥ ∧
      IsPerturbedRegression Δ (fun τ ↦ x (1 + τ)) (fun τ ↦ W (1 + τ))
        (fun τ ↦ predictorObsError x z (1 + τ))
        (fun τ ↦ predictorAuxError x z W θStar θHat (1 + τ))
        θStar (fun τ ↦ θHat (1 + τ)) 1 := by
  intro e₁ Δ x z W θStar θHat
  let _ := Matrix.normedAddCommGroup (m := Fin 1) (n := Fin 1) (α := ℝ)
  let _ := Matrix.normedSpace (R := ℝ) (m := Fin 1) (n := Fin 1) (α := ℝ)
  let u₀ : Euc 1 := (-2 : ℝ) • e₁
  let d₀ : Euc 1 → ℝ → Euc 1 := fun _ _ ↦ e₁
  have hΔ_ne : Δ (x 0) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun (congrFun h0 0) 0)
  have hexp_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) (Real.exp (-t)) t :=
    fun t ↦ by
      convert (((hasDerivAt_id t).neg).exp).const_sub (1 : ℝ) using 1
      · ext s; simp
      · simp
  have hz_cont : ContinuousOn z (Ici 0) :=
    ((continuous_const.mul (continuous_const.sub
      (Real.continuous_exp.comp continuous_neg))).smul continuous_const).continuousOn
  have hW_cont : ContinuousOn W (Ici 0) :=
    ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).smul
      continuous_const).continuousOn
  have hz_deriv : ∀ t ≥ 0, HasDerivWithinAt z ((0 : Euc 1) +
      (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin u₀ +
      (Δ (x t)).toEuclideanLin (θHat t) + (1 : ℝ) • (x t - z t) +
      (W t).toEuclideanLin 0) (Ici t) t := fun t _ ↦ by
    refine (((hexp_deriv t).const_mul (-2)).smul_const e₁).hasDerivWithinAt.congr_deriv ?_
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    simp [x, z, θHat, u₀, e₁, Matrix.toLpLin_apply]; ring
  have hW_deriv : ∀ t ≥ 0, HasDerivWithinAt W (-(1 : ℝ) • W t + Δ (x t)) (Ici t) t :=
    fun t _ ↦ by
      refine ((hexp_deriv t).smul_const (1 : Matrix (Fin 1) (Fin 1) ℝ)).hasDerivWithinAt.congr_deriv
        ?_
      ext i j; fin_cases i; fin_cases j; simp [W, Δ]
  have hx_deriv : ∀ t ≥ 0, HasDerivWithinAt x
      (perturbedUncertainField (fun _ ↦ 0) (fun _ ↦ 1) Δ u₀ θStar d₀ (x t) t) (Ici t) t :=
    fun t _ ↦ by
      refine (hasDerivWithinAt_const t (Ici t) (0 : Euc 1)).congr_deriv ?_
      apply WithLp.ofLp_injective 2; ext i; fin_cases i
      simp [perturbedUncertainField_def, uncertainField_def, Δ, θStar, u₀, d₀, e₁]; norm_num
  have hnull1 : nullSpace (W 1) = ⊥ := by
    rw [nullSpace_predictorFilter_eq_of_const (x := x) (Δ₀ := (1 : Matrix (Fin 1) (Fin 1) ℝ))
      zero_lt_one zero_lt_one continuous_const continuousOn_const hW_cont (by simp [W])
      hW_deriv (fun _ _ ↦ rfl)]
    rw [Submodule.eq_bot_iff]; intro w hw
    rw [mem_nullSpace_iff] at hw
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    have hw0 := congrArg (fun v ↦ v.ofLp 0) hw
    simpa using hw0
  have hpert := isPerturbedRegression_statePredictor_const
    (f := fun _ ↦ 0) (g := fun _ ↦ 1) (Δ := Δ) (Δ₀ := 1)
    (x := x) (z := z) (u := fun _ ↦ u₀) (W := W)
    (θStar := θStar) (θHat := θHat) (θHatDot := fun _ ↦ 0) (d := d₀)
    (ke := 1) (Υ := 1) (Tw := 1)
    zero_lt_one zero_lt_one zero_lt_one continuous_const
    continuousOn_const hz_cont hW_cont continuousOn_const continuousOn_const
    (by dsimp only [x]; simp [z]) (by simp [W]) hx_deriv hz_deriv hW_deriv
    (fun t _ ↦ hasDerivWithinAt_const t (Ici t) 0)
    (fun _ _ ↦ by rw [EuclideanSpace.norm_eq]; simp [d₀, e₁])
    (fun _ ↦ (Set.finite_singleton (0 : Euc 1)).isBounded.subset (by rintro _ ⟨_, _, rfl⟩; rfl))
    (fun _ _ ↦ rfl)
  rw [div_one] at hpert
  exact ⟨hΔ_ne, hnull1, hpert⟩

end PerturbedSystemAndPredictor

end Papers.arxiv_2204_10453
