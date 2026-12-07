module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Nadeem, Sebastian A. Nugroho,
   Ahmad F. Taha, "Dynamic State Estimation of Nonlinear Differential Algebraic Equation Models
   of Power Networks", arXiv:2206.07623 (v1), https://arxiv.org/abs/2206.07623. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07623.DescriptorLMI
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.Observability
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# $H_\infty$ Nonlinear DAE Observer Design, Convergence, and Problem $(P_2)$

Formalization of Section III-A (`arxiv_final.tex:291-498`) of `arXiv:2206.07623v1`:

1. NDAE plant dynamics Eqs. `(11a)–(11b)` (`arxiv_final.tex:293-296`), Luenberger observer
   Eqs. `(12a)–(12b)` (`arxiv_final.tex:306-313`), and error dynamics Eq. `(14)`
   (`arxiv_final.tex:320`).
2. $H_\infty$ stability (`Definition 1`, `arxiv_final.tex:328-330`): zero-disturbance Lyapunov
   stability and asymptotic convergence, together with finite-horizon and global $L_2$-gain
   bounds.
3. `Theorem 1` (`arxiv_final.tex:334-352`) under problem `(P_1)` (`p1Objective`):
   - Step `(b)` descriptor parametrization `P = X * Z + Z_perpT * Y` and LMI congruence;
   - Step `(a)` algebraic error domination (`‖e(t)‖ ≤ K_alg ‖(N⁻¹ e(t))_{inl}‖`) and uniform
     exponential convergence of both differential and algebraic error states at `w = 0`;
   - Finite-horizon `[0, T]` and global `[0, ∞)` $L_2$-gain dissipation inequalities, together
     with plant/observer trajectory corollaries (`theorem_HInfty_observer_trajectories`).
4. Problem `(P_2)` (`p2Objective`) decay-rate improvement (`κ * I - Zᵀ X Z ≻ 0`,
   `p2_decay_rate_bound`, `p2_observer_trajectories`) and observer gain operator-norm bound
   (`observer_gain_opNorm_le`).

## Main declarations

- `IsNDAETrajectory`, `IsNDAEObserverTrajectory`, `hasDerivAt_ndaeError`,
  `IsNDAEErrorTrajectory`, `IsHInftyStable`: plant, observer, error dynamics, and Definition 1.
- `p1Objective`, `IsP1Feasible`, `p2Objective`, `IsP2Feasible`, `observer_gain_recovery`,
  `observer_gain_opNorm_le`, `theorem_HInfty_observer_lmi_equivalence`,
  `algebraic_error_domination`, `theorem_HInfty_observer_zero_disturbance_exp_decay`,
  `theorem_HInfty_observer_lyapunov_stable`, `theorem_HInfty_observer_L2_gain_finite`,
  `theorem_HInfty_observer_L2_gain_Ici`, `theorem_HInfty_observer_L2_gain_strict_of_pos`,
  `theorem_HInfty_observer_isHInftyStable`, `theorem_HInfty_observer_trajectories`:
  Theorem 1 (`arxiv_final.tex:334-352`) and Problem `(P_1)`.
- `p2_lyapunov_eigenvalue_bound`, `p2_decay_rate_bound`, `p2_observer_trajectories`:
  Problem `(P_2)` bounds.

## Source correspondence

Corresponds to Section III-A (`arxiv_final.tex:291-498`), `Definition 1` (`arxiv_final.tex:328`),
`Theorem 1` (`arxiv_final.tex:334`), and Problems `(P_1)`–`(P_2)` of `arXiv:2206.07623v1`.

## Formalization notes

1. In `Theorem 1` (`arxiv_final.tex:335-351`), the gain recovery formula
   `L = P^{-\top} R^\top` requires `IsUnit (X * Z + Z^{\perp\top} * Y)`, which is not implied
   by `X ≻ 0` and Eq. `(15)` alone (see `singularP_counterexample_theorem1` and
   `singularP_theorem1_not_isHInftyStable` in `SampleObserverWitnesses.lean`). `IsP1Feasible`
   records `IsUnit (X * Z + Z_perpT * Y)` explicitly.
2. In `Definition 1` (`arxiv_final.tex:329`), condition `(b)` writes strict inequality
   `‖β‖²_{L_2} < γ ‖w‖²_{L_2}` for all bounded disturbances `w`, which fails when `w = 0`
   (`0 < 0`). `IsHInftyStable` uses non-strict `≤` unconditionally and
   `theorem_HInfty_observer_L2_gain_strict_of_pos` establishes strict `<` whenever
   `0 < ∫ t in Ici 0, ‖w t‖²`.
-/

public section

namespace Papers.arxiv_2206_07623

open Filter Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator Topology

section TrajectoriesAndDef1

/-- NDAE plant trajectory with unknown disturbances on `[0, ∞)`:
`Z * (dx/dt) = A x + F f(x) + B_u u + B_q qBar + ω₀ H + B_w w` and `y = C x + D_w w`. -/
def IsNDAETrajectory {n n_f p n_u n_q q : Type*} [Fintype n] [Fintype n_f] [Fintype n_u]
    [Fintype n_q] [Fintype q] (Z A : Matrix n n ℝ) (F : Matrix n n_f ℝ)
    (f : (n → ℝ) → (n_f → ℝ)) (C : Matrix p n ℝ) (B_u : Matrix n n_u ℝ)
    (B_q : Matrix n n_q ℝ) (B_w : Matrix n q ℝ) (D_w : Matrix p q ℝ) (H : n → ℝ) (ω₀ : ℝ)
    (u : ℝ → n_u → ℝ) (qBar : ℝ → n_q → ℝ) (w : ℝ → q → ℝ)
    (x : ℝ → n → ℝ) (y : ℝ → p → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    HasDerivAt (fun s ↦ Z *ᵥ x s)
      (A *ᵥ x t + F *ᵥ f (x t) + B_u *ᵥ u t + B_q *ᵥ qBar t + ω₀ • H + B_w *ᵥ w t) t ∧
    y t = C *ᵥ x t + D_w *ᵥ w t

/-- Definitional unfolding of `IsNDAETrajectory`. -/
theorem isNDAETrajectory_def {n n_f p n_u n_q q : Type*} [Fintype n] [Fintype n_f] [Fintype n_u]
    [Fintype n_q] [Fintype q] (Z A : Matrix n n ℝ) (F : Matrix n n_f ℝ)
    (f : (n → ℝ) → (n_f → ℝ)) (C : Matrix p n ℝ) (B_u : Matrix n n_u ℝ)
    (B_q : Matrix n n_q ℝ) (B_w : Matrix n q ℝ) (D_w : Matrix p q ℝ) (H : n → ℝ) (ω₀ : ℝ)
    (u : ℝ → n_u → ℝ) (qBar : ℝ → n_q → ℝ) (w : ℝ → q → ℝ)
    (x : ℝ → n → ℝ) (y : ℝ → p → ℝ) :
    IsNDAETrajectory Z A F f C B_u B_q B_w D_w H ω₀ u qBar w x y ↔
      ∀ t : ℝ, 0 ≤ t →
        HasDerivAt (fun s ↦ Z *ᵥ x s)
          (A *ᵥ x t + F *ᵥ f (x t) + B_u *ᵥ u t + B_q *ᵥ qBar t + ω₀ • H + B_w *ᵥ w t) t ∧
        y t = C *ᵥ x t + D_w *ᵥ w t := by rfl

/-- Luenberger-type NDAE observer trajectory on `[0, ∞)`:
`Z * (dxHat/dt) = A xHat + F f(xHat) + L (y - yHat) + B_u u + B_q qBar + ω₀ H` and
`yHat = C xHat`. -/
def IsNDAEObserverTrajectory {n n_f p n_u n_q : Type*} [Fintype n] [Fintype n_f] [Fintype p]
    [Fintype n_u] [Fintype n_q] (Z A : Matrix n n ℝ) (F : Matrix n n_f ℝ)
    (f : (n → ℝ) → (n_f → ℝ)) (C : Matrix p n ℝ) (L : Matrix n p ℝ) (B_u : Matrix n n_u ℝ)
    (B_q : Matrix n n_q ℝ) (H : n → ℝ) (ω₀ : ℝ) (u : ℝ → n_u → ℝ) (qBar : ℝ → n_q → ℝ)
    (y : ℝ → p → ℝ) (xHat : ℝ → n → ℝ) (yHat : ℝ → p → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    HasDerivAt (fun s ↦ Z *ᵥ xHat s)
      (A *ᵥ xHat t + F *ᵥ f (xHat t) + L *ᵥ (y t - yHat t) + B_u *ᵥ u t + B_q *ᵥ qBar t +
        ω₀ • H) t ∧
    yHat t = C *ᵥ xHat t

/-- Definitional unfolding of `IsNDAEObserverTrajectory`. -/
theorem isNDAEObserverTrajectory_def {n n_f p n_u n_q : Type*} [Fintype n] [Fintype n_f]
    [Fintype p] [Fintype n_u] [Fintype n_q] (Z A : Matrix n n ℝ) (F : Matrix n n_f ℝ)
    (f : (n → ℝ) → (n_f → ℝ)) (C : Matrix p n ℝ) (L : Matrix n p ℝ) (B_u : Matrix n n_u ℝ)
    (B_q : Matrix n n_q ℝ) (H : n → ℝ) (ω₀ : ℝ) (u : ℝ → n_u → ℝ) (qBar : ℝ → n_q → ℝ)
    (y : ℝ → p → ℝ) (xHat : ℝ → n → ℝ) (yHat : ℝ → p → ℝ) :
    IsNDAEObserverTrajectory Z A F f C L B_u B_q H ω₀ u qBar y xHat yHat ↔
      ∀ t : ℝ, 0 ≤ t →
        HasDerivAt (fun s ↦ Z *ᵥ xHat s)
          (A *ᵥ xHat t + F *ᵥ f (xHat t) + L *ᵥ (y t - yHat t) + B_u *ᵥ u t + B_q *ᵥ qBar t +
            ω₀ • H) t ∧
        yHat t = C *ᵥ xHat t := by rfl

/-- Derivation of the estimation error dynamics:
`Z * d(x - xHat)/dt = (A - L C) *ᵥ (x - xHat) + F *ᵥ (f(x) - f(xHat)) + (B_w - L D_w) *ᵥ w`. -/
theorem hasDerivAt_ndaeError {n n_f p n_u n_q q : Type*} [Fintype n] [Fintype n_f] [Fintype p]
    [Fintype n_u] [Fintype n_q] [Fintype q] {Z A : Matrix n n ℝ} {F : Matrix n n_f ℝ}
    {f : (n → ℝ) → (n_f → ℝ)} {C : Matrix p n ℝ} {L : Matrix n p ℝ}
    {B_u : Matrix n n_u ℝ} {B_q : Matrix n n_q ℝ} {B_w : Matrix n q ℝ} {D_w : Matrix p q ℝ}
    {H : n → ℝ} {ω₀ : ℝ} {u : ℝ → n_u → ℝ} {qBar : ℝ → n_q → ℝ} {w : ℝ → q → ℝ}
    {x xHat : ℝ → n → ℝ} {y yHat : ℝ → p → ℝ}
    (hx : IsNDAETrajectory Z A F f C B_u B_q B_w D_w H ω₀ u qBar w x y)
    (hxHat : IsNDAEObserverTrajectory Z A F f C L B_u B_q H ω₀ u qBar y xHat yHat) :
    ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun s ↦ Z *ᵥ (x s - xHat s))
        ((A - L * C) *ᵥ (x t - xHat t) + F *ᵥ (f (x t) - f (xHat t)) +
          (B_w - L * D_w) *ᵥ w t) t := by
  intro t ht
  obtain ⟨hdx, hy⟩ := hx t ht
  obtain ⟨hdxH, hyH⟩ := hxHat t ht
  have hsub := hdx.sub hdxH
  have hfn : ((fun s ↦ Z *ᵥ x s) - fun s ↦ Z *ᵥ xHat s) = fun s ↦ Z *ᵥ (x s - xHat s) := by
    funext s
    rw [Pi.sub_apply, Matrix.mulVec_sub]
  rw [hfn] at hsub
  refine hsub.congr_deriv ?_
  rw [hy, hyH]
  simp only [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_add, ← Matrix.mulVec_mulVec]
  abel

/-- General Lipschitz-bounded NDAE error trajectory for `(e, Δf, w)` on `[0, ∞)`. -/
def IsNDAEErrorTrajectory {n n_f p q n_g : Type*} [Fintype n] [Fintype n_f] [Fintype p]
    [Fintype q] [Fintype n_g] (Z A : Matrix n n ℝ) (F : Matrix n n_f ℝ) (C : Matrix p n ℝ)
    (B_w : Matrix n q ℝ) (D_w : Matrix p q ℝ) (G : Matrix n_g n ℝ) (L : Matrix n p ℝ)
    (e : ℝ → n → ℝ) (Δf : ℝ → n_f → ℝ) (w : ℝ → q → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    HasDerivAt (fun s ↦ Z *ᵥ e s)
      ((A - L * C) *ᵥ e t + F *ᵥ Δf t + (B_w - L * D_w) *ᵥ w t) t ∧
    euclideanNorm (Δf t) ≤ euclideanNorm (G *ᵥ e t)

/-- Definitional unfolding of `IsNDAEErrorTrajectory`. -/
theorem isNDAEErrorTrajectory_def {n n_f p q n_g : Type*} [Fintype n] [Fintype n_f] [Fintype p]
    [Fintype q] [Fintype n_g] (Z A : Matrix n n ℝ) (F : Matrix n n_f ℝ) (C : Matrix p n ℝ)
    (B_w : Matrix n q ℝ) (D_w : Matrix p q ℝ) (G : Matrix n_g n ℝ) (L : Matrix n p ℝ)
    (e : ℝ → n → ℝ) (Δf : ℝ → n_f → ℝ) (w : ℝ → q → ℝ) :
    IsNDAEErrorTrajectory Z A F C B_w D_w G L e Δf w ↔
      ∀ t : ℝ, 0 ≤ t →
        HasDerivAt (fun s ↦ Z *ᵥ e s)
          ((A - L * C) *ᵥ e t + F *ᵥ Δf t + (B_w - L * D_w) *ᵥ w t) t ∧
        euclideanNorm (Δf t) ≤ euclideanNorm (G *ᵥ e t) := by rfl

/-- Any plant and observer trajectories lying in a Lipschitz region give an
`IsNDAEErrorTrajectory`. -/
theorem ndaeError_isNDAEErrorTrajectory {n n_f p n_u n_q q n_g : Type*} [Fintype n] [Fintype n_f]
    [Fintype p] [Fintype n_u] [Fintype n_q] [Fintype q] [Fintype n_g]
    {Z A : Matrix n n ℝ} {F : Matrix n n_f ℝ}
    {f : (n → ℝ) → (n_f → ℝ)} {C : Matrix p n ℝ} {L : Matrix n p ℝ}
    {B_u : Matrix n n_u ℝ} {B_q : Matrix n n_q ℝ} {B_w : Matrix n q ℝ} {D_w : Matrix p q ℝ}
    {G : Matrix n_g n ℝ} {H : n → ℝ} {ω₀ : ℝ} {u : ℝ → n_u → ℝ} {qBar : ℝ → n_q → ℝ}
    {w : ℝ → q → ℝ} {x xHat : ℝ → n → ℝ} {y yHat : ℝ → p → ℝ}
    (hx : IsNDAETrajectory Z A F f C B_u B_q B_w D_w H ω₀ u qBar w x y)
    (hxHat : IsNDAEObserverTrajectory Z A F f C L B_u B_q H ω₀ u qBar y xHat yHat)
    (hLip : ∀ t : ℝ, 0 ≤ t →
      euclideanNorm (f (x t) - f (xHat t)) ≤ euclideanNorm (G *ᵥ (x t - xHat t))) :
    IsNDAEErrorTrajectory Z A F C B_w D_w G L (fun t ↦ x t - xHat t)
      (fun t ↦ f (x t) - f (xHat t)) w :=
  fun t ht ↦ ⟨hasDerivAt_ndaeError hx hxHat t ht, hLip t ht⟩

/-- $H_\infty$ stability of the NDAE error dynamics with performance matrix `Γ` and level `γ`:
zero-disturbance Lyapunov stability and asymptotic convergence to `0`, together with `L²`-gain
bound `∫ ‖Γ e‖² ≤ γ ∫ ‖w‖²` from zero initial error. -/
def IsHInftyStable {n n_f p q n_g n_m : Type*} [Fintype n] [Fintype n_f] [Fintype p]
    [Fintype q] [Fintype n_g] [Fintype n_m] (Z A : Matrix n n ℝ) (F : Matrix n n_f ℝ)
    (C : Matrix p n ℝ) (B_w : Matrix n q ℝ) (D_w : Matrix p q ℝ) (G : Matrix n_g n ℝ)
    (Γ : Matrix n_m n ℝ) (L : Matrix n p ℝ) (γ : ℝ) : Prop :=
  (∀ ε > 0, ∃ η > 0, ∀ e Δf,
    IsNDAEErrorTrajectory Z A F C B_w D_w G L e Δf 0 →
    euclideanNorm (e 0) < η → ∀ t : ℝ, 0 ≤ t → euclideanNorm (e t) < ε) ∧
  (∀ e Δf, IsNDAEErrorTrajectory Z A F C B_w D_w G L e Δf 0 →
    Tendsto e atTop (𝓝 0)) ∧
  (∀ e Δf w,
    IsNDAEErrorTrajectory Z A F C B_w D_w G L e Δf w →
    e 0 = 0 →
    AEStronglyMeasurable e (volume.restrict (Ici 0)) →
    AEStronglyMeasurable Δf (volume.restrict (Ici 0)) →
    AEStronglyMeasurable w (volume.restrict (Ici 0)) →
    (∀ T : ℝ, 0 ≤ T →
      IntervalIntegrable (fun t ↦ euclideanNorm (e t) ^ 2) volume 0 T ∧
      IntervalIntegrable (fun t ↦ euclideanNorm (Δf t) ^ 2) volume 0 T) →
    IntegrableOn (fun t ↦ euclideanNorm (w t) ^ 2) (Ici 0) →
    IntegrableOn (fun t ↦ euclideanNorm (Γ *ᵥ e t) ^ 2) (Ici 0) ∧
    ∫ t in Ici (0 : ℝ), euclideanNorm (Γ *ᵥ e t) ^ 2 ≤
      γ * ∫ t in Ici (0 : ℝ), euclideanNorm (w t) ^ 2)

/-- Definitional unfolding of `IsHInftyStable`. -/
theorem isHInftyStable_def {n n_f p q n_g n_m : Type*} [Fintype n] [Fintype n_f] [Fintype p]
    [Fintype q] [Fintype n_g] [Fintype n_m] (Z A : Matrix n n ℝ) (F : Matrix n n_f ℝ)
    (C : Matrix p n ℝ) (B_w : Matrix n q ℝ) (D_w : Matrix p q ℝ) (G : Matrix n_g n ℝ)
    (Γ : Matrix n_m n ℝ) (L : Matrix n p ℝ) (γ : ℝ) :
    IsHInftyStable Z A F C B_w D_w G Γ L γ ↔
      (∀ ε > 0, ∃ η > 0, ∀ e Δf,
        IsNDAEErrorTrajectory Z A F C B_w D_w G L e Δf 0 →
        euclideanNorm (e 0) < η → ∀ t : ℝ, 0 ≤ t → euclideanNorm (e t) < ε) ∧
      (∀ e Δf, IsNDAEErrorTrajectory Z A F C B_w D_w G L e Δf 0 →
        Tendsto e atTop (𝓝 0)) ∧
      (∀ e Δf w,
        IsNDAEErrorTrajectory Z A F C B_w D_w G L e Δf w →
        e 0 = 0 →
        AEStronglyMeasurable e (volume.restrict (Ici 0)) →
        AEStronglyMeasurable Δf (volume.restrict (Ici 0)) →
        AEStronglyMeasurable w (volume.restrict (Ici 0)) →
        (∀ T : ℝ, 0 ≤ T →
          IntervalIntegrable (fun t ↦ euclideanNorm (e t) ^ 2) volume 0 T ∧
          IntervalIntegrable (fun t ↦ euclideanNorm (Δf t) ^ 2) volume 0 T) →
        IntegrableOn (fun t ↦ euclideanNorm (w t) ^ 2) (Ici 0) →
        IntegrableOn (fun t ↦ euclideanNorm (Γ *ᵥ e t) ^ 2) (Ici 0) ∧
        ∫ t in Ici (0 : ℝ), euclideanNorm (Γ *ᵥ e t) ^ 2 ≤
          γ * ∫ t in Ici (0 : ℝ), euclideanNorm (w t) ^ 2) := by
  rfl

end TrajectoriesAndDef1

section LyapunovAndErrorDomination

variable {n_d n_a : Type*} [Fintype n_d] [Fintype n_a] [DecidableEq n_d] [DecidableEq n_a]

/-- Candidate descriptor Lyapunov function `V(e) = eᵀ Zᵀ P e = (Z e)ᵀ X (Z e)`
(independent of `Y`). -/
noncomputable def DescriptorDecomposition.lyapunovEnergy (D : DescriptorDecomposition n_d n_a)
    (X : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ) (e : n_d ⊕ n_a → ℝ) : ℝ :=
  (D.Z *ᵥ e) ⬝ᵥ X *ᵥ (D.Z *ᵥ e)

/-- Definitional unfolding of `DescriptorDecomposition.lyapunovEnergy`. -/
theorem DescriptorDecomposition.lyapunovEnergy_def (D : DescriptorDecomposition n_d n_a)
    (X : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ) (e : n_d ⊕ n_a → ℝ) :
    D.lyapunovEnergy X e = (D.Z *ᵥ e) ⬝ᵥ X *ᵥ (D.Z *ᵥ e) := by rfl

/-- `D.lyapunovEnergy X e = e ⬝ᵥ (D.Zᵀ * (X * D.Z + D.perpT * Y)) *ᵥ e`. -/
theorem DescriptorDecomposition.lyapunovEnergy_eq_P (D : DescriptorDecomposition n_d n_a)
    (X : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ) (Y : Matrix n_a (n_d ⊕ n_a) ℝ)
    (e : n_d ⊕ n_a → ℝ) :
    D.lyapunovEnergy X e = e ⬝ᵥ (D.Zᵀ * (X * D.Z + D.perpT * Y)) *ᵥ e := by
  rw [D.lyapunovEnergy_def, D.Z_transpose_mul_P_eq]
  conv_rhs =>
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private lemma range_Z_deriv_orthogonal (D : DescriptorDecomposition n_d n_a)
    {e : ℝ → n_d ⊕ n_a → ℝ} {zdot : n_d ⊕ n_a → ℝ} {t : ℝ}
    (hzdot : HasDerivAt (fun s ↦ D.Z *ᵥ e s) zdot t) :
    (D.M *ᵥ zdot) ∘ Sum.inr = 0 := by
  ext j
  have hlin : HasDerivAt (fun s ↦ (D.M *ᵥ (D.Z *ᵥ e s)) (Sum.inr j))
      ((D.M *ᵥ zdot) (Sum.inr j)) t := by
    have hev : (fun s ↦ (D.M *ᵥ (D.Z *ᵥ e s)) (Sum.inr j)) =
        fun s ↦ ∑ k, D.M (Sum.inr j) k * (D.Z *ᵥ e s) k := rfl
    rw [hev]
    exact HasDerivAt.fun_sum fun k _ ↦ ((hasDerivAt_pi.mp hzdot) k).const_mul (D.M (Sum.inr j) k)
  have hconst : (fun s ↦ (D.M *ᵥ (D.Z *ᵥ e s)) (Sum.inr j)) = fun _ ↦ (0 : ℝ) := by
    funext s
    exact congrFun (D.M_mulVec_Z_mulVec_inr (e s)) j
  rw [hconst] at hlin
  exact HasDerivAt.unique hlin (hasDerivAt_const t (0 : ℝ))

/-- Derivative of the descriptor Lyapunov function `V(e(t)) = (Z e(t))ᵀ X (Z e(t))`:
requires differentiability only of `t ↦ Z *ᵥ e t` and equals `2 * (zdot ⬝ᵥ P *ᵥ e t)` for any
`P = X * Z + perpT * Y`. -/
theorem DescriptorDecomposition.hasDerivAt_lyapunovEnergy (D : DescriptorDecomposition n_d n_a)
    {X : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ} (hX : X.PosDef)
    (Y : Matrix n_a (n_d ⊕ n_a) ℝ)
    {e : ℝ → n_d ⊕ n_a → ℝ} {zdot : n_d ⊕ n_a → ℝ} {t : ℝ}
    (hzdot : HasDerivAt (fun s ↦ D.Z *ᵥ e s) zdot t) :
    HasDerivAt (fun s ↦ D.lyapunovEnergy X (e s))
      (2 * (zdot ⬝ᵥ (X * D.Z + D.perpT * Y) *ᵥ e t)) t := by
  have hhalf := Matrix.hasDerivAt_half_dotProduct_mulVec hX.isHermitian hzdot
  have hmul := hhalf.const_mul (2 : ℝ)
  have hfn : (fun s ↦ 2 * ((1 / 2 : ℝ) * ((D.Z *ᵥ e s) ⬝ᵥ X *ᵥ (D.Z *ᵥ e s)))) =
      fun s ↦ D.lyapunovEnergy X (e s) := by
    funext s
    rw [D.lyapunovEnergy_def]
    ring
  rw [hfn] at hmul
  refine hmul.congr_deriv ?_
  have hperp : (D.M *ᵥ zdot) ∘ Sum.inr = 0 := range_Z_deriv_orthogonal D hzdot
  have hkill : zdot ⬝ᵥ (D.perpT * Y) *ᵥ e t = 0 := by
    rw [D.perpT_def, Matrix.mul_assoc, ← mulVec_mulVec]
    have hcol : (fromRows (0 : Matrix n_d n_a ℝ) (1 : Matrix n_a n_a ℝ))ᵀ *ᵥ (D.M *ᵥ zdot) = 0 := by
      ext j
      rw [transpose_fromRows, transpose_zero, transpose_one]
      have hrow :
          (fromCols (0 : Matrix n_a n_d ℝ) (1 : Matrix n_a n_a ℝ) *ᵥ (D.M *ᵥ zdot)) j =
            ((D.M *ᵥ zdot) ∘ Sum.inr) j := by
        simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
      rw [hrow, hperp]
    have hassoc :
        zdot ⬝ᵥ D.Mᵀ *ᵥ ((fromRows (0 : Matrix n_d n_a ℝ) (1 : Matrix n_a n_a ℝ) * Y) *ᵥ e t) =
          ((fromRows (0 : Matrix n_d n_a ℝ) (1 : Matrix n_a n_a ℝ))ᵀ *ᵥ (D.M *ᵥ zdot)) ⬝ᵥ
            (Y *ᵥ e t) := by
      calc zdot ⬝ᵥ D.Mᵀ *ᵥ
            ((fromRows (0 : Matrix n_d n_a ℝ) (1 : Matrix n_a n_a ℝ) * Y) *ᵥ e t)
          = (D.M *ᵥ zdot) ⬝ᵥ
              (fromRows (0 : Matrix n_d n_a ℝ) (1 : Matrix n_a n_a ℝ) *ᵥ (Y *ᵥ e t)) := by
              rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
        _ = ((fromRows (0 : Matrix n_d n_a ℝ) (1 : Matrix n_a n_a ℝ))ᵀ *ᵥ (D.M *ᵥ zdot)) ⬝ᵥ
              (Y *ᵥ e t) := by
              rw [dotProduct_mulVec, ← mulVec_transpose]
    rw [hassoc, hcol, zero_dotProduct]
  have hXsym : Xᵀ = X := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hX.isHermitian.eq
  have hXZ : zdot ⬝ᵥ (X * D.Z) *ᵥ e t = (D.Z *ᵥ e t) ⬝ᵥ X *ᵥ zdot := by
    calc zdot ⬝ᵥ (X * D.Z) *ᵥ e t
        = zdot ⬝ᵥ X *ᵥ (D.Z *ᵥ e t) := by rw [mulVec_mulVec]
      _ = (Xᵀ *ᵥ zdot) ⬝ᵥ (D.Z *ᵥ e t) := by rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = (D.Z *ᵥ e t) ⬝ᵥ X *ᵥ zdot := by rw [hXsym, dotProduct_comm]
  rw [Matrix.add_mulVec, dotProduct_add, hkill, add_zero, hXZ]

/-- Algebraic error domination from `observerLMI`: when `w = 0`, negative definiteness of the LMI
eliminates the singular kernel of `Z`, bounding the full vector `e` (including algebraic states) by
a constant multiple of the differential coordinates `(D.N⁻¹ *ᵥ e) ∘ Sum.inl`. -/
theorem algebraic_error_domination {n_f p q n_g n_m : Type*} [Fintype n_f] [Fintype p]
    [Finite q] [Fintype n_g] [Fintype n_m] [DecidableEq n_f] [DecidableEq q]
    (D : DescriptorDecomposition n_d n_a)
    {A : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ} {F : Matrix (n_d ⊕ n_a) n_f ℝ}
    {C : Matrix p (n_d ⊕ n_a) ℝ} {B_w : Matrix (n_d ⊕ n_a) q ℝ} {D_w : Matrix p q ℝ}
    {G : Matrix n_g (n_d ⊕ n_a) ℝ} {Γ : Matrix n_m (n_d ⊕ n_a) ℝ}
    {X : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ} (R : Matrix p (n_d ⊕ n_a) ℝ)
    (Y : Matrix n_a (n_d ⊕ n_a) ℝ) {ε γ : ℝ} (hε : 0 ≤ ε)
    (hP : IsUnit (X * D.Z + D.perpT * Y))
    (hLMI : (-observerLMI A F C B_w D_w G Γ (X * D.Z + D.perpT * Y) R ε γ).PosDef) :
    let P := X * D.Z + D.perpT * Y
    let L := (Pᵀ)⁻¹ * Rᵀ
    ∃ K_alg : ℝ, 0 < K_alg ∧
      ∀ (e : ℝ → n_d ⊕ n_a → ℝ) (Δf : n_f → ℝ) (t : ℝ),
        HasDerivAt (fun s ↦ D.Z *ᵥ e s) ((A - L * C) *ᵥ e t + F *ᵥ Δf) t →
        euclideanNorm Δf ≤ euclideanNorm (G *ᵥ e t) →
        euclideanNorm (e t) ≤ K_alg * euclideanNorm ((D.N⁻¹ *ᵥ e t) ∘ Sum.inl) := by
  intro P L
  have : Fintype q := Fintype.ofFinite q
  obtain ⟨δ, hδ, hdiss⟩ := sProcedure_lmi_dissipation A F C B_w D_w G Γ hP R hε hLMI
  refine ⟨1 + (2 * ‖X‖ * ‖D.M⁻¹‖ * (‖A - L * C‖ + ‖F‖ * ‖G‖)) / δ, by positivity, ?_⟩
  intro e Δf t hzdot hLip
  have h1 := hdiss (e t) Δf 0 hLip
  simp only [mulVec_zero, add_zero, euclideanNorm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, sub_zero] at h1
  have hneg_diss : δ * euclideanNorm (e t) ^ 2 ≤
      -(2 * (((A - L * C) *ᵥ e t + F *ᵥ Δf) ⬝ᵥ P *ᵥ e t)) := by
    have hΓ : 0 ≤ euclideanNorm (Γ *ᵥ e t) ^ 2 := sq_nonneg _
    have hΔ : 0 ≤ euclideanNorm Δf ^ 2 := sq_nonneg _
    nlinarith
  have hm := range_Z_deriv_orthogonal D hzdot
  have habs := D.abs_dotProduct_P_mulVec_le X Y hm (e t)
  have hznorm : euclideanNorm ((A - L * C) *ᵥ e t + F *ᵥ Δf) ≤
      (‖A - L * C‖ + ‖F‖ * ‖G‖) * euclideanNorm (e t) := by
    calc euclideanNorm ((A - L * C) *ᵥ e t + F *ᵥ Δf)
        ≤ euclideanNorm ((A - L * C) *ᵥ e t) + euclideanNorm (F *ᵥ Δf) :=
          euclideanNorm_add_le _ _
      _ ≤ ‖A - L * C‖ * euclideanNorm (e t) + ‖F‖ * euclideanNorm Δf :=
          add_le_add (mulVec_euclideanNorm_le _ _) (mulVec_euclideanNorm_le _ _)
      _ ≤ ‖A - L * C‖ * euclideanNorm (e t) + ‖F‖ * (‖G‖ * euclideanNorm (e t)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (hLip.trans (mulVec_euclideanNorm_le G (e t))) (norm_nonneg F))
      _ = (‖A - L * C‖ + ‖F‖ * ‖G‖) * euclideanNorm (e t) := by ring
  have hupper : -(2 * (((A - L * C) *ᵥ e t + F *ᵥ Δf) ⬝ᵥ P *ᵥ e t)) ≤
      2 * (‖X‖ * ‖D.M⁻¹‖ * ((‖A - L * C‖ + ‖F‖ * ‖G‖) * euclideanNorm (e t)) *
        euclideanNorm ((D.N⁻¹ *ᵥ e t) ∘ Sum.inl)) := by
    have h2 : -(2 * (((A - L * C) *ᵥ e t + F *ᵥ Δf) ⬝ᵥ P *ᵥ e t)) ≤
        2 * |((A - L * C) *ᵥ e t + F *ᵥ Δf) ⬝ᵥ P *ᵥ e t| := by
      nlinarith [neg_abs_le (((A - L * C) *ᵥ e t + F *ᵥ Δf) ⬝ᵥ P *ᵥ e t)]
    have h3 : ‖X‖ * ‖D.M⁻¹‖ * euclideanNorm ((A - L * C) *ᵥ e t + F *ᵥ Δf) *
          euclideanNorm ((D.N⁻¹ *ᵥ e t) ∘ Sum.inl) ≤
        ‖X‖ * ‖D.M⁻¹‖ * ((‖A - L * C‖ + ‖F‖ * ‖G‖) * euclideanNorm (e t)) *
          euclideanNorm ((D.N⁻¹ *ᵥ e t) ∘ Sum.inl) := by
      refine mul_le_mul_of_nonneg_right ?_ (euclideanNorm_nonneg _)
      exact mul_le_mul_of_nonneg_left hznorm (mul_nonneg (norm_nonneg X) (norm_nonneg D.M⁻¹))
    linarith [habs]
  have hcomb : δ * euclideanNorm (e t) ^ 2 ≤
      (2 * ‖X‖ * ‖D.M⁻¹‖ * (‖A - L * C‖ + ‖F‖ * ‖G‖)) *
        euclideanNorm ((D.N⁻¹ *ᵥ e t) ∘ Sum.inl) * euclideanNorm (e t) := by
    nlinarith [hneg_diss, hupper]
  by_cases he0 : euclideanNorm (e t) = 0
  · rw [he0]
    exact mul_nonneg (by positivity) (euclideanNorm_nonneg _)
  · have hepos : 0 < euclideanNorm (e t) :=
      lt_of_le_of_ne (euclideanNorm_nonneg _) (Ne.symm he0)
    have hdiv : δ * euclideanNorm (e t) ≤
        (2 * ‖X‖ * ‖D.M⁻¹‖ * (‖A - L * C‖ + ‖F‖ * ‖G‖)) *
          euclideanNorm ((D.N⁻¹ *ᵥ e t) ∘ Sum.inl) := by
      nlinarith
    have hdiv2 : euclideanNorm (e t) ≤
        ((2 * ‖X‖ * ‖D.M⁻¹‖ * (‖A - L * C‖ + ‖F‖ * ‖G‖)) / δ) *
          euclideanNorm ((D.N⁻¹ *ᵥ e t) ∘ Sum.inl) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      linarith
    nlinarith [euclideanNorm_nonneg ((D.N⁻¹ *ᵥ e t) ∘ Sum.inl)]

end LyapunovAndErrorDomination

section ProblemP1AndLMIEquiv

variable {n_d n_a n_f p q n_g n_m : Type*}
  [Fintype n_d] [Fintype n_a] [Fintype p] [Fintype n_g] [Fintype n_m]
  [DecidableEq n_d] [DecidableEq n_a] [DecidableEq n_f] [DecidableEq q]

/-- Scalar semidefinite objective `c₁ * γ` minimized over `(ε, γ, X, R, Y)`. -/
def p1Objective (c₁ γ : ℝ) : ℝ :=
  c₁ * γ

/-- Definitional unfolding of `p1Objective`. -/
theorem p1Objective_def (c₁ γ : ℝ) :
    p1Objective c₁ γ = c₁ * γ := by rfl

/-- Multi-objective semidefinite cost `c₁ * κ + c₂ * γ + c₃ * ‖R‖` weighting the Lyapunov
eigenvalue bound `κ`, the `H_∞` attenuation level `γ`, and the `ℓ₂` operator norm `‖R‖` of the
observer gain variable `R`. -/
noncomputable def p2Objective {n : Type*} [Fintype n] [DecidableEq n] (c₁ c₂ c₃ κ γ : ℝ)
    (R : Matrix p n ℝ) : ℝ :=
  c₁ * κ + c₂ * γ + c₃ * ‖R‖

/-- Definitional unfolding of `p2Objective`. -/
theorem p2Objective_def {n : Type*} [Fintype n] [DecidableEq n] (c₁ c₂ c₃ κ γ : ℝ)
    (R : Matrix p n ℝ) :
    p2Objective c₁ c₂ c₃ κ γ R = c₁ * κ + c₂ * γ + c₃ * ‖R‖ := by rfl

/-- Operator-norm bound on the recovered observer gain `L = (Pᵀ)⁻¹ * Rᵀ` in terms of `‖(Pᵀ)⁻¹‖`
and `‖R‖`. -/
theorem observer_gain_opNorm_le {n : Type*} [Fintype n] [DecidableEq n] [DecidableEq p]
    (P : Matrix n n ℝ) (R : Matrix p n ℝ) :
    ‖(Pᵀ)⁻¹ * Rᵀ‖ ≤ ‖(Pᵀ)⁻¹‖ * ‖R‖ := by
  have hRT : ‖Rᵀ‖ = ‖R‖ := by
    rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
  calc ‖(Pᵀ)⁻¹ * Rᵀ‖ ≤ ‖(Pᵀ)⁻¹‖ * ‖Rᵀ‖ := l2_opNorm_mul _ _
    _ = ‖(Pᵀ)⁻¹‖ * ‖R‖ := by rw [hRT]

/-- Feasibility predicate for the $H_\infty$ observer LMI design problem, including the
invertibility requirement `IsUnit (X * D.Z + D.perpT * Y)` needed for `L = (Pᵀ)⁻¹ * Rᵀ`. -/
def IsP1Feasible (D : DescriptorDecomposition n_d n_a)
    (A : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ) (F : Matrix (n_d ⊕ n_a) n_f ℝ)
    (C : Matrix p (n_d ⊕ n_a) ℝ) (B_w : Matrix (n_d ⊕ n_a) q ℝ) (D_w : Matrix p q ℝ)
    (G : Matrix n_g (n_d ⊕ n_a) ℝ) (Γ : Matrix n_m (n_d ⊕ n_a) ℝ)
    (X : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ) (R : Matrix p (n_d ⊕ n_a) ℝ)
    (Y : Matrix n_a (n_d ⊕ n_a) ℝ) (ε γ : ℝ) : Prop :=
  X.PosDef ∧ 0 < ε ∧ 0 < γ ∧
    IsUnit (X * D.Z + D.perpT * Y) ∧
    (-observerLMI A F C B_w D_w G Γ (X * D.Z + D.perpT * Y) R ε γ).PosDef

/-- Feasibility predicate tightening `IsP1Feasible` with the eigenvalue bound
`κ • 1 - Zᵀ * X * Z ≻ 0`. -/
def IsP2Feasible (D : DescriptorDecomposition n_d n_a)
    (A : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ) (F : Matrix (n_d ⊕ n_a) n_f ℝ)
    (C : Matrix p (n_d ⊕ n_a) ℝ) (B_w : Matrix (n_d ⊕ n_a) q ℝ) (D_w : Matrix p q ℝ)
    (G : Matrix n_g (n_d ⊕ n_a) ℝ) (Γ : Matrix n_m (n_d ⊕ n_a) ℝ)
    (X : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ) (R : Matrix p (n_d ⊕ n_a) ℝ)
    (Y : Matrix n_a (n_d ⊕ n_a) ℝ) (ε γ κ : ℝ) : Prop :=
  IsP1Feasible D A F C B_w D_w G Γ X R Y ε γ ∧
    0 < κ ∧
    (κ • (1 : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ) - D.Zᵀ * X * D.Z).PosDef

/-- Definitional unfolding of `IsP1Feasible`. -/
theorem isP1Feasible_def (D : DescriptorDecomposition n_d n_a)
    (A : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ) (F : Matrix (n_d ⊕ n_a) n_f ℝ)
    (C : Matrix p (n_d ⊕ n_a) ℝ) (B_w : Matrix (n_d ⊕ n_a) q ℝ) (D_w : Matrix p q ℝ)
    (G : Matrix n_g (n_d ⊕ n_a) ℝ) (Γ : Matrix n_m (n_d ⊕ n_a) ℝ)
    (X : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ) (R : Matrix p (n_d ⊕ n_a) ℝ)
    (Y : Matrix n_a (n_d ⊕ n_a) ℝ) (ε γ : ℝ) :
    IsP1Feasible D A F C B_w D_w G Γ X R Y ε γ ↔
      X.PosDef ∧ 0 < ε ∧ 0 < γ ∧
        IsUnit (X * D.Z + D.perpT * Y) ∧
        (-observerLMI A F C B_w D_w G Γ (X * D.Z + D.perpT * Y) R ε γ).PosDef := by rfl

/-- Definitional unfolding of `IsP2Feasible`. -/
theorem isP2Feasible_def (D : DescriptorDecomposition n_d n_a)
    (A : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ) (F : Matrix (n_d ⊕ n_a) n_f ℝ)
    (C : Matrix p (n_d ⊕ n_a) ℝ) (B_w : Matrix (n_d ⊕ n_a) q ℝ) (D_w : Matrix p q ℝ)
    (G : Matrix n_g (n_d ⊕ n_a) ℝ) (Γ : Matrix n_m (n_d ⊕ n_a) ℝ)
    (X : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ) (R : Matrix p (n_d ⊕ n_a) ℝ)
    (Y : Matrix n_a (n_d ⊕ n_a) ℝ) (ε γ κ : ℝ) :
    IsP2Feasible D A F C B_w D_w G Γ X R Y ε γ κ ↔
      IsP1Feasible D A F C B_w D_w G Γ X R Y ε γ ∧
        0 < κ ∧
        (κ • (1 : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ) - D.Zᵀ * X * D.Z).PosDef := by rfl

/-- Observer gain recovery from a feasible LMI solution: `P := X * Z + perpT * Y` and
`L := (Pᵀ)⁻¹ * Rᵀ` satisfy `Lᵀ * P = R` and `(-observerNLMI ... P L ε γ).PosDef`. -/
theorem observer_gain_recovery (D : DescriptorDecomposition n_d n_a)
    {A : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ} {F : Matrix (n_d ⊕ n_a) n_f ℝ}
    {C : Matrix p (n_d ⊕ n_a) ℝ} {B_w : Matrix (n_d ⊕ n_a) q ℝ} {D_w : Matrix p q ℝ}
    {G : Matrix n_g (n_d ⊕ n_a) ℝ} {Γ : Matrix n_m (n_d ⊕ n_a) ℝ}
    {X : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ} {R : Matrix p (n_d ⊕ n_a) ℝ}
    {Y : Matrix n_a (n_d ⊕ n_a) ℝ} {ε γ : ℝ}
    (hP1 : IsP1Feasible D A F C B_w D_w G Γ X R Y ε γ) :
    let P := X * D.Z + D.perpT * Y
    let L := (Pᵀ)⁻¹ * Rᵀ
    Lᵀ * P = R ∧ (-observerNLMI A F C B_w D_w G Γ P L ε γ).PosDef := by
  intro P L
  obtain ⟨_, _, _, hPunit, hLMI⟩ := hP1
  have hLP : Lᵀ * P = R := by
    dsimp [L]
    rw [Matrix.transpose_mul, transpose_transpose, Matrix.transpose_nonsing_inv,
      transpose_transpose, Matrix.mul_assoc]
    let _ : Invertible P := hPunit.invertible
    rw [Matrix.inv_mul_of_invertible, Matrix.mul_one]
  refine ⟨hLP, ?_⟩
  rwa [← observerLMI_eq_observerNLMI A F C B_w D_w G Γ hPunit R ε γ]

/-- Descriptor LMI equivalence: for `P = X * Z + perpT * Y` with `X.PosDef`,
`Zᵀ * P = Pᵀ * Z ≥ 0` holds unconditionally and, when `IsUnit P`, `(P, R)` satisfies `observerLMI`
if and only if `(P, L := (Pᵀ)⁻¹ * Rᵀ)` satisfies `observerNLMI`. -/
theorem theorem_HInfty_observer_lmi_equivalence (D : DescriptorDecomposition n_d n_a)
    (A : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ) (F : Matrix (n_d ⊕ n_a) n_f ℝ)
    (C : Matrix p (n_d ⊕ n_a) ℝ) (B_w : Matrix (n_d ⊕ n_a) q ℝ) (D_w : Matrix p q ℝ)
    (G : Matrix n_g (n_d ⊕ n_a) ℝ) (Γ : Matrix n_m (n_d ⊕ n_a) ℝ)
    {X : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ} (hX : X.PosDef)
    (R : Matrix p (n_d ⊕ n_a) ℝ) (Y : Matrix n_a (n_d ⊕ n_a) ℝ) (ε γ : ℝ) :
    let P := X * D.Z + D.perpT * Y
    (D.Zᵀ * P = Pᵀ * D.Z ∧ (D.Zᵀ * P).PosSemidef) ∧
    (IsUnit P →
      ((-observerLMI A F C B_w D_w G Γ P R ε γ).PosDef ↔
        (-observerNLMI A F C B_w D_w G Γ P ((Pᵀ)⁻¹ * Rᵀ) ε γ).PosDef)) := by
  intro P
  refine ⟨D.descriptor_lyapunov_symm_posSemidef hX.posSemidef Y, fun hP ↦ ?_⟩
  rw [observerLMI_eq_observerNLMI A F C B_w D_w G Γ hP R ε γ]

end ProblemP1AndLMIEquiv

section Theorem1AndProblemP2

variable {n_d n_a n_f p q n_g n_m : Type*}
  [Fintype n_d] [Fintype n_a] [Fintype n_f] [Fintype p] [Fintype q] [Fintype n_g] [Fintype n_m]
  [DecidableEq n_d] [DecidableEq n_a] [DecidableEq n_f] [DecidableEq q]

/-- Uniform exponential convergence of the full estimation error `e(t)` (both differential and
algebraic states) to `0` at zero disturbance `w = 0`. -/
theorem theorem_HInfty_observer_zero_disturbance_exp_decay (D : DescriptorDecomposition n_d n_a)
    {A : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ} {F : Matrix (n_d ⊕ n_a) n_f ℝ}
    {C : Matrix p (n_d ⊕ n_a) ℝ} {B_w : Matrix (n_d ⊕ n_a) q ℝ} {D_w : Matrix p q ℝ}
    {G : Matrix n_g (n_d ⊕ n_a) ℝ} {Γ : Matrix n_m (n_d ⊕ n_a) ℝ}
    {X : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ} {R : Matrix p (n_d ⊕ n_a) ℝ}
    {Y : Matrix n_a (n_d ⊕ n_a) ℝ} {ε γ : ℝ}
    (hP1 : IsP1Feasible D A F C B_w D_w G Γ X R Y ε γ) :
    let P := X * D.Z + D.perpT * Y
    let L := (Pᵀ)⁻¹ * Rᵀ
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      ∀ (e : ℝ → n_d ⊕ n_a → ℝ) (Δf : ℝ → n_f → ℝ),
        IsNDAEErrorTrajectory D.Z A F C B_w D_w G L e Δf 0 →
        ∀ t : ℝ, 0 ≤ t →
          euclideanNorm (e t) ≤ K * Real.exp (-α * t) * euclideanNorm (e 0) := by
  intro P L
  obtain ⟨hX, hε, _, hPunit, hLMI⟩ := hP1
  obtain ⟨c_min, c_max, hcmin, hcmax, hZbounds⟩ := D.dotProduct_Z_transpose_mul_P_pos_bound hX Y
  obtain ⟨_, b, _, hb, hXbounds⟩ := posDef_exists_quadratic_bounds hX
  obtain ⟨δ, hδ, hdiss⟩ := sProcedure_lmi_dissipation A F C B_w D_w G Γ hPunit R hε.le hLMI
  obtain ⟨K_alg, hK_alg, halg⟩ := algebraic_error_domination D R Y hε.le hPunit hLMI
  let αV : ℝ := δ / (b * (‖D.Z‖ + 1) ^ 2)
  have hαV : 0 < αV := by positivity
  let K : ℝ := K_alg * Real.sqrt (c_max / c_min) * (‖D.N⁻¹‖ + 1)
  have hK : 0 < K := by positivity
  refine ⟨K, αV / 2, hK, by positivity, fun e Δf herr t ht ↦ ?_⟩
  have he_decay_V : D.lyapunovEnergy X (e t) ≤ Real.exp (-αV * t) * D.lyapunovEnergy X (e 0) := by
    let φ : ℝ → ℝ := fun s ↦ Real.exp (αV * s) * D.lyapunovEnergy X (e s)
    let φ' : ℝ → ℝ := fun s ↦
      Real.exp (αV * s) * αV * D.lyapunovEnergy X (e s) +
        Real.exp (αV * s) * (2 * (((A - L * C) *ᵥ e s + F *ᵥ Δf s) ⬝ᵥ P *ᵥ e s))
    have hφ_anti : AntitoneOn φ (Ici 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := φ') (convex_Ici 0) ?_ ?_ ?_
      · intro s hs
        obtain ⟨hzdot, _⟩ := herr s hs
        have hV := D.hasDerivAt_lyapunovEnergy hX Y hzdot
        exact ((Real.hasDerivAt_exp _).comp s ((hasDerivAt_id s).const_mul αV)).mul hV
          |>.continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Ici] at hs
        obtain ⟨hzdot, _⟩ := herr s (le_of_lt hs)
        have hzdot0 : HasDerivAt (fun τ ↦ D.Z *ᵥ e τ)
            ((A - L * C) *ᵥ e s + F *ᵥ Δf s) s := by
          simpa using hzdot
        have hV := D.hasDerivAt_lyapunovEnergy hX Y hzdot0
        have hexp : HasDerivAt (fun τ ↦ Real.exp (αV * τ)) (Real.exp (αV * s) * αV) s := by
          simpa using ((hasDerivAt_id s).const_mul αV).exp
        exact (hexp.mul hV).hasDerivWithinAt
      · intro s hs
        rw [interior_Ici] at hs
        have hs0 : 0 ≤ s := le_of_lt hs
        obtain ⟨_, hLip⟩ := herr s hs0
        dsimp only [φ']
        have h1 := hdiss (e s) (Δf s) 0 hLip
        simp only [mulVec_zero, add_zero, euclideanNorm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, mul_zero, sub_zero] at h1
        have hVdot_le : 2 * (((A - L * C) *ᵥ e s + F *ᵥ Δf s) ⬝ᵥ P *ᵥ e s) ≤
            -δ * euclideanNorm (e s) ^ 2 := by
          have hΓ : 0 ≤ euclideanNorm (Γ *ᵥ e s) ^ 2 := sq_nonneg _
          have hΔ : 0 ≤ euclideanNorm (Δf s) ^ 2 := sq_nonneg _
          nlinarith
        have hV_le : D.lyapunovEnergy X (e s) ≤ b * (‖D.Z‖ + 1) ^ 2 * euclideanNorm (e s) ^ 2 := by
          have hXb := (hXbounds (D.Z *ᵥ e s)).2
          have hZn := mulVec_euclideanNorm_le D.Z (e s)
          have hsq : euclideanNorm (D.Z *ᵥ e s) ^ 2 ≤
              (‖D.Z‖ + 1) ^ 2 * euclideanNorm (e s) ^ 2 := by
            have hZn1 : euclideanNorm (D.Z *ᵥ e s) ≤ (‖D.Z‖ + 1) * euclideanNorm (e s) := by
              nlinarith [euclideanNorm_nonneg (e s)]
            calc euclideanNorm (D.Z *ᵥ e s) ^ 2
                ≤ ((‖D.Z‖ + 1) * euclideanNorm (e s)) ^ 2 :=
                  pow_le_pow_left₀ (euclideanNorm_nonneg _) hZn1 2
              _ = (‖D.Z‖ + 1) ^ 2 * euclideanNorm (e s) ^ 2 := by ring
          calc D.lyapunovEnergy X (e s) = (D.Z *ᵥ e s) ⬝ᵥ X *ᵥ (D.Z *ᵥ e s) := rfl
            _ ≤ b * euclideanNorm (D.Z *ᵥ e s) ^ 2 := hXb
            _ ≤ b * ((‖D.Z‖ + 1) ^ 2 * euclideanNorm (e s) ^ 2) :=
                mul_le_mul_of_nonneg_left hsq hb.le
            _ = b * (‖D.Z‖ + 1) ^ 2 * euclideanNorm (e s) ^ 2 := by ring
        have hαV_le : αV * D.lyapunovEnergy X (e s) ≤ δ * euclideanNorm (e s) ^ 2 := by
          dsimp [αV]
          have hden : 0 < b * (‖D.Z‖ + 1) ^ 2 := by positivity
          calc (δ / (b * (‖D.Z‖ + 1) ^ 2)) * D.lyapunovEnergy X (e s)
              ≤ (δ / (b * (‖D.Z‖ + 1) ^ 2)) * (b * (‖D.Z‖ + 1) ^ 2 * euclideanNorm (e s) ^ 2) :=
                mul_le_mul_of_nonneg_left hV_le (by positivity)
            _ = δ * euclideanNorm (e s) ^ 2 := by field_simp
        have hsum_nonpos : αV * D.lyapunovEnergy X (e s) +
            2 * (((A - L * C) *ᵥ e s + F *ᵥ Δf s) ⬝ᵥ P *ᵥ e s) ≤ 0 := by linarith
        have hmul_nonpos :
            Real.exp (αV * s) * αV * D.lyapunovEnergy X (e s) +
              Real.exp (αV * s) * (2 * (((A - L * C) *ᵥ e s + F *ᵥ Δf s) ⬝ᵥ P *ᵥ e s)) =
            Real.exp (αV * s) * (αV * D.lyapunovEnergy X (e s) +
              2 * (((A - L * C) *ᵥ e s + F *ᵥ Δf s) ⬝ᵥ P *ᵥ e s)) := by ring
        rw [hmul_nonpos]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hsum_nonpos
    have hle := hφ_anti (by simp : (0 : ℝ) ∈ Ici 0) ht ht
    dsimp [φ] at hle
    rw [mul_zero, Real.exp_zero, one_mul] at hle
    have hexp_neg : Real.exp (-αV * t) = (Real.exp (αV * t))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    calc D.lyapunovEnergy X (e t)
        = (Real.exp (αV * t))⁻¹ * (Real.exp (αV * t) * D.lyapunovEnergy X (e t)) := by
          field_simp
      _ ≤ (Real.exp (αV * t))⁻¹ * D.lyapunovEnergy X (e 0) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (Real.exp_pos _).le)
      _ = Real.exp (-αV * t) * D.lyapunovEnergy X (e 0) := by rw [hexp_neg]
  have hzdot_t : HasDerivAt (fun s ↦ D.Z *ᵥ e s) ((A - L * C) *ᵥ e t + F *ᵥ Δf t) t := by
    simpa using (herr t ht).1
  have halg_t := halg e (Δf t) t hzdot_t (herr t ht).2
  have hlo := (hZbounds (e t)).1
  have hhi := (hZbounds (e 0)).2
  rw [← D.lyapunovEnergy_eq_P X Y (e t)] at hlo
  rw [← D.lyapunovEnergy_eq_P X Y (e 0)] at hhi
  have hsq_inl : euclideanNorm ((D.N⁻¹ *ᵥ e t) ∘ Sum.inl) ^ 2 ≤
      (c_max / c_min) * Real.exp (-αV * t) *
        euclideanNorm ((D.N⁻¹ *ᵥ e 0) ∘ Sum.inl) ^ 2 := by
    have hnum : c_min * euclideanNorm ((D.N⁻¹ *ᵥ e t) ∘ Sum.inl) ^ 2 ≤
        Real.exp (-αV * t) * (c_max * euclideanNorm ((D.N⁻¹ *ᵥ e 0) ∘ Sum.inl) ^ 2) :=
      hlo.trans (he_decay_V.trans (mul_le_mul_of_nonneg_left hhi (Real.exp_pos _).le))
    have hdiv : euclideanNorm ((D.N⁻¹ *ᵥ e t) ∘ Sum.inl) ^ 2 ≤
        (Real.exp (-αV * t) * (c_max * euclideanNorm ((D.N⁻¹ *ᵥ e 0) ∘ Sum.inl) ^ 2)) /
          c_min :=
      (le_div_iff₀ hcmin).mpr (by linarith)
    calc euclideanNorm ((D.N⁻¹ *ᵥ e t) ∘ Sum.inl) ^ 2
        ≤ (Real.exp (-αV * t) *
            (c_max * euclideanNorm ((D.N⁻¹ *ᵥ e 0) ∘ Sum.inl) ^ 2)) / c_min := hdiv
      _ = (c_max / c_min) * Real.exp (-αV * t) *
            euclideanNorm ((D.N⁻¹ *ᵥ e 0) ∘ Sum.inl) ^ 2 := by ring
  have hnorm_inl : euclideanNorm ((D.N⁻¹ *ᵥ e t) ∘ Sum.inl) ≤
      Real.sqrt (c_max / c_min) * Real.exp (-(αV / 2) * t) *
        euclideanNorm ((D.N⁻¹ *ᵥ e 0) ∘ Sum.inl) := by
    have h1 : euclideanNorm ((D.N⁻¹ *ᵥ e t) ∘ Sum.inl) ^ 2 ≤
        (Real.sqrt (c_max / c_min) * Real.exp (-(αV / 2) * t) *
          euclideanNorm ((D.N⁻¹ *ᵥ e 0) ∘ Sum.inl)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
      have hexp2 : (2 : ℕ) * (-(αV / 2) * t) = -αV * t := by push_cast; ring
      rw [hexp2]
      exact hsq_inl
    have hnonneg : 0 ≤ Real.sqrt (c_max / c_min) * Real.exp (-(αV / 2) * t) *
        euclideanNorm ((D.N⁻¹ *ᵥ e 0) ∘ Sum.inl) := by
      have := euclideanNorm_nonneg ((D.N⁻¹ *ᵥ e 0) ∘ Sum.inl)
      positivity
    nlinarith [euclideanNorm_nonneg ((D.N⁻¹ *ᵥ e t) ∘ Sum.inl), hnonneg]
  have h0_bound : euclideanNorm ((D.N⁻¹ *ᵥ e 0) ∘ Sum.inl) ≤
      (‖D.N⁻¹‖ + 1) * euclideanNorm (e 0) := by
    calc euclideanNorm ((D.N⁻¹ *ᵥ e 0) ∘ Sum.inl)
        ≤ euclideanNorm (D.N⁻¹ *ᵥ e 0) := euclideanNorm_comp_inl_le _
      _ ≤ ‖D.N⁻¹‖ * euclideanNorm (e 0) := mulVec_euclideanNorm_le _ _
      _ ≤ (‖D.N⁻¹‖ + 1) * euclideanNorm (e 0) := by nlinarith [euclideanNorm_nonneg (e 0)]
  calc euclideanNorm (e t)
      ≤ K_alg * euclideanNorm ((D.N⁻¹ *ᵥ e t) ∘ Sum.inl) := halg_t
    _ ≤ K_alg * (Real.sqrt (c_max / c_min) * Real.exp (-(αV / 2) * t) *
          euclideanNorm ((D.N⁻¹ *ᵥ e 0) ∘ Sum.inl)) :=
        mul_le_mul_of_nonneg_left hnorm_inl hK_alg.le
    _ ≤ K_alg * (Real.sqrt (c_max / c_min) * Real.exp (-(αV / 2) * t) *
          ((‖D.N⁻¹‖ + 1) * euclideanNorm (e 0))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h0_bound (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le))
          hK_alg.le
    _ = K * Real.exp (-(αV / 2) * t) * euclideanNorm (e 0) := by
        dsimp [K]; ring

/-- Uniform Lyapunov stability and asymptotic convergence (`t → ∞`) at zero disturbance `w = 0`
under `IsP1Feasible`. -/
theorem theorem_HInfty_observer_lyapunov_stable (D : DescriptorDecomposition n_d n_a)
    {A : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ} {F : Matrix (n_d ⊕ n_a) n_f ℝ}
    {C : Matrix p (n_d ⊕ n_a) ℝ} {B_w : Matrix (n_d ⊕ n_a) q ℝ} {D_w : Matrix p q ℝ}
    {G : Matrix n_g (n_d ⊕ n_a) ℝ} {Γ : Matrix n_m (n_d ⊕ n_a) ℝ}
    {X : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ} {R : Matrix p (n_d ⊕ n_a) ℝ}
    {Y : Matrix n_a (n_d ⊕ n_a) ℝ} {ε γ : ℝ}
    (hP1 : IsP1Feasible D A F C B_w D_w G Γ X R Y ε γ) :
    let P := X * D.Z + D.perpT * Y
    let L := (Pᵀ)⁻¹ * Rᵀ
    (∀ η_out > 0, ∃ η > 0, ∀ e Δf,
      IsNDAEErrorTrajectory D.Z A F C B_w D_w G L e Δf 0 →
      euclideanNorm (e 0) < η → ∀ t : ℝ, 0 ≤ t → euclideanNorm (e t) < η_out) ∧
    (∀ e Δf, IsNDAEErrorTrajectory D.Z A F C B_w D_w G L e Δf 0 →
      Tendsto e atTop (𝓝 0)) := by
  intro P L
  obtain ⟨K, α, hK, hα, hdecay⟩ := theorem_HInfty_observer_zero_disturbance_exp_decay D hP1
  constructor
  · intro ε_out hε_out
    refine ⟨ε_out / K, div_pos hε_out hK, fun e Δf herr he0 t ht ↦ ?_⟩
    have hexp : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc euclideanNorm (e t)
        ≤ K * Real.exp (-α * t) * euclideanNorm (e 0) := hdecay e Δf herr t ht
      _ ≤ K * 1 * euclideanNorm (e 0) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hK.le) (euclideanNorm_nonneg _)
      _ < K * 1 * (ε_out / K) :=
          mul_lt_mul_of_pos_left he0 (by positivity)
      _ = ε_out := by field_simp
  · intro e Δf herr
    rw [tendsto_pi_nhds]
    intro i
    have hnorm_zero : Tendsto (fun t ↦ euclideanNorm (e t)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
        (Eventually.of_forall fun t ↦ euclideanNorm_nonneg (e t))
        (eventually_ge_atTop 0 |>.mono fun t ht ↦ hdecay e Δf herr t ht)
      have hneg : Tendsto (fun t ↦ -α * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) tendsto_id
      have hexp : Tendsto (fun t ↦ K * Real.exp (-α * t) * euclideanNorm (e 0)) atTop
          (𝓝 (K * 0 * euclideanNorm (e 0))) :=
        ((Real.tendsto_exp_atBot.comp hneg).const_mul K).mul_const _
      simpa using hexp
    refine squeeze_zero_norm' ?_ hnorm_zero
    filter_upwards with t
    have hi : |e t i| ^ 2 ≤ euclideanNorm (e t) ^ 2 := by
      rw [euclideanNorm_sq_eq_dotProduct, sq_abs, dotProduct, sq]
      exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (e t j)) (Finset.mem_univ i)
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg (e t i), euclideanNorm_nonneg (e t)]

private lemma mulVec_aestronglyMeasurable {ι₁ ι₂ : Type*} [Fintype ι₂]
    {s : Set ℝ} (M : Matrix ι₁ ι₂ ℝ) {f : ℝ → ι₂ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict s)) (i : ι₁) :
    AEStronglyMeasurable (fun t ↦ (M *ᵥ f t) i) (volume.restrict s) := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.univ.aestronglyMeasurable_fun_sum fun j _ ↦
    ((continuous_apply j).comp_aestronglyMeasurable hf).const_mul (M i j)

private lemma euclideanNorm_sq_integrableOn_Ioc_of_matrix {ι₁ ι₂ : Type*} [Fintype ι₁]
    [Fintype ι₂] (M : Matrix ι₁ ι₂ ℝ) {e : ℝ → ι₂ → ℝ} {T : ℝ}
    (he_m : AEStronglyMeasurable e (volume.restrict (Ici 0)))
    (he_int : IntegrableOn (fun t ↦ euclideanNorm (e t) ^ 2) (Ioc 0 T) volume) :
    IntegrableOn (fun t ↦ euclideanNorm (M *ᵥ e t) ^ 2) (Ioc 0 T) volume := by
  classical
  have hsub : Ioc (0 : ℝ) T ⊆ Ici 0 := fun _ hx ↦ hx.1.le
  have hmv : ∀ i, AEStronglyMeasurable (fun t ↦ (M *ᵥ e t) i) (volume.restrict (Ioc 0 T)) :=
    mulVec_aestronglyMeasurable M (he_m.mono_set hsub)
  have hsq_asm : AEStronglyMeasurable (fun t ↦ euclideanNorm (M *ᵥ e t) ^ 2)
      (volume.restrict (Ioc 0 T)) := by
    have hrew : (fun t ↦ euclideanNorm (M *ᵥ e t) ^ 2) = fun t ↦ ∑ i : ι₁, (M *ᵥ e t) i ^ 2 := by
      ext t
      rw [euclideanNorm_sq_eq_dotProduct]
      simp [dotProduct, sq]
    rw [hrew]
    exact Finset.univ.aestronglyMeasurable_fun_sum fun i _ ↦ (hmv i).pow 2
  refine (he_int.const_mul (‖M‖ ^ 2)).mono' hsq_asm (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h1 := mulVec_euclideanNorm_le M (e t)
  calc euclideanNorm (M *ᵥ e t) ^ 2 ≤ (‖M‖ * euclideanNorm (e t)) ^ 2 :=
        pow_le_pow_left₀ (euclideanNorm_nonneg _) h1 2
    _ = ‖M‖ ^ 2 * euclideanNorm (e t) ^ 2 := by ring

omit [DecidableEq n_d] [DecidableEq n_a] [DecidableEq n_f] [DecidableEq q] in
private lemma intervalIntegrable_Vdot
    (A P : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ) (F : Matrix (n_d ⊕ n_a) n_f ℝ)
    (C : Matrix p (n_d ⊕ n_a) ℝ) (B_w : Matrix (n_d ⊕ n_a) q ℝ) (D_w : Matrix p q ℝ)
    (L : Matrix (n_d ⊕ n_a) p ℝ)
    {e : ℝ → n_d ⊕ n_a → ℝ} {Δf : ℝ → n_f → ℝ} {w : ℝ → q → ℝ}
    (he_m : AEStronglyMeasurable e (volume.restrict (Ici 0)))
    (hΔ_m : AEStronglyMeasurable Δf (volume.restrict (Ici 0)))
    (hw_m : AEStronglyMeasurable w (volume.restrict (Ici 0)))
    {T : ℝ} (hT : 0 ≤ T)
    (he_int : IntervalIntegrable (fun t ↦ euclideanNorm (e t) ^ 2) volume 0 T)
    (hΔ_int : IntervalIntegrable (fun t ↦ euclideanNorm (Δf t) ^ 2) volume 0 T)
    (hw_int : IntervalIntegrable (fun t ↦ euclideanNorm (w t) ^ 2) volume 0 T) :
    IntervalIntegrable
      (fun t ↦ 2 * (((A - L * C) *ᵥ e t + F *ᵥ Δf t + (B_w - L * D_w) *ᵥ w t) ⬝ᵥ P *ᵥ e t))
      volume 0 T := by
  classical
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at he_int hΔ_int hw_int ⊢
  have hsub : Ioc (0 : ℝ) T ⊆ Ici 0 := fun _ hx ↦ hx.1.le
  have he_m' := he_m.mono_set hsub
  have hΔ_m' := hΔ_m.mono_set hsub
  have hw_m' := hw_m.mono_set hsub
  have hsum_asm :
      AEStronglyMeasurable
        (fun t ↦ 2 * (((A - L * C) *ᵥ e t + F *ᵥ Δf t + (B_w - L * D_w) *ᵥ w t) ⬝ᵥ P *ᵥ e t))
        (volume.restrict (Ioc 0 T)) := by
    refine AEStronglyMeasurable.const_mul ?_ 2
    simp only [dotProduct, Pi.add_apply]
    refine Finset.univ.aestronglyMeasurable_fun_sum fun i _ ↦ ?_
    exact (((mulVec_aestronglyMeasurable (A - L * C) he_m' i).add
      (mulVec_aestronglyMeasurable F hΔ_m' i)).add
      (mulVec_aestronglyMeasurable (B_w - L * D_w) hw_m' i)).mul
      (mulVec_aestronglyMeasurable P he_m' i)
  let K : ℝ := 2 * (‖P‖ * (‖A - L * C‖ + ‖F‖ + ‖B_w - L * D_w‖ + 1))
  have hmaj_int : IntegrableOn
      (fun t ↦ K * (euclideanNorm (e t) ^ 2 + euclideanNorm (Δf t) ^ 2 + euclideanNorm (w t) ^ 2))
      (Ioc 0 T) :=
    ((he_int.add hΔ_int).add hw_int).const_mul K
  refine hmaj_int.mono' hsum_asm (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
  have he_nn := euclideanNorm_nonneg (e t)
  have hΔ_nn := euclideanNorm_nonneg (Δf t)
  have hw_nn := euclideanNorm_nonneg (w t)
  have h1 := abs_dotProduct_le_euclideanNorm
    ((A - L * C) *ᵥ e t + F *ᵥ Δf t + (B_w - L * D_w) *ᵥ w t) (P *ᵥ e t)
  have h2 : euclideanNorm ((A - L * C) *ᵥ e t + F *ᵥ Δf t + (B_w - L * D_w) *ᵥ w t) ≤
      ‖A - L * C‖ * euclideanNorm (e t) + ‖F‖ * euclideanNorm (Δf t) +
        ‖B_w - L * D_w‖ * euclideanNorm (w t) := by
    calc euclideanNorm ((A - L * C) *ᵥ e t + F *ᵥ Δf t + (B_w - L * D_w) *ᵥ w t)
        ≤ euclideanNorm ((A - L * C) *ᵥ e t + F *ᵥ Δf t) +
            euclideanNorm ((B_w - L * D_w) *ᵥ w t) := euclideanNorm_add_le _ _
      _ ≤ (euclideanNorm ((A - L * C) *ᵥ e t) + euclideanNorm (F *ᵥ Δf t)) +
            ‖B_w - L * D_w‖ * euclideanNorm (w t) :=
          add_le_add (euclideanNorm_add_le _ _) (mulVec_euclideanNorm_le _ _)
      _ ≤ _ := add_le_add
          (add_le_add (mulVec_euclideanNorm_le _ _) (mulVec_euclideanNorm_le _ _)) le_rfl
  have h3 := mulVec_euclideanNorm_le P (e t)
  have h2_nn : 0 ≤ ‖A - L * C‖ * euclideanNorm (e t) + ‖F‖ * euclideanNorm (Δf t) +
      ‖B_w - L * D_w‖ * euclideanNorm (w t) := by positivity
  have hnorm_sum :
      (‖A - L * C‖ * euclideanNorm (e t) + ‖F‖ * euclideanNorm (Δf t) +
          ‖B_w - L * D_w‖ * euclideanNorm (w t)) *
        (‖P‖ * euclideanNorm (e t)) ≤
      ‖P‖ * (‖A - L * C‖ + ‖F‖ + ‖B_w - L * D_w‖ + 1) *
        (euclideanNorm (e t) ^ 2 + euclideanNorm (Δf t) ^ 2 + euclideanNorm (w t) ^ 2) := by
    have heΔ : euclideanNorm (e t) * euclideanNorm (Δf t) ≤
        euclideanNorm (e t) ^ 2 + euclideanNorm (Δf t) ^ 2 := by
      nlinarith [sq_nonneg (euclideanNorm (e t) - euclideanNorm (Δf t))]
    have hew : euclideanNorm (e t) * euclideanNorm (w t) ≤
        euclideanNorm (e t) ^ 2 + euclideanNorm (w t) ^ 2 := by
      nlinarith [sq_nonneg (euclideanNorm (e t) - euclideanNorm (w t))]
    have hmid : ‖A - L * C‖ * euclideanNorm (e t) ^ 2 +
          ‖F‖ * (euclideanNorm (e t) * euclideanNorm (Δf t)) +
          ‖B_w - L * D_w‖ * (euclideanNorm (e t) * euclideanNorm (w t)) ≤
        (‖A - L * C‖ + ‖F‖ + ‖B_w - L * D_w‖ + 1) *
          (euclideanNorm (e t) ^ 2 + euclideanNorm (Δf t) ^ 2 + euclideanNorm (w t) ^ 2) := by
      have hF : ‖F‖ * (euclideanNorm (e t) * euclideanNorm (Δf t)) ≤
          ‖F‖ * (euclideanNorm (e t) ^ 2 + euclideanNorm (Δf t) ^ 2) :=
        mul_le_mul_of_nonneg_left heΔ (norm_nonneg F)
      have hBw : ‖B_w - L * D_w‖ * (euclideanNorm (e t) * euclideanNorm (w t)) ≤
          ‖B_w - L * D_w‖ * (euclideanNorm (e t) ^ 2 + euclideanNorm (w t) ^ 2) :=
        mul_le_mul_of_nonneg_left hew (norm_nonneg (B_w - L * D_w))
      nlinarith [norm_nonneg (A - L * C), norm_nonneg F, norm_nonneg (B_w - L * D_w),
        sq_nonneg (euclideanNorm (e t)), sq_nonneg (euclideanNorm (Δf t)),
        sq_nonneg (euclideanNorm (w t))]
    calc (‖A - L * C‖ * euclideanNorm (e t) + ‖F‖ * euclideanNorm (Δf t) +
            ‖B_w - L * D_w‖ * euclideanNorm (w t)) * (‖P‖ * euclideanNorm (e t))
        = ‖P‖ * (‖A - L * C‖ * euclideanNorm (e t) ^ 2 +
            ‖F‖ * (euclideanNorm (e t) * euclideanNorm (Δf t)) +
            ‖B_w - L * D_w‖ * (euclideanNorm (e t) * euclideanNorm (w t))) := by ring
      _ ≤ ‖P‖ * ((‖A - L * C‖ + ‖F‖ + ‖B_w - L * D_w‖ + 1) *
            (euclideanNorm (e t) ^ 2 + euclideanNorm (Δf t) ^ 2 + euclideanNorm (w t) ^ 2)) :=
          mul_le_mul_of_nonneg_left hmid (norm_nonneg P)
      _ = _ := by ring
  have h13 : |((A - L * C) *ᵥ e t + F *ᵥ Δf t + (B_w - L * D_w) *ᵥ w t) ⬝ᵥ P *ᵥ e t| ≤
      (‖A - L * C‖ * euclideanNorm (e t) + ‖F‖ * euclideanNorm (Δf t) +
          ‖B_w - L * D_w‖ * euclideanNorm (w t)) *
        (‖P‖ * euclideanNorm (e t)) :=
    h1.trans (mul_le_mul h2 h3 (euclideanNorm_nonneg _) h2_nn)
  dsimp [K]
  linarith [h13.trans hnorm_sum]

/-- Finite-horizon `[0, T]` energy dissipation inequality under `IsP1Feasible`: if `e 0 = 0`, then
`V(e(T)) + ∫_0^T ‖Γ e‖² + δ ∫_0^T (‖e‖² + ‖Δf‖² + ‖w‖²) ≤ γ ∫_0^T ‖w‖²`. -/
theorem theorem_HInfty_observer_L2_gain_finite (D : DescriptorDecomposition n_d n_a)
    {A : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ} {F : Matrix (n_d ⊕ n_a) n_f ℝ}
    {C : Matrix p (n_d ⊕ n_a) ℝ} {B_w : Matrix (n_d ⊕ n_a) q ℝ} {D_w : Matrix p q ℝ}
    {G : Matrix n_g (n_d ⊕ n_a) ℝ} {Γ : Matrix n_m (n_d ⊕ n_a) ℝ}
    {X : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ} {R : Matrix p (n_d ⊕ n_a) ℝ}
    {Y : Matrix n_a (n_d ⊕ n_a) ℝ} {ε γ : ℝ}
    (hP1 : IsP1Feasible D A F C B_w D_w G Γ X R Y ε γ) :
    let P := X * D.Z + D.perpT * Y
    let L := (Pᵀ)⁻¹ * Rᵀ
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (e : ℝ → n_d ⊕ n_a → ℝ) (Δf : ℝ → n_f → ℝ) (w : ℝ → q → ℝ),
        IsNDAEErrorTrajectory D.Z A F C B_w D_w G L e Δf w →
        e 0 = 0 →
        AEStronglyMeasurable e (volume.restrict (Ici 0)) →
        AEStronglyMeasurable Δf (volume.restrict (Ici 0)) →
        AEStronglyMeasurable w (volume.restrict (Ici 0)) →
        ∀ T : ℝ, 0 ≤ T →
          IntervalIntegrable (fun t ↦ euclideanNorm (e t) ^ 2) volume 0 T →
          IntervalIntegrable (fun t ↦ euclideanNorm (Δf t) ^ 2) volume 0 T →
          IntervalIntegrable (fun t ↦ euclideanNorm (w t) ^ 2) volume 0 T →
          D.lyapunovEnergy X (e T) +
            (∫ t in (0 : ℝ)..T, euclideanNorm (Γ *ᵥ e t) ^ 2) +
            δ * ∫ t in (0 : ℝ)..T,
              (euclideanNorm (e t) ^ 2 + euclideanNorm (Δf t) ^ 2 + euclideanNorm (w t) ^ 2) ≤
            γ * ∫ t in (0 : ℝ)..T, euclideanNorm (w t) ^ 2 := by
  intro P L
  obtain ⟨hX, hε, _, hPunit, hLMI⟩ := hP1
  obtain ⟨δ, hδ, hdiss⟩ := sProcedure_lmi_dissipation A F C B_w D_w G Γ hPunit R hε.le hLMI
  refine ⟨δ, hδ, fun e Δf w herr he0 he_m hΔ_m hw_m T hT he_int hΔ_int hw_int ↦ ?_⟩
  have hVderiv : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun s ↦ D.lyapunovEnergy X (e s))
        (2 * (((A - L * C) *ᵥ e t + F *ᵥ Δf t + (B_w - L * D_w) *ᵥ w t) ⬝ᵥ P *ᵥ e t)) t := by
    intro t ht
    rw [uIcc_of_le hT] at ht
    exact D.hasDerivAt_lyapunovEnergy hX Y (herr t ht.1).1
  have hVdot_int := intervalIntegrable_Vdot A P F C B_w D_w L he_m hΔ_m hw_m hT he_int hΔ_int hw_int
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hVderiv hVdot_int
  have hV0 : D.lyapunovEnergy X (e 0) = 0 := by
    simp only [DescriptorDecomposition.lyapunovEnergy_def, he0, mulVec_zero, dotProduct_zero]
  rw [hV0, sub_zero] at hFTC
  have hΓ_int : IntervalIntegrable (fun t ↦ euclideanNorm (Γ *ᵥ e t) ^ 2) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at he_int ⊢
    exact euclideanNorm_sq_integrableOn_Ioc_of_matrix Γ he_m he_int
  have hRHS_int : IntervalIntegrable
      (fun t ↦ γ * euclideanNorm (w t) ^ 2 -
        δ * (euclideanNorm (e t) ^ 2 + euclideanNorm (Δf t) ^ 2 + euclideanNorm (w t) ^ 2))
      volume 0 T :=
    (hw_int.const_mul γ).sub (((he_int.add hΔ_int).add hw_int).const_mul δ)
  have hLHS_int := hVdot_int.add hΓ_int
  have hpoint : ∀ t ∈ Icc (0 : ℝ) T,
      2 * (((A - L * C) *ᵥ e t + F *ᵥ Δf t + (B_w - L * D_w) *ᵥ w t) ⬝ᵥ P *ᵥ e t) +
        euclideanNorm (Γ *ᵥ e t) ^ 2 ≤
      γ * euclideanNorm (w t) ^ 2 -
        δ * (euclideanNorm (e t) ^ 2 + euclideanNorm (Δf t) ^ 2 + euclideanNorm (w t) ^ 2) := by
    intro t ht
    have h1 := hdiss (e t) (Δf t) (w t) (herr t ht.1).2
    linarith
  have hint_le := intervalIntegral.integral_mono_on hT hLHS_int hRHS_int hpoint
  rw [intervalIntegral.integral_add hVdot_int hΓ_int,
    intervalIntegral.integral_sub (hw_int.const_mul γ)
      (((he_int.add hΔ_int).add hw_int).const_mul δ), hFTC] at hint_le
  simp only [intervalIntegral.integral_const_mul] at hint_le
  linarith

/-- Global `[0, ∞)` $L_2$-gain dissipation inequality under `IsP1Feasible`: every `L²([0, ∞))`
disturbance yields `L²([0, ∞))` output performance `Γ *ᵥ e` satisfying
`∫ t in Ici 0, ‖Γ *ᵥ e t‖² + δ * ∫ t in Ici 0, ‖w t‖² ≤ γ * ∫ t in Ici 0, ‖w t‖²`. -/
theorem theorem_HInfty_observer_L2_gain_Ici (D : DescriptorDecomposition n_d n_a)
    {A : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ} {F : Matrix (n_d ⊕ n_a) n_f ℝ}
    {C : Matrix p (n_d ⊕ n_a) ℝ} {B_w : Matrix (n_d ⊕ n_a) q ℝ} {D_w : Matrix p q ℝ}
    {G : Matrix n_g (n_d ⊕ n_a) ℝ} {Γ : Matrix n_m (n_d ⊕ n_a) ℝ}
    {X : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ} {R : Matrix p (n_d ⊕ n_a) ℝ}
    {Y : Matrix n_a (n_d ⊕ n_a) ℝ} {ε γ : ℝ}
    (hP1 : IsP1Feasible D A F C B_w D_w G Γ X R Y ε γ) :
    let P := X * D.Z + D.perpT * Y
    let L := (Pᵀ)⁻¹ * Rᵀ
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (e : ℝ → n_d ⊕ n_a → ℝ) (Δf : ℝ → n_f → ℝ) (w : ℝ → q → ℝ),
        IsNDAEErrorTrajectory D.Z A F C B_w D_w G L e Δf w →
        e 0 = 0 →
        AEStronglyMeasurable e (volume.restrict (Ici 0)) →
        AEStronglyMeasurable Δf (volume.restrict (Ici 0)) →
        AEStronglyMeasurable w (volume.restrict (Ici 0)) →
        (∀ T : ℝ, 0 ≤ T →
          IntervalIntegrable (fun t ↦ euclideanNorm (e t) ^ 2) volume 0 T ∧
          IntervalIntegrable (fun t ↦ euclideanNorm (Δf t) ^ 2) volume 0 T) →
        IntegrableOn (fun t ↦ euclideanNorm (w t) ^ 2) (Ici 0) →
        IntegrableOn (fun t ↦ euclideanNorm (Γ *ᵥ e t) ^ 2) (Ici 0) ∧
        (∫ t in Ici (0 : ℝ), euclideanNorm (Γ *ᵥ e t) ^ 2) +
          δ * ∫ t in Ici (0 : ℝ), euclideanNorm (w t) ^ 2 ≤
          γ * ∫ t in Ici (0 : ℝ), euclideanNorm (w t) ^ 2 := by
  intro P L
  obtain ⟨δ, hδ, hfin⟩ := theorem_HInfty_observer_L2_gain_finite D hP1
  obtain ⟨hX, _, hγ, _, _⟩ := hP1
  refine ⟨δ, hδ, fun e Δf w herr he0 he_m hΔ_m hw_m hloc hw_int ↦ ?_⟩
  have hw_Ioi : IntegrableOn (fun t ↦ euclideanNorm (w t) ^ 2) (Ioi 0) :=
    hw_int.mono_set Ioi_subset_Ici_self
  have hbound_T : ∀ T : ℝ, 0 ≤ T →
      (∫ t in (0 : ℝ)..T, euclideanNorm (Γ *ᵥ e t) ^ 2) +
        δ * ∫ t in (0 : ℝ)..T, euclideanNorm (w t) ^ 2 ≤
      γ * ∫ t in (0 : ℝ)..T, euclideanNorm (w t) ^ 2 := by
    intro T hT
    obtain ⟨he_int, hΔ_int⟩ := hloc T hT
    have hw_T : IntervalIntegrable (fun t ↦ euclideanNorm (w t) ^ 2) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
        (hw_int.mono_set fun _ hx ↦ hx.1.le)
    have hV_nonneg : 0 ≤ D.lyapunovEnergy X (e T) := by
      simpa [DescriptorDecomposition.lyapunovEnergy, star_trivial] using
        hX.posSemidef.dotProduct_mulVec_nonneg (D.Z *ᵥ e T)
    have hint_w_le :
        ∫ t in (0 : ℝ)..T, euclideanNorm (w t) ^ 2 ≤
          ∫ t in (0 : ℝ)..T,
            (euclideanNorm (e t) ^ 2 + euclideanNorm (Δf t) ^ 2 + euclideanNorm (w t) ^ 2) :=
      intervalIntegral.integral_mono_on hT hw_T ((he_int.add hΔ_int).add hw_T)
        fun t _ ↦ by linarith [sq_nonneg (euclideanNorm (e t)), sq_nonneg (euclideanNorm (Δf t))]
    have hδw := mul_le_mul_of_nonneg_left hint_w_le hδ.le
    have hmain := hfin e Δf w herr he0 he_m hΔ_m hw_m T hT he_int hΔ_int hw_T
    linarith
  let M_bound : ℝ := γ * ∫ t in Ioi (0 : ℝ), euclideanNorm (w t) ^ 2
  have hΓ_loc : ∀ n : ℕ, IntegrableOn (fun t ↦ euclideanNorm (Γ *ᵥ e t) ^ 2) (Ioc 0 (n : ℝ)) := by
    intro n
    have hT : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    obtain ⟨he_int, _⟩ := hloc n hT
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at he_int
    exact euclideanNorm_sq_integrableOn_Ioc_of_matrix Γ he_m he_int
  have hΓ_bound_nat : ∀ n : ℕ,
      (∫ t in (0 : ℝ)..(n : ℝ), ‖euclideanNorm (Γ *ᵥ e t) ^ 2‖) ≤ M_bound := by
    intro n
    have hT : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hnorm_eq : (∫ t in (0 : ℝ)..(n : ℝ), ‖euclideanNorm (Γ *ᵥ e t) ^ 2‖) =
        ∫ t in (0 : ℝ)..(n : ℝ), euclideanNorm (Γ *ᵥ e t) ^ 2 := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rw [hnorm_eq]
    have hw_nonneg : 0 ≤ ∫ t in (0 : ℝ)..(n : ℝ), euclideanNorm (w t) ^ 2 :=
      intervalIntegral.integral_nonneg hT fun t _ ↦ sq_nonneg _
    have hw_le_Ioi : (∫ t in (0 : ℝ)..(n : ℝ), euclideanNorm (w t) ^ 2) ≤
        ∫ t in Ioi (0 : ℝ), euclideanNorm (w t) ^ 2 := by
      rw [intervalIntegral.integral_of_le hT]
      exact setIntegral_mono_set hw_Ioi (ae_of_all _ fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun _ hx ↦ Ioc_subset_Ioi_self hx)
    have hγw := mul_le_mul_of_nonneg_left hw_le_Ioi hγ.le
    have hδw : 0 ≤ δ * ∫ t in (0 : ℝ)..(n : ℝ), euclideanNorm (w t) ^ 2 :=
      mul_nonneg hδ.le hw_nonneg
    have h1 := hbound_T n hT
    dsimp [M_bound]
    linarith
  have hΓ_Ioi : IntegrableOn (fun t ↦ euclideanNorm (Γ *ᵥ e t) ^ 2) (Ioi 0) :=
    integrableOn_Ioi_of_intervalIntegral_norm_bounded M_bound 0 hΓ_loc tendsto_natCast_atTop_atTop
      (Eventually.of_forall hΓ_bound_nat)
  have hΓ_Ici : IntegrableOn (fun t ↦ euclideanNorm (Γ *ᵥ e t) ^ 2) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr hΓ_Ioi
  refine ⟨hΓ_Ici, ?_⟩
  have ht_lhs : Tendsto
      (fun n : ℕ ↦ (∫ t in (0 : ℝ)..(n : ℝ), euclideanNorm (Γ *ᵥ e t) ^ 2) +
        δ * ∫ t in (0 : ℝ)..(n : ℝ), euclideanNorm (w t) ^ 2) atTop
      (𝓝 ((∫ t in Ioi (0 : ℝ), euclideanNorm (Γ *ᵥ e t) ^ 2) +
        δ * ∫ t in Ioi (0 : ℝ), euclideanNorm (w t) ^ 2)) :=
    (intervalIntegral_tendsto_integral_Ioi 0 hΓ_Ioi tendsto_natCast_atTop_atTop).add
      ((intervalIntegral_tendsto_integral_Ioi 0 hw_Ioi tendsto_natCast_atTop_atTop).const_mul δ)
  have ht_rhs : Tendsto
      (fun n : ℕ ↦ γ * ∫ t in (0 : ℝ)..(n : ℝ), euclideanNorm (w t) ^ 2) atTop
      (𝓝 (γ * ∫ t in Ioi (0 : ℝ), euclideanNorm (w t) ^ 2)) :=
    (intervalIntegral_tendsto_integral_Ioi 0 hw_Ioi tendsto_natCast_atTop_atTop).const_mul γ
  have hle_Ioi := le_of_tendsto_of_tendsto' ht_lhs ht_rhs fun n ↦ hbound_T n (Nat.cast_nonneg n)
  rwa [← integral_Ici_eq_integral_Ioi, ← integral_Ici_eq_integral_Ioi] at hle_Ioi

/-- Strict $L_2$-gain inequality `‖Γ e‖²_{L²} < γ ‖w‖²_{L²}` for any non-trivial `L²` disturbance
(`0 < ∫ t in Ici 0, ‖w t‖²`). -/
theorem theorem_HInfty_observer_L2_gain_strict_of_pos (D : DescriptorDecomposition n_d n_a)
    {A : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ} {F : Matrix (n_d ⊕ n_a) n_f ℝ}
    {C : Matrix p (n_d ⊕ n_a) ℝ} {B_w : Matrix (n_d ⊕ n_a) q ℝ} {D_w : Matrix p q ℝ}
    {G : Matrix n_g (n_d ⊕ n_a) ℝ} {Γ : Matrix n_m (n_d ⊕ n_a) ℝ}
    {X : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ} {R : Matrix p (n_d ⊕ n_a) ℝ}
    {Y : Matrix n_a (n_d ⊕ n_a) ℝ} {ε γ : ℝ}
    (hP1 : IsP1Feasible D A F C B_w D_w G Γ X R Y ε γ)
    {e : ℝ → n_d ⊕ n_a → ℝ} {Δf : ℝ → n_f → ℝ} {w : ℝ → q → ℝ}
    (herr : IsNDAEErrorTrajectory D.Z A F C B_w D_w G (((X * D.Z + D.perpT * Y)ᵀ)⁻¹ * Rᵀ)
      e Δf w)
    (he0 : e 0 = 0)
    (he_m : AEStronglyMeasurable e (volume.restrict (Ici 0)))
    (hΔ_m : AEStronglyMeasurable Δf (volume.restrict (Ici 0)))
    (hw_m : AEStronglyMeasurable w (volume.restrict (Ici 0)))
    (hloc : ∀ T : ℝ, 0 ≤ T →
      IntervalIntegrable (fun t ↦ euclideanNorm (e t) ^ 2) volume 0 T ∧
      IntervalIntegrable (fun t ↦ euclideanNorm (Δf t) ^ 2) volume 0 T)
    (hw_int : IntegrableOn (fun t ↦ euclideanNorm (w t) ^ 2) (Ici 0))
    (hw_pos : 0 < ∫ t in Ici (0 : ℝ), euclideanNorm (w t) ^ 2) :
    ∫ t in Ici (0 : ℝ), euclideanNorm (Γ *ᵥ e t) ^ 2 <
      γ * ∫ t in Ici (0 : ℝ), euclideanNorm (w t) ^ 2 := by
  obtain ⟨δ, hδ, hIci⟩ := theorem_HInfty_observer_L2_gain_Ici D hP1
  have h1 := (hIci e Δf w herr he0 he_m hΔ_m hw_m hloc hw_int).2
  have hδw : 0 < δ * ∫ t in Ici (0 : ℝ), euclideanNorm (w t) ^ 2 := mul_pos hδ hw_pos
  linarith

/-- Any `IsP1Feasible` solution `(X, R, Y, ε, γ)` yields observer gain `L = (Pᵀ)⁻¹ * Rᵀ`
achieving `IsHInftyStable` with attenuation level `γ`. -/
theorem theorem_HInfty_observer_isHInftyStable (D : DescriptorDecomposition n_d n_a)
    {A : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ} {F : Matrix (n_d ⊕ n_a) n_f ℝ}
    {C : Matrix p (n_d ⊕ n_a) ℝ} {B_w : Matrix (n_d ⊕ n_a) q ℝ} {D_w : Matrix p q ℝ}
    {G : Matrix n_g (n_d ⊕ n_a) ℝ} {Γ : Matrix n_m (n_d ⊕ n_a) ℝ}
    {X : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ} {R : Matrix p (n_d ⊕ n_a) ℝ}
    {Y : Matrix n_a (n_d ⊕ n_a) ℝ} {ε γ : ℝ}
    (hP1 : IsP1Feasible D A F C B_w D_w G Γ X R Y ε γ) :
    let P := X * D.Z + D.perpT * Y
    IsHInftyStable D.Z A F C B_w D_w G Γ ((Pᵀ)⁻¹ * Rᵀ) γ := by
  obtain ⟨hstab, hconv⟩ := theorem_HInfty_observer_lyapunov_stable D hP1
  obtain ⟨δ, _, hIci⟩ := theorem_HInfty_observer_L2_gain_Ici D hP1
  refine ⟨hstab, hconv, fun e Δf w herr he0 he_m hΔ_m hw_m hloc hw_int ↦ ?_⟩
  obtain ⟨hΓ_int, hle⟩ := hIci e Δf w herr he0 he_m hΔ_m hw_m hloc hw_int
  have hw_nonneg : 0 ≤ ∫ t in Ici (0 : ℝ), euclideanNorm (w t) ^ 2 :=
    setIntegral_nonneg measurableSet_Ici fun t _ ↦ sq_nonneg _
  exact ⟨hΓ_int, by nlinarith⟩

/-- Plant-and-observer trajectory guarantees under `IsP1Feasible`: for any plant trajectory `x`
(`IsNDAETrajectory`) and observer trajectory `xHat` (`IsNDAEObserverTrajectory`) with gain
`L = (Pᵀ)⁻¹ * Rᵀ` satisfying the Lipschitz bound along `[0, ∞)`, `(1)` when `w = 0`, `x t - xHat t`
decays exponentially and converges to `0` as `t → ∞`, and `(2)` when `x 0 = xHat 0`, the
performance output `Γ *ᵥ (x t - xHat t)` satisfies the global `L²`-gain bound with level `γ`. -/
theorem theorem_HInfty_observer_trajectories {n_u n_q : Type*} [Fintype n_u] [Fintype n_q]
    (D : DescriptorDecomposition n_d n_a)
    {A : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ} {F : Matrix (n_d ⊕ n_a) n_f ℝ}
    {f : (n_d ⊕ n_a → ℝ) → (n_f → ℝ)}
    {C : Matrix p (n_d ⊕ n_a) ℝ} {B_u : Matrix (n_d ⊕ n_a) n_u ℝ}
    {B_q : Matrix (n_d ⊕ n_a) n_q ℝ} {B_w : Matrix (n_d ⊕ n_a) q ℝ} {D_w : Matrix p q ℝ}
    {G : Matrix n_g (n_d ⊕ n_a) ℝ} {Γ : Matrix n_m (n_d ⊕ n_a) ℝ}
    {H : n_d ⊕ n_a → ℝ} {ω₀ : ℝ}
    {X : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ} {R : Matrix p (n_d ⊕ n_a) ℝ}
    {Y : Matrix n_a (n_d ⊕ n_a) ℝ} {ε γ : ℝ}
    (hP1 : IsP1Feasible D A F C B_w D_w G Γ X R Y ε γ) :
    let P := X * D.Z + D.perpT * Y
    let L := (Pᵀ)⁻¹ * Rᵀ
    (∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      ∀ (u : ℝ → n_u → ℝ) (qBar : ℝ → n_q → ℝ)
        (x xHat : ℝ → n_d ⊕ n_a → ℝ) (y yHat : ℝ → p → ℝ),
        IsNDAETrajectory D.Z A F f C B_u B_q B_w D_w H ω₀ u qBar 0 x y →
        IsNDAEObserverTrajectory D.Z A F f C L B_u B_q H ω₀ u qBar y xHat yHat →
        (∀ t : ℝ, 0 ≤ t →
          euclideanNorm (f (x t) - f (xHat t)) ≤ euclideanNorm (G *ᵥ (x t - xHat t))) →
        (∀ t : ℝ, 0 ≤ t →
          euclideanNorm (x t - xHat t) ≤ K * Real.exp (-α * t) * euclideanNorm (x 0 - xHat 0)) ∧
        Tendsto (fun t ↦ x t - xHat t) atTop (𝓝 0)) ∧
    (∀ (u : ℝ → n_u → ℝ) (qBar : ℝ → n_q → ℝ) (w : ℝ → q → ℝ)
      (x xHat : ℝ → n_d ⊕ n_a → ℝ) (y yHat : ℝ → p → ℝ),
      IsNDAETrajectory D.Z A F f C B_u B_q B_w D_w H ω₀ u qBar w x y →
      IsNDAEObserverTrajectory D.Z A F f C L B_u B_q H ω₀ u qBar y xHat yHat →
      (∀ t : ℝ, 0 ≤ t →
        euclideanNorm (f (x t) - f (xHat t)) ≤ euclideanNorm (G *ᵥ (x t - xHat t))) →
      x 0 = xHat 0 →
      AEStronglyMeasurable (fun t ↦ x t - xHat t) (volume.restrict (Ici 0)) →
      AEStronglyMeasurable (fun t ↦ f (x t) - f (xHat t)) (volume.restrict (Ici 0)) →
      AEStronglyMeasurable w (volume.restrict (Ici 0)) →
      (∀ T : ℝ, 0 ≤ T →
        IntervalIntegrable (fun t ↦ euclideanNorm (x t - xHat t) ^ 2) volume 0 T ∧
        IntervalIntegrable (fun t ↦ euclideanNorm (f (x t) - f (xHat t)) ^ 2) volume 0 T) →
      IntegrableOn (fun t ↦ euclideanNorm (w t) ^ 2) (Ici 0) →
      IntegrableOn (fun t ↦ euclideanNorm (Γ *ᵥ (x t - xHat t)) ^ 2) (Ici 0) ∧
      ∫ t in Ici (0 : ℝ), euclideanNorm (Γ *ᵥ (x t - xHat t)) ^ 2 ≤
        γ * ∫ t in Ici (0 : ℝ), euclideanNorm (w t) ^ 2) := by
  intro P L
  obtain ⟨K, α, hK, hα, hdec⟩ := theorem_HInfty_observer_zero_disturbance_exp_decay D hP1
  obtain ⟨_, hconv, hL2⟩ := theorem_HInfty_observer_isHInftyStable D hP1
  refine ⟨⟨K, α, hK, hα, fun u qBar x xHat y yHat hx hxHat hLip ↦ ?_⟩,
    fun u qBar w x xHat y yHat hx hxHat hLip hx0 he_m hΔ_m hw_m hloc hw_int ↦ ?_⟩
  · have herr := ndaeError_isNDAEErrorTrajectory hx hxHat hLip
    exact ⟨hdec _ _ herr, hconv _ _ herr⟩
  · have herr := ndaeError_isNDAEErrorTrajectory hx hxHat hLip
    have he0 : (fun t ↦ x t - xHat t) 0 = 0 := sub_eq_zero.mpr hx0
    exact hL2 _ _ w herr he0 he_m hΔ_m hw_m hloc hw_int

end Theorem1AndProblemP2

section ProblemP2

/-- Quadratic Lyapunov upper bound `V(e) ≤ κ ‖e‖²` from `κ • 1 - Zᵀ * X * Z ≻ 0`. -/
theorem p2_lyapunov_eigenvalue_bound {n_d n_a : Type*} [Fintype n_d] [Fintype n_a]
    [DecidableEq n_d] [DecidableEq n_a] (D : DescriptorDecomposition n_d n_a)
    {X : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ} {κ : ℝ}
    (hκ : (κ • (1 : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ) - D.Zᵀ * X * D.Z).PosDef)
    (e : n_d ⊕ n_a → ℝ) :
    D.lyapunovEnergy X e ≤ κ * euclideanNorm e ^ 2 := by
  have hq : 0 ≤ e ⬝ᵥ (κ • (1 : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ) - D.Zᵀ * X * D.Z) *ᵥ e := by
    simpa [star_trivial] using hκ.posSemidef.dotProduct_mulVec_nonneg e
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
    ← euclideanNorm_sq_eq_dotProduct] at hq
  have heq : e ⬝ᵥ (D.Zᵀ * X * D.Z) *ᵥ e = D.lyapunovEnergy X e := by
    rw [D.lyapunovEnergy_def]
    conv_lhs =>
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  linarith

/-- Exponential Lyapunov energy decay under `IsP2Feasible`: at `w = 0`, the Lyapunov energy decays
at the explicit LMI-controlled rate `δ / κ`:
`V(e(t)) ≤ Real.exp (-(δ / κ) * t) * V(e(0))`. -/
theorem p2_decay_rate_bound {n_d n_a n_f p q n_g n_m : Type*} [Fintype n_d] [Fintype n_a]
    [Fintype n_f] [Fintype p] [Fintype q] [Fintype n_g] [Fintype n_m]
    [DecidableEq n_d] [DecidableEq n_a] [DecidableEq n_f] [DecidableEq q]
    (D : DescriptorDecomposition n_d n_a)
    {A : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ} {F : Matrix (n_d ⊕ n_a) n_f ℝ}
    {C : Matrix p (n_d ⊕ n_a) ℝ} {B_w : Matrix (n_d ⊕ n_a) q ℝ} {D_w : Matrix p q ℝ}
    {G : Matrix n_g (n_d ⊕ n_a) ℝ} {Γ : Matrix n_m (n_d ⊕ n_a) ℝ}
    {X : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ} {R : Matrix p (n_d ⊕ n_a) ℝ}
    {Y : Matrix n_a (n_d ⊕ n_a) ℝ} {ε γ κ : ℝ}
    (hP2 : IsP2Feasible D A F C B_w D_w G Γ X R Y ε γ κ) :
    let P := X * D.Z + D.perpT * Y
    let L := (Pᵀ)⁻¹ * Rᵀ
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (e : ℝ → n_d ⊕ n_a → ℝ) (Δf : ℝ → n_f → ℝ),
        IsNDAEErrorTrajectory D.Z A F C B_w D_w G L e Δf 0 →
        ∀ t : ℝ, 0 ≤ t →
          D.lyapunovEnergy X (e t) ≤ Real.exp (-(δ / κ) * t) * D.lyapunovEnergy X (e 0) := by
  intro P L
  obtain ⟨⟨hX, hε, _, hPunit, hLMI⟩, hκpos, hκ⟩ := hP2
  obtain ⟨δ, hδ, hdiss⟩ := sProcedure_lmi_dissipation A F C B_w D_w G Γ hPunit R hε.le hLMI
  refine ⟨δ, hδ, fun e Δf herr t ht ↦ ?_⟩
  let α : ℝ := δ / κ
  let φ : ℝ → ℝ := fun s ↦ Real.exp (α * s) * D.lyapunovEnergy X (e s)
  let φ' : ℝ → ℝ := fun s ↦
    Real.exp (α * s) * α * D.lyapunovEnergy X (e s) +
      Real.exp (α * s) * (2 * (((A - L * C) *ᵥ e s + F *ᵥ Δf s) ⬝ᵥ P *ᵥ e s))
  have hφ_anti : AntitoneOn φ (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := φ') (convex_Ici 0) ?_ ?_ ?_
    · intro s hs
      obtain ⟨hzdot, _⟩ := herr s hs
      have hV := D.hasDerivAt_lyapunovEnergy hX Y hzdot
      exact ((Real.hasDerivAt_exp _).comp s ((hasDerivAt_id s).const_mul α)).mul hV
        |>.continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      obtain ⟨hzdot, _⟩ := herr s (le_of_lt hs)
      have hzdot0 : HasDerivAt (fun τ ↦ D.Z *ᵥ e τ) ((A - L * C) *ᵥ e s + F *ᵥ Δf s) s := by
        simpa using hzdot
      have hV := D.hasDerivAt_lyapunovEnergy hX Y hzdot0
      have hexp : HasDerivAt (fun τ ↦ Real.exp (α * τ)) (Real.exp (α * s) * α) s := by
        simpa using ((hasDerivAt_id s).const_mul α).exp
      exact (hexp.mul hV).hasDerivWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hs0 : 0 ≤ s := le_of_lt hs
      obtain ⟨_, hLip⟩ := herr s hs0
      dsimp only [φ']
      have h1 := hdiss (e s) (Δf s) 0 hLip
      simp only [mulVec_zero, add_zero, euclideanNorm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, sub_zero] at h1
      have hVdot_le : 2 * (((A - L * C) *ᵥ e s + F *ᵥ Δf s) ⬝ᵥ P *ᵥ e s) ≤
          -δ * euclideanNorm (e s) ^ 2 := by
        nlinarith [sq_nonneg (euclideanNorm (Γ *ᵥ e s)), sq_nonneg (euclideanNorm (Δf s))]
      have hV_le := p2_lyapunov_eigenvalue_bound D hκ (e s)
      have hαV_le : α * D.lyapunovEnergy X (e s) ≤ δ * euclideanNorm (e s) ^ 2 := by
        dsimp [α]
        calc (δ / κ) * D.lyapunovEnergy X (e s) ≤ (δ / κ) * (κ * euclideanNorm (e s) ^ 2) :=
              mul_le_mul_of_nonneg_left hV_le (by positivity)
          _ = δ * euclideanNorm (e s) ^ 2 := by field_simp
      have hsum_nonpos : α * D.lyapunovEnergy X (e s) +
          2 * (((A - L * C) *ᵥ e s + F *ᵥ Δf s) ⬝ᵥ P *ᵥ e s) ≤ 0 := by linarith
      have hmul_nonpos :
          Real.exp (α * s) * α * D.lyapunovEnergy X (e s) +
            Real.exp (α * s) * (2 * (((A - L * C) *ᵥ e s + F *ᵥ Δf s) ⬝ᵥ P *ᵥ e s)) =
          Real.exp (α * s) * (α * D.lyapunovEnergy X (e s) +
            2 * (((A - L * C) *ᵥ e s + F *ᵥ Δf s) ⬝ᵥ P *ᵥ e s)) := by ring
      rw [hmul_nonpos]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hsum_nonpos
  have hle := hφ_anti (by simp : (0 : ℝ) ∈ Ici 0) ht ht
  dsimp [φ] at hle
  rw [mul_zero, Real.exp_zero, one_mul] at hle
  have hexp_neg : Real.exp (-(δ / κ) * t) = (Real.exp (α * t))⁻¹ := by
    rw [← Real.exp_neg]; dsimp [α]; ring_nf
  calc D.lyapunovEnergy X (e t)
      = (Real.exp (α * t))⁻¹ * (Real.exp (α * t) * D.lyapunovEnergy X (e t)) := by field_simp
    _ ≤ (Real.exp (α * t))⁻¹ * D.lyapunovEnergy X (e 0) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (Real.exp_pos _).le)
    _ = Real.exp (-(δ / κ) * t) * D.lyapunovEnergy X (e 0) := by rw [hexp_neg]

/-- Plant-and-observer Lyapunov decay and gain-norm corollary under `IsP2Feasible`. -/
theorem p2_observer_trajectories {n_d n_a n_f p q n_g n_m n_u n_q : Type*}
    [Fintype n_d] [Fintype n_a] [Fintype n_f] [Fintype p] [Fintype q]
    [Fintype n_g] [Fintype n_m] [Fintype n_u] [Fintype n_q]
    [DecidableEq n_d] [DecidableEq n_a] [DecidableEq n_f] [DecidableEq p] [DecidableEq q]
    (D : DescriptorDecomposition n_d n_a)
    {A : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ} {F : Matrix (n_d ⊕ n_a) n_f ℝ}
    {f : (n_d ⊕ n_a → ℝ) → (n_f → ℝ)}
    {C : Matrix p (n_d ⊕ n_a) ℝ} {B_u : Matrix (n_d ⊕ n_a) n_u ℝ}
    {B_q : Matrix (n_d ⊕ n_a) n_q ℝ} {B_w : Matrix (n_d ⊕ n_a) q ℝ} {D_w : Matrix p q ℝ}
    {G : Matrix n_g (n_d ⊕ n_a) ℝ} {Γ : Matrix n_m (n_d ⊕ n_a) ℝ}
    {H : n_d ⊕ n_a → ℝ} {ω₀ : ℝ}
    {X : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ} {R : Matrix p (n_d ⊕ n_a) ℝ}
    {Y : Matrix n_a (n_d ⊕ n_a) ℝ} {ε γ κ : ℝ}
    (hP2 : IsP2Feasible D A F C B_w D_w G Γ X R Y ε γ κ) :
    let P := X * D.Z + D.perpT * Y
    let L := (Pᵀ)⁻¹ * Rᵀ
    ‖L‖ ≤ ‖(Pᵀ)⁻¹‖ * ‖R‖ ∧
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (u : ℝ → n_u → ℝ) (qBar : ℝ → n_q → ℝ)
        (x xHat : ℝ → n_d ⊕ n_a → ℝ) (y yHat : ℝ → p → ℝ),
        IsNDAETrajectory D.Z A F f C B_u B_q B_w D_w H ω₀ u qBar 0 x y →
        IsNDAEObserverTrajectory D.Z A F f C L B_u B_q H ω₀ u qBar y xHat yHat →
        (∀ t : ℝ, 0 ≤ t →
          euclideanNorm (f (x t) - f (xHat t)) ≤ euclideanNorm (G *ᵥ (x t - xHat t))) →
        ∀ t : ℝ, 0 ≤ t →
          D.lyapunovEnergy X (x t - xHat t) ≤
            Real.exp (-(δ / κ) * t) * D.lyapunovEnergy X (x 0 - xHat 0) := by
  intro P L
  obtain ⟨δ, hδ, hdec⟩ := p2_decay_rate_bound D hP2
  refine ⟨observer_gain_opNorm_le P R, δ, hδ, fun u qBar x xHat y yHat hx hxHat hLip t ht ↦ ?_⟩
  exact hdec _ _ (ndaeError_isNDAEErrorTrajectory hx hxHat hLip) t ht

end ProblemP2

end Papers.arxiv_2206_07623
