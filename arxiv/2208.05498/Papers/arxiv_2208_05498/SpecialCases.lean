module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamed Sadeghi, Sebastian Banert, Pontus
   Giselsson, "Incorporating History and Deviations in Forward--Backward Splitting",
   arXiv:2208.05498 (v2), https://arxiv.org/abs/2208.05498. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_05498.Convergence
public import Papers.arxiv_2208_05498.LambdaSeq

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Special-Case Algorithms, Safeguarding Reduction, and Tunable Forward--Backward Splitting

Formalization under standard Lean axioms of the parallel-safeguarding algorithm, its
parameter assumptions, convergence properties, fixed-$\kappa$ and $x_n$-eliminated
formulations, and tunable forward--backward splitting from Sections 3.1 and 5 of
Sadeghi--Banert--Giselsson (*Incorporating History and Deviations in Forward--Backward
Splitting*, `arXiv:2208.05498v2`).

## Main declarations

Unless prefixed by a root namespace, all declarations live in `Papers.arxiv_2208_05498`:

- **Parallel-safeguarding algorithm and reduction**: `scState`, `scX`, `scYPrev`, `scPPrev`, `scU`,
  `scY`, `scP`, `scV`, `algY_eq_algZ_of_sc`, `sc_eq_alg`, `sc_algEllVec_eq`,
  `sc_algSafeguardedAt`.
- **Special-case parameters and convergence**: `SpecialCaseParamsAssum`,
  `specialCaseParamsAssum_iff`, `parametersAssum_of_specialCase`,
  `parametersAssum_of_specialCase_pos`, `sc_residual_bound`, `prop_convergence_sc_i`,
  `prop_convergence_sc_ii`, `prop_convergence_sc_iii`, `scP_mem_opAdd`,
  `sc_residual_tendsto_zero_of_summable`, `scP_weak_convergence_of_tendsto_metricNorm`.
- **Fixed-$\kappa$ ($\lambda_0 = 1$) formulation**: `fixedKappaState`, `fixedKappaPPrev`,
  `fixedKappaUPrev`, `fixedKappaU`, `fixedKappaP`, `fixedKappa_eq_sc`,
  `fixedKappa_weak_convergence`, `fixedKappa_zero_eq_fb`.
- **Alternative formulation eliminating $x_n$**: `scNoXState`, `scNoXY`, `scNoXYPrev`,
  `scNoXPPrev`, `scNoXU`, `scNoXP`, `prop_algs_equal_with_without_xn`.
- **Tunable forward--backward splitting**: `tunableFBState`, `tunableFBY`, `tunableFBYPrev`,
  `tunableFBPPrev`, `tunableFBP`, `tunableFB_eq_sc`, `tunableFB_residual_bound`,
  `prop_convergence_tunable_FB_i`, `prop_convergence_tunable_FB_ii`,
  `prop_convergence_tunable_FB_iii`.

## Source correspondence

Anchored to `ms_revision1.tex`:
- `\label{eq:alg-parallel-safeguarding}` and Section 3.1 preview: `scState`, `scV`,
  `algY_eq_algZ_of_sc`, `sc_eq_alg`, `sc_algEllVec_eq`, `sc_algSafeguardedAt`.
- `\label{assum:parameters-sc}`: `SpecialCaseParamsAssum` and parameter bridges.
- `\label{prop:convergence-sc}` and Section 5 remark: `sc_residual_bound`,
  `prop_convergence_sc_i`, `prop_convergence_sc_ii`, `prop_convergence_sc_iii`,
  `scP_mem_opAdd`, `sc_residual_tendsto_zero_of_summable`,
  `scP_weak_convergence_of_tendsto_metricNorm`.
- `\label{eq:alg-parallel-safeguarding-specific-lambda0-fixed-kappa}` and
  `\label{eq:alg-constant-kappa-preview}`: `fixedKappaState`, `fixedKappa_eq_sc`,
  `fixedKappa_weak_convergence`, `fixedKappa_zero_eq_fb`.
- `\label{eq:alg-parallel-safeguarding-no-xn}` and `\label{prop:algs-equal-with-without-xn}`:
  `scNoXState`, `prop_algs_equal_with_without_xn`.
- `\label{eq:alg-parallel-safeguarding-kappa-equals-alpha}` and
  `\label{prop:convergence-tunable-FB}`: `tunableFBState`, `tunableFB_eq_sc`,
  `tunableFB_residual_bound`, `prop_convergence_tunable_FB_i`, `prop_convergence_tunable_FB_ii`,
  `prop_convergence_tunable_FB_iii`.

## Formalization Notes

In `ms_revision1.tex` (`arXiv:2208.05498v2`), the proof of `\label{prop:convergence-sc}` writes
`\lambda_{n+1} + \mu_{n+1} = \lambda_n^2 / \lambda_0` instead of `\lambda_{n+1}^2 / \lambda_0`
when verifying safeguarding, omitting the factor `(f(n + 1) / f(n))^2` multiplying `\kappa_n^2`.
Thus `sc_residual_bound`, `prop_convergence_sc_i`, `prop_convergence_sc_ii`, and the remark's
residual/weak-convergence corollaries require `(f (n + 1) / f n)^2 * \kappa_n^2 \le 1` (while
`prop_convergence_sc_iii` has `f = 1`, and tunable forward--backward splitting satisfies this
weighted bound automatically). In addition, the Section 5 remark writes `- C(y_n - p_n)` in place
of `+ (C p_n - C y_n)` for potentially nonlinear/affine `C`, and states weak convergence toward a
fixed `x^\star` rather than an existential Opial limit when `\|p_n - z\|_M` converges for all
`z \in \mathrm{zer}(A + C)`.
-/

@[expose] public section

namespace Papers.arxiv_2208_05498

open Filter MonotoneOperator Topology
open scoped InnerProductSpace

/-! ### Parallel-Safeguarding Algorithm and Reduction -/

section ParallelSafeguarding

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {M : H →L[ℝ] H} {lMin lMax : ℝ}

/-- Four-tuple state `(x_n, y_{n-1}, p_{n-1}, u_n)` generated by the parallel-safeguarding
algorithm, initialized at `(x₀, x₀, x₀, 0)`. -/
noncomputable def scState (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (κ : ℕ → ℝ) : ℕ → H × H × H × H
  | 0 => (x₀, x₀, x₀, 0)
  | n + 1 =>
      let s := scState hM A C x₀ γ lam hbeta κ n
      let xn := s.1
      let yPrev := s.2.1
      let pPrev := s.2.2.1
      let un := s.2.2.2
      let yn := xn + ((lam n - lam 0) / lam n) • (yPrev - xn) + un
      let pn := precondResolvent M A γ (yn - γ • metricInv hM (C yn))
      let xn1 := xn + lam n • (pn - yn) + (lam n - lam 0) • (yPrev - pPrev)
      let un1 :=
        (κ n * ((4 - γ * hbeta - 2 * lam 0) / 2)) •
          (pn - xn + ((lam n - lam 0) / lam n) • (xn - pPrev) -
            ((2 - γ * hbeta - 2 * lam 0) / (4 - γ * hbeta - 2 * lam 0)) • un)
      (xn1, yn, pn, un1)

/-- Iterate sequence $x_n$ of `scState`. -/
noncomputable def scX (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (κ : ℕ → ℝ) (n : ℕ) : H :=
  (scState hM A C x₀ γ lam hbeta κ n).1

/-- Shifted sequence $y_{n-1}$ of `scState` (with $y_{-1} = x_0$). -/
noncomputable def scYPrev (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (κ : ℕ → ℝ) (n : ℕ) : H :=
  (scState hM A C x₀ γ lam hbeta κ n).2.1

/-- Shifted sequence $p_{n-1}$ of `scState` (with $p_{-1} = x_0$). -/
noncomputable def scPPrev (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (κ : ℕ → ℝ) (n : ℕ) : H :=
  (scState hM A C x₀ γ lam hbeta κ n).2.2.1

/-- Deviation sequence $u_n$ of `scState` (with $u_0 = 0$). -/
noncomputable def scU (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (κ : ℕ → ℝ) (n : ℕ) : H :=
  (scState hM A C x₀ γ lam hbeta κ n).2.2.2

/-- Extrapolated sequence $y_n$ of `scState`. -/
noncomputable def scY (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (κ : ℕ → ℝ) (n : ℕ) : H :=
  (scState hM A C x₀ γ lam hbeta κ (n + 1)).2.1

/-- Resolvent iterate sequence $p_n = (M + \gamma A)^{-1}(M y_n - \gamma C y_n)$ of `scState`. -/
noncomputable def scP (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (κ : ℕ → ℝ) (n : ℕ) : H :=
  (scState hM A C x₀ γ lam hbeta κ (n + 1)).2.2.1

@[simp, grind =] theorem scX_zero (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (κ : ℕ → ℝ) :
    scX hM A C x₀ γ lam hbeta κ 0 = x₀ := rfl
@[simp, grind =] theorem scYPrev_zero (hM : IsMetricOperator M lMin lMax) (A : H → Set H)
    (C : H → H) (x₀ : H) (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (κ : ℕ → ℝ) :
    scYPrev hM A C x₀ γ lam hbeta κ 0 = x₀ := rfl
@[simp, grind =] theorem scPPrev_zero (hM : IsMetricOperator M lMin lMax) (A : H → Set H)
    (C : H → H) (x₀ : H) (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (κ : ℕ → ℝ) :
    scPPrev hM A C x₀ γ lam hbeta κ 0 = x₀ := rfl
@[simp, grind =] theorem scU_zero (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (κ : ℕ → ℝ) :
    scU hM A C x₀ γ lam hbeta κ 0 = 0 := rfl
@[simp, grind =] theorem scYPrev_succ (hM : IsMetricOperator M lMin lMax) (A : H → Set H)
    (C : H → H) (x₀ : H) (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (κ : ℕ → ℝ) (n : ℕ) :
    scYPrev hM A C x₀ γ lam hbeta κ (n + 1) = scY hM A C x₀ γ lam hbeta κ n := rfl
@[simp, grind =] theorem scPPrev_succ (hM : IsMetricOperator M lMin lMax) (A : H → Set H)
    (C : H → H) (x₀ : H) (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (κ : ℕ → ℝ) (n : ℕ) :
    scPPrev hM A C x₀ γ lam hbeta κ (n + 1) = scP hM A C x₀ γ lam hbeta κ n := rfl

theorem scY_eq (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H) (x₀ : H)
    (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (κ : ℕ → ℝ) (n : ℕ) :
    scY hM A C x₀ γ lam hbeta κ n = scX hM A C x₀ γ lam hbeta κ n +
      ((lam n - lam 0) / lam n) •
        (scYPrev hM A C x₀ γ lam hbeta κ n - scX hM A C x₀ γ lam hbeta κ n) +
      scU hM A C x₀ γ lam hbeta κ n := rfl

@[simp, grind =] theorem scY_zero (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (κ : ℕ → ℝ) :
    scY hM A C x₀ γ lam hbeta κ 0 = x₀ := by simp [scY_eq]

theorem scP_eq (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H) (x₀ : H)
    (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (κ : ℕ → ℝ) (n : ℕ) :
    scP hM A C x₀ γ lam hbeta κ n = precondResolvent M A γ
      (scY hM A C x₀ γ lam hbeta κ n - γ • metricInv hM (C (scY hM A C x₀ γ lam hbeta κ n))) :=
  rfl

theorem scP_eq_precondFBStep (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (κ : ℕ → ℝ) (n : ℕ) :
    scP hM A C x₀ γ lam hbeta κ n = precondFBStep hM A C γ (scY hM A C x₀ γ lam hbeta κ n) :=
  rfl

theorem scX_succ (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H) (x₀ : H)
    (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (κ : ℕ → ℝ) (n : ℕ) :
    scX hM A C x₀ γ lam hbeta κ (n + 1) = scX hM A C x₀ γ lam hbeta κ n +
      lam n • (scP hM A C x₀ γ lam hbeta κ n - scY hM A C x₀ γ lam hbeta κ n) +
      (lam n - lam 0) • (scYPrev hM A C x₀ γ lam hbeta κ n - scPPrev hM A C x₀ γ lam hbeta κ n) :=
  rfl

theorem scU_succ (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H) (x₀ : H)
    (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (κ : ℕ → ℝ) (n : ℕ) :
    scU hM A C x₀ γ lam hbeta κ (n + 1) = (κ n * ((4 - γ * hbeta - 2 * lam 0) / 2)) •
      (scP hM A C x₀ γ lam hbeta κ n - scX hM A C x₀ γ lam hbeta κ n +
        ((lam n - lam 0) / lam n) •
          (scX hM A C x₀ γ lam hbeta κ n - scPPrev hM A C x₀ γ lam hbeta κ n) -
        ((2 - γ * hbeta - 2 * lam 0) / (4 - γ * hbeta - 2 * lam 0)) •
          scU hM A C x₀ γ lam hbeta κ n) := rfl

/-- Companion deviation sequence $v_n$ chosen to enforce $z_n = y_n$:
$v_n := \frac{(2 - \gamma \hat{\beta})(\lambda_n + \mu_n)}{\hat{\theta}_n} u_n$. -/
noncomputable def scV {E : Type*} [AddCommGroup E] [Module ℝ E] (γ : ℝ) (lam mu : ℕ → ℝ)
    (hbeta : ℝ) (u : ℕ → E) (n : ℕ) : E :=
  ((2 - γ * hbeta) * (lam n + mu n) / algHtheta (fun _ ↦ γ) lam mu hbeta n) • u n

theorem scV_def {E : Type*} [AddCommGroup E] [Module ℝ E] (γ : ℝ) (lam mu : ℕ → ℝ)
    (hbeta : ℝ) (u : ℕ → E) (n : ℕ) :
    scV γ lam mu hbeta u n =
      ((2 - γ * hbeta) * (lam n + mu n) / algHtheta (fun _ ↦ γ) lam mu hbeta n) • u n := rfl

theorem scV_zero_of_u_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (γ : ℝ) (lam mu : ℕ → ℝ)
    (hbeta : ℝ) {u : ℕ → E} (hu0 : u 0 = 0) : scV γ lam mu hbeta u 0 = 0 := by
  simp [scV_def, hu0]

/-- Simplified expression for `scV` when $\mu_n = \lambda_n^2 / \lambda_0 - \lambda_n$. -/
theorem scV_eq_div {E : Type*} [AddCommGroup E] [Module ℝ E] (γ : ℝ) {lam mu : ℕ → ℝ}
    (hbeta : ℝ) (u : ℕ → E) {n : ℕ} (hmu : mu n = lam n ^ 2 / lam 0 - lam n)
    (hlam0 : lam 0 ≠ 0) (hlam : lam n ≠ 0) :
    scV γ lam mu hbeta u n = ((2 - γ * hbeta) / (2 - lam 0 * γ * hbeta)) • u n := by
  rw [scV_def]
  congr 1
  rw [algHtheta_def, show lam n + mu n = lam n ^ 2 / lam 0 by rw [hmu]; ring,
    show 2 * lam n + 2 * mu n - γ * hbeta * lam n ^ 2 =
      ((2 - lam 0 * γ * hbeta) / lam 0) * lam n ^ 2 by rw [hmu]; field_simp [hlam0]; ring]
  by_cases hden : 2 - lam 0 * γ * hbeta = 0
  · simp [hden]
  · field_simp [hlam0, hlam, hden]

/-- Equality of `algY` and `algZ` for constant step size $\gamma$ and $v_n = \mathrm{scV}(u_n)$. -/
theorem algY_eq_algZ_of_sc (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) {γ : ℝ} {lam mu : ℕ → ℝ} (hbeta : ℝ) (u : ℕ → H) (hγ : γ ≠ 0)
    (hlam0 : lam 0 ≠ 0) (hlam : ∀ n : ℕ, lam n ≠ 0)
    (hmu : ∀ n : ℕ, mu n = lam n ^ 2 / lam 0 - lam n) (hden : 2 - lam 0 * γ * hbeta ≠ 0) :
    ∀ n : ℕ,
      algZPrev hM A C x₀ (fun _ ↦ γ) lam mu hbeta u (scV γ lam mu hbeta u) n =
          algYPrev hM A C x₀ (fun _ ↦ γ) lam mu hbeta u (scV γ lam mu hbeta u) n ∧
        algY hM A C x₀ (fun _ ↦ γ) lam mu hbeta u (scV γ lam mu hbeta u) n =
          algZ hM A C x₀ (fun _ ↦ γ) lam mu hbeta u (scV γ lam mu hbeta u) n := by
  have hstep : ∀ n : ℕ,
      algZPrev hM A C x₀ (fun _ ↦ γ) lam mu hbeta u (scV γ lam mu hbeta u) n =
        algYPrev hM A C x₀ (fun _ ↦ γ) lam mu hbeta u (scV γ lam mu hbeta u) n →
      algY hM A C x₀ (fun _ ↦ γ) lam mu hbeta u (scV γ lam mu hbeta u) n =
        algZ hM A C x₀ (fun _ ↦ γ) lam mu hbeta u (scV γ lam mu hbeta u) n := by
    intro n hprev
    rw [algY_eq, algZ_eq, hprev]
    have hbα : algBalpha (fun _ ↦ γ) lam mu n = algAlpha lam mu n := by
      rw [algBalpha_def, algAlpha_def]
      have hpr : prevReal (fun _ ↦ γ) n = γ := by cases n <;> rfl
      rw [hpr, mul_div_mul_left _ _ hγ]
    have hcoeff : algBtheta lam mu n * γ * hbeta / algHtheta (fun _ ↦ γ) lam mu hbeta n +
        (2 - γ * hbeta) / (2 - lam 0 * γ * hbeta) = 1 := by
      rw [algBtheta_def, algHtheta_def, hmu n]
      have hht : 2 * lam n + 2 * (lam n ^ 2 / lam 0 - lam n) - γ * hbeta * lam n ^ 2 =
          ((2 - lam 0 * γ * hbeta) / lam 0) * lam n ^ 2 := by field_simp [hlam0]; ring
      rw [hht]
      field_simp [hlam0, hlam n, hden]; ring
    rw [hbα, scV_eq_div γ hbeta u (hmu n) hlam0 (hlam n), ← sub_eq_zero]
    rw [show algX hM A C x₀ (fun _ ↦ γ) lam mu hbeta u (scV γ lam mu hbeta u) n +
          algAlpha lam mu n •
            (algYPrev hM A C x₀ (fun _ ↦ γ) lam mu hbeta u (scV γ lam mu hbeta u) n -
              algX hM A C x₀ (fun _ ↦ γ) lam mu hbeta u (scV γ lam mu hbeta u) n) + u n -
          (algX hM A C x₀ (fun _ ↦ γ) lam mu hbeta u (scV γ lam mu hbeta u) n +
            algAlpha lam mu n •
              (algPPrev hM A C x₀ (fun _ ↦ γ) lam mu hbeta u (scV γ lam mu hbeta u) n -
                algX hM A C x₀ (fun _ ↦ γ) lam mu hbeta u (scV γ lam mu hbeta u) n) +
            algAlpha lam mu n •
              (algYPrev hM A C x₀ (fun _ ↦ γ) lam mu hbeta u (scV γ lam mu hbeta u) n -
                algPPrev hM A C x₀ (fun _ ↦ γ) lam mu hbeta u (scV γ lam mu hbeta u) n) +
            (algBtheta lam mu n * γ * hbeta / algHtheta (fun _ ↦ γ) lam mu hbeta n) • u n +
            ((2 - γ * hbeta) / (2 - lam 0 * γ * hbeta)) • u n) =
        (1 - (algBtheta lam mu n * γ * hbeta / algHtheta (fun _ ↦ γ) lam mu hbeta n +
          (2 - γ * hbeta) / (2 - lam 0 * γ * hbeta))) • u n by module]
    rw [hcoeff, sub_self, zero_smul]
  intro n; induction n with
  | zero => exact ⟨rfl, hstep 0 rfl⟩
  | succ k ih =>
    have hprev : algZPrev hM A C x₀ (fun _ ↦ γ) lam mu hbeta u (scV γ lam mu hbeta u) (k + 1) =
        algYPrev hM A C x₀ (fun _ ↦ γ) lam mu hbeta u (scV γ lam mu hbeta u) (k + 1) := by
      rw [algZPrev_succ, algYPrev_succ]; exact ih.2.symm
    exact ⟨hprev, hstep (k + 1) hprev⟩

/-- Full equivalence between `algState` (with constant step size $\gamma$ and `v = scV`) and
`scState`. -/
theorem sc_eq_alg (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H) (x₀ : H)
    {γ : ℝ} {lam mu : ℕ → ℝ} (hbeta : ℝ) (κ : ℕ → ℝ) (hγ : γ ≠ 0) (hlam0 : lam 0 ≠ 0)
    (hlam : ∀ n : ℕ, lam n ≠ 0) (hmu : ∀ n : ℕ, mu n = lam n ^ 2 / lam 0 - lam n)
    (hden : 2 - lam 0 * γ * hbeta ≠ 0) (n : ℕ) :
    let u := scU hM A C x₀ γ lam hbeta κ
    let v := scV γ lam mu hbeta u
    algX hM A C x₀ (fun _ ↦ γ) lam mu hbeta u v n = scX hM A C x₀ γ lam hbeta κ n ∧
      algYPrev hM A C x₀ (fun _ ↦ γ) lam mu hbeta u v n = scYPrev hM A C x₀ γ lam hbeta κ n ∧
      algZPrev hM A C x₀ (fun _ ↦ γ) lam mu hbeta u v n = scYPrev hM A C x₀ γ lam hbeta κ n ∧
      algPPrev hM A C x₀ (fun _ ↦ γ) lam mu hbeta u v n = scPPrev hM A C x₀ γ lam hbeta κ n ∧
      algY hM A C x₀ (fun _ ↦ γ) lam mu hbeta u v n = scY hM A C x₀ γ lam hbeta κ n ∧
      algZ hM A C x₀ (fun _ ↦ γ) lam mu hbeta u v n = scY hM A C x₀ γ lam hbeta κ n ∧
      algP hM A C x₀ (fun _ ↦ γ) lam mu hbeta u v n = scP hM A C x₀ γ lam hbeta κ n := by
  intro u v
  have hα : ∀ k : ℕ, algAlpha lam mu k = (lam k - lam 0) / lam k := fun k ↦ by
    rw [algAlpha_def, hmu k]; field_simp [hlam0, hlam k]; ring
  have hbα : ∀ k : ℕ, algBalpha (fun _ ↦ γ) lam mu k * lam k = lam k - lam 0 := fun k ↦ by
    rw [algBalpha_def, hmu k]
    have hpr : prevReal (fun _ ↦ γ) k = γ := by cases k <;> rfl
    rw [hpr]; field_simp [hγ, hlam0, hlam k]; ring
  have hyz := algY_eq_algZ_of_sc hM A C x₀ hbeta u hγ hlam0 hlam hmu hden
  have hprev_eq : ∀ k : ℕ, algX hM A C x₀ (fun _ ↦ γ) lam mu hbeta u v k =
      scX hM A C x₀ γ lam hbeta κ k ∧
      algYPrev hM A C x₀ (fun _ ↦ γ) lam mu hbeta u v k = scYPrev hM A C x₀ γ lam hbeta κ k ∧
      algPPrev hM A C x₀ (fun _ ↦ γ) lam mu hbeta u v k = scPPrev hM A C x₀ γ lam hbeta κ k := by
    intro k; induction k with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ m ih =>
      have hy : algY hM A C x₀ (fun _ ↦ γ) lam mu hbeta u v m = scY hM A C x₀ γ lam hbeta κ m := by
        rw [algY_eq, scY_eq, ih.1, ih.2.1, hα m]
      have hz := (hyz m).2.symm.trans hy
      have hp : algP hM A C x₀ (fun _ ↦ γ) lam mu hbeta u v m = scP hM A C x₀ γ lam hbeta κ m := by
        rw [algP_eq, scP_eq, hz, hy]
      exact ⟨by rw [algX_succ, scX_succ, ih.1, (hyz m).1, ih.2.1, ih.2.2, hp, hz, hbα m], hy, hp⟩
  have ih := hprev_eq n
  have hy : algY hM A C x₀ (fun _ ↦ γ) lam mu hbeta u v n = scY hM A C x₀ γ lam hbeta κ n := by
    rw [algY_eq, scY_eq, ih.1, ih.2.1, hα n]
  have hz := (hyz n).2.symm.trans hy
  exact ⟨ih.1, ih.2.1, (hyz n).1.trans ih.2.1, ih.2.2, hy, hz, by rw [algP_eq, scP_eq, hz, hy]⟩

private lemma sc_algEllVec_eq_raw (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) {γ : ℝ} {lam mu : ℕ → ℝ} (hbeta : ℝ) (κ : ℕ → ℝ) (hγ : γ ≠ 0)
    (hlam0 : lam 0 ≠ 0) (hlam : ∀ n : ℕ, lam n ≠ 0)
    (hmu : ∀ n : ℕ, mu n = lam n ^ 2 / lam 0 - lam n)
    (hden1 : 2 - lam 0 * γ * hbeta ≠ 0) (hden2 : 4 - γ * hbeta - 2 * lam 0 ≠ 0) (n : ℕ) :
    let u := scU hM A C x₀ γ lam hbeta κ
    let v := scV γ lam mu hbeta u
    algEllVec hM A C x₀ (fun _ ↦ γ) lam mu hbeta u v n =
      scP hM A C x₀ γ lam hbeta κ n - scX hM A C x₀ γ lam hbeta κ n +
        ((lam n - lam 0) / lam n) •
          (scX hM A C x₀ γ lam hbeta κ n - scPPrev hM A C x₀ γ lam hbeta κ n) -
        ((2 - γ * hbeta - 2 * lam 0) / (4 - γ * hbeta - 2 * lam 0)) • u n := by
  intro u v
  have heq := sc_eq_alg hM A C x₀ hbeta κ hγ hlam0 hlam hmu hden1 n
  have hα : algAlpha lam mu n = (lam n - lam 0) / lam n := by
    rw [algAlpha_def, hmu n]; field_simp [hlam0, hlam n]; ring
  have hht : algHtheta (fun _ ↦ γ) lam mu hbeta n =
      ((2 - lam 0 * γ * hbeta) / lam 0) * lam n ^ 2 := by
    rw [algHtheta_def, hmu n]; field_simp [hlam0]; ring
  have hbθ : algBtheta lam mu n = ((1 - lam 0) / lam 0) * lam n ^ 2 := by
    rw [algBtheta_def, hmu n]; field_simp [hlam0]; ring
  have hθ : algTheta (fun _ ↦ γ) lam mu hbeta n =
      ((4 - γ * hbeta - 2 * lam 0) / lam 0) * lam n ^ 2 := by
    rw [algTheta_def, hmu n]; field_simp [hlam0]; ring
  rw [algEllVec_def, heq.1, heq.2.2.2.1, heq.2.2.2.2.2.2, hα]
  dsimp only [v]
  rw [scV_eq_div γ hbeta u (hmu n) hlam0 (hlam n), hht, hbθ, hθ]
  have hcoeff : γ * hbeta * lam n ^ 2 / ((2 - lam 0 * γ * hbeta) / lam 0 * lam n ^ 2) -
      2 * ((1 - lam 0) / lam 0 * lam n ^ 2) /
          ((4 - γ * hbeta - 2 * lam 0) / lam 0 * lam n ^ 2) *
        ((2 - γ * hbeta) / (2 - lam 0 * γ * hbeta)) =
      -((2 - γ * hbeta - 2 * lam 0) / (4 - γ * hbeta - 2 * lam 0)) := by
    have hden1' : 2 - γ * hbeta * lam 0 ≠ 0 := fun h0 ↦ hden1 (by linarith)
    field_simp [hlam0, hlam n, hden1, hden1', hden2]; ring
  have hu_comb :
      (γ * hbeta * lam n ^ 2 / ((2 - lam 0 * γ * hbeta) / lam 0 * lam n ^ 2)) • u n -
        (2 * ((1 - lam 0) / lam 0 * lam n ^ 2) /
            ((4 - γ * hbeta - 2 * lam 0) / lam 0 * lam n ^ 2)) •
          (((2 - γ * hbeta) / (2 - lam 0 * γ * hbeta)) • u n) =
        -(((2 - γ * hbeta - 2 * lam 0) / (4 - γ * hbeta - 2 * lam 0)) • u n) := by
    rw [smul_smul, ← sub_smul, hcoeff, neg_smul]
  rw [add_sub_assoc, hu_comb, ← sub_eq_add_neg]

/-- Residual vector identity relating `algEllVec` to the parallel-safeguarding expression
inside `scU`. -/
theorem sc_algEllVec_eq (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) {β hbeta ε ε₀ ε₁ : ℝ} {γ : ℝ} {lam mu zeta : ℕ → ℝ}
    (h : ParametersAssum β hbeta ε ε₀ ε₁ (fun _ ↦ γ) lam mu zeta) (κ : ℕ → ℝ) (n : ℕ) :
    let u := scU hM A C x₀ γ lam hbeta κ
    let v := scV γ lam mu hbeta u
    algEllVec hM A C x₀ (fun _ ↦ γ) lam mu hbeta u v n =
      scP hM A C x₀ γ lam hbeta κ n - scX hM A C x₀ γ lam hbeta κ n +
        ((lam n - lam 0) / lam n) •
          (scX hM A C x₀ γ lam hbeta κ n - scPPrev hM A C x₀ γ lam hbeta κ n) -
        ((2 - γ * hbeta - 2 * lam 0) / (4 - γ * hbeta - 2 * lam 0)) • u n :=
  sc_algEllVec_eq_raw hM A C x₀ hbeta κ (h.gamma_ne_zero 0) h.lam0_pos.ne' h.lam_ne_zero
    h.mu_eq (h.two_sub_lam_zero_mul_gamma_hbeta_pos 0).ne'
    (h.eps_pos.trans_le (h.theta_help_bound 0)).ne' n

/-- Safeguarding reduction: under `ParametersAssum` and the weighted bound
$(\lambda_{n+1} / \lambda_n)^2 \kappa_n^2 \le \zeta_{n+1}$, `algSafeguardedAt` holds for
all `n : ℕ`. -/
theorem sc_algSafeguardedAt (hM : IsMetricOperator M lMin lMax) {A : H → Set H}
    (hA : IsMaximalMonotone A) {C : H → H} {β : ℝ} (hC : IsDualMetricCocoercive hM β C)
    (x₀ : H) {hbeta ε ε₀ ε₁ : ℝ} {γ : ℝ} {lam mu zeta : ℕ → ℝ}
    (h : ParametersAssum β hbeta ε ε₀ ε₁ (fun _ ↦ γ) lam mu zeta) (κ : ℕ → ℝ)
    (hsafe_sc : ∀ n : ℕ, (lam (n + 1) / lam n) ^ 2 * κ n ^ 2 ≤ zeta (n + 1)) (n : ℕ) :
    algSafeguardedAt hM A C x₀ (fun _ ↦ γ) lam mu hbeta
      (scU hM A C x₀ γ lam hbeta κ)
      (scV γ lam mu hbeta (scU hM A C x₀ γ lam hbeta κ)) zeta n := by
  let u := scU hM A C x₀ γ lam hbeta κ
  let v := scV γ lam mu hbeta u
  cases n with
  | zero =>
    exact algSafeguardedAt_zero hM A C x₀ (fun _ ↦ γ) lam mu hbeta (scU_zero ..)
      (scV_zero_of_u_zero γ lam mu hbeta (scU_zero ..)) zeta
  | succ k =>
    rw [algSafeguardedAt_def, algEllPrev_succ]
    have hden1 : 2 - lam 0 * γ * hbeta ≠ 0 := (h.two_sub_lam_zero_mul_gamma_hbeta_pos 0).ne'
    have hden2 : 4 - γ * hbeta - 2 * lam 0 ≠ 0 := (h.eps_pos.trans_le (h.theta_help_bound 0)).ne'
    have hu_eq : u (k + 1) = (κ k * ((4 - γ * hbeta - 2 * lam 0) / 2)) •
        algEllVec hM A C x₀ (fun _ ↦ γ) lam mu hbeta u v k := by
      rw [sc_algEllVec_eq hM A C x₀ h κ k]; exact scU_succ hM A C x₀ γ lam hbeta κ k
    have hv_eq : v (k + 1) = ((2 - γ * hbeta) / (2 - lam 0 * γ * hbeta) *
        (κ k * ((4 - γ * hbeta - 2 * lam 0) / 2))) •
        algEllVec hM A C x₀ (fun _ ↦ γ) lam mu hbeta u v k := by
      dsimp only [v]
      rw [scV_eq_div γ hbeta u (h.mu_eq (k + 1)) h.lam0_pos.ne' (h.lam_ne_zero (k + 1)),
        hu_eq, smul_smul]
    have hnorm_u : metricNorm M (u (k + 1)) ^ 2 = κ k ^ 2 * ((4 - γ * hbeta - 2 * lam 0) / 2) ^ 2 *
        metricNorm M (algEllVec hM A C x₀ (fun _ ↦ γ) lam mu hbeta u v k) ^ 2 := by
      rw [hu_eq, metricNorm_smul, mul_pow, sq_abs]; ring
    have hnorm_v : metricNorm M (v (k + 1)) ^ 2 = ((2 - γ * hbeta) / (2 - lam 0 * γ * hbeta)) ^ 2 *
        κ k ^ 2 * ((4 - γ * hbeta - 2 * lam 0) / 2) ^ 2 *
        metricNorm M (algEllVec hM A C x₀ (fun _ ↦ γ) lam mu hbeta u v k) ^ 2 := by
      rw [hv_eq, metricNorm_smul, mul_pow, sq_abs]; ring
    have hcoeff :
        (lam (k + 1) + mu (k + 1)) *
            ((algTtheta (fun _ ↦ γ) lam mu hbeta (k + 1) /
                  algHtheta (fun _ ↦ γ) lam mu hbeta (k + 1)) *
                (κ k ^ 2 * ((4 - γ * hbeta - 2 * lam 0) / 2) ^ 2) +
              (algHtheta (fun _ ↦ γ) lam mu hbeta (k + 1) /
                  algTheta (fun _ ↦ γ) lam mu hbeta (k + 1)) *
                (((2 - γ * hbeta) / (2 - lam 0 * γ * hbeta)) ^ 2 * κ k ^ 2 *
                  ((4 - γ * hbeta - 2 * lam 0) / 2) ^ 2)) =
          ((lam (k + 1) / lam k) ^ 2 * κ k ^ 2) *
            (algTheta (fun _ ↦ γ) lam mu hbeta k / 2) := by
      rw [h.lam_add_mu_eq (k + 1), h.algTtheta_eq_of_parameters (k + 1),
        h.algHtheta_eq_of_parameters (k + 1), h.algTheta_eq_of_parameters (k + 1),
        h.algTheta_eq_of_parameters k]
      field_simp [h.lam0_pos.ne', h.lam_ne_zero k, h.lam_ne_zero (k + 1), hden1, hden2]; ring
    have hlhs :
        (lam (k + 1) + mu (k + 1)) *
            ((algTtheta (fun _ ↦ γ) lam mu hbeta (k + 1) /
                  algHtheta (fun _ ↦ γ) lam mu hbeta (k + 1)) * metricNorm M (u (k + 1)) ^ 2 +
              (algHtheta (fun _ ↦ γ) lam mu hbeta (k + 1) /
                  algTheta (fun _ ↦ γ) lam mu hbeta (k + 1)) * metricNorm M (v (k + 1)) ^ 2) =
          ((lam (k + 1) / lam k) ^ 2 * κ k ^ 2) *
            ((algTheta (fun _ ↦ γ) lam mu hbeta k / 2) *
              metricNorm M (algEllVec hM A C x₀ (fun _ ↦ γ) lam mu hbeta u v k) ^ 2) := by
      rw [hnorm_u, hnorm_v]
      linear_combination metricNorm M
        (algEllVec hM A C x₀ (fun _ ↦ γ) lam mu hbeta u v k) ^ 2 * hcoeff
    have hrhs_nn : 0 ≤ (algTheta (fun _ ↦ γ) lam mu hbeta k / 2) *
        metricNorm M (algEllVec hM A C x₀ (fun _ ↦ γ) lam mu hbeta u v k) ^ 2 :=
      mul_nonneg (div_nonneg (h.algTheta_pos k).le zero_le_two) (sq_nonneg _)
    exact hlhs.le.trans <| (mul_le_mul_of_nonneg_right (hsafe_sc k) hrhs_nn).trans <|
      mul_le_mul_of_nonneg_left (algEll_ge_half_theta_mul_metricNorm_sq hM hA hC x₀ h u v k)
        (h.zeta_nonneg (k + 1))

end ParallelSafeguarding

/-! ### Special-Case Parameter Assumptions and Bridges -/

section SpecialCaseParams

/-- Standing parameter assumptions for the parallel-safeguarding algorithm with constant step
size $\gamma$ and relaxation sequence $\lambda_n = f(n) \lambda_0$. -/
structure SpecialCaseParamsAssum (S : Set ℝ) (f : ℝ → ℝ) (β hbeta ε ε₀ lam₀ γ : ℝ)
    (κ : ℕ → ℝ) : Prop where
  eps_pos : 0 < ε
  eps0_nonneg : 0 ≤ ε₀
  lam0_pos : 0 < lam₀
  beta_nonneg : 0 ≤ β
  lambdaSeq : LambdaSeqAssum S f
  kappa_sq_bound : ∀ n : ℕ, 0 ≤ κ n ^ 2 ∧ κ n ^ 2 ≤ 1 - ε₀
  gamma_hbeta_bound : ε ≤ γ * hbeta ∧ γ * hbeta ≤ 4 - 2 * lam₀ - ε
  beta_le_hbeta : β ≤ hbeta

/-- Characterization of `SpecialCaseParamsAssum`. -/
theorem specialCaseParamsAssum_iff {S : Set ℝ} {f : ℝ → ℝ} {β hbeta ε ε₀ lam₀ γ : ℝ}
    {κ : ℕ → ℝ} :
    SpecialCaseParamsAssum S f β hbeta ε ε₀ lam₀ γ κ ↔
      0 < ε ∧ 0 ≤ ε₀ ∧ 0 < lam₀ ∧ 0 ≤ β ∧ LambdaSeqAssum S f ∧
      (∀ n : ℕ, 0 ≤ κ n ^ 2 ∧ κ n ^ 2 ≤ 1 - ε₀) ∧
      (ε ≤ γ * hbeta ∧ γ * hbeta ≤ 4 - 2 * lam₀ - ε) ∧
      β ≤ hbeta :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

namespace SpecialCaseParamsAssum

variable {S : Set ℝ} {f : ℝ → ℝ} {β hbeta ε ε₀ lam₀ γ : ℝ} {κ : ℕ → ℝ}

/-- Under `SpecialCaseParamsAssum`, `0 < hbeta`. -/
theorem hbeta_pos (h : SpecialCaseParamsAssum S f β hbeta ε ε₀ lam₀ γ κ) : 0 < hbeta :=
  lt_of_le_of_ne (h.beta_nonneg.trans h.beta_le_hbeta)
    (Ne.symm (right_ne_zero_of_mul (ne_of_gt (h.eps_pos.trans_le h.gamma_hbeta_bound.1))))

/-- Under `SpecialCaseParamsAssum`, `0 < γ`. -/
theorem gamma_pos (h : SpecialCaseParamsAssum S f β hbeta ε ε₀ lam₀ γ κ) : 0 < γ :=
  pos_of_mul_pos_left (h.eps_pos.trans_le h.gamma_hbeta_bound.1) h.hbeta_pos.le

/-- Under `SpecialCaseParamsAssum`, `lam₀ < 2`. -/
theorem lam_zero_lt_two (h : SpecialCaseParamsAssum S f β hbeta ε ε₀ lam₀ γ κ) : lam₀ < 2 := by
  linarith [h.gamma_hbeta_bound.1, h.gamma_hbeta_bound.2, h.eps_pos]

/-- Positivity of the denominator coefficient `4 - γ * hbeta - 2 * lam₀`. -/
theorem theta_coeff_pos (h : SpecialCaseParamsAssum S f β hbeta ε ε₀ lam₀ γ κ) :
    0 < 4 - γ * hbeta - 2 * lam₀ := by
  linarith [h.eps_pos, h.gamma_hbeta_bound.2]

/-- Positivity of the denominator coefficient `2 - lam₀ * γ * hbeta`. -/
theorem htheta_coeff_pos (h : SpecialCaseParamsAssum S f β hbeta ε ε₀ lam₀ γ κ) :
    0 < 2 - lam₀ * γ * hbeta := by
  have h1 := mul_le_mul_of_nonneg_right h.gamma_hbeta_bound.2 h.lam0_pos.le
  have h2 : 0 < ε * lam₀ := mul_pos h.eps_pos h.lam0_pos
  nlinarith [sq_nonneg (lam₀ - 1)]

end SpecialCaseParamsAssum

private lemma sc_zeta_bound_of_weighted {f : ℝ → ℝ} {ε₀' : ℝ} {κ : ℕ → ℝ}
    (hbound : ∀ n : ℕ, (f ((n : ℝ) + 1) / f n) ^ 2 * κ n ^ 2 ≤ 1 - ε₀') (n : ℕ) :
    0 ≤ (match n with | 0 => 0 | k + 1 => (f ((k : ℝ) + 1) / f k) ^ 2 * κ k ^ 2) ∧
      (match n with | 0 => 0 | k + 1 => (f ((k : ℝ) + 1) / f k) ^ 2 * κ k ^ 2) ≤ 1 - ε₀' := by
  cases n with
  | zero => exact ⟨le_rfl, (by positivity : (0 : ℝ) ≤
      (f ((0 : ℝ) + 1) / f (0 : ℕ)) ^ 2 * κ 0 ^ 2).trans (by simpa using hbound 0)⟩
  | succ k => exact ⟨by positivity, hbound k⟩

/-- Bridge from `SpecialCaseParamsAssum` and a weighted safeguarding bound to `ParametersAssum`
with `ε₁' = 0`. -/
theorem parametersAssum_of_specialCase {S : Set ℝ} {f : ℝ → ℝ} {β hbeta ε ε₀ ε₀' lam₀ γ : ℝ}
    {κ : ℕ → ℝ} (h : SpecialCaseParamsAssum S f β hbeta ε ε₀ lam₀ γ κ) (hε₀' : 0 ≤ ε₀')
    (hbound : ∀ n : ℕ, (f ((n : ℝ) + 1) / f n) ^ 2 * κ n ^ 2 ≤ 1 - ε₀') :
    ParametersAssum β hbeta ε ε₀' 0 (fun _ ↦ γ) (fun n ↦ f n * lam₀)
      (fun n ↦ (f n * lam₀) ^ 2 / lam₀ - f n * lam₀)
      (fun n ↦ match n with | 0 => 0 | k + 1 => (f ((k : ℝ) + 1) / f k) ^ 2 * κ k ^ 2) := by
  have hlam := lambda_assumption_holds_zero h.lam0_pos h.gamma_pos h.lambdaSeq
  have hlam0_eq : f ((0 : ℕ) : ℝ) * lam₀ = lam₀ := by simp [h.lambdaSeq.map_zero]
  have hlam0_eq' : f 0 * lam₀ = lam₀ := by simp [h.lambdaSeq.map_zero]
  refine ⟨h.eps_pos, hε₀', le_rfl, by simpa [hlam0_eq'] using h.lam0_pos, h.beta_nonneg,
    fun _ ↦ by simp [hlam0_eq'], sc_zeta_bound_of_weighted hbound,
    fun _ ↦ by simpa [hlam0_eq'] using h.gamma_hbeta_bound, fun n ↦ (hlam.2 n).1,
    fun n ↦ by simpa [hlam0_eq] using (hlam.2 n).2, h.beta_le_hbeta⟩

/-- Bridge from `SpecialCaseParamsAssum` and a weighted safeguarding bound to `ParametersAssum`
with some `ε₁' > 0` when `deriv f 0 < 1`. -/
theorem parametersAssum_of_specialCase_pos {S : Set ℝ} {f : ℝ → ℝ}
    {β hbeta ε ε₀ ε₀' lam₀ γ : ℝ} {κ : ℕ → ℝ}
    (h : SpecialCaseParamsAssum S f β hbeta ε ε₀ lam₀ γ κ) (hε₀' : 0 ≤ ε₀')
    (hbound : ∀ n : ℕ, (f ((n : ℝ) + 1) / f n) ^ 2 * κ n ^ 2 ≤ 1 - ε₀')
    (hf' : deriv f 0 < 1) :
    ∃ ε₁' > 0,
      ParametersAssum β hbeta ε ε₀' ε₁' (fun _ ↦ γ) (fun n ↦ f n * lam₀)
        (fun n ↦ (f n * lam₀) ^ 2 / lam₀ - f n * lam₀)
        (fun n ↦ match n with | 0 => 0 | k + 1 => (f ((k : ℝ) + 1) / f k) ^ 2 * κ k ^ 2) := by
  obtain ⟨ε₁', hε₁', _, hlam⟩ := lambda_assumption_holds_pos h.lam0_pos h.gamma_pos h.lambdaSeq hf'
  have hlam0_eq : f ((0 : ℕ) : ℝ) * lam₀ = lam₀ := by simp [h.lambdaSeq.map_zero]
  have hlam0_eq' : f 0 * lam₀ = lam₀ := by simp [h.lambdaSeq.map_zero]
  refine ⟨ε₁', hε₁', h.eps_pos, hε₀', hε₁'.le, by simpa [hlam0_eq'] using h.lam0_pos,
    h.beta_nonneg, fun _ ↦ by simp [hlam0_eq'], sc_zeta_bound_of_weighted hbound,
    fun _ ↦ by simpa [hlam0_eq'] using h.gamma_hbeta_bound, fun n ↦ (hlam n).1,
    fun n ↦ by simpa [hlam0_eq] using (hlam n).2, h.beta_le_hbeta⟩

end SpecialCaseParams

/-! ### Convergence Results for the Parallel-Safeguarding Algorithm -/

section SpecialCaseConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {M : H →L[ℝ] H} {lMin lMax : ℝ}

private lemma sc_safeguarded_of_specialCase (hM : IsMetricOperator M lMin lMax) {A : H → Set H}
    (hA : IsMaximalMonotone A) {C : H → H} {β : ℝ} (hC : IsDualMetricCocoercive hM β C)
    (x₀ : H) {f : ℝ → ℝ} {ε ε₀' ε₁' lam₀ γ hbeta : ℝ} {κ : ℕ → ℝ} (hlam₀ : 0 < lam₀)
    (hpar : ParametersAssum β hbeta ε ε₀' ε₁' (fun _ ↦ γ) (fun n ↦ f n * lam₀)
      (fun n ↦ (f n * lam₀) ^ 2 / lam₀ - f n * lam₀)
      (fun n ↦ match n with | 0 => 0 | k + 1 => (f ((k : ℝ) + 1) / f k) ^ 2 * κ k ^ 2))
    (k : ℕ) :
    algSafeguardedAt hM A C x₀ (fun _ ↦ γ) (fun n ↦ f n * lam₀)
      (fun n ↦ (f n * lam₀) ^ 2 / lam₀ - f n * lam₀) hbeta
      (scU hM A C x₀ γ (fun n ↦ f n * lam₀) hbeta κ)
      (scV γ (fun n ↦ f n * lam₀) (fun n ↦ (f n * lam₀) ^ 2 / lam₀ - f n * lam₀) hbeta
        (scU hM A C x₀ γ (fun n ↦ f n * lam₀) hbeta κ))
      (fun n ↦ match n with | 0 => 0 | m + 1 => (f ((m : ℝ) + 1) / f m) ^ 2 * κ m ^ 2) k :=
  sc_algSafeguardedAt hM hA hC x₀ hpar κ (fun m ↦ by
    rw [mul_div_mul_right _ _ hlam₀.ne', Nat.cast_add, Nat.cast_one]) k

/-- Quantitative residual norm bound for the parallel-safeguarding algorithm under the weighted
safeguarding condition `(f (n + 1) / f n) ^ 2 * κ n ^ 2 ≤ 1`. -/
theorem sc_residual_bound (hM : IsMetricOperator M lMin lMax) {A : H → Set H}
    (hA : IsMaximalMonotone A) {C : H → H} {β : ℝ} (hC : IsDualMetricCocoercive hM β C)
    (x₀ : H) {S : Set ℝ} {f : ℝ → ℝ} {hbeta ε ε₀ lam₀ γ : ℝ} {κ : ℕ → ℝ}
    (h : SpecialCaseParamsAssum S f β hbeta ε ε₀ lam₀ γ κ)
    (hbound : ∀ n : ℕ, (f ((n : ℝ) + 1) / f n) ^ 2 * κ n ^ 2 ≤ 1)
    {xs : H} (hxs : xs ∈ zeroSet (opAdd A (ofFun C))) (n : ℕ) :
    metricNorm M
        (scP hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n -
          scX hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n +
          ((f n - 1) / f n) •
            (scX hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n -
              scPPrev hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n) -
          ((2 - γ * hbeta - 2 * lam₀) / (4 - γ * hbeta - 2 * lam₀)) •
            scU hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n) ^ 2 ≤
      2 * metricNorm M (scY hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ 0 - xs) ^ 2 /
        ((4 - γ * hbeta - 2 * lam₀) * lam₀ * f n ^ 2) := by
  have hpar := parametersAssum_of_specialCase h le_rfl (by simpa only [sub_zero] using hbound)
  have hbd := convergence_ellVec_bound hM hA hC x₀ hpar (scU_zero ..)
    (scV_zero_of_u_zero γ _ _ hbeta (scU_zero ..))
    (sc_safeguarded_of_specialCase hM hA hC x₀ h.lam0_pos hpar) hxs n
  have hlam0' : f ((0 : ℕ) : ℝ) * lam₀ = lam₀ := by simp [h.lambdaSeq.map_zero]
  have hfn_pos : 0 < f n := h.lambdaSeq.pos n (Nat.cast_nonneg n)
  rw [sc_algEllVec_eq hM A C x₀ hpar κ n, hlam0', show (f n * lam₀ - lam₀) / (f n * lam₀) =
    (f n - 1) / f n by field_simp [h.lam0_pos.ne', hfn_pos.ne']] at hbd
  rw [scY_zero]
  refine hbd.trans_eq ?_; field_simp [h.lam0_pos.ne']

/-- Convergence proposition part (i) for the parallel-safeguarding algorithm: when `f n → ∞`,
the residual squared norm obeys the $O(1 / f(n)^2)$ bound and converges to `0`. -/
theorem prop_convergence_sc_i (hM : IsMetricOperator M lMin lMax) {A : H → Set H}
    (hA : IsMaximalMonotone A) {C : H → H} {β : ℝ} (hC : IsDualMetricCocoercive hM β C)
    (x₀ : H) {S : Set ℝ} {f : ℝ → ℝ} {hbeta ε ε₀ lam₀ γ : ℝ} {κ : ℕ → ℝ}
    (h : SpecialCaseParamsAssum S f β hbeta ε ε₀ lam₀ γ κ)
    (hbound : ∀ n : ℕ, (f ((n : ℝ) + 1) / f n) ^ 2 * κ n ^ 2 ≤ 1)
    {xs : H} (hxs : xs ∈ zeroSet (opAdd A (ofFun C)))
    (h_top : Tendsto (fun n : ℕ ↦ f n) atTop atTop) :
    (∀ n : ℕ,
      metricNorm M
          (scP hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n -
            scX hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n +
            ((f n - 1) / f n) •
              (scX hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n -
                scPPrev hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n) -
            ((2 - γ * hbeta - 2 * lam₀) / (4 - γ * hbeta - 2 * lam₀)) •
              scU hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n) ^ 2 ≤
        2 * metricNorm M (scY hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ 0 - xs) ^ 2 /
          ((4 - γ * hbeta - 2 * lam₀) * lam₀ * f n ^ 2)) ∧
      Tendsto (fun n : ℕ ↦
        metricNorm M
          (scP hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n -
            scX hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n +
            ((f n - 1) / f n) •
              (scX hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n -
                scPPrev hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n) -
            ((2 - γ * hbeta - 2 * lam₀) / (4 - γ * hbeta - 2 * lam₀)) •
              scU hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n) ^ 2) atTop (𝓝 0) := by
  refine ⟨fun n ↦ sc_residual_bound hM hA hC x₀ h hbound hxs n, ?_⟩
  let K : ℝ := 2 * metricNorm M (scY hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ 0 - xs) ^ 2 /
    ((4 - γ * hbeta - 2 * lam₀) * lam₀)
  have hpow : Tendsto (fun n : ℕ ↦ f n ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp h_top
  refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
    (tendsto_const_nhds.div_atTop hpow : Tendsto (fun n : ℕ ↦ K / f n ^ 2) atTop (𝓝 0))
  refine (sc_residual_bound hM hA hC x₀ h hbound hxs n).trans_eq ?_
  dsimp only [K]; rw [div_div]

/-- Convergence proposition part (ii) for the parallel-safeguarding algorithm: when `β < hbeta`
and `deriv f 0 < 1`, both `‖p_n - y_n‖_M^2` and `‖p_n - y_n‖^2` are summable. -/
theorem prop_convergence_sc_ii (hM : IsMetricOperator M lMin lMax) {A : H → Set H}
    (hA : IsMaximalMonotone A) {C : H → H} {β : ℝ} (hC : IsDualMetricCocoercive hM β C)
    (x₀ : H) {S : Set ℝ} {f : ℝ → ℝ} {hbeta ε ε₀ lam₀ γ : ℝ} {κ : ℕ → ℝ}
    (h : SpecialCaseParamsAssum S f β hbeta ε ε₀ lam₀ γ κ)
    (hbound : ∀ n : ℕ, (f ((n : ℝ) + 1) / f n) ^ 2 * κ n ^ 2 ≤ 1)
    (hZero : (zeroSet (opAdd A (ofFun C))).Nonempty) (hβ_lt : β < hbeta)
    (hf' : deriv f 0 < 1) :
    Summable (fun n : ℕ ↦
        metricNorm M
          (scP hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n -
            scY hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n) ^ 2) ∧
      Summable (fun n : ℕ ↦
        ‖scP hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n -
          scY hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n‖ ^ 2) := by
  obtain ⟨ε₁', hε₁', hpar⟩ :=
    parametersAssum_of_specialCase_pos h le_rfl (by simpa only [sub_zero] using hbound) hf'
  have hsum_alg := convergence_summable_sub_sq hM hA hC x₀ hpar (scU_zero ..)
    (scV_zero_of_u_zero γ _ _ hbeta (scU_zero ..))
    (sc_safeguarded_of_specialCase hM hA hC x₀ h.lam0_pos hpar) hZero hε₁' hβ_lt
  have hsum_M : Summable (fun n : ℕ ↦ metricNorm M
      (scP hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n -
        scY hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n) ^ 2) := by
    refine hsum_alg.congr fun n ↦ ?_
    have heq := sc_eq_alg hM A C x₀ hbeta κ (hpar.gamma_ne_zero 0) hpar.lam0_pos.ne'
      hpar.lam_ne_zero hpar.mu_eq (hpar.two_sub_lam_zero_mul_gamma_hbeta_pos 0).ne' n
    rw [heq.2.2.2.2.1, heq.2.2.2.2.2.2, ← metricNorm_neg M, neg_sub]
  refine ⟨hsum_M, Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
    (hsum_M.mul_left lMin⁻¹)⟩
  have hlow := hM.lower_le (scP hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n -
    scY hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n)
  rw [← metricNorm_sq hM] at hlow
  exact (le_inv_mul_iff₀ hM.pos_lower).mpr hlow

/-- Convergence proposition part (iii) for the parallel-safeguarding algorithm: when `κ n ^ 2` is
uniformly bounded below `1` and `deriv f 0 = 0`, `scP` converges weakly to a solution in
`zeroSet (opAdd A (ofFun C))`. -/
theorem prop_convergence_sc_iii (hM : IsMetricOperator M lMin lMax) {A : H → Set H}
    (hA : IsMaximalMonotone A) {C : H → H} {β : ℝ} (hC : IsDualMetricCocoercive hM β C)
    (x₀ : H) {S : Set ℝ} {f : ℝ → ℝ} {hbeta ε ε₀ lam₀ γ : ℝ} {κ : ℕ → ℝ}
    (h : SpecialCaseParamsAssum S f β hbeta ε ε₀ lam₀ γ κ)
    (hZero : (zeroSet (opAdd A (ofFun C))).Nonempty)
    (hc : ∃ c < 1, ∀ n : ℕ, κ n ^ 2 ≤ c) (hf' : deriv f 0 = 0) :
    ∃ xBar ∈ zeroSet (opAdd A (ofFun C)),
      Tendsto (fun n : ℕ ↦
        toWeakSpace ℝ H (scP hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n)) atTop
        (𝓝 (toWeakSpace ℝ H xBar)) := by
  obtain ⟨c, hc_lt, hc_bd⟩ := hc
  have hε₀' : 0 < 1 - c := sub_pos.mpr hc_lt
  have hf1_nat : ∀ k : ℕ, f k = 1 :=
    fun k ↦ h.lambdaSeq.eq_one_of_deriv_zero_eq_zero hf' k (Nat.cast_nonneg k)
  have hf1_succ : ∀ k : ℕ, f ((k : ℝ) + 1) = 1 :=
    fun k ↦ h.lambdaSeq.eq_one_of_deriv_zero_eq_zero hf' ((k : ℝ) + 1) (by positivity)
  have hbound : ∀ k : ℕ, (f ((k : ℝ) + 1) / f k) ^ 2 * κ k ^ 2 ≤ 1 - (1 - c) := fun k ↦ by
    rw [hf1_succ k, hf1_nat k, div_one, one_pow, one_mul]; linarith [hc_bd k]
  obtain ⟨ε₁', hε₁', hpar⟩ :=
    parametersAssum_of_specialCase_pos h hε₀'.le hbound (by rw [hf']; exact zero_lt_one)
  obtain ⟨xBar, hxBar, hweak⟩ := convergence_weak_of_const_lam hM hA hC x₀ hpar (scU_zero ..)
    (scV_zero_of_u_zero γ _ _ hbeta (scU_zero ..))
    (sc_safeguarded_of_specialCase hM hA hC x₀ h.lam0_pos hpar) hZero hε₀' hε₁'
    (fun k ↦ by rw [hf1_nat k, hf1_nat 0])
  refine ⟨xBar, hxBar, hweak.congr fun n ↦ ?_⟩
  rw [(sc_eq_alg hM A C x₀ hbeta κ (hpar.gamma_ne_zero 0) hpar.lam0_pos.ne'
    hpar.lam_ne_zero hpar.mu_eq (hpar.two_sub_lam_zero_mul_gamma_hbeta_pos 0).ne' n).2.2.2.2.2.2]

/-- Variational inclusion satisfied by `scP`:
$\gamma^{-1} M(y_n - p_n) + (C p_n - C y_n) \in (A + C)(p_n)$. -/
theorem scP_mem_opAdd (hM : IsMetricOperator M lMin lMax) {A : H → Set H}
    (hA : IsMaximalMonotone A) (C : H → H) (x₀ : H) {γ : ℝ} (hγ : 0 < γ)
    (lam : ℕ → ℝ) (hbeta : ℝ) (κ : ℕ → ℝ) (n : ℕ) :
    (1 / γ) • M (scY hM A C x₀ γ lam hbeta κ n - scP hM A C x₀ γ lam hbeta κ n) +
        (C (scP hM A C x₀ γ lam hbeta κ n) - C (scY hM A C x₀ γ lam hbeta κ n)) ∈
      opAdd A (ofFun C) (scP hM A C x₀ γ lam hbeta κ n) := by
  have hmem := hA.precondFBStep_mem hM C hγ (scY hM A C x₀ γ lam hbeta κ n)
  rw [← scP_eq_precondFBStep] at hmem
  exact ⟨(1 / γ) • M (scY hM A C x₀ γ lam hbeta κ n - scP hM A C x₀ γ lam hbeta κ n) -
    C (scY hM A C x₀ γ lam hbeta κ n), hmem, C (scP hM A C x₀ γ lam hbeta κ n), rfl, by abel⟩

/-- Residual convergence to zero in the monotone inclusion when `β < hbeta` and `deriv f 0 < 1`. -/
theorem sc_residual_tendsto_zero_of_summable (hM : IsMetricOperator M lMin lMax)
    {A : H → Set H} (hA : IsMaximalMonotone A) {C : H → H} {β : ℝ}
    (hC : IsDualMetricCocoercive hM β C) (x₀ : H) {S : Set ℝ} {f : ℝ → ℝ}
    {hbeta ε ε₀ lam₀ γ : ℝ} {κ : ℕ → ℝ} (h : SpecialCaseParamsAssum S f β hbeta ε ε₀ lam₀ γ κ)
    (hbound : ∀ n : ℕ, (f ((n : ℝ) + 1) / f n) ^ 2 * κ n ^ 2 ≤ 1)
    (hZero : (zeroSet (opAdd A (ofFun C))).Nonempty) (hβ_lt : β < hbeta) (hf' : deriv f 0 < 1) :
    Tendsto (fun n : ℕ ↦ M (scY hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n -
          scP hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n) +
        (C (scP hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n) -
          C (scY hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n))) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (1 / γ) • M (scY hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n -
          scP hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n) +
        (C (scP hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n) -
          C (scY hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n))) atTop (𝓝 0) := by
  have hnorm0 : Tendsto (fun n : ℕ ↦ ‖scP hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n -
      scY hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n‖) atTop (𝓝 0) := by
    simpa [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp
        (prop_convergence_sc_ii hM hA hC x₀ h hbound hZero hβ_lt hf').2.tendsto_atTop_zero
  have hdiff0 := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0
  have hM0 : Tendsto (fun n : ℕ ↦ M (scY hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n -
      scP hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero] using
      (M.continuous.tendsto 0).comp (by simpa using hdiff0.neg)
  have hC0 : Tendsto (fun n : ℕ ↦ C (scP hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n) -
      C (scY hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (by simpa using hnorm0.const_mul (Real.toNNReal (β * lMax) : ℝ)))
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact (hC.lipschitzWith h.beta_nonneg).dist_le_mul _ _
  refine ⟨by simpa only [add_zero] using hM0.add hC0, ?_⟩
  simpa only [smul_zero, add_zero] using (hM0.const_smul (1 / γ)).add hC0

/-- Weak convergence of `scP` to a unique solution in `zeroSet (opAdd A (ofFun C))` when
`β < hbeta`, `deriv f 0 < 1`, and `‖scP ... n - z‖_M` converges for every `z ∈ zeroSet (A + C)`. -/
theorem scP_weak_convergence_of_tendsto_metricNorm (hM : IsMetricOperator M lMin lMax)
    {A : H → Set H} (hA : IsMaximalMonotone A) {C : H → H} {β : ℝ}
    (hC : IsDualMetricCocoercive hM β C) (x₀ : H) {S : Set ℝ} {f : ℝ → ℝ}
    {hbeta ε ε₀ lam₀ γ : ℝ} {κ : ℕ → ℝ} (h : SpecialCaseParamsAssum S f β hbeta ε ε₀ lam₀ γ κ)
    (hbound : ∀ n : ℕ, (f ((n : ℝ) + 1) / f n) ^ 2 * κ n ^ 2 ≤ 1)
    (hZero : (zeroSet (opAdd A (ofFun C))).Nonempty) (hβ_lt : β < hbeta) (hf' : deriv f 0 < 1)
    (hlim : ∀ z ∈ zeroSet (opAdd A (ofFun C)), ∃ l : ℝ, Tendsto (fun n : ℕ ↦
      metricNorm M (scP hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n - z)) atTop (𝓝 l)) :
    ∃! xBar : H, xBar ∈ zeroSet (opAdd A (ofFun C)) ∧
      Tendsto (fun n : ℕ ↦ toWeakSpace ℝ H (scP hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta κ n))
        atTop (𝓝 (toWeakSpace ℝ H xBar)) := by
  have hw0 := (sc_residual_tendsto_zero_of_summable hM hA hC x₀ h hbound hZero hβ_lt hf').2
  have hmax := isMaximalMonotone_opAdd_ofFun_of_isDualMetricCocoercive hM h.beta_nonneg hA hC
  refine opial_tendsto_toWeakSpace_of_tendsto_metricNorm_sub hM hZero hlim
    (fun φ hφ xBar hpφ ↦ hmax.mem_of_tendsto_toWeakSpace_of_tendsto hpφ
      (hw0.comp hφ.tendsto_atTop) fun k ↦ scP_mem_opAdd hM hA C x₀ h.gamma_pos _ hbeta κ (φ k))

end SpecialCaseConvergence

/-! ### Fixed-$\kappa$, $\lambda_0 = 1$ Special Case -/

section FixedKappa

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {M : H →L[ℝ] H} {lMin lMax : ℝ}

/-- Three-tuple state `(p_{n-1}, u_{n-1}, u_n)` for the fixed-$\kappa$, $\lambda_0 = 1$
special case, initialized at `(x₀, 0, 0)`. -/
noncomputable def fixedKappaState (hM : IsMetricOperator M lMin lMax) (A : H → Set H)
    (C : H → H) (x₀ : H) (γ hbeta κ : ℝ) : ℕ → H × H × H
  | 0 => (x₀, 0, 0)
  | n + 1 =>
      let s := fixedKappaState hM A C x₀ γ hbeta κ n
      let pn := precondResolvent M A γ
        ((s.1 + s.2.2 - s.2.1) - γ • metricInv hM (C (s.1 + s.2.2 - s.2.1)))
      let un1 := κ • (((2 - γ * hbeta) / 2) • (pn - s.1 + s.2.1) + (γ * hbeta / 2) • s.2.2)
      (pn, s.2.2, un1)

/-- Shifted resolvent sequence $p_{n-1}$ of `fixedKappaState`. -/
noncomputable def fixedKappaPPrev (hM : IsMetricOperator M lMin lMax) (A : H → Set H)
    (C : H → H) (x₀ : H) (γ hbeta κ : ℝ) (n : ℕ) : H :=
  (fixedKappaState hM A C x₀ γ hbeta κ n).1
/-- Shifted deviation sequence $u_{n-1}$ of `fixedKappaState` (with $u_{-1} = 0$). -/
noncomputable def fixedKappaUPrev (hM : IsMetricOperator M lMin lMax) (A : H → Set H)
    (C : H → H) (x₀ : H) (γ hbeta κ : ℝ) (n : ℕ) : H :=
  (fixedKappaState hM A C x₀ γ hbeta κ n).2.1
/-- Deviation sequence $u_n$ of `fixedKappaState` (with $u_0 = 0$). -/
noncomputable def fixedKappaU (hM : IsMetricOperator M lMin lMax) (A : H → Set H)
    (C : H → H) (x₀ : H) (γ hbeta κ : ℝ) (n : ℕ) : H :=
  (fixedKappaState hM A C x₀ γ hbeta κ n).2.2
/-- Resolvent iterate sequence $p_n$ of `fixedKappaState`. -/
noncomputable def fixedKappaP (hM : IsMetricOperator M lMin lMax) (A : H → Set H)
    (C : H → H) (x₀ : H) (γ hbeta κ : ℝ) (n : ℕ) : H :=
  (fixedKappaState hM A C x₀ γ hbeta κ (n + 1)).1

theorem fixedKappaUPrev_def (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ hbeta κ : ℝ) (n : ℕ) :
    fixedKappaUPrev hM A C x₀ γ hbeta κ n = (fixedKappaState hM A C x₀ γ hbeta κ n).2.1 := rfl
theorem fixedKappaU_def (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ hbeta κ : ℝ) (n : ℕ) :
    fixedKappaU hM A C x₀ γ hbeta κ n = (fixedKappaState hM A C x₀ γ hbeta κ n).2.2 := rfl
theorem fixedKappaP_def (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ hbeta κ : ℝ) (n : ℕ) :
    fixedKappaP hM A C x₀ γ hbeta κ n = (fixedKappaState hM A C x₀ γ hbeta κ (n + 1)).1 := rfl

@[simp, grind =] theorem fixedKappaPPrev_zero (hM : IsMetricOperator M lMin lMax) (A : H → Set H)
    (C : H → H) (x₀ : H) (γ hbeta κ : ℝ) : fixedKappaPPrev hM A C x₀ γ hbeta κ 0 = x₀ := rfl
@[simp, grind =] theorem fixedKappaUPrev_zero (hM : IsMetricOperator M lMin lMax) (A : H → Set H)
    (C : H → H) (x₀ : H) (γ hbeta κ : ℝ) : fixedKappaUPrev hM A C x₀ γ hbeta κ 0 = 0 := rfl
@[simp, grind =] theorem fixedKappaU_zero (hM : IsMetricOperator M lMin lMax) (A : H → Set H)
    (C : H → H) (x₀ : H) (γ hbeta κ : ℝ) : fixedKappaU hM A C x₀ γ hbeta κ 0 = 0 := rfl
@[simp, grind =] theorem fixedKappaPPrev_succ (hM : IsMetricOperator M lMin lMax) (A : H → Set H)
    (C : H → H) (x₀ : H) (γ hbeta κ : ℝ) (n : ℕ) :
    fixedKappaPPrev hM A C x₀ γ hbeta κ (n + 1) = fixedKappaP hM A C x₀ γ hbeta κ n := rfl
@[simp, grind =] theorem fixedKappaUPrev_succ (hM : IsMetricOperator M lMin lMax) (A : H → Set H)
    (C : H → H) (x₀ : H) (γ hbeta κ : ℝ) (n : ℕ) :
    fixedKappaUPrev hM A C x₀ γ hbeta κ (n + 1) = fixedKappaU hM A C x₀ γ hbeta κ n := rfl

theorem fixedKappaP_eq (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ hbeta κ : ℝ) (n : ℕ) :
    fixedKappaP hM A C x₀ γ hbeta κ n = precondResolvent M A γ
      ((fixedKappaPPrev hM A C x₀ γ hbeta κ n + fixedKappaU hM A C x₀ γ hbeta κ n -
          fixedKappaUPrev hM A C x₀ γ hbeta κ n) -
        γ • metricInv hM (C (fixedKappaPPrev hM A C x₀ γ hbeta κ n +
          fixedKappaU hM A C x₀ γ hbeta κ n - fixedKappaUPrev hM A C x₀ γ hbeta κ n))) := rfl

theorem fixedKappaU_succ (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ hbeta κ : ℝ) (n : ℕ) :
    fixedKappaU hM A C x₀ γ hbeta κ (n + 1) = κ • (((2 - γ * hbeta) / 2) •
        (fixedKappaP hM A C x₀ γ hbeta κ n - fixedKappaPPrev hM A C x₀ γ hbeta κ n +
          fixedKappaUPrev hM A C x₀ γ hbeta κ n) +
      (γ * hbeta / 2) • fixedKappaU hM A C x₀ γ hbeta κ n) := rfl

/-- Equivalence of `fixedKappaState` and `scState` when $\lambda_n \equiv 1$ and
$\kappa_n \equiv \kappa$. -/
theorem fixedKappa_eq_sc (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ hbeta κ : ℝ) (n : ℕ) :
    fixedKappaP hM A C x₀ γ hbeta κ n = scP hM A C x₀ γ (fun _ ↦ 1) hbeta (fun _ ↦ κ) n ∧
      fixedKappaU hM A C x₀ γ hbeta κ n = scU hM A C x₀ γ (fun _ ↦ 1) hbeta (fun _ ↦ κ) n := by
  have hinv : ∀ k : ℕ, fixedKappaPPrev hM A C x₀ γ hbeta κ k =
        scPPrev hM A C x₀ γ (fun _ ↦ 1) hbeta (fun _ ↦ κ) k ∧
      fixedKappaU hM A C x₀ γ hbeta κ k = scU hM A C x₀ γ (fun _ ↦ 1) hbeta (fun _ ↦ κ) k ∧
      scX hM A C x₀ γ (fun _ ↦ 1) hbeta (fun _ ↦ κ) k =
        fixedKappaPPrev hM A C x₀ γ hbeta κ k - fixedKappaUPrev hM A C x₀ γ hbeta κ k ∧
      (2 - γ * hbeta = 0 → scU hM A C x₀ γ (fun _ ↦ 1) hbeta (fun _ ↦ κ) k = 0) := fun k ↦ by
    induction k with
    | zero => exact ⟨rfl, rfl, by simp, fun _ ↦ rfl⟩
    | succ m ih =>
      have hy : scY hM A C x₀ γ (fun _ ↦ 1) hbeta (fun _ ↦ κ) m =
          fixedKappaPPrev hM A C x₀ γ hbeta κ m + fixedKappaU hM A C x₀ γ hbeta κ m -
            fixedKappaUPrev hM A C x₀ γ hbeta κ m := by
        rw [scY_eq, sub_self, zero_div, zero_smul, add_zero, ih.2.2.1, ih.2.1]; abel
      have hp : fixedKappaP hM A C x₀ γ hbeta κ m =
          scP hM A C x₀ γ (fun _ ↦ 1) hbeta (fun _ ↦ κ) m := by rw [fixedKappaP_eq, scP_eq, hy]
      have hx : scX hM A C x₀ γ (fun _ ↦ 1) hbeta (fun _ ↦ κ) (m + 1) =
          fixedKappaP hM A C x₀ γ hbeta κ m - fixedKappaU hM A C x₀ γ hbeta κ m := by
        rw [scX_succ, sub_self, zero_smul, add_zero, one_smul, hy, ih.2.2.1, hp, ih.2.1]; abel
      have hu : fixedKappaU hM A C x₀ γ hbeta κ (m + 1) =
          scU hM A C x₀ γ (fun _ ↦ 1) hbeta (fun _ ↦ κ) (m + 1) := by
        rw [fixedKappaU_succ, scU_succ, hp, ih.2.2.1, ih.2.1, sub_self, zero_div, zero_smul,
          add_zero]
        by_cases h2 : 2 - γ * hbeta = 0
        · have h4 : 4 - γ * hbeta - 2 * 1 = 0 := by linarith
          rw [ih.2.2.2 h2, h2, h4]; simp
        · have hc1 : κ * ((2 - γ * hbeta) / 2) * (-(γ * hbeta) / (2 - γ * hbeta)) =
              -(κ * (γ * hbeta / 2)) := by field_simp [h2]
          rw [show 4 - γ * hbeta - 2 * 1 = 2 - γ * hbeta by ring,
            show 2 - γ * hbeta - 2 * 1 = -(γ * hbeta) by ring, ← ih.2.1,
            smul_add, smul_sub, smul_smul, smul_smul, smul_smul, hc1]
          module
      exact ⟨hp, hu, hx, fun h2 ↦ by
        rw [scU_succ, show 4 - γ * hbeta - 2 * 1 = 0 by linarith, zero_div, mul_zero, zero_smul]⟩
  exact ⟨(hinv (n + 1)).1, (hinv n).2.1⟩

/-- Weak convergence of `fixedKappaP` to a zero of $A + C$ when $\kappa \in (-1, 1)$ and
$\varepsilon \le \gamma \hat{\beta} \le 2 - \varepsilon$. -/
theorem fixedKappa_weak_convergence (hM : IsMetricOperator M lMin lMax) {A : H → Set H}
    (hA : IsMaximalMonotone A) {C : H → H} {β : ℝ} (hC : IsDualMetricCocoercive hM β C)
    (x₀ : H) {hbeta ε γ κ : ℝ} (hε : 0 < ε) (hβ : 0 ≤ β) (hβhb : β ≤ hbeta)
    (hγhb : ε ≤ γ * hbeta ∧ γ * hbeta ≤ 2 - ε) (hκ : κ ∈ Set.Ioo (-1 : ℝ) 1)
    (hZero : (zeroSet (opAdd A (ofFun C))).Nonempty) :
    ∃ xBar ∈ zeroSet (opAdd A (ofFun C)),
      Tendsto (fun n : ℕ ↦ toWeakSpace ℝ H (fixedKappaP hM A C x₀ γ hbeta κ n)) atTop
        (𝓝 (toWeakSpace ℝ H xBar)) := by
  have hκ_sq : κ ^ 2 < 1 := by nlinarith [hκ.1, hκ.2]
  have hsc : SpecialCaseParamsAssum Set.univ (fun _ ↦ (1 : ℝ)) β hbeta ε 0 1 γ (fun _ ↦ κ) :=
    ⟨hε, le_rfl, zero_lt_one, hβ, lambdaSeqAssum_const_one,
      fun _ ↦ ⟨sq_nonneg κ, by linarith⟩, ⟨hγhb.1, by linarith [hγhb.2]⟩, hβhb⟩
  obtain ⟨xBar, hxBar, hweak⟩ := prop_convergence_sc_iii hM hA hC x₀ hsc hZero
    ⟨κ ^ 2, hκ_sq, fun _ ↦ le_rfl⟩ deriv_const_one_zero
  refine ⟨xBar, hxBar, hweak.congr fun n ↦ ?_⟩
  simp only [one_mul, (fixedKappa_eq_sc hM A C x₀ γ hbeta κ n).1]

/-- When $\kappa = 0$, `fixedKappaU` vanishes identically and `fixedKappaP` reduces to standard
preconditioned forward--backward iteration. -/
theorem fixedKappa_zero_eq_fb (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ hbeta : ℝ) (n : ℕ) :
    fixedKappaU hM A C x₀ γ hbeta 0 n = 0 ∧
      fixedKappaP hM A C x₀ γ hbeta 0 n = (precondFBStep hM A C γ)^[n + 1] x₀ := by
  have hinv : ∀ k : ℕ, fixedKappaUPrev hM A C x₀ γ hbeta 0 k = 0 ∧
      fixedKappaU hM A C x₀ γ hbeta 0 k = 0 ∧
      fixedKappaPPrev hM A C x₀ γ hbeta 0 k = (precondFBStep hM A C γ)^[k] x₀ := fun k ↦ by
    induction k with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ m ih =>
      refine ⟨ih.2.1, by rw [fixedKappaU_succ, zero_smul], ?_⟩
      rw [fixedKappaPPrev_succ, fixedKappaP_eq, ih.1, ih.2.1, ih.2.2, add_zero, sub_zero,
        Function.iterate_succ_apply']
      rfl
  exact ⟨(hinv n).2.1, (hinv (n + 1)).2.2⟩

end FixedKappa

/-! ### Alternative Formulation Eliminating $x_n$ -/

section EliminatingX

private lemma linComb5_sc {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a₁ a₂ a₃ a₄ a₅ : ℝ} (h₁ : a₁ = 0) (h₂ : a₂ = 0) (h₃ : a₃ = 0) (h₄ : a₄ = 0) (h₅ : a₅ = 0)
    (v₁ v₂ v₃ v₄ v₅ : E) : a₁ • v₁ + a₂ • v₂ + a₃ • v₃ + a₄ • v₄ + a₅ • v₅ = 0 := by
  simp [h₁, h₂, h₃, h₄, h₅]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {M : H →L[ℝ] H} {lMin lMax : ℝ}

/-- Four-tuple state `(y_n, y_{n-1}, p_{n-1}, u_n)` for the $x_n$-eliminated formulation,
initialized at `(x₀, x₀, x₀, 0)`. -/
noncomputable def scNoXState (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (κ : ℕ → ℝ) : ℕ → H × H × H × H
  | 0 => (x₀, x₀, x₀, 0)
  | n + 1 =>
      let s := scNoXState hM A C x₀ γ lam hbeta κ n
      let pn := precondResolvent M A γ (s.1 - γ • metricInv hM (C s.1))
      let un1 := κ n • (((4 - γ * hbeta - 2 * lam 0) / 2) •
        (pn - s.1 - ((lam n - lam 0) / lam n) • (s.2.2.1 - s.2.1)) + s.2.2.2)
      let yn1 := s.1 + (lam 0 * lam n / lam (n + 1)) • (pn - s.1) + un1 -
        (lam n / lam (n + 1)) • s.2.2.2 +
        ((lam n - lam 0) / lam (n + 1)) • ((s.1 - s.2.1) + lam 0 • (s.2.1 - s.2.2.1))
      (yn1, s.1, pn, un1)

/-- Extrapolated sequence $y_n$ of `scNoXState`. -/
noncomputable def scNoXY (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (κ : ℕ → ℝ) (n : ℕ) : H :=
  (scNoXState hM A C x₀ γ lam hbeta κ n).1
/-- Shifted sequence $y_{n-1}$ of `scNoXState` (with $y_{-1} = x_0$). -/
noncomputable def scNoXYPrev (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (κ : ℕ → ℝ) (n : ℕ) : H :=
  (scNoXState hM A C x₀ γ lam hbeta κ n).2.1
/-- Shifted resolvent sequence $p_{n-1}$ of `scNoXState` (with $p_{-1} = x_0$). -/
noncomputable def scNoXPPrev (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (κ : ℕ → ℝ) (n : ℕ) : H :=
  (scNoXState hM A C x₀ γ lam hbeta κ n).2.2.1
/-- Deviation sequence $u_n$ of `scNoXState` (with $u_0 = 0$). -/
noncomputable def scNoXU (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (κ : ℕ → ℝ) (n : ℕ) : H :=
  (scNoXState hM A C x₀ γ lam hbeta κ n).2.2.2
/-- Resolvent iterate sequence $p_n$ of `scNoXState`. -/
noncomputable def scNoXP (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (κ : ℕ → ℝ) (n : ℕ) : H :=
  (scNoXState hM A C x₀ γ lam hbeta κ (n + 1)).2.2.1

@[simp, grind =] theorem scNoXY_zero (hM : IsMetricOperator M lMin lMax) (A : H → Set H)
    (C : H → H) (x₀ : H) (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (κ : ℕ → ℝ) :
    scNoXY hM A C x₀ γ lam hbeta κ 0 = x₀ := rfl
@[simp, grind =] theorem scNoXYPrev_zero (hM : IsMetricOperator M lMin lMax) (A : H → Set H)
    (C : H → H) (x₀ : H) (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (κ : ℕ → ℝ) :
    scNoXYPrev hM A C x₀ γ lam hbeta κ 0 = x₀ := rfl
@[simp, grind =] theorem scNoXPPrev_zero (hM : IsMetricOperator M lMin lMax) (A : H → Set H)
    (C : H → H) (x₀ : H) (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (κ : ℕ → ℝ) :
    scNoXPPrev hM A C x₀ γ lam hbeta κ 0 = x₀ := rfl
@[simp, grind =] theorem scNoXU_zero (hM : IsMetricOperator M lMin lMax) (A : H → Set H)
    (C : H → H) (x₀ : H) (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (κ : ℕ → ℝ) :
    scNoXU hM A C x₀ γ lam hbeta κ 0 = 0 := rfl
@[simp, grind =] theorem scNoXYPrev_succ (hM : IsMetricOperator M lMin lMax) (A : H → Set H)
    (C : H → H) (x₀ : H) (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (κ : ℕ → ℝ) (n : ℕ) :
    scNoXYPrev hM A C x₀ γ lam hbeta κ (n + 1) = scNoXY hM A C x₀ γ lam hbeta κ n := rfl
@[simp, grind =] theorem scNoXPPrev_succ (hM : IsMetricOperator M lMin lMax) (A : H → Set H)
    (C : H → H) (x₀ : H) (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (κ : ℕ → ℝ) (n : ℕ) :
    scNoXPPrev hM A C x₀ γ lam hbeta κ (n + 1) = scNoXP hM A C x₀ γ lam hbeta κ n := rfl

theorem scNoXP_eq (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H) (x₀ : H)
    (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (κ : ℕ → ℝ) (n : ℕ) :
    scNoXP hM A C x₀ γ lam hbeta κ n = precondResolvent M A γ
      (scNoXY hM A C x₀ γ lam hbeta κ n -
        γ • metricInv hM (C (scNoXY hM A C x₀ γ lam hbeta κ n))) := rfl

theorem scNoXU_succ (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H) (x₀ : H)
    (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (κ : ℕ → ℝ) (n : ℕ) :
    scNoXU hM A C x₀ γ lam hbeta κ (n + 1) = κ n • (((4 - γ * hbeta - 2 * lam 0) / 2) •
      (scNoXP hM A C x₀ γ lam hbeta κ n - scNoXY hM A C x₀ γ lam hbeta κ n -
        ((lam n - lam 0) / lam n) •
          (scNoXPPrev hM A C x₀ γ lam hbeta κ n - scNoXYPrev hM A C x₀ γ lam hbeta κ n)) +
      scNoXU hM A C x₀ γ lam hbeta κ n) := rfl

theorem scNoXY_succ (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H) (x₀ : H)
    (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (κ : ℕ → ℝ) (n : ℕ) :
    scNoXY hM A C x₀ γ lam hbeta κ (n + 1) = scNoXY hM A C x₀ γ lam hbeta κ n +
      (lam 0 * lam n / lam (n + 1)) •
        (scNoXP hM A C x₀ γ lam hbeta κ n - scNoXY hM A C x₀ γ lam hbeta κ n) +
      scNoXU hM A C x₀ γ lam hbeta κ (n + 1) -
      (lam n / lam (n + 1)) • scNoXU hM A C x₀ γ lam hbeta κ n +
      ((lam n - lam 0) / lam (n + 1)) •
        ((scNoXY hM A C x₀ γ lam hbeta κ n - scNoXYPrev hM A C x₀ γ lam hbeta κ n) +
          lam 0 • (scNoXYPrev hM A C x₀ γ lam hbeta κ n -
            scNoXPPrev hM A C x₀ γ lam hbeta κ n)) := rfl

/-- Equivalence of `scNoXState` and `scState` whenever `lam 0 ≠ 0` and `∀ n, lam n ≠ 0`. -/
theorem prop_algs_equal_with_without_xn (hM : IsMetricOperator M lMin lMax) (A : H → Set H)
    (C : H → H) (x₀ : H) (γ : ℝ) {lam : ℕ → ℝ} (hbeta : ℝ) (κ : ℕ → ℝ)
    (hlam0 : lam 0 ≠ 0) (hlam : ∀ n : ℕ, lam n ≠ 0) (n : ℕ) :
    scNoXY hM A C x₀ γ lam hbeta κ n = scY hM A C x₀ γ lam hbeta κ n ∧
      scNoXP hM A C x₀ γ lam hbeta κ n = scP hM A C x₀ γ lam hbeta κ n ∧
      scNoXU hM A C x₀ γ lam hbeta κ n = scU hM A C x₀ γ lam hbeta κ n := by
  have hinv : ∀ k : ℕ, scNoXY hM A C x₀ γ lam hbeta κ k = scY hM A C x₀ γ lam hbeta κ k ∧
      scNoXYPrev hM A C x₀ γ lam hbeta κ k = scYPrev hM A C x₀ γ lam hbeta κ k ∧
      scNoXPPrev hM A C x₀ γ lam hbeta κ k = scPPrev hM A C x₀ γ lam hbeta κ k ∧
      scNoXU hM A C x₀ γ lam hbeta κ k = scU hM A C x₀ γ lam hbeta κ k ∧
      (4 - γ * hbeta - 2 * lam 0 = 0 → scU hM A C x₀ γ lam hbeta κ k = 0) := fun k ↦ by
    induction k with
    | zero => exact ⟨(scY_zero ..).symm, rfl, rfl, rfl, fun _ ↦ rfl⟩
    | succ m ih =>
      have hp : scNoXP hM A C x₀ γ lam hbeta κ m = scP hM A C x₀ γ lam hbeta κ m := by
        rw [scNoXP_eq, scP_eq, ih.1]
      have hx_elim : scX hM A C x₀ γ lam hbeta κ m = (lam m / lam 0) •
          (scY hM A C x₀ γ lam hbeta κ m - ((lam m - lam 0) / lam m) •
            scYPrev hM A C x₀ γ lam hbeta κ m - scU hM A C x₀ γ lam hbeta κ m) := by
        have h1 : (lam m / lam 0) • (scY hM A C x₀ γ lam hbeta κ m -
            ((lam m - lam 0) / lam m) • scYPrev hM A C x₀ γ lam hbeta κ m -
            scU hM A C x₀ γ lam hbeta κ m) =
            ((lam m / lam 0) * (1 - (lam m - lam 0) / lam m)) •
              scX hM A C x₀ γ lam hbeta κ m := by rw [scY_eq]; module
        rw [h1, show (lam m / lam 0) * (1 - (lam m - lam 0) / lam m) = 1 by
          field_simp [hlam0, hlam m]; ring, one_smul]
      set p := scP hM A C x₀ γ lam hbeta κ m; set y := scY hM A C x₀ γ lam hbeta κ m
      set yp := scYPrev hM A C x₀ γ lam hbeta κ m; set pp := scPPrev hM A C x₀ γ lam hbeta κ m
      set u := scU hM A C x₀ γ lam hbeta κ m
      have hu : scNoXU hM A C x₀ γ lam hbeta κ (m + 1) =
          scU hM A C x₀ γ lam hbeta κ (m + 1) := by
        by_cases h4 : 4 - γ * hbeta - 2 * lam 0 = 0
        · rw [scNoXU_succ, scU_succ, h4, zero_div, mul_zero, zero_smul, zero_smul, zero_add,
            ih.2.2.2.1, ih.2.2.2.2 h4, smul_zero]
        · rw [← sub_eq_zero, scNoXU_succ, scU_succ, ih.1, hp, ih.2.1, ih.2.2.1, ih.2.2.2.1,
            hx_elim]
          rw [show κ m • (((4 - γ * hbeta - 2 * lam 0) / 2) •
                (p - y - ((lam m - lam 0) / lam m) • (pp - yp)) + u) -
              (κ m * ((4 - γ * hbeta - 2 * lam 0) / 2)) •
                (p - (lam m / lam 0) • (y - ((lam m - lam 0) / lam m) • yp - u) +
                  ((lam m - lam 0) / lam m) •
                    ((lam m / lam 0) • (y - ((lam m - lam 0) / lam m) • yp - u) - pp) -
                  ((2 - γ * hbeta - 2 * lam 0) / (4 - γ * hbeta - 2 * lam 0)) • u) =
              (0 : ℝ) • p + (κ m * ((4 - γ * hbeta - 2 * lam 0) / 2) *
                (-1 + (1 - (lam m - lam 0) / lam m) * (lam m / lam 0))) • y +
              (κ m * ((4 - γ * hbeta - 2 * lam 0) / 2) * ((lam m - lam 0) / lam m -
                (1 - (lam m - lam 0) / lam m) * (lam m / lam 0) * ((lam m - lam 0) / lam m))) •
                yp + (0 : ℝ) • pp + (κ m * (1 - ((4 - γ * hbeta - 2 * lam 0) / 2) *
                ((1 - (lam m - lam 0) / lam m) * (lam m / lam 0) -
                  (2 - γ * hbeta - 2 * lam 0) / (4 - γ * hbeta - 2 * lam 0)))) • u by module]
          refine linComb5_sc rfl ?_ ?_ rfl ?_ p y yp pp u <;>
            (field_simp [hlam0, hlam m, h4]; ring)
      have hYm1 : scY hM A C x₀ γ lam hbeta κ (m + 1) =
          (lam m / lam 0) • (y - ((lam m - lam 0) / lam m) • yp - u) +
              lam m • (p - y) + (lam m - lam 0) • (yp - pp) +
            ((lam (m + 1) - lam 0) / lam (m + 1)) • (y - ((lam m / lam 0) •
              (y - ((lam m - lam 0) / lam m) • yp - u) + lam m • (p - y) +
              (lam m - lam 0) • (yp - pp))) + scU hM A C x₀ γ lam hbeta κ (m + 1) := by
        rw [scY_eq, scYPrev_succ, scX_succ, hx_elim]
      have hy : scNoXY hM A C x₀ γ lam hbeta κ (m + 1) =
          scY hM A C x₀ γ lam hbeta κ (m + 1) := by
        rw [← sub_eq_zero, scNoXY_succ, ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, hp, hu, hYm1]
        rw [show y + (lam 0 * lam m / lam (m + 1)) • (p - y) + scU hM A C x₀ γ lam hbeta κ (m + 1) -
              (lam m / lam (m + 1)) • u + ((lam m - lam 0) / lam (m + 1)) • ((y - yp) + lam 0 •
              (yp - pp)) - ((lam m / lam 0) • (y - ((lam m - lam 0) / lam m) • yp - u) +
                lam m • (p - y) + (lam m - lam 0) • (yp - pp) +
                ((lam (m + 1) - lam 0) / lam (m + 1)) • (y - ((lam m / lam 0) •
                  (y - ((lam m - lam 0) / lam m) • yp - u) + lam m • (p - y) +
                  (lam m - lam 0) • (yp - pp))) + scU hM A C x₀ γ lam hbeta κ (m + 1)) =
              (lam 0 * lam m / lam (m + 1) - (1 - (lam (m + 1) - lam 0) / lam (m + 1)) * lam m) •
                p + (1 - lam 0 * lam m / lam (m + 1) + (lam m - lam 0) / lam (m + 1) -
                (1 - (lam (m + 1) - lam 0) / lam (m + 1)) * (lam m / lam 0 - lam m) -
                (lam (m + 1) - lam 0) / lam (m + 1)) • y +
              (((lam m - lam 0) / lam (m + 1)) * (lam 0 - 1) -
                (1 - (lam (m + 1) - lam 0) / lam (m + 1)) *
                  (-(lam m / lam 0) * ((lam m - lam 0) / lam m) + (lam m - lam 0))) • yp +
              (-((lam m - lam 0) / lam (m + 1)) * lam 0 +
                (1 - (lam (m + 1) - lam 0) / lam (m + 1)) * (lam m - lam 0)) • pp +
              (-(lam m / lam (m + 1)) +
                (1 - (lam (m + 1) - lam 0) / lam (m + 1)) * (lam m / lam 0)) • u by module]
        refine linComb5_sc ?_ ?_ ?_ ?_ ?_ p y yp pp u <;>
          (field_simp [hlam0, hlam m, hlam (m + 1)]; ring)
      exact ⟨hy, ih.1, hp, hu, fun h4 ↦ by rw [scU_succ, h4, zero_div, mul_zero, zero_smul]⟩
  have h1 := hinv n
  exact ⟨h1.1, by rw [scNoXP_eq, scP_eq, h1.1], h1.2.2.2.1⟩

end EliminatingX

/-! ### Tunable Forward--Backward Splitting -/

section TunableFB

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {M : H →L[ℝ] H} {lMin lMax : ℝ}

/-- Three-tuple state `(y_n, y_{n-1}, p_{n-1})` for tunable forward--backward splitting,
initialized at `(x₀, x₀, x₀)`. -/
noncomputable def tunableFBState (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) : ℕ → H × H × H
  | 0 => (x₀, x₀, x₀)
  | n + 1 =>
      let s := tunableFBState hM A C x₀ γ lam hbeta n
      let pn := precondResolvent M A γ (s.1 - γ • metricInv hM (C s.1))
      let yn1 := s.1 + (lam 0 * lam n / lam (n + 1) +
        (lam (n + 1) - lam 0) / lam (n + 1) * ((4 - γ * hbeta - 2 * lam 0) / 2)) • (pn - s.1) +
        ((lam n - lam 0) / lam (n + 1)) • ((s.1 - s.2.1) + ((4 - γ * hbeta) / 2) • (s.2.1 - s.2.2))
      (yn1, s.1, pn)

/-- Extrapolated sequence $y_n$ of `tunableFBState`. -/
noncomputable def tunableFBY (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (n : ℕ) : H :=
  (tunableFBState hM A C x₀ γ lam hbeta n).1
/-- Shifted sequence $y_{n-1}$ of `tunableFBState` (with $y_{-1} = x_0$). -/
noncomputable def tunableFBYPrev (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (n : ℕ) : H :=
  (tunableFBState hM A C x₀ γ lam hbeta n).2.1
/-- Shifted resolvent sequence $p_{n-1}$ of `tunableFBState` (with $p_{-1} = x_0$). -/
noncomputable def tunableFBPPrev (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (n : ℕ) : H :=
  (tunableFBState hM A C x₀ γ lam hbeta n).2.2
/-- Resolvent iterate sequence $p_n$ of `tunableFBState`. -/
noncomputable def tunableFBP (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (n : ℕ) : H :=
  (tunableFBState hM A C x₀ γ lam hbeta (n + 1)).2.2

@[simp, grind =] theorem tunableFBY_zero (hM : IsMetricOperator M lMin lMax) (A : H → Set H)
    (C : H → H) (x₀ : H) (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) :
    tunableFBY hM A C x₀ γ lam hbeta 0 = x₀ := rfl
@[simp, grind =] theorem tunableFBYPrev_zero (hM : IsMetricOperator M lMin lMax) (A : H → Set H)
    (C : H → H) (x₀ : H) (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) :
    tunableFBYPrev hM A C x₀ γ lam hbeta 0 = x₀ := rfl
@[simp, grind =] theorem tunableFBPPrev_zero (hM : IsMetricOperator M lMin lMax) (A : H → Set H)
    (C : H → H) (x₀ : H) (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) :
    tunableFBPPrev hM A C x₀ γ lam hbeta 0 = x₀ := rfl
@[simp, grind =] theorem tunableFBYPrev_succ (hM : IsMetricOperator M lMin lMax) (A : H → Set H)
    (C : H → H) (x₀ : H) (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (n : ℕ) :
    tunableFBYPrev hM A C x₀ γ lam hbeta (n + 1) = tunableFBY hM A C x₀ γ lam hbeta n := rfl
@[simp, grind =] theorem tunableFBPPrev_succ (hM : IsMetricOperator M lMin lMax) (A : H → Set H)
    (C : H → H) (x₀ : H) (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (n : ℕ) :
    tunableFBPPrev hM A C x₀ γ lam hbeta (n + 1) = tunableFBP hM A C x₀ γ lam hbeta n := rfl

theorem tunableFBP_eq (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (n : ℕ) :
    tunableFBP hM A C x₀ γ lam hbeta n = precondResolvent M A γ
      (tunableFBY hM A C x₀ γ lam hbeta n -
        γ • metricInv hM (C (tunableFBY hM A C x₀ γ lam hbeta n))) := rfl

theorem tunableFBY_succ (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) (γ : ℝ) (lam : ℕ → ℝ) (hbeta : ℝ) (n : ℕ) :
    tunableFBY hM A C x₀ γ lam hbeta (n + 1) =
      tunableFBY hM A C x₀ γ lam hbeta n +
        (lam 0 * lam n / lam (n + 1) +
          (lam (n + 1) - lam 0) / lam (n + 1) * ((4 - γ * hbeta - 2 * lam 0) / 2)) •
            (tunableFBP hM A C x₀ γ lam hbeta n - tunableFBY hM A C x₀ γ lam hbeta n) +
        ((lam n - lam 0) / lam (n + 1)) •
          ((tunableFBY hM A C x₀ γ lam hbeta n - tunableFBYPrev hM A C x₀ γ lam hbeta n) +
            ((4 - γ * hbeta) / 2) •
              (tunableFBYPrev hM A C x₀ γ lam hbeta n - tunableFBPPrev hM A C x₀ γ lam hbeta n)) :=
  rfl

/-- Reduction of tunable forward--backward splitting to the parallel-safeguarding algorithm
with $\kappa_n = (\lambda_{n+1} - \lambda_0) / \lambda_{n+1}$. -/
theorem tunableFB_eq_sc (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) {γ : ℝ} {lam mu : ℕ → ℝ} (hbeta : ℝ) {κ : ℕ → ℝ} (hγ : γ ≠ 0)
    (hlam : ∀ n : ℕ, 0 < lam n) (hmu : ∀ n : ℕ, mu n = lam n ^ 2 / lam 0 - lam n)
    (hden1 : 2 - lam 0 * γ * hbeta ≠ 0) (hden2 : 4 - γ * hbeta - 2 * lam 0 ≠ 0)
    (hκ : ∀ n : ℕ, κ n = (lam (n + 1) - lam 0) / lam (n + 1)) (n : ℕ) :
    let u := scU hM A C x₀ γ lam hbeta κ
    let v := scV γ lam mu hbeta u
    scU hM A C x₀ γ lam hbeta κ n =
        ((lam n - lam 0) / lam n * ((4 - γ * hbeta - 2 * lam 0) / 2)) •
          (scPPrev hM A C x₀ γ lam hbeta κ n - scYPrev hM A C x₀ γ lam hbeta κ n) ∧
      tunableFBY hM A C x₀ γ lam hbeta n = scY hM A C x₀ γ lam hbeta κ n ∧
      tunableFBP hM A C x₀ γ lam hbeta n = scP hM A C x₀ γ lam hbeta κ n ∧
      algEllVec hM A C x₀ (fun _ ↦ γ) lam mu hbeta u v n =
        tunableFBP hM A C x₀ γ lam hbeta n - tunableFBY hM A C x₀ γ lam hbeta n := by
  intro u v
  have hlam0 : lam 0 ≠ 0 := (hlam 0).ne'
  have hlam_ne : ∀ k : ℕ, lam k ≠ 0 := fun k ↦ (hlam k).ne'
  have heq_noX := prop_algs_equal_with_without_xn hM A C x₀ γ hbeta κ hlam0 hlam_ne
  have hprev_eq : ∀ m : ℕ,
      scNoXYPrev hM A C x₀ γ lam hbeta κ m = scYPrev hM A C x₀ γ lam hbeta κ m ∧
      scNoXPPrev hM A C x₀ γ lam hbeta κ m = scPPrev hM A C x₀ γ lam hbeta κ m := fun m ↦ by
    cases m with
    | zero => exact ⟨rfl, rfl⟩
    | succ j => exact ⟨(heq_noX j).1, (heq_noX j).2.1⟩
  have hinv : ∀ k : ℕ,
      scU hM A C x₀ γ lam hbeta κ k =
          ((lam k - lam 0) / lam k * ((4 - γ * hbeta - 2 * lam 0) / 2)) •
            (scPPrev hM A C x₀ γ lam hbeta κ k - scYPrev hM A C x₀ γ lam hbeta κ k) ∧
        tunableFBY hM A C x₀ γ lam hbeta k = scY hM A C x₀ γ lam hbeta κ k ∧
        tunableFBYPrev hM A C x₀ γ lam hbeta k = scYPrev hM A C x₀ γ lam hbeta κ k ∧
        tunableFBPPrev hM A C x₀ γ lam hbeta k = scPPrev hM A C x₀ γ lam hbeta κ k := fun k ↦ by
    induction k with
    | zero => exact ⟨by simp, (scY_zero ..).symm, rfl, rfl⟩
    | succ m ih =>
      have hp : tunableFBP hM A C x₀ γ lam hbeta m = scP hM A C x₀ γ lam hbeta κ m := by
        rw [tunableFBP_eq, scP_eq, ih.2.1]
      have hu : scU hM A C x₀ γ lam hbeta κ (m + 1) =
          ((lam (m + 1) - lam 0) / lam (m + 1) * ((4 - γ * hbeta - 2 * lam 0) / 2)) •
            (scP hM A C x₀ γ lam hbeta κ m - scY hM A C x₀ γ lam hbeta κ m) := by
        rw [← (heq_noX (m + 1)).2.2, scNoXU_succ, (heq_noX m).1, (heq_noX m).2.1,
          (heq_noX m).2.2, hκ m, (hprev_eq m).1, (hprev_eq m).2, ih.1]
        rw [show ((4 - γ * hbeta - 2 * lam 0) / 2) • (scP hM A C x₀ γ lam hbeta κ m -
              scY hM A C x₀ γ lam hbeta κ m - ((lam m - lam 0) / lam m) •
              (scPPrev hM A C x₀ γ lam hbeta κ m - scYPrev hM A C x₀ γ lam hbeta κ m)) +
              (((lam m - lam 0) / lam m * ((4 - γ * hbeta - 2 * lam 0) / 2))) •
              (scPPrev hM A C x₀ γ lam hbeta κ m - scYPrev hM A C x₀ γ lam hbeta κ m) =
            ((4 - γ * hbeta - 2 * lam 0) / 2) •
              (scP hM A C x₀ γ lam hbeta κ m - scY hM A C x₀ γ lam hbeta κ m) by module,
          smul_smul]
      have hy : tunableFBY hM A C x₀ γ lam hbeta (m + 1) =
          scY hM A C x₀ γ lam hbeta κ (m + 1) := by
        rw [← (heq_noX (m + 1)).1, scNoXY_succ, (heq_noX m).1, (heq_noX m).2.1,
          (heq_noX m).2.2, (heq_noX (m + 1)).2.2, hu, ih.1, (hprev_eq m).1, (hprev_eq m).2,
          tunableFBY_succ, ih.2.1, ih.2.2.1, ih.2.2.2, hp, ← sub_eq_zero]
        set p := scP hM A C x₀ γ lam hbeta κ m; set y := scY hM A C x₀ γ lam hbeta κ m
        set yp := scYPrev hM A C x₀ γ lam hbeta κ m; set pp := scPPrev hM A C x₀ γ lam hbeta κ m
        rw [show (y + (lam 0 * lam m / lam (m + 1) +
              (lam (m + 1) - lam 0) / lam (m + 1) * ((4 - γ * hbeta - 2 * lam 0) / 2)) • (p - y) +
              ((lam m - lam 0) / lam (m + 1)) • ((y - yp) + ((4 - γ * hbeta) / 2) • (yp - pp))) -
            (y + (lam 0 * lam m / lam (m + 1)) • (p - y) +
              ((lam (m + 1) - lam 0) / lam (m + 1) * ((4 - γ * hbeta - 2 * lam 0) / 2)) •
                (p - y) -
              (lam m / lam (m + 1)) •
                (((lam m - lam 0) / lam m * ((4 - γ * hbeta - 2 * lam 0) / 2)) • (pp - yp)) +
              ((lam m - lam 0) / lam (m + 1)) • ((y - yp) + lam 0 • (yp - pp))) =
            (0 : ℝ) • p + (0 : ℝ) • y + ((lam m - lam 0) / lam (m + 1) * ((4 - γ * hbeta) / 2 -
              lam 0) - (lam m / lam (m + 1)) * ((lam m - lam 0) / lam m *
              ((4 - γ * hbeta - 2 * lam 0) / 2))) • (yp - pp) + (0 : ℝ) • yp + (0 : ℝ) • pp by
          module]
        refine linComb5_sc rfl rfl ?_ rfl rfl p y (yp - pp) yp pp
        field_simp [hlam_ne m, hlam_ne (m + 1)]; ring
      exact ⟨hu, hy, ih.2.1, hp⟩
  have hn := hinv n
  have hp : tunableFBP hM A C x₀ γ lam hbeta n = scP hM A C x₀ γ lam hbeta κ n := by
    rw [tunableFBP_eq, scP_eq, hn.2.1]
  refine ⟨hn.1, hn.2.1, hp, ?_⟩
  rw [sc_algEllVec_eq_raw hM A C x₀ hbeta κ hγ hlam0 hlam_ne hmu hden1 hden2 n]
  have h1 : 1 - (lam n - lam 0) / lam n = lam 0 / lam n := by
    rw [one_sub_div (hlam_ne n), sub_sub_cancel]
  have hx_sc : (lam 0 / lam n) • scX hM A C x₀ γ lam hbeta κ n =
      scY hM A C x₀ γ lam hbeta κ n -
        ((lam n - lam 0) / lam n) • scYPrev hM A C x₀ γ lam hbeta κ n - u n := by
    rw [scY_eq, ← h1]; module
  have hsub_u : u n - ((2 - γ * hbeta - 2 * lam 0) / (4 - γ * hbeta - 2 * lam 0)) • u n =
      ((lam n - lam 0) / lam n) •
        (scPPrev hM A C x₀ γ lam hbeta κ n - scYPrev hM A C x₀ γ lam hbeta κ n) := by
    dsimp only [u]
    rw [hn.1, smul_smul, ← sub_smul, ← one_sub_mul, one_sub_div hden2,
      show 4 - γ * hbeta - 2 * lam 0 - (2 - γ * hbeta - 2 * lam 0) = 2 by ring]
    congr 1
    field_simp [hden2, hlam_ne n]
  calc
    scP hM A C x₀ γ lam hbeta κ n - scX hM A C x₀ γ lam hbeta κ n +
        ((lam n - lam 0) / lam n) •
          (scX hM A C x₀ γ lam hbeta κ n - scPPrev hM A C x₀ γ lam hbeta κ n) -
        ((2 - γ * hbeta - 2 * lam 0) / (4 - γ * hbeta - 2 * lam 0)) • u n
      = scP hM A C x₀ γ lam hbeta κ n - (lam 0 / lam n) • scX hM A C x₀ γ lam hbeta κ n -
          ((lam n - lam 0) / lam n) • scPPrev hM A C x₀ γ lam hbeta κ n -
          ((2 - γ * hbeta - 2 * lam 0) / (4 - γ * hbeta - 2 * lam 0)) • u n := by
          rw [← h1]; module
    _ = scP hM A C x₀ γ lam hbeta κ n - scY hM A C x₀ γ lam hbeta κ n +
          ((lam n - lam 0) / lam n) •
            (scYPrev hM A C x₀ γ lam hbeta κ n - scPPrev hM A C x₀ γ lam hbeta κ n) +
          (u n - ((2 - γ * hbeta - 2 * lam 0) / (4 - γ * hbeta - 2 * lam 0)) • u n) := by
          rw [hx_sc]; module
    _ = tunableFBP hM A C x₀ γ lam hbeta n - tunableFBY hM A C x₀ γ lam hbeta n := by
          rw [hsub_u, hp, hn.2.1]; module

private lemma tunableFB_scParams {S : Set ℝ} {f : ℝ → ℝ} {β hbeta ε lam₀ γ : ℝ}
    (hε : 0 < ε) (hlam₀ : 0 < lam₀) (hβ : 0 ≤ β) (hf : LambdaSeqAssum S f)
    (hγhb : ε ≤ γ * hbeta ∧ γ * hbeta ≤ 4 - 2 * lam₀ - ε) (hβhb : β ≤ hbeta) :
    let κ : ℕ → ℝ := fun n ↦ (f ((n : ℝ) + 1) - 1) / f ((n : ℝ) + 1)
    SpecialCaseParamsAssum S f β hbeta ε 0 lam₀ γ κ ∧
      (∀ n : ℕ, (f ((n : ℝ) + 1) / f n) ^ 2 * κ n ^ 2 ≤ 1) := by
  intro κ
  have hκ_bd : ∀ n : ℕ, 0 ≤ κ n ^ 2 ∧ κ n ^ 2 ≤ 1 - 0 := fun n ↦ by
    have h1 : 1 ≤ f ((n : ℝ) + 1) := hf.one_le _ (by positivity)
    have hp : 0 < f ((n : ℝ) + 1) := hf.pos _ (by positivity)
    have h01 : 0 ≤ κ n ∧ κ n ≤ 1 :=
      ⟨div_nonneg (by linarith) hp.le, (div_le_one hp).mpr (by linarith)⟩
    exact ⟨sq_nonneg _, by nlinarith⟩
  refine ⟨⟨hε, le_rfl, hlam₀, hβ, hf, hκ_bd, hγhb, hβhb⟩, fun n ↦ ?_⟩
  have hp : f ((n : ℝ) + 1) ≠ 0 := (hf.pos _ (by positivity)).ne'
  rw [show (f ((n : ℝ) + 1) / f n) ^ 2 * κ n ^ 2 = ((f ((n : ℝ) + 1) - 1) / f n) ^ 2 by
    dsimp only [κ]; field_simp [hp]]
  exact hf.step_ratio_sq_le_one n

private lemma tunableFB_eq_sc_spec (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (x₀ : H) {S : Set ℝ} {f : ℝ → ℝ} {β hbeta ε lam₀ γ : ℝ}
    (hε : 0 < ε) (hlam₀ : 0 < lam₀) (hβ : 0 ≤ β) (hf : LambdaSeqAssum S f)
    (hγhb : ε ≤ γ * hbeta ∧ γ * hbeta ≤ 4 - 2 * lam₀ - ε) (hβhb : β ≤ hbeta) (n : ℕ) :
    let κ : ℕ → ℝ := fun k ↦ (f ((k : ℝ) + 1) - 1) / f ((k : ℝ) + 1)
    let lam : ℕ → ℝ := fun k ↦ f k * lam₀
    let mu : ℕ → ℝ := fun k ↦ lam k ^ 2 / lam 0 - lam k
    let u := scU hM A C x₀ γ lam hbeta κ
    let v := scV γ lam mu hbeta u
    scU hM A C x₀ γ lam hbeta κ n =
        ((lam n - lam 0) / lam n * ((4 - γ * hbeta - 2 * lam 0) / 2)) •
          (scPPrev hM A C x₀ γ lam hbeta κ n - scYPrev hM A C x₀ γ lam hbeta κ n) ∧
      tunableFBY hM A C x₀ γ lam hbeta n = scY hM A C x₀ γ lam hbeta κ n ∧
      tunableFBP hM A C x₀ γ lam hbeta n = scP hM A C x₀ γ lam hbeta κ n ∧
      algEllVec hM A C x₀ (fun _ ↦ γ) lam mu hbeta u v n =
        tunableFBP hM A C x₀ γ lam hbeta n - tunableFBY hM A C x₀ γ lam hbeta n := by
  obtain ⟨hsc, _⟩ := tunableFB_scParams hε hlam₀ hβ hf hγhb hβhb
  have hlam0_eq : f ((0 : ℕ) : ℝ) * lam₀ = lam₀ := by simp [hf.map_zero]
  refine tunableFB_eq_sc hM A C x₀ hbeta hsc.gamma_pos.ne'
    (fun k ↦ mul_pos (hf.pos k (Nat.cast_nonneg k)) hlam₀) (fun _ ↦ rfl)
    (by rw [hlam0_eq]; exact hsc.htheta_coeff_pos.ne')
    (by rw [hlam0_eq]; exact hsc.theta_coeff_pos.ne') (fun k ↦ ?_) n
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_zero, hf.map_zero, one_mul]
  field_simp [hlam₀.ne']

/-- Quantitative residual norm bound for tunable forward--backward splitting. -/
theorem tunableFB_residual_bound (hM : IsMetricOperator M lMin lMax) {A : H → Set H}
    (hA : IsMaximalMonotone A) {C : H → H} {β : ℝ} (hC : IsDualMetricCocoercive hM β C) (x₀ : H)
    {S : Set ℝ} {f : ℝ → ℝ} {hbeta ε lam₀ γ : ℝ} (hε : 0 < ε) (hlam₀ : 0 < lam₀) (hβ : 0 ≤ β)
    (hf : LambdaSeqAssum S f) (hγhb : ε ≤ γ * hbeta ∧ γ * hbeta ≤ 4 - 2 * lam₀ - ε)
    (hβhb : β ≤ hbeta) {xs : H} (hxs : xs ∈ zeroSet (opAdd A (ofFun C))) (n : ℕ) :
    metricNorm M ((1 / γ) • (tunableFBP hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta n -
        tunableFBY hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta n)) ^ 2 ≤
      2 * metricNorm M (tunableFBY hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta 0 - xs) ^ 2 /
        (γ ^ 2 * (4 - γ * hbeta - 2 * lam₀) * lam₀ * f n ^ 2) := by
  obtain ⟨hsc, hbound⟩ := tunableFB_scParams hε hlam₀ hβ hf hγhb hβhb
  let lam : ℕ → ℝ := fun k ↦ f k * lam₀
  let κ : ℕ → ℝ := fun k ↦ (f ((k : ℝ) + 1) - 1) / f ((k : ℝ) + 1)
  have htu := tunableFB_eq_sc_spec hM A C x₀ hε hlam₀ hβ hf hγhb hβhb n
  have hpar := parametersAssum_of_specialCase hsc le_rfl (by simpa only [sub_zero] using hbound)
  have hsc_bd := sc_residual_bound hM hA hC x₀ hsc hbound hxs n
  have hlam0' : f ((0 : ℕ) : ℝ) * lam₀ = lam₀ := by simp [hf.map_zero]
  have heq_vec : scP hM A C x₀ γ lam hbeta κ n - scX hM A C x₀ γ lam hbeta κ n +
      ((f n - 1) / f n) • (scX hM A C x₀ γ lam hbeta κ n - scPPrev hM A C x₀ γ lam hbeta κ n) -
      ((2 - γ * hbeta - 2 * lam₀) / (4 - γ * hbeta - 2 * lam₀)) •
        scU hM A C x₀ γ lam hbeta κ n =
      tunableFBP hM A C x₀ γ lam hbeta n - tunableFBY hM A C x₀ γ lam hbeta n := by
    have hfn_pos : 0 < f n := hf.pos n (Nat.cast_nonneg n)
    have h1 := sc_algEllVec_eq hM A C x₀ hpar κ n
    rw [hlam0', show (f n * lam₀ - lam₀) / (f n * lam₀) = (f n - 1) / f n by
      field_simp [hlam₀.ne', hfn_pos.ne']] at h1
    exact h1.symm.trans (by simpa only [hlam0'] using htu.2.2.2)
  rw [heq_vec, scY_zero] at hsc_bd; rw [tunableFBY_zero, metricNorm_smul, mul_pow, sq_abs]
  exact (mul_le_mul_of_nonneg_left hsc_bd (sq_nonneg (1 / γ))).trans_eq
    (by field_simp [hsc.gamma_pos.ne'])

/-- Tunable forward--backward convergence part (i): when `f n → ∞`, the squared $M$-norm of
`(1 / γ) • (p_n - y_n)` obeys the $O(1 / f(n)^2)$ bound and converges to `0`. -/
theorem prop_convergence_tunable_FB_i (hM : IsMetricOperator M lMin lMax) {A : H → Set H}
    (hA : IsMaximalMonotone A) {C : H → H} {β : ℝ} (hC : IsDualMetricCocoercive hM β C) (x₀ : H)
    {S : Set ℝ} {f : ℝ → ℝ} {hbeta ε lam₀ γ : ℝ} (hε : 0 < ε) (hlam₀ : 0 < lam₀) (hβ : 0 ≤ β)
    (hf : LambdaSeqAssum S f) (hγhb : ε ≤ γ * hbeta ∧ γ * hbeta ≤ 4 - 2 * lam₀ - ε)
    (hβhb : β ≤ hbeta) {xs : H} (hxs : xs ∈ zeroSet (opAdd A (ofFun C)))
    (h_top : Tendsto (fun n : ℕ ↦ f n) atTop atTop) :
    (∀ n : ℕ, metricNorm M ((1 / γ) • (tunableFBP hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta n -
          tunableFBY hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta n)) ^ 2 ≤
        2 * metricNorm M (tunableFBY hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta 0 - xs) ^ 2 /
          (γ ^ 2 * (4 - γ * hbeta - 2 * lam₀) * lam₀ * f n ^ 2)) ∧
      Tendsto (fun n : ℕ ↦ metricNorm M ((1 / γ) •
        (tunableFBP hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta n -
          tunableFBY hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta n)) ^ 2) atTop (𝓝 0) := by
  refine ⟨fun n ↦ tunableFB_residual_bound hM hA hC x₀ hε hlam₀ hβ hf hγhb hβhb hxs n, ?_⟩
  let K : ℝ := 2 * metricNorm M (tunableFBY hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta 0 - xs) ^ 2 /
    (γ ^ 2 * (4 - γ * hbeta - 2 * lam₀) * lam₀)
  have hpow : Tendsto (fun n : ℕ ↦ f n ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp h_top
  refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
    (tendsto_const_nhds.div_atTop hpow : Tendsto (fun n : ℕ ↦ K / f n ^ 2) atTop (𝓝 0))
  refine (tunableFB_residual_bound hM hA hC x₀ hε hlam₀ hβ hf hγhb hβhb hxs n).trans_eq ?_
  dsimp only [K]; rw [div_div]

/-- Tunable forward--backward convergence part (ii): when `β < hbeta` and `deriv f 0 < 1`, both
`‖p_n - y_n‖_M^2` and `‖p_n - y_n‖^2` are summable. -/
theorem prop_convergence_tunable_FB_ii (hM : IsMetricOperator M lMin lMax) {A : H → Set H}
    (hA : IsMaximalMonotone A) {C : H → H} {β : ℝ} (hC : IsDualMetricCocoercive hM β C) (x₀ : H)
    {S : Set ℝ} {f : ℝ → ℝ} {hbeta ε lam₀ γ : ℝ} (hε : 0 < ε) (hlam₀ : 0 < lam₀) (hβ : 0 ≤ β)
    (hf : LambdaSeqAssum S f) (hγhb : ε ≤ γ * hbeta ∧ γ * hbeta ≤ 4 - 2 * lam₀ - ε)
    (hZero : (zeroSet (opAdd A (ofFun C))).Nonempty) (hβ_lt : β < hbeta) (hf' : deriv f 0 < 1) :
    Summable (fun n : ℕ ↦ metricNorm M (tunableFBP hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta n -
        tunableFBY hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta n) ^ 2) ∧
      Summable (fun n : ℕ ↦ ‖tunableFBP hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta n -
        tunableFBY hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta n‖ ^ 2) := by
  obtain ⟨hsc, hbound⟩ := tunableFB_scParams hε hlam₀ hβ hf hγhb hβ_lt.le
  have hsc_ii := prop_convergence_sc_ii hM hA hC x₀ hsc hbound hZero hβ_lt hf'
  have heq : ∀ n : ℕ, tunableFBP hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta n -
        tunableFBY hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta n =
      scP hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta
          (fun k ↦ (f ((k : ℝ) + 1) - 1) / f ((k : ℝ) + 1)) n -
        scY hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta
          (fun k ↦ (f ((k : ℝ) + 1) - 1) / f ((k : ℝ) + 1)) n := fun n ↦ by
    have htu := tunableFB_eq_sc_spec hM A C x₀ hε hlam₀ hβ hf hγhb hβ_lt.le n
    rw [htu.2.1, htu.2.2.1]
  exact ⟨hsc_ii.1.congr fun n ↦ by rw [heq n], hsc_ii.2.congr fun n ↦ by rw [heq n]⟩

/-- Tunable forward--backward convergence part (iii): when `f n = 1` for all `n`, the iteration
reduces to relaxed forward--backward splitting and `tunableFBP` converges weakly to a zero of
$A + C$. -/
theorem prop_convergence_tunable_FB_iii (hM : IsMetricOperator M lMin lMax) {A : H → Set H}
    (hA : IsMaximalMonotone A) {C : H → H} {β : ℝ} (hC : IsDualMetricCocoercive hM β C) (x₀ : H)
    {S : Set ℝ} {f : ℝ → ℝ} {hbeta ε lam₀ γ : ℝ} (hε : 0 < ε) (hlam₀ : 0 < lam₀) (hβ : 0 ≤ β)
    (hf : LambdaSeqAssum S f) (hγhb : ε ≤ γ * hbeta ∧ γ * hbeta ≤ 4 - 2 * lam₀ - ε)
    (hβhb : β ≤ hbeta) (hZero : (zeroSet (opAdd A (ofFun C))).Nonempty)
    (hconst : ∀ n : ℕ, f n = 1) :
    (∀ n : ℕ, tunableFBY hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta (n + 1) =
        tunableFBY hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta n +
          lam₀ • (tunableFBP hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta n -
            tunableFBY hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta n)) ∧
      ∃ xBar ∈ zeroSet (opAdd A (ofFun C)), Tendsto (fun n : ℕ ↦
        toWeakSpace ℝ H (tunableFBP hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta n)) atTop
        (𝓝 (toWeakSpace ℝ H xBar)) := by
  refine ⟨fun n ↦ ?_, ?_⟩
  · rw [tunableFBY_succ]
    simp only [hconst, one_mul, sub_self, zero_div, zero_mul, add_zero, zero_smul,
      mul_div_cancel_right₀ _ hlam₀.ne']
  · obtain ⟨hsc, _⟩ := tunableFB_scParams hε hlam₀ hβ hf hγhb hβhb
    have hf' : deriv f 0 = 0 := hf.deriv_zero_eq_zero_of_const_nat hconst
    have hf1_succ : ∀ k : ℕ, f ((k : ℝ) + 1) = 1 :=
      fun k ↦ hf.eq_one_of_deriv_zero_eq_zero hf' ((k : ℝ) + 1) (by positivity)
    have hκ0 : ∀ k : ℕ, ((f ((k : ℝ) + 1) - 1) / f ((k : ℝ) + 1)) ^ 2 ≤ 0 := fun k ↦ by
      rw [hf1_succ k, sub_self, zero_div, zero_pow two_ne_zero]
    obtain ⟨xBar, hxBar, hweak⟩ :=
      prop_convergence_sc_iii hM hA hC x₀ hsc hZero ⟨0, zero_lt_one, hκ0⟩ hf'
    refine ⟨xBar, hxBar, hweak.congr fun n ↦ ?_⟩
    rw [(tunableFB_eq_sc_spec hM A C x₀ hε hlam₀ hβ hf hγhb hβhb n).2.2.1]

/-- Tunable forward--backward convergence part (iii) from `deriv f 0 = 0`. -/
theorem prop_convergence_tunable_FB_iii_of_deriv_zero (hM : IsMetricOperator M lMin lMax)
    {A : H → Set H} (hA : IsMaximalMonotone A) {C : H → H} {β : ℝ}
    (hC : IsDualMetricCocoercive hM β C) (x₀ : H) {S : Set ℝ} {f : ℝ → ℝ} {hbeta ε lam₀ γ : ℝ}
    (hε : 0 < ε) (hlam₀ : 0 < lam₀) (hβ : 0 ≤ β) (hf : LambdaSeqAssum S f)
    (hγhb : ε ≤ γ * hbeta ∧ γ * hbeta ≤ 4 - 2 * lam₀ - ε) (hβhb : β ≤ hbeta)
    (hZero : (zeroSet (opAdd A (ofFun C))).Nonempty) (hf' : deriv f 0 = 0) :
    (∀ n : ℕ, tunableFBY hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta (n + 1) =
        tunableFBY hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta n +
          lam₀ • (tunableFBP hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta n -
            tunableFBY hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta n)) ∧
      ∃ xBar ∈ zeroSet (opAdd A (ofFun C)), Tendsto (fun n : ℕ ↦
        toWeakSpace ℝ H (tunableFBP hM A C x₀ γ (fun k ↦ f k * lam₀) hbeta n)) atTop
        (𝓝 (toWeakSpace ℝ H xBar)) :=
  prop_convergence_tunable_FB_iii hM hA hC x₀ hε hlam₀ hβ hf hγhb hβhb hZero
    (fun k ↦ hf.eq_one_of_deriv_zero_eq_zero hf' k (Nat.cast_nonneg k))

end TunableFB

end Papers.arxiv_2208_05498
