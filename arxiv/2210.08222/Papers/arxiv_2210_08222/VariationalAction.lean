/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vaclav Zatloukal and Simon Vedl, "The role of shape operator in gauge theories",
arXiv:2210.08222, https://arxiv.org/abs/2210.08222, DOI: 10.1142/S0219887824502712.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2210_08222.FrameVariational
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.Algebra.Support

/-!
# Yang-Mills Action Integral, Parametric Differentiation, and Stationary Action

This module formalizes the action-integral variational calculus of Section 3.2 (*Rotating blade
dynamics*, Eqs. (19)–(23)) of Zatloukal and Vedl (`arXiv:2210.08222`), under standard Lean axioms.
Pointwise definitions and variations live in `Dynamics.lean` and `FrameVariational.lean`.

* **Yang-Mills action and action-difference functionals (Eq. (20))**:
  $$\mathcal{S}_{YM}[A] = \int_{\mathbb{R}^d} \mathcal{L}_{YM}[A](x)\,d^d x, \qquad
    \Delta \mathcal{S}_{YM}[A', A]
      = \int_{\mathbb{R}^d} \bigl(\mathcal{L}_{YM}[A'](x) - \mathcal{L}_{YM}[A](x)\bigr)\,d^d x,$$
  allowing unconstrained compactly supported variations around non-integrable background potentials
  (such as plane waves) while recovering $\mathcal{S}_{YM}[A'] - \mathcal{S}_{YM}[A]$ whenever
  the background Lagrangian is integrable.
* **Joint smoothness and dominated differentiation under the integral**:
  Joint $C^k$ smoothness of $(\varepsilon, x) \mapsto F_{\mu\nu}(\varepsilon, x)$ and
  $(\varepsilon, x) \mapsto \mathcal{L}_{YM}(\varepsilon, x)$ under both linear variations
  $A + \varepsilon\,\delta A$ and constraint-preserving exponential frame variations
  $V(\varepsilon) = e^{i\varepsilon B} V$, together with uniform compact-support derivative bounds
  for `hasDerivAt_integral_of_dominated_loc_of_deriv_le`.
* **Stationary action Euler-Lagrange theorems (Eqs. (19)–(23))**:
  - For a non-degenerate diagonal metric ($\eta_\nu \neq 0$) and $C^2$ Hermitian potential $A$,
    $\mathcal{S}_{YM}[A]$ is stationary under smooth compactly supported Hermitian variations
    $\delta A$ if and only if $D^\mu F_{\mu\nu} = 0$ everywhere (Eq. (19)).
  - Under exponential frame variations $V(\varepsilon) = e^{i\varepsilon B} V$ of a $C^4$
    isometric frame $V^\dagger V = I_n$,
    $$\left.\frac{d}{d\varepsilon}\right|_{\varepsilon=0} \Delta\mathcal{S}_{YM}[V(\varepsilon), V]
      = -\int_{\mathbb{R}^d} \mathrm{Tr}\!\left(\partial^\nu\bigl(V(D^\mu F_{\mu\nu})
        V^\dagger\bigr)\,B\right) d^d x,$$
    so $\mathcal{S}_{YM}[V]$ is stationary if and only if
    $\partial^\nu(V(D^\mu F_{\mu\nu})V^\dagger) = 0$ everywhere (Eq. (22)), which is implied by
    $D^\mu F_{\mu\nu} = 0$ and reduces for $n = 1$ (electromagnetism) to
    $(\partial^\mu F_{\mu\nu})\,\partial^\nu R = 0$ (Eq. (23)).

## Main declarations

* `Papers.arxiv_2210_08222.Dynamics.ymAction`,
  `Papers.arxiv_2210_08222.Dynamics.ymActionDiff`,
  `Papers.arxiv_2210_08222.Dynamics.ymActionDiff_eq_sub`: Eq. (20) action functionals.
* `Papers.arxiv_2210_08222.Dynamics.contDiffAt_uncurry_fieldStrength_frameVariation`,
  `Papers.arxiv_2210_08222.Dynamics.contDiffAt_uncurry_ymLagrangian_frameVariation`,
  `Papers.arxiv_2210_08222.Dynamics.contDiffAt_uncurry_ymLagrangian_linear`: joint smoothness for
  parametric differentiation under the integral.
* `Papers.arxiv_2210_08222.Dynamics.hasDerivAt_ymActionDiff_linear`,
  `Papers.arxiv_2210_08222.Dynamics.ymActionDiff_stationary_iff_yangMills`,
  `Papers.arxiv_2210_08222.Dynamics.ym_action_stationary_iff_yangMills`: Eqs. (19)–(20)
  stationary action characterization for $A$.
* `Papers.arxiv_2210_08222.Dynamics.hasDerivAt_ymActionDiff_frameVariation`,
  `Papers.arxiv_2210_08222.Dynamics.frame_ymActionDiff_stationary_iff`,
  `Papers.arxiv_2210_08222.Dynamics.frame_ym_action_stationary_iff`,
  `Papers.arxiv_2210_08222.Dynamics.frame_ymActionDiff_stationary_of_yangMills`,
  `Papers.arxiv_2210_08222.Dynamics.frame_ymActionDiff_stationary_fin1_iff`,
  `Papers.arxiv_2210_08222.Dynamics.frame_ym_action_stationary_fin1_iff`: Eqs. (21)–(23)
  frame-variational Euler-Lagrange theorems and Maxwell specialization.

## Source correspondence

* `ShapeOp.tex` (Section 3.2, Eqs. `\label{YMeq}`, (21)–(22)).

## Formalization Notes

None.
-/

public section

open Matrix Complex MeasureTheory
open scoped Matrix ContDiff Matrix.Norms.Elementwise

namespace Papers.arxiv_2210_08222.Dynamics

open Papers.arxiv_2210_08222.YangMills

variable {d n N : ℕ}

/-! ### Yang-Mills action and action-difference functionals (Eq. 20) -/

section ActionFunctionals

/-- Yang-Mills action functional `𝒮_{YM}[A] = ∫ ℒ_{YM}[A](x) d^d x` (Eq. 20). -/
noncomputable def ymAction (η : Fin d → ℝ)
    (A : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∫ x, ymLagrangian η A x

/-- Regularized Yang-Mills action difference `∫ (ℒ_{YM}[A'] - ℒ_{YM}[A]) d^d x`, well-defined
for compactly supported perturbations of arbitrary (possibly non-integrable) backgrounds. -/
noncomputable def ymActionDiff (η : Fin d → ℝ)
    (A' A : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∫ x, (ymLagrangian η A' x - ymLagrangian η A x)

theorem ymAction_def (η : Fin d → ℝ)
    (A : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ) :
    ymAction η A = ∫ x, ymLagrangian η A x := by
  rfl

theorem ymActionDiff_def (η : Fin d → ℝ)
    (A' A : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ) :
    ymActionDiff η A' A = ∫ x, (ymLagrangian η A' x - ymLagrangian η A x) := by
  rfl

/-- When both Lagrangian densities are integrable, `ymActionDiff η A' A` equals
`ymAction η A' - ymAction η A`. -/
theorem ymActionDiff_eq_sub (η : Fin d → ℝ)
    {A' A : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    (hA' : Integrable (ymLagrangian η A')) (hA : Integrable (ymLagrangian η A)) :
    ymActionDiff η A' A = ymAction η A' - ymAction η A := by
  rw [ymActionDiff_def, ymAction_def, ymAction_def, integral_sub hA' hA]

end ActionFunctionals

/-! ### Joint smoothness for parametric differentiation under the integral -/

section JointSmoothness

private theorem contDiffAt_matrix_mul' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l m p : Type*} [Fintype l] [Fintype m] [Fintype p] {k : ℕ∞ω}
    {A : E → Matrix l m ℂ} {B : E → Matrix m p ℂ} {x : E}
    (hA : ContDiffAt ℝ k A x) (hB : ContDiffAt ℝ k B x) :
    ContDiffAt ℝ k (fun y ↦ A y * B y) x := by
  refine contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ ?_
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun r _ ↦
    ((contDiffAt_pi.mp ((contDiffAt_pi.mp hA) i)) r).mul
      ((contDiffAt_pi.mp ((contDiffAt_pi.mp hB) r)) j)

private theorem contDiffAt_matrix_trace' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : Type*} [Fintype m] {k : ℕ∞ω} {A : E → Matrix m m ℂ} {x : E}
    (hA : ContDiffAt ℝ k A x) :
    ContDiffAt ℝ k (fun y ↦ (A y).trace) x := by
  simp only [Matrix.trace, Matrix.diag]
  exact ContDiffAt.sum fun i _ ↦ (contDiffAt_pi.mp ((contDiffAt_pi.mp hA) i)) i

private theorem contDiffAt_uncurry_partialDeriv {m p : Type*} [Fintype m] [Fintype p]
    {k : ℕ∞ω} (Φ : ℝ → (Fin d → ℝ) → Matrix m p ℂ) {ε₀ : ℝ} {x : Fin d → ℝ}
    (hΦ : ContDiffAt ℝ (k + 1) (fun q : ℝ × (Fin d → ℝ) ↦ Φ q.1 q.2) (ε₀, x)) (μ : Fin d) :
    ContDiffAt ℝ k (fun q : ℝ × (Fin d → ℝ) ↦ partialDeriv μ (Φ q.1) q.2) (ε₀, x) := by
  have hΦ_entries : ∀ i j, ContDiffAt ℝ (k + 1)
      (fun q : ℝ × (Fin d → ℝ) ↦ Φ q.1 q.2 i j) (ε₀, x) := fun i j ↦
    (contDiffAt_pi.mp ((contDiffAt_pi.mp hΦ) i)) j
  have hΦ_diff_ev : ∀ᶠ q in nhds (ε₀, x),
      ∀ a b, DifferentiableAt ℝ (fun r : ℝ × (Fin d → ℝ) ↦ Φ r.1 r.2 a b) q := by
    rw [Filter.eventually_all]
    intro a
    rw [Filter.eventually_all]
    intro b
    exact ((hΦ_entries a b).of_le
      (le_add_of_nonneg_left bot_le : (1 : ℕ∞ω) ≤ k + 1)).eventually (by simp) |>.mono
      fun q hq ↦ hq.differentiableAt (by simp)
  refine contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ ?_
  let uij : ℝ × (Fin d → ℝ) → ℂ := fun q ↦ Φ q.1 q.2 i j
  have hu_ev : (fun q : ℝ × (Fin d → ℝ) ↦ partialDeriv μ (Φ q.1) q.2 i j) =ᶠ[nhds (ε₀, x)]
      fun q ↦ fderiv ℝ uij q (0, Pi.single μ 1) := by
    filter_upwards [hΦ_diff_ev] with q hq
    have hMatDiff : DifferentiableAt ℝ (Φ q.1) q.2 := by
      rw [differentiableAt_matrix_iff]
      intro a b
      have hinr : DifferentiableAt ℝ (fun y : Fin d → ℝ ↦ (q.1, y)) q.2 :=
        (differentiableAt_const q.1).prodMk differentiableAt_id
      exact DifferentiableAt.comp
        (g := fun r : ℝ × (Fin d → ℝ) ↦ Φ r.1 r.2 a b) q.2 (hq a b) hinr
    let inrCLM : (Fin d → ℝ) →L[ℝ] ℝ × (Fin d → ℝ) := ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ)
    have hinr_has : HasFDerivAt (fun y : Fin d → ℝ ↦ (q.1, y)) inrCLM q.2 :=
      (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
    have hy : HasFDerivAt (fun y : Fin d → ℝ ↦ uij (q.1, y))
        ((fderiv ℝ uij q).comp inrCLM) q.2 :=
      HasFDerivAt.comp (g := uij) q.2 (hq i j).hasFDerivAt hinr_has
    rw [partialDeriv_matrix_apply hMatDiff μ i j, partialDeriv_def]
    change fderiv ℝ (fun y ↦ uij (q.1, y)) q.2 (Pi.single μ 1) = _
    rw [hy.fderiv]
    rfl
  have hD : ContDiffAt ℝ k (fderiv ℝ uij) (ε₀, x) := (hΦ_entries i j).fderiv_right (le_refl _)
  let applyCLM : (ℝ × (Fin d → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), Pi.single μ (1 : ℝ))
  have happ : ContDiffAt ℝ k (fun q : ℝ × (Fin d → ℝ) ↦ fderiv ℝ uij q (0, Pi.single μ 1))
      (ε₀, x) := by
    change ContDiffAt ℝ k (fun q ↦ applyCLM (fderiv ℝ uij q)) (ε₀, x)
    exact applyCLM.contDiff.contDiffAt.comp (ε₀, x) hD
  exact happ.congr_of_eventuallyEq hu_ev

private theorem contDiffAt_uncurry_fieldStrength_of_curve {k : ℕ∞ω}
    (Acurve : ℝ → Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    {ε₀ : ℝ} {x : Fin d → ℝ}
    (hA : ∀ α, ContDiffAt ℝ (k + 1) (fun p : ℝ × (Fin d → ℝ) ↦ Acurve p.1 α p.2) (ε₀, x))
    (μ ν : Fin d) :
    ContDiffAt ℝ k (fun p : ℝ × (Fin d → ℝ) ↦ fieldStrength (Acurve p.1) μ ν p.2) (ε₀, x) := by
  have hk : k ≤ k + 1 := le_add_of_nonneg_right zero_le_one
  have hd1 := contDiffAt_uncurry_partialDeriv (fun ε ↦ Acurve ε ν) (hA ν) μ
  have hd2 := contDiffAt_uncurry_partialDeriv (fun ε ↦ Acurve ε μ) (hA μ) ν
  have hμ := (hA μ).of_le hk
  have hν := (hA ν).of_le hk
  have hc : ContDiffAt ℝ k
      (fun p : ℝ × (Fin d → ℝ) ↦ (I : ℂ) • matComm (Acurve p.1 μ p.2) (Acurve p.1 ν p.2))
      (ε₀, x) := by
    simp_rw [matComm_def]
    exact ((contDiffAt_matrix_mul' hμ hν).sub (contDiffAt_matrix_mul' hν hμ)).const_smul (I : ℂ)
  have hfn : (fun p : ℝ × (Fin d → ℝ) ↦ fieldStrength (Acurve p.1) μ ν p.2) =
      fun p ↦ partialDeriv μ (Acurve p.1 ν) p.2 - partialDeriv ν (Acurve p.1 μ) p.2 +
        (I : ℂ) • matComm (Acurve p.1 μ p.2) (Acurve p.1 ν p.2) := by
    funext p
    exact fieldStrength_def (Acurve p.1) μ ν p.2
  rw [hfn]
  exact (hd1.sub hd2).add hc

private theorem contDiffAt_uncurry_ymLagrangian_of_curve (η : Fin d → ℝ) {k : ℕ∞ω}
    (Acurve : ℝ → Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    {ε₀ : ℝ} {x : Fin d → ℝ}
    (hF : ∀ μ ν, ContDiffAt ℝ k
      (fun p : ℝ × (Fin d → ℝ) ↦ fieldStrength (Acurve p.1) μ ν p.2) (ε₀, x)) :
    ContDiffAt ℝ k (fun p : ℝ × (Fin d → ℝ) ↦ ymLagrangian η (Acurve p.1) p.2) (ε₀, x) := by
  have hfn : (fun p : ℝ × (Fin d → ℝ) ↦ ymLagrangian η (Acurve p.1) p.2) =
      fun p ↦ (-(1 / 4) : ℂ) * ∑ μ : Fin d, ∑ ν : Fin d, ((η μ * η ν : ℝ) : ℂ) *
        (fieldStrength (Acurve p.1) μ ν p.2 * fieldStrength (Acurve p.1) μ ν p.2).trace := by
    funext p
    exact ymLagrangian_def η (Acurve p.1) p.2
  rw [hfn]
  refine contDiffAt_const.mul (ContDiffAt.sum fun μ _ ↦ ContDiffAt.sum fun ν _ ↦ ?_)
  exact contDiffAt_const.mul
    (contDiffAt_matrix_trace' (contDiffAt_matrix_mul' (hF μ ν) (hF μ ν)))

/-- Joint `C^k` smoothness of `(ε, x) ↦ fieldStrength (potOfFrame (frameVariation V B ε)) μ ν x`
whenever `V` and `B` are `C^{k + 2}` at `x`. -/
theorem contDiffAt_uncurry_fieldStrength_frameVariation {k : ℕ∞ω}
    {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ}
    {B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ} {ε₀ : ℝ} {x : Fin d → ℝ}
    (hV : ContDiffAt ℝ (k + 2) V x) (hB : ContDiffAt ℝ (k + 2) B x) (μ ν : Fin d) :
    ContDiffAt ℝ k (fun p : ℝ × (Fin d → ℝ) ↦
      fieldStrength (potOfFrame (frameVariation V B p.1)) μ ν p.2) (ε₀, x) := by
  have hk2 : (k + 1) + 1 = k + 2 := by ring
  have hV' : ContDiffAt ℝ ((k + 1) + 1) V x := hk2 ▸ hV
  have hB' : ContDiffAt ℝ ((k + 1) + 1) B x := hk2 ▸ hB
  exact contDiffAt_uncurry_fieldStrength_of_curve
    (fun ε ↦ potOfFrame (frameVariation V B ε))
    (fun α ↦ contDiffAt_uncurry_potOfFrame_frameVariation hV' hB' α) μ ν

/-- Joint `C^k` smoothness of `(ε, x) ↦ ymLagrangian η (potOfFrame (frameVariation V B ε)) x`
whenever `V` and `B` are `C^{k + 2}` at `x`. -/
theorem contDiffAt_uncurry_ymLagrangian_frameVariation (η : Fin d → ℝ) {k : ℕ∞ω}
    {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ}
    {B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ} {ε₀ : ℝ} {x : Fin d → ℝ}
    (hV : ContDiffAt ℝ (k + 2) V x) (hB : ContDiffAt ℝ (k + 2) B x) :
    ContDiffAt ℝ k (fun p : ℝ × (Fin d → ℝ) ↦
      ymLagrangian η (potOfFrame (frameVariation V B p.1)) p.2) (ε₀, x) :=
  contDiffAt_uncurry_ymLagrangian_of_curve η
    (fun ε ↦ potOfFrame (frameVariation V B ε))
    (contDiffAt_uncurry_fieldStrength_frameVariation hV hB)

/-- Joint `C^k` smoothness of `(ε, x) ↦ ymLagrangian η (A + ε δA) x` whenever `A` and `δA`
are `C^{k + 1}` at `x`. -/
theorem contDiffAt_uncurry_ymLagrangian_linear (η : Fin d → ℝ) {k : ℕ∞ω}
    {A δA : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ} {ε₀ : ℝ} {x : Fin d → ℝ}
    (hA : ∀ α, ContDiffAt ℝ (k + 1) (A α) x) (hδA : ∀ α, ContDiffAt ℝ (k + 1) (δA α) x) :
    ContDiffAt ℝ k (fun p : ℝ × (Fin d → ℝ) ↦
      ymLagrangian η (fun α y ↦ A α y + (p.1 : ℂ) • δA α y) p.2) (ε₀, x) := by
  refine contDiffAt_uncurry_ymLagrangian_of_curve η
    (fun ε α y ↦ A α y + (ε : ℂ) • δA α y)
    (contDiffAt_uncurry_fieldStrength_of_curve
      (fun ε α y ↦ A α y + (ε : ℂ) • δA α y) fun α ↦ ?_)
  have hA' : ContDiffAt ℝ (k + 1) (fun p : ℝ × (Fin d → ℝ) ↦ A α p.2) (ε₀, x) :=
    (hA α).comp (ε₀, x) contDiff_snd.contDiffAt
  have hδA' : ContDiffAt ℝ (k + 1) (fun p : ℝ × (Fin d → ℝ) ↦ δA α p.2) (ε₀, x) :=
    (hδA α).comp (ε₀, x) contDiff_snd.contDiffAt
  have hsmul : ContDiffAt ℝ (k + 1)
      (fun p : ℝ × (Fin d → ℝ) ↦ (p.1 : ℂ) • δA α p.2) (ε₀, x) := by
    have hsm : ContDiffAt ℝ (k + 1) (fun p : ℝ × (Fin d → ℝ) ↦ p.1 • δA α p.2) (ε₀, x) :=
      contDiff_fst.contDiffAt.smul hδA'
    have heq : (fun p : ℝ × (Fin d → ℝ) ↦ p.1 • δA α p.2) =
        fun p : ℝ × (Fin d → ℝ) ↦ (p.1 : ℂ) • δA α p.2 := by
      funext p
      ext i j
      simp [Complex.real_smul]
    exact heq ▸ hsm
  exact hA'.add hsmul

end JointSmoothness

/-! ### Parametric integral differentiation helper and regularity utilities -/

section ParametricHelper

private theorem contDiffAt_ymLagrangian (η : Fin d → ℝ) {k : ℕ∞ω}
    {A : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ} {x : Fin d → ℝ}
    (hA : ∀ α, ContDiffAt ℝ (k + 1) (A α) x) :
    ContDiffAt ℝ k (ymLagrangian η A) x := by
  have hF : ∀ μ ν : Fin d, ContDiffAt ℝ k (fieldStrength A μ ν) x := fun μ ν ↦
    contDiffAt_fieldStrength hA (le_refl (k + 1)) μ ν
  have hfn : ymLagrangian η A = fun y ↦ (-(1 / 4) : ℂ) * ∑ μ : Fin d, ∑ ν : Fin d,
      ((η μ * η ν : ℝ) : ℂ) * (fieldStrength A μ ν y * fieldStrength A μ ν y).trace := by
    funext y
    exact ymLagrangian_def η A y
  rw [hfn]
  refine contDiffAt_const.mul (ContDiffAt.sum fun μ _ ↦ ContDiffAt.sum fun ν _ ↦ ?_)
  exact contDiffAt_const.mul (contDiffAt_trace (contDiffAt_matrix_mul (hF μ ν) (hF μ ν)))

private theorem continuous_ymLagrangian (η : Fin d → ℝ)
    {A : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ α, ContDiff ℝ 1 (A α)) :
    Continuous (ymLagrangian η A) :=
  continuous_iff_continuousAt.mpr fun _ ↦
    (contDiffAt_ymLagrangian η (k := 0) fun α ↦ (hA α).contDiffAt).continuousAt

private theorem continuous_yangMillsDiv (η : Fin d → ℝ)
    {A : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ α, ContDiff ℝ 2 (A α)) (ν : Fin d) :
    Continuous (yangMillsDiv η A ν) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (contDiffAt_yangMillsDiv η (fun α ↦ (hA α).contDiffAt) (m := 0) (by norm_num) ν).continuousAt

private theorem continuous_frameYMEOM (η : Fin d → ℝ)
    {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ}
    (hV : ContDiff ℝ 4 V) :
    Continuous (frameYMEOM η V) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have hA3 : ∀ α, ContDiffAt ℝ 3 (potOfFrame V α) x := fun α ↦
    contDiffAt_potOfFrame hV.contDiffAt (by norm_num) α
  have hV1 : ContDiffAt ℝ 1 V x := hV.contDiffAt.of_le (by norm_num)
  have hfn : frameYMEOM η V = fun y ↦ ∑ ν : Fin d, (η ν : ℂ) •
      partialDeriv ν (fun z ↦ V z * yangMillsDiv η (potOfFrame V) ν z * (V z)ᴴ) y := by
    funext y
    exact frameYMEOM_def η V y
  rw [hfn]
  have hcd : ContDiffAt ℝ 0 (fun y ↦ ∑ ν : Fin d, (η ν : ℂ) •
      partialDeriv ν (fun z ↦ V z * yangMillsDiv η (potOfFrame V) ν z * (V z)ᴴ) y) x := by
    refine ContDiffAt.sum fun ν _ ↦ ContDiffAt.const_smul (η ν : ℂ) ?_
    have hYM1 : ContDiffAt ℝ 1 (yangMillsDiv η (potOfFrame V) ν) x :=
      contDiffAt_yangMillsDiv η hA3 (m := 1) (by norm_num) ν
    exact contDiffAt_partialDeriv
      (contDiffAt_matrix_mul (contDiffAt_matrix_mul hV1 hYM1) (contDiffAt_conjTranspose hV1))
      (le_refl 1) ν
  exact hcd.continuousAt

private theorem integrable_const_mul_partialDeriv (c : ℂ) {f : (Fin d → ℝ) → ℂ}
    (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f) (μ : Fin d) :
    Integrable (fun x ↦ c * partialDeriv μ f x) := by
  have hpd_supp : HasCompactSupport (partialDeriv μ f) :=
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx ↦ by
      by_contra hx'
      have h0 : partialDeriv μ f x = 0 := by
        rw [partialDeriv_congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx') μ]
        change partialDeriv μ (fun _ : Fin d → ℝ ↦ (0 : ℂ)) x = 0
        rw [partialDeriv_const]
      exact hx h0
  have hpd_cont : Continuous (partialDeriv μ f) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (contDiffAt_partialDeriv hf.contDiffAt (m := 0) (le_refl 1) μ).continuousAt
  exact (continuous_const.mul hpd_cont).integrable_of_hasCompactSupport hpd_supp.mul_left

private theorem hasDerivAt_integral_of_compact_region
    {G : ℝ → (Fin d → ℝ) → ℂ} {G' : (Fin d → ℝ) → ℂ} {K : Set (Fin d → ℝ)}
    (hG_smooth : ContDiff ℝ 1 (fun p : ℝ × (Fin d → ℝ) ↦ G p.1 p.2))
    (hG_zero : ∀ x, G 0 x = 0)
    (hK_compact : IsCompact K)
    (hG_outside : ∀ ε : ℝ, ∀ x ∉ K, G ε x = 0)
    (hG'_at_zero : ∀ x, HasDerivAt (fun ε : ℝ ↦ G ε x) (G' x) 0) :
    Integrable G' ∧ HasDerivAt (fun ε : ℝ ↦ ∫ x, G ε x) (∫ x, G' x) 0 := by
  let u : ℝ × (Fin d → ℝ) → ℂ := fun p ↦ G p.1 p.2
  let F' : ℝ → (Fin d → ℝ) → ℂ := fun ε x ↦ fderiv ℝ u (ε, x) (1, 0)
  have hu_diff : Differentiable ℝ u := hG_smooth.differentiable one_ne_zero
  have hu_cont_fderiv : Continuous (fderiv ℝ u) := hG_smooth.continuous_fderiv one_ne_zero
  have hF'_cont : Continuous (fun p : ℝ × (Fin d → ℝ) ↦ F' p.1 p.2) :=
    hu_cont_fderiv.clm_apply continuous_const
  have h_diff : ∀ x : Fin d → ℝ, ∀ ε : ℝ, HasDerivAt (fun t : ℝ ↦ G t x) (F' ε x) ε := by
    intro x ε
    let inlCLM : ℝ →L[ℝ] ℝ × (Fin d → ℝ) := ContinuousLinearMap.inl ℝ ℝ (Fin d → ℝ)
    have hpair : HasFDerivAt (fun t : ℝ ↦ (t, x)) inlCLM ε :=
      (hasFDerivAt_id (𝕜 := ℝ) ε).prodMk (hasFDerivAt_const x ε)
    have hcomp : HasFDerivAt (fun t : ℝ ↦ u (t, x)) ((fderiv ℝ u (ε, x)).comp inlCLM) ε :=
      HasFDerivAt.comp (g := u) ε (hu_diff (ε, x)).hasFDerivAt hpair
    simpa [F', inlCLM] using hcomp.hasDerivAt
  have hF'0 : ∀ x, F' 0 x = G' x := fun x ↦ (h_diff x 0).unique (hG'_at_zero x)
  have hF'_outside : ∀ ε : ℝ, ∀ x ∉ K, F' ε x = 0 := by
    intro ε x hx
    have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ Kᶜ) :=
      isOpen_univ.prod hK_compact.isClosed.isOpen_compl
    have hmem : (ε, x) ∈ (Set.univ : Set ℝ) ×ˢ Kᶜ := ⟨Set.mem_univ ε, hx⟩
    have hev : u =ᶠ[nhds (ε, x)] 0 := by
      filter_upwards [hopen.mem_nhds hmem] with p hp
      exact hG_outside p.1 p.2 hp.2
    have hfd : fderiv ℝ u (ε, x) = 0 := by
      rw [hev.fderiv_eq]
      exact fderiv_const_apply (0 : ℂ)
    simp [F', hfd]
  have hS_compact : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ K) := isCompact_Icc.prod hK_compact
  obtain ⟨C₀, hC₀⟩ := hS_compact.exists_bound_of_continuousOn hF'_cont.continuousOn
  let C : ℝ := max C₀ 0
  let bound : (Fin d → ℝ) → ℝ := K.indicator (fun _ ↦ C)
  have hbound_int : Integrable bound :=
    (integrable_indicator_iff hK_compact.isClosed.measurableSet).mpr
      (integrableOn_const (hs := hK_compact.measure_lt_top.ne))
  have h_bound : ∀ᵐ x ∂volume, ∀ ε ∈ Set.Ioo (-1 : ℝ) 1, ‖F' ε x‖ ≤ bound x := by
    refine Filter.Eventually.of_forall fun x ε hε ↦ ?_
    dsimp only [bound]
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      exact (hC₀ (ε, x) ⟨Set.Ioo_subset_Icc_self hε, hx⟩).trans (le_max_left C₀ 0)
    · rw [Set.indicator_of_notMem hx, hF'_outside ε x hx, norm_zero]
  have hs : Set.Ioo (-1 : ℝ) 1 ∈ nhds (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hG_meas : ∀ᶠ ε in nhds (0 : ℝ), AEStronglyMeasurable (G ε) volume :=
    Filter.Eventually.of_forall fun ε ↦
      (hG_smooth.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hG0_int : Integrable (G 0) volume := by
    have heq : G 0 = 0 := funext hG_zero
    rw [heq]
    exact integrable_zero _ _ _
  have hF'0_meas : AEStronglyMeasurable (F' 0) volume :=
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hG_meas hG0_int
    hF'0_meas h_bound hbound_int (Filter.Eventually.of_forall fun x ε _ ↦ h_diff x ε)
  have hF'eq : F' 0 = G' := funext hF'0
  rwa [hF'eq] at hres

end ParametricHelper

/-! ### Stationary action for the gauge potential `A` (Eqs. 19–20) -/

section LinearActionVariation

/-- Exact derivative at `ε = 0` of the action difference `𝒮_{YM}[A + ε δA] - 𝒮_{YM}[A]`
for a `C^2` potential `A` and compactly supported `C^2` variation `δA` (Eqs. (19)–(20)):
`d/dε |_{ε = 0} Δ𝒮_{YM}[A + ε δA, A] = ∑_ν η_ν ∫ Tr((D^μ F_{μν}) δA_ν) d^d x`. -/
theorem hasDerivAt_ymActionDiff_linear (η : Fin d → ℝ)
    {A δA : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ α, ContDiff ℝ 2 (A α)) (hδA : ∀ α, ContDiff ℝ 2 (δA α))
    (hδA_supp : ∀ α, HasCompactSupport (δA α)) :
    HasDerivAt (fun ε : ℝ ↦ ymActionDiff η (fun α y ↦ A α y + (ε : ℂ) • δA α y) A)
      (∑ ν : Fin d, (η ν : ℂ) * ∫ x, (yangMillsDiv η A ν x * δA ν x).trace) 0 := by
  let Acurve : ℝ → Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ :=
    fun ε α y ↦ A α y + (ε : ℂ) • δA α y
  let G : ℝ → (Fin d → ℝ) → ℂ := fun ε x ↦ ymLagrangian η (Acurve ε) x - ymLagrangian η A x
  let G' : (Fin d → ℝ) → ℂ := fun x ↦ -(∑ μ : Fin d, ∑ ν : Fin d, ((η μ * η ν : ℝ) : ℂ) *
    (fieldStrength A μ ν x * adjCovDeriv A μ (δA ν) x).trace)
  let K : Set (Fin d → ℝ) := ⋃ α : Fin d, tsupport (δA α)
  have hK_compact : IsCompact K := isCompact_iUnion fun α ↦ (hδA_supp α).isCompact
  have hG_smooth : ContDiff ℝ 1 (fun p : ℝ × (Fin d → ℝ) ↦ G p.1 p.2) := by
    rw [contDiff_iff_contDiffAt]
    intro ⟨ε, x⟩
    have h1 := contDiffAt_uncurry_ymLagrangian_linear η (k := 1) (ε₀ := ε) (x := x)
      (fun α ↦ (hA α).contDiffAt) (fun α ↦ (hδA α).contDiffAt)
    have h2 : ContDiffAt ℝ 1 (fun p : ℝ × (Fin d → ℝ) ↦ ymLagrangian η A p.2) (ε, x) :=
      (contDiffAt_ymLagrangian η (k := 1) fun α ↦ (hA α).contDiffAt).comp
        (ε, x) contDiff_snd.contDiffAt
    exact h1.sub h2
  have hG_zero : ∀ x, G 0 x = 0 := fun x ↦ by
    have hA0 : Acurve 0 = A := by funext α y; simp [Acurve]
    simp [G, hA0]
  have hG_outside : ∀ ε : ℝ, ∀ x ∉ K, G ε x = 0 := by
    intro ε x hx
    have hev : ∀ α : Fin d, Acurve ε α =ᶠ[nhds x] A α := fun α ↦ by
      have hxα : x ∉ tsupport (δA α) := fun hmem ↦ hx (Set.mem_iUnion.mpr ⟨α, hmem⟩)
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hxα] with y hy
      simp [Acurve, hy]
    have hF_eq : ∀ μ ν : Fin d, fieldStrength (Acurve ε) μ ν x = fieldStrength A μ ν x := by
      intro μ ν
      rw [fieldStrength_def, fieldStrength_def,
        partialDeriv_congr_of_eventuallyEq (hev ν) μ,
        partialDeriv_congr_of_eventuallyEq (hev μ) ν,
        (hev μ).self_of_nhds, (hev ν).self_of_nhds]
    simp [G, ymLagrangian_def, hF_eq]
  have hG'_at_zero : ∀ x, HasDerivAt (fun ε : ℝ ↦ G ε x) (G' x) 0 := fun x ↦
    (hasDerivAt_ymLagrangian_linear η
      (fun α ↦ (hA α).differentiable (by norm_num) x)
      (fun α ↦ (hδA α).differentiable (by norm_num) x)).sub_const (ymLagrangian η A x)
  have hmain := (hasDerivAt_integral_of_compact_region hG_smooth hG_zero hK_compact hG_outside
    hG'_at_zero).2
  have hF_contDiff1 : ∀ μ ν : Fin d, ContDiff ℝ 1 (fieldStrength A μ ν) := fun μ ν ↦
    contDiff_iff_contDiffAt.mpr fun x ↦
      contDiffAt_fieldStrength (fun α ↦ (hA α).contDiffAt) (le_refl 2) μ ν
  let divTerm : Fin d → (Fin d → ℝ) → ℂ := fun μ y ↦
    ∑ ν : Fin d, (η ν : ℂ) * (fieldStrength A μ ν y * δA ν y).trace
  have hdiv_smooth : ∀ μ, ContDiff ℝ 1 (divTerm μ) := fun μ ↦ by
    refine ContDiff.sum fun ν _ ↦ contDiff_const.mul ?_
    rw [contDiff_iff_contDiffAt]
    intro x
    exact contDiffAt_trace (contDiffAt_matrix_mul
      (hF_contDiff1 μ ν).contDiffAt ((hδA ν).contDiffAt.of_le (by norm_num)))
  have hdiv_supp : ∀ μ, HasCompactSupport (divTerm μ) := fun μ ↦ by
    refine HasCompactSupport.of_support_subset_isCompact hK_compact fun x hx ↦ ?_
    by_contra hxK
    have h0 : divTerm μ x = 0 := Finset.sum_eq_zero fun ν _ ↦ by
      have hxν : x ∉ tsupport (δA ν) := fun hmem ↦ hxK (Set.mem_iUnion.mpr ⟨ν, hmem⟩)
      simp [image_eq_zero_of_notMem_tsupport hxν]
    exact hx h0
  have hdiv_int : ∀ μ, Integrable (fun x ↦ (η μ : ℂ) * partialDeriv μ (divTerm μ) x) :=
    fun μ ↦ integrable_const_mul_partialDeriv (η μ : ℂ) (hdiv_smooth μ) (hdiv_supp μ) μ
  have hYM_int : ∀ ν, Integrable (fun x ↦ (η ν : ℂ) * (yangMillsDiv η A ν x * δA ν x).trace) :=
    fun ν ↦ by
      have hcont : Continuous (fun x ↦ (yangMillsDiv η A ν x * δA ν x).trace) :=
        continuous_matrix_trace
          (continuous_matrix_mul (continuous_yangMillsDiv η hA ν) (hδA ν).continuous)
      exact (continuous_const.mul hcont).integrable_of_hasCompactSupport
        (hasCompactSupport_trace_mul_right (hδA_supp ν)).mul_left
  have hG'_eq : G' = fun x ↦ -(∑ μ : Fin d, (η μ : ℂ) * partialDeriv μ (divTerm μ) x) +
      ∑ ν : Fin d, (η ν : ℂ) * (yangMillsDiv η A ν x * δA ν x).trace := by
    funext x
    exact ym_euler_lagrange_identity η
      (fun μ ν ↦ (hF_contDiff1 μ ν).differentiable one_ne_zero x)
      (fun ν ↦ (hδA ν).differentiable (by norm_num) x)
  have hint_eq : ∫ x, G' x =
      ∑ ν : Fin d, (η ν : ℂ) * ∫ x, (yangMillsDiv η A ν x * δA ν x).trace := by
    rw [hG'_eq]
    dsimp only
    rw [integral_add (integrable_finsetSum _ fun μ _ ↦ hdiv_int μ).fun_neg
      (integrable_finsetSum _ fun ν _ ↦ hYM_int ν), integral_neg,
      integral_finsetSum _ fun μ _ ↦ hdiv_int μ,
      integral_finsetSum _ fun ν _ ↦ hYM_int ν]
    have hvan : ∑ μ : Fin d, ∫ x, (η μ : ℂ) * partialDeriv μ (divTerm μ) x = 0 :=
      Finset.sum_eq_zero fun μ _ ↦ by
        rw [integral_const_mul,
          integral_partialDeriv_eq_zero_of_hasCompactSupport (hdiv_smooth μ) (hdiv_supp μ) μ,
          mul_zero]
    rw [hvan, neg_zero, zero_add]
    refine Finset.sum_congr rfl fun ν _ ↦ integral_const_mul _ _
  have haction_eq : (fun ε : ℝ ↦ ymActionDiff η (Acurve ε) A) = fun ε ↦ ∫ x, G ε x := by
    funext ε; exact ymActionDiff_def η (Acurve ε) A
  rw [haction_eq, ← hint_eq]
  exact hmain

/-- Stationary action characterization for `𝒮_{YM}[A]` (Eqs. (19)–(20)): for a non-degenerate
constant diagonal metric (`∀ ν, η ν ≠ 0`) and a `C^2` Hermitian gauge potential `A`, the action
difference is stationary under all smooth compactly supported Hermitian variations `δA` if and only
if `A` satisfies the Yang-Mills equations `D^μ F_{μν} = 0` everywhere. -/
theorem ymActionDiff_stationary_iff_yangMills (η : Fin d → ℝ) (hη : ∀ ν, η ν ≠ 0)
    {A : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ α, ContDiff ℝ 2 (A α)) (hHerm : ∀ α x, (A α x)ᴴ = A α x) :
    (∀ δA : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ,
      (∀ α, ContDiff ℝ ∞ (δA α)) → (∀ α, HasCompactSupport (δA α)) →
      (∀ α x, (δA α x)ᴴ = δA α x) →
      HasDerivAt (fun ε : ℝ ↦ ymActionDiff η (fun α y ↦ A α y + (ε : ℂ) • δA α y) A) 0 0) ↔
    ∀ x, IsYangMillsAt η A x := by
  constructor
  · intro hstat x
    rw [isYangMillsAt_def]
    intro ν₀
    refine eq_zero_of_integral_trace_mul_eq_zero (continuous_yangMillsDiv η hA ν₀)
      (fun y ↦ yangMillsDiv_hermitian η (fun α ↦ (hA α).contDiffAt)
        (fun α ↦ Filter.Eventually.of_forall (hHerm α)) ν₀) ?_ x
    intro B hB_smooth hB_supp hB_herm
    let δA : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ :=
      fun ν y ↦ if ν = ν₀ then B y else 0
    have hδA_smooth : ∀ α, ContDiff ℝ ∞ (δA α) := fun α ↦ by
      by_cases h : α = ν₀
      · subst h; simpa [δA] using hB_smooth
      · simpa [δA, h] using (contDiff_const : ContDiff ℝ ∞ (fun _ : Fin d → ℝ ↦
          (0 : Matrix (Fin n) (Fin n) ℂ)))
    have hδA_supp : ∀ α, HasCompactSupport (δA α) := fun α ↦ by
      by_cases h : α = ν₀
      · subst h; simpa [δA] using hB_supp
      · simp only [δA, h, ite_false]
        change HasCompactSupport (0 : (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ)
        exact HasCompactSupport.zero
    have hδA_herm : ∀ α y, (δA α y)ᴴ = δA α y := fun α y ↦ by
      by_cases h : α = ν₀ <;> simp [δA, h, hB_herm y]
    have h0 := hstat δA hδA_smooth hδA_supp hδA_herm
    have hderiv := hasDerivAt_ymActionDiff_linear η hA
      (fun α ↦ (hδA_smooth α).of_le (by simp)) hδA_supp
    have heq := hderiv.unique h0
    have hterm : ∀ ν : Fin d, ν ≠ ν₀ →
        (η ν : ℂ) * ∫ y, (yangMillsDiv η A ν y * δA ν y).trace = 0 := fun ν hne ↦ by
      simp [δA, hne]
    rw [Finset.sum_eq_single ν₀ (fun ν _ hne ↦ hterm ν hne)
      (fun hmem ↦ (hmem (Finset.mem_univ ν₀)).elim)] at heq
    have hν₀ : (η ν₀ : ℂ) * ∫ y, (yangMillsDiv η A ν₀ y * B y).trace = 0 := by
      simpa [δA] using heq
    exact (mul_eq_zero.mp hν₀).resolve_left (Complex.ofReal_ne_zero.mpr (hη ν₀))
  · intro hYM δA hδA_smooth hδA_supp _
    have hderiv := hasDerivAt_ymActionDiff_linear η hA
      (fun α ↦ (hδA_smooth α).of_le (by simp)) hδA_supp
    have h0 : ∑ ν : Fin d, (η ν : ℂ) * ∫ x, (yangMillsDiv η A ν x * δA ν x).trace = 0 :=
      Finset.sum_eq_zero fun ν _ ↦ by
        have hy : ∀ x, yangMillsDiv η A ν x = 0 := fun x ↦
          (isYangMillsAt_def η A x).mp (hYM x) ν
        simp [hy]
    rwa [h0] at hderiv

/-- Stationary action characterization for `ymAction η A` when `ymLagrangian η A` is integrable
(Eqs. (19)–(20)). -/
theorem ym_action_stationary_iff_yangMills (η : Fin d → ℝ) (hη : ∀ ν, η ν ≠ 0)
    {A : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ α, ContDiff ℝ 2 (A α)) (hHerm : ∀ α x, (A α x)ᴴ = A α x)
    (hInt : Integrable (ymLagrangian η A)) :
    (∀ δA : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ,
      (∀ α, ContDiff ℝ ∞ (δA α)) → (∀ α, HasCompactSupport (δA α)) →
      (∀ α x, (δA α x)ᴴ = δA α x) →
      HasDerivAt (fun ε : ℝ ↦ ymAction η (fun α y ↦ A α y + (ε : ℂ) • δA α y)) 0 0) ↔
    ∀ x, IsYangMillsAt η A x := by
  rw [← ymActionDiff_stationary_iff_yangMills η hη hA hHerm]
  refine forall_congr' fun δA ↦ forall_congr' fun hδA_smooth ↦
    forall_congr' fun hδA_supp ↦ forall_congr' fun _ ↦ ?_
  have heq : ∀ ε : ℝ, ymAction η (fun α y ↦ A α y + (ε : ℂ) • δA α y) =
      ymActionDiff η (fun α y ↦ A α y + (ε : ℂ) • δA α y) A + ymAction η A := by
    intro ε
    let Aε : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ :=
      fun α y ↦ A α y + (ε : ℂ) • δA α y
    have hAε_smooth : ∀ α, ContDiff ℝ 1 (Aε α) := fun α ↦
      ((hA α).of_le (by norm_num)).add (((hδA_smooth α).of_le (by norm_num)).const_smul (ε : ℂ))
    have hdiff_cont : Continuous (fun x ↦ ymLagrangian η Aε x - ymLagrangian η A x) :=
      (continuous_ymLagrangian η hAε_smooth).sub
        (continuous_ymLagrangian η fun α ↦ (hA α).of_le (by norm_num))
    let K : Set (Fin d → ℝ) := ⋃ α : Fin d, tsupport (δA α)
    have hK_compact : IsCompact K := isCompact_iUnion fun α ↦ (hδA_supp α).isCompact
    have hdiff_supp : HasCompactSupport (fun x ↦ ymLagrangian η Aε x - ymLagrangian η A x) := by
      refine HasCompactSupport.of_support_subset_isCompact hK_compact fun x hx ↦ ?_
      by_contra hxK
      have hev : ∀ α : Fin d, Aε α =ᶠ[nhds x] A α := fun α ↦ by
        have hxα : x ∉ tsupport (δA α) := fun hmem ↦ hxK (Set.mem_iUnion.mpr ⟨α, hmem⟩)
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hxα] with y hy
        simp [Aε, hy]
      have hF_eq : ∀ μ ν, fieldStrength Aε μ ν x = fieldStrength A μ ν x := fun μ ν ↦ by
        rw [fieldStrength_def, fieldStrength_def,
          partialDeriv_congr_of_eventuallyEq (hev ν) μ,
          partialDeriv_congr_of_eventuallyEq (hev μ) ν,
          (hev μ).self_of_nhds, (hev ν).self_of_nhds]
      exact hx (by simp [ymLagrangian_def, hF_eq])
    have hdiff_int : Integrable (fun x ↦ ymLagrangian η Aε x - ymLagrangian η A x) :=
      hdiff_cont.integrable_of_hasCompactSupport hdiff_supp
    have hAε_int : Integrable (ymLagrangian η Aε) := by
      have hsum : ymLagrangian η Aε =
          fun x ↦ (ymLagrangian η Aε x - ymLagrangian η A x) + ymLagrangian η A x := by
        funext x; ring
      rw [hsum]
      exact hdiff_int.add hInt
    rw [ymActionDiff_eq_sub η hAε_int hInt]
    ring
  simp_rw [heq]
  constructor
  · intro h; simpa only [add_sub_cancel_right] using h.sub_const (ymAction η A)
  · intro h; simpa only [zero_add] using h.add_const (ymAction η A)

end LinearActionVariation

/-! ### Stationary action under constraint-preserving frame variations (Eqs. 21–23) -/

section FrameActionVariation

/-- Exact derivative at `ε = 0` of the action difference
`𝒮_{YM}[V(ε)] - 𝒮_{YM}[V]` under an exponential frame variation `V(ε) = exp(i ε B) V`
for a `C^4` frame `V` and compactly supported `C^4` Hermitian `B` (Eqs. (21)–(22)):
`d/dε |_{ε = 0} Δ𝒮_{YM}[V(ε), V] = -∫ Tr(frameYMEOM η V x * B x) d^d x`. -/
theorem hasDerivAt_ymActionDiff_frameVariation (η : Fin d → ℝ)
    {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ}
    {B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ}
    (hV : ContDiff ℝ 4 V) (hB : ContDiff ℝ 4 B)
    (hB_supp : HasCompactSupport B) (hB_herm : ∀ x, (B x)ᴴ = B x) :
    HasDerivAt (fun ε : ℝ ↦
      ymActionDiff η (potOfFrame (frameVariation V B ε)) (potOfFrame V))
      (-∫ x, (frameYMEOM η V x * B x).trace) 0 := by
  let G : ℝ → (Fin d → ℝ) → ℂ := fun ε x ↦
    ymLagrangian η (potOfFrame (frameVariation V B ε)) x - ymLagrangian η (potOfFrame V) x
  let δA : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ :=
    fun ν y ↦ (V y)ᴴ * partialDeriv ν B y * V y
  let G' : (Fin d → ℝ) → ℂ := fun x ↦ -(∑ μ : Fin d, ∑ ν : Fin d, ((η μ * η ν : ℝ) : ℂ) *
    (fieldStrength (potOfFrame V) μ ν x * adjCovDeriv (potOfFrame V) μ (δA ν) x).trace)
  let K : Set (Fin d → ℝ) := tsupport B
  have hK_compact : IsCompact K := hB_supp.isCompact
  have hA3 : ∀ α, ContDiff ℝ 3 (potOfFrame V α) := fun α ↦
    contDiff_iff_contDiffAt.mpr fun x ↦ contDiffAt_potOfFrame hV.contDiffAt (by norm_num) α
  have hG_smooth : ContDiff ℝ 1 (fun p : ℝ × (Fin d → ℝ) ↦ G p.1 p.2) := by
    rw [contDiff_iff_contDiffAt]
    intro ⟨ε, x⟩
    have h1 : ContDiffAt ℝ 1 (fun p : ℝ × (Fin d → ℝ) ↦
        ymLagrangian η (potOfFrame (frameVariation V B p.1)) p.2) (ε, x) :=
      (contDiffAt_uncurry_ymLagrangian_frameVariation η (k := 2) (ε₀ := ε) (x := x)
        hV.contDiffAt hB.contDiffAt).of_le (by norm_num)
    have h2 : ContDiffAt ℝ 1
        (fun p : ℝ × (Fin d → ℝ) ↦ ymLagrangian η (potOfFrame V) p.2) (ε, x) :=
      (contDiffAt_ymLagrangian η (k := 1) fun α ↦
        (hA3 α).contDiffAt.of_le (by norm_num)).comp (ε, x) contDiff_snd.contDiffAt
    exact h1.sub h2
  have hG_zero : ∀ x, G 0 x = 0 := fun x ↦ by
    have h0 : frameVariation V B 0 = V := funext fun y ↦ frameVariation_zero V B y
    simp [G, h0]
  have hG_outside : ∀ ε : ℝ, ∀ x ∉ K, G ε x = 0 := by
    intro ε x hx
    have hB0 : B =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
    have hV_eq : frameVariation V B ε =ᶠ[nhds x] V := hB0.mono fun y hy ↦
      frameVariation_eq_of_eq_zero hy ε
    have hA_eq : ∀ α : Fin d, potOfFrame (frameVariation V B ε) α =ᶠ[nhds x] potOfFrame V α :=
      fun α ↦ (eventually_eventually_nhds.mpr hV_eq).mono fun y hy ↦ by
        rw [potOfFrame_def, potOfFrame_def, hy.self_of_nhds,
          partialDeriv_congr_of_eventuallyEq hy α]
    have hF_eq : ∀ μ ν : Fin d,
        fieldStrength (potOfFrame (frameVariation V B ε)) μ ν x =
          fieldStrength (potOfFrame V) μ ν x := fun μ ν ↦ by
      rw [fieldStrength_def, fieldStrength_def,
        partialDeriv_congr_of_eventuallyEq (hA_eq ν) μ,
        partialDeriv_congr_of_eventuallyEq (hA_eq μ) ν,
        (hA_eq μ).self_of_nhds, (hA_eq ν).self_of_nhds]
    simp [G, ymLagrangian_def, hF_eq]
  have hG'_at_zero : ∀ x, HasDerivAt (fun ε : ℝ ↦ G ε x) (G' x) 0 := fun x ↦
    (hasDerivAt_ymLagrangian_frameVariation η (hV.contDiffAt.of_le (by norm_num))
      (hB.contDiffAt.of_le (by norm_num)) (Filter.Eventually.of_forall hB_herm)).sub_const
      (ymLagrangian η (potOfFrame V) x)
  have hmain := (hasDerivAt_integral_of_compact_region hG_smooth hG_zero hK_compact hG_outside
    hG'_at_zero).2
  have hF_contDiff1 : ∀ μ ν, ContDiff ℝ 1 (fieldStrength (potOfFrame V) μ ν) := fun μ ν ↦
    contDiff_iff_contDiffAt.mpr fun x ↦
      contDiffAt_fieldStrength (fun α ↦ (hA3 α).contDiffAt) (m := 1) (by norm_num) μ ν
  have hYM_contDiff1 : ∀ ν, ContDiff ℝ 1 (yangMillsDiv η (potOfFrame V) ν) := fun ν ↦
    contDiff_iff_contDiffAt.mpr fun x ↦
      contDiffAt_yangMillsDiv η (fun α ↦ (hA3 α).contDiffAt) (m := 1) (by norm_num) ν
  have hδA_contDiff1 : ∀ ν, ContDiff ℝ 1 (δA ν) := fun ν ↦ by
    rw [contDiff_iff_contDiffAt]
    intro x
    have hV1 : ContDiffAt ℝ 1 V x := hV.contDiffAt.of_le (by norm_num)
    have hdB : ContDiffAt ℝ 1 (partialDeriv ν B) x :=
      contDiffAt_partialDeriv hB.contDiffAt (by norm_num) ν
    exact contDiffAt_matrix_mul (contDiffAt_matrix_mul (contDiffAt_conjTranspose hV1) hdB) hV1
  let div₁ : Fin d → (Fin d → ℝ) → ℂ := fun μ y ↦
    ∑ ν : Fin d, (η ν : ℂ) * (fieldStrength (potOfFrame V) μ ν y * δA ν y).trace
  let div₂ : Fin d → (Fin d → ℝ) → ℂ := fun ν y ↦
    (V y * yangMillsDiv η (potOfFrame V) ν y * (V y)ᴴ * B y).trace
  have hdiv₁_smooth : ∀ μ, ContDiff ℝ 1 (div₁ μ) := fun μ ↦ by
    refine ContDiff.sum fun ν _ ↦ contDiff_const.mul ?_
    rw [contDiff_iff_contDiffAt]
    intro x
    exact contDiffAt_trace
      (contDiffAt_matrix_mul (hF_contDiff1 μ ν).contDiffAt (hδA_contDiff1 ν).contDiffAt)
  have hdiv₁_supp : ∀ μ, HasCompactSupport (div₁ μ) := fun μ ↦ by
    refine HasCompactSupport.of_support_subset_isCompact hK_compact fun x hx ↦ ?_
    by_contra hxK
    have hB0 : B =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxK
    have h0 : div₁ μ x = 0 := Finset.sum_eq_zero fun ν _ ↦ by
      have hdB0 : partialDeriv ν B x = 0 := by
        rw [partialDeriv_congr_of_eventuallyEq hB0 ν]
        change partialDeriv ν (fun _ : Fin d → ℝ ↦ (0 : Matrix (Fin N) (Fin N) ℂ)) x = 0
        rw [partialDeriv_const]
      simp [δA, hdB0]
    exact hx h0
  have hdiv₂_smooth : ∀ ν, ContDiff ℝ 1 (div₂ ν) := fun ν ↦ by
    rw [contDiff_iff_contDiffAt]
    intro x
    have hV1 : ContDiffAt ℝ 1 V x := hV.contDiffAt.of_le (by norm_num)
    have hB1 : ContDiffAt ℝ 1 B x := hB.contDiffAt.of_le (by norm_num)
    exact contDiffAt_trace (contDiffAt_matrix_mul
      (contDiffAt_matrix_mul (contDiffAt_matrix_mul hV1 (hYM_contDiff1 ν).contDiffAt)
        (contDiffAt_conjTranspose hV1)) hB1)
  have hdiv₂_supp : ∀ ν, HasCompactSupport (div₂ ν) := fun ν ↦
    hasCompactSupport_trace_mul_right hB_supp
  have hdiv₁_int : ∀ μ, Integrable (fun x ↦ (η μ : ℂ) * partialDeriv μ (div₁ μ) x) :=
    fun μ ↦ integrable_const_mul_partialDeriv (η μ : ℂ) (hdiv₁_smooth μ) (hdiv₁_supp μ) μ
  have hdiv₂_int : ∀ ν, Integrable (fun x ↦ (η ν : ℂ) * partialDeriv ν (div₂ ν) x) :=
    fun ν ↦ integrable_const_mul_partialDeriv (η ν : ℂ) (hdiv₂_smooth ν) (hdiv₂_supp ν) ν
  have heom_int : Integrable (fun x ↦ (frameYMEOM η V x * B x).trace) :=
    (continuous_matrix_trace (continuous_matrix_mul (continuous_frameYMEOM η hV)
      hB.continuous)).integrable_of_hasCompactSupport (hasCompactSupport_trace_mul_right hB_supp)
  have hG'_eq : G' = fun x ↦ -(∑ μ : Fin d, (η μ : ℂ) * partialDeriv μ (div₁ μ) x) +
      (∑ ν : Fin d, (η ν : ℂ) * partialDeriv ν (div₂ ν) x -
        (frameYMEOM η V x * B x).trace) := by
    funext x
    have h1 := ym_euler_lagrange_identity η
      (fun μ ν ↦ (hF_contDiff1 μ ν).differentiable one_ne_zero x)
      (fun ν ↦ (hδA_contDiff1 ν).differentiable one_ne_zero x)
    have h2 := frame_ym_variation_identity η
      (hV.differentiable (by norm_num) x) (hB.differentiable (by norm_num) x)
      (fun ν ↦ (hYM_contDiff1 ν).differentiable one_ne_zero x)
    dsimp only [G']
    rw [h1, h2]
  have hint_eq : ∫ x, G' x = -∫ x, (frameYMEOM η V x * B x).trace := by
    rw [hG'_eq]
    dsimp only
    have hsub : Integrable (fun x ↦
        ∑ ν : Fin d, (η ν : ℂ) * partialDeriv ν (div₂ ν) x -
          (frameYMEOM η V x * B x).trace) :=
      (integrable_finsetSum _ fun ν _ ↦ hdiv₂_int ν).sub heom_int
    rw [integral_add (integrable_finsetSum _ fun μ _ ↦ hdiv₁_int μ).fun_neg hsub,
      integral_neg, integral_finsetSum _ fun μ _ ↦ hdiv₁_int μ,
      integral_sub (integrable_finsetSum _ fun ν _ ↦ hdiv₂_int ν) heom_int,
      integral_finsetSum _ fun ν _ ↦ hdiv₂_int ν]
    have hvan1 : ∑ μ : Fin d, ∫ x, (η μ : ℂ) * partialDeriv μ (div₁ μ) x = 0 :=
      Finset.sum_eq_zero fun μ _ ↦ by
        rw [integral_const_mul,
          integral_partialDeriv_eq_zero_of_hasCompactSupport (hdiv₁_smooth μ) (hdiv₁_supp μ) μ,
          mul_zero]
    have hvan2 : ∑ ν : Fin d, ∫ x, (η ν : ℂ) * partialDeriv ν (div₂ ν) x = 0 :=
      Finset.sum_eq_zero fun ν _ ↦ by
        rw [integral_const_mul,
          integral_partialDeriv_eq_zero_of_hasCompactSupport (hdiv₂_smooth ν) (hdiv₂_supp ν) ν,
          mul_zero]
    rw [hvan1, hvan2, neg_zero, zero_add, zero_sub]
  have haction_eq :
      (fun ε : ℝ ↦ ymActionDiff η (potOfFrame (frameVariation V B ε)) (potOfFrame V)) =
        fun ε ↦ ∫ x, G ε x := by
    funext ε; exact ymActionDiff_def η (potOfFrame (frameVariation V B ε)) (potOfFrame V)
  rw [haction_eq, ← hint_eq]
  exact hmain

/-- Stationary action characterization under exponential frame variations (Eq. (22)):
for a `C^4` isometric frame `V` (`∀ x, (V x)ᴴ * V x = 1`), `ymActionDiff` is stationary under
all smooth compactly supported Hermitian frame deformations `V(ε) = exp(i ε B) V` if and only if
`frameYMEOM η V x = 0` everywhere. -/
theorem frame_ymActionDiff_stationary_iff (η : Fin d → ℝ)
    {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ}
    (hV : ContDiff ℝ 4 V) (hIso : ∀ x, (V x)ᴴ * V x = 1) :
    (∀ B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ,
      ContDiff ℝ ∞ B → HasCompactSupport B → (∀ x, (B x)ᴴ = B x) →
      HasDerivAt (fun ε : ℝ ↦
        ymActionDiff η (potOfFrame (frameVariation V B ε)) (potOfFrame V)) 0 0) ↔
    ∀ x, frameYMEOM η V x = 0 := by
  constructor
  · intro hstat x
    refine eq_zero_of_integral_trace_mul_eq_zero (continuous_frameYMEOM η hV)
      (fun y ↦ frameYMEOM_hermitian η (hV.contDiffAt (x := y))
        (Filter.Eventually.of_forall hIso)) ?_ x
    intro B hB_smooth hB_supp hB_herm
    have h0 := hstat B hB_smooth hB_supp hB_herm
    have hderiv := hasDerivAt_ymActionDiff_frameVariation η hV (hB_smooth.of_le (by simp))
      hB_supp hB_herm
    exact neg_eq_zero.mp (hderiv.unique h0)
  · intro hEOM B hB_smooth hB_supp hB_herm
    have hderiv := hasDerivAt_ymActionDiff_frameVariation η hV (hB_smooth.of_le (by simp))
      hB_supp hB_herm
    have h0 : -∫ x, (frameYMEOM η V x * B x).trace = 0 := by simp [hEOM]
    rwa [h0] at hderiv

/-- Stationary action characterization for `ymAction η (potOfFrame V)` when
`ymLagrangian η (potOfFrame V)` is integrable (Eq. (22)). -/
theorem frame_ym_action_stationary_iff (η : Fin d → ℝ)
    {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ}
    (hV : ContDiff ℝ 4 V) (hIso : ∀ x, (V x)ᴴ * V x = 1)
    (hInt : Integrable (ymLagrangian η (potOfFrame V))) :
    (∀ B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ,
      ContDiff ℝ ∞ B → HasCompactSupport B → (∀ x, (B x)ᴴ = B x) →
      HasDerivAt (fun ε : ℝ ↦ ymAction η (potOfFrame (frameVariation V B ε))) 0 0) ↔
    ∀ x, frameYMEOM η V x = 0 := by
  rw [← frame_ymActionDiff_stationary_iff η hV hIso]
  refine forall_congr' fun B ↦ forall_congr' fun hB_smooth ↦
    forall_congr' fun hB_supp ↦ forall_congr' fun _ ↦ ?_
  have heq : ∀ ε : ℝ, ymAction η (potOfFrame (frameVariation V B ε)) =
      ymActionDiff η (potOfFrame (frameVariation V B ε)) (potOfFrame V) +
        ymAction η (potOfFrame V) := by
    intro ε
    have hAε_smooth : ∀ α, ContDiff ℝ 1 (potOfFrame (frameVariation V B ε) α) := fun α ↦ by
      rw [contDiff_iff_contDiffAt]
      intro x
      have hB2 : ContDiffAt ℝ 2 B x := (hB_smooth.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
      have hjoint := contDiffAt_uncurry_potOfFrame_frameVariation (k := 1) (ε₀ := ε) (x := x)
        (hV.contDiffAt.of_le (by norm_num)) hB2 α
      exact hjoint.comp x ((contDiffAt_const (c := ε)).prodMk contDiffAt_id)
    have hAV_smooth : ∀ α, ContDiff ℝ 1 (potOfFrame V α) := fun α ↦
      contDiff_iff_contDiffAt.mpr fun x ↦ contDiffAt_potOfFrame hV.contDiffAt (by norm_num) α
    have hdiff_cont : Continuous (fun x ↦
        ymLagrangian η (potOfFrame (frameVariation V B ε)) x -
          ymLagrangian η (potOfFrame V) x) :=
      (continuous_ymLagrangian η hAε_smooth).sub (continuous_ymLagrangian η hAV_smooth)
    have hdiff_supp : HasCompactSupport (fun x ↦
        ymLagrangian η (potOfFrame (frameVariation V B ε)) x -
          ymLagrangian η (potOfFrame V) x) := by
      refine HasCompactSupport.of_support_subset_isCompact hB_supp.isCompact fun x hx ↦ ?_
      by_contra hxB
      have hB0 : B =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxB
      have hV_eq : frameVariation V B ε =ᶠ[nhds x] V := hB0.mono fun y hy ↦
        frameVariation_eq_of_eq_zero hy ε
      have hA_eq : ∀ α : Fin d, potOfFrame (frameVariation V B ε) α =ᶠ[nhds x] potOfFrame V α :=
        fun α ↦ (eventually_eventually_nhds.mpr hV_eq).mono fun y hy ↦ by
          rw [potOfFrame_def, potOfFrame_def, hy.self_of_nhds,
            partialDeriv_congr_of_eventuallyEq hy α]
      have hF_eq : ∀ μ ν, fieldStrength (potOfFrame (frameVariation V B ε)) μ ν x =
          fieldStrength (potOfFrame V) μ ν x := fun μ ν ↦ by
        rw [fieldStrength_def, fieldStrength_def,
          partialDeriv_congr_of_eventuallyEq (hA_eq ν) μ,
          partialDeriv_congr_of_eventuallyEq (hA_eq μ) ν,
          (hA_eq μ).self_of_nhds, (hA_eq ν).self_of_nhds]
      exact hx (by simp [ymLagrangian_def, hF_eq])
    have hdiff_int : Integrable (fun x ↦
        ymLagrangian η (potOfFrame (frameVariation V B ε)) x -
          ymLagrangian η (potOfFrame V) x) :=
      hdiff_cont.integrable_of_hasCompactSupport hdiff_supp
    have hAε_int : Integrable (ymLagrangian η (potOfFrame (frameVariation V B ε))) := by
      have hsum : ymLagrangian η (potOfFrame (frameVariation V B ε)) =
          fun x ↦ (ymLagrangian η (potOfFrame (frameVariation V B ε)) x -
            ymLagrangian η (potOfFrame V) x) + ymLagrangian η (potOfFrame V) x := by
        funext x; ring
      rw [hsum]
      exact hdiff_int.add hInt
    rw [ymActionDiff_eq_sub η hAε_int hInt]
    ring
  simp_rw [heq]
  constructor
  · intro h; simpa only [add_sub_cancel_right] using h.sub_const (ymAction η (potOfFrame V))
  · intro h; simpa only [zero_add] using h.add_const (ymAction η (potOfFrame V))

/-- Every `C^4` frame whose associated gauge potential satisfies the Yang-Mills equations
`IsYangMillsAt η (potOfFrame V)` yields a stationary `ymActionDiff` under exponential frame
variations. -/
theorem frame_ymActionDiff_stationary_of_yangMills (η : Fin d → ℝ)
    {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ}
    (hV : ContDiff ℝ 4 V) (hYM : ∀ x, IsYangMillsAt η (potOfFrame V) x)
    (B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ)
    (hB_smooth : ContDiff ℝ ∞ B) (hB_supp : HasCompactSupport B) (hB_herm : ∀ x, (B x)ᴴ = B x) :
    HasDerivAt (fun ε : ℝ ↦
      ymActionDiff η (potOfFrame (frameVariation V B ε)) (potOfFrame V)) 0 0 := by
  have hEOM : ∀ x, frameYMEOM η V x = 0 := fun x ↦
    frameYMEOM_eq_zero_of_yangMills η (Filter.Eventually.of_forall hYM)
  have hderiv := hasDerivAt_ymActionDiff_frameVariation η hV (hB_smooth.of_le (by simp))
    hB_supp hB_herm
  have h0 : -∫ x, (frameYMEOM η V x * B x).trace = 0 := by simp [hEOM]
  rwa [h0] at hderiv

private theorem frameYMEOM_fin1_eq_zero_iff (η : Fin d → ℝ)
    {V : (Fin d → ℝ) → Matrix (Fin N) (Fin 1) ℂ} (hV : ContDiff ℝ 4 V) (x : Fin d → ℝ) :
    frameYMEOM η V x = 0 ↔
      ∑ ν : Fin d, (η ν : ℂ) •
        (maxwellDiv η (potOfFrame V) ν x • partialDeriv ν (rotatingBlade V) x) = 0 :=
  abelian_frameYMEOM_eq_zero_iff η (hV.contDiffAt.of_le (by norm_num)) fun μ ν ↦
    contDiffAt_fieldStrength (fun α ↦ contDiffAt_potOfFrame hV.contDiffAt (m := 3) (by norm_num) α)
      (by norm_num) μ ν

/-- For electromagnetism (`n = 1`), `ymActionDiff` under exponential frame variations of a `C^4`
isometric frame `V` is stationary if and only if `(∂^μ F_{μν}) ∂^ν R = 0` everywhere
(Eq. (23)). -/
theorem frame_ymActionDiff_stationary_fin1_iff (η : Fin d → ℝ)
    {V : (Fin d → ℝ) → Matrix (Fin N) (Fin 1) ℂ}
    (hV : ContDiff ℝ 4 V) (hIso : ∀ x, (V x)ᴴ * V x = 1) :
    (∀ B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ,
      ContDiff ℝ ∞ B → HasCompactSupport B → (∀ x, (B x)ᴴ = B x) →
      HasDerivAt (fun ε : ℝ ↦
        ymActionDiff η (potOfFrame (frameVariation V B ε)) (potOfFrame V)) 0 0) ↔
    ∀ x, ∑ ν : Fin d, (η ν : ℂ) •
      (maxwellDiv η (potOfFrame V) ν x • partialDeriv ν (rotatingBlade V) x) = 0 := by
  rw [frame_ymActionDiff_stationary_iff η hV hIso]
  exact forall_congr' fun x ↦ frameYMEOM_fin1_eq_zero_iff η hV x

/-- For electromagnetism (`n = 1`), when `ymLagrangian η (potOfFrame V)` is integrable,
`ymAction η (potOfFrame V)` is stationary under exponential frame variations if and only if
`(∂^μ F_{μν}) ∂^ν R = 0` everywhere (Eq. (23)). -/
theorem frame_ym_action_stationary_fin1_iff (η : Fin d → ℝ)
    {V : (Fin d → ℝ) → Matrix (Fin N) (Fin 1) ℂ}
    (hV : ContDiff ℝ 4 V) (hIso : ∀ x, (V x)ᴴ * V x = 1)
    (hInt : Integrable (ymLagrangian η (potOfFrame V))) :
    (∀ B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ,
      ContDiff ℝ ∞ B → HasCompactSupport B → (∀ x, (B x)ᴴ = B x) →
      HasDerivAt (fun ε : ℝ ↦ ymAction η (potOfFrame (frameVariation V B ε))) 0 0) ↔
    ∀ x, ∑ ν : Fin d, (η ν : ℂ) •
      (maxwellDiv η (potOfFrame V) ν x • partialDeriv ν (rotatingBlade V) x) = 0 := by
  rw [frame_ym_action_stationary_iff η hV hIso hInt]
  exact forall_congr' fun x ↦ frameYMEOM_fin1_eq_zero_iff η hV x

end FrameActionVariation

end Papers.arxiv_2210_08222.Dynamics
