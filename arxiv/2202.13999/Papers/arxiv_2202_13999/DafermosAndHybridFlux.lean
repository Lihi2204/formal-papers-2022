module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon-Christian Klein, "Using the Dafermos
   Entropy Rate Criterion in Numerical Schemes", arXiv:2202.13999,
   https://arxiv.org/abs/2202.13999, DOI: https://doi.org/10.1007/s10543-022-00927-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.TadmorEntropyFlux
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dafermos Entropy Rate Criterion and Hybrid GT / LMRGT Numerical Fluxes

Formalization of Sections 1–2 and Section 3 (Definition 1, Lemma 1, Theorem 1, Definition 2,
and Corollary 1 with counterexamples and sharp repairs) of Simon-Christian Klein, *Using the
Dafermos Entropy Rate Criterion in Numerical Schemes* (`arXiv:2202.13999v1`), built on the
finite-volume and summation-by-parts infrastructure under standard Lean axioms.

## Main declarations

- **Sections 1–2 (Dafermos entropy rate criterion & entropy balance)**:
  `totalEntropy`, `IsSystemWeakSol`, `isSystemWeakSol_zero`, `IsDafermosEntropyRateMinimizer`,
  `totalEntropy_deriv_eq_flux_diff_add_source`,
  `totalEntropy_deriv_eq_zero_of_smooth_periodic`,
  `totalEntropy_deriv_neg_of_shock_dissipation`, `dafermos_rate_le_smooth_periodic`.
- **Section 3, Definition 1 (Convex combination GT flux & entropy flux)**:
  `gtFlux`, `gtEntropyFlux`, `scalarGTFlux`, `scalarGTEntropyFlux`.
- **Section 3, Lemma 1 (Consistency & local Lipschitz continuity of `gtFlux`)**:
  `gtFlux_self`, `isConsistentFlux_gtFlux`, `gtEntropyFlux_self`, `isConsistentFlux_gtEntropyFlux`,
  `norm_gtFlux_sub_le`, `locallyLipschitz_gtFlux`, `locallyLipschitz_gtFlux_composed`.
- **Section 3, Theorem 1 (Cell-subdivision semidiscrete cell entropy inequality)**:
  `isCellEntropyDissipativePair_gtFlux`, `gtFlux_cell_entropy_ineq_same_alpha`,
  `gtFlux_cell_subdivision_split`, `gtFlux_cell_entropy_ineq`,
  `gtFlux_semidiscrete_entropy_le`, `scalarGTFlux_semidiscrete_entropy_le`.
- **Section 3, Definition 2 & Corollary 1 (LMRGT flux, counterexamples & sharp repairs)**:
  `lmrgtFlux`, `lmrgtEntropyFlux`, `lmrgtFlux_self`, `lmrgtEntropyFlux_self`,
  `lmrgtFlux_sub_zero_eq`, `lmrgtFlux_const_alpha_telescoping`,
  `lmrgtFlux_nonuniform_alpha_telescoping_counterexample`,
  `lmrgtFlux_nonuniform_alpha_telescoping_ne_counterexample`,
  `lmrgtFlux_negative_weight_entropy_counterexample`,
  `lmrgtFlux_semidiscrete_entropy_le_nonneg_weights`,
  `lmrInnerGTFlux`, `lmrInnerGTEntropyFlux`, `lmrInnerGTFlux_self`, `lmrInnerGTEntropyFlux_self`,
  `lmrInnerGTFlux_sub_pred_eq`, `lmrInnerGTFlux_cell_entropy_ineq`,
  `lmrInnerGTScheme_semidiscrete_entropy_le`.

## Source correspondence

- `pintro.tex` (Section 1): total entropy `E_u(t)` and the
  Dafermos entropy rate criterion (`IsDafermosEntropyRateMinimizer`).
- `ediss.tex` (Section 2): smooth periodic entropy conservation
  and strict entropy decay under shock dissipation.
- `gtscheme.tex` (Section 3, lines 7–205): Definition 1
  (`gtFlux`, `gtEntropyFlux`), Lemma 1 (`norm_gtFlux_sub_le`, `locallyLipschitz_gtFlux`),
  Theorem 1 (`gtFlux_cell_entropy_ineq`, `gtFlux_semidiscrete_entropy_le`),
  Definition 2 (`lmrgtFlux`), and Corollary 1 (`lmrgtEntropyFlux`).

## Formalization Notes

Two claims in Corollary 1 (`gtscheme.tex`, lines 172–205) fail as
stated in `arXiv:2202.13999v1`:
1. When $\alpha_{k-1/2} \neq \alpha_{k+1/2}$ and $p \ge 2$, the conservative flux difference
   $f^{LMRGT}_{\alpha_{k-1/2}}(k-1) - f^{LMRGT}_{\alpha_{k+1/2}}(k)$ does not telescope to
   $\sum_{r=1}^p c_p^r (f^{GT}_{\alpha_{k-1/2}}(u_{k-r}, u_k) -
   f^{GT}_{\alpha_{k+1/2}}(u_k, u_{k+r}))$,
   leaving a non-canceling interior residual
   $c_2^2(\alpha_{k-1/2}-\alpha_{k+1/2})(f^D-f^T)(u_{k-1}, u_{k+1})$
   for $p = 2$ (`lmrgtFlux_nonuniform_alpha_telescoping_counterexample`).
2. Even for constant $\alpha \equiv 1$, high-order LMR weights ($p \ge 2$) necessarily contain
   negative entries $c_p^r < 0$, which reverse the cell entropy inequality; on Burgers' equation
   with $p = 2$, $c = (4/3, -1/6)$, and stencil $(u_{-1}, u_0, u_1, u_2, u_3) = (2, 1, 1, 1, 0)$,
   the cell entropy production at $k = 1$ equals $+5/36 > 0$
   (`lmrgtFlux_negative_weight_entropy_counterexample`).
Sharp repaired semidiscrete cell entropy inequalities hold when all weights satisfy
$c_p^r \ge 0$ with uniform $\alpha$ (`lmrgtFlux_semidiscrete_entropy_le_nonneg_weights`), or for
arbitrary $p \ge 1$ and variable $\alpha_{k\pm 1/2} \in [0, 1]$ when `gtFlux` is used on the
nearest-neighbor term ($r = 1$, with $c_p^1 \ge 0$) and the entropy-conservative flux $f^T$ is
used on wider stencils $r \ge 2$ (`lmrInnerGTScheme_semidiscrete_entropy_le`).
-/

public section

open scoped NNReal Topology
open NumericalAnalysis

namespace Papers.arxiv_2202_13999

/-! ### 1. Dafermos Entropy Rate Criterion and Entropy Balance (Sections 1–2) -/

section DafermosCriterion

/-- Total mathematical entropy $E_u(t) = \int_a^b U(u(x, t))\,dx$ on $[a, b]$ at time $t$. -/
noncomputable def totalEntropy {m : ℕ} (U : (Fin m → ℝ) → ℝ)
    (u : ℝ → ℝ → Fin m → ℝ) (a b t : ℝ) : ℝ :=
  ∫ x in a..b, U (u x t)

theorem totalEntropy_def {m : ℕ} (U : (Fin m → ℝ) → ℝ)
    (u : ℝ → ℝ → Fin m → ℝ) (a b t : ℝ) :
    totalEntropy U u a b t = ∫ x in a..b, U (u x t) := by rfl

@[simp, grind =]
theorem totalEntropy_apply {m : ℕ} (U : (Fin m → ℝ) → ℝ)
    (u : ℝ → ℝ → Fin m → ℝ) (a b t : ℝ) :
    totalEntropy U u a b t = ∫ x in a..b, U (u x t) := by rfl

/-- Distributional weak solution of the 1D system of conservation laws
$\partial_t u + \partial_x f(u) = 0$ on $\mathbb{R} \times (0, \infty)$ with initial data $u_0$,
requiring local integrability of $u_0$, $u$, and $f \circ u$. -/
def IsSystemWeakSol {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (u₀ : ℝ → Fin m → ℝ) (u : ℝ → ℝ → Fin m → ℝ) : Prop :=
  MeasureTheory.LocallyIntegrable u₀ ∧
    MeasureTheory.LocallyIntegrable (Function.uncurry u) ∧
    MeasureTheory.LocallyIntegrable (fun p : ℝ × ℝ ↦ f (u p.1 p.2)) ∧
    ∀ φ : ℝ → ℝ → Fin m → ℝ,
      ContDiff ℝ 1 (Function.uncurry φ) →
      HasCompactSupport (Function.uncurry φ) →
      (∫ x : ℝ, u₀ x ⬝ᵥ φ x 0) +
        ∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ,
          (u x t ⬝ᵥ deriv (fun τ ↦ φ x τ) t + f (u x t) ⬝ᵥ deriv (fun ξ ↦ φ ξ t) x) = 0

theorem isSystemWeakSol_def {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (u₀ : ℝ → Fin m → ℝ) (u : ℝ → ℝ → Fin m → ℝ) :
    IsSystemWeakSol f u₀ u =
      (MeasureTheory.LocallyIntegrable u₀ ∧
        MeasureTheory.LocallyIntegrable (Function.uncurry u) ∧
        MeasureTheory.LocallyIntegrable (fun p : ℝ × ℝ ↦ f (u p.1 p.2)) ∧
        ∀ φ : ℝ → ℝ → Fin m → ℝ,
          ContDiff ℝ 1 (Function.uncurry φ) →
          HasCompactSupport (Function.uncurry φ) →
          (∫ x : ℝ, u₀ x ⬝ᵥ φ x 0) +
            ∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ,
              (u x t ⬝ᵥ deriv (fun τ ↦ φ x τ) t + f (u x t) ⬝ᵥ deriv (fun ξ ↦ φ ξ t) x) = 0) := by
  rfl

@[grind =]
theorem isSystemWeakSol_iff {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (u₀ : ℝ → Fin m → ℝ) (u : ℝ → ℝ → Fin m → ℝ) :
    IsSystemWeakSol f u₀ u ↔
      MeasureTheory.LocallyIntegrable u₀ ∧
        MeasureTheory.LocallyIntegrable (Function.uncurry u) ∧
        MeasureTheory.LocallyIntegrable (fun p : ℝ × ℝ ↦ f (u p.1 p.2)) ∧
        ∀ φ : ℝ → ℝ → Fin m → ℝ,
          ContDiff ℝ 1 (Function.uncurry φ) →
          HasCompactSupport (Function.uncurry φ) →
          (∫ x : ℝ, u₀ x ⬝ᵥ φ x 0) +
            ∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ,
              (u x t ⬝ᵥ deriv (fun τ ↦ φ x τ) t + f (u x t) ⬝ᵥ deriv (fun ξ ↦ φ ξ t) x) = 0 :=
  by rfl

/-- Non-vacuity witness for `IsSystemWeakSol` on the trivial zero state and flux. -/
theorem isSystemWeakSol_zero (m : ℕ) :
    IsSystemWeakSol (m := m) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) :=
  ⟨MeasureTheory.locallyIntegrable_const 0, MeasureTheory.locallyIntegrable_const 0,
    MeasureTheory.locallyIntegrable_const 0, fun _ _ _ ↦ by simp⟩

/-- Dafermos entropy rate criterion (`pintro.tex:16-23`): a weak solution $u$ with differentiable
total entropy $E_u(t)$ minimizes the time derivative $\frac{d}{dt} E_u(t)$ for all $t > 0$ among
all weak solutions $\tilde u$ with the same initial datum $u_0$ and differentiable
$E_{\tilde u}(t)$. -/
def IsDafermosEntropyRateMinimizer {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (U : (Fin m → ℝ) → ℝ) (u₀ : ℝ → Fin m → ℝ) (a b : ℝ)
    (u : ℝ → ℝ → Fin m → ℝ) : Prop :=
  IsSystemWeakSol f u₀ u ∧
    (∀ t : ℝ, 0 < t → DifferentiableAt ℝ (totalEntropy U u a b) t) ∧
    ∀ uTilde : ℝ → ℝ → Fin m → ℝ, IsSystemWeakSol f u₀ uTilde →
      ∀ t : ℝ, 0 < t → DifferentiableAt ℝ (totalEntropy U uTilde a b) t →
        deriv (totalEntropy U u a b) t ≤ deriv (totalEntropy U uTilde a b) t

theorem isDafermosEntropyRateMinimizer_def {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (U : (Fin m → ℝ) → ℝ) (u₀ : ℝ → Fin m → ℝ) (a b : ℝ)
    (u : ℝ → ℝ → Fin m → ℝ) :
    IsDafermosEntropyRateMinimizer f U u₀ a b u =
      (IsSystemWeakSol f u₀ u ∧
        (∀ t : ℝ, 0 < t → DifferentiableAt ℝ (totalEntropy U u a b) t) ∧
        ∀ uTilde : ℝ → ℝ → Fin m → ℝ, IsSystemWeakSol f u₀ uTilde →
          ∀ t : ℝ, 0 < t → DifferentiableAt ℝ (totalEntropy U uTilde a b) t →
            deriv (totalEntropy U u a b) t ≤ deriv (totalEntropy U uTilde a b) t) := by rfl

@[grind =]
theorem isDafermosEntropyRateMinimizer_iff {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (U : (Fin m → ℝ) → ℝ) (u₀ : ℝ → Fin m → ℝ) (a b : ℝ)
    (u : ℝ → ℝ → Fin m → ℝ) :
    IsDafermosEntropyRateMinimizer f U u₀ a b u ↔
      IsSystemWeakSol f u₀ u ∧
        (∀ t : ℝ, 0 < t → DifferentiableAt ℝ (totalEntropy U u a b) t) ∧
        ∀ uTilde : ℝ → ℝ → Fin m → ℝ, IsSystemWeakSol f u₀ uTilde →
          ∀ t : ℝ, 0 < t → DifferentiableAt ℝ (totalEntropy U uTilde a b) t →
            deriv (totalEntropy U u a b) t ≤ deriv (totalEntropy U uTilde a b) t := by rfl

theorem IsDafermosEntropyRateMinimizer.isWeakSol {m : ℕ} {f : (Fin m → ℝ) → (Fin m → ℝ)}
    {U : (Fin m → ℝ) → ℝ} {u₀ : ℝ → Fin m → ℝ} {a b : ℝ} {u : ℝ → ℝ → Fin m → ℝ}
    (h : IsDafermosEntropyRateMinimizer f U u₀ a b u) : IsSystemWeakSol f u₀ u := h.1

theorem IsDafermosEntropyRateMinimizer.rate_le {m : ℕ} {f : (Fin m → ℝ) → (Fin m → ℝ)}
    {U : (Fin m → ℝ) → ℝ} {u₀ : ℝ → Fin m → ℝ} {a b : ℝ} {u uTilde : ℝ → ℝ → Fin m → ℝ}
    (h : IsDafermosEntropyRateMinimizer f U u₀ a b u) (huTilde : IsSystemWeakSol f u₀ uTilde)
    {t : ℝ} (ht : 0 < t) (hdiff : DifferentiableAt ℝ (totalEntropy U uTilde a b) t) :
    deriv (totalEntropy U u a b) t ≤ deriv (totalEntropy U uTilde a b) t :=
  h.2.2 uTilde huTilde t ht hdiff

private lemma totalEntropy_hasDerivAt_of_smooth {m : ℕ}
    {U : (Fin m → ℝ) → ℝ} {u : ℝ → ℝ → Fin m → ℝ} {Ut : ℝ → ℝ → ℝ}
    {s : Set ℝ} {a b t M : ℝ} (hs : s ∈ 𝓝 t)
    (hU_cont : ∀ τ ∈ s, ContinuousOn (fun x ↦ U (u x τ)) (Set.uIcc a b))
    (hUt_meas : MeasureTheory.AEStronglyMeasurable (fun x ↦ Ut x t)
      (MeasureTheory.volume.restrict (Set.uIoc a b)))
    (hUt_bound : ∀ x ∈ Set.uIcc a b, ∀ τ ∈ s, ‖Ut x τ‖ ≤ M)
    (hUt_deriv : ∀ x ∈ Set.uIcc a b, ∀ τ ∈ s, HasDerivAt (fun τ' ↦ U (u x τ')) (Ut x τ) τ) :
    IntervalIntegrable (fun x ↦ Ut x t) MeasureTheory.volume a b ∧
      HasDerivAt (totalEntropy U u a b) (∫ x in a..b, Ut x t) t :=
  intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun τ x ↦ U (u x τ)) (F' := fun τ x ↦ Ut x τ) (bound := fun _ ↦ M) hs
    (Filter.eventually_of_mem hs fun τ hτ ↦
      ((hU_cont τ hτ).aestronglyMeasurable measurableSet_uIcc).mono_set
        Set.uIoc_subset_uIcc)
    ((hU_cont t (mem_of_mem_nhds hs)).intervalIntegrable)
    hUt_meas
    (Filter.Eventually.of_forall fun x hx τ hτ ↦ hUt_bound x (Set.uIoc_subset_uIcc hx) τ hτ)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun x hx τ hτ ↦ hUt_deriv x (Set.uIoc_subset_uIcc hx) τ hτ)

/-- Entropy balance law on $[a, b]$: when $\partial_t(U \circ u) + \partial_x(F \circ u) = \sigma$,
the rate of change of total entropy equals boundary flux inflow $F(u(a,t)) - F(u(b,t))$ plus
$\int_a^b \sigma(x, t)\,dx$. -/
theorem totalEntropy_deriv_eq_flux_diff_add_source {m : ℕ}
    {U F : (Fin m → ℝ) → ℝ} {u : ℝ → ℝ → Fin m → ℝ} {Ut σ : ℝ → ℝ → ℝ} {Fx : ℝ → ℝ}
    {s : Set ℝ} {a b t M : ℝ} (hs : s ∈ 𝓝 t)
    (hU_cont : ∀ τ ∈ s, ContinuousOn (fun x ↦ U (u x τ)) (Set.uIcc a b))
    (hUt_meas : MeasureTheory.AEStronglyMeasurable (fun x ↦ Ut x t)
      (MeasureTheory.volume.restrict (Set.uIoc a b)))
    (hUt_bound : ∀ x ∈ Set.uIcc a b, ∀ τ ∈ s, ‖Ut x τ‖ ≤ M)
    (hUt_deriv : ∀ x ∈ Set.uIcc a b, ∀ τ ∈ s, HasDerivAt (fun τ' ↦ U (u x τ')) (Ut x τ) τ)
    (hFx_deriv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun ξ ↦ F (u ξ t)) (Fx x) x)
    (hFx_int : IntervalIntegrable (fun x ↦ Fx x) MeasureTheory.volume a b)
    (hbal : ∀ x ∈ Set.uIcc a b, Ut x t + Fx x = σ x t) :
    deriv (totalEntropy U u a b) t = F (u a t) - F (u b t) + ∫ x in a..b, σ x t := by
  have hint := totalEntropy_hasDerivAt_of_smooth hs hU_cont hUt_meas hUt_bound hUt_deriv
  have hftc : ∫ x in a..b, Fx x = F (u b t) - F (u a t) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ hFx_deriv x hx) hFx_int
  have hsum : (∫ x in a..b, Ut x t) + ∫ x in a..b, Fx x = ∫ x in a..b, σ x t := by
    rw [← intervalIntegral.integral_add hint.1 hFx_int]
    exact intervalIntegral.integral_congr fun x hx ↦ hbal x hx
  have hderiv : deriv (totalEntropy U u a b) t = ∫ x in a..b, Ut x t := hint.2.deriv
  linarith

/-- Smooth periodic entropy conservation (`ediss.tex:46`): on a periodic domain $u(a, t) = u(b, t)$,
a smooth solution satisfying $\partial_t(U \circ u) + \partial_x(F \circ u) = 0$ conserves total
entropy: $\frac{d}{dt} E_u(t) = 0$. -/
theorem totalEntropy_deriv_eq_zero_of_smooth_periodic {m : ℕ}
    {U F : (Fin m → ℝ) → ℝ} {u : ℝ → ℝ → Fin m → ℝ} {Ut : ℝ → ℝ → ℝ} {Fx : ℝ → ℝ}
    {s : Set ℝ} {a b t M : ℝ} (hs : s ∈ 𝓝 t)
    (hper : u a t = u b t)
    (hU_cont : ∀ τ ∈ s, ContinuousOn (fun x ↦ U (u x τ)) (Set.uIcc a b))
    (hUt_meas : MeasureTheory.AEStronglyMeasurable (fun x ↦ Ut x t)
      (MeasureTheory.volume.restrict (Set.uIoc a b)))
    (hUt_bound : ∀ x ∈ Set.uIcc a b, ∀ τ ∈ s, ‖Ut x τ‖ ≤ M)
    (hUt_deriv : ∀ x ∈ Set.uIcc a b, ∀ τ ∈ s, HasDerivAt (fun τ' ↦ U (u x τ')) (Ut x τ) τ)
    (hFx_deriv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun ξ ↦ F (u ξ t)) (Fx x) x)
    (hFx_int : IntervalIntegrable (fun x ↦ Fx x) MeasureTheory.volume a b)
    (hcons : ∀ x ∈ Set.uIcc a b, Ut x t + Fx x = 0) :
    deriv (totalEntropy U u a b) t = 0 := by
  rw [totalEntropy_deriv_eq_flux_diff_add_source (Fx := Fx) (σ := fun _ _ ↦ 0) hs hU_cont hUt_meas
    hUt_bound hUt_deriv hFx_deriv hFx_int hcons, hper]
  simp

/-- Strict total entropy decay under shock dissipation (`pintro.tex:21-23`, `ediss.tex:46, 64`):
on a periodic domain $u(a, t) = u(b, t)$ ($a \le b$), if $\sigma \le 0$ on $[a, b]$ and
$\sigma < 0$ on a nondegenerate subinterval $[c, d] \subseteq [a, b]$ ($c < d$), then
$\frac{d}{dt} E_u(t) < 0$. -/
theorem totalEntropy_deriv_neg_of_shock_dissipation {m : ℕ}
    {U F : (Fin m → ℝ) → ℝ} {u : ℝ → ℝ → Fin m → ℝ} {Ut σ : ℝ → ℝ → ℝ} {Fx : ℝ → ℝ}
    {s : Set ℝ} {a b c d t M : ℝ} (hs : s ∈ 𝓝 t) (hab : a ≤ b)
    (hper : u a t = u b t)
    (hU_cont : ∀ τ ∈ s, ContinuousOn (fun x ↦ U (u x τ)) (Set.uIcc a b))
    (hUt_meas : MeasureTheory.AEStronglyMeasurable (fun x ↦ Ut x t)
      (MeasureTheory.volume.restrict (Set.uIoc a b)))
    (hUt_bound : ∀ x ∈ Set.uIcc a b, ∀ τ ∈ s, ‖Ut x τ‖ ≤ M)
    (hUt_deriv : ∀ x ∈ Set.uIcc a b, ∀ τ ∈ s, HasDerivAt (fun τ' ↦ U (u x τ')) (Ut x τ) τ)
    (hFx_deriv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun ξ ↦ F (u ξ t)) (Fx x) x)
    (hFx_int : IntervalIntegrable (fun x ↦ Fx x) MeasureTheory.volume a b)
    (hbal : ∀ x ∈ Set.uIcc a b, Ut x t + Fx x = σ x t)
    (hσ_cont : ContinuousOn (fun x ↦ σ x t) (Set.Icc a b))
    (hσ_nonpos : ∀ x ∈ Set.Icc a b, σ x t ≤ 0)
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (hσ_neg : ∀ x ∈ Set.Icc c d, σ x t < 0) :
    deriv (totalEntropy U u a b) t < 0 := by
  rw [totalEntropy_deriv_eq_flux_diff_add_source (Fx := Fx) hs hU_cont hUt_meas hUt_bound hUt_deriv
    hFx_deriv hFx_int hbal, hper, sub_self, zero_add]
  have hneg_cont : ContinuousOn (fun x ↦ -σ x t) (Set.Icc a b) := hσ_cont.neg
  have hneg_int : IntervalIntegrable (fun x ↦ -σ x t) MeasureTheory.volume a b :=
    hneg_cont.intervalIntegrable_of_Icc hab
  have had : a ≤ d := hac.trans hcd.le
  have hcb : c ≤ b := hcd.le.trans hdb
  have hac_int : IntervalIntegrable (fun x ↦ -σ x t) MeasureTheory.volume a c :=
    hneg_int.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hac hcb))
  have hcd_int : IntervalIntegrable (fun x ↦ -σ x t) MeasureTheory.volume c d :=
    hneg_int.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hac hcb)
      (Set.mem_uIcc_of_le had hdb))
  have hdb_int : IntervalIntegrable (fun x ↦ -σ x t) MeasureTheory.volume d b :=
    hneg_int.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le had hdb))
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hcd.le)
    (hneg_cont.mono (Set.Icc_subset_Icc hac hdb))
  have hm_pos : 0 < (-σ x₀ t) * (d - c) :=
    mul_pos (neg_pos.mpr (hσ_neg x₀ hx₀)) (sub_pos.mpr hcd)
  have hcd_le : (-σ x₀ t) * (d - c) ≤ ∫ x in c..d, (-σ x t) := by
    have hmono := intervalIntegral.integral_mono_on hcd.le intervalIntegrable_const hcd_int
      fun x hx ↦ hmin hx
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hmono
    exact hmono
  have hac_nn : 0 ≤ ∫ x in a..c, (-σ x t) :=
    intervalIntegral.integral_nonneg hac fun x hx ↦
      neg_nonneg.mpr (hσ_nonpos x ⟨hx.1, hx.2.trans hcb⟩)
  have hdb_nn : 0 ≤ ∫ x in d..b, (-σ x t) :=
    intervalIntegral.integral_nonneg hdb fun x hx ↦
      neg_nonneg.mpr (hσ_nonpos x ⟨had.trans hx.1, hx.2⟩)
  have hsplit : ∫ x in a..b, (-σ x t) =
      ((∫ x in a..c, (-σ x t)) + ∫ x in c..d, (-σ x t)) + ∫ x in d..b, (-σ x t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hac_int hcd_int,
      intervalIntegral.integral_add_adjacent_intervals (hac_int.trans hcd_int) hdb_int]
  rw [intervalIntegral.integral_neg] at hsplit
  linarith

/-- Any Dafermos entropy-rate minimizer $u$ sharing initial data with a smooth periodic
entropy-conservative solution $\tilde u$ has nonpositive entropy production rate
$\frac{d}{dt} E_u(t) \le 0$ for all $t > 0$. -/
theorem dafermos_rate_le_smooth_periodic {m : ℕ}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {U F : (Fin m → ℝ) → ℝ}
    {u₀ : ℝ → Fin m → ℝ} {u uTilde : ℝ → ℝ → Fin m → ℝ} {Ut : ℝ → ℝ → ℝ} {Fx : ℝ → ℝ}
    {s : Set ℝ} {a b t M : ℝ} (ht : 0 < t) (hs : s ∈ 𝓝 t)
    (hdaf : IsDafermosEntropyRateMinimizer f U u₀ a b u)
    (huTilde_weak : IsSystemWeakSol f u₀ uTilde)
    (hper : uTilde a t = uTilde b t)
    (hU_cont : ∀ τ ∈ s, ContinuousOn (fun x ↦ U (uTilde x τ)) (Set.uIcc a b))
    (hUt_meas : MeasureTheory.AEStronglyMeasurable (fun x ↦ Ut x t)
      (MeasureTheory.volume.restrict (Set.uIoc a b)))
    (hUt_bound : ∀ x ∈ Set.uIcc a b, ∀ τ ∈ s, ‖Ut x τ‖ ≤ M)
    (hUt_deriv : ∀ x ∈ Set.uIcc a b, ∀ τ ∈ s, HasDerivAt (fun τ' ↦ U (uTilde x τ')) (Ut x τ) τ)
    (hFx_deriv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun ξ ↦ F (uTilde ξ t)) (Fx x) x)
    (hFx_int : IntervalIntegrable (fun x ↦ Fx x) MeasureTheory.volume a b)
    (hcons : ∀ x ∈ Set.uIcc a b, Ut x t + Fx x = 0) :
    deriv (totalEntropy U u a b) t ≤ 0 := by
  have hdiff : DifferentiableAt ℝ (totalEntropy U uTilde a b) t :=
    (totalEntropy_hasDerivAt_of_smooth hs hU_cont hUt_meas hUt_bound hUt_deriv).2.differentiableAt
  have hle := hdaf.rate_le huTilde_weak ht hdiff
  rw [totalEntropy_deriv_eq_zero_of_smooth_periodic hs hper hU_cont hUt_meas hUt_bound hUt_deriv
    hFx_deriv hFx_int hcons] at hle
  exact hle

end DafermosCriterion

/-! ### 2. Convex Combination GT Numerical Flux (Definition 1, Lemma 1, Theorem 1) -/

section HybridGTFlux

/-- Convex combination numerical flux $f^{GT}_\alpha(u_L, u_R) = \alpha f^D(u_L, u_R) +
(1 - \alpha) f^{EC}(u_L, u_R)$ (`gtscheme.tex:7–14`). -/
def gtFlux {m : ℕ} (fD fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (α : ℝ) (uL uR : Fin m → ℝ) : Fin m → ℝ :=
  α • fD uL uR + (1 - α) • fEC uL uR

theorem gtFlux_def {m : ℕ} (fD fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (α : ℝ) (uL uR : Fin m → ℝ) :
    gtFlux fD fEC α uL uR = α • fD uL uR + (1 - α) • fEC uL uR := by rfl

@[simp, grind =]
theorem gtFlux_apply {m : ℕ} (fD fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (α : ℝ) (uL uR : Fin m → ℝ) :
    gtFlux fD fEC α uL uR = α • fD uL uR + (1 - α) • fEC uL uR := by rfl

/-- Convex combination numerical entropy flux $F^{GT}_\alpha(u_L, u_R) = \alpha F^D(u_L, u_R) +
(1 - \alpha) F^{EC}(u_L, u_R)$ (`gtscheme.tex:59`). -/
def gtEntropyFlux {m : ℕ} (FD FEC : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (α : ℝ) (uL uR : Fin m → ℝ) : ℝ :=
  α * FD uL uR + (1 - α) * FEC uL uR

theorem gtEntropyFlux_def {m : ℕ} (FD FEC : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (α : ℝ) (uL uR : Fin m → ℝ) :
    gtEntropyFlux FD FEC α uL uR = α * FD uL uR + (1 - α) * FEC uL uR := by rfl

@[simp, grind =]
theorem gtEntropyFlux_apply {m : ℕ} (FD FEC : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (α : ℝ) (uL uR : Fin m → ℝ) :
    gtEntropyFlux FD FEC α uL uR = α * FD uL uR + (1 - α) * FEC uL uR := by rfl

/-- Scalar convex combination numerical flux
$\alpha f^D(u_L, u_R) + (1 - \alpha) f^{EC}(u_L, u_R)$. -/
def scalarGTFlux (fD fEC : ℝ → ℝ → ℝ) (α uL uR : ℝ) : ℝ :=
  α * fD uL uR + (1 - α) * fEC uL uR

theorem scalarGTFlux_def (fD fEC : ℝ → ℝ → ℝ) (α uL uR : ℝ) :
    scalarGTFlux fD fEC α uL uR = α * fD uL uR + (1 - α) * fEC uL uR := by rfl

@[simp, grind =]
theorem scalarGTFlux_apply (fD fEC : ℝ → ℝ → ℝ) (α uL uR : ℝ) :
    scalarGTFlux fD fEC α uL uR = α * fD uL uR + (1 - α) * fEC uL uR := by rfl

/-- Scalar convex combination numerical entropy flux
$\alpha F^D(u_L, u_R) + (1 - \alpha) F^{EC}(u_L, u_R)$. -/
def scalarGTEntropyFlux (FD FEC : ℝ → ℝ → ℝ) (α uL uR : ℝ) : ℝ :=
  α * FD uL uR + (1 - α) * FEC uL uR

theorem scalarGTEntropyFlux_def (FD FEC : ℝ → ℝ → ℝ) (α uL uR : ℝ) :
    scalarGTEntropyFlux FD FEC α uL uR = α * FD uL uR + (1 - α) * FEC uL uR := by rfl

@[simp, grind =]
theorem scalarGTEntropyFlux_apply (FD FEC : ℝ → ℝ → ℝ) (α uL uR : ℝ) :
    scalarGTEntropyFlux FD FEC α uL uR = α * FD uL uR + (1 - α) * FEC uL uR := by rfl

/-- Consistency of `gtFlux` on the diagonal (`gtscheme.tex:21`). -/
theorem gtFlux_self {m : ℕ} {f : (Fin m → ℝ) → (Fin m → ℝ)}
    {fD fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {u : Fin m → ℝ} (hD : fD u u = f u) (hEC : fEC u u = f u) (α : ℝ) :
    gtFlux fD fEC α u u = f u := by
  rw [gtFlux_apply, hD, hEC, ← add_smul, add_sub_cancel, one_smul]

/-- `gtFlux` preserves `SummationByParts.IsConsistentFlux` on any state set `Ω`. -/
theorem isConsistentFlux_gtFlux {m : ℕ} {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)}
    {fD fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hD : SummationByParts.IsConsistentFlux Ω f fD)
    (hEC : SummationByParts.IsConsistentFlux Ω f fEC) (α : ℝ) :
    SummationByParts.IsConsistentFlux Ω f (gtFlux fD fEC α) := by
  rw [SummationByParts.isConsistentFlux_iff]
  exact fun u hu ↦ gtFlux_self (hD.apply hu) (hEC.apply hu) α

/-- Consistency of `gtEntropyFlux` on the diagonal (`gtscheme.tex:105`). -/
theorem gtEntropyFlux_self {m : ℕ} {F : (Fin m → ℝ) → ℝ}
    {FD FEC : (Fin m → ℝ) → (Fin m → ℝ) → ℝ}
    {u : Fin m → ℝ} (hD : FD u u = F u) (hEC : FEC u u = F u) (α : ℝ) :
    gtEntropyFlux FD FEC α u u = F u := by
  rw [gtEntropyFlux_apply, hD, hEC]; ring

/-- `gtEntropyFlux` preserves `SummationByParts.IsConsistentFlux` on any state set `Ω`. -/
theorem isConsistentFlux_gtEntropyFlux {m : ℕ} {Ω : Set (Fin m → ℝ)}
    {F : (Fin m → ℝ) → ℝ} {FD FEC : (Fin m → ℝ) → (Fin m → ℝ) → ℝ}
    (hD : SummationByParts.IsConsistentFlux Ω F FD)
    (hEC : SummationByParts.IsConsistentFlux Ω F FEC) (α : ℝ) :
    SummationByParts.IsConsistentFlux Ω F (gtEntropyFlux FD FEC α) := by
  rw [SummationByParts.isConsistentFlux_iff]
  exact fun u hu ↦ gtEntropyFlux_self (hD.apply hu) (hEC.apply hu) α

/-- Quantitative Lipschitz estimate of Lemma 1 (`gtscheme.tex:37–43`):
$\|f^{GT}_\alpha(a) - f^{GT}_\beta(b)\| \le
|\alpha - \beta|(M_D + M_{EC}) + (L_D + L_{EC})\|a - b\|$
for $\beta \in [0, 1]$. -/
theorem norm_gtFlux_sub_le {m : ℕ}
    {fD fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {α β MD MEC LD LEC : ℝ} {a b : (Fin m → ℝ) × (Fin m → ℝ)}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hMD : ‖fD a.1 a.2‖ ≤ MD) (hMEC : ‖fEC a.1 a.2‖ ≤ MEC)
    (hLD : ‖fD a.1 a.2 - fD b.1 b.2‖ ≤ LD * ‖a - b‖)
    (hLEC : ‖fEC a.1 a.2 - fEC b.1 b.2‖ ≤ LEC * ‖a - b‖) :
    ‖gtFlux fD fEC α a.1 a.2 - gtFlux fD fEC β b.1 b.2‖ ≤
      |α - β| * (MD + MEC) + (LD + LEC) * ‖a - b‖ := by
  have hid : gtFlux fD fEC α a.1 a.2 - gtFlux fD fEC β b.1 b.2 =
      ((α - β) • fD a.1 a.2 + β • (fD a.1 a.2 - fD b.1 b.2)) +
        ((β - α) • fEC a.1 a.2 + (1 - β) • (fEC a.1 a.2 - fEC b.1 b.2)) := by
    simp only [gtFlux_apply, sub_smul, smul_sub]
    abel
  rw [hid]
  have h1 : ‖(α - β) • fD a.1 a.2‖ ≤ |α - β| * MD := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hMD (abs_nonneg _)
  have h2 : ‖β • (fD a.1 a.2 - fD b.1 b.2)‖ ≤ LD * ‖a - b‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ0]
    exact (mul_le_mul_of_nonneg_left hLD hβ0).trans
      (mul_le_of_le_one_left ((norm_nonneg _).trans hLD) hβ1)
  have h3 : ‖(β - α) • fEC a.1 a.2‖ ≤ |α - β| * MEC := by
    rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hMEC (abs_nonneg _)
  have h4 : ‖(1 - β) • (fEC a.1 a.2 - fEC b.1 b.2)‖ ≤ LEC * ‖a - b‖ := by
    have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h1β]
    exact (mul_le_mul_of_nonneg_left hLEC h1β).trans
      (mul_le_of_le_one_left ((norm_nonneg _).trans hLEC) (by linarith))
  calc
    ‖((α - β) • fD a.1 a.2 + β • (fD a.1 a.2 - fD b.1 b.2)) +
        ((β - α) • fEC a.1 a.2 + (1 - β) • (fEC a.1 a.2 - fEC b.1 b.2))‖
      ≤ (‖(α - β) • fD a.1 a.2‖ + ‖β • (fD a.1 a.2 - fD b.1 b.2)‖) +
          (‖(β - α) • fEC a.1 a.2‖ + ‖(1 - β) • (fEC a.1 a.2 - fEC b.1 b.2)‖) :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ (|α - β| * MD + LD * ‖a - b‖) + (|α - β| * MEC + LEC * ‖a - b‖) :=
        add_le_add (add_le_add h1 h2) (add_le_add h3 h4)
    _ = |α - β| * (MD + MEC) + (LD + LEC) * ‖a - b‖ := by ring

private lemma norm_gtFlux_sub_le_general {m : ℕ}
    {fD fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {α β B B1 MD MEC LD LEC : ℝ} {a b : (Fin m → ℝ) × (Fin m → ℝ)}
    (hB : |β| ≤ B) (hB1 : |1 - β| ≤ B1)
    (hMD : ‖fD a.1 a.2‖ ≤ MD) (hMEC : ‖fEC a.1 a.2‖ ≤ MEC)
    (hLD : ‖fD a.1 a.2 - fD b.1 b.2‖ ≤ LD * ‖a - b‖)
    (hLEC : ‖fEC a.1 a.2 - fEC b.1 b.2‖ ≤ LEC * ‖a - b‖) :
    ‖gtFlux fD fEC α a.1 a.2 - gtFlux fD fEC β b.1 b.2‖ ≤
      |α - β| * (MD + MEC) + (B * LD + B1 * LEC) * ‖a - b‖ := by
  have hid : gtFlux fD fEC α a.1 a.2 - gtFlux fD fEC β b.1 b.2 =
      ((α - β) • fD a.1 a.2 + β • (fD a.1 a.2 - fD b.1 b.2)) +
        ((β - α) • fEC a.1 a.2 + (1 - β) • (fEC a.1 a.2 - fEC b.1 b.2)) := by
    simp only [gtFlux_apply, sub_smul, smul_sub]
    abel
  rw [hid]
  have h1 : ‖(α - β) • fD a.1 a.2‖ ≤ |α - β| * MD := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hMD (abs_nonneg _)
  have h2 : ‖β • (fD a.1 a.2 - fD b.1 b.2)‖ ≤ (B * LD) * ‖a - b‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |β| * ‖fD a.1 a.2 - fD b.1 b.2‖ ≤ B * (LD * ‖a - b‖) :=
        mul_le_mul hB hLD (norm_nonneg _) ((abs_nonneg _).trans hB)
      _ = (B * LD) * ‖a - b‖ := by ring
  have h3 : ‖(β - α) • fEC a.1 a.2‖ ≤ |α - β| * MEC := by
    rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hMEC (abs_nonneg _)
  have h4 : ‖(1 - β) • (fEC a.1 a.2 - fEC b.1 b.2)‖ ≤ (B1 * LEC) * ‖a - b‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |1 - β| * ‖fEC a.1 a.2 - fEC b.1 b.2‖ ≤ B1 * (LEC * ‖a - b‖) :=
        mul_le_mul hB1 hLEC (norm_nonneg _) ((abs_nonneg _).trans hB1)
      _ = (B1 * LEC) * ‖a - b‖ := by ring
  calc
    ‖((α - β) • fD a.1 a.2 + β • (fD a.1 a.2 - fD b.1 b.2)) +
        ((β - α) • fEC a.1 a.2 + (1 - β) • (fEC a.1 a.2 - fEC b.1 b.2))‖
      ≤ (‖(α - β) • fD a.1 a.2‖ + ‖β • (fD a.1 a.2 - fD b.1 b.2)‖) +
          (‖(β - α) • fEC a.1 a.2‖ + ‖(1 - β) • (fEC a.1 a.2 - fEC b.1 b.2)‖) :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ (|α - β| * MD + (B * LD) * ‖a - b‖) + (|α - β| * MEC + (B1 * LEC) * ‖a - b‖) :=
        add_le_add (add_le_add h1 h2) (add_le_add h3 h4)
    _ = |α - β| * (MD + MEC) + (B * LD + B1 * LEC) * ‖a - b‖ := by ring

/-- Joint local Lipschitz continuity of `(α, uL, uR) ↦ gtFlux fD fEC α uL uR` whenever
`fD` and `fEC` are locally Lipschitz on pairs (`gtscheme.tex:35`). -/
theorem locallyLipschitz_gtFlux {m : ℕ}
    {fD fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hfD : LocallyLipschitz (Function.uncurry fD))
    (hfEC : LocallyLipschitz (Function.uncurry fEC)) :
    LocallyLipschitz (fun q : ℝ × ((Fin m → ℝ) × (Fin m → ℝ)) ↦
      gtFlux fD fEC q.1 q.2.1 q.2.2) := by
  intro q₀
  rcases hfD q₀.2 with ⟨LD, sD, hsD, hLD⟩
  rcases hfEC q₀.2 with ⟨LEC, sEC, hsEC, hLEC⟩
  obtain ⟨rD, hrD, hsD_ball⟩ := Metric.mem_nhds_iff.mp hsD
  obtain ⟨rEC, hrEC, hsEC_ball⟩ := Metric.mem_nhds_iff.mp hsEC
  have hLD_ball : LipschitzOnWith LD (Function.uncurry fD) (Metric.ball q₀.2 rD) :=
    hLD.mono hsD_ball
  have hLEC_ball : LipschitzOnWith LEC (Function.uncurry fEC) (Metric.ball q₀.2 rEC) :=
    hLEC.mono hsEC_ball
  let r : ℝ := min rD rEC
  have hr : 0 < r := lt_min hrD hrEC
  let MD : ℝ := ‖fD q₀.2.1 q₀.2.2‖ + (LD : ℝ) * r
  let MEC : ℝ := ‖fEC q₀.2.1 q₀.2.2‖ + (LEC : ℝ) * r
  have hMD_nn : 0 ≤ MD := add_nonneg (norm_nonneg _) (mul_nonneg LD.2 hr.le)
  have hMEC_nn : 0 ≤ MEC := add_nonneg (norm_nonneg _) (mul_nonneg LEC.2 hr.le)
  have hK_nn : 0 ≤ (MD + MEC) + ((|q₀.1| + r) * (LD : ℝ) + (|q₀.1| + r + 1) * (LEC : ℝ)) := by
    positivity
  refine ⟨Real.toNNReal ((MD + MEC) + ((|q₀.1| + r) * (LD : ℝ) + (|q₀.1| + r + 1) * (LEC : ℝ))),
    Metric.ball q₀ r, Metric.ball_mem_nhds q₀ hr, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul, Real.coe_toNNReal _ hK_nn]
  intro p hp q hq
  rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hp hq
  have hp2 : p.2 ∈ Metric.ball q₀.2 rD :=
    Metric.mem_ball.mpr ((le_max_right _ _).trans_lt (hp.trans_le (min_le_left _ _)))
  have hq2 : q.2 ∈ Metric.ball q₀.2 rD :=
    Metric.mem_ball.mpr ((le_max_right _ _).trans_lt (hq.trans_le (min_le_left _ _)))
  have hp2' : p.2 ∈ Metric.ball q₀.2 rEC :=
    Metric.mem_ball.mpr ((le_max_right _ _).trans_lt (hp.trans_le (min_le_right _ _)))
  have hq2' : q.2 ∈ Metric.ball q₀.2 rEC :=
    Metric.mem_ball.mpr ((le_max_right _ _).trans_lt (hq.trans_le (min_le_right _ _)))
  have hD_pq : ‖fD p.2.1 p.2.2 - fD q.2.1 q.2.2‖ ≤ (LD : ℝ) * ‖p.2 - q.2‖ := by
    have h := hLD_ball.dist_le_mul p.2 hp2 q.2 hq2
    rwa [dist_eq_norm, dist_eq_norm] at h
  have hEC_pq : ‖fEC p.2.1 p.2.2 - fEC q.2.1 q.2.2‖ ≤ (LEC : ℝ) * ‖p.2 - q.2‖ := by
    have h := hLEC_ball.dist_le_mul p.2 hp2' q.2 hq2'
    rwa [dist_eq_norm, dist_eq_norm] at h
  have hD_p0 : ‖fD p.2.1 p.2.2‖ ≤ MD := by
    have h0 := hLD_ball.dist_le_mul p.2 hp2 q₀.2 (Metric.mem_ball_self hrD)
    rw [dist_eq_norm, dist_eq_norm] at h0
    have hnorm0 : ‖p.2 - q₀.2‖ ≤ r := (le_max_right _ _).trans hp.le
    calc
      ‖fD p.2.1 p.2.2‖ ≤ ‖fD q₀.2.1 q₀.2.2‖ + ‖fD p.2.1 p.2.2 - fD q₀.2.1 q₀.2.2‖ :=
        norm_le_insert' _ _
      _ ≤ ‖fD q₀.2.1 q₀.2.2‖ + (LD : ℝ) * ‖p.2 - q₀.2‖ := add_le_add_right h0 _
      _ ≤ ‖fD q₀.2.1 q₀.2.2‖ + (LD : ℝ) * r :=
        add_le_add_right (mul_le_mul_of_nonneg_left hnorm0 LD.2) _
      _ = MD := rfl
  have hEC_p0 : ‖fEC p.2.1 p.2.2‖ ≤ MEC := by
    have h0 := hLEC_ball.dist_le_mul p.2 hp2' q₀.2 (Metric.mem_ball_self hrEC)
    rw [dist_eq_norm, dist_eq_norm] at h0
    have hnorm0 : ‖p.2 - q₀.2‖ ≤ r := (le_max_right _ _).trans hp.le
    calc
      ‖fEC p.2.1 p.2.2‖ ≤ ‖fEC q₀.2.1 q₀.2.2‖ + ‖fEC p.2.1 p.2.2 - fEC q₀.2.1 q₀.2.2‖ :=
        norm_le_insert' _ _
      _ ≤ ‖fEC q₀.2.1 q₀.2.2‖ + (LEC : ℝ) * ‖p.2 - q₀.2‖ := add_le_add_right h0 _
      _ ≤ ‖fEC q₀.2.1 q₀.2.2‖ + (LEC : ℝ) * r :=
        add_le_add_right (mul_le_mul_of_nonneg_left hnorm0 LEC.2) _
      _ = MEC := rfl
  have hq1_abs : |q.1| ≤ |q₀.1| + r := by
    have hq1_r : |q.1 - q₀.1| ≤ r := (le_max_left _ _).trans hq.le
    calc
      |q.1| = |(q.1 - q₀.1) + q₀.1| := by ring_nf
      _ ≤ |q.1 - q₀.1| + |q₀.1| := abs_add_le _ _
      _ ≤ r + |q₀.1| := add_le_add_left hq1_r _
      _ = |q₀.1| + r := add_comm _ _
  have h1q_abs : |1 - q.1| ≤ |q₀.1| + r + 1 := by
    calc
      |1 - q.1| ≤ |1| + |q.1| := abs_sub _ _
      _ ≤ 1 + (|q₀.1| + r) := by rw [abs_one]; linarith
      _ = |q₀.1| + r + 1 := by ring
  have hd1 : |p.1 - q.1| ≤ dist p q := by
    rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
  have hd2 : ‖p.2 - q.2‖ ≤ dist p q := by
    rw [Prod.dist_eq, dist_eq_norm]; exact le_max_right _ _
  have hgen := norm_gtFlux_sub_le_general (α := p.1) hq1_abs h1q_abs hD_p0 hEC_p0 hD_pq hEC_pq
  have hB_nn : 0 ≤ (|q₀.1| + r) * (LD : ℝ) + (|q₀.1| + r + 1) * (LEC : ℝ) := by positivity
  rw [dist_eq_norm]
  calc
    ‖gtFlux fD fEC p.1 p.2.1 p.2.2 - gtFlux fD fEC q.1 q.2.1 q.2.2‖
      ≤ |p.1 - q.1| * (MD + MEC) +
          ((|q₀.1| + r) * (LD : ℝ) + (|q₀.1| + r + 1) * (LEC : ℝ)) * ‖p.2 - q.2‖ := hgen
    _ ≤ dist p q * (MD + MEC) +
          ((|q₀.1| + r) * (LD : ℝ) + (|q₀.1| + r + 1) * (LEC : ℝ)) * dist p q :=
        add_le_add (mul_le_mul_of_nonneg_right hd1 (add_nonneg hMD_nn hMEC_nn))
          (mul_le_mul_of_nonneg_left hd2 hB_nn)
    _ = ((MD + MEC) + ((|q₀.1| + r) * (LD : ℝ) + (|q₀.1| + r + 1) * (LEC : ℝ))) * dist p q := by
        rw [mul_comm (dist p q) (MD + MEC), ← add_mul]

/-- Composition of `gtFlux` with any locally Lipschitz predictor `α : X → ℝ` and locally
Lipschitz state maps `uL, uR : X → Fin m → ℝ` is locally Lipschitz (`gtscheme.tex:49`). -/
theorem locallyLipschitz_gtFlux_composed {X : Type*} [PseudoMetricSpace X] {m : ℕ}
    {fD fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hfD : LocallyLipschitz (Function.uncurry fD))
    (hfEC : LocallyLipschitz (Function.uncurry fEC))
    {α : X → ℝ} {uL uR : X → Fin m → ℝ}
    (hα : LocallyLipschitz α) (huL : LocallyLipschitz uL) (huR : LocallyLipschitz uR) :
    LocallyLipschitz (fun x : X ↦ gtFlux fD fEC (α x) (uL x) (uR x)) := by
  intro x₀
  rcases locallyLipschitz_gtFlux hfD hfEC (α x₀, (uL x₀, uR x₀)) with ⟨Kg, sg, hsg, hKg⟩
  rcases hα x₀ with ⟨Kα, sα, hsα, hKα⟩
  rcases huL x₀ with ⟨KL, sL, hsL, hKL⟩
  rcases huR x₀ with ⟨KR, sR, hsR, hKR⟩
  let g : X → ℝ × ((Fin m → ℝ) × (Fin m → ℝ)) := fun x ↦ (α x, (uL x, uR x))
  have hg_cont : ContinuousAt g x₀ :=
    hα.continuous.continuousAt.prodMk
      (huL.continuous.continuousAt.prodMk huR.continuous.continuousAt)
  refine ⟨Kg * max Kα (max KL KR),
    (g ⁻¹' sg) ∩ (sα ∩ (sL ∩ sR)),
    Filter.inter_mem (hg_cont.preimage_mem_nhds hsg)
      (Filter.inter_mem hsα (Filter.inter_mem hsL hsR)), ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have h1 := hKg.dist_le_mul (g x) hx.1 (g y) hy.1
  have hd_prod : dist (g x) (g y) ≤ (max Kα (max KL KR) : ℝ) * dist x y := by
    simp only [g, Prod.dist_eq, max_le_iff]
    exact ⟨(hKα.dist_le_mul x hx.2.1 y hy.2.1).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left Kα (max KL KR)) dist_nonneg),
      (hKL.dist_le_mul x hx.2.2.1 y hy.2.2.1).trans
        (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (le_max_left KL KR).trans (le_max_right Kα _)) dist_nonneg),
      (hKR.dist_le_mul x hx.2.2.2 y hy.2.2.2).trans
        (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (le_max_right KL KR).trans (le_max_right Kα _)) dist_nonneg)⟩
  push_cast
  calc
    dist (gtFlux fD fEC (α x) (uL x) (uR x)) (gtFlux fD fEC (α y) (uL y) (uR y))
      ≤ (Kg : ℝ) * dist (g x) (g y) := h1
    _ ≤ (Kg : ℝ) * ((max Kα (max KL KR) : ℝ) * dist x y) :=
        mul_le_mul_of_nonneg_left hd_prod Kg.2
    _ = (Kg : ℝ) * (max Kα (max KL KR) : ℝ) * dist x y := by ring

/-- For constant $\alpha \in [0, 1]$, `(gtFlux fD fEC α, gtEntropyFlux FD FT α)` is a
cell-entropy-dissipative pair (`gtscheme.tex:81–88`). -/
theorem isCellEntropyDissipativePair_gtFlux {m : ℕ} {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ} {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fD fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {FD : (Fin m → ℝ) → (Fin m → ℝ) → ℝ}
    (hD : FiniteVolume.IsCellEntropyDissipativePair Ω f F w fD FD)
    (hEC : SummationByParts.IsEntropyConservativeFlux Ω f F w fEC)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    FiniteVolume.IsCellEntropyDissipativePair Ω f F w
      (gtFlux fD fEC α)
      (gtEntropyFlux FD (FiniteVolume.tadmorNumericalEntropyFlux f F w fEC) α) := by
  let FT := FiniteVolume.tadmorNumericalEntropyFlux f F w fEC
  refine ⟨isConsistentFlux_gtFlux hD.isConsistent hEC.isConsistent α,
    fun u hu ↦ gtEntropyFlux_self (hD.entropyFlux_self hu)
      (FiniteVolume.tadmorNumericalEntropyFlux_self_of_isConsistentFlux hEC.isConsistent hu) α,
    fun uL huL uM huM uR huR ↦ ?_⟩
  have hsplit : gtFlux fD fEC α uL uM - gtFlux fD fEC α uM uR =
      α • (fD uL uM - fD uM uR) + (1 - α) • (fEC uL uM - fEC uM uR) := by
    simp only [gtFlux_apply, smul_sub]
    abel
  rw [hsplit, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    gtEntropyFlux_apply, gtEntropyFlux_apply]
  have hdiss : α * (w uM ⬝ᵥ (fD uL uM - fD uM uR)) ≤ α * (FD uL uM - FD uM uR) :=
    mul_le_mul_of_nonneg_left (hD.cell_ineq huL huM huR) hα0
  have hec_eq : w uM ⬝ᵥ (fEC uL uM - fEC uM uR) = FT uL uM - FT uM uR :=
    FiniteVolume.tadmorNumericalEntropyFlux_three_point_of_ec hEC huL huM huR
  rw [hec_eq]
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  linarith

/-- Semidiscrete cell entropy inequality in the uniform-weight case
$\alpha_{k-1/2} = \alpha_{k+1/2}$ (`gtscheme.tex:81–88`). -/
theorem gtFlux_cell_entropy_ineq_same_alpha {m : ℕ} {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ} {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fD fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {FD : (Fin m → ℝ) → (Fin m → ℝ) → ℝ}
    (hD : FiniteVolume.IsCellEntropyDissipativePair Ω f F w fD FD)
    (hEC : SummationByParts.IsEntropyConservativeFlux Ω f F w fEC)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {uL uM uR : Fin m → ℝ} (huL : uL ∈ Ω) (huM : uM ∈ Ω) (huR : uR ∈ Ω) :
    w uM ⬝ᵥ (gtFlux fD fEC α uL uM - gtFlux fD fEC α uM uR) ≤
      gtEntropyFlux FD (FiniteVolume.tadmorNumericalEntropyFlux f F w fEC) α uL uM -
        gtEntropyFlux FD (FiniteVolume.tadmorNumericalEntropyFlux f F w fEC) α uM uR :=
  (isCellEntropyDissipativePair_gtFlux hD hEC hα0 hα1).cell_ineq huL huM huR

/-- Cell-subdivision algebraic splitting (`gtscheme.tex:99–102`):
by consistency $f^{GT}_\alpha(u_M, u_M) = f(u_M)$, the cell flux difference splits into the average
of left and right half-cell flux differences. -/
theorem gtFlux_cell_subdivision_split {m : ℕ}
    {f : (Fin m → ℝ) → (Fin m → ℝ)}
    {fD fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {uM : Fin m → ℝ} (hD : fD uM uM = f uM) (hEC : fEC uM uM = f uM)
    (αL αR dx : ℝ) (uL uR : Fin m → ℝ) :
    dx⁻¹ • (gtFlux fD fEC αL uL uM - gtFlux fD fEC αR uM uR) =
      (1 / 2 : ℝ) • ((dx / 2)⁻¹ • (gtFlux fD fEC αL uL uM - gtFlux fD fEC αL uM uM) +
        (dx / 2)⁻¹ • (gtFlux fD fEC αR uM uM - gtFlux fD fEC αR uM uR)) := by
  rw [gtFlux_self hD hEC αL, gtFlux_self hD hEC αR]
  ext i
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  field_simp
  ring

/-- Theorem 1 (`gtscheme.tex:52–118`): for arbitrary cell-interface weights
$\alpha_{k-1/2}, \alpha_{k+1/2} \in [0, 1]$ and $\Delta x > 0$, the GT flux satisfies the
semidiscrete cell entropy inequality via half-cell subdivision. -/
theorem gtFlux_cell_entropy_ineq {m : ℕ} {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ} {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fD fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {FD : (Fin m → ℝ) → (Fin m → ℝ) → ℝ}
    (hD : FiniteVolume.IsCellEntropyDissipativePair Ω f F w fD FD)
    (hEC : SummationByParts.IsEntropyConservativeFlux Ω f F w fEC)
    {αL αR : ℝ} (hαL0 : 0 ≤ αL) (hαL1 : αL ≤ 1) (hαR0 : 0 ≤ αR) (hαR1 : αR ≤ 1)
    {uL uM uR : Fin m → ℝ} (huL : uL ∈ Ω) (huM : uM ∈ Ω) (huR : uR ∈ Ω)
    {dx : ℝ} (hdx : 0 < dx) :
    w uM ⬝ᵥ (dx⁻¹ • (gtFlux fD fEC αL uL uM - gtFlux fD fEC αR uM uR)) ≤
      (gtEntropyFlux FD (FiniteVolume.tadmorNumericalEntropyFlux f F w fEC) αL uL uM -
        gtEntropyFlux FD (FiniteVolume.tadmorNumericalEntropyFlux f F w fEC) αR uM uR) / dx := by
  let FT := FiniteVolume.tadmorNumericalEntropyFlux f F w fEC
  have hL_pair := isCellEntropyDissipativePair_gtFlux hD hEC hαL0 hαL1
  have hR_pair := isCellEntropyDissipativePair_gtFlux hD hEC hαR0 hαR1
  have hhalfL := hL_pair.halfCell_right huL huM
  have hhalfR := hR_pair.halfCell_left huM huR
  rw [gtFlux_cell_subdivision_split (hD.isConsistent.apply huM) (hEC.isConsistent.apply huM)
    αL αR dx uL uR, dotProduct_smul, smul_eq_mul, dotProduct_add]
  have hdivL : w uM ⬝ᵥ ((dx / 2)⁻¹ • (gtFlux fD fEC αL uL uM - gtFlux fD fEC αL uM uM)) ≤
      (gtEntropyFlux FD FT αL uL uM - F uM) / (dx / 2) := by
    rw [dotProduct_smul, smul_eq_mul,
      gtFlux_self (hD.isConsistent.apply huM) (hEC.isConsistent.apply huM) αL, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right hhalfL (half_pos hdx).le
  have hdivR : w uM ⬝ᵥ ((dx / 2)⁻¹ • (gtFlux fD fEC αR uM uM - gtFlux fD fEC αR uM uR)) ≤
      (F uM - gtEntropyFlux FD FT αR uM uR) / (dx / 2) := by
    rw [dotProduct_smul, smul_eq_mul,
      gtFlux_self (hD.isConsistent.apply huM) (hEC.isConsistent.apply huM) αR, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right hhalfR (half_pos hdx).le
  have hcomb : (1 / 2 : ℝ) * ((gtEntropyFlux FD FT αL uL uM - F uM) / (dx / 2) +
      (F uM - gtEntropyFlux FD FT αR uM uR) / (dx / 2)) =
      (gtEntropyFlux FD FT αL uL uM - gtEntropyFlux FD FT αR uM uR) / dx := by
    field_simp [hdx.ne']
    ring
  linarith

/-- Chain-rule semidiscrete entropy inequality (`gtscheme.tex:55`) for any differentiable
semidiscrete trajectory $u_k(t)$ driven by `gtFlux`. -/
theorem gtFlux_semidiscrete_entropy_le {m : ℕ} {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {U F : (Fin m → ℝ) → ℝ} {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fD fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {FD : (Fin m → ℝ) → (Fin m → ℝ) → ℝ}
    (hD : FiniteVolume.IsCellEntropyDissipativePair Ω f F w fD FD)
    (hEC : SummationByParts.IsEntropyConservativeFlux Ω f F w fEC)
    {u : ℤ → ℝ → Fin m → ℝ} {k : ℤ} {t dx αL αR : ℝ}
    (hdx : 0 < dx) (hαL0 : 0 ≤ αL) (hαL1 : αL ≤ 1) (hαR0 : 0 ≤ αR) (hαR1 : αR ≤ 1)
    (huL : u (k - 1) t ∈ Ω) (huM : u k t ∈ Ω) (huR : u (k + 1) t ∈ Ω)
    (hU_deriv : HasFDerivAt U
      (∑ i : Fin m,
        w (u k t) i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i)
      (u k t))
    (hu_ode : HasDerivAt (fun τ ↦ u k τ)
      (dx⁻¹ • (gtFlux fD fEC αL (u (k - 1) t) (u k t) -
        gtFlux fD fEC αR (u k t) (u (k + 1) t))) t) :
    deriv (fun τ ↦ U (u k τ)) t ≤
      (gtEntropyFlux FD (FiniteVolume.tadmorNumericalEntropyFlux f F w fEC) αL
        (u (k - 1) t) (u k t) -
       gtEntropyFlux FD (FiniteVolume.tadmorNumericalEntropyFlux f F w fEC) αR
        (u k t) (u (k + 1) t)) / dx := by
  have hcomp := hU_deriv.comp_hasDerivAt t hu_ode
  have hdot : (∑ i : Fin m,
        w (u k t) i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i)
      (dx⁻¹ • (gtFlux fD fEC αL (u (k - 1) t) (u k t) -
        gtFlux fD fEC αR (u k t) (u (k + 1) t))) =
      w (u k t) ⬝ᵥ (dx⁻¹ • (gtFlux fD fEC αL (u (k - 1) t) (u k t) -
        gtFlux fD fEC αR (u k t) (u (k + 1) t))) := by
    simp [sum_apply, dotProduct, Finset.mul_sum, mul_left_comm]
  exact hcomp.deriv.trans_le
    (hdot ▸ gtFlux_cell_entropy_ineq hD hEC hαL0 hαL1 hαR0 hαR1 huL huM huR hdx)

/-- Scalar specialization of `gtFlux_semidiscrete_entropy_le` for Osher's Godunov flux and a
scalar entropy-conservative flux `fEC`. -/
theorem scalarGTFlux_semidiscrete_entropy_le {f0 U0 F0 : ℝ → ℝ} {fEC : ℝ → ℝ → ℝ}
    (hf0 : Differentiable ℝ f0) (hU0 : Differentiable ℝ U0)
    (hU0_deriv : Differentiable ℝ (deriv U0))
    (hU0_conv : ∀ s, 0 ≤ deriv (deriv U0) s)
    (hF0 : ∀ s, HasDerivAt F0 (deriv U0 s * deriv f0 s) s)
    (hEC_self : ∀ u, fEC u u = f0 u)
    (hEC_symm : ∀ uL uR, fEC uL uR = fEC uR uL)
    (hEC : ∀ uL uR, (deriv U0 uR - deriv U0 uL) * fEC uL uR =
      (deriv U0 uR * f0 uR - F0 uR) - (deriv U0 uL * f0 uL - F0 uL))
    {u : ℤ → ℝ → ℝ} {k : ℤ} {t dx αL αR : ℝ}
    (hdx : 0 < dx) (hαL0 : 0 ≤ αL) (hαL1 : αL ≤ 1) (hαR0 : 0 ≤ αR) (hαR1 : αR ≤ 1)
    (hu_ode : HasDerivAt (fun τ ↦ u k τ)
      ((scalarGTFlux (FiniteVolume.godunovFlux f0) fEC αL (u (k - 1) t) (u k t) -
        scalarGTFlux (FiniteVolume.godunovFlux f0) fEC αR (u k t) (u (k + 1) t)) / dx) t) :
    let FT := fun a b ↦
      ((deriv U0 a + deriv U0 b) * fEC a b + F0 a + F0 b -
        deriv U0 a * f0 a - deriv U0 b * f0 b) / 2
    deriv (fun τ ↦ U0 (u k τ)) t ≤
      (scalarGTEntropyFlux (FiniteVolume.godunovEntropyFlux f0 F0) FT αL
        (u (k - 1) t) (u k t) -
       scalarGTEntropyFlux (FiniteVolume.godunovEntropyFlux f0 F0) FT αR
        (u k t) (u (k + 1) t)) / dx := by
  intro FT
  have hD1 : FiniteVolume.IsCellEntropyDissipativePair (Set.univ : Set (Fin 1 → ℝ))
      (fun v _ ↦ f0 (v 0)) (fun v ↦ F0 (v 0)) (fun v _ ↦ deriv U0 (v 0))
      (fun vL vR _ ↦ FiniteVolume.godunovFlux f0 (vL 0) (vR 0))
      (fun vL vR ↦ FiniteVolume.godunovEntropyFlux f0 F0 (vL 0) (vR 0)) :=
    FiniteVolume.isCellEntropyDissipativePair_scalarGodunov Set.univ hf0
      hU0_deriv hU0_conv hF0
  have hEC1 : SummationByParts.IsEntropyConservativeFlux (Set.univ : Set (Fin 1 → ℝ))
      (fun v _ ↦ f0 (v 0)) (fun v ↦ F0 (v 0)) (fun v _ ↦ deriv U0 (v 0))
      (fun vL vR _ ↦ fEC (vL 0) (vR 0)) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [SummationByParts.isConsistentFlux_iff]; intro v _; ext _; simp [hEC_self]
    · rw [SummationByParts.isSymmetricFlux_iff]; intro vL _ vR _; ext _; simp [hEC_symm]
    · intro vL _ vR _
      simp only [dotProduct, Fin.sum_univ_one, SummationByParts.fluxPotential_apply, Pi.sub_apply]
      linarith [hEC (vL 0) (vR 0)]
  let u1 : ℤ → ℝ → Fin 1 → ℝ := fun j τ _ ↦ u j τ
  have hU_deriv : HasFDerivAt (fun v : Fin 1 → ℝ ↦ U0 (v 0))
      (∑ i : Fin 1,
        deriv U0 (u1 k t i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) i)
      (u1 k t) := by
    have hcomp := (hU0.differentiableAt.hasDerivAt).comp_hasFDerivAt (u1 k t)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).hasFDerivAt
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
    simp
  have hu1_ode : HasDerivAt (fun τ ↦ u1 k τ)
      (dx⁻¹ • (gtFlux (fun vL vR _ ↦ FiniteVolume.godunovFlux f0 (vL 0) (vR 0))
          (fun vL vR _ ↦ fEC (vL 0) (vR 0)) αL (u1 (k - 1) t) (u1 k t) -
        gtFlux (fun vL vR _ ↦ FiniteVolume.godunovFlux f0 (vL 0) (vR 0))
          (fun vL vR _ ↦ fEC (vL 0) (vR 0)) αR (u1 k t) (u1 (k + 1) t))) t := by
    let L1 : ℝ →L[ℝ] (Fin 1 → ℝ) :=
      ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ
    have hrew : dx⁻¹ • (gtFlux (fun vL vR _ ↦ FiniteVolume.godunovFlux f0 (vL 0) (vR 0))
          (fun vL vR _ ↦ fEC (vL 0) (vR 0)) αL (u1 (k - 1) t) (u1 k t) -
        gtFlux (fun vL vR _ ↦ FiniteVolume.godunovFlux f0 (vL 0) (vR 0))
          (fun vL vR _ ↦ fEC (vL 0) (vR 0)) αR (u1 k t) (u1 (k + 1) t)) =
        L1 ((scalarGTFlux (FiniteVolume.godunovFlux f0) fEC αL (u (k - 1) t) (u k t) -
          scalarGTFlux (FiniteVolume.godunovFlux f0) fEC αR (u k t) (u (k + 1) t)) / dx) := by
      ext i
      simp [L1, u1, gtFlux_apply, scalarGTFlux_apply, div_eq_inv_mul]
    rw [hrew]
    exact L1.hasFDerivAt.comp_hasDerivAt t hu_ode
  have hmain := gtFlux_semidiscrete_entropy_le hD1 hEC1 hdx hαL0 hαL1 hαR0 hαR1
    (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) hU_deriv hu1_ode
  simpa [u1, FT, scalarGTEntropyFlux_apply, gtEntropyFlux_apply,
    FiniteVolume.tadmorNumericalEntropyFlux_apply, dotProduct, Fin.sum_univ_one] using hmain

end HybridGTFlux

/-! ### 3. High-Order LMRGT Flux and Corollary 1 Repairs (Definition 2, Corollary 1) -/

section HighOrderLMRGT

/-- High-order LMRGT numerical flux of order $2p$ (`gtscheme.tex:155–160`). -/
def lmrgtFlux {m : ℕ} (p : ℕ) (c : Fin p → ℝ)
    (fD fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (α : ℝ) (u : ℤ → Fin m → ℝ) (k : ℤ) : Fin m → ℝ :=
  FiniteVolume.lmrFlux p c (gtFlux fD fEC α) u k

theorem lmrgtFlux_def {m : ℕ} (p : ℕ) (c : Fin p → ℝ)
    (fD fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (α : ℝ) (u : ℤ → Fin m → ℝ) (k : ℤ) :
    lmrgtFlux p c fD fEC α u k = FiniteVolume.lmrFlux p c (gtFlux fD fEC α) u k := by rfl

@[simp, grind =]
theorem lmrgtFlux_apply {m : ℕ} (p : ℕ) (c : Fin p → ℝ)
    (fD fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (α : ℝ) (u : ℤ → Fin m → ℝ) (k : ℤ) :
    lmrgtFlux p c fD fEC α u k = FiniteVolume.lmrFlux p c (gtFlux fD fEC α) u k := by rfl

/-- High-order LMRGT numerical entropy flux (`gtscheme.tex:186`). -/
def lmrgtEntropyFlux {m : ℕ} (p : ℕ) (c : Fin p → ℝ)
    (FD FT : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (α : ℝ) (u : ℤ → Fin m → ℝ) (k : ℤ) : ℝ :=
  FiniteVolume.lmrFlux p c (gtEntropyFlux FD FT α) u k

theorem lmrgtEntropyFlux_def {m : ℕ} (p : ℕ) (c : Fin p → ℝ)
    (FD FT : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (α : ℝ) (u : ℤ → Fin m → ℝ) (k : ℤ) :
    lmrgtEntropyFlux p c FD FT α u k =
      FiniteVolume.lmrFlux p c (gtEntropyFlux FD FT α) u k := by rfl

@[simp, grind =]
theorem lmrgtEntropyFlux_apply {m : ℕ} (p : ℕ) (c : Fin p → ℝ)
    (FD FT : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (α : ℝ) (u : ℤ → Fin m → ℝ) (k : ℤ) :
    lmrgtEntropyFlux p c FD FT α u k =
      FiniteVolume.lmrFlux p c (gtEntropyFlux FD FT α) u k := by rfl

/-- Consistency of `lmrgtFlux` on constant states when $\sum_{r=1}^p r c_p^r = 1$. -/
theorem lmrgtFlux_self {m : ℕ} {p : ℕ} {c : Fin p → ℝ}
    (hc : ∑ r : Fin p, ((r.1 + 1 : ℕ) : ℝ) * c r = 1)
    {f : (Fin m → ℝ) → (Fin m → ℝ)}
    {fD fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {a : Fin m → ℝ} (hD : fD a a = f a) (hEC : fEC a a = f a) (α : ℝ) (k : ℤ) :
    lmrgtFlux p c fD fEC α (fun _ ↦ a) k = f a := by
  rw [lmrgtFlux_apply, FiniteVolume.lmrFlux_const hc, gtFlux_self hD hEC α]

/-- Consistency of `lmrgtEntropyFlux` on constant states when $\sum_{r=1}^p r c_p^r = 1$. -/
theorem lmrgtEntropyFlux_self {m : ℕ} {p : ℕ} {c : Fin p → ℝ}
    (hc : ∑ r : Fin p, ((r.1 + 1 : ℕ) : ℝ) * c r = 1)
    {F : (Fin m → ℝ) → ℝ}
    {FD FEC : (Fin m → ℝ) → (Fin m → ℝ) → ℝ}
    {a : Fin m → ℝ} (hD : FD a a = F a) (hEC : FEC a a = F a) (α : ℝ) (k : ℤ) :
    lmrgtEntropyFlux p c FD FEC α (fun _ ↦ a) k = F a := by
  rw [lmrgtEntropyFlux_apply, FiniteVolume.lmrFlux_const hc, gtEntropyFlux_self hD hEC α]

/-- Exact perturbation expansion (`gtscheme.tex:163–168`):
$f^{LMRGT}_\alpha - f^{LMRGT}_0 = \alpha \sum_{r=1}^p c_p^r \sum_{s=0}^{r-1}(f^D - f^{EC})$. -/
theorem lmrgtFlux_sub_zero_eq {m : ℕ} (p : ℕ) (c : Fin p → ℝ)
    (fD fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (α : ℝ) (u : ℤ → Fin m → ℝ) (k : ℤ) :
    lmrgtFlux p c fD fEC α u k - lmrgtFlux p c fD fEC 0 u k =
      α • ∑ r : Fin p, c r • ∑ s ∈ Finset.range (r.1 + 1),
        (fD (u (k - (s : ℤ))) (u (k - (s : ℤ) + ((r.1 : ℤ) + 1))) -
          fEC (u (k - (s : ℤ))) (u (k - (s : ℤ) + ((r.1 : ℤ) + 1)))) := by
  simp only [lmrgtFlux_apply, FiniteVolume.lmrFlux_def, ← Finset.sum_sub_distrib, ← smul_sub,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [smul_comm α (c r)]
  congr 1
  ext i
  simp only [gtFlux_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Exact telescoping of `lmrgtFlux` when $\alpha_{k-1/2} = \alpha_{k+1/2} = \alpha$. -/
theorem lmrgtFlux_const_alpha_telescoping {m : ℕ} (p : ℕ) (c : Fin p → ℝ)
    (fD fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (α : ℝ) (u : ℤ → Fin m → ℝ) (k : ℤ) :
    lmrgtFlux p c fD fEC α u (k - 1) - lmrgtFlux p c fD fEC α u k =
      ∑ r : Fin p, c r • (gtFlux fD fEC α (u (k - ((r.1 : ℤ) + 1))) (u k) -
        gtFlux fD fEC α (u k) (u (k + ((r.1 : ℤ) + 1)))) :=
  FiniteVolume.lmrFlux_sub_pred_eq p c (gtFlux fD fEC α) u k

/-- Counterexample 1 (`gtscheme.tex:176–177`): for $p = 2$ and $\alpha_L \neq \alpha_R$,
the conservative difference `lmrgtFlux 2 c fD fEC αL u (k - 1) - lmrgtFlux 2 c fD fEC αR u k`
differs from the paper's telescoped sum by the non-canceling interior residual
`(c 1 * (αL - αR)) • (fD (u (k - 1)) (u (k + 1)) - fEC (u (k - 1)) (u (k + 1)))`. -/
theorem lmrgtFlux_nonuniform_alpha_telescoping_counterexample {m : ℕ} (c : Fin 2 → ℝ)
    (fD fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (αL αR : ℝ) (u : ℤ → Fin m → ℝ) (k : ℤ) :
    (lmrgtFlux 2 c fD fEC αL u (k - 1) - lmrgtFlux 2 c fD fEC αR u k) -
      (∑ r : Fin 2, c r • (gtFlux fD fEC αL (u (k - ((r.1 : ℤ) + 1))) (u k) -
        gtFlux fD fEC αR (u k) (u (k + ((r.1 : ℤ) + 1))))) =
      (c 1 * (αL - αR)) •
        (fD (u (k - 1)) (u (k + 1)) - fEC (u (k - 1)) (u (k + 1))) := by
  simp only [lmrgtFlux_apply, FiniteVolume.lmrFlux_def, Fin.sum_univ_two, Fin.val_zero,
    Fin.val_one, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    sub_zero, zero_add]
  have hk1 : k - 1 + 1 = k := by ring
  have hk2 : k - 1 + (1 + 1) = k + 1 := by ring
  have hk3 : k - 1 - 1 = k - 2 := by ring
  have hk4 : k - 2 + (1 + 1) = k := by ring
  have hk5 : k - (1 + 1) = k - 2 := by ring
  have hk6 : k + (1 + 1) = k + 2 := by ring
  rw [hk1, hk2, hk3, hk4, hk5, hk6]
  have hdiff : gtFlux fD fEC αL (u (k - 1)) (u (k + 1)) -
      gtFlux fD fEC αR (u (k - 1)) (u (k + 1)) =
      (αL - αR) • (fD (u (k - 1)) (u (k + 1)) - fEC (u (k - 1)) (u (k + 1))) := by
    simp only [gtFlux_apply, sub_smul, smul_sub]
    abel
  rw [mul_smul, ← hdiff]
  simp only [smul_add, smul_sub]
  abel

/-- Concrete Burgers counterexample to non-uniform-`α` telescoping (`gtscheme.tex:176–177`):
with `p = 2`, `c = lmrCoeffs2`, `αL = 1`, `αR = 1 / 2` (both in `(0, 1]`), `u (-1) = ![2]`, and
`u 1 = ![0]`, the telescoping residual at `k = 0` is `-1 / 9 ≠ 0`. -/
theorem lmrgtFlux_nonuniform_alpha_telescoping_ne_counterexample :
    let fB : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    let fD : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
      fun uL uR _ ↦ FiniteVolume.godunovFlux fB (uL 0) (uR 0)
    let fEC : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
      fun uL uR _ ↦ ((uL 0) ^ 2 + (uL 0) * (uR 0) + (uR 0) ^ 2) / 6
    let u : ℤ → Fin 1 → ℝ := fun j ↦ if j ≤ 0 then ![2] else ![0]
    lmrgtFlux 2 FiniteVolume.lmrCoeffs2 fD fEC 1 u (-1) -
        lmrgtFlux 2 FiniteVolume.lmrCoeffs2 fD fEC (1 / 2) u 0 ≠
      ∑ r : Fin 2, FiniteVolume.lmrCoeffs2 r •
        (gtFlux fD fEC 1 (u (0 - ((r.1 : ℤ) + 1))) (u 0) -
          gtFlux fD fEC (1 / 2) (u 0) (u (0 + ((r.1 : ℤ) + 1)))) := by
  intro fB fD fEC u heq
  have hres := lmrgtFlux_nonuniform_alpha_telescoping_counterexample
    FiniteVolume.lmrCoeffs2 fD fEC 1 (1 / 2) u 0
  rw [show (0 : ℤ) - 1 = -1 by rfl, show (0 : ℤ) + 1 = 1 by rfl, heq, sub_self] at hres
  have h0 := congrFun hres.symm 0
  have hum1 : u (-1) = ![2] := by simp [u]
  have hu1 : u 1 = ![0] := by simp [u]
  have h20 : FiniteVolume.godunovFlux fB 2 0 = 2 := by
    dsimp [fB]; exact FiniteVolume.godunovFlux_half_sq_two_zero
  simp only [FiniteVolume.lmrCoeffs2_def, Matrix.cons_val_one, Matrix.cons_val_zero,
    Pi.smul_apply, smul_eq_mul, Pi.sub_apply, fD, fEC, hum1, hu1, h20] at h0
  norm_num at h0

/-- Counterexample 2 (`gtscheme.tex:180–203`): even for constant $\alpha = 1$, negative
high-order LMR weights ($c_2^2 = -1/6$) reverse the cell entropy inequality. On Burgers' equation
with $p = 2$, $c = (4/3, -1/6)$, and stencil $(u_{-1}, u_0, u_1, u_2, u_3) = (2, 1, 1, 1, 0)$, the
cell entropy production at $k = 1$ exceeds the entropy flux difference by $+5 / 36 > 0$. -/
theorem lmrgtFlux_negative_weight_entropy_counterexample :
    let fB : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    let FB : ℝ → ℝ := fun x ↦ x ^ 3 / 3
    let fD : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
      fun uL uR _ ↦ FiniteVolume.godunovFlux fB (uL 0) (uR 0)
    let FD : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ :=
      fun uL uR ↦ FiniteVolume.godunovEntropyFlux fB FB (uL 0) (uR 0)
    let u : ℤ → Fin 1 → ℝ := fun j ↦
      if j = -1 then ![2] else if j = 3 then ![0] else ![1]
    let w : (Fin 1 → ℝ) → (Fin 1 → ℝ) := id
    (w (u 1) ⬝ᵥ (lmrgtFlux 2 FiniteVolume.lmrCoeffs2 fD fD 1 u 0 -
        lmrgtFlux 2 FiniteVolume.lmrCoeffs2 fD fD 1 u 1)) -
      (lmrgtEntropyFlux 2 FiniteVolume.lmrCoeffs2 FD FD 1 u 0 -
        lmrgtEntropyFlux 2 FiniteVolume.lmrCoeffs2 FD FD 1 u 1) = 5 / 36 ∧
      0 < (w (u 1) ⬝ᵥ (lmrgtFlux 2 FiniteVolume.lmrCoeffs2 fD fD 1 u 0 -
          lmrgtFlux 2 FiniteVolume.lmrCoeffs2 fD fD 1 u 1)) -
        (lmrgtEntropyFlux 2 FiniteVolume.lmrCoeffs2 FD FD 1 u 0 -
          lmrgtEntropyFlux 2 FiniteVolume.lmrCoeffs2 FD FD 1 u 1) := by
  intro fB FB fD FD u w
  have hfB_cont : Continuous fB := by fun_prop
  have h11 : FiniteVolume.godunovFlux fB 1 1 = 1 / 2 := by
    rw [FiniteVolume.godunovFlux_self]; dsimp [fB]; norm_num
  have h10 : FiniteVolume.godunovFlux fB 1 0 = 1 / 2 := by
    dsimp [fB]; rw [FiniteVolume.godunovFlux_half_sq]; norm_num
  have h21 : FiniteVolume.godunovFlux fB 2 1 = 2 := by
    dsimp [fB]; rw [FiniteVolume.godunovFlux_half_sq]; norm_num
  have hE11 : FiniteVolume.godunovEntropyFlux fB FB 1 1 = 1 / 3 := by
    rw [FiniteVolume.godunovEntropyFlux_self]; dsimp [FB]; norm_num
  have hE10 : FiniteVolume.godunovEntropyFlux fB FB 1 0 = 1 / 3 := by
    have hst : FiniteVolume.godunovInterfaceState fB 1 0 = 1 := by
      have hmem := FiniteVolume.godunovInterfaceState_mem_uIcc fB 1 0
      rw [Set.uIcc_of_ge zero_le_one] at hmem
      have happ := FiniteVolume.apply_godunovInterfaceState_eq_godunovFlux
        hfB_cont.continuousOn (uL := 1) (uR := 0)
      rw [h10] at happ; dsimp [fB] at happ
      nlinarith [hmem.1, hmem.2]
    rw [FiniteVolume.godunovEntropyFlux_def, hst]; dsimp [FB]; norm_num
  have hE21 : FiniteVolume.godunovEntropyFlux fB FB 2 1 = 8 / 3 := by
    have hst : FiniteVolume.godunovInterfaceState fB 2 1 = 2 := by
      have hmem := FiniteVolume.godunovInterfaceState_mem_uIcc fB 2 1
      rw [Set.uIcc_of_ge (by norm_num)] at hmem
      have happ := FiniteVolume.apply_godunovInterfaceState_eq_godunovFlux
        hfB_cont.continuousOn (uL := 2) (uR := 1)
      rw [h21] at happ; dsimp [fB] at happ
      nlinarith [hmem.1, hmem.2]
    rw [FiniteVolume.godunovEntropyFlux_def, hst]; dsimp [FB]; norm_num
  have hval : (w (u 1) ⬝ᵥ (lmrgtFlux 2 FiniteVolume.lmrCoeffs2 fD fD 1 u 0 -
      lmrgtFlux 2 FiniteVolume.lmrCoeffs2 fD fD 1 u 1)) -
      (lmrgtEntropyFlux 2 FiniteVolume.lmrCoeffs2 FD FD 1 u 0 -
      lmrgtEntropyFlux 2 FiniteVolume.lmrCoeffs2 FD FD 1 u 1) = 5 / 36 := by
    simp only [lmrgtFlux_apply, lmrgtEntropyFlux_apply, FiniteVolume.lmrFlux_def,
      FiniteVolume.lmrCoeffs2_def, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      Finset.sum_range_succ, Nat.cast_zero, Nat.cast_one,
      dotProduct, Fin.sum_univ_one, w, id_eq]
    have hu_m1 : u (-1) = ![2] := by simp [u]
    have hu_0 : u 0 = ![1] := by simp [u]
    have hu_1 : u 1 = ![1] := by simp [u]
    have hu_2 : u 2 = ![1] := by simp [u]
    have hu_3 : u 3 = ![0] := by simp [u]
    norm_num [hu_m1, hu_0, hu_1, hu_2, hu_3, fD, FD, h11, h10, h21, hE11, hE10, hE21,
      gtFlux_apply, gtEntropyFlux_apply]
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Sharp repair 1 for Corollary 1 (`gtscheme.tex:180–203`): when $\alpha_{k-1/2} = \alpha_{k+1/2} =
\alpha \in [0, 1]$ and all weights satisfy $c_p^r \ge 0$, `lmrgtFlux` satisfies the semidiscrete
cell entropy inequality. -/
theorem lmrgtFlux_semidiscrete_entropy_le_nonneg_weights {m : ℕ} {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ} {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fD fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {FD : (Fin m → ℝ) → (Fin m → ℝ) → ℝ}
    (hD : FiniteVolume.IsCellEntropyDissipativePair Ω f F w fD FD)
    (hEC : SummationByParts.IsEntropyConservativeFlux Ω f F w fEC)
    {p : ℕ} {c : Fin p → ℝ} (hc : ∀ r : Fin p, 0 ≤ c r)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {u : ℤ → Fin m → ℝ} (hu : ∀ j : ℤ, u j ∈ Ω) (k : ℤ) :
    w (u k) ⬝ᵥ (lmrgtFlux p c fD fEC α u (k - 1) - lmrgtFlux p c fD fEC α u k) ≤
      lmrgtEntropyFlux p c FD (FiniteVolume.tadmorNumericalEntropyFlux f F w fEC) α u (k - 1) -
        lmrgtEntropyFlux p c FD (FiniteVolume.tadmorNumericalEntropyFlux f F w fEC) α u k := by
  let FT := FiniteVolume.tadmorNumericalEntropyFlux f F w fEC
  rw [lmrgtFlux_const_alpha_telescoping, lmrgtEntropyFlux_apply, lmrgtEntropyFlux_apply,
    FiniteVolume.lmrFlux_sub_pred_eq, dotProduct_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  rw [dotProduct_smul, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (gtFlux_cell_entropy_ineq_same_alpha hD hEC hα0 hα1 (hu _) (hu k) (hu _)) (hc r)

/-- Repaired high-order LMRGT numerical flux (`lmrInnerGTFlux`): applies `gtFlux` on the
nearest-neighbor stencil ($r = 1$) and the entropy-conservative flux $f^{EC}$ on wide stencils
($r \ge 2$). -/
def lmrInnerGTFlux {m : ℕ} (p : ℕ) (c : Fin p → ℝ)
    (fD fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (α : ℝ) (u : ℤ → Fin m → ℝ) (k : ℤ) : Fin m → ℝ :=
  ∑ r : Fin p, c r •
    ∑ s ∈ Finset.range (r.1 + 1),
      (if r.1 = 0 then gtFlux fD fEC α else fEC)
        (u (k - (s : ℤ))) (u (k - (s : ℤ) + ((r.1 : ℤ) + 1)))

theorem lmrInnerGTFlux_def {m : ℕ} (p : ℕ) (c : Fin p → ℝ)
    (fD fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (α : ℝ) (u : ℤ → Fin m → ℝ) (k : ℤ) :
    lmrInnerGTFlux p c fD fEC α u k =
      ∑ r : Fin p, c r • ∑ s ∈ Finset.range (r.1 + 1),
        (if r.1 = 0 then gtFlux fD fEC α else fEC)
          (u (k - (s : ℤ))) (u (k - (s : ℤ) + ((r.1 : ℤ) + 1))) := by rfl

@[simp, grind =]
theorem lmrInnerGTFlux_apply {m : ℕ} (p : ℕ) (c : Fin p → ℝ)
    (fD fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (α : ℝ) (u : ℤ → Fin m → ℝ) (k : ℤ) :
    lmrInnerGTFlux p c fD fEC α u k =
      ∑ r : Fin p, c r • ∑ s ∈ Finset.range (r.1 + 1),
        (if r.1 = 0 then gtFlux fD fEC α else fEC)
          (u (k - (s : ℤ))) (u (k - (s : ℤ) + ((r.1 : ℤ) + 1))) := by rfl

/-- Repaired high-order LMRGT numerical entropy flux paired with `lmrInnerGTFlux`. -/
def lmrInnerGTEntropyFlux {m : ℕ} (p : ℕ) (c : Fin p → ℝ)
    (FD FT : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (α : ℝ) (u : ℤ → Fin m → ℝ) (k : ℤ) : ℝ :=
  ∑ r : Fin p, c r *
    ∑ s ∈ Finset.range (r.1 + 1),
      (if r.1 = 0 then gtEntropyFlux FD FT α else FT)
        (u (k - (s : ℤ))) (u (k - (s : ℤ) + ((r.1 : ℤ) + 1)))

theorem lmrInnerGTEntropyFlux_def {m : ℕ} (p : ℕ) (c : Fin p → ℝ)
    (FD FT : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (α : ℝ) (u : ℤ → Fin m → ℝ) (k : ℤ) :
    lmrInnerGTEntropyFlux p c FD FT α u k =
      ∑ r : Fin p, c r * ∑ s ∈ Finset.range (r.1 + 1),
        (if r.1 = 0 then gtEntropyFlux FD FT α else FT)
          (u (k - (s : ℤ))) (u (k - (s : ℤ) + ((r.1 : ℤ) + 1))) := by rfl

@[simp, grind =]
theorem lmrInnerGTEntropyFlux_apply {m : ℕ} (p : ℕ) (c : Fin p → ℝ)
    (FD FT : (Fin m → ℝ) → (Fin m → ℝ) → ℝ)
    (α : ℝ) (u : ℤ → Fin m → ℝ) (k : ℤ) :
    lmrInnerGTEntropyFlux p c FD FT α u k =
      ∑ r : Fin p, c r * ∑ s ∈ Finset.range (r.1 + 1),
        (if r.1 = 0 then gtEntropyFlux FD FT α else FT)
          (u (k - (s : ℤ))) (u (k - (s : ℤ) + ((r.1 : ℤ) + 1))) := by rfl

/-- Consistency of `lmrInnerGTFlux` on constant states when $\sum_{r=1}^p r c_p^r = 1$. -/
theorem lmrInnerGTFlux_self {m : ℕ} {p : ℕ} {c : Fin p → ℝ}
    (hc : ∑ r : Fin p, ((r.1 + 1 : ℕ) : ℝ) * c r = 1)
    {f : (Fin m → ℝ) → (Fin m → ℝ)}
    {fD fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {a : Fin m → ℝ} (hD : fD a a = f a) (hEC : fEC a a = f a) (α : ℝ) (k : ℤ) :
    lmrInnerGTFlux p c fD fEC α (fun _ ↦ a) k = f a := by
  rw [lmrInnerGTFlux_apply]
  have hsum : ∑ r : Fin p, c r • ∑ _s ∈ Finset.range (r.1 + 1),
      (if r.1 = 0 then gtFlux fD fEC α else fEC) a a =
      (∑ r : Fin p, ((r.1 + 1 : ℕ) : ℝ) * c r) • f a := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hif : (if r.1 = 0 then gtFlux fD fEC α else fEC) a a = f a := by
      by_cases hr : r.1 = 0
      · simp only [hr, ↓reduceIte, gtFlux_self hD hEC α]
      · simp only [hr, ↓reduceIte, hEC]
    rw [Finset.sum_const, Finset.card_range, hif, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_comm]
  rw [hsum, hc, one_smul]

/-- Consistency of `lmrInnerGTEntropyFlux` on constant states when
$\sum_{r=1}^p r c_p^r = 1$. -/
theorem lmrInnerGTEntropyFlux_self {m : ℕ} {p : ℕ} {c : Fin p → ℝ}
    (hc : ∑ r : Fin p, ((r.1 + 1 : ℕ) : ℝ) * c r = 1)
    {F : (Fin m → ℝ) → ℝ}
    {FD FT : (Fin m → ℝ) → (Fin m → ℝ) → ℝ}
    {a : Fin m → ℝ} (hD : FD a a = F a) (hT : FT a a = F a) (α : ℝ) (k : ℤ) :
    lmrInnerGTEntropyFlux p c FD FT α (fun _ ↦ a) k = F a := by
  rw [lmrInnerGTEntropyFlux_apply]
  have hsum : ∑ r : Fin p, c r * ∑ _s ∈ Finset.range (r.1 + 1),
      (if r.1 = 0 then gtEntropyFlux FD FT α else FT) a a =
      (∑ r : Fin p, ((r.1 + 1 : ℕ) : ℝ) * c r) * F a := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hif : (if r.1 = 0 then gtEntropyFlux FD FT α else FT) a a = F a := by
      by_cases hr : r.1 = 0
      · simp only [hr, ↓reduceIte, gtEntropyFlux_self hD hT α]
      · simp only [hr, ↓reduceIte, hT]
    rw [Finset.sum_const, Finset.card_range, hif, nsmul_eq_mul]
    ring
  rw [hsum, hc, one_mul]

private lemma sum_range_shift_sub_local {E : Type*} [AddCommGroup E] (g : ℤ → E) (k : ℤ) (n : ℕ) :
    (∑ s ∈ Finset.range (n + 1), g (k - 1 - (s : ℤ))) -
      (∑ s ∈ Finset.range (n + 1), g (k - (s : ℤ))) = g (k - ((n : ℤ) + 1)) - g k := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hmid : ∑ s ∈ Finset.range n, g (k - ((s + 1 : ℕ) : ℤ)) =
      ∑ s ∈ Finset.range n, g (k - 1 - (s : ℤ)) :=
    Finset.sum_congr rfl fun s _ ↦ congrArg g (by push_cast; ring)
  rw [hmid, show g (k - 1 - (n : ℤ)) = g (k - ((n : ℤ) + 1)) from congrArg g (by ring)]
  simp only [Nat.cast_zero, sub_zero]; abel

/-- Exact telescoping of `lmrInnerGTFlux` for arbitrary varying $\alpha_L, \alpha_R \in \mathbb{R}$
and arbitrary order $2p$. -/
theorem lmrInnerGTFlux_sub_pred_eq {m : ℕ} (p : ℕ) (c : Fin p → ℝ)
    (fD fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (αL αR : ℝ) (u : ℤ → Fin m → ℝ) (k : ℤ) :
    lmrInnerGTFlux p c fD fEC αL u (k - 1) - lmrInnerGTFlux p c fD fEC αR u k =
      ∑ r : Fin p, c r •
        (if r.1 = 0 then
          gtFlux fD fEC αL (u (k - 1)) (u k) - gtFlux fD fEC αR (u k) (u (k + 1))
        else
          fEC (u (k - ((r.1 : ℤ) + 1))) (u k) - fEC (u k) (u (k + ((r.1 : ℤ) + 1)))) := by
  rw [lmrInnerGTFlux_apply, lmrInnerGTFlux_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← smul_sub]
  congr 1
  by_cases hr : r.1 = 0
  · simp [hr]
  · simp only [hr, ↓reduceIte]
    have htele := sum_range_shift_sub_local
      (fun j : ℤ ↦ fEC (u j) (u (j + ((r.1 : ℤ) + 1)))) k r.1
    rwa [show k - ((r.1 : ℤ) + 1) + ((r.1 : ℤ) + 1) = k by ring] at htele

/-- Sharp repair 2 (discrete flux inequality): for arbitrary order $2p$, arbitrary varying
$\alpha_L, \alpha_R \in [0, 1]$, and $c_p^1 \ge 0$ (with no sign restriction on $c_p^r$ for
$r \ge 2$), `lmrInnerGTFlux` satisfies the semidiscrete cell entropy inequality. -/
theorem lmrInnerGTFlux_cell_entropy_ineq {m : ℕ} {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ} {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fD fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {FD : (Fin m → ℝ) → (Fin m → ℝ) → ℝ}
    (hD : FiniteVolume.IsCellEntropyDissipativePair Ω f F w fD FD)
    (hEC : SummationByParts.IsEntropyConservativeFlux Ω f F w fEC)
    {p : ℕ} {c : Fin p → ℝ} (hc0 : ∀ r : Fin p, r.1 = 0 → 0 ≤ c r)
    {αL αR : ℝ} (hαL0 : 0 ≤ αL) (hαL1 : αL ≤ 1) (hαR0 : 0 ≤ αR) (hαR1 : αR ≤ 1)
    {u : ℤ → Fin m → ℝ} (hu : ∀ j : ℤ, u j ∈ Ω) (k : ℤ) {dx : ℝ} (hdx : 0 < dx) :
    w (u k) ⬝ᵥ (dx⁻¹ • (lmrInnerGTFlux p c fD fEC αL u (k - 1) -
        lmrInnerGTFlux p c fD fEC αR u k)) ≤
      (lmrInnerGTEntropyFlux p c FD (FiniteVolume.tadmorNumericalEntropyFlux f F w fEC)
        αL u (k - 1) -
       lmrInnerGTEntropyFlux p c FD (FiniteVolume.tadmorNumericalEntropyFlux f F w fEC)
        αR u k) / dx := by
  let FT := FiniteVolume.tadmorNumericalEntropyFlux f F w fEC
  have hL : w (u k) ⬝ᵥ (lmrInnerGTFlux p c fD fEC αL u (k - 1) -
      lmrInnerGTFlux p c fD fEC αR u k) ≤
      lmrInnerGTEntropyFlux p c FD FT αL u (k - 1) -
        lmrInnerGTEntropyFlux p c FD FT αR u k := by
    rw [lmrInnerGTFlux_sub_pred_eq, lmrInnerGTEntropyFlux_apply, lmrInnerGTEntropyFlux_apply,
      ← Finset.sum_sub_distrib, dotProduct_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul, ← mul_sub]
    by_cases hr : r.1 = 0
    · simp only [hr, ↓reduceIte, Nat.cast_zero, zero_add, sub_zero, Finset.sum_range_one]
      have h1 := gtFlux_cell_entropy_ineq hD hEC hαL0 hαL1 hαR0 hαR1
        (hu (k - 1)) (hu k) (hu (k + 1)) zero_lt_one
      simp only [inv_one, one_smul, div_one] at h1
      rw [sub_add_cancel]
      exact mul_le_mul_of_nonneg_left h1 (hc0 r hr)
    · simp only [hr, ↓reduceIte]
      have htele := sum_range_shift_sub_local
        (fun j : ℤ ↦ FT (u j) (u (j + ((r.1 : ℤ) + 1)))) k r.1
      rw [show k - ((r.1 : ℤ) + 1) + ((r.1 : ℤ) + 1) = k by ring] at htele
      rw [htele, FiniteVolume.tadmorNumericalEntropyFlux_three_point_of_ec hEC
        (hu _) (hu k) (hu _)]
  rw [dotProduct_smul, smul_eq_mul, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hL (inv_nonneg.mpr hdx.le)

/-- Sharp repair 2 (chain-rule semidiscrete scheme inequality): any differentiable trajectory of
the `lmrInnerGTFlux` semidiscrete scheme satisfies the cell entropy inequality for all $p \ge 1$
and variable $\alpha_{k\pm 1/2} \in [0, 1]$. -/
theorem lmrInnerGTScheme_semidiscrete_entropy_le {m : ℕ} {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {U F : (Fin m → ℝ) → ℝ} {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fD fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {FD : (Fin m → ℝ) → (Fin m → ℝ) → ℝ}
    (hD : FiniteVolume.IsCellEntropyDissipativePair Ω f F w fD FD)
    (hEC : SummationByParts.IsEntropyConservativeFlux Ω f F w fEC)
    {p : ℕ} {c : Fin p → ℝ} (hc0 : ∀ r : Fin p, r.1 = 0 → 0 ≤ c r)
    {u : ℤ → ℝ → Fin m → ℝ} {k : ℤ} {t dx αL αR : ℝ}
    (hdx : 0 < dx) (hαL0 : 0 ≤ αL) (hαL1 : αL ≤ 1) (hαR0 : 0 ≤ αR) (hαR1 : αR ≤ 1)
    (hu : ∀ j : ℤ, u j t ∈ Ω)
    (hU_deriv : HasFDerivAt U
      (∑ i : Fin m,
        w (u k t) i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i)
      (u k t))
    (hu_ode : HasDerivAt (fun τ ↦ u k τ)
      (dx⁻¹ • (lmrInnerGTFlux p c fD fEC αL (fun j ↦ u j t) (k - 1) -
        lmrInnerGTFlux p c fD fEC αR (fun j ↦ u j t) k)) t) :
    deriv (fun τ ↦ U (u k τ)) t ≤
      (lmrInnerGTEntropyFlux p c FD (FiniteVolume.tadmorNumericalEntropyFlux f F w fEC)
        αL (fun j ↦ u j t) (k - 1) -
       lmrInnerGTEntropyFlux p c FD (FiniteVolume.tadmorNumericalEntropyFlux f F w fEC)
        αR (fun j ↦ u j t) k) / dx := by
  have hcomp := hU_deriv.comp_hasDerivAt t hu_ode
  have hdot : (∑ i : Fin m,
        w (u k t) i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i)
      (dx⁻¹ • (lmrInnerGTFlux p c fD fEC αL (fun j ↦ u j t) (k - 1) -
        lmrInnerGTFlux p c fD fEC αR (fun j ↦ u j t) k)) =
      w (u k t) ⬝ᵥ (dx⁻¹ • (lmrInnerGTFlux p c fD fEC αL (fun j ↦ u j t) (k - 1) -
        lmrInnerGTFlux p c fD fEC αR (fun j ↦ u j t) k)) := by
    simp [sum_apply, dotProduct, Finset.mul_sum, mul_left_comm]
  exact hcomp.deriv.trans_le
    (hdot ▸ lmrInnerGTFlux_cell_entropy_ineq hD hEC hc0 hαL0 hαL1 hαR0 hαR1 hu k hdx)

end HighOrderLMRGT

end Papers.arxiv_2202_13999
