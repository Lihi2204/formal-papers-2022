module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Baker, Hedi Xia, Yiwei Wang, Elena
   Cherkaev, Akil Narayan, Long Chen, Jack Xin, Andrea L. Bertozzi, Stanley J. Osher, Bao Wang,
   "Proximal Implicit ODE Solvers for Accelerating Learning Neural ODEs", arXiv:2204.08621v1,
   https://arxiv.org/abs/2204.08621. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection
public import PaperLib.NumericalAnalysis.TimeIntegration.EmbeddedRungeKutta
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta.DahlquistStability
public import Mathlib.Analysis.Complex.Norm

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Dormand–Prince DOPRI5 Integrator, Embedded Pair, and Linear Stability

Formalization of the 7-stage Dormand–Prince `DOPRI5` method, its embedded 4th-order error
estimator, adaptive step-size selection formula, Butcher tableau realizations, Dahlquist
stability functions $F_1(z)$ and $F_2(z)$, scalar linear decay equivalence on
$\mathcal{D}_{\mathrm{DP}}$, and failure of $A$-stability from Section 3.1 (Table 1) and
Appendix A of Baker et al. (`arXiv:2204.08621v1`).

## Main declarations

- `dopri5Poly1`, `dopri5Poly2`, `stabilityDomainDP`, `mem_stabilityDomainDP_iff`,
  `dopri5_scalar_tendsto_zero_iff`: fifth-order and embedded fourth-order stability polynomials
  $F_1(z)$ and $F_2(z)$, Table 1 stability domain $\mathcal{D}_{\mathrm{DP}}$, and scalar
  Dahlquist decay equivalence.
- `dopri5Stages`, `dopri5Step`, `dopri5EmbeddedStep`, `dopri5Stages_six_fsal`: 7-stage DOPRI5
  increments, fifth-order primary update, fourth-order embedded update, and First-Same-As-Last
  (FSAL) stage reuse.
- `dopri5AdaptiveStepSize`, `dopri5AdaptiveStepSize_pos`, `dopri5AdaptiveStepSize_gt_iff`,
  `dopri5AdaptiveStepSize_eq_self_iff`: adaptive step-size formula
  $s_{\mathrm{opt}} = s (\epsilon s / (2\,\mathrm{err}))^{1/5}$ and threshold characterizations.
- `dopri5Tableau`, `dopri5EmbeddedTableau`, `dopri5EmbeddedButcherTableau`,
  `isExplicit_dopri5Tableau`, `isNodeConsistent_dopri5Tableau`,
  `dopri5Step_eq_explicitStepNonauto`, `dopri5EmbeddedStep_eq_explicitStepNonauto`,
  `dopri5EmbeddedButcherTableau_errorEstimate`, `dopri5_adaptive_intended_domain_witness`,
  `dopri5Step_scalar_linear`, `dopri5Tableau_stabilityFunction`,
  `dopri5EmbeddedTableau_stabilityFunction`, `not_isAStable_dopri5Tableau`,
  `not_isAStable_dopri5EmbeddedTableau`: canonical `ButcherTableau 7` and
  `EmbeddedButcherTableau 7` realizations, non-autonomous stage/step equivalences, embedded error
  estimate bridge, adaptive step-size witness, closed-form stability functions, and
  non-$A$-stability proofs.

## Source correspondence

- `main_arxiv.tex`:
  - Section 3.1 (`Table 1`, lines 911–958): `dopri5Poly1`, `dopri5Poly2`,
    `stabilityDomainDP`, `mem_stabilityDomainDP_iff`, `dopri5_scalar_tendsto_zero_iff`,
    `not_isAStable_dopri5Tableau`, `not_isAStable_dopri5EmbeddedTableau`.
  - Appendix A (`main_arxiv.tex:1498–1530`): `dopri5Stages`, `dopri5Step`,
    `dopri5EmbeddedStep`, `dopri5AdaptiveStepSize`, `dopri5AdaptiveStepSize_pos`,
    `dopri5AdaptiveStepSize_gt_iff`, `dopri5AdaptiveStepSize_eq_self_iff`,
    `dopri5Stages_six_fsal`, `dopri5Tableau`, `dopri5EmbeddedTableau`,
    `dopri5EmbeddedButcherTableau`, `dopri5Step_eq_explicitStepNonauto`,
    `dopri5EmbeddedStep_eq_explicitStepNonauto`, `dopri5EmbeddedButcherTableau_errorEstimate`,
    `dopri5_adaptive_intended_domain_witness`, `dopri5Step_scalar_linear`,
    `dopri5Tableau_stabilityFunction`, `dopri5EmbeddedTableau_stabilityFunction`.

## Formalization Notes

In Appendix A (`main_arxiv.tex:1504–1524`, `arXiv:2204.08621v1`),
the printed Dormand–Prince tableau has three typographical slips relative to standard DOPRI5 and
Table 1:
1. In the sixth stage $\mathbf{k}_6$, the coefficient of $\mathbf{k}_3$ is printed as
   $-\frac{46732}{5247}$ rather than $+\frac{46732}{5247}$ (with the minus sign, the row sum of
   the sixth Butcher row is $-\frac{88217}{5247} \neq c_6 = 1$).
2. In the primary step readout $\mathbf{h}_{k+1}$, the coefficient of $\mathbf{k}_4$ is printed
   as $+\frac{500}{192}$ rather than $+\frac{125}{192}$ (the value printed in the FSAL stage
   $\mathbf{k}_7$ immediately above and required for $F_1(z)$ in Table 1; see
   `counterexample_dopri5_printed_weights_sum_ne_one` in `Counterexamples.lean`).
3. The prose labels for $\mathbf{h}_{k+1}$ (order 5) and $\mathbf{h}'_{k+1}$ (order 4) are
   transposed.
The definitions `dopri5Stages` and `dopri5Step` use the canonical DOPRI5 coefficients
$+\frac{46732}{5247}$ and $+\frac{125}{192}$, which match Table 1's $F_1(z)$ and $F_2(z)$
identically (`dopri5Step_scalar_linear`, `dopri5Tableau_stabilityFunction`,
`dopri5EmbeddedTableau_stabilityFunction`).
-/

public section

namespace Papers.arxiv_2204_08621

open scoped Topology Matrix

/-! ### Stability Polynomials and Table 1 Domain $\mathcal{D}_{\mathrm{DP}}$ -/

section StabilityDomain

/-- Fifth-order DOPRI5 stability amplification polynomial
$F_1(z) = \sum_{r=0}^5 \frac{z^r}{r!} + \frac{z^6}{600}$. -/
@[nolint defsWithUnderscore]
noncomputable def dopri5Poly1 (z : ℂ) : ℂ :=
  1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120 + z ^ 6 / 600

/-- Definitional unfolding of `dopri5Poly1`. -/
lemma dopri5Poly1_def (z : ℂ) :
    dopri5Poly1 z =
      1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120 + z ^ 6 / 600 := by rfl

/-- Embedded fourth-order DOPRI5 stability amplification polynomial
$F_2(z) = \sum_{r=0}^4 \frac{z^r}{r!} + \frac{1097 z^5}{120000} +
\frac{161 z^6}{120000} + \frac{z^7}{24000}$. -/
@[nolint defsWithUnderscore]
noncomputable def dopri5Poly2 (z : ℂ) : ℂ :=
  1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 +
    1097 * z ^ 5 / 120000 + 161 * z ^ 6 / 120000 + z ^ 7 / 24000

/-- Definitional unfolding of `dopri5Poly2`. -/
lemma dopri5Poly2_def (z : ℂ) :
    dopri5Poly2 z =
      1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 +
        1097 * z ^ 5 / 120000 + 161 * z ^ 6 / 120000 + z ^ 7 / 24000 := by rfl

/-- Linear stability domain of DOPRI5: $\mathcal{D}_{\mathrm{DP}} =
\{z \in \mathbb{C} \mid |F_1(z)| < 1 \land |F_2(z)| < 1\}$. -/
@[nolint defsWithUnderscore]
def stabilityDomainDP : Set ℂ := {z : ℂ | ‖dopri5Poly1 z‖ < 1 ∧ ‖dopri5Poly2 z‖ < 1}

/-- Definitional unfolding of `stabilityDomainDP`. -/
lemma stabilityDomainDP_def :
    stabilityDomainDP = {z : ℂ | ‖dopri5Poly1 z‖ < 1 ∧ ‖dopri5Poly2 z‖ < 1} := by rfl

/-- Membership characterization for `stabilityDomainDP`. -/
@[simp, grind =]
lemma mem_stabilityDomainDP_iff {z : ℂ} :
    z ∈ stabilityDomainDP ↔ ‖dopri5Poly1 z‖ < 1 ∧ ‖dopri5Poly2 z‖ < 1 := by exact Iff.rfl

private lemma tendsto_pow_mul_const_zero_iff {w y₀ : ℂ} (hy₀ : y₀ ≠ 0) :
    Filter.Tendsto (fun k : ℕ ↦ w ^ k * y₀) Filter.atTop (𝓝 0) ↔ ‖w‖ < 1 := by
  constructor
  · intro ht
    have hnorm : Filter.Tendsto (fun k : ℕ ↦ ‖w‖ ^ k * ‖y₀‖) Filter.atTop (𝓝 0) := by
      simpa [norm_mul, norm_pow] using tendsto_zero_iff_norm_tendsto_zero.mp ht
    have hy_ne : ‖y₀‖ ≠ 0 := norm_ne_zero_iff.mpr hy₀
    have hpow : Filter.Tendsto (fun k : ℕ ↦ ‖w‖ ^ k) Filter.atTop (𝓝 0) := by
      simpa [hy_ne] using hnorm.div_const ‖y₀‖
    by_contra! hge
    have hle : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hpow
      (Filter.Eventually.of_forall fun k ↦ one_le_pow₀ hge)
    linarith
  · intro hw
    have hpow : Filter.Tendsto (fun k : ℕ ↦ ‖w‖ ^ k) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg w) hw
    have hnorm : Filter.Tendsto (fun k : ℕ ↦ ‖w ^ k * y₀‖) Filter.atTop (𝓝 0) := by
      simpa [norm_mul, norm_pow] using hpow.mul_const ‖y₀‖
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- Scalar DOPRI5 stability equivalence (Table 1): for $y_0 \neq 0$, both the fifth-order
iterates $F_1(z)^k y_0$ and the embedded fourth-order iterates $F_2(z)^k y_0$ converge to $0$ as
$k \to \infty$ if and only if $z \in \mathcal{D}_{\mathrm{DP}}$. -/
theorem dopri5_scalar_tendsto_zero_iff {z y₀ : ℂ} (hy₀ : y₀ ≠ 0) :
    (Filter.Tendsto (fun k : ℕ ↦ (dopri5Poly1 z) ^ k * y₀) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun k : ℕ ↦ (dopri5Poly2 z) ^ k * y₀) Filter.atTop (𝓝 0)) ↔
      z ∈ stabilityDomainDP := by
  rw [tendsto_pow_mul_const_zero_iff hy₀, tendsto_pow_mul_const_zero_iff hy₀,
    mem_stabilityDomainDP_iff]

end StabilityDomain

/-! ### Seven-Stage DOPRI5 Method, FSAL Property, and Adaptive Step-Size Rule -/

section StageEquations

/-- The seven Dormand–Prince DOPRI5 stage increments $\mathbf{k}_1, \dots, \mathbf{k}_7 \in E$
for an ODE $\mathbf{h}'(t) = \mathbf{f}(t, \mathbf{h}(t))$ at $(t_0, s, \mathbf{h}_k)$. -/
@[nolint defsWithUnderscore]
noncomputable def dopri5Stages {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (t₀ s : ℝ) (h_k : E) : Fin 7 → E :=
  let k₁ := s • f t₀ h_k
  let k₂ := s • f (t₀ + (1 / 5 : ℝ) * s) (h_k + (1 / 5 : ℝ) • k₁)
  let k₃ := s • f (t₀ + (3 / 10 : ℝ) * s)
    (h_k + (3 / 40 : ℝ) • k₁ + (9 / 40 : ℝ) • k₂)
  let k₄ := s • f (t₀ + (4 / 5 : ℝ) * s)
    (h_k + (44 / 45 : ℝ) • k₁ - (56 / 15 : ℝ) • k₂ + (32 / 9 : ℝ) • k₃)
  let k₅ := s • f (t₀ + (8 / 9 : ℝ) * s)
    (h_k + (19372 / 6561 : ℝ) • k₁ - (25360 / 2187 : ℝ) • k₂ +
      (64448 / 6561 : ℝ) • k₃ - (212 / 729 : ℝ) • k₄)
  let k₆ := s • f (t₀ + s)
    (h_k + (9017 / 3168 : ℝ) • k₁ - (355 / 33 : ℝ) • k₂ +
      (46732 / 5247 : ℝ) • k₃ + (49 / 176 : ℝ) • k₄ - (5103 / 18656 : ℝ) • k₅)
  let k₇ := s • f (t₀ + s)
    (h_k + (35 / 384 : ℝ) • k₁ + (500 / 1113 : ℝ) • k₃ +
      (125 / 192 : ℝ) • k₄ - (2187 / 6784 : ℝ) • k₅ + (11 / 84 : ℝ) • k₆)
  ![k₁, k₂, k₃, k₄, k₅, k₆, k₇]

/-- Definitional unfolding of `dopri5Stages`. -/
lemma dopri5Stages_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (t₀ s : ℝ) (h_k : E) :
    dopri5Stages f t₀ s h_k =
      let k₁ := s • f t₀ h_k
      let k₂ := s • f (t₀ + (1 / 5 : ℝ) * s) (h_k + (1 / 5 : ℝ) • k₁)
      let k₃ := s • f (t₀ + (3 / 10 : ℝ) * s)
        (h_k + (3 / 40 : ℝ) • k₁ + (9 / 40 : ℝ) • k₂)
      let k₄ := s • f (t₀ + (4 / 5 : ℝ) * s)
        (h_k + (44 / 45 : ℝ) • k₁ - (56 / 15 : ℝ) • k₂ + (32 / 9 : ℝ) • k₃)
      let k₅ := s • f (t₀ + (8 / 9 : ℝ) * s)
        (h_k + (19372 / 6561 : ℝ) • k₁ - (25360 / 2187 : ℝ) • k₂ +
          (64448 / 6561 : ℝ) • k₃ - (212 / 729 : ℝ) • k₄)
      let k₆ := s • f (t₀ + s)
        (h_k + (9017 / 3168 : ℝ) • k₁ - (355 / 33 : ℝ) • k₂ +
          (46732 / 5247 : ℝ) • k₃ + (49 / 176 : ℝ) • k₄ - (5103 / 18656 : ℝ) • k₅)
      let k₇ := s • f (t₀ + s)
        (h_k + (35 / 384 : ℝ) • k₁ + (500 / 1113 : ℝ) • k₃ +
          (125 / 192 : ℝ) • k₄ - (2187 / 6784 : ℝ) • k₅ + (11 / 84 : ℝ) • k₆)
      ![k₁, k₂, k₃, k₄, k₅, k₆, k₇] := by rfl

/-- Fifth-order Dormand–Prince DOPRI5 one-step update $\mathbf{h}_{k+1}$ (using the canonical
FSAL weight $\frac{125}{192}$ on $\mathbf{k}_4$). -/
@[nolint defsWithUnderscore]
noncomputable def dopri5Step {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (t₀ s : ℝ) (h_k : E) : E :=
  let k := dopri5Stages f t₀ s h_k
  h_k + (35 / 384 : ℝ) • k 0 + (500 / 1113 : ℝ) • k 2 + (125 / 192 : ℝ) • k 3 -
    (2187 / 6784 : ℝ) • k 4 + (11 / 84 : ℝ) • k 5

/-- Definitional unfolding of `dopri5Step`. -/
lemma dopri5Step_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (t₀ s : ℝ) (h_k : E) :
    dopri5Step f t₀ s h_k =
      let k := dopri5Stages f t₀ s h_k
      h_k + (35 / 384 : ℝ) • k 0 + (500 / 1113 : ℝ) • k 2 + (125 / 192 : ℝ) • k 3 -
        (2187 / 6784 : ℝ) • k 4 + (11 / 84 : ℝ) • k 5 := by rfl

/-- Embedded fourth-order Dormand–Prince DOPRI5 step $\mathbf{h}'_{k+1}$ used for local error
estimation. -/
@[nolint defsWithUnderscore]
noncomputable def dopri5EmbeddedStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (t₀ s : ℝ) (h_k : E) : E :=
  let k := dopri5Stages f t₀ s h_k
  h_k + (5179 / 57600 : ℝ) • k 0 + (7571 / 16695 : ℝ) • k 2 + (393 / 640 : ℝ) • k 3 -
    (92097 / 339200 : ℝ) • k 4 + (187 / 2100 : ℝ) • k 5 + (1 / 40 : ℝ) • k 6

/-- Definitional unfolding of `dopri5EmbeddedStep`. -/
lemma dopri5EmbeddedStep_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (t₀ s : ℝ) (h_k : E) :
    dopri5EmbeddedStep f t₀ s h_k =
      let k := dopri5Stages f t₀ s h_k
      h_k + (5179 / 57600 : ℝ) • k 0 + (7571 / 16695 : ℝ) • k 2 + (393 / 640 : ℝ) • k 3 -
        (92097 / 339200 : ℝ) • k 4 + (187 / 2100 : ℝ) • k 5 + (1 / 40 : ℝ) • k 6 := by rfl

/-- First-Same-As-Last (FSAL) property of DOPRI5 on autonomous vector fields: the seventh stage
equals $s\,\mathbf{g}(\mathbf{h}_{k+1})$. -/
theorem dopri5Stages_six_fsal {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (t₀ s : ℝ) (h_k : E) :
    dopri5Stages (fun _ y ↦ g y) t₀ s h_k 6 = s • g (dopri5Step (fun _ y ↦ g y) t₀ s h_k) := by
  rfl

/-- Dormand–Prince DOPRI5 adaptive step-size selection formula
$s_{\mathrm{opt}} = s \bigl(\frac{\epsilon s}{2\,\mathrm{err}}\bigr)^{1/5}$. -/
@[nolint defsWithUnderscore]
noncomputable def dopri5AdaptiveStepSize (s eps err : ℝ) : ℝ :=
  s * (eps * s / (2 * err)) ^ ((1 : ℝ) / 5)

/-- Definitional unfolding of `dopri5AdaptiveStepSize`. -/
lemma dopri5AdaptiveStepSize_def (s eps err : ℝ) :
    dopri5AdaptiveStepSize s eps err = s * (eps * s / (2 * err)) ^ ((1 : ℝ) / 5) := by rfl

/-- Positivity of `dopri5AdaptiveStepSize` when step size, tolerance, and error are positive. -/
lemma dopri5AdaptiveStepSize_pos {s eps err : ℝ} (hs : 0 < s) (heps : 0 < eps)
    (herr : 0 < err) : 0 < dopri5AdaptiveStepSize s eps err :=
  mul_pos hs (Real.rpow_pos_of_pos (div_pos (mul_pos heps hs) (mul_pos two_pos herr)) _)

/-- Strict step-size increase characterization for `dopri5AdaptiveStepSize`: for positive
$s, \epsilon, \mathrm{err}$, the proposed step $s_{\mathrm{opt}}$ strictly exceeds $s$ if and
only if $\mathrm{err} < \frac{\epsilon s}{2}$. -/
theorem dopri5AdaptiveStepSize_gt_iff {s eps err : ℝ} (hs : 0 < s) (heps : 0 < eps)
    (herr : 0 < err) :
    s < dopri5AdaptiveStepSize s eps err ↔ err < eps * s / 2 := by
  let r : ℝ := eps * s / (2 * err)
  have hr : 0 < r := div_pos (mul_pos heps hs) (mul_pos two_pos herr)
  rw [dopri5AdaptiveStepSize_def]
  change s < s * r ^ ((1 : ℝ) / 5) ↔ err < eps * s / 2
  rw [lt_mul_iff_one_lt_right hs]
  constructor
  · intro hpow
    have hpow5 : (1 : ℝ) ^ (5 : ℝ) < (r ^ ((1 : ℝ) / 5)) ^ (5 : ℝ) :=
      Real.rpow_lt_rpow zero_le_one hpow (by norm_num)
    rw [Real.one_rpow, ← Real.rpow_mul hr.le] at hpow5
    norm_num at hpow5
    have h1 : 1 < eps * s / (2 * err) := hpow5
    rw [one_lt_div (mul_pos two_pos herr)] at h1
    linarith
  · intro herr_lt
    have h1 : 1 < r := by
      rw [one_lt_div (mul_pos two_pos herr)]
      linarith
    exact Real.one_lt_rpow h1 (by norm_num)

/-- Fixed-point step-size characterization for `dopri5AdaptiveStepSize`: for positive
$s, \epsilon, \mathrm{err}$, $s_{\mathrm{opt}} = s$ if and only if
$\mathrm{err} = \frac{\epsilon s}{2}$. -/
theorem dopri5AdaptiveStepSize_eq_self_iff {s eps err : ℝ} (hs : 0 < s) (heps : 0 < eps)
    (herr : 0 < err) :
    dopri5AdaptiveStepSize s eps err = s ↔ err = eps * s / 2 := by
  let r : ℝ := eps * s / (2 * err)
  have hr : 0 < r := div_pos (mul_pos heps hs) (mul_pos two_pos herr)
  rw [dopri5AdaptiveStepSize_def]
  change s * r ^ ((1 : ℝ) / 5) = s ↔ err = eps * s / 2
  rw [mul_eq_left₀ hs.ne']
  constructor
  · intro hpow
    have hpow5 : (r ^ ((1 : ℝ) / 5)) ^ (5 : ℝ) = (1 : ℝ) ^ (5 : ℝ) := by rw [hpow]
    rw [← Real.rpow_mul hr.le, Real.one_rpow] at hpow5
    norm_num at hpow5
    have h1 : eps * s / (2 * err) = 1 := hpow5
    rw [div_eq_one_iff_eq (mul_pos two_pos herr).ne'] at h1
    linarith
  · intro herr_eq
    have h1 : r = 1 := by
      rw [div_eq_one_iff_eq (mul_pos two_pos herr).ne']
      linarith
    rw [h1, Real.one_rpow]

end StageEquations

/-! ### Butcher Tableau Realizations and Non-Autonomous Step Equivalence -/

section ButcherTableauRealization

/-- Butcher tableau representation of the 7-stage fifth-order DOPRI5 method. -/
@[nolint defsWithUnderscore]
noncomputable def dopri5Tableau : ButcherTableau 7 where
  matrix := ![
    ![0, 0, 0, 0, 0, 0, 0],
    ![1 / 5, 0, 0, 0, 0, 0, 0],
    ![3 / 40, 9 / 40, 0, 0, 0, 0, 0],
    ![44 / 45, -56 / 15, 32 / 9, 0, 0, 0, 0],
    ![19372 / 6561, -25360 / 2187, 64448 / 6561, -212 / 729, 0, 0, 0],
    ![9017 / 3168, -355 / 33, 46732 / 5247, 49 / 176, -5103 / 18656, 0, 0],
    ![35 / 384, 0, 500 / 1113, 125 / 192, -2187 / 6784, 11 / 84, 0]
  ]
  weights := ![35 / 384, 0, 500 / 1113, 125 / 192, -2187 / 6784, 11 / 84, 0]
  nodes := ![0, 1 / 5, 3 / 10, 4 / 5, 8 / 9, 1, 1]

/-- Definitional unfolding of `dopri5Tableau`. -/
lemma dopri5Tableau_def :
    dopri5Tableau = {
      matrix := ![
        ![0, 0, 0, 0, 0, 0, 0],
        ![1 / 5, 0, 0, 0, 0, 0, 0],
        ![3 / 40, 9 / 40, 0, 0, 0, 0, 0],
        ![44 / 45, -56 / 15, 32 / 9, 0, 0, 0, 0],
        ![19372 / 6561, -25360 / 2187, 64448 / 6561, -212 / 729, 0, 0, 0],
        ![9017 / 3168, -355 / 33, 46732 / 5247, 49 / 176, -5103 / 18656, 0, 0],
        ![35 / 384, 0, 500 / 1113, 125 / 192, -2187 / 6784, 11 / 84, 0]
      ]
      weights := ![35 / 384, 0, 500 / 1113, 125 / 192, -2187 / 6784, 11 / 84, 0]
      nodes := ![0, 1 / 5, 3 / 10, 4 / 5, 8 / 9, 1, 1]
    } := by rfl

/-- Butcher tableau representation of the embedded fourth-order DOPRI5 method. -/
@[nolint defsWithUnderscore]
noncomputable def dopri5EmbeddedTableau : ButcherTableau 7 where
  matrix := dopri5Tableau.matrix
  weights := ![5179 / 57600, 0, 7571 / 16695, 393 / 640, -92097 / 339200, 187 / 2100, 1 / 40]
  nodes := dopri5Tableau.nodes

/-- Definitional unfolding of `dopri5EmbeddedTableau`. -/
lemma dopri5EmbeddedTableau_def :
    dopri5EmbeddedTableau = {
      matrix := dopri5Tableau.matrix
      weights := ![5179 / 57600, 0, 7571 / 16695, 393 / 640, -92097 / 339200, 187 / 2100, 1 / 40]
      nodes := dopri5Tableau.nodes
    } := by rfl

/-- Embedded Runge–Kutta Butcher tableau pairing the 5th-order DOPRI5 primary weights with the
4th-order DOPRI5 embedded weights on the shared 7-stage explicit Butcher matrix and nodes. -/
@[nolint defsWithUnderscore]
noncomputable def dopri5EmbeddedButcherTableau : EmbeddedButcherTableau 7 where
  toButcherTableau := dopri5Tableau
  embeddedWeights := dopri5EmbeddedTableau.weights

/-- Definitional unfolding of `dopri5EmbeddedButcherTableau`. -/
lemma dopri5EmbeddedButcherTableau_def :
    dopri5EmbeddedButcherTableau =
      { toButcherTableau := dopri5Tableau
        embeddedWeights := dopri5EmbeddedTableau.weights } := by rfl

/-- The primary Butcher tableau of `dopri5EmbeddedButcherTableau` is `dopri5Tableau`. -/
@[simp, grind =]
lemma dopri5EmbeddedButcherTableau_toButcherTableau :
    dopri5EmbeddedButcherTableau.toButcherTableau = dopri5Tableau := by rfl

/-- The embedded Butcher tableau of `dopri5EmbeddedButcherTableau` is `dopri5EmbeddedTableau`. -/
@[simp, grind =]
lemma dopri5EmbeddedButcherTableau_embeddedTableau :
    dopri5EmbeddedButcherTableau.embeddedTableau = dopri5EmbeddedTableau := by rfl

/-- `dopri5Tableau` is an explicit Butcher tableau. -/
theorem isExplicit_dopri5Tableau : dopri5Tableau.IsExplicit := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [dopri5Tableau]

/-- `dopri5Tableau` satisfies the node-consistency condition $c_i = \sum_j a_{ij}$. -/
theorem isNodeConsistent_dopri5Tableau : dopri5Tableau.IsNodeConsistent := by
  intro i
  fin_cases i <;> simp [dopri5Tableau, Fin.sum_univ_seven] <;> norm_num

/-- `dopri5EmbeddedTableau` is an explicit Butcher tableau. -/
theorem isExplicit_dopri5EmbeddedTableau : dopri5EmbeddedTableau.IsExplicit :=
  isExplicit_dopri5Tableau

/-- `dopri5EmbeddedTableau` satisfies the node-consistency condition $c_i = \sum_j a_{ij}$. -/
theorem isNodeConsistent_dopri5EmbeddedTableau : dopri5EmbeddedTableau.IsNodeConsistent :=
  isNodeConsistent_dopri5Tableau

private lemma sum_fin7_lt1 {M : Type*} [AddCommMonoid M] (g : Fin 7 → M) :
    (∑ j : Fin 7, if (j : ℕ) < 1 then g j else 0) = g 0 := by
  rw [Fin.sum_univ_seven]; simp

private lemma sum_fin7_lt2 {M : Type*} [AddCommMonoid M] (g : Fin 7 → M) :
    (∑ j : Fin 7, if (j : ℕ) < 2 then g j else 0) = g 0 + g 1 := by
  rw [Fin.sum_univ_seven]; simp

private lemma sum_fin7_lt3 {M : Type*} [AddCommMonoid M] (g : Fin 7 → M) :
    (∑ j : Fin 7, if (j : ℕ) < 3 then g j else 0) = g 0 + g 1 + g 2 := by
  rw [Fin.sum_univ_seven]; simp [add_assoc]

private lemma sum_fin7_lt4 {M : Type*} [AddCommMonoid M] (g : Fin 7 → M) :
    (∑ j : Fin 7, if (j : ℕ) < 4 then g j else 0) = g 0 + g 1 + g 2 + g 3 := by
  rw [Fin.sum_univ_seven]; simp [add_assoc]

private lemma sum_fin7_lt5 {M : Type*} [AddCommMonoid M] (g : Fin 7 → M) :
    (∑ j : Fin 7, if (j : ℕ) < 5 then g j else 0) = g 0 + g 1 + g 2 + g 3 + g 4 := by
  rw [Fin.sum_univ_seven]; simp [add_assoc]

private lemma sum_fin7_lt6 {M : Type*} [AddCommMonoid M] (g : Fin 7 → M) :
    (∑ j : Fin 7, if (j : ℕ) < 6 then g j else 0) = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 := by
  rw [Fin.sum_univ_seven]; simp [add_assoc]

private lemma dopri5Stages_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (t₀ s : ℝ) (h_k : E) :
    dopri5Stages f t₀ s h_k 0 = s • f t₀ h_k := rfl

private lemma dopri5Stages_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (t₀ s : ℝ) (h_k : E) :
    dopri5Stages f t₀ s h_k 1 =
      s • f (t₀ + (1 / 5 : ℝ) * s) (h_k + (1 / 5 : ℝ) • dopri5Stages f t₀ s h_k 0) := rfl

private lemma dopri5Stages_two {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (t₀ s : ℝ) (h_k : E) :
    dopri5Stages f t₀ s h_k 2 =
      s • f (t₀ + (3 / 10 : ℝ) * s)
        (h_k + (3 / 40 : ℝ) • dopri5Stages f t₀ s h_k 0 +
          (9 / 40 : ℝ) • dopri5Stages f t₀ s h_k 1) := rfl

private lemma dopri5Stages_three {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (t₀ s : ℝ) (h_k : E) :
    dopri5Stages f t₀ s h_k 3 =
      s • f (t₀ + (4 / 5 : ℝ) * s)
        (h_k + (44 / 45 : ℝ) • dopri5Stages f t₀ s h_k 0 -
          (56 / 15 : ℝ) • dopri5Stages f t₀ s h_k 1 +
          (32 / 9 : ℝ) • dopri5Stages f t₀ s h_k 2) := rfl

private lemma dopri5Stages_four {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (t₀ s : ℝ) (h_k : E) :
    dopri5Stages f t₀ s h_k 4 =
      s • f (t₀ + (8 / 9 : ℝ) * s)
        (h_k + (19372 / 6561 : ℝ) • dopri5Stages f t₀ s h_k 0 -
          (25360 / 2187 : ℝ) • dopri5Stages f t₀ s h_k 1 +
          (64448 / 6561 : ℝ) • dopri5Stages f t₀ s h_k 2 -
          (212 / 729 : ℝ) • dopri5Stages f t₀ s h_k 3) := rfl

private lemma dopri5Stages_five {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (t₀ s : ℝ) (h_k : E) :
    dopri5Stages f t₀ s h_k 5 =
      s • f (t₀ + s)
        (h_k + (9017 / 3168 : ℝ) • dopri5Stages f t₀ s h_k 0 -
          (355 / 33 : ℝ) • dopri5Stages f t₀ s h_k 1 +
          (46732 / 5247 : ℝ) • dopri5Stages f t₀ s h_k 2 +
          (49 / 176 : ℝ) • dopri5Stages f t₀ s h_k 3 -
          (5103 / 18656 : ℝ) • dopri5Stages f t₀ s h_k 4) := rfl

private lemma dopri5Stages_six {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (t₀ s : ℝ) (h_k : E) :
    dopri5Stages f t₀ s h_k 6 =
      s • f (t₀ + s)
        (h_k + (35 / 384 : ℝ) • dopri5Stages f t₀ s h_k 0 +
          (500 / 1113 : ℝ) • dopri5Stages f t₀ s h_k 2 +
          (125 / 192 : ℝ) • dopri5Stages f t₀ s h_k 3 -
          (2187 / 6784 : ℝ) • dopri5Stages f t₀ s h_k 4 +
          (11 / 84 : ℝ) • dopri5Stages f t₀ s h_k 5) := rfl

private lemma dopri5Tableau_explicitStagesNonauto_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (t₀ s : ℝ) (h_k : E) :
    let k := dopri5Stages f t₀ s h_k
    let Y := dopri5Tableau.explicitStagesNonauto f t₀ s h_k
    Y 0 = h_k ∧
      Y 1 = h_k + (1 / 5 : ℝ) • k 0 ∧
      Y 2 = h_k + (3 / 40 : ℝ) • k 0 + (9 / 40 : ℝ) • k 1 ∧
      Y 3 = h_k + (44 / 45 : ℝ) • k 0 - (56 / 15 : ℝ) • k 1 + (32 / 9 : ℝ) • k 2 ∧
      Y 4 = h_k + (19372 / 6561 : ℝ) • k 0 - (25360 / 2187 : ℝ) • k 1 +
        (64448 / 6561 : ℝ) • k 2 - (212 / 729 : ℝ) • k 3 ∧
      Y 5 = h_k + (9017 / 3168 : ℝ) • k 0 - (355 / 33 : ℝ) • k 1 +
        (46732 / 5247 : ℝ) • k 2 + (49 / 176 : ℝ) • k 3 - (5103 / 18656 : ℝ) • k 4 ∧
      Y 6 = h_k + (35 / 384 : ℝ) • k 0 + (500 / 1113 : ℝ) • k 2 +
        (125 / 192 : ℝ) • k 3 - (2187 / 6784 : ℝ) • k 4 + (11 / 84 : ℝ) • k 5 := by
  dsimp only
  have hY0 : dopri5Tableau.explicitStagesNonauto f t₀ s h_k 0 = h_k :=
    ButcherTableau.explicitStagesNonauto_zero dopri5Tableau f t₀ s h_k
  have hY1 : dopri5Tableau.explicitStagesNonauto f t₀ s h_k 1 =
      h_k + (1 / 5 : ℝ) • dopri5Stages f t₀ s h_k 0 := by
    rw [ButcherTableau.explicitStagesNonauto_apply]
    change h_k + s • (∑ j : Fin 7, if (j : ℕ) < 1 then _ else 0) = _
    rw [sum_fin7_lt1, hY0, show dopri5Tableau.matrix 1 0 = 1 / 5 from rfl,
      show dopri5Tableau.nodes 0 = 0 from rfl, mul_zero, add_zero, smul_comm s,
      ← dopri5Stages_zero f t₀ s h_k]
  have hY2 : dopri5Tableau.explicitStagesNonauto f t₀ s h_k 2 =
      h_k + (3 / 40 : ℝ) • dopri5Stages f t₀ s h_k 0 +
        (9 / 40 : ℝ) • dopri5Stages f t₀ s h_k 1 := by
    rw [ButcherTableau.explicitStagesNonauto_apply]
    change h_k + s • (∑ j : Fin 7, if (j : ℕ) < 2 then _ else 0) = _
    rw [sum_fin7_lt2, hY0, hY1, show dopri5Tableau.matrix 2 0 = 3 / 40 from rfl,
      show dopri5Tableau.matrix 2 1 = 9 / 40 from rfl,
      show dopri5Tableau.nodes 0 = 0 from rfl,
      show dopri5Tableau.nodes 1 = 1 / 5 from rfl, mul_zero, add_zero]
    simp only [smul_add, mul_comm s]
    rw [smul_comm s (3 / 40 : ℝ), smul_comm s (9 / 40 : ℝ),
      ← dopri5Stages_zero f t₀ s h_k, ← dopri5Stages_one f t₀ s h_k, add_assoc]
  have hY3 : dopri5Tableau.explicitStagesNonauto f t₀ s h_k 3 =
      h_k + (44 / 45 : ℝ) • dopri5Stages f t₀ s h_k 0 -
        (56 / 15 : ℝ) • dopri5Stages f t₀ s h_k 1 + (32 / 9 : ℝ) • dopri5Stages f t₀ s h_k 2 := by
    rw [ButcherTableau.explicitStagesNonauto_apply]
    change h_k + s • (∑ j : Fin 7, if (j : ℕ) < 3 then _ else 0) = _
    rw [sum_fin7_lt3, hY0, hY1, hY2, show dopri5Tableau.matrix 3 0 = 44 / 45 from rfl,
      show dopri5Tableau.matrix 3 1 = -56 / 15 from rfl,
      show dopri5Tableau.matrix 3 2 = 32 / 9 from rfl,
      show dopri5Tableau.nodes 0 = 0 from rfl,
      show dopri5Tableau.nodes 1 = 1 / 5 from rfl,
      show dopri5Tableau.nodes 2 = 3 / 10 from rfl, mul_zero, add_zero]
    simp only [smul_add, mul_comm s]
    rw [smul_comm s (44 / 45 : ℝ), smul_comm s (-56 / 15 : ℝ), smul_comm s (32 / 9 : ℝ),
      ← dopri5Stages_zero f t₀ s h_k, ← dopri5Stages_one f t₀ s h_k,
      ← dopri5Stages_two f t₀ s h_k]
    module
  have hY4 : dopri5Tableau.explicitStagesNonauto f t₀ s h_k 4 =
      h_k + (19372 / 6561 : ℝ) • dopri5Stages f t₀ s h_k 0 -
        (25360 / 2187 : ℝ) • dopri5Stages f t₀ s h_k 1 +
        (64448 / 6561 : ℝ) • dopri5Stages f t₀ s h_k 2 -
        (212 / 729 : ℝ) • dopri5Stages f t₀ s h_k 3 := by
    rw [ButcherTableau.explicitStagesNonauto_apply]
    change h_k + s • (∑ j : Fin 7, if (j : ℕ) < 4 then _ else 0) = _
    rw [sum_fin7_lt4, hY0, hY1, hY2, hY3,
      show dopri5Tableau.matrix 4 0 = 19372 / 6561 from rfl,
      show dopri5Tableau.matrix 4 1 = -25360 / 2187 from rfl,
      show dopri5Tableau.matrix 4 2 = 64448 / 6561 from rfl,
      show dopri5Tableau.matrix 4 3 = -212 / 729 from rfl,
      show dopri5Tableau.nodes 0 = 0 from rfl,
      show dopri5Tableau.nodes 1 = 1 / 5 from rfl,
      show dopri5Tableau.nodes 2 = 3 / 10 from rfl,
      show dopri5Tableau.nodes 3 = 4 / 5 from rfl, mul_zero, add_zero]
    simp only [smul_add, mul_comm s]
    rw [smul_comm s (19372 / 6561 : ℝ), smul_comm s (-25360 / 2187 : ℝ),
      smul_comm s (64448 / 6561 : ℝ), smul_comm s (-212 / 729 : ℝ),
      ← dopri5Stages_zero f t₀ s h_k, ← dopri5Stages_one f t₀ s h_k,
      ← dopri5Stages_two f t₀ s h_k, ← dopri5Stages_three f t₀ s h_k]
    module
  have hY5 : dopri5Tableau.explicitStagesNonauto f t₀ s h_k 5 =
      h_k + (9017 / 3168 : ℝ) • dopri5Stages f t₀ s h_k 0 -
        (355 / 33 : ℝ) • dopri5Stages f t₀ s h_k 1 +
        (46732 / 5247 : ℝ) • dopri5Stages f t₀ s h_k 2 +
        (49 / 176 : ℝ) • dopri5Stages f t₀ s h_k 3 -
        (5103 / 18656 : ℝ) • dopri5Stages f t₀ s h_k 4 := by
    rw [ButcherTableau.explicitStagesNonauto_apply]
    change h_k + s • (∑ j : Fin 7, if (j : ℕ) < 5 then _ else 0) = _
    rw [sum_fin7_lt5, hY0, hY1, hY2, hY3, hY4,
      show dopri5Tableau.matrix 5 0 = 9017 / 3168 from rfl,
      show dopri5Tableau.matrix 5 1 = -355 / 33 from rfl,
      show dopri5Tableau.matrix 5 2 = 46732 / 5247 from rfl,
      show dopri5Tableau.matrix 5 3 = 49 / 176 from rfl,
      show dopri5Tableau.matrix 5 4 = -5103 / 18656 from rfl,
      show dopri5Tableau.nodes 0 = 0 from rfl,
      show dopri5Tableau.nodes 1 = 1 / 5 from rfl,
      show dopri5Tableau.nodes 2 = 3 / 10 from rfl,
      show dopri5Tableau.nodes 3 = 4 / 5 from rfl,
      show dopri5Tableau.nodes 4 = 8 / 9 from rfl, mul_zero, add_zero]
    simp only [smul_add, mul_comm s]
    rw [smul_comm s (9017 / 3168 : ℝ), smul_comm s (-355 / 33 : ℝ),
      smul_comm s (46732 / 5247 : ℝ), smul_comm s (49 / 176 : ℝ),
      smul_comm s (-5103 / 18656 : ℝ),
      ← dopri5Stages_zero f t₀ s h_k, ← dopri5Stages_one f t₀ s h_k,
      ← dopri5Stages_two f t₀ s h_k, ← dopri5Stages_three f t₀ s h_k,
      ← dopri5Stages_four f t₀ s h_k]
    module
  have hY6 : dopri5Tableau.explicitStagesNonauto f t₀ s h_k 6 =
      h_k + (35 / 384 : ℝ) • dopri5Stages f t₀ s h_k 0 +
        (500 / 1113 : ℝ) • dopri5Stages f t₀ s h_k 2 +
        (125 / 192 : ℝ) • dopri5Stages f t₀ s h_k 3 -
        (2187 / 6784 : ℝ) • dopri5Stages f t₀ s h_k 4 +
        (11 / 84 : ℝ) • dopri5Stages f t₀ s h_k 5 := by
    rw [ButcherTableau.explicitStagesNonauto_apply]
    change h_k + s • (∑ j : Fin 7, if (j : ℕ) < 6 then _ else 0) = _
    rw [sum_fin7_lt6, hY0, hY2, hY3, hY4, hY5,
      show dopri5Tableau.matrix 6 0 = 35 / 384 from rfl,
      show dopri5Tableau.matrix 6 1 = 0 from rfl,
      show dopri5Tableau.matrix 6 2 = 500 / 1113 from rfl,
      show dopri5Tableau.matrix 6 3 = 125 / 192 from rfl,
      show dopri5Tableau.matrix 6 4 = -2187 / 6784 from rfl,
      show dopri5Tableau.matrix 6 5 = 11 / 84 from rfl,
      show dopri5Tableau.nodes 0 = 0 from rfl,
      show dopri5Tableau.nodes 2 = 3 / 10 from rfl,
      show dopri5Tableau.nodes 3 = 4 / 5 from rfl,
      show dopri5Tableau.nodes 4 = 8 / 9 from rfl,
      show dopri5Tableau.nodes 5 = 1 from rfl]
    simp only [zero_mul, one_mul, zero_smul, add_zero, smul_add, mul_comm s]
    rw [smul_comm s (35 / 384 : ℝ), smul_comm s (500 / 1113 : ℝ),
      smul_comm s (125 / 192 : ℝ), smul_comm s (-2187 / 6784 : ℝ), smul_comm s (11 / 84 : ℝ),
      ← dopri5Stages_zero f t₀ s h_k, ← dopri5Stages_two f t₀ s h_k,
      ← dopri5Stages_three f t₀ s h_k, ← dopri5Stages_four f t₀ s h_k,
      ← dopri5Stages_five f t₀ s h_k]
    module
  exact ⟨hY0, hY1, hY2, hY3, hY4, hY5, hY6⟩

/-- Equivalence between `dopri5Step` and the general non-autonomous Butcher tableau step
`dopri5Tableau.explicitStepNonauto`. -/
theorem dopri5Step_eq_explicitStepNonauto {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (t₀ s : ℝ) (h_k : E) :
    dopri5Step f t₀ s h_k = dopri5Tableau.explicitStepNonauto f t₀ s h_k := by
  obtain ⟨hY0, _, hY2, hY3, hY4, hY5, _⟩ :=
    dopri5Tableau_explicitStagesNonauto_eq f t₀ s h_k
  rw [dopri5Step_def, ButcherTableau.explicitStepNonauto_eq_add_smul, Fin.sum_univ_seven]
  rw [hY0, hY2, hY3, hY4, hY5,
    show dopri5Tableau.weights 0 = 35 / 384 from rfl,
    show dopri5Tableau.weights 1 = 0 from rfl,
    show dopri5Tableau.weights 2 = 500 / 1113 from rfl,
    show dopri5Tableau.weights 3 = 125 / 192 from rfl,
    show dopri5Tableau.weights 4 = -2187 / 6784 from rfl,
    show dopri5Tableau.weights 5 = 11 / 84 from rfl,
    show dopri5Tableau.weights 6 = 0 from rfl,
    show dopri5Tableau.nodes 0 = 0 from rfl,
    show dopri5Tableau.nodes 2 = 3 / 10 from rfl,
    show dopri5Tableau.nodes 3 = 4 / 5 from rfl,
    show dopri5Tableau.nodes 4 = 8 / 9 from rfl,
    show dopri5Tableau.nodes 5 = 1 from rfl]
  simp only [zero_mul, one_mul, zero_smul, add_zero, smul_add, mul_comm s]
  rw [smul_comm s (35 / 384 : ℝ), smul_comm s (500 / 1113 : ℝ),
    smul_comm s (125 / 192 : ℝ), smul_comm s (-2187 / 6784 : ℝ), smul_comm s (11 / 84 : ℝ),
    ← dopri5Stages_zero f t₀ s h_k, ← dopri5Stages_two f t₀ s h_k,
    ← dopri5Stages_three f t₀ s h_k, ← dopri5Stages_four f t₀ s h_k,
    ← dopri5Stages_five f t₀ s h_k]
  module

/-- Equivalence between `dopri5EmbeddedStep` and the embedded Butcher tableau step
`dopri5EmbeddedTableau.explicitStepNonauto`. -/
theorem dopri5EmbeddedStep_eq_explicitStepNonauto {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (t₀ s : ℝ) (h_k : E) :
    dopri5EmbeddedStep f t₀ s h_k = dopri5EmbeddedTableau.explicitStepNonauto f t₀ s h_k := by
  have hstages : dopri5EmbeddedTableau.explicitStagesNonauto f t₀ s h_k =
      dopri5Tableau.explicitStagesNonauto f t₀ s h_k := by
    ext i
    suffices hrec : ∀ m : ℕ, ∀ j : Fin 7, j.1 = m →
        dopri5EmbeddedTableau.explicitStagesNonauto f t₀ s h_k j =
          dopri5Tableau.explicitStagesNonauto f t₀ s h_k j from hrec i.1 i rfl
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro j hj
      rw [ButcherTableau.explicitStagesNonauto_apply, ButcherTableau.explicitStagesNonauto_apply]
      congr 2
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      split_ifs with hl
      · rw [ih l.1 (hj ▸ hl) l rfl]; rfl
      · rfl
  obtain ⟨hY0, _, hY2, hY3, hY4, hY5, hY6⟩ :=
    dopri5Tableau_explicitStagesNonauto_eq f t₀ s h_k
  rw [dopri5EmbeddedStep_def, ButcherTableau.explicitStepNonauto_eq_add_smul, hstages,
    Fin.sum_univ_seven]
  rw [hY0, hY2, hY3, hY4, hY5, hY6,
    show dopri5EmbeddedTableau.weights 0 = 5179 / 57600 from rfl,
    show dopri5EmbeddedTableau.weights 1 = 0 from rfl,
    show dopri5EmbeddedTableau.weights 2 = 7571 / 16695 from rfl,
    show dopri5EmbeddedTableau.weights 3 = 393 / 640 from rfl,
    show dopri5EmbeddedTableau.weights 4 = -92097 / 339200 from rfl,
    show dopri5EmbeddedTableau.weights 5 = 187 / 2100 from rfl,
    show dopri5EmbeddedTableau.weights 6 = 1 / 40 from rfl,
    show dopri5EmbeddedTableau.nodes 0 = 0 from rfl,
    show dopri5EmbeddedTableau.nodes 2 = 3 / 10 from rfl,
    show dopri5EmbeddedTableau.nodes 3 = 4 / 5 from rfl,
    show dopri5EmbeddedTableau.nodes 4 = 8 / 9 from rfl,
    show dopri5EmbeddedTableau.nodes 5 = 1 from rfl,
    show dopri5EmbeddedTableau.nodes 6 = 1 from rfl]
  simp only [zero_mul, one_mul, zero_smul, add_zero, smul_add, mul_comm s]
  rw [smul_comm s (5179 / 57600 : ℝ), smul_comm s (7571 / 16695 : ℝ),
    smul_comm s (393 / 640 : ℝ), smul_comm s (-92097 / 339200 : ℝ),
    smul_comm s (187 / 2100 : ℝ), smul_comm s (1 / 40 : ℝ),
    ← dopri5Stages_zero f t₀ s h_k, ← dopri5Stages_two f t₀ s h_k,
    ← dopri5Stages_three f t₀ s h_k, ← dopri5Stages_four f t₀ s h_k,
    ← dopri5Stages_five f t₀ s h_k, ← dopri5Stages_six f t₀ s h_k]
  module

/-- On the scalar linear test ODE $y' = \lambda y$ with $z = s \lambda$, the 7-stage DOPRI5
update and its embedded 4th-order update equal $F_1(s \lambda) y$ and $F_2(s \lambda) y$. -/
theorem dopri5Step_scalar_linear (lam : ℂ) (t₀ s : ℝ) (y : ℂ) :
    dopri5Step (fun _ y ↦ lam * y) t₀ s y = dopri5Poly1 (s * lam) * y ∧
      dopri5EmbeddedStep (fun _ y ↦ lam * y) t₀ s y = dopri5Poly2 (s * lam) * y := by
  let z : ℂ := (s : ℂ) * lam
  have hk0 : dopri5Stages (fun _ y ↦ lam * y) t₀ s y 0 = z * y := by
    rw [dopri5Stages_zero, Complex.real_smul]; dsimp only [z]; ring
  have hk1 : dopri5Stages (fun _ y ↦ lam * y) t₀ s y 1 = (z + z ^ 2 / 5) * y := by
    rw [dopri5Stages_one, hk0]; simp only [Complex.real_smul]; push_cast; dsimp only [z]; ring
  have hk2 : dopri5Stages (fun _ y ↦ lam * y) t₀ s y 2 =
      (z + 3 * z ^ 2 / 10 + 9 * z ^ 3 / 200) * y := by
    rw [dopri5Stages_two, hk0, hk1]; simp only [Complex.real_smul]; push_cast; dsimp only [z]; ring
  have hk3 : dopri5Stages (fun _ y ↦ lam * y) t₀ s y 3 =
      (z + 4 * z ^ 2 / 5 + 8 * z ^ 3 / 25 + 4 * z ^ 4 / 25) * y := by
    rw [dopri5Stages_three, hk0, hk1, hk2]
    simp only [Complex.real_smul]; push_cast; dsimp only [z]; ring
  have hk4 : dopri5Stages (fun _ y ↦ lam * y) t₀ s y 4 =
      (z + 8 * z ^ 2 / 9 + 32 * z ^ 3 / 81 + 424 * z ^ 4 / 1215 -
        848 * z ^ 5 / 18225) * y := by
    rw [dopri5Stages_four, hk0, hk1, hk2, hk3]
    simp only [Complex.real_smul]; push_cast; dsimp only [z]; ring
  have hk5 : dopri5Stages (fun _ y ↦ lam * y) t₀ s y 5 =
      (z + z ^ 2 + z ^ 3 / 2 + 21 * z ^ 4 / 55 - 14 * z ^ 5 / 275 + 7 * z ^ 6 / 550) * y := by
    rw [dopri5Stages_five, hk0, hk1, hk2, hk3, hk4]
    simp only [Complex.real_smul]; push_cast; dsimp only [z]; ring
  have hk6 : dopri5Stages (fun _ y ↦ lam * y) t₀ s y 6 =
      (z + z ^ 2 + z ^ 3 / 2 + z ^ 4 / 6 + z ^ 5 / 24 + z ^ 6 / 120 + z ^ 7 / 600) * y := by
    rw [dopri5Stages_six, hk0, hk2, hk3, hk4, hk5]
    simp only [Complex.real_smul]; push_cast; dsimp only [z]; ring
  constructor
  · rw [dopri5Step_def, dopri5Poly1_def]; dsimp only
    rw [hk0, hk2, hk3, hk4, hk5]; simp only [Complex.real_smul]; push_cast; dsimp only [z]; ring
  · rw [dopri5EmbeddedStep_def, dopri5Poly2_def]; dsimp only
    rw [hk0, hk2, hk3, hk4, hk5, hk6]
    simp only [Complex.real_smul]; push_cast; dsimp only [z]; ring

/-- Canonical `EmbeddedButcherTableau.errorEstimate` bridge for `dopri5EmbeddedButcherTableau` on
autonomous vector fields `y ↦ f t₀ y`: the embedded error estimate equals the difference between
the 4th-order embedded step and the 5th-order primary step. -/
theorem dopri5EmbeddedButcherTableau_errorEstimate {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ℝ → E → E) (t₀ s : ℝ) (h_k : E) :
    dopri5EmbeddedButcherTableau.errorEstimate (fun y ↦ f t₀ y) s h_k
      (dopri5Tableau.explicitStages (fun y ↦ f t₀ y) s h_k) =
      dopri5EmbeddedStep (fun _ y ↦ f t₀ y) t₀ s h_k -
        dopri5Step (fun _ y ↦ f t₀ y) t₀ s h_k := by
  let g : E → E := fun y ↦ f t₀ y
  have hstages_auto :
      dopri5EmbeddedTableau.explicitStages g s h_k = dopri5Tableau.explicitStages g s h_k :=
    ButcherTableau.explicitStages_congr s h_k (fun _ _ _ ↦ rfl) (fun _ ↦ rfl)
  change dopri5EmbeddedButcherTableau.errorEstimate g s h_k
      (dopri5Tableau.explicitStages g s h_k) =
    dopri5EmbeddedStep (fun _ ↦ g) t₀ s h_k - dopri5Step (fun _ ↦ g) t₀ s h_k
  rw [dopri5EmbeddedStep_eq_explicitStepNonauto, dopri5Step_eq_explicitStepNonauto,
    ButcherTableau.explicitStepNonauto_const, ButcherTableau.explicitStepNonauto_const,
    ButcherTableau.explicitStep_apply, ButcherTableau.explicitStep_apply, hstages_auto]
  generalize dopri5Tableau.explicitStages g s h_k = Y
  rw [EmbeddedButcherTableau.errorEstimate_apply, EmbeddedButcherTableau.embeddedStageOut_apply,
    ButcherTableau.stageOut_apply, ButcherTableau.stageOut_apply, ButcherTableau.stageOut_apply]
  rfl

/-- Explicit non-degenerate intended-domain joint witness on `ℝ` for the DOPRI5 embedded error
estimator, FSAL seventh stage, and adaptive step-size selection formula with `g(y) = -y`,
`t₀ = 0`, `s = 1`, `h_k = 1`, and tolerance `eps = 1`. -/
theorem dopri5_adaptive_intended_domain_witness :
    let g : ℝ → ℝ := fun y ↦ -y
    let t₀ : ℝ := 0
    let s : ℝ := 1
    let h_k : ℝ := 1
    let eps : ℝ := 1
    let err : ℝ := ‖dopri5EmbeddedStep (fun _ y ↦ g y) t₀ s h_k -
      dopri5Step (fun _ y ↦ g y) t₀ s h_k‖
    err = 47 / 40000 ∧ 0 < err ∧
      dopri5EmbeddedButcherTableau.errorEstimate g s h_k (dopri5Tableau.explicitStages g s h_k) =
        dopri5EmbeddedStep (fun _ y ↦ g y) t₀ s h_k - dopri5Step (fun _ y ↦ g y) t₀ s h_k ∧
      dopri5Stages (fun _ y ↦ g y) t₀ s h_k 6 = s • g (dopri5Step (fun _ y ↦ g y) t₀ s h_k) ∧
      s < dopri5AdaptiveStepSize s eps err := by
  intro g t₀ s h_k eps err
  have hk0 : dopri5Stages (fun _ y ↦ g y) t₀ s h_k 0 = -1 := by
    rw [dopri5Stages_zero]; norm_num [g, s, h_k]
  have hk1 : dopri5Stages (fun _ y ↦ g y) t₀ s h_k 1 = -(4 / 5 : ℝ) := by
    rw [dopri5Stages_one, hk0]; norm_num [g, s, h_k]
  have hk2 : dopri5Stages (fun _ y ↦ g y) t₀ s h_k 2 = -(149 / 200 : ℝ) := by
    rw [dopri5Stages_two, hk0, hk1]; norm_num [g, s, h_k]
  have hk3 : dopri5Stages (fun _ y ↦ g y) t₀ s h_k 3 = -(9 / 25 : ℝ) := by
    rw [dopri5Stages_three, hk0, hk1, hk2]; norm_num [g, s, h_k]
  have hk4 : dopri5Stages (fun _ y ↦ g y) t₀ s h_k 4 = -(2017 / 18225 : ℝ) := by
    rw [dopri5Stages_four, hk0, hk1, hk2, hk3]; norm_num [g, s, h_k]
  have hk5 : dopri5Stages (fun _ y ↦ g y) t₀ s h_k 5 = -(3 / 55 : ℝ) := by
    rw [dopri5Stages_five, hk0, hk1, hk2, hk3, hk4]; norm_num [g, s, h_k]
  have hk6 : dopri5Stages (fun _ y ↦ g y) t₀ s h_k 6 = -(221 / 600 : ℝ) := by
    rw [dopri5Stages_six, hk0, hk2, hk3, hk4, hk5]; norm_num [g, s, h_k]
  have hstep_val : dopri5Step (fun _ y ↦ g y) t₀ s h_k = 221 / 600 := by
    rw [dopri5Step_def]; dsimp only; rw [hk0, hk2, hk3, hk4, hk5]; norm_num [h_k]
  have hemb_val : dopri5EmbeddedStep (fun _ y ↦ g y) t₀ s h_k = 44059 / 120000 := by
    rw [dopri5EmbeddedStep_def]; dsimp only; rw [hk0, hk2, hk3, hk4, hk5, hk6]; norm_num [h_k]
  have hdiff : dopri5EmbeddedStep (fun _ y ↦ g y) t₀ s h_k -
      dopri5Step (fun _ y ↦ g y) t₀ s h_k = -(47 / 40000 : ℝ) := by
    rw [hemb_val, hstep_val]; norm_num
  have herr_eq : err = 47 / 40000 := by
    dsimp only [err]
    rw [hdiff, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num)]
  have herr_pos : 0 < err := by rw [herr_eq]; norm_num
  have herr_est :
      dopri5EmbeddedButcherTableau.errorEstimate g s h_k (dopri5Tableau.explicitStages g s h_k) =
        dopri5EmbeddedStep (fun _ y ↦ g y) t₀ s h_k - dopri5Step (fun _ y ↦ g y) t₀ s h_k :=
    dopri5EmbeddedButcherTableau_errorEstimate (fun _ y ↦ g y) t₀ s h_k
  have hfsal :
      dopri5Stages (fun _ y ↦ g y) t₀ s h_k 6 = s • g (dopri5Step (fun _ y ↦ g y) t₀ s h_k) :=
    dopri5Stages_six_fsal g t₀ s h_k
  have hstep : s < dopri5AdaptiveStepSize s eps err := by
    rw [dopri5AdaptiveStepSize_gt_iff zero_lt_one zero_lt_one herr_pos, herr_eq]
    norm_num [s, eps]
  exact ⟨herr_eq, herr_pos, herr_est, hfsal, hstep⟩

end ButcherTableauRealization

/-! ### Dahlquist Stability Functions and Non-$A$-Stability of DOPRI5 -/

section StabilityFunctionAndBarrier

private lemma dopri5_complexMatrix_mulVec_one :
    Matrix.mulVec (dopri5Tableau.complexMatrix ^ 1) 1 =
      ![0, 1 / 5, 3 / 10, 4 / 5, 8 / 9, 1, 1] := by
  rw [pow_one]
  ext i
  fin_cases i <;>
    simp [ButcherTableau.complexMatrix_apply, dopri5Tableau, Matrix.mulVec,
      dotProduct, Fin.sum_univ_seven] <;>
    norm_num

private lemma dopri5_complexMatrix_sq_mulVec_one :
    Matrix.mulVec (dopri5Tableau.complexMatrix ^ 2) 1 =
      ![0, 0, 9 / 200, 8 / 25, 32 / 81, 1 / 2, 1 / 2] := by
  rw [pow_succ', ← Matrix.mulVec_mulVec, dopri5_complexMatrix_mulVec_one]
  ext i
  fin_cases i <;>
    simp [ButcherTableau.complexMatrix_apply, dopri5Tableau, Matrix.mulVec,
      dotProduct, Fin.sum_univ_seven] <;>
    norm_num

private lemma dopri5_complexMatrix_pow3_mulVec_one :
    Matrix.mulVec (dopri5Tableau.complexMatrix ^ 3) 1 =
      ![0, 0, 0, 4 / 25, 424 / 1215, 21 / 55, 1 / 6] := by
  rw [pow_succ', ← Matrix.mulVec_mulVec, dopri5_complexMatrix_sq_mulVec_one]
  ext i
  fin_cases i <;>
    simp [ButcherTableau.complexMatrix_apply, dopri5Tableau, Matrix.mulVec,
      dotProduct, Fin.sum_univ_seven] <;>
    norm_num

private lemma dopri5_complexMatrix_pow4_mulVec_one :
    Matrix.mulVec (dopri5Tableau.complexMatrix ^ 4) 1 =
      ![0, 0, 0, 0, -848 / 18225, -14 / 275, 1 / 24] := by
  rw [pow_succ', ← Matrix.mulVec_mulVec, dopri5_complexMatrix_pow3_mulVec_one]
  ext i
  fin_cases i <;>
    simp [ButcherTableau.complexMatrix_apply, dopri5Tableau, Matrix.mulVec,
      dotProduct, Fin.sum_univ_seven] <;>
    norm_num

private lemma dopri5_complexMatrix_pow5_mulVec_one :
    Matrix.mulVec (dopri5Tableau.complexMatrix ^ 5) 1 =
      ![0, 0, 0, 0, 0, 7 / 550, 1 / 120] := by
  rw [pow_succ', ← Matrix.mulVec_mulVec, dopri5_complexMatrix_pow4_mulVec_one]
  ext i
  fin_cases i <;>
    simp [ButcherTableau.complexMatrix_apply, dopri5Tableau, Matrix.mulVec,
      dotProduct, Fin.sum_univ_seven] <;>
    norm_num

private lemma dopri5_complexMatrix_pow6_mulVec_one :
    Matrix.mulVec (dopri5Tableau.complexMatrix ^ 6) 1 =
      ![0, 0, 0, 0, 0, 0, 1 / 600] := by
  rw [pow_succ', ← Matrix.mulVec_mulVec, dopri5_complexMatrix_pow5_mulVec_one]
  ext i
  fin_cases i <;>
    simp [ButcherTableau.complexMatrix_apply, dopri5Tableau, Matrix.mulVec,
      dotProduct, Fin.sum_univ_seven]
  norm_num

/-- The Dahlquist stability function of `dopri5Tableau` equals $F_1(z)$. -/
theorem dopri5Tableau_stabilityFunction (z : ℂ) :
    dopri5Tableau.stabilityFunction z = dopri5Poly1 z := by
  rw [isExplicit_dopri5Tableau.stabilityFunction_eq_eval_explicitStabilityPoly z,
    ButcherTableau.explicitStabilityPoly_def, Polynomial.eval_add, Polynomial.eval_one,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, Matrix.one_mulVec, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, zero_add]
  rw [dopri5_complexMatrix_mulVec_one, dopri5_complexMatrix_sq_mulVec_one,
    dopri5_complexMatrix_pow3_mulVec_one, dopri5_complexMatrix_pow4_mulVec_one,
    dopri5_complexMatrix_pow5_mulVec_one, dopri5_complexMatrix_pow6_mulVec_one, dopri5Poly1_def]
  simp only [ButcherTableau.complexWeights_apply, dopri5Tableau, dotProduct, Fin.sum_univ_seven,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Pi.one_apply]
  norm_num
  ring

/-- The Dahlquist stability function of `dopri5EmbeddedTableau` equals $F_2(z)$. -/
theorem dopri5EmbeddedTableau_stabilityFunction (z : ℂ) :
    dopri5EmbeddedTableau.stabilityFunction z = dopri5Poly2 z := by
  have hmat : dopri5EmbeddedTableau.complexMatrix = dopri5Tableau.complexMatrix := rfl
  rw [isExplicit_dopri5EmbeddedTableau.stabilityFunction_eq_eval_explicitStabilityPoly z,
    ButcherTableau.explicitStabilityPoly_def, Polynomial.eval_add, Polynomial.eval_one,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [hmat, pow_zero, Matrix.one_mulVec, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, zero_add]
  rw [dopri5_complexMatrix_mulVec_one, dopri5_complexMatrix_sq_mulVec_one,
    dopri5_complexMatrix_pow3_mulVec_one, dopri5_complexMatrix_pow4_mulVec_one,
    dopri5_complexMatrix_pow5_mulVec_one, dopri5_complexMatrix_pow6_mulVec_one, dopri5Poly2_def]
  simp only [ButcherTableau.complexWeights_apply, dopri5EmbeddedTableau, dotProduct,
    Fin.sum_univ_seven, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Pi.one_apply]
  norm_num
  ring

/-- The fifth-order DOPRI5 tableau is not $A$-stable. -/
theorem not_isAStable_dopri5Tableau : ¬ dopri5Tableau.IsAStable :=
  isExplicit_dopri5Tableau.not_isAStable (by
    simp [dopri5Tableau, Fin.sum_univ_seven]
    norm_num)

/-- The embedded fourth-order DOPRI5 tableau is not $A$-stable. -/
theorem not_isAStable_dopri5EmbeddedTableau : ¬ dopri5EmbeddedTableau.IsAStable :=
  isExplicit_dopri5EmbeddedTableau.not_isAStable (by
    simp [dopri5EmbeddedTableau, Fin.sum_univ_seven]
    norm_num)

end StabilityFunctionAndBarrier

end Papers.arxiv_2204_08621
