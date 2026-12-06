module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Henrik Metsch, Jonathan Neuhauser,
   Jerome Jouffroy, Taous-Meriem Laleg-Kirati, Johann Reger, "Accelerating Extremum Seeking
   Convergence by Richardson Extrapolation Methods", arXiv:2203.11696 (v1),
   https://arxiv.org/abs/2203.11696. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11696.DriftConvergence
public import Papers.arxiv_2203_11696.DriftSeriesSolution
public import Papers.arxiv_2203_11696.DriftHierarchy
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Drift-Modified Limit Extraction Laws and Quantitative Error Bounds

This module formalizes Corollary III.3 and the accompanying zeroth-order
three-point and first-order six-point limit extraction laws of Metsch, Neuhauser, Jouffroy,
Laleg-Kirati, and Reger, *Accelerating Extremum Seeking Convergence by Richardson Extrapolation
Methods* (`arXiv:2203.11696v1`), proved under standard Lean axioms.

## Main declarations

### Zeroth-order three-point extraction laws and Lipschitz stability
- `Papers.arxiv_2203_11696.drift_zeroth_order_z_shift`,
  `Papers.arxiv_2203_11696.drift_zeroth_order_z_recurrence`,
  `Papers.arxiv_2203_11696.drift_zeroth_order_y_relation`,
  `Papers.arxiv_2203_11696.drift_corollary_extractL_exact`,
  `Papers.arxiv_2203_11696.drift_corollary_extractL_on_z0`,
  `Papers.arxiv_2203_11696.drift_corollary_extractL_on_linearDither`:
  period-shift recurrence and exact recovery of the limit $L$ from three period-spaced samples of
  $h(t) = L + (z_0(t))^{-1}$.
- `Papers.arxiv_2203_11696.drift_corollary_extractL_asymptotic`,
  `Papers.arxiv_2203_11696.driftExtractLLipConst`,
  `Papers.arxiv_2203_11696.drift_extractL_lipschitz_bound`:
  exact perturbation remainder identity and quantitative Lipschitz stability estimate for
  `driftExtractL`.

### First-order six-point implicit extraction law
- `Papers.arxiv_2203_11696.drift_first_order_z_recurrence_explicit`,
  `Papers.arxiv_2203_11696.drift_first_order_z_recurrence_of_eq`:
  six-point linear annihilation recurrence for the $\mathcal{O}(\delta^2)$-truncated drift mode
  expansion.
- `Papers.arxiv_2203_11696.drift_first_order_implicit_law`,
  `Papers.arxiv_2203_11696.drift_first_order_implicit_law_shifted`:
  implicit six-point polynomial extraction equation on unshifted and time-shifted drift samples.
- `Papers.arxiv_2203_11696.drift_first_order_riccati_residual_bound`:
  explicit $\mathcal{O}(\delta^2)$ six-point annihilator residual bound for actual solutions of
  the drift Riccati ODE on $[0, \frac{1}{2\delta}]$ under $\Gamma < 1$.
- `Papers.arxiv_2203_11696.drift_first_order_mu3_factored_counterexample`,
  `Papers.arxiv_2203_11696.drift_first_order_mu3_factored_counterexample_at_two_one`:
  counterexamples refuting the printed factored expression for $\mu_3$ with an extra factor $A$.

### Genuine $\mathcal{O}(\delta)$ error bounds on solutions of the drift Riccati ODE
- `Papers.arxiv_2203_11696.drift_riccati_exists_on_fixed_horizon`:
  fixed-horizon Picard-Lindelöf existence and uniform boundedness of solutions to the drift
  Riccati ODE on $[0, T_{\max}]$ for all sufficiently small $\delta \ge 0$.
- `Papers.arxiv_2203_11696.drift_riccati_sub_z0_fixed_horizon_bound`:
  fixed-horizon Grönwall bound $|z(s) - z_0(s)| \le C \delta$ on $[0, T_{\max}]$.
- `Papers.arxiv_2203_11696.drift_corollary_extractL_riccati_isBigO_delta`:
  asymptotic $\mathcal{O}(\delta)$ extraction error as $\delta \to 0^+$ for any family of
  solutions to the drift Riccati ODE on $[0, t + 2T]$.
- `Papers.arxiv_2203_11696.drift_corollary_extractL_riccati_on_horizon`:
  explicit extraction error bound on $[0, \frac{1}{2\delta}]$ under the convergence criterion
  $\Gamma < 1$.

### Full drift-modified extremum seeking loop extraction error bound
- `Papers.arxiv_2203_11696.drift_corollary_extractL_full_loop_bound`:
  combined $\mathcal{O}(\delta) + \mathcal{O}(\epsilon^2)$ quantitative extraction error bound
  for actual solutions of the full drift loop ODE coupled with the drift Riccati ODE.

## Source correspondence
- Section III.B, Corollary III.3, Equations (18)–(19) and Supplementary
  Section H: all declarations in this module.

## Formalization notes
- In Section III.B (Eq. (19) commentary) and Supplementary Section H, the factored form of $\mu_3$
  contains a spurious factor $A$ in the $B(1+A)(1+A+A^2)$ term. Both the general parametric
  counterexample `drift_first_order_mu3_factored_counterexample` and the numerical witness
  `drift_first_order_mu3_factored_counterexample_at_two_one` demonstrate that the printed factored
  expression fails to annihilate the constant mode $z(t) = 1$, whereas the corrected formula
  $A + B(1+A)(1+A+A^2) + B^2 A(1+A+A^2)$ annihilates every first-order mode expansion.
-/

public section

namespace Papers.arxiv_2203_11696

/-! ### Part 1: Zeroth-Order Three-Point Extraction Laws and Lipschitz Stability -/

/-- Period-shift formula for a zeroth-order mode function $z(t) = p_0(t) + e^{\epsilon t} p_1(t)$
with $T$-periodic $p_0, p_1$: $z(t + nT) = p_0(t) + A^n e^{\epsilon t} p_1(t)$ where
$A = e^{\epsilon T}$. -/
theorem drift_zeroth_order_z_shift {ε T : ℝ} {p₀ p₁ z : ℝ → ℝ}
    (hp₀ : Function.Periodic p₀ T) (hp₁ : Function.Periodic p₁ T)
    (hz : ∀ t : ℝ, z t = p₀ t + Real.exp (ε * t) * p₁ t) (n : ℕ) (t : ℝ) :
    z (t + (n : ℝ) * T) = p₀ t + (Real.exp (ε * T)) ^ n * (Real.exp (ε * t) * p₁ t) := by
  rw [hz (t + (n : ℝ) * T), hp₀.nat_mul n t, hp₁.nat_mul n t]
  have hexp : Real.exp (ε * (t + (n : ℝ) * T)) = (Real.exp (ε * T)) ^ n * Real.exp (ε * t) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

/-- Second-order linear recurrence for period shifts of $z(t) = p_0(t) + e^{\epsilon t} p_1(t)$
with $T$-periodic $p_0, p_1$ and $A = e^{\epsilon T}$:
$z(t + (n+2)T) - (1 + A) z(t + (n+1)T) + A z(t + nT) = 0$. -/
theorem drift_zeroth_order_z_recurrence {ε T : ℝ} {p₀ p₁ z : ℝ → ℝ}
    (hp₀ : Function.Periodic p₀ T) (hp₁ : Function.Periodic p₁ T)
    (hz : ∀ t : ℝ, z t = p₀ t + Real.exp (ε * t) * p₁ t) (n : ℕ) (t : ℝ) :
    let A : ℝ := Real.exp (ε * T)
    z (t + ((n + 2 : ℕ) : ℝ) * T) - (1 + A) * z (t + ((n + 1 : ℕ) : ℝ) * T) +
      A * z (t + (n : ℝ) * T) = 0 := by
  intro A
  rw [drift_zeroth_order_z_shift hp₀ hp₁ hz (n + 2) t,
    drift_zeroth_order_z_shift hp₀ hp₁ hz (n + 1) t, drift_zeroth_order_z_shift hp₀ hp₁ hz n t]
  dsimp [A]; ring

/-- Reciprocal relation for $y_k = z_k^{-1}$: if $z_0, z_1, z_2 \neq 0$ satisfy
$z_2 - (1 + A) z_1 + A z_0 = 0$, then $y_0 y_1 - (1 + A) y_0 y_2 + A y_1 y_2 = 0$. -/
theorem drift_zeroth_order_y_relation {A z₀ z₁ z₂ : ℝ}
    (hz₀ : z₀ ≠ 0) (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hrec : z₂ - (1 + A) * z₁ + A * z₀ = 0) :
    let y₀ : ℝ := z₀⁻¹
    let y₁ : ℝ := z₁⁻¹
    let y₂ : ℝ := z₂⁻¹
    y₀ * y₁ - (1 + A) * y₀ * y₂ + A * y₁ * y₂ = 0 := by
  intro y₀ y₁ y₂; dsimp [y₀, y₁, y₂]; field_simp [hz₀, hz₁, hz₂]; linarith

/-- Exact zeroth-order limit recovery: if $z_0, z_1, z_2 \neq 0$ satisfy
$z_2 - (1 + A) z_1 + A z_0 = 0$ and $h_k = L + z_k^{-1}$ has non-vanishing denominator
$-h_2 + (1 + A) h_1 - A h_0 \neq 0$, then `driftExtractL A h₀ h₁ h₂ = L`. -/
theorem drift_corollary_extractL_exact (L A : ℝ) {z₀ z₁ z₂ : ℝ}
    (hz₀ : z₀ ≠ 0) (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hrec : z₂ - (1 + A) * z₁ + A * z₀ = 0)
    (hdenom : -(L + z₂⁻¹) + (1 + A) * (L + z₁⁻¹) - A * (L + z₀⁻¹) ≠ 0) :
    driftExtractL A (L + z₀⁻¹) (L + z₁⁻¹) (L + z₂⁻¹) = L := by
  have hy := drift_zeroth_order_y_relation hz₀ hz₁ hz₂ hrec
  dsimp at hy
  rw [driftExtractL_def, div_eq_iff hdenom]
  linarith

/-- Connection of the zeroth-order extraction formula to the zeroth-order drift ODE solution $z_0$:
for any hierarchy solution $z$ with $\omega > 0$ and $\epsilon \neq 0$, putting
$T = \frac{2\pi}{\omega}$, $A = e^{\epsilon T}$, and $h(t) = L + (z_0(t))^{-1}$,
`driftExtractL A (h t) (h (t + T)) (h (t + 2 * T)) = L` whenever the samples and denominator are
non-zero. -/
theorem drift_corollary_extractL_on_z0 (L : ℝ) {ε ω q₀ δ z₀_init : ℝ}
    (hω : 0 < ω) (hε : ε ≠ 0) {z : ℕ → ℝ → ℝ}
    (hz : IsDriftPerturbHierarchy ε ω q₀ δ z₀_init z) {t : ℝ}
    (hz₀ : z 0 t ≠ 0) (hz₁ : z 0 (t + 2 * Real.pi / ω) ≠ 0)
    (hz₂ : z 0 (t + 2 * (2 * Real.pi / ω)) ≠ 0)
    (hdenom : -(L + (z 0 (t + 2 * (2 * Real.pi / ω)))⁻¹) +
        (1 + Real.exp (ε * (2 * Real.pi / ω))) * (L + (z 0 (t + 2 * Real.pi / ω))⁻¹) -
        Real.exp (ε * (2 * Real.pi / ω)) * (L + (z 0 t)⁻¹) ≠ 0) :
    let T : ℝ := 2 * Real.pi / ω
    let A : ℝ := Real.exp (ε * T)
    let h : ℝ → ℝ := fun s ↦ L + (z 0 s)⁻¹
    driftExtractL A (h t) (h (t + T)) (h (t + 2 * T)) = L := by
  intro T A h
  obtain ⟨p₀, p₁, hp₀_per, hp₁_per, _, _, hz0_eq⟩ := supplemma2_zero hω hε hz
  have hrec0 := drift_zeroth_order_z_recurrence hp₀_per hp₁_per hz0_eq 0 t
  dsimp at hrec0
  have hrec : z 0 (t + 2 * T) - (1 + A) * z 0 (t + T) + A * z 0 t = 0 := by
    simpa [T, A] using hrec0
  exact drift_corollary_extractL_exact L A hz₀ hz₁ hz₂ hrec hdenom

/-- Exact zeroth-order limit recovery on the canonical unperturbed solution
`z₀ = linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))`. -/
theorem drift_corollary_extractL_on_linearDither (L : ℝ) {ε ω z₀_init t : ℝ}
    (hω : 0 < ω) (hε : ε ≠ 0)
    (hz₀ : linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u)) t ≠ 0)
    (hz₁ : linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
      (t + 2 * Real.pi / ω) ≠ 0)
    (hz₂ : linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
      (t + 2 * (2 * Real.pi / ω)) ≠ 0)
    (hdenom : -(L + (linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
          (t + 2 * (2 * Real.pi / ω)))⁻¹) +
        (1 + Real.exp (ε * (2 * Real.pi / ω))) *
          (L + (linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
            (t + 2 * Real.pi / ω))⁻¹) -
        Real.exp (ε * (2 * Real.pi / ω)) *
          (L + (linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u)) t)⁻¹) ≠ 0) :
    let T : ℝ := 2 * Real.pi / ω
    let A : ℝ := Real.exp (ε * T)
    let z₀ : ℝ → ℝ := linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
    driftExtractL A (L + (z₀ t)⁻¹) (L + (z₀ (t + T))⁻¹) (L + (z₀ (t + 2 * T))⁻¹) = L := by
  have hhier : IsDriftPerturbHierarchy ε ω 0 0 z₀_init (driftPerturbSeq ε ω 0 0 z₀_init) :=
    driftPerturbSeq_isHierarchy hω.ne'
  have hres := drift_corollary_extractL_on_z0 L hω hε hhier (t := t)
    (by simpa [driftPerturbSeq_zero] using hz₀)
    (by simpa [driftPerturbSeq_zero] using hz₁)
    (by simpa [driftPerturbSeq_zero] using hz₂)
    (by simpa [driftPerturbSeq_zero] using hdenom)
  simpa [driftPerturbSeq_zero] using hres

/-- Perturbation remainder identity for the zeroth-order extraction scheme when perturbed samples
$\tilde{h}_k = h_k + e_k$ differ from exact zeroth-order samples $h_k$ by errors $e_0, e_1, e_2$. -/
theorem drift_corollary_extractL_asymptotic (L A h₀ h₁ h₂ e₀ e₁ e₂ : ℝ)
    (hdenom0 : -h₂ + (1 + A) * h₁ - A * h₀ ≠ 0) (hexact : driftExtractL A h₀ h₁ h₂ = L)
    (hdenom : -(h₂ + e₂) + (1 + A) * (h₁ + e₁) - A * (h₀ + e₀) ≠ 0) :
    driftExtractL A (h₀ + e₀) (h₁ + e₁) (h₂ + e₂) - L =
      ((h₁ - (1 + A) * h₂ + A * L) * e₀ + (h₀ + A * h₂ - (1 + A) * L) * e₁ +
        (-(1 + A) * h₀ + A * h₁ + L) * e₂ + (e₁ * e₀ - (1 + A) * e₂ * e₀ + A * e₂ * e₁)) /
      (-(h₂ + e₂) + (1 + A) * (h₁ + e₁) - A * (h₀ + e₀)) := by
  rw [driftExtractL_def] at hexact ⊢
  have h0 : h₁ * h₀ - (1 + A) * h₂ * h₀ + A * h₂ * h₁ =
      L * (-h₂ + (1 + A) * h₁ - A * h₀) := (div_eq_iff hdenom0).mp hexact
  apply mul_right_cancel₀ hdenom
  rw [sub_mul, div_mul_cancel₀ _ hdenom, div_mul_cancel₀ _ hdenom]
  linarith

/-- Explicit local Lipschitz stability constant for the three-point limit extraction map
`driftExtractL A` around exact samples `(h₀, h₁, h₂)` with exact value `L`. -/
noncomputable def driftExtractLLipConst (L A h₀ h₁ h₂ : ℝ) : ℝ :=
  let D₀ : ℝ := -h₂ + (1 + A) * h₁ - A * h₀
  (2 / |D₀|) * (|h₁ - (1 + A) * h₂ + A * L| + |h₀ + A * h₂ - (1 + A) * L| +
    |-(1 + A) * h₀ + A * h₁ + L| + |D₀| / 2)

/-- Unfolding lemma for `driftExtractLLipConst`. -/
theorem driftExtractLLipConst_def (L A h₀ h₁ h₂ : ℝ) :
    driftExtractLLipConst L A h₀ h₁ h₂ =
      (2 / |-h₂ + (1 + A) * h₁ - A * h₀|) *
        (|h₁ - (1 + A) * h₂ + A * L| + |h₀ + A * h₂ - (1 + A) * L| +
          |-(1 + A) * h₀ + A * h₁ + L| + |-h₂ + (1 + A) * h₁ - A * h₀| / 2) := by rfl

/-- Non-negativity of `driftExtractLLipConst`. -/
theorem driftExtractLLipConst_nonneg (L A h₀ h₁ h₂ : ℝ) :
    0 ≤ driftExtractLLipConst L A h₀ h₁ h₂ := by
  rw [driftExtractLLipConst_def]; positivity

/-- Quantitative Lipschitz stability bound for `driftExtractL`: if `driftExtractL A h₀ h₁ h₂ = L`
with denominator $D_0 = -h_2 + (1 + A) h_1 - A h_0 \neq 0$, and perturbations $e_0, e_1, e_2$
satisfy $|e_k| \le \eta$ with $(1 + |1 + A| + |A|) \eta \le |D_0| / 2$, then the perturbed
denominator is non-zero and
$|\hat{L}(A; h_0 + e_0, h_1 + e_1, h_2 + e_2) - L| \le
\mathrm{driftExtractLLipConst}(L, A, h_0, h_1, h_2) \cdot \eta$. -/
theorem drift_extractL_lipschitz_bound (L A h₀ h₁ h₂ e₀ e₁ e₂ η : ℝ)
    (hdenom0 : -h₂ + (1 + A) * h₁ - A * h₀ ≠ 0)
    (hexact : driftExtractL A h₀ h₁ h₂ = L)
    (hη : 0 ≤ η) (he₀ : |e₀| ≤ η) (he₁ : |e₁| ≤ η) (he₂ : |e₂| ≤ η)
    (hsmall : (1 + |1 + A| + |A|) * η ≤ |-h₂ + (1 + A) * h₁ - A * h₀| / 2) :
    |driftExtractL A (h₀ + e₀) (h₁ + e₁) (h₂ + e₂) - L| ≤
      driftExtractLLipConst L A h₀ h₁ h₂ * η := by
  let D₀ : ℝ := -h₂ + (1 + A) * h₁ - A * h₀
  let D : ℝ := -(h₂ + e₂) + (1 + A) * (h₁ + e₁) - A * (h₀ + e₀)
  have hD₀_pos : 0 < |D₀| := abs_pos.mpr hdenom0
  have hD_diff : |D - D₀| ≤ (1 + |1 + A| + |A|) * η := by
    have heq : D - D₀ = -e₂ + (1 + A) * e₁ - A * e₀ := by dsimp [D, D₀]; ring
    rw [heq]
    have h1 : |-e₂ + (1 + A) * e₁ - A * e₀| ≤ |-e₂| + |(1 + A) * e₁| + |A * e₀| := by
      have ha := abs_sub (-e₂ + (1 + A) * e₁) (A * e₀)
      have hb := abs_add_le (-e₂) ((1 + A) * e₁)
      linarith
    rw [abs_neg, abs_mul, abs_mul] at h1
    have hm1 : |1 + A| * |e₁| ≤ |1 + A| * η := mul_le_mul_of_nonneg_left he₁ (abs_nonneg _)
    have hm0 : |A| * |e₀| ≤ |A| * η := mul_le_mul_of_nonneg_left he₀ (abs_nonneg _)
    linarith
  have hD_lo : |D₀| / 2 ≤ |D| := by
    have hrev : |D₀| - |D| ≤ |D - D₀| := by
      have h := abs_sub_abs_le_abs_sub D₀ D
      rwa [abs_sub_comm D₀ D] at h
    linarith
  have hD_pos : 0 < |D| := lt_of_lt_of_le (half_pos hD₀_pos) hD_lo
  have hD_ne : D ≠ 0 := abs_pos.mp hD_pos
  rw [drift_corollary_extractL_asymptotic L A h₀ h₁ h₂ e₀ e₁ e₂ hdenom0 hexact hD_ne, abs_div]
  have hquad : |e₁ * e₀ - (1 + A) * e₂ * e₀ + A * e₂ * e₁| ≤ (|D₀| / 2) * η := by
    have h1 : |e₁ * e₀ - (1 + A) * e₂ * e₀ + A * e₂ * e₁| ≤
        |e₁ * e₀| + |(1 + A) * e₂ * e₀| + |A * e₂ * e₁| := by
      have ha := abs_add_le (e₁ * e₀ - (1 + A) * e₂ * e₀) (A * e₂ * e₁)
      have hb := abs_sub (e₁ * e₀) ((1 + A) * e₂ * e₀)
      linarith
    have hq0 : |e₁ * e₀| ≤ η * η := by
      rw [abs_mul]; exact mul_le_mul he₁ he₀ (abs_nonneg _) hη
    have hq1 : |(1 + A) * e₂ * e₀| ≤ |1 + A| * (η * η) := by
      rw [abs_mul, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul he₂ he₀ (abs_nonneg _) hη) (abs_nonneg _)
    have hq2 : |A * e₂ * e₁| ≤ |A| * (η * η) := by
      rw [abs_mul, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul he₂ he₁ (abs_nonneg _) hη) (abs_nonneg _)
    have hsum : |e₁ * e₀ - (1 + A) * e₂ * e₀ + A * e₂ * e₁| ≤
        ((1 + |1 + A| + |A|) * η) * η := by linarith
    exact hsum.trans (mul_le_mul_of_nonneg_right hsmall hη)
  have hnum : |(h₁ - (1 + A) * h₂ + A * L) * e₀ + (h₀ + A * h₂ - (1 + A) * L) * e₁ +
      (-(1 + A) * h₀ + A * h₁ + L) * e₂ + (e₁ * e₀ - (1 + A) * e₂ * e₀ + A * e₂ * e₁)| ≤
      (|h₁ - (1 + A) * h₂ + A * L| + |h₀ + A * h₂ - (1 + A) * L| +
        |-(1 + A) * h₀ + A * h₁ + L| + |D₀| / 2) * η := by
    have htri : |(h₁ - (1 + A) * h₂ + A * L) * e₀ + (h₀ + A * h₂ - (1 + A) * L) * e₁ +
        (-(1 + A) * h₀ + A * h₁ + L) * e₂ + (e₁ * e₀ - (1 + A) * e₂ * e₀ + A * e₂ * e₁)| ≤
        |(h₁ - (1 + A) * h₂ + A * L) * e₀| + |(h₀ + A * h₂ - (1 + A) * L) * e₁| +
          |(-(1 + A) * h₀ + A * h₁ + L) * e₂| + |e₁ * e₀ - (1 + A) * e₂ * e₀ + A * e₂ * e₁| := by
      have ha := abs_add_le
        ((h₁ - (1 + A) * h₂ + A * L) * e₀ + (h₀ + A * h₂ - (1 + A) * L) * e₁ +
          (-(1 + A) * h₀ + A * h₁ + L) * e₂)
        (e₁ * e₀ - (1 + A) * e₂ * e₀ + A * e₂ * e₁)
      have hb := abs_add_le
        ((h₁ - (1 + A) * h₂ + A * L) * e₀ + (h₀ + A * h₂ - (1 + A) * L) * e₁)
        ((-(1 + A) * h₀ + A * h₁ + L) * e₂)
      have hc := abs_add_le
        ((h₁ - (1 + A) * h₂ + A * L) * e₀)
        ((h₀ + A * h₂ - (1 + A) * L) * e₁)
      linarith
    have hb0 : |(h₁ - (1 + A) * h₂ + A * L) * e₀| ≤ |h₁ - (1 + A) * h₂ + A * L| * η := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left he₀ (abs_nonneg _)
    have hb1 : |(h₀ + A * h₂ - (1 + A) * L) * e₁| ≤ |h₀ + A * h₂ - (1 + A) * L| * η := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left he₁ (abs_nonneg _)
    have hb2 : |(-(1 + A) * h₀ + A * h₁ + L) * e₂| ≤ |-(1 + A) * h₀ + A * h₁ + L| * η := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left he₂ (abs_nonneg _)
    linarith
  have hdiv1 : |(h₁ - (1 + A) * h₂ + A * L) * e₀ + (h₀ + A * h₂ - (1 + A) * L) * e₁ +
      (-(1 + A) * h₀ + A * h₁ + L) * e₂ + (e₁ * e₀ - (1 + A) * e₂ * e₀ + A * e₂ * e₁)| / |D| ≤
      (|h₁ - (1 + A) * h₂ + A * L| + |h₀ + A * h₂ - (1 + A) * L| +
        |-(1 + A) * h₀ + A * h₁ + L| + |D₀| / 2) * η / (|D₀| / 2) := by
    calc
      _ ≤ ((|h₁ - (1 + A) * h₂ + A * L| + |h₀ + A * h₂ - (1 + A) * L| +
            |-(1 + A) * h₀ + A * h₁ + L| + |D₀| / 2) * η) / |D| :=
          div_le_div_of_nonneg_right hnum hD_pos.le
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (half_pos hD₀_pos) hD_lo
  have hrhs : (|h₁ - (1 + A) * h₂ + A * L| + |h₀ + A * h₂ - (1 + A) * L| +
      |-(1 + A) * h₀ + A * h₁ + L| + |D₀| / 2) * η / (|D₀| / 2) =
      driftExtractLLipConst L A h₀ h₁ h₂ * η := by
    rw [driftExtractLLipConst_def]
    have hD₀_ne : |D₀| ≠ 0 := hD₀_pos.ne'
    dsimp [D₀]; field_simp [hD₀_ne]
  exact hdiv1.trans hrhs.le

/-! ### Part 2: First-Order Six-Point Implicit Extraction Law (Corollary III.3) -/

/-- Explicit six-point linear annihilation recurrence for any first-order truncated drift
expansion $z(t) = p_0(t) + e^{\epsilon t} p_1(t) + e^{-\delta t}(p_2(t) + e^{\epsilon t} p_3(t) +
e^{2\epsilon t} p_4(t))$ with $T$-periodic $p_0, \dots, p_4$, $A = e^{\epsilon T}$, and
$B = e^{-\delta T}$. -/
theorem drift_first_order_z_recurrence_explicit {ε δ T : ℝ} {p₀ p₁ p₂ p₃ p₄ z : ℝ → ℝ}
    (hp₀ : Function.Periodic p₀ T) (hp₁ : Function.Periodic p₁ T)
    (hp₂ : Function.Periodic p₂ T) (hp₃ : Function.Periodic p₃ T) (hp₄ : Function.Periodic p₄ T)
    (hz : ∀ t : ℝ, z t = p₀ t + Real.exp (ε * t) * p₁ t + Real.exp (-δ * t) *
        (p₂ t + Real.exp (ε * t) * p₃ t + Real.exp (2 * ε * t) * p₄ t)) (t : ℝ) :
    let A : ℝ := Real.exp (ε * T)
    let B : ℝ := Real.exp (-δ * T)
    (-A ^ 4 * B ^ 3) * z t +
      (A * B ^ 2 * (A + A ^ 2 + A ^ 3) + (A + 1) * A ^ 3 * B ^ 3) * z (t + T) +
      (-(A * B * (1 + A + A ^ 2) + (A + 1) * B ^ 2 * (A + A ^ 2 + A ^ 3) + A ^ 3 * B ^ 3)) *
        z (t + 2 * T) +
      (A + B * (1 + A) * (1 + A + A ^ 2) + B ^ 2 * A * (1 + A + A ^ 2)) * z (t + 3 * T) +
      (-(1 + A + B * (1 + A + A ^ 2))) * z (t + 4 * T) +
      1 * z (t + 5 * T) = 0 := by
  intro A B
  have hshift : ∀ n : ℕ, z (t + (n : ℝ) * T) =
      p₀ t + A ^ n * (Real.exp (ε * t) * p₁ t) + B ^ n * (Real.exp (-δ * t) * p₂ t) +
        A ^ n * B ^ n * (Real.exp (-δ * t) * Real.exp (ε * t) * p₃ t) +
        (A ^ 2) ^ n * B ^ n * (Real.exp (-δ * t) * Real.exp (2 * ε * t) * p₄ t) := fun n ↦ by
    rw [hz (t + (n : ℝ) * T), hp₀.nat_mul n t, hp₁.nat_mul n t,
      hp₂.nat_mul n t, hp₃.nat_mul n t, hp₄.nat_mul n t]
    have hA : Real.exp (ε * (t + (n : ℝ) * T)) = A ^ n * Real.exp (ε * t) := by
      dsimp [A]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have hB : Real.exp (-δ * (t + (n : ℝ) * T)) = B ^ n * Real.exp (-δ * t) := by
      dsimp [B]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have hA2 : Real.exp (2 * ε * (t + (n : ℝ) * T)) = (A ^ 2) ^ n * Real.exp (2 * ε * t) := by
      dsimp [A]; rw [← pow_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [hA, hB, hA2]; ring
  have h0 : z t = p₀ t + Real.exp (ε * t) * p₁ t + Real.exp (-δ * t) * p₂ t +
      Real.exp (-δ * t) * Real.exp (ε * t) * p₃ t +
      Real.exp (-δ * t) * Real.exp (2 * ε * t) * p₄ t := by
    simpa using hshift 0
  have h1 : z (t + T) = p₀ t + A * (Real.exp (ε * t) * p₁ t) + B * (Real.exp (-δ * t) * p₂ t) +
      A * B * (Real.exp (-δ * t) * Real.exp (ε * t) * p₃ t) +
      A ^ 2 * B * (Real.exp (-δ * t) * Real.exp (2 * ε * t) * p₄ t) := by
    simpa using hshift 1
  have h2 := hshift 2
  have h3 := hshift 3
  have h4 := hshift 4
  have h5 := hshift 5
  push_cast at h2 h3 h4 h5
  rw [h0, h1, h2, h3, h4, h5]
  ring

/-- Six-point linear annihilation recurrence for any coefficient vector $\mu : \mathrm{Fin}\,6
\to \mathbb{R}$ matching the first-order annihilator polynomials $\mu_0, \dots, \mu_5$. -/
theorem drift_first_order_z_recurrence_of_eq {ε δ T : ℝ} {p₀ p₁ p₂ p₃ p₄ z : ℝ → ℝ}
    {μ : Fin 6 → ℝ}
    (hp₀ : Function.Periodic p₀ T) (hp₁ : Function.Periodic p₁ T)
    (hp₂ : Function.Periodic p₂ T) (hp₃ : Function.Periodic p₃ T) (hp₄ : Function.Periodic p₄ T)
    (hz : ∀ t : ℝ, z t = p₀ t + Real.exp (ε * t) * p₁ t + Real.exp (-δ * t) *
        (p₂ t + Real.exp (ε * t) * p₃ t + Real.exp (2 * ε * t) * p₄ t))
    (hμ0 : μ 0 = -(Real.exp (ε * T)) ^ 4 * (Real.exp (-δ * T)) ^ 3)
    (hμ1 : μ 1 = Real.exp (ε * T) * (Real.exp (-δ * T)) ^ 2 *
        (Real.exp (ε * T) + (Real.exp (ε * T)) ^ 2 + (Real.exp (ε * T)) ^ 3) +
        (Real.exp (ε * T) + 1) * (Real.exp (ε * T)) ^ 3 * (Real.exp (-δ * T)) ^ 3)
    (hμ2 : μ 2 = -(Real.exp (ε * T) * Real.exp (-δ * T) *
          (1 + Real.exp (ε * T) + (Real.exp (ε * T)) ^ 2) +
        (Real.exp (ε * T) + 1) * (Real.exp (-δ * T)) ^ 2 *
          (Real.exp (ε * T) + (Real.exp (ε * T)) ^ 2 + (Real.exp (ε * T)) ^ 3) +
        (Real.exp (ε * T)) ^ 3 * (Real.exp (-δ * T)) ^ 3))
    (hμ3 : μ 3 = Real.exp (ε * T) + Real.exp (-δ * T) * (1 + Real.exp (ε * T)) *
          (1 + Real.exp (ε * T) + (Real.exp (ε * T)) ^ 2) +
        (Real.exp (-δ * T)) ^ 2 * Real.exp (ε * T) *
          (1 + Real.exp (ε * T) + (Real.exp (ε * T)) ^ 2))
    (hμ4 : μ 4 = -(1 + Real.exp (ε * T) +
        Real.exp (-δ * T) * (1 + Real.exp (ε * T) + (Real.exp (ε * T)) ^ 2)))
    (hμ5 : μ 5 = 1) (t : ℝ) :
    ∑ i : Fin 6, μ i * z (t + (i : ℕ) * T) = 0 := by
  rw [Fin.sum_univ_six, hμ0, hμ1, hμ2, hμ3, hμ4, hμ5]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 6) : ℕ) = 3 by rfl, show ((4 : Fin 6) : ℕ) = 4 by rfl,
    show ((5 : Fin 6) : ℕ) = 5 by rfl, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul]
  push_cast
  simpa only [one_mul] using drift_first_order_z_recurrence_explicit hp₀ hp₁ hp₂ hp₃ hp₄ hz t

/-- Any first-order truncated drift expansion
$z(t) = p_0(t) + e^{\epsilon t} p_1(t) + e^{-\delta t}(p_2(t) + e^{\epsilon t} p_3(t) +
e^{2\epsilon t} p_4(t))$ with $T$-periodic $p_0, \dots, p_4$ satisfies
$\sum_{i=0}^5 \mu_i z(t + iT) = 0$. -/
theorem drift_first_order_z_recurrence {ε δ T : ℝ} {p₀ p₁ p₂ p₃ p₄ z : ℝ → ℝ}
    (hp₀ : Function.Periodic p₀ T) (hp₁ : Function.Periodic p₁ T)
    (hp₂ : Function.Periodic p₂ T) (hp₃ : Function.Periodic p₃ T) (hp₄ : Function.Periodic p₄ T)
    (hz : ∀ t : ℝ, z t = p₀ t + Real.exp (ε * t) * p₁ t + Real.exp (-δ * t) *
        (p₂ t + Real.exp (ε * t) * p₃ t + Real.exp (2 * ε * t) * p₄ t)) (t : ℝ) :
    let A : ℝ := Real.exp (ε * T)
    let B : ℝ := Real.exp (-δ * T)
    ∑ i : Fin 6, driftFirstOrderMu A B i * z (t + (i : ℕ) * T) = 0 := by
  intro A B
  rw [Fin.sum_univ_six, driftFirstOrderMu_zero, driftFirstOrderMu_one, driftFirstOrderMu_two,
    driftFirstOrderMu_three, driftFirstOrderMu_four, driftFirstOrderMu_five]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 6) : ℕ) = 3 by rfl, show ((4 : Fin 6) : ℕ) = 4 by rfl,
    show ((5 : Fin 6) : ℕ) = 5 by rfl, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul]
  push_cast
  simpa only [one_mul] using drift_first_order_z_recurrence_explicit hp₀ hp₁ hp₂ hp₃ hp₄ hz t

/-- Implicit first-order polynomial limit extraction law: if $z_i = (x_i - B^i q_0 - L)^{-1}$
with $x_i - B^i q_0 - L \neq 0$ for $0 \le i \le 5$ satisfies $\sum_{i=0}^5 \mu_i z_i = 0$, then
$\sum_{i=0}^5 \mu_i \prod_{j \neq i} (x_j - B^j q_0 - L) = 0$. -/
theorem drift_first_order_implicit_law (A B q₀ L : ℝ) (x z : Fin 6 → ℝ)
    (hne : ∀ i : Fin 6, x i - B ^ (i : ℕ) * q₀ - L ≠ 0)
    (hz : ∀ i : Fin 6, z i = (x i - B ^ (i : ℕ) * q₀ - L)⁻¹)
    (hrec : ∑ i : Fin 6, driftFirstOrderMu A B i * z i = 0) :
    ∑ i : Fin 6, driftFirstOrderMu A B i *
      ∏ j ∈ Finset.univ.erase i, (x j - B ^ (j : ℕ) * q₀ - L) = 0 := by
  let d : Fin 6 → ℝ := fun j ↦ x j - B ^ (j : ℕ) * q₀ - L
  have hprod : ∀ i : Fin 6, ∏ j ∈ Finset.univ.erase i, d j = z i * ∏ j : Fin 6, d j := fun i ↦ by
    apply mul_left_cancel₀ (hne i)
    rw [Finset.mul_prod_erase (Finset.univ : Finset (Fin 6)) d (Finset.mem_univ i),
      hz i, ← mul_assoc, mul_inv_cancel₀ (hne i), one_mul]
  calc
    (∑ i : Fin 6, driftFirstOrderMu A B i * ∏ j ∈ Finset.univ.erase i, d j)
        = (∑ i : Fin 6, driftFirstOrderMu A B i * z i) * (∏ j : Fin 6, d j) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun i _ ↦ by rw [hprod i, mul_assoc])
    _ = 0 := by rw [hrec, zero_mul]

/-- Time-shifted first-order implicit polynomial extraction law instantiated on samples
$h_i = x(t + iT) - q(t + iT)$ where $q(t + iT) = B^i q(t)$ with $B = e^{-\delta T}$. -/
theorem drift_first_order_implicit_law_shifted (ε δ T q₀ L t : ℝ) (x z : ℝ → ℝ)
    (hne : ∀ i : Fin 6, x (t + (i : ℕ) * T) - driftSignal q₀ δ (t + (i : ℕ) * T) - L ≠ 0)
    (hz : ∀ i : Fin 6,
      z (t + (i : ℕ) * T) = (x (t + (i : ℕ) * T) - driftSignal q₀ δ (t + (i : ℕ) * T) - L)⁻¹)
    (hrec : ∑ i : Fin 6, driftFirstOrderMu (Real.exp (ε * T)) (Real.exp (-δ * T)) i *
      z (t + (i : ℕ) * T) = 0) :
    ∑ i : Fin 6, driftFirstOrderMu (Real.exp (ε * T)) (Real.exp (-δ * T)) i *
      ∏ j ∈ Finset.univ.erase i,
        (x (t + (j : ℕ) * T) - driftSignal q₀ δ (t + (j : ℕ) * T) - L) = 0 := by
  have hq_shift : ∀ i : Fin 6,
      driftSignal q₀ δ (t + (i : ℕ) * T) =
        (Real.exp (-δ * T)) ^ (i : ℕ) * driftSignal q₀ δ t := fun i ↦ by
    rw [driftSignal_def, driftSignal_def, ← Real.exp_nat_mul]
    have hexp : Real.exp (-δ * (t + (i : ℕ) * T)) =
        Real.exp ((i : ℕ) * (-δ * T)) * Real.exp (-δ * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  have hmain := drift_first_order_implicit_law
    (Real.exp (ε * T)) (Real.exp (-δ * T)) (driftSignal q₀ δ t) L
    (fun i ↦ x (t + (i : ℕ) * T)) (fun i ↦ z (t + (i : ℕ) * T))
    (fun i ↦ by rw [← hq_shift i]; exact hne i)
    (fun i ↦ by rw [← hq_shift i]; exact hz i)
    hrec
  refine Eq.trans ?_ hmain
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  congr 1
  exact Finset.prod_congr rfl (fun j _ ↦ by rw [hq_shift j])

/-- Explicit $\mathcal{O}(\delta^2)$ six-point annihilator residual bound for any solution $z$
of the first-order drift Riccati ODE on $[0, \frac{1}{2\delta}]$ under $\Gamma < 1$:
$\left|\sum_{i=0}^5 \mu_i z(t + iT)\right| \le
\left(\sum_{i=0}^5 |\mu_i|\right) (12 C^2 \alpha_0^3) \delta^2$. -/
theorem drift_first_order_riccati_residual_bound {ε ω q₀ δ z₀_init : ℝ}
    (hε : 0 < ε) (hεδ : ε < δ) (hω : 0 < ω)
    (hΓ : driftGamma ε ω q₀ δ z₀_init < 1)
    {z : ℝ → ℝ} (hz : IsDriftRiccatiSolOn ε ω q₀ δ (driftHorizon δ) z)
    (hinit : z 0 = z₀_init)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t + 5 * (2 * Real.pi / ω) ≤ driftHorizon δ) :
    let T : ℝ := 2 * Real.pi / ω
    let A : ℝ := Real.exp (ε * T)
    let B : ℝ := Real.exp (-δ * T)
    let C : ℝ := driftRecursionConst ε ω q₀ δ
    let α₀ : ℝ := driftAlphaZero ε ω δ z₀_init
    |∑ i : Fin 6, driftFirstOrderMu A B i * z (t + (i : ℕ) * T)| ≤
      (∑ i : Fin 6, |driftFirstOrderMu A B i|) * (12 * C ^ 2 * α₀ ^ 3) * δ ^ 2 := by
  intro T A B C α₀
  have hδ : 0 < δ := hε.trans hεδ
  have hT_pos : 0 < T := by dsimp [T]; positivity
  have hC_nonneg : 0 ≤ C := by dsimp [C]; rw [driftRecursionConst_def]; positivity
  have hα₀_nonneg : 0 ≤ α₀ := by
    dsimp [α₀]; rw [driftAlphaZero_def, driftHorizon_def]; positivity
  let zseq : ℕ → ℝ → ℝ := driftPerturbSeq ε ω q₀ δ z₀_init
  have hhier : IsDriftPerturbHierarchy ε ω q₀ δ z₀_init zseq :=
    driftPerturbSeq_isHierarchy hω.ne'
  have hconv := suppconvergencelemma hε hεδ hω hhier hΓ
  have hcrit : 4 * C * α₀ * δ ≤ 1 :=
    (drift_four_C_alpha0_delta_le_gamma hε hεδ.le hω).trans hΓ.le
  obtain ⟨p₀, p₁, hp₀_per, hp₁_per, _, _, hz0_eq⟩ := supplemma2_zero hω hε.ne' hhier
  obtain ⟨q₀_mode, q, hq₀_per, _, hq_per, hz1_eq⟩ :=
    supplemma2_succ hε hεδ hω hhier (n := 1) le_rfl
  let z_trunc : ℝ → ℝ := fun s ↦ zseq 0 s + δ * zseq 1 s
  have hz_trunc_eq : ∀ s : ℝ, z_trunc s =
      p₀ s + Real.exp (ε * s) * (p₁ s + δ * q₀_mode s) +
        Real.exp (-δ * s) * (δ * q 1 0 s + Real.exp (ε * s) * (δ * q 1 1 s) +
          Real.exp (2 * ε * s) * (δ * q 1 2 s)) := by
    intro s
    have h1 := hz1_eq s
    rw [Finset.Icc_self, Finset.sum_singleton, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at h1
    have he0 : Real.exp ((((0 : ℕ) : ℝ) * ε - ((1 : ℕ) : ℝ) * δ) * s) = Real.exp (-δ * s) := by
      congr 1; push_cast; ring
    have he1 : Real.exp ((((1 : ℕ) : ℝ) * ε - ((1 : ℕ) : ℝ) * δ) * s) =
        Real.exp (-δ * s) * Real.exp (ε * s) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have he2 : Real.exp ((((2 : ℕ) : ℝ) * ε - ((1 : ℕ) : ℝ) * δ) * s) =
        Real.exp (-δ * s) * Real.exp (2 * ε * s) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    dsimp [z_trunc]
    rw [hz0_eq s, h1, he0, he1, he2]
    ring
  have hrec_trunc : ∑ i : Fin 6, driftFirstOrderMu A B i * z_trunc (t + (i : ℕ) * T) = 0 :=
    drift_first_order_z_recurrence hp₀_per
      (fun s ↦ by rw [hp₁_per s, hq₀_per s])
      (fun s ↦ by rw [(hq_per 1 0).1 s])
      (fun s ↦ by rw [(hq_per 1 1).1 s])
      (fun s ↦ by rw [(hq_per 1 2).1 s])
      hz_trunc_eq t
  let A_gen : ℝ := ∑' n : ℕ, driftAlpha ε ω q₀ δ z₀_init n * δ ^ n
  have hsum_α : Summable (fun n : ℕ ↦ driftAlpha ε ω q₀ δ z₀_init n * δ ^ n) := hconv.1
  have hA_le : A_gen ≤ 2 * α₀ := (drift_alpha_summable hδ hδ.le hcrit).2
  have hquad : C * δ * A_gen ^ 2 = A_gen - α₀ := drift_alpha_tsum_quadratic hδ hδ.le hcrit
  have hA_sub_nonneg : 0 ≤ A_gen - α₀ := by
    rw [← hquad]
    exact mul_nonneg (mul_nonneg hC_nonneg hδ.le) (sq_nonneg A_gen)
  have hA_nonneg : 0 ≤ A_gen := by linarith
  have hA_sub_le : A_gen - α₀ ≤ 4 * C * α₀ ^ 2 * δ := by
    have hsq : A_gen ^ 2 ≤ (2 * α₀) ^ 2 := pow_le_pow_left₀ hA_nonneg hA_le 2
    rw [← hquad]
    calc
      C * δ * A_gen ^ 2 ≤ C * δ * (2 * α₀) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (mul_nonneg hC_nonneg hδ.le)
      _ = 4 * C * α₀ ^ 2 * δ := by ring
  have hα_tail :
      (∑' n : ℕ, driftAlpha ε ω q₀ δ z₀_init (n + 2) * δ ^ (n + 2)) =
        A_gen - α₀ - C * α₀ ^ 2 * δ := by
    have h0 := hsum_α.tsum_eq_zero_add
    have h1 := ((summable_nat_add_iff 1).mpr hsum_α).tsum_eq_zero_add
    have hα1 : driftAlpha ε ω q₀ δ z₀_init 1 = C * α₀ ^ 2 := by
      rw [driftAlpha_succ, Finset.sum_range_one, driftAlpha_zero]
      dsimp [C, α₀]; ring
    rw [driftAlpha_zero, pow_zero, mul_one] at h0
    rw [pow_one, hα1] at h1
    dsimp [A_gen, α₀]
    linarith
  have hα_tail_le :
      (∑' n : ℕ, driftAlpha ε ω q₀ δ z₀_init (n + 2) * δ ^ (n + 2)) ≤
        12 * C ^ 2 * α₀ ^ 3 * δ ^ 2 := by
    have hfact : A_gen - α₀ - C * α₀ ^ 2 * δ = C * δ * (A_gen - α₀) * (A_gen + α₀) := by
      have hsq_id :
          C * δ * A_gen ^ 2 - C * α₀ ^ 2 * δ = C * δ * (A_gen - α₀) * (A_gen + α₀) := by
        ring
      linarith [hquad, hsq_id]
    rw [hα_tail, hfact]
    have hprod : C * δ * (A_gen - α₀) * (A_gen + α₀) ≤
        C * δ * (4 * C * α₀ ^ 2 * δ) * (3 * α₀) := by
      have hm1 : C * δ * (A_gen - α₀) ≤ C * δ * (4 * C * α₀ ^ 2 * δ) :=
        mul_le_mul_of_nonneg_left hA_sub_le (mul_nonneg hC_nonneg hδ.le)
      exact mul_le_mul hm1 (by linarith) (by linarith) (by positivity)
    exact hprod.trans_eq (by ring)
  have hpoint : ∀ s ∈ Set.Icc 0 (driftHorizon δ),
      |z s - z_trunc s| ≤ 12 * C ^ 2 * α₀ ^ 3 * δ ^ 2 := by
    intro s hs
    have hsum_z : Summable (fun n : ℕ ↦ zseq n s * δ ^ n) := (hconv.2 s hs).2
    have hsum_abs : Summable (fun n : ℕ ↦ |zseq n s * δ ^ n|) := (hconv.2 s hs).1
    rw [drift_riccati_eq_perturbSeries hε hεδ hω hΓ hz hinit s hs]
    have hsplit : (∑' n : ℕ, zseq n s * δ ^ n) - z_trunc s =
        ∑' n : ℕ, zseq (n + 2) s * δ ^ (n + 2) := by
      have h0 := hsum_z.tsum_eq_zero_add
      have h1 := ((summable_nat_add_iff 1).mpr hsum_z).tsum_eq_zero_add
      rw [pow_zero, mul_one] at h0
      rw [pow_one] at h1
      dsimp [z_trunc]
      linarith
    rw [hsplit]
    have htail_norm : Summable (fun n : ℕ ↦ ‖zseq (n + 2) s * δ ^ (n + 2)‖) := by
      simpa only [Real.norm_eq_abs] using (summable_nat_add_iff 2).mpr hsum_abs
    have htail_α : Summable (fun n : ℕ ↦ driftAlpha ε ω q₀ δ z₀_init (n + 2) * δ ^ (n + 2)) :=
      (summable_nat_add_iff 2).mpr hsum_α
    have habs_le : |∑' n : ℕ, zseq (n + 2) s * δ ^ (n + 2)| ≤
        ∑' n : ℕ, driftAlpha ε ω q₀ δ z₀_init (n + 2) * δ ^ (n + 2) := by
      have h1 : ‖∑' n : ℕ, zseq (n + 2) s * δ ^ (n + 2)‖ ≤
          ∑' n : ℕ, ‖zseq (n + 2) s * δ ^ (n + 2)‖ :=
        norm_tsum_le_tsum_norm htail_norm
      rw [Real.norm_eq_abs] at h1
      refine h1.trans (Summable.tsum_le_tsum (fun n ↦ ?_) htail_norm htail_α)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hδ (n + 2))]
      exact mul_le_mul_of_nonneg_right
        ((drift_un_le_alpha hε hεδ.le hω hhier (n + 2)).2 s hs) (pow_nonneg hδ.le (n + 2))
    exact habs_le.trans hα_tail_le
  have hsub_eq : (∑ i : Fin 6, driftFirstOrderMu A B i * z (t + (i : ℕ) * T)) =
      ∑ i : Fin 6, driftFirstOrderMu A B i *
        (z (t + (i : ℕ) * T) - z_trunc (t + (i : ℕ) * T)) := by
    have hdiff : (∑ i : Fin 6, driftFirstOrderMu A B i * z (t + (i : ℕ) * T)) -
        (∑ i : Fin 6, driftFirstOrderMu A B i * z_trunc (t + (i : ℕ) * T)) =
        ∑ i : Fin 6, driftFirstOrderMu A B i *
          (z (t + (i : ℕ) * T) - z_trunc (t + (i : ℕ) * T)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ ↦ by ring)
    rw [hrec_trunc, sub_zero] at hdiff
    exact hdiff
  rw [hsub_eq]
  have hterm_le : ∀ i : Fin 6,
      |driftFirstOrderMu A B i * (z (t + (i : ℕ) * T) - z_trunc (t + (i : ℕ) * T))| ≤
        |driftFirstOrderMu A B i| * (12 * C ^ 2 * α₀ ^ 3 * δ ^ 2) := by
    intro i
    have hi_le : ((i : ℕ) : ℝ) ≤ 5 := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    have hs_mem : t + (i : ℕ) * T ∈ Set.Icc 0 (driftHorizon δ) := by
      refine ⟨by positivity, ?_⟩
      have hmul : ((i : ℕ) : ℝ) * T ≤ 5 * T := mul_le_mul_of_nonneg_right hi_le hT_pos.le
      have ht1' : t + 5 * T ≤ driftHorizon δ := ht1
      linarith
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hpoint (t + (i : ℕ) * T) hs_mem) (abs_nonneg _)
  calc
    |∑ i : Fin 6, driftFirstOrderMu A B i * (z (t + (i : ℕ) * T) - z_trunc (t + (i : ℕ) * T))|
        ≤ ∑ i : Fin 6,
            |driftFirstOrderMu A B i * (z (t + (i : ℕ) * T) - z_trunc (t + (i : ℕ) * T))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 6, |driftFirstOrderMu A B i| * (12 * C ^ 2 * α₀ ^ 3 * δ ^ 2) :=
          Finset.sum_le_sum (fun i _ ↦ hterm_le i)
    _ = (∑ i : Fin 6, |driftFirstOrderMu A B i|) * (12 * C ^ 2 * α₀ ^ 3) * δ ^ 2 := by
          rw [← Finset.sum_mul, ← mul_assoc]

/-- Counterexample to the factored $\mu_3$ expression $A + B(1+A)A(1+A+A^2) + B^2 A(1+A+A^2)$:
for $\epsilon, T > 0$, $\delta \in \mathbb{R}$, $A = e^{\epsilon T}$, $B = e^{-\delta T}$, and
the constant mode $z(t) = 1$, replacing $\mu_3$ by the expression with the extra factor $A$ yields
$B(1 + A)(A^3 - 1) > 0$. -/
theorem drift_first_order_mu3_factored_counterexample {ε T : ℝ} (δ : ℝ) (hε : 0 < ε) (hT : 0 < T) :
    let A : ℝ := Real.exp (ε * T)
    let B : ℝ := Real.exp (-δ * T)
    let z : ℝ → ℝ := fun _ ↦ 1
    z 5 - (1 + A + B * (1 + A + A ^ 2)) * z 4 +
      (A + B * (1 + A) * A * (1 + A + A ^ 2) + B ^ 2 * A * (1 + A + A ^ 2)) * z 3 -
      (A * B * (1 + A + A ^ 2) + (A + 1) * B ^ 2 * (A + A ^ 2 + A ^ 3) + A ^ 3 * B ^ 3) * z 2 +
      (A * B ^ 2 * (A + A ^ 2 + A ^ 3) + (A + 1) * A ^ 3 * B ^ 3) * z 1 -
      A ^ 4 * B ^ 3 * z 0 ≠ 0 := by
  intro A B z
  have hA1 : 1 < A := by dsimp [A]; rw [Real.one_lt_exp_iff]; positivity
  have hB : 0 < B := Real.exp_pos (-δ * T)
  have hval : z 5 - (1 + A + B * (1 + A + A ^ 2)) * z 4 +
      (A + B * (1 + A) * A * (1 + A + A ^ 2) + B ^ 2 * A * (1 + A + A ^ 2)) * z 3 -
      (A * B * (1 + A + A ^ 2) + (A + 1) * B ^ 2 * (A + A ^ 2 + A ^ 3) + A ^ 3 * B ^ 3) * z 2 +
      (A * B ^ 2 * (A + A ^ 2 + A ^ 3) + (A + 1) * A ^ 3 * B ^ 3) * z 1 - A ^ 4 * B ^ 3 * z 0 =
      B * (1 + A) * (A ^ 3 - 1) := by dsimp [z]; ring
  rw [hval]
  exact (mul_pos (mul_pos hB (by linarith)) (by nlinarith)).ne'

/-- Concrete numerical witness at $A = 2, B = 1$ showing that the true third annihilator
coefficient $A + B(1+A)(1+A+A^2) + B^2 A(1+A+A^2) = 37$ differs from the printed factored formula
$A + B(1+A)A(1+A+A^2) + B^2 A(1+A+A^2) = 58$, leaving a nonzero residual $21$ on the constant
mode $z \equiv 1$. -/
theorem drift_first_order_mu3_factored_counterexample_at_two_one :
    let A : ℝ := 2
    let B : ℝ := 1
    A + B * (1 + A) * (1 + A + A ^ 2) + B ^ 2 * A * (1 + A + A ^ 2) = 37 ∧
    A + B * (1 + A) * A * (1 + A + A ^ 2) + B ^ 2 * A * (1 + A + A ^ 2) = 58 ∧
    (1 : ℝ) - (1 + A + B * (1 + A + A ^ 2)) +
      (A + B * (1 + A) * A * (1 + A + A ^ 2) + B ^ 2 * A * (1 + A + A ^ 2)) -
      (A * B * (1 + A + A ^ 2) + (A + 1) * B ^ 2 * (A + A ^ 2 + A ^ 3) + A ^ 3 * B ^ 3) +
      (A * B ^ 2 * (A + A ^ 2 + A ^ 3) + (A + 1) * A ^ 3 * B ^ 3) -
      A ^ 4 * B ^ 3 = 21 := by
  norm_num

/-! ### Part 3: Genuine $\mathcal{O}(\delta)$ Error Bounds on Drift Riccati ODE Solutions -/

private theorem gronwallBound_zero_le {K B s : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) :
    gronwallBound 0 K B s ≤ B * s * Real.exp (K * s) := by
  by_cases hK0 : K = 0
  · subst hK0; simp [gronwallBound_K0]
  · rw [gronwallBound_of_K_ne_0 hK0]; dsimp only; rw [zero_mul, zero_add]
    have hexp_sub : Real.exp (K * s) - 1 ≤ K * s * Real.exp (K * s) := by
      have h1 : 1 - K * s ≤ Real.exp (-(K * s)) := by linarith [Real.add_one_le_exp (-(K * s))]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (K * s)).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
      linarith
    have hdiv := mul_le_mul_of_nonneg_left hexp_sub (div_nonneg hB hK)
    have hcancel : B / K * (K * s * Real.exp (K * s)) = B * s * Real.exp (K * s) := by
      field_simp [hK0]
    linarith

private theorem mem_nhdsWithin_Ici_of_mem_Ico {a b s : ℝ} (hs : s ∈ Set.Ico a b) :
    Set.Icc a b ∈ nhdsWithin s (Set.Ici s) :=
  Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici s) (Iio_mem_nhds hs.2))
    (fun _ hx ↦ ⟨hs.1.trans hx.1, hx.2.le⟩)

private theorem abs_driftSignal_le {q₀ δ s : ℝ} (hδ : 0 ≤ δ) (hs : 0 ≤ s) :
    |driftSignal q₀ δ s| ≤ |q₀| := by
  rw [driftSignal_def, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-δ * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  exact (mul_le_mul_of_nonneg_left hexp (abs_nonneg q₀)).trans (by rw [mul_one])

private theorem inv_sub_inv_le {z z₀ : ℝ} (hz₀ : z₀ ≠ 0) (hclose : |z - z₀| ≤ |z₀| / 2) :
    |z⁻¹ - z₀⁻¹| ≤ (2 / z₀ ^ 2) * |z - z₀| := by
  have hz₀_pos : 0 < |z₀| := abs_pos.mpr hz₀
  have hz_lo : |z₀| / 2 ≤ |z| := by
    have hrev : |z₀| - |z| ≤ |z - z₀| := by
      have h := abs_sub_abs_le_abs_sub z₀ z
      rwa [abs_sub_comm] at h
    linarith
  have hz_pos : 0 < |z| := lt_of_lt_of_le (half_pos hz₀_pos) hz_lo
  have hz_ne : z ≠ 0 := abs_pos.mp hz_pos
  have hid : z⁻¹ - z₀⁻¹ = (z₀ - z) / (z * z₀) := by field_simp [hz_ne, hz₀]
  rw [hid, abs_div, abs_sub_comm, abs_mul]
  have hprod : |z₀| / 2 * |z₀| ≤ |z| * |z₀| := mul_le_mul_of_nonneg_right hz_lo hz₀_pos.le
  have hdiv : |z - z₀| / (|z| * |z₀|) ≤ |z - z₀| / (|z₀| / 2 * |z₀|) :=
    div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos (half_pos hz₀_pos) hz₀_pos) hprod
  have heq : |z - z₀| / (|z₀| / 2 * |z₀|) = (2 / z₀ ^ 2) * |z - z₀| := by
    have hsq : |z₀| * |z₀| = z₀ ^ 2 := by rw [← sq, sq_abs]
    have hne2 : z₀ ^ 2 ≠ 0 := pow_ne_zero 2 hz₀
    have hne_a : |z₀| ≠ 0 := hz₀_pos.ne'
    calc
      |z - z₀| / (|z₀| / 2 * |z₀|) = |z - z₀| / ((|z₀| * |z₀|) / 2) := by ring
      _ = |z - z₀| / (z₀ ^ 2 / 2) := by rw [hsq]
      _ = (2 / z₀ ^ 2) * |z - z₀| := by field_simp [hne2]
  exact hdiv.trans heq.le

/-- Fixed-horizon Picard-Lindelöf existence and uniform boundedness for the drift Riccati ODE (15)
on $[0, T_{\max}]$: for arbitrary $\epsilon, q_0, z_{0,\mathrm{init}} \in \mathbb{R}$,
$\omega \neq 0$, and $T_{\max} \ge 0$, there exist $\delta_0 > 0$ and $Z_{\max} \ge 0$ such that
for every $\delta \in [0, \delta_0]$ there is a solution $z$ of `IsDriftRiccatiSolOn` on
$[0, T_{\max}]$ with $z(0) = z_{0,\mathrm{init}}$ and $|z(s)| \le Z_{\max}$ on $[0, T_{\max}]$. -/
theorem drift_riccati_exists_on_fixed_horizon (ε ω q₀ z₀_init Tmax : ℝ)
    (hω : ω ≠ 0) (hTmax : 0 ≤ Tmax) :
    ∃ δ₀ > 0, ∃ Zmax ≥ 0, ∀ δ ∈ Set.Icc 0 δ₀,
      ∃ z : ℝ → ℝ, IsDriftRiccatiSolOn ε ω q₀ δ Tmax z ∧ z 0 = z₀_init ∧
        ∀ s ∈ Set.Icc 0 Tmax, |z s| ≤ Zmax := by
  let z₀ : ℝ → ℝ := linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
  let F : ℝ → ℝ := linearDitherFactor ε ω
  have hsin_cont : Continuous (fun u : ℝ ↦ Real.sin (ω * u)) := by fun_prop
  have hz₀_cont : Continuous z₀ :=
    (differentiable_linearDitherSolution ε hω z₀_init hsin_cont).continuous
  have hF_cont : Continuous F := continuous_linearDitherFactor ε ω
  have hF_pos : ∀ s : ℝ, 0 < F s := linearDitherFactor_pos ε ω
  have hF_inv_cont : Continuous (fun s : ℝ ↦ (F s)⁻¹) :=
    Continuous.inv₀ hF_cont (fun s ↦ (hF_pos s).ne')
  obtain ⟨M₀_raw, hM₀_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc 0 Tmax) hz₀_cont.continuousOn
  let M₀ : ℝ := max M₀_raw 0
  have hM₀_nonneg : 0 ≤ M₀ := le_max_right _ _
  have hz₀_le : ∀ s ∈ Set.Icc 0 Tmax, |z₀ s| ≤ M₀ := fun s hs ↦ by
    have h := hM₀_raw s hs
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  let Fmax : ℝ := Real.exp (|ε| * Tmax + |ε| / (2 * |ω|))
  have hFmax_pos : 0 < Fmax := Real.exp_pos _
  have hF_exp_bound : ∀ s ∈ Set.Icc 0 Tmax,
      |ε * s - ε * Real.sin (2 * ω * s) / (2 * ω)| ≤ |ε| * Tmax + |ε| / (2 * |ω|) := by
    intro s hs
    have h1 : |ε * s| ≤ |ε| * Tmax := by
      rw [abs_mul, abs_of_nonneg hs.1]
      exact mul_le_mul_of_nonneg_left hs.2 (abs_nonneg ε)
    have h2 : |ε * Real.sin (2 * ω * s) / (2 * ω)| ≤ |ε| / (2 * |ω|) := by
      rw [abs_div, abs_mul, abs_mul, abs_two]
      have hsin : |Real.sin (2 * ω * s)| ≤ 1 := Real.abs_sin_le_one _
      have hnum : |ε| * |Real.sin (2 * ω * s)| ≤ |ε| := by nlinarith [abs_nonneg ε]
      exact div_le_div_of_nonneg_right hnum (by positivity)
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hF_le : ∀ s ∈ Set.Icc 0 Tmax, F s ≤ Fmax := fun s hs ↦ by
    dsimp [F, Fmax]; rw [linearDitherFactor_def]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hF_exp_bound s hs))
  have hFinv_le : ∀ s ∈ Set.Icc 0 Tmax, (F s)⁻¹ ≤ Fmax := fun s hs ↦ by
    dsimp [F, Fmax]; rw [linearDitherFactor_def, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (hF_exp_bound s hs))
  let L_coeff : ℝ := Fmax * |q₀| * (M₀ + Fmax) ^ 2 + 1
  have hL_coeff_pos : 0 < L_coeff := by dsimp [L_coeff]; positivity
  let δ₀ : ℝ := (L_coeff * (Tmax + 1))⁻¹
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; positivity
  refine ⟨δ₀, hδ₀_pos, M₀ + Fmax, by positivity, fun δ hδ ↦ ?_⟩
  let g : ℝ → ℝ → ℝ := fun s v ↦ -δ * (F s)⁻¹ * driftSignal q₀ δ s * (z₀ s + F s * v) ^ 2
  let L_nn : NNReal := ⟨δ * L_coeff, by have := hδ.1; positivity⟩
  let K_nn : NNReal := ⟨δ * |q₀| * (2 * M₀ + 2 * Fmax), by have := hδ.1; positivity⟩
  let t₀ : Set.Icc (0 : ℝ) Tmax := ⟨0, ⟨le_rfl, hTmax⟩⟩
  have hPL : IsPicardLindelof g t₀ (0 : ℝ) 1 0 L_nn K_nn := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s hs
      refine LipschitzOnWith.of_dist_le_mul (fun v₁ hv₁ v₂ hv₂ ↦ ?_)
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hv₁ hv₂
      rw [NNReal.coe_one] at hv₁ hv₂
      rw [Real.dist_eq, Real.dist_eq]
      have hdiff : g s v₁ - g s v₂ =
          -δ * driftSignal q₀ δ s * (2 * z₀ s + F s * (v₁ + v₂)) * (v₁ - v₂) := by
        have hFne : F s ≠ 0 := (hF_pos s).ne'
        dsimp [g]; field_simp [hFne]; ring
      rw [hdiff, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg hδ.1]
      have hsum : |2 * z₀ s + F s * (v₁ + v₂)| ≤ 2 * M₀ + 2 * Fmax := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_two]; linarith [hz₀_le s hs]
        · rw [abs_mul, abs_of_pos (hF_pos s)]
          have hv : |v₁ + v₂| ≤ 2 := by linarith [abs_add_le v₁ v₂]
          have hm := mul_le_mul (hF_le s hs) hv (abs_nonneg _) hFmax_pos.le
          linarith
      have hq : |driftSignal q₀ δ s| ≤ |q₀| := abs_driftSignal_le hδ.1 hs.1
      have hprod : δ * |driftSignal q₀ δ s| * |2 * z₀ s + F s * (v₁ + v₂)| ≤ (K_nn : ℝ) := by
        change δ * |driftSignal q₀ δ s| * |2 * z₀ s + F s * (v₁ + v₂)| ≤
          δ * |q₀| * (2 * M₀ + 2 * Fmax)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hq hδ.1) hsum
          (abs_nonneg _) (mul_nonneg hδ.1 (abs_nonneg q₀))
      exact mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
    · intro v _
      dsimp [g]
      exact (((continuous_const.mul hF_inv_cont).mul (continuous_driftSignal q₀ δ)).mul
        ((hz₀_cont.add (hF_cont.mul continuous_const)).pow 2)).continuousOn
    · intro s hs v hv
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, NNReal.coe_one] at hv
      rw [Real.norm_eq_abs]
      change |-δ * (F s)⁻¹ * driftSignal q₀ δ s * (z₀ s + F s * v) ^ 2| ≤ δ * L_coeff
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg hδ.1,
        abs_of_pos (inv_pos.mpr (hF_pos s)), abs_pow]
      have hlin : |z₀ s + F s * v| ≤ M₀ + Fmax := by
        refine (abs_add_le _ _).trans (add_le_add (hz₀_le s hs) ?_)
        rw [abs_mul, abs_of_pos (hF_pos s)]
        exact (mul_le_mul (hF_le s hs) hv (abs_nonneg _) hFmax_pos.le).trans (by rw [mul_one])
      have hsq : |z₀ s + F s * v| ^ 2 ≤ (M₀ + Fmax) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hlin 2
      have hq : |driftSignal q₀ δ s| ≤ |q₀| := abs_driftSignal_le hδ.1 hs.1
      have h1 : δ * (F s)⁻¹ * |driftSignal q₀ δ s| ≤ δ * Fmax * |q₀| :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hFinv_le s hs) hδ.1) hq
          (abs_nonneg _) (mul_nonneg hδ.1 hFmax_pos.le)
      have h2 := mul_le_mul h1 hsq (sq_nonneg _)
        (mul_nonneg (mul_nonneg hδ.1 hFmax_pos.le) (abs_nonneg q₀))
      dsimp [L_coeff]
      nlinarith [hδ.1]
    · change δ * L_coeff * max (Tmax - 0) (0 - 0) ≤ (1 : ℝ) - 0
      simp only [sub_zero, max_eq_left hTmax]
      have h1 : δ * L_coeff * Tmax ≤ δ₀ * L_coeff * (Tmax + 1) := by
        have ha : δ * L_coeff ≤ δ₀ * L_coeff :=
          mul_le_mul_of_nonneg_right hδ.2 hL_coeff_pos.le
        exact mul_le_mul ha (by linarith) hTmax (by positivity)
      have h2 : δ₀ * L_coeff * (Tmax + 1) = 1 := by
        dsimp [δ₀]; have hne : L_coeff * (Tmax + 1) ≠ 0 := by positivity
        field_simp [hne]
      linarith
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hPL (Metric.mem_closedBall_self le_rfl)
  have hv0 : α.compProj 0 = 0 := by
    change α.compProj (t₀ : ℝ) = 0
    rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
  have hv_cont : Continuous α.compProj := α.continuous_compProj
  have hv_ball : ∀ s ∈ Set.Icc 0 Tmax, |α.compProj s| ≤ 1 := fun s _ ↦ by
    have hmem := α.compProj_mem_closedBall (t := s) hPL.mul_max_le
    rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero, NNReal.coe_one] at hmem
  have hv_deriv : ∀ s ∈ Set.Icc 0 Tmax,
      HasDerivWithinAt α.compProj (g s (α.compProj s)) (Set.Icc 0 Tmax) s := by
    intro s hs
    apply (ODE.hasDerivWithinAt_picard_Icc t₀.2 hPL.continuousOn_uncurry
      hv_cont.continuousOn (fun _ _ ↦ α.compProj_mem_closedBall hPL.mul_max_le)
      (0 : ℝ) hs).congr_of_mem _ hs
    intro s' hs'
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem hs', ODE.FunSpace.next_apply]
  let z : ℝ → ℝ := fun s ↦ z₀ s + F s * α.compProj s
  have hz_cont : ContinuousOn z (Set.Icc 0 Tmax) :=
    (hz₀_cont.add (hF_cont.mul hv_cont)).continuousOn
  have hz_init : z 0 = z₀_init := by
    change z₀ 0 + F 0 * α.compProj 0 = z₀_init
    rw [hv0, mul_zero, add_zero]
    exact linearDitherSolution_zero ε ω z₀_init _
  have hF_deriv : ∀ s : ℝ, HasDerivAt F (F s * (2 * ε * Real.sin (ω * s) ^ 2)) s := by
    intro s
    have hFeq : F = periodicDitherIntegratingFactor ε ω := by
      ext u; dsimp [F]; rw [linearDitherFactor_def, periodicDitherIntegratingFactor_def]
    rw [hFeq]; exact hasDerivAt_periodicDitherIntegratingFactor ε hω s
  have hz_deriv : ∀ s ∈ Set.Icc 0 Tmax,
      HasDerivWithinAt z (2 * ε * Real.sin (ω * s) ^ 2 * z s -
        δ * driftSignal q₀ δ s * z s ^ 2 + Real.sin (ω * s)) (Set.Icc 0 Tmax) s := by
    intro s hs
    have h1 := (hasDerivAt_linearDitherSolution ε hω z₀_init hsin_cont s).hasDerivWithinAt
      (s := Set.Icc 0 Tmax)
    have h2 := ((hF_deriv s).hasDerivWithinAt (s := Set.Icc 0 Tmax)).mul (hv_deriv s hs)
    convert h1.add h2 using 1
    have hFne : F s ≠ 0 := (hF_pos s).ne'
    dsimp [z, g]
    field_simp [hFne]
    ring
  refine ⟨z, ⟨hz_cont, hz_deriv⟩, hz_init, fun s hs ↦ ?_⟩
  dsimp [z]
  refine (abs_add_le _ _).trans (add_le_add (hz₀_le s hs) ?_)
  rw [abs_mul, abs_of_pos (hF_pos s)]
  exact (mul_le_mul (hF_le s hs) (hv_ball s hs) (abs_nonneg _) hFmax_pos.le).trans (by rw [mul_one])

/-- Fixed-horizon Grönwall comparison between any bounded solution $z$ of the drift Riccati ODE
(15) on $[0, T_{\max}]$ and the unperturbed zeroth-order solution
$z_0 = \mathrm{linearDitherSolution}(\epsilon, \omega, z_{0,\mathrm{init}}, \sin(\omega \cdot))$:
for all $s \in [0, T_{\max}]$,
$|z(s) - z_0(s)| \le |q_0| Z_{\max}^2 T_{\max} e^{2|\epsilon| T_{\max}} \delta$. -/
theorem drift_riccati_sub_z0_fixed_horizon_bound (ε ω q₀ δ z₀_init Tmax Zmax : ℝ)
    (hω : ω ≠ 0) (hδ : 0 ≤ δ) (hTmax : 0 ≤ Tmax)
    {z : ℝ → ℝ} (hz : IsDriftRiccatiSolOn ε ω q₀ δ Tmax z) (hinit : z 0 = z₀_init)
    (hz_hi : ∀ s ∈ Set.Icc 0 Tmax, |z s| ≤ Zmax) :
    ∀ s ∈ Set.Icc 0 Tmax,
      |z s - linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u)) s| ≤
        |q₀| * Zmax ^ 2 * Tmax * Real.exp (2 * |ε| * Tmax) * δ := by
  let z₀ : ℝ → ℝ := linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
  let u : ℝ → ℝ := fun s ↦ z s - z₀ s
  let u' : ℝ → ℝ := fun s ↦
    2 * ε * Real.sin (ω * s) ^ 2 * u s - δ * driftSignal q₀ δ s * z s ^ 2
  have hsin_cont : Continuous (fun u : ℝ ↦ Real.sin (ω * u)) := by fun_prop
  have hz₀_cont : Continuous z₀ :=
    (differentiable_linearDitherSolution ε hω z₀_init hsin_cont).continuous
  have hu_cont : ContinuousOn u (Set.Icc 0 Tmax) := hz.continuousOn.sub hz₀_cont.continuousOn
  have hu_deriv_Icc : ∀ s ∈ Set.Icc 0 Tmax, HasDerivWithinAt u (u' s) (Set.Icc 0 Tmax) s := by
    intro s hs
    have h1 := hz.hasDerivWithinAt s hs
    have h2 := (hasDerivAt_linearDitherSolution ε hω z₀_init hsin_cont s).hasDerivWithinAt
      (s := Set.Icc 0 Tmax)
    convert h1.sub h2 using 1
    dsimp [u, u']; ring
  have hu_deriv_right : ∀ s ∈ Set.Ico 0 Tmax, HasDerivWithinAt u (u' s) (Set.Ici s) s :=
    fun s hs ↦ (hu_deriv_Icc s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_Ici_of_mem_Ico hs)
  have hu0 : ‖u 0‖ ≤ 0 := by
    rw [Real.norm_eq_abs]; dsimp [u, z₀]
    rw [hinit, linearDitherSolution_zero, sub_self, abs_zero]
  let K : ℝ := 2 * |ε|
  let B : ℝ := δ * |q₀| * Zmax ^ 2
  have hK_nonneg : 0 ≤ K := by dsimp [K]; positivity
  have hB_nonneg : 0 ≤ B := by dsimp [B]; positivity
  have hbound : ∀ s ∈ Set.Ico 0 Tmax, ‖u' s‖ ≤ K * ‖u s‖ + B := fun s hs ↦ by
    have hs_cc : s ∈ Set.Icc 0 Tmax := ⟨hs.1, hs.2.le⟩
    have hsin2 : Real.sin (ω * s) ^ 2 ≤ 1 := by
      have h1 : |Real.sin (ω * s)| ≤ 1 := Real.abs_sin_le_one _
      have := mul_le_mul h1 h1 (abs_nonneg _) zero_le_one
      rwa [← sq, sq_abs, mul_one] at this
    have hterm1 : |2 * ε * Real.sin (ω * s) ^ 2 * u s| ≤ K * |u s| := by
      rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg (Real.sin (ω * s)))]
      have hc : 2 * |ε| * Real.sin (ω * s) ^ 2 ≤ 2 * |ε| := by nlinarith [abs_nonneg ε]
      exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
    have hterm2 : |δ * driftSignal q₀ δ s * z s ^ 2| ≤ B := by
      rw [abs_mul, abs_mul, abs_of_nonneg hδ, abs_pow]
      have hq : |driftSignal q₀ δ s| ≤ |q₀| := abs_driftSignal_le hδ hs.1
      have hsq : |z s| ^ 2 ≤ Zmax ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hz_hi s hs_cc) 2
      exact mul_le_mul (mul_le_mul_of_nonneg_left hq hδ) hsq (sq_nonneg _) (by positivity)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add hterm1 hterm2)
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hu_cont hu_deriv_right hu0 hbound
  intro s hs
  have h1 := hgron s hs
  rw [Real.norm_eq_abs, sub_zero] at h1
  have h2 := gronwallBound_zero_le (s := s) hK_nonneg hB_nonneg
  have h3 : B * s * Real.exp (K * s) ≤ B * Tmax * Real.exp (K * Tmax) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hs.2 hB_nonneg)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hK_nonneg))
      (Real.exp_pos _).le (mul_nonneg hB_nonneg hTmax)
  have h4 : B * Tmax * Real.exp (K * Tmax) =
      |q₀| * Zmax ^ 2 * Tmax * Real.exp (2 * |ε| * Tmax) * δ := by dsimp [B, K]; ring
  exact h1.trans (h2.trans (h3.trans h4.le))

/-- Genuine Corollary III.3 $\mathcal{O}(\delta)$ theorem on actual solutions of
the drift Riccati ODE (15): fix $\epsilon \neq 0$, $\omega > 0$, $L, q_0, z_{0,\mathrm{init}}
\in \mathbb{R}$, and $t \ge 0$, with $T = \frac{2\pi}{\omega}$ and $A = e^{\epsilon T}$.
If the unperturbed solution $z_0 = \mathrm{linearDitherSolution}(\epsilon, \omega,
z_{0,\mathrm{init}}, \sin(\omega \cdot))$ is non-zero at $t, t+T, t+2T$ and the zeroth-order
denominator is non-zero, then for any family $z(\delta, \cdot)$ solving `IsDriftRiccatiSolOn`
on $[0, t + 2T]$ with $z(\delta, 0) = z_{0,\mathrm{init}}$ for all sufficiently small $\delta > 0$,
$\hat{L}\bigl(A; L + (z(\delta, t))^{-1}, L + (z(\delta, t + T))^{-1},
L + (z(\delta, t + 2T))^{-1}\bigr) - L = \mathcal{O}(\delta)$ as $\delta \to 0^+$. -/
theorem drift_corollary_extractL_riccati_isBigO_delta (L ε ω q₀ z₀_init t : ℝ)
    (hε : ε ≠ 0) (hω : 0 < ω) (ht : 0 ≤ t)
    (hz₀ : linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u)) t ≠ 0)
    (hz₁ : linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
      (t + 2 * Real.pi / ω) ≠ 0)
    (hz₂ : linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
      (t + 2 * (2 * Real.pi / ω)) ≠ 0)
    (hdenom : -(L + (linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
          (t + 2 * (2 * Real.pi / ω)))⁻¹) +
        (1 + Real.exp (ε * (2 * Real.pi / ω))) *
          (L + (linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
            (t + 2 * Real.pi / ω))⁻¹) -
        Real.exp (ε * (2 * Real.pi / ω)) *
          (L + (linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u)) t)⁻¹) ≠ 0)
    {z : ℝ → ℝ → ℝ}
    (hz : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      IsDriftRiccatiSolOn ε ω q₀ δ (t + 2 * (2 * Real.pi / ω)) (z δ) ∧ z δ 0 = z₀_init) :
    let T : ℝ := 2 * Real.pi / ω
    let A : ℝ := Real.exp (ε * T)
    (fun δ : ℝ ↦ driftExtractL A (L + (z δ t)⁻¹) (L + (z δ (t + T))⁻¹)
        (L + (z δ (t + 2 * T))⁻¹) - L) =O[nhdsWithin 0 (Set.Ioi 0)] id := by
  intro T A
  let Tmax : ℝ := t + 2 * T
  have hT_pos : 0 < T := by dsimp [T]; positivity
  have hTmax : 0 ≤ Tmax := by dsimp [Tmax]; linarith
  let z₀ : ℝ → ℝ := linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
  let h₀ : ℝ := L + (z₀ t)⁻¹
  let h₁ : ℝ := L + (z₀ (t + T))⁻¹
  let h₂ : ℝ := L + (z₀ (t + 2 * T))⁻¹
  let D₀ : ℝ := -h₂ + (1 + A) * h₁ - A * h₀
  have hD₀_ne : D₀ ≠ 0 := hdenom
  have hD₀_pos : 0 < |D₀| := abs_pos.mpr hD₀_ne
  have hexact : driftExtractL A h₀ h₁ h₂ = L :=
    drift_corollary_extractL_on_linearDither L hω hε hz₀ hz₁ hz₂ hdenom
  obtain ⟨δ₀, hδ₀_pos, Zmax, _, hex⟩ :=
    drift_riccati_exists_on_fixed_horizon ε ω q₀ z₀_init Tmax hω.ne' hTmax
  let Cz : ℝ := |q₀| * Zmax ^ 2 * Tmax * Real.exp (2 * |ε| * Tmax)
  have hCz_nonneg : 0 ≤ Cz := by dsimp [Cz]; positivity
  let mz : ℝ := min |z₀ t| (min |z₀ (t + T)| |z₀ (t + 2 * T)|)
  have hmz_pos : 0 < mz := lt_min (abs_pos.mpr hz₀) (lt_min (abs_pos.mpr hz₁) (abs_pos.mpr hz₂))
  have hmz_le0 : mz ≤ |z₀ t| := min_le_left _ _
  have hmz_le1 : mz ≤ |z₀ (t + T)| := (min_le_right _ _).trans (min_le_left _ _)
  have hmz_le2 : mz ≤ |z₀ (t + 2 * T)| := (min_le_right _ _).trans (min_le_right _ _)
  let Cinv : ℝ := 2 / mz ^ 2
  have hCinv_pos : 0 < Cinv := by dsimp [Cinv]; positivity
  let Kext : ℝ := driftExtractLLipConst L A h₀ h₁ h₂
  have hKext_nonneg : 0 ≤ Kext := driftExtractLLipConst_nonneg L A h₀ h₁ h₂
  let Mcoeff : ℝ := 1 + |1 + A| + |A|
  have hMcoeff_pos : 0 < Mcoeff := by dsimp [Mcoeff]; positivity
  let δ₁ : ℝ := min δ₀ (min (mz / (2 * (Cz + 1))) (|D₀| / (2 * Mcoeff * Cinv * (Cz + 1))))
  have hδ₁_pos : 0 < δ₁ := by
    dsimp [δ₁]
    exact lt_min hδ₀_pos (lt_min (by positivity) (by positivity))
  have hmem_Ioc : Set.Ioc (0 : ℝ) δ₁ ∈ nhdsWithin 0 (Set.Ioi 0) := Ioc_mem_nhdsGT hδ₁_pos
  refine Asymptotics.IsBigO.of_bound (Kext * Cinv * Cz) ?_
  filter_upwards [hz, hmem_Ioc] with δ hδ_sol hδ_ioc
  have hδ_pos : 0 < δ := hδ_ioc.1
  have hδ_le0 : δ ≤ δ₀ := hδ_ioc.2.trans (min_le_left _ _)
  obtain ⟨z_ex, hz_ex_sol, hz_ex_init, hz_ex_bd⟩ := hex δ ⟨hδ_pos.le, hδ_le0⟩
  have huniq : ∀ s ∈ Set.Icc 0 Tmax, z δ s = z_ex s :=
    drift_riccati_unique_on_Icc hδ_sol.1 hz_ex_sol (hδ_sol.2.trans hz_ex_init.symm)
  have hz_hi : ∀ s ∈ Set.Icc 0 Tmax, |z δ s| ≤ Zmax := fun s hs ↦ by
    rw [huniq s hs]; exact hz_ex_bd s hs
  have hgron : ∀ s ∈ Set.Icc 0 Tmax, |z δ s - z₀ s| ≤ Cz * δ :=
    drift_riccati_sub_z0_fixed_horizon_bound ε ω q₀ δ z₀_init Tmax Zmax
      hω.ne' hδ_pos.le hTmax hδ_sol.1 hδ_sol.2 hz_hi
  have hs0 : t ∈ Set.Icc 0 Tmax := ⟨ht, by dsimp [Tmax]; linarith⟩
  have hs1 : t + T ∈ Set.Icc 0 Tmax := ⟨by linarith, by dsimp [Tmax]; linarith⟩
  have hs2 : t + 2 * T ∈ Set.Icc 0 Tmax := ⟨by linarith, le_rfl⟩
  have hCz_small : Cz * δ ≤ mz / 2 := by
    have hδ_le1 : δ ≤ mz / (2 * (Cz + 1)) :=
      hδ_ioc.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hmul := mul_le_mul_of_nonneg_left hδ_le1 (by positivity : (0 : ℝ) ≤ Cz + 1)
    have hcancel : (Cz + 1) * (mz / (2 * (Cz + 1))) = mz / 2 := by
      have hne : Cz + 1 ≠ 0 := by positivity
      field_simp [hne]
    nlinarith
  have hinv_le : ∀ {s : ℝ}, s ∈ Set.Icc 0 Tmax → z₀ s ≠ 0 → mz ≤ |z₀ s| →
      |(z δ s)⁻¹ - (z₀ s)⁻¹| ≤ Cinv * (Cz * δ) := by
    intro s hs hne hle
    have hclose : |z δ s - z₀ s| ≤ |z₀ s| / 2 := (hgron s hs).trans (by linarith)
    have h1 := inv_sub_inv_le hne hclose
    have hsq : mz ^ 2 ≤ (z₀ s) ^ 2 := by
      have := pow_le_pow_left₀ hmz_pos.le hle 2
      rwa [sq_abs] at this
    have hcoeff : 2 / (z₀ s) ^ 2 ≤ Cinv :=
      div_le_div_of_nonneg_left zero_le_two (sq_pos_of_pos hmz_pos) hsq
    exact h1.trans (mul_le_mul hcoeff (hgron s hs) (abs_nonneg _) hCinv_pos.le)
  let e₀ : ℝ := (z δ t)⁻¹ - (z₀ t)⁻¹
  let e₁ : ℝ := (z δ (t + T))⁻¹ - (z₀ (t + T))⁻¹
  let e₂ : ℝ := (z δ (t + 2 * T))⁻¹ - (z₀ (t + 2 * T))⁻¹
  let η : ℝ := Cinv * (Cz * δ)
  have hη_nonneg : 0 ≤ η := by dsimp [η]; positivity
  have he₀ : |e₀| ≤ η := hinv_le hs0 hz₀ hmz_le0
  have he₁ : |e₁| ≤ η := hinv_le hs1 hz₁ hmz_le1
  have he₂ : |e₂| ≤ η := hinv_le hs2 hz₂ hmz_le2
  have hη_small : Mcoeff * η ≤ |D₀| / 2 := by
    have hδ_le2 : δ ≤ |D₀| / (2 * Mcoeff * Cinv * (Cz + 1)) :=
      hδ_ioc.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hmul := mul_le_mul_of_nonneg_left hδ_le2
      (by positivity : (0 : ℝ) ≤ Mcoeff * Cinv * (Cz + 1))
    have hcancel :
        Mcoeff * Cinv * (Cz + 1) * (|D₀| / (2 * Mcoeff * Cinv * (Cz + 1))) = |D₀| / 2 := by
      have hne : Mcoeff * Cinv * (Cz + 1) ≠ 0 := by positivity
      field_simp [hne]
    have hle : Mcoeff * η ≤ Mcoeff * Cinv * (Cz + 1) * δ := by
      dsimp [η]; nlinarith [mul_pos hMcoeff_pos hCinv_pos]
    linarith
  have hlip := drift_extractL_lipschitz_bound L A h₀ h₁ h₂ e₀ e₁ e₂ η
    hD₀_ne hexact hη_nonneg he₀ he₁ he₂ hη_small
  have hrewrite :
      driftExtractL A (h₀ + e₀) (h₁ + e₁) (h₂ + e₂) =
        driftExtractL A (L + (z δ t)⁻¹) (L + (z δ (t + T))⁻¹) (L + (z δ (t + 2 * T))⁻¹) := by
    dsimp [h₀, h₁, h₂, e₀, e₁, e₂]; congr 1 <;> ring
  rw [hrewrite] at hlip
  rw [Real.norm_eq_abs, id_eq, Real.norm_eq_abs, abs_of_pos hδ_pos]
  calc
    |driftExtractL A (L + (z δ t)⁻¹) (L + (z δ (t + T))⁻¹) (L + (z δ (t + 2 * T))⁻¹) - L|
        ≤ Kext * η := hlip
    _ = Kext * Cinv * Cz * δ := by dsimp [η]; ring

/-- Quantitative extraction error bound on the convergence horizon $[0, \frac{1}{2\delta}]$ under
$\Gamma < 1$: connects `DriftSeriesSolution.drift_riccati_sub_z0_bound` directly to the three-point
extraction formula `driftExtractL`. -/
theorem drift_corollary_extractL_riccati_on_horizon (L : ℝ) {ε ω q₀ δ z₀_init t : ℝ}
    (hε : 0 < ε) (hεδ : ε < δ) (hω : 0 < ω)
    (hΓ : driftGamma ε ω q₀ δ z₀_init < 1)
    {z : ℝ → ℝ} (hz : IsDriftRiccatiSolOn ε ω q₀ δ (driftHorizon δ) z) (hinit : z 0 = z₀_init)
    (ht0 : 0 ≤ t) (ht1 : t + 2 * (2 * Real.pi / ω) ≤ driftHorizon δ)
    (hz₀ : linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u)) t ≠ 0)
    (hz₁ : linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
      (t + 2 * Real.pi / ω) ≠ 0)
    (hz₂ : linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
      (t + 2 * (2 * Real.pi / ω)) ≠ 0)
    (hdenom : -(L + (linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
          (t + 2 * (2 * Real.pi / ω)))⁻¹) +
        (1 + Real.exp (ε * (2 * Real.pi / ω))) *
          (L + (linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
            (t + 2 * Real.pi / ω))⁻¹) -
        Real.exp (ε * (2 * Real.pi / ω)) *
          (L + (linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u)) t)⁻¹) ≠ 0)
    (hsmall_z : 4 * driftRecursionConst ε ω q₀ δ * driftAlphaZero ε ω δ z₀_init ^ 2 * δ ≤
      min |linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u)) t|
        (min |linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
            (t + 2 * Real.pi / ω)|
          |linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
            (t + 2 * (2 * Real.pi / ω))|) / 2)
    (hsmall_ext : (1 + |1 + Real.exp (ε * (2 * Real.pi / ω))| +
        |Real.exp (ε * (2 * Real.pi / ω))|) *
      ((2 / (min |linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u)) t|
        (min |linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
            (t + 2 * Real.pi / ω)|
          |linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
            (t + 2 * (2 * Real.pi / ω))|)) ^ 2) *
        (4 * driftRecursionConst ε ω q₀ δ * driftAlphaZero ε ω δ z₀_init ^ 2 * δ)) ≤
      |-(L + (linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
            (t + 2 * (2 * Real.pi / ω)))⁻¹) +
          (1 + Real.exp (ε * (2 * Real.pi / ω))) *
            (L + (linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
              (t + 2 * Real.pi / ω))⁻¹) -
          Real.exp (ε * (2 * Real.pi / ω)) *
            (L + (linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u)) t)⁻¹)| / 2) :
    let T : ℝ := 2 * Real.pi / ω
    let A : ℝ := Real.exp (ε * T)
    let z₀ : ℝ → ℝ := linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
    let mz : ℝ := min |z₀ t| (min |z₀ (t + T)| |z₀ (t + 2 * T)|)
    |driftExtractL A (L + (z t)⁻¹) (L + (z (t + T))⁻¹) (L + (z (t + 2 * T))⁻¹) - L| ≤
      driftExtractLLipConst L A (L + (z₀ t)⁻¹) (L + (z₀ (t + T))⁻¹) (L + (z₀ (t + 2 * T))⁻¹) *
        ((2 / mz ^ 2) *
          (4 * driftRecursionConst ε ω q₀ δ * driftAlphaZero ε ω δ z₀_init ^ 2 * δ)) := by
  intro T A z₀ mz
  have hδ : 0 < δ := hε.trans hεδ
  have hT_pos : 0 < T := by dsimp [T]; positivity
  have hmz_pos : 0 < mz := lt_min (abs_pos.mpr hz₀) (lt_min (abs_pos.mpr hz₁) (abs_pos.mpr hz₂))
  have hbd_all := drift_riccati_sub_z0_bound hε hεδ hω hΓ hz hinit
  have hbd : ∀ s ∈ Set.Icc 0 (driftHorizon δ),
      |z s - z₀ s| ≤ 4 * driftRecursionConst ε ω q₀ δ * driftAlphaZero ε ω δ z₀_init ^ 2 * δ := by
    intro s hs
    simpa only [driftPerturbSeq_zero] using hbd_all s hs
  let ηz : ℝ := 4 * driftRecursionConst ε ω q₀ δ * driftAlphaZero ε ω δ z₀_init ^ 2 * δ
  have hηz_nonneg : 0 ≤ ηz := by
    dsimp [ηz]
    have hC : 0 ≤ driftRecursionConst ε ω q₀ δ := by rw [driftRecursionConst_def]; positivity
    positivity
  have hinv_le : ∀ {s : ℝ}, s ∈ Set.Icc 0 (driftHorizon δ) → z₀ s ≠ 0 → mz ≤ |z₀ s| →
      |(z s)⁻¹ - (z₀ s)⁻¹| ≤ (2 / mz ^ 2) * ηz := by
    intro s hs hne hle
    have hclose : |z s - z₀ s| ≤ |z₀ s| / 2 := (hbd s hs).trans (by linarith)
    have h1 := inv_sub_inv_le hne hclose
    have hsq : mz ^ 2 ≤ (z₀ s) ^ 2 := by
      have := pow_le_pow_left₀ hmz_pos.le hle 2
      rwa [sq_abs] at this
    have hcoeff : 2 / (z₀ s) ^ 2 ≤ 2 / mz ^ 2 :=
      div_le_div_of_nonneg_left zero_le_two (sq_pos_of_pos hmz_pos) hsq
    exact h1.trans (mul_le_mul hcoeff (hbd s hs) (abs_nonneg _) (by positivity))
  have hs0 : t ∈ Set.Icc 0 (driftHorizon δ) := ⟨ht0, by linarith⟩
  have hs1 : t + T ∈ Set.Icc 0 (driftHorizon δ) := ⟨by linarith, by linarith⟩
  have hs2 : t + 2 * T ∈ Set.Icc 0 (driftHorizon δ) := ⟨by linarith, ht1⟩
  have hexact : driftExtractL A (L + (z₀ t)⁻¹) (L + (z₀ (t + T))⁻¹) (L + (z₀ (t + 2 * T))⁻¹) = L :=
    drift_corollary_extractL_on_linearDither L hω hε.ne' hz₀ hz₁ hz₂ hdenom
  have hlip := drift_extractL_lipschitz_bound L A
    (L + (z₀ t)⁻¹) (L + (z₀ (t + T))⁻¹) (L + (z₀ (t + 2 * T))⁻¹)
    ((z t)⁻¹ - (z₀ t)⁻¹) ((z (t + T))⁻¹ - (z₀ (t + T))⁻¹) ((z (t + 2 * T))⁻¹ - (z₀ (t + 2 * T))⁻¹)
    ((2 / mz ^ 2) * ηz)
    hdenom hexact (by positivity)
    (hinv_le hs0 hz₀ (min_le_left _ _))
    (hinv_le hs1 hz₁ ((min_le_right _ _).trans (min_le_left _ _)))
    (hinv_le hs2 hz₂ ((min_le_right _ _).trans (min_le_right _ _)))
    hsmall_ext
  have hrewrite :
      driftExtractL A (L + (z₀ t)⁻¹ + ((z t)⁻¹ - (z₀ t)⁻¹))
        (L + (z₀ (t + T))⁻¹ + ((z (t + T))⁻¹ - (z₀ (t + T))⁻¹))
        (L + (z₀ (t + 2 * T))⁻¹ + ((z (t + 2 * T))⁻¹ - (z₀ (t + 2 * T))⁻¹)) =
      driftExtractL A (L + (z t)⁻¹) (L + (z (t + T))⁻¹) (L + (z (t + 2 * T))⁻¹) := by
    congr 1 <;> ring
  rwa [hrewrite] at hlip

/-! ### Part 4: Full Drift-Modified Extremum Seeking Loop Extraction Error Bound -/

/-- Combined $\mathcal{O}(\delta) + \mathcal{O}(\epsilon^2)$ quantitative extraction error bound
for actual solutions $x$ of the full drift-modified extremum seeking loop ODE (14) coupled with a
solution $z$ of the drift Riccati ODE (15) on $[0, t + 2T]$ under uniform bounds
$|x(s) - L - q(s)| \ge y_{\min} > 0$ and $0 < z_{\min} \le |z(s)| \le Z_{\max}$: for
drift-compensated samples $h(s) = x(s) - q(s)$,
$|\hat{L}(A; h(t), h(t+T), h(t+2T)) - L| \le C_1 \delta + C_2 \epsilon^2$ with explicit constants
combining `drift_riccati_sub_z0_fixed_horizon_bound`, `drift_full_loop_y_sub_riccati_inv_bound`,
and `drift_extractL_lipschitz_bound`. -/
theorem drift_corollary_extractL_full_loop_bound
    (L ε ω q₀ δ z₀_init t y_min z_min Zmax : ℝ)
    (hε : ε ≠ 0) (hω : 0 < ω) (hδ : 0 ≤ δ) (ht : 0 ≤ t)
    (hy_min : 0 < y_min) (hz_min : 0 < z_min) (hZmax : 0 ≤ Zmax)
    {x z : ℝ → ℝ}
    (hx : IsDriftLoopSolOn L ε ω q₀ δ (t + 2 * (2 * Real.pi / ω)) x)
    (hz : IsDriftRiccatiSolOn ε ω q₀ δ (t + 2 * (2 * Real.pi / ω)) z)
    (hinit_x : z₀_init = (x 0 - L - q₀)⁻¹) (hinit_z : z 0 = z₀_init)
    (hy_lo : ∀ s ∈ Set.Icc 0 (t + 2 * (2 * Real.pi / ω)),
      y_min ≤ |x s - L - driftSignal q₀ δ s|)
    (hz_lo : ∀ s ∈ Set.Icc 0 (t + 2 * (2 * Real.pi / ω)), z_min ≤ |z s|)
    (hz_hi : ∀ s ∈ Set.Icc 0 (t + 2 * (2 * Real.pi / ω)), |z s| ≤ Zmax)
    (hz₀ : linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u)) t ≠ 0)
    (hz₁ : linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
      (t + 2 * Real.pi / ω) ≠ 0)
    (hz₂ : linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
      (t + 2 * (2 * Real.pi / ω)) ≠ 0)
    (hdenom : -(L + (linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
          (t + 2 * (2 * Real.pi / ω)))⁻¹) +
        (1 + Real.exp (ε * (2 * Real.pi / ω))) *
          (L + (linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
            (t + 2 * Real.pi / ω))⁻¹) -
        Real.exp (ε * (2 * Real.pi / ω)) *
          (L + (linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u)) t)⁻¹) ≠ 0)
    (hsmall_eps : (t + 2 * (2 * Real.pi / ω)) * (y_min⁻¹) ^ 2 *
      Real.exp ((2 * |ε| + δ * |q₀| * (y_min⁻¹ + Zmax)) * (t + 2 * (2 * Real.pi / ω))) *
        ε ^ 2 ≤ z_min / 2)
    (hsmall_delta : |q₀| * Zmax ^ 2 * (t + 2 * (2 * Real.pi / ω)) *
      Real.exp (2 * |ε| * (t + 2 * (2 * Real.pi / ω))) * δ ≤
      min |linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u)) t|
        (min |linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
            (t + 2 * Real.pi / ω)|
          |linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
            (t + 2 * (2 * Real.pi / ω))|) / 2)
    (hsmall_ext : (1 + |1 + Real.exp (ε * (2 * Real.pi / ω))| +
        |Real.exp (ε * (2 * Real.pi / ω))|) *
      ((2 / (min |linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u)) t|
        (min |linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
            (t + 2 * Real.pi / ω)|
          |linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
            (t + 2 * (2 * Real.pi / ω))|)) ^ 2) *
        (|q₀| * Zmax ^ 2 * (t + 2 * (2 * Real.pi / ω)) *
          Real.exp (2 * |ε| * (t + 2 * (2 * Real.pi / ω))) * δ) +
      (2 / z_min ^ 2) * ((t + 2 * (2 * Real.pi / ω)) * (y_min⁻¹) ^ 2 *
        Real.exp ((2 * |ε| + δ * |q₀| * (y_min⁻¹ + Zmax)) * (t + 2 * (2 * Real.pi / ω))) *
          ε ^ 2)) ≤
      |-(L + (linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
            (t + 2 * (2 * Real.pi / ω)))⁻¹) +
          (1 + Real.exp (ε * (2 * Real.pi / ω))) *
            (L + (linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
              (t + 2 * Real.pi / ω))⁻¹) -
          Real.exp (ε * (2 * Real.pi / ω)) *
            (L + (linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u)) t)⁻¹)| / 2) :
    let T : ℝ := 2 * Real.pi / ω
    let Tmax : ℝ := t + 2 * T
    let A : ℝ := Real.exp (ε * T)
    let z₀ : ℝ → ℝ := linearDitherSolution ε ω z₀_init (fun u ↦ Real.sin (ω * u))
    let mz : ℝ := min |z₀ t| (min |z₀ (t + T)| |z₀ (t + 2 * T)|)
    let h : ℝ → ℝ := fun s ↦ x s - driftSignal q₀ δ s
    let Kext : ℝ :=
      driftExtractLLipConst L A (L + (z₀ t)⁻¹) (L + (z₀ (t + T))⁻¹) (L + (z₀ (t + 2 * T))⁻¹)
    |driftExtractL A (h t) (h (t + T)) (h (t + 2 * T)) - L| ≤
      Kext * ((2 / mz ^ 2) * (|q₀| * Zmax ^ 2 * Tmax * Real.exp (2 * |ε| * Tmax))) * δ +
      Kext * ((2 / z_min ^ 2) * (Tmax * (y_min⁻¹) ^ 2 *
        Real.exp ((2 * |ε| + δ * |q₀| * (y_min⁻¹ + Zmax)) * Tmax))) * ε ^ 2 := by
  intro T Tmax A z₀ mz h Kext
  have hT_pos : 0 < T := by dsimp [T]; positivity
  have hTmax : 0 ≤ Tmax := by dsimp [Tmax]; linarith
  have hmz_pos : 0 < mz := lt_min (abs_pos.mpr hz₀) (lt_min (abs_pos.mpr hz₁) (abs_pos.mpr hz₂))
  let ηδ : ℝ := |q₀| * Zmax ^ 2 * Tmax * Real.exp (2 * |ε| * Tmax) * δ
  let ηε : ℝ := Tmax * (y_min⁻¹) ^ 2 *
    Real.exp ((2 * |ε| + δ * |q₀| * (y_min⁻¹ + Zmax)) * Tmax) * ε ^ 2
  let η : ℝ := (2 / mz ^ 2) * ηδ + (2 / z_min ^ 2) * ηε
  have hη_nonneg : 0 ≤ η := by dsimp [η, ηδ, ηε]; positivity
  have hricc : ∀ s ∈ Set.Icc 0 Tmax, |z s - z₀ s| ≤ ηδ :=
    drift_riccati_sub_z0_fixed_horizon_bound ε ω q₀ δ z₀_init Tmax Zmax
      hω.ne' hδ hTmax hz hinit_z hz_hi
  have hloop : ∀ s ∈ Set.Icc 0 Tmax, |(x s - L - driftSignal q₀ δ s) - (z s)⁻¹| ≤
      (2 / z_min ^ 2) * ηε :=
    drift_full_loop_y_sub_riccati_inv_bound L ε ω q₀ δ Tmax y_min z_min Zmax
      hδ hTmax hy_min hz_min hZmax hx hz (hinit_z.trans hinit_x) hy_lo hz_lo hz_hi hsmall_eps
  have herr_le : ∀ {s : ℝ}, s ∈ Set.Icc 0 Tmax → z₀ s ≠ 0 → mz ≤ |z₀ s| →
      |h s - (L + (z₀ s)⁻¹)| ≤ η := by
    intro s hs hne hle
    have hsplit : h s - (L + (z₀ s)⁻¹) =
        ((x s - L - driftSignal q₀ δ s) - (z s)⁻¹) + ((z s)⁻¹ - (z₀ s)⁻¹) := by
      dsimp [h]; ring
    rw [hsplit]
    have hclose : |z s - z₀ s| ≤ |z₀ s| / 2 := (hricc s hs).trans (by linarith)
    have hinv1 := inv_sub_inv_le hne hclose
    have hsq : mz ^ 2 ≤ (z₀ s) ^ 2 := by
      have := pow_le_pow_left₀ hmz_pos.le hle 2
      rwa [sq_abs] at this
    have hcoeff : 2 / (z₀ s) ^ 2 ≤ 2 / mz ^ 2 :=
      div_le_div_of_nonneg_left zero_le_two (sq_pos_of_pos hmz_pos) hsq
    have hinv2 : |(z s)⁻¹ - (z₀ s)⁻¹| ≤ (2 / mz ^ 2) * ηδ :=
      hinv1.trans (mul_le_mul hcoeff (hricc s hs) (abs_nonneg _) (by positivity))
    have htri := abs_add_le ((x s - L - driftSignal q₀ δ s) - (z s)⁻¹) ((z s)⁻¹ - (z₀ s)⁻¹)
    have hlp := hloop s hs
    dsimp [η]; linarith
  have hs0 : t ∈ Set.Icc 0 Tmax := ⟨ht, by dsimp [Tmax]; linarith⟩
  have hs1 : t + T ∈ Set.Icc 0 Tmax := ⟨by linarith, by dsimp [Tmax]; linarith⟩
  have hs2 : t + 2 * T ∈ Set.Icc 0 Tmax := ⟨by linarith, le_rfl⟩
  have hexact : driftExtractL A (L + (z₀ t)⁻¹) (L + (z₀ (t + T))⁻¹) (L + (z₀ (t + 2 * T))⁻¹) = L :=
    drift_corollary_extractL_on_linearDither L hω hε hz₀ hz₁ hz₂ hdenom
  have hlip := drift_extractL_lipschitz_bound L A
    (L + (z₀ t)⁻¹) (L + (z₀ (t + T))⁻¹) (L + (z₀ (t + 2 * T))⁻¹)
    (h t - (L + (z₀ t)⁻¹)) (h (t + T) - (L + (z₀ (t + T))⁻¹))
    (h (t + 2 * T) - (L + (z₀ (t + 2 * T))⁻¹)) η
    hdenom hexact hη_nonneg
    (herr_le hs0 hz₀ (min_le_left _ _))
    (herr_le hs1 hz₁ ((min_le_right _ _).trans (min_le_left _ _)))
    (herr_le hs2 hz₂ ((min_le_right _ _).trans (min_le_right _ _)))
    hsmall_ext
  have hrewrite :
      driftExtractL A (L + (z₀ t)⁻¹ + (h t - (L + (z₀ t)⁻¹)))
        (L + (z₀ (t + T))⁻¹ + (h (t + T) - (L + (z₀ (t + T))⁻¹)))
        (L + (z₀ (t + 2 * T))⁻¹ + (h (t + 2 * T) - (L + (z₀ (t + 2 * T))⁻¹))) =
      driftExtractL A (h t) (h (t + T)) (h (t + 2 * T)) := by
    congr 1 <;> ring
  rw [hrewrite] at hlip
  calc
    |driftExtractL A (h t) (h (t + T)) (h (t + 2 * T)) - L| ≤ Kext * η := hlip
    _ = Kext * ((2 / mz ^ 2) * (|q₀| * Zmax ^ 2 * Tmax * Real.exp (2 * |ε| * Tmax))) * δ +
        Kext * ((2 / z_min ^ 2) * (Tmax * (y_min⁻¹) ^ 2 *
          Real.exp ((2 * |ε| + δ * |q₀| * (y_min⁻¹ + Zmax)) * Tmax))) * ε ^ 2 := by
        dsimp [η, ηδ, ηε]; ring

end Papers.arxiv_2203_11696
