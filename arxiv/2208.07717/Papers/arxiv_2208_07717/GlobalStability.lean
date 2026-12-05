module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahmoud H. A. Saleh, Tarek M.
   Abed-Elhameed, "A new fractional model in Caputo sense for studying the dynamics of COVID-19
   spread in France", arXiv:2208.07717 (v1), https://arxiv.org/abs/2208.07717. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07717.NextGenAndLocalStability
public import Papers.arxiv_2208_07717.PositivityInvariance

import PaperLib.Analysis.ODE.BarbalatSplit
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Global Asymptotic Stability of the Disease-Free Equilibrium in `Υ`

Formalizes Subsection 5.1.2 (`\label{sec110}`, Theorem 2) of Saleh and Abed-Elhameed,
*A new fractional model in Caputo sense for studying the dynamics of COVID-19 spread in France*
(`arXiv:2208.07717v1`):

- **Repaired linear Lyapunov functional (`lyapunovWeight₁`, `lyapunovWeight₂`,
  `lyapunovWeight₃`, `lyapunovFunc`)**: $L(P) = \Psi_1 I + \Psi_2 H + \Psi_3 U$ with
  $\Psi_1 = 1/k_1$, $\Psi_2 = \beta q/(k_1 k_2) + \beta m \tau/(k_1 k_2 k_3)$, and
  $\Psi_3 = \beta m/(k_1 k_3)$, satisfying $\nabla L \cdot \mathrm{sihurField}(P) \le
  (R_0 - 1) I$ (`lyapunovDrift_le`).
- **Global attractivity (`tendsto_dfe_of_basicReproNumber_lt_one`)**: for $R_0 < 1$ and every
  trajectory in $\Upsilon$, $L^1$ integrability of $I(t)$ and Barbalat's
  lemma (`ODE.tendsto_zero_of_integrableOn_of_hasDerivAt_add_bound`) give $I(t) \to 0$, and
  linear exponential decay cascades yield $H(t), U(t), R(t) \to 0$ and $S(t) \to \Lambda/\mu$.
- **Lyapunov stability (`lyapunovStable_dfe_of_basicReproNumber_lt_one`)**: explicit
  $(\varepsilon, \delta)$ stability of $D_0$ in $\Upsilon$ for $R_0 < 1$.
- **Erratum counterexample (`erratum_paperLyapunov_positive_drift`)**: documents that the
  paper's published $\Psi_2 = \beta m \tau/(k_1 k_2 k_3)$ (`SIURDmodel.tex`, line 397) omits
  $\beta q/(k_1 k_2)$ and gives strictly positive drift $\beta q H \Lambda / (k_1(\Lambda + \mu H))$
  at $(\Lambda/\mu, 0, H, 0, 0)$ whenever $H > 0$ and $q > 0$.

## Main declarations

- `Papers.«arxiv-2208.07717».lyapunovWeight₁`, `Papers.«arxiv-2208.07717».lyapunovWeight₂`,
  `Papers.«arxiv-2208.07717».lyapunovWeight₃`, `Papers.«arxiv-2208.07717».lyapunovFunc`,
  `Papers.«arxiv-2208.07717».lyapunovDrift_le`,
  `Papers.«arxiv-2208.07717».fractional_lyapunovDrift_le`: repaired Lyapunov functional and
  integer-order and Caputo fractional-order drift inequalities.
- `Papers.«arxiv-2208.07717».tendsto_dfe_of_basicReproNumber_lt_one`,
  `Papers.«arxiv-2208.07717».lyapunovStable_dfe_of_basicReproNumber_lt_one`: global attractivity and
  Lyapunov stability of $D_0$ in $\Upsilon$ when $R_0 < 1$ (Theorem 2).
- `Papers.«arxiv-2208.07717».erratum_paperLyapunov_positive_drift`,
  `Papers.«arxiv-2208.07717».exists_subcritical_paperLyapunov_positive_drift`,
  `Papers.«arxiv-2208.07717».exists_subcritical_paperLyapunov_positive_drift_mem_feasibleRegion`:
  positive-drift witnesses for the paper's published $\Psi_2$ (including subcritical $R_0 < 1$
  witnesses in $\mathbb{R}_+^5$ and in $\Upsilon$).

## Source correspondence

- `SIURDmodel.tex` (`arXiv:2208.07717v1`,
  Subsection `\label{sec110}`, Theorem 2): `lyapunovWeight₁`, `lyapunovWeight₂`,
  `lyapunovWeight₃`, `lyapunovFunc`, `lyapunovDrift_le`, `fractional_lyapunovDrift_le`,
  `tendsto_dfe_of_basicReproNumber_lt_one`,
  `lyapunovStable_dfe_of_basicReproNumber_lt_one`, `erratum_paperLyapunov_positive_drift`,
  `exists_subcritical_paperLyapunov_positive_drift`.

## Formalization notes

- In `SIURDmodel.tex` (`arXiv:2208.07717v1`), Subsection 5.1.2 (line 397), $\Psi_2$ is written as
  $\beta m \tau / (k_1 k_2 k_3)$, omitting $\beta q / (k_1 k_2)$ and leaving a positive remainder
  $(\beta q / k_1) H$ in $dL/dt$ (line 400). See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2208_07717

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Repaired Lyapunov Functional and Drift Inequality -/

section LyapunovFunctional

/-- Repaired first Lyapunov weight `Ψ₁ = 1 / k₁`
(`arXiv:2208.07717v1`, Subsection `\ref{sec110}`). -/
noncomputable def lyapunovWeight₁ (p : SIHURParams) : ℝ := 1 / p.k₁

/-- Repaired second Lyapunov weight `Ψ₂ = β q / (k₁ k₂) + β m τ / (k₁ k₂ k₃)`, restoring the
`β q / (k₁ k₂)` term omitted on line 397 of `SIURDmodel.tex`. -/
noncomputable def lyapunovWeight₂ (p : SIHURParams) : ℝ :=
  p.β * p.q / (p.k₁ * p.k₂) + p.β * p.m * p.τ / (p.k₁ * p.k₂ * p.k₃)

/-- Repaired third Lyapunov weight `Ψ₃ = β m / (k₁ k₃)` (`arXiv:2208.07717v1`,
Subsection `\ref{sec110}`). -/
noncomputable def lyapunovWeight₃ (p : SIHURParams) : ℝ := p.β * p.m / (p.k₁ * p.k₃)

/-- Linear infection Lyapunov functional `L(P) = Ψ₁ I(P) + Ψ₂ H(P) + Ψ₃ U(P)`. -/
noncomputable def lyapunovFunc (p : SIHURParams) (P : SIHURState) : ℝ :=
  lyapunovWeight₁ p * infected P + lyapunovWeight₂ p * hospitalized P +
    lyapunovWeight₃ p * icu P

/-- Definitional unfolding of `lyapunovFunc`. -/
lemma lyapunovFunc_def (p : SIHURParams) (P : SIHURState) :
    lyapunovFunc p P =
      lyapunovWeight₁ p * infected P + lyapunovWeight₂ p * hospitalized P +
        lyapunovWeight₃ p * icu P := rfl

theorem lyapunovWeight₁_pos {p : SIHURParams} (hp : p.IsBiological) : 0 < lyapunovWeight₁ p :=
  div_pos zero_lt_one hp.k₁_pos

theorem lyapunovWeight₂_nonneg {p : SIHURParams} (hp : p.IsBiological) : 0 ≤ lyapunovWeight₂ p := by
  unfold lyapunovWeight₂
  have := hp.hβ.le; have := hp.hq; have := hp.hm; have := hp.hτ
  have := hp.k₁_pos.le; have := hp.k₂_pos.le; have := hp.k₃_pos.le
  positivity

theorem lyapunovWeight₃_nonneg {p : SIHURParams} (hp : p.IsBiological) : 0 ≤ lyapunovWeight₃ p := by
  unfold lyapunovWeight₃
  have := hp.hβ.le; have := hp.hm; have := hp.k₁_pos.le; have := hp.k₃_pos.le
  positivity

theorem lyapunovFunc_nonneg {p : SIHURParams} (hp : p.IsBiological) {P : SIHURState}
    (hP : P ∈ ODE.nonnegOrthant (Fin 5)) : 0 ≤ lyapunovFunc p P := by
  unfold lyapunovFunc; rw [infected_def, hospitalized_def, icu_def]
  have h1 := mul_nonneg (lyapunovWeight₁_pos hp).le (hP 1)
  have h2 := mul_nonneg (lyapunovWeight₂_nonneg hp) (hP 2)
  have h3 := mul_nonneg (lyapunovWeight₃_nonneg hp) (hP 3)
  linarith

/-- Directional derivative of `lyapunovFunc p` along `sihurField p P`:
`∇L · sihurField(P) ≤ (R₀ - 1) I(P)` on the nonnegative orthant. -/
theorem lyapunovDrift_le {p : SIHURParams} (hp : p.IsBiological) {P : SIHURState}
    (hP : P ∈ ODE.nonnegOrthant (Fin 5)) :
    lyapunovFunc p (sihurField p P) ≤ (basicReproNumber p - 1) * infected P := by
  have hk₁ := hp.k₁_pos
  have hk₂ := hp.k₂_pos
  have hk₃ := hp.k₃_pos
  have hφS : forceOfInfection p P * susceptible P ≤
      p.β * (infected P + p.q * hospitalized P + p.m * icu P) := by
    rw [forceOfInfection_def]
    have hinf_nn : 0 ≤ infected P + p.q * hospitalized P + p.m * icu P := by
      rw [infected_def, hospitalized_def, icu_def]
      have := hP 1; have := mul_nonneg hp.hq (hP 2); have := mul_nonneg hp.hm (hP 3); linarith
    rcases eq_or_lt_of_le (totalPop_nonneg hP) with hN0 | hNpos
    · rw [← hN0, div_zero, zero_mul]
      exact mul_nonneg hp.hβ.le hinf_nn
    · have hSN : susceptible P / totalPop P ≤ 1 := by
        rw [div_le_one hNpos, totalPop_def, susceptible_def, infected_def, hospitalized_def,
          icu_def, recovered_def]
        linarith [hP 1, hP 2, hP 3, hP 4]
      calc p.β * (infected P + p.q * hospitalized P + p.m * icu P) / totalPop P * susceptible P
        _ = p.β * (infected P + p.q * hospitalized P + p.m * icu P) *
              (susceptible P / totalPop P) := by ring
        _ ≤ p.β * (infected P + p.q * hospitalized P + p.m * icu P) * 1 :=
            mul_le_mul_of_nonneg_left hSN (mul_nonneg hp.hβ.le hinf_nn)
        _ = p.β * (infected P + p.q * hospitalized P + p.m * icu P) := mul_one _
  have hid :
      lyapunovWeight₁ p * (p.β * (infected P + p.q * hospitalized P + p.m * icu P) -
        p.k₁ * infected P) +
      lyapunovWeight₂ p * (p.γ₁ * infected P - p.k₂ * hospitalized P) +
      lyapunovWeight₃ p * (p.γ₂ * infected P + p.τ * hospitalized P - p.k₃ * icu P) =
      (basicReproNumber p - 1) * infected P := by
    unfold lyapunovWeight₁ lyapunovWeight₂ lyapunovWeight₃; rw [basicReproNumber_def]
    field_simp [hk₁.ne', hk₂.ne', hk₃.ne']
    ring
  unfold lyapunovFunc
  simp only [infected_sihurField, hospitalized_sihurField, icu_sihurField]
  have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_right hφS (p.k₁ * infected P))
    (lyapunovWeight₁_pos hp).le
  linarith

/-- **Caputo fractional-order Lyapunov drift inequality** (`0 < α < 1`): along any differentiable
Caputo fractional SIHUR trajectory `P` with Riemann–Liouville integrable derivative on `(0, t)` and
`P t ∈ ODE.nonnegOrthant (Fin 5)`, `${}_0^C D_t^\alpha L(P(t)) \le (R_0 - 1) I(P(t))`. -/
theorem fractional_lyapunovDrift_le {p : SIHURParams} (hp : p.IsBiological)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {P : ℝ → SIHURState}
    (hsol : IsFractionalSIHURSolution p α P) {t : ℝ} (ht : 0 < t)
    (hdiff : ∀ s ∈ Ioo 0 t, DifferentiableAt ℝ P s)
    (hint : RiemannLiouvilleIntegrable (1 - α) 0 (deriv P) t)
    (hPt : P t ∈ ODE.nonnegOrthant (Fin 5)) :
    caputoDerivative α (fun s ↦ lyapunovFunc p (P s)) t ≤
      (basicReproNumber p - 1) * infected (P t) := by
  let L : SIHURState →L[ℝ] ℝ :=
    lyapunovWeight₁ p • EuclideanSpace.proj (1 : Fin 5) +
      lyapunovWeight₂ p • EuclideanSpace.proj (2 : Fin 5) +
      lyapunovWeight₃ p • EuclideanSpace.proj (3 : Fin 5)
  change caputoDerivative α (fun s ↦ L (P s)) t ≤ (basicReproNumber p - 1) * infected (P t)
  have hcomp : caputoDeriv α 0 (fun s ↦ L (P s)) t = L (caputoDeriv α 0 P t) :=
    (ContinuousLinearMap.comp_caputoDeriv L hdiff hint).symm
  rw [caputoDerivative_eq_caputoDeriv_of_Ioo hα0 hα1, hcomp,
    ← caputoDerivative_eq_caputoDeriv_of_Ioo hα0 hα1, hsol t ht]
  exact lyapunovDrift_le hp hPt

end LyapunovFunctional

/-! ### 2. Global Asymptotic Stability of `D₀` in `Υ` (`R₀ < 1`) and Erratum Counterexample -/

section GlobalAttractivityAndStability

private lemma tendsto_zero_of_linear_decay {y g : ℝ → ℝ} {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (hy_cont : ContinuousOn y (Ici 0))
    (hy_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt y (g t - c * y t) t)
    (hy_bdd : ∀ t ≥ (0 : ℝ), |y t| ≤ M)
    (hg_tend : Tendsto g atTop (𝓝 0)) :
    Tendsto y atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hg_tend (c * ε / 2) (by positivity)
  let T₁ : ℝ := max 0 T₀
  have hT₁_nn : 0 ≤ T₁ := le_max_left 0 T₀
  have hexp0 : Tendsto (fun t : ℝ ↦ M * Real.exp (-c * (t - T₁))) atTop (𝓝 0) := by
    have hsub : Tendsto (fun t : ℝ ↦ t - T₁) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-T₁) tendsto_id
    have hmul : Tendsto (fun t : ℝ ↦ -c * (t - T₁)) atTop atBot :=
      hsub.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hmul)
  obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hexp0 (ε / 2) (half_pos hε)
  refine ⟨max T₁ T₂, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  have htT₁ : T₁ ≤ t := (le_max_left T₁ T₂).trans ht
  have htT₂ : T₂ ≤ t := (le_max_right T₁ T₂).trans ht
  let z : ℝ → ℝ := fun s ↦ y s * Real.exp (c * s)
  have hz_deriv : ∀ s ∈ Ioo T₁ t, HasDerivAt z (g s * Real.exp (c * s)) s := fun s hs ↦ by
    have hs_nn : 0 ≤ s := hT₁_nn.trans hs.1.le
    have hcs : HasDerivAt (fun r ↦ c * r) c s := by simpa using (hasDerivAt_id' s).const_mul c
    have hd : HasDerivAt z ((g s - c * y s) * Real.exp (c * s) + y s * (Real.exp (c * s) * c)) s :=
      (hy_deriv s hs_nn).mul ((Real.hasDerivAt_exp (c * s)).comp s hcs)
    refine hd.congr_deriv ?_
    ring
  have hz_cont : ContinuousOn z (Icc T₁ t) :=
    (hy_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hT₁_nn))).mul (by fun_prop)
  have hprim : ∀ s : ℝ,
      HasDerivAt (fun r ↦ (ε / 2) * Real.exp (c * r)) ((c * ε / 2) * Real.exp (c * s)) s := by
    intro s
    have hcs : HasDerivAt (fun r ↦ c * r) c s := by simpa using (hasDerivAt_id' s).const_mul c
    have hd := ((Real.hasDerivAt_exp (c * s)).comp s hcs).const_mul (ε / 2)
    refine hd.congr_deriv ?_
    ring
  have hu_mono : MonotoneOn (fun s ↦ (ε / 2) * Real.exp (c * s) - z s) (Icc T₁ t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc T₁ t)
      ((by fun_prop : Continuous fun s ↦ (ε / 2) * Real.exp (c * s)).continuousOn.sub hz_cont)
      (f' := fun s ↦ (c * ε / 2) * Real.exp (c * s) - g s * Real.exp (c * s))
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs
      exact ((hprim s).sub (hz_deriv s hs)).hasDerivWithinAt
    · rw [interior_Icc] at hs
      have hsT₀ : T₀ ≤ s := (le_max_right 0 T₀).trans hs.1.le
      have hgs : |g s| < c * ε / 2 := by simpa [Real.dist_eq] using hT₀ s hsT₀
      have hle : g s ≤ c * ε / 2 := (le_abs_self _).trans hgs.le
      have hsub_nn : 0 ≤ (c * ε / 2) * Real.exp (c * s) - g s * Real.exp (c * s) := by
        rw [← sub_mul]
        exact mul_nonneg (sub_nonneg.mpr hle) (Real.exp_pos _).le
      exact hsub_nn
  have hw_mono : MonotoneOn (fun s ↦ (ε / 2) * Real.exp (c * s) + z s) (Icc T₁ t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc T₁ t)
      ((by fun_prop : Continuous fun s ↦ (ε / 2) * Real.exp (c * s)).continuousOn.add hz_cont)
      (f' := fun s ↦ (c * ε / 2) * Real.exp (c * s) + g s * Real.exp (c * s))
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs
      exact ((hprim s).add (hz_deriv s hs)).hasDerivWithinAt
    · rw [interior_Icc] at hs
      have hsT₀ : T₀ ≤ s := (le_max_right 0 T₀).trans hs.1.le
      have hgs : |g s| < c * ε / 2 := by simpa [Real.dist_eq] using hT₀ s hsT₀
      have hge : -(c * ε / 2) ≤ g s := neg_le_of_abs_le hgs.le
      have hadd_nn : 0 ≤ (c * ε / 2) * Real.exp (c * s) + g s * Real.exp (c * s) := by
        rw [← add_mul]
        exact mul_nonneg (by linarith) (Real.exp_pos _).le
      exact hadd_nn
  have hu_le := hu_mono ⟨le_rfl, htT₁⟩ ⟨htT₁, le_rfl⟩ htT₁
  have hw_le := hw_mono ⟨le_rfl, htT₁⟩ ⟨htT₁, le_rfl⟩ htT₁
  have hzt : |z t| ≤ |z T₁| + (ε / 2) * (Real.exp (c * t) - Real.exp (c * T₁)) := by
    have h1 : z T₁ ≤ |z T₁| := le_abs_self _
    have h2 : -|z T₁| ≤ z T₁ := neg_abs_le _
    rw [abs_le]
    constructor <;> linarith
  have hy_abs : |y t| ≤ M * Real.exp (-c * (t - T₁)) + ε / 2 := by
    have hexp_pos : 0 < Real.exp (c * t) := Real.exp_pos _
    have hexp_neg : 0 < Real.exp (-c * t) := Real.exp_pos _
    have hct : c * t + -c * t = 0 := by ring
    have hmul := mul_le_mul_of_nonneg_right hzt hexp_neg.le
    have hL : |z t| * Real.exp (-c * t) = |y t| := by
      dsimp only [z]
      rw [abs_mul, abs_of_pos hexp_pos, mul_assoc, ← Real.exp_add, hct, Real.exp_zero, mul_one]
    have hR1 : |z T₁| * Real.exp (-c * t) ≤ M * Real.exp (-c * (t - T₁)) := by
      dsimp only [z]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hT₁_bdd := hy_bdd T₁ hT₁_nn
      calc |y T₁| * Real.exp (c * T₁) * Real.exp (-c * t)
        _ = |y T₁| * Real.exp (-c * (t - T₁)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ M * Real.exp (-c * (t - T₁)) :=
            mul_le_mul_of_nonneg_right hT₁_bdd (Real.exp_pos _).le
    have hR2 : (ε / 2) * (Real.exp (c * t) - Real.exp (c * T₁)) * Real.exp (-c * t) ≤ ε / 2 := by
      have hsub_le : Real.exp (c * t) - Real.exp (c * T₁) ≤ Real.exp (c * t) := by
        linarith [Real.exp_pos (c * T₁)]
      calc (ε / 2) * (Real.exp (c * t) - Real.exp (c * T₁)) * Real.exp (-c * t)
        _ ≤ (ε / 2) * Real.exp (c * t) * Real.exp (-c * t) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub_le (by positivity))
              hexp_neg.le
        _ = ε / 2 := by
            rw [mul_assoc, ← Real.exp_add, hct, Real.exp_zero, mul_one]
    linarith
  have hM_lt : M * Real.exp (-c * (t - T₁)) < ε / 2 := by
    have h := hT₂ t htT₂
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hM (Real.exp_pos _).le)] at h
    exact h
  linarith

private theorem tendsto_dfe_of_basicReproNumber_lt_one_of_pos {p : SIHURParams}
    (hp : p.IsBiological)
    (hR₀ : basicReproNumber p < 1) {P : ℝ → SIHURState} (hsol : IsSIHURSolution p P)
    (hP0 : P 0 ∈ feasibleRegion p) (hN0 : 0 < totalPop (P 0)) :
    Tendsto P atTop (𝓝 (dfe p)) := by
  have hinv := mem_feasibleRegion_of_isSIHURSolution hp hsol hP0
  have hP_cont : ContinuousOn P (Ici 0) := fun t ht ↦ (hsol t ht).continuousAt.continuousWithinAt
  let B : ℝ := p.Λ / p.μ
  have hB : 0 < B := div_pos hp.hΛ hp.hμ
  have hcoord_bdd (i : Fin 5) : ∀ t ≥ (0 : ℝ), 0 ≤ P t i ∧ P t i ≤ B := by
    intro t ht
    have hmem := hinv t ht
    refine ⟨hmem.1 i, ?_⟩
    have hle : P t i ≤ totalPop (P t) := by
      rw [totalPop_eq_sum]
      exact Finset.single_le_sum (fun j _ ↦ hmem.1 j) (Finset.mem_univ i)
    exact hle.trans hmem.2
  have hcoord_deriv (i : Fin 5) (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (fun s ↦ P s i) (sihurField p (P t) i) t := by
    change HasDerivAt (EuclideanSpace.proj i ∘ P)
      (EuclideanSpace.proj i (sihurField p (P t))) t
    exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t (hsol t ht)
  have hL_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt (fun s ↦ lyapunovFunc p (P s)) (lyapunovFunc p (sihurField p (P t))) t := by
    intro t ht
    exact (((hcoord_deriv 1 t ht).const_mul (lyapunovWeight₁ p)).add
      ((hcoord_deriv 2 t ht).const_mul (lyapunovWeight₂ p))).add
      ((hcoord_deriv 3 t ht).const_mul (lyapunovWeight₃ p))
  have hI_cont : ContinuousOn (fun t ↦ infected (P t)) (Ici 0) :=
    (EuclideanSpace.proj (1 : Fin 5)).continuous.comp_continuousOn hP_cont
  have hI_int : IntegrableOn (fun t ↦ infected (P t)) (Ici 0) volume := by
    have h1mR₀ : 0 < 1 - basicReproNumber p := by linarith
    have hIoi : IntegrableOn (fun t ↦ infected (P t)) (Ioi 0) volume := by
      refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (b := id)
        (lyapunovFunc p (P 0) / (1 - basicReproNumber p)) 0
        (fun T : ℝ ↦ by
          by_cases hT : 0 ≤ T
          · exact ((hI_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT).1
          · rw [Ioc_eq_empty_of_le (by dsimp only [id_eq]; linarith)]
            exact integrableOn_empty)
        tendsto_id ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT0
      have hL_int :
          IntervalIntegrable (fun s ↦ lyapunovFunc p (sihurField p (P s))) volume 0 T := by
        have hcont_rhs : ContinuousOn (fun s ↦ lyapunovFunc p (sihurField p (P s))) (Icc 0 T) := by
          have hcoord_cont (i : Fin 5) : ContinuousOn (fun s ↦ P s i) (Icc 0 T) :=
            (EuclideanSpace.proj i).continuous.comp_continuousOn (hP_cont.mono Icc_subset_Ici_self)
          have hN_cont : ContinuousOn (fun s ↦ totalPop (P s)) (Icc 0 T) := by
            simp only [totalPop_eq_sum, Fin.sum_univ_five]
            exact ((((hcoord_cont 0).add (hcoord_cont 1)).add (hcoord_cont 2)).add
              (hcoord_cont 3)).add (hcoord_cont 4)
          have hnum_cont : ContinuousOn
              (fun s ↦ p.β * (infected (P s) + p.q * hospitalized (P s) + p.m * icu (P s)))
              (Icc 0 T) :=
            continuousOn_const.mul
              (((hcoord_cont 1).add (continuousOn_const.mul (hcoord_cont 2))).add
                (continuousOn_const.mul (hcoord_cont 3)))
          have hφ_cont : ContinuousOn (fun s ↦ forceOfInfection p (P s)) (Icc 0 T) :=
            ContinuousOn.div₀ hnum_cont hN_cont fun s hs ↦
              (totalPop_pos_and_mem_nonnegOrthant_of_pos hp hsol hP0.1 hN0 s hs.1).1.ne'
          have hdI : ContinuousOn (fun s ↦ infected (sihurField p (P s))) (Icc 0 T) := by
            simp only [infected_sihurField]
            exact (hφ_cont.mul (hcoord_cont 0)).sub (continuousOn_const.mul (hcoord_cont 1))
          have hdH : ContinuousOn (fun s ↦ hospitalized (sihurField p (P s))) (Icc 0 T) := by
            simp only [hospitalized_sihurField]
            exact (continuousOn_const.mul (hcoord_cont 1)).sub
              (continuousOn_const.mul (hcoord_cont 2))
          have hdU : ContinuousOn (fun s ↦ icu (sihurField p (P s))) (Icc 0 T) := by
            simp only [icu_sihurField]
            exact ((continuousOn_const.mul (hcoord_cont 1)).add
              (continuousOn_const.mul (hcoord_cont 2))).sub (continuousOn_const.mul (hcoord_cont 3))
          exact ((continuousOn_const.mul hdI).add (continuousOn_const.mul hdH)).add
            (continuousOn_const.mul hdU)
        exact hcont_rhs.intervalIntegrable_of_Icc hT0
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hL_deriv s (uIcc_of_le hT0 ▸ hs).1) hL_int
      have hmono_int : ∫ s in (0 : ℝ)..T, lyapunovFunc p (sihurField p (P s)) ≤
          ∫ s in (0 : ℝ)..T, (basicReproNumber p - 1) * infected (P s) :=
        intervalIntegral.integral_mono_on hT0 hL_int
          ((hI_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT0 |>.const_mul _)
          fun s hs ↦ lyapunovDrift_le hp (hinv s hs.1).1
      rw [intervalIntegral.integral_const_mul] at hmono_int
      have hLT_nn : 0 ≤ lyapunovFunc p (P T) := lyapunovFunc_nonneg hp (hinv T hT0).1
      have hnorm_eq : ∫ s in (0 : ℝ)..T, ‖infected (P s)‖ = ∫ s in (0 : ℝ)..T, infected (P s) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hT0] at hs
        rw [infected_def]
        rw [Real.norm_eq_abs, abs_of_nonneg (hcoord_bdd 1 s hs.1).1]
      dsimp only [id_eq]
      rw [hnorm_eq, le_div_iff₀ h1mR₀]
      nlinarith
    unfold IntegrableOn
    rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    exact hIoi
  have hI_tend : Tendsto (fun t ↦ infected (P t)) atTop (𝓝 0) := by
    have hφS_cont :
        ContinuousOn (fun t ↦ forceOfInfection p (P t) * susceptible (P t)) (Ici 0) := by
      have hcoord_cont (i : Fin 5) : ContinuousOn (fun s ↦ P s i) (Ici 0) :=
        (EuclideanSpace.proj i).continuous.comp_continuousOn hP_cont
      have hN_cont : ContinuousOn (fun s ↦ totalPop (P s)) (Ici 0) := by
        simp only [totalPop_eq_sum, Fin.sum_univ_five]
        exact ((((hcoord_cont 0).add (hcoord_cont 1)).add (hcoord_cont 2)).add
          (hcoord_cont 3)).add (hcoord_cont 4)
      have hnum_cont : ContinuousOn
          (fun s ↦ p.β * (infected (P s) + p.q * hospitalized (P s) + p.m * icu (P s))) (Ici 0) :=
        continuousOn_const.mul
          (((hcoord_cont 1).add (continuousOn_const.mul (hcoord_cont 2))).add
            (continuousOn_const.mul (hcoord_cont 3)))
      have hφ_cont : ContinuousOn (fun s ↦ forceOfInfection p (P s)) (Ici 0) :=
        ContinuousOn.div₀ hnum_cont hN_cont fun s hs ↦
          (totalPop_pos_and_mem_nonnegOrthant_of_pos hp hsol hP0.1 hN0 s hs).1.ne'
      exact hφ_cont.mul (hcoord_cont 0)
    have hφS_nn : ∀ t ≥ (0 : ℝ), 0 ≤ forceOfInfection p (P t) * susceptible (P t) := by
      intro t ht
      rw [forceOfInfection_def, susceptible_def, infected_def, hospitalized_def, icu_def]
      have := hp.hβ.le; have := (hcoord_bdd 1 t ht).1; have := (hcoord_bdd 2 t ht).1
      have := (hcoord_bdd 3 t ht).1; have := (hcoord_bdd 0 t ht).1
      have := hp.hq; have := hp.hm; have := totalPop_nonneg (hinv t ht).1
      positivity
    have hφS_int :
        IntegrableOn (fun t ↦ forceOfInfection p (P t) * susceptible (P t)) (Ici 0) volume := by
      have hIoi :
          IntegrableOn (fun t ↦ forceOfInfection p (P t) * susceptible (P t)) (Ioi 0) volume := by
        refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (b := id)
          (B + p.k₁ * ∫ s in Ici (0 : ℝ), infected (P s)) 0
          (fun T : ℝ ↦ by
            by_cases hT : 0 ≤ T
            · exact ((hφS_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT).1
            · rw [Ioc_eq_empty_of_le (by dsimp only [id_eq]; linarith)]
              exact integrableOn_empty)
          tendsto_id ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT0
        have hu_sub : uIcc 0 T ⊆ Ici 0 := by rw [uIcc_of_le hT0]; exact Icc_subset_Ici_self
        have hI_deriv_eq : ∀ s ∈ uIcc 0 T,
            HasDerivAt (fun r ↦ infected (P r))
              (forceOfInfection p (P s) * susceptible (P s) - p.k₁ * infected (P s)) s := by
          intro s hs
          have hs0 : 0 ≤ s := hu_sub hs
          have hd : HasDerivAt (fun r ↦ infected (P r)) (infected (sihurField p (P s))) s :=
            hcoord_deriv 1 s hs0
          rw [infected_sihurField] at hd
          exact hd
        have hg_int : IntervalIntegrable
            (fun s ↦ forceOfInfection p (P s) * susceptible (P s) - p.k₁ * infected (P s))
            volume 0 T :=
          ((hφS_cont.mono Icc_subset_Ici_self).sub
            ((hI_cont.mono Icc_subset_Ici_self).const_mul p.k₁)).intervalIntegrable_of_Icc hT0
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hI_deriv_eq hg_int
        have hsub_int := intervalIntegral.integral_sub
          ((hφS_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := volume) hT0)
          (((hI_cont.mono Icc_subset_Ici_self).const_mul p.k₁).intervalIntegrable_of_Icc
            (μ := volume) hT0)
        rw [intervalIntegral.integral_const_mul] at hsub_int
        have hI_le_set :
            ∫ s in (0 : ℝ)..T, infected (P s) ≤ ∫ s in Ici (0 : ℝ), infected (P s) := by
          rw [intervalIntegral.integral_of_le hT0]
          exact setIntegral_mono_set (μ := volume) hI_int
            (ae_restrict_of_forall_mem measurableSet_Ici fun s hs ↦ (hcoord_bdd 1 s hs).1)
            (Filter.Eventually.of_forall fun _ hs ↦ hs.1.le)
        have hnorm_eq : ∫ s in (0 : ℝ)..T, ‖forceOfInfection p (P s) * susceptible (P s)‖ =
            ∫ s in (0 : ℝ)..T, forceOfInfection p (P s) * susceptible (P s) := by
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le hT0] at hs
          rw [Real.norm_eq_abs, abs_of_nonneg (hφS_nn s hs.1)]
        have hIT_le : infected (P T) ≤ B := (hcoord_bdd 1 T hT0).2
        have hI0_nn : 0 ≤ infected (P 0) := (hcoord_bdd 1 0 le_rfl).1
        have hk₁_pos := hp.k₁_pos
        dsimp only [id_eq]
        rw [hnorm_eq]
        nlinarith
      unfold IntegrableOn
      rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
      exact hIoi
    refine (ODE.tendsto_zero_of_integrableOn_of_hasDerivAt_add_bound
      (M := p.k₁ * B) hI_int
      (fun t ht ↦ by
        have hd : HasDerivAt (fun r ↦ infected (P r)) (infected (sihurField p (P t))) t :=
          hcoord_deriv 1 t ht
        rw [infected_sihurField, sub_eq_add_neg] at hd
        exact hd)
      hφS_int ((hI_cont.const_mul p.k₁).neg.aestronglyMeasurable measurableSet_Ici)
      fun t ht ↦ ?_).2
    dsimp only [Pi.neg_apply]
    have h1_nn : 0 ≤ infected (P t) := (hcoord_bdd 1 t ht).1
    have h1_le : infected (P t) ≤ B := (hcoord_bdd 1 t ht).2
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg hp.k₁_pos.le h1_nn)]
    exact mul_le_mul_of_nonneg_left h1_le hp.k₁_pos.le
  have hH_tend : Tendsto (fun t ↦ hospitalized (P t)) atTop (𝓝 0) :=
    tendsto_zero_of_linear_decay hp.k₂_pos hB.le
      ((EuclideanSpace.proj (2 : Fin 5)).continuous.comp_continuousOn hP_cont)
      (fun t ht ↦ hcoord_deriv 2 t ht)
      (fun t ht ↦ by
        rw [hospitalized_def]
        rw [abs_of_nonneg (hcoord_bdd 2 t ht).1]; exact (hcoord_bdd 2 t ht).2)
      (by simpa using hI_tend.const_mul p.γ₁)
  have hU_tend : Tendsto (fun t ↦ icu (P t)) atTop (𝓝 0) :=
    tendsto_zero_of_linear_decay hp.k₃_pos hB.le
      ((EuclideanSpace.proj (3 : Fin 5)).continuous.comp_continuousOn hP_cont)
      (fun t ht ↦ hcoord_deriv 3 t ht)
      (fun t ht ↦ by
        rw [icu_def]
        rw [abs_of_nonneg (hcoord_bdd 3 t ht).1]; exact (hcoord_bdd 3 t ht).2)
      (by simpa using (hI_tend.const_mul p.γ₂).add (hH_tend.const_mul p.τ))
  have hR_g_tend : Tendsto (fun t ↦ p.θ₁ * infected (P t) + p.θ₂ * hospitalized (P t) +
      p.θ₃ * icu (P t)) atTop (𝓝 0) := by
    simpa using ((hI_tend.const_mul p.θ₁).add (hH_tend.const_mul p.θ₂)).add
      (hU_tend.const_mul p.θ₃)
  have hR_tend : Tendsto (fun t ↦ recovered (P t)) atTop (𝓝 0) :=
    tendsto_zero_of_linear_decay hp.hμ hB.le
      ((EuclideanSpace.proj (4 : Fin 5)).continuous.comp_continuousOn hP_cont)
      (fun t ht ↦ hcoord_deriv 4 t ht)
      (fun t ht ↦ by
        rw [recovered_def]
        rw [abs_of_nonneg (hcoord_bdd 4 t ht).1]; exact (hcoord_bdd 4 t ht).2)
      hR_g_tend
  have hφS_tend :
      Tendsto (fun t ↦ -(forceOfInfection p (P t) * susceptible (P t))) atTop (𝓝 0) := by
    have hub_tend : Tendsto (fun t ↦ p.β * (infected (P t) + p.q * hospitalized (P t) +
        p.m * icu (P t))) atTop (𝓝 0) := by
      simpa using ((hI_tend.add (hH_tend.const_mul p.q)).add (hU_tend.const_mul p.m)).const_mul p.β
    have h0_tend : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
    have hpos_tend :
        Tendsto (fun t ↦ forceOfInfection p (P t) * susceptible (P t)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0_tend hub_tend ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        rw [forceOfInfection_def, susceptible_def, infected_def, hospitalized_def, icu_def]
        have := hp.hβ.le; have := (hcoord_bdd 1 t ht).1; have := (hcoord_bdd 2 t ht).1
        have := (hcoord_bdd 3 t ht).1; have := (hcoord_bdd 0 t ht).1
        have := hp.hq; have := hp.hm; have := totalPop_nonneg (hinv t ht).1
        positivity
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        rw [forceOfInfection_def]
        have hinf_nn : 0 ≤ infected (P t) + p.q * hospitalized (P t) + p.m * icu (P t) := by
          rw [infected_def, hospitalized_def, icu_def]
          have := (hcoord_bdd 1 t ht).1
          have := (hcoord_bdd 2 t ht).1
          have := (hcoord_bdd 3 t ht).1
          have := hp.hq; have := hp.hm; nlinarith
        rcases eq_or_lt_of_le (totalPop_nonneg (hinv t ht).1) with hN0 | hNpos
        · rw [← hN0, div_zero, zero_mul]; exact mul_nonneg hp.hβ.le hinf_nn
        · have hSN : susceptible (P t) / totalPop (P t) ≤ 1 := by
            rw [div_le_one hNpos, totalPop_def, susceptible_def, infected_def, hospitalized_def,
              icu_def, recovered_def]
            linarith [(hcoord_bdd 1 t ht).1, (hcoord_bdd 2 t ht).1,
              (hcoord_bdd 3 t ht).1, (hcoord_bdd 4 t ht).1]
          calc p.β * (infected (P t) + p.q * hospitalized (P t) + p.m * icu (P t)) /
                totalPop (P t) * susceptible (P t)
            _ = p.β * (infected (P t) + p.q * hospitalized (P t) + p.m * icu (P t)) *
                  (susceptible (P t) / totalPop (P t)) := by ring
            _ ≤ p.β * (infected (P t) + p.q * hospitalized (P t) + p.m * icu (P t)) * 1 :=
                mul_le_mul_of_nonneg_left hSN (mul_nonneg hp.hβ.le hinf_nn)
            _ = p.β * (infected (P t) + p.q * hospitalized (P t) + p.m * icu (P t)) := mul_one _
    simpa using hpos_tend.neg
  have hS_sub_tend : Tendsto (fun t ↦ susceptible (P t) - B) atTop (𝓝 0) := by
    have hS_cont : ContinuousOn (fun t ↦ susceptible (P t) - B) (Ici 0) :=
      ((EuclideanSpace.proj (0 : Fin 5)).continuous.comp_continuousOn hP_cont).sub
        continuousOn_const
    refine tendsto_zero_of_linear_decay hp.hμ hB.le hS_cont
      (fun t ht ↦ ?_)
      (fun t ht ↦ by
        rw [susceptible_def]
        rw [abs_le]; constructor <;> linarith [(hcoord_bdd 0 t ht).1, (hcoord_bdd 0 t ht).2])
      hφS_tend
    have hd := (hcoord_deriv 0 t ht).sub_const B
    refine hd.congr_deriv ?_
    change susceptible (sihurField p (P t)) = _
    rw [susceptible_sihurField]
    have hΛB : p.Λ = p.μ * B := by dsimp only [B]; field_simp [hp.hμ.ne']
    linarith
  have hS_tend : Tendsto (fun t ↦ susceptible (P t)) atTop (𝓝 B) := by
    simpa using hS_sub_tend.add (tendsto_const_nhds (x := B))
  have hpi : Tendsto (fun t (i : Fin 5) ↦ (P t).ofLp i) atTop
      (𝓝 fun i : Fin 5 ↦ (dfe p).ofLp i) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simpa [dfe_def, mkState_apply, B, susceptible_def] using hS_tend
    · simpa [dfe_def, mkState_apply, infected_def] using hI_tend
    · simpa [dfe_def, mkState_apply, hospitalized_def] using hH_tend
    · simpa [dfe_def, mkState_apply, icu_def] using hU_tend
    · simpa [dfe_def, mkState_apply, recovered_def] using hR_tend
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 5 ↦ ℝ)).continuousAt.tendsto.comp hpi

/-- **Global attractivity of the disease-free equilibrium `D₀` in `Υ` when `R₀ < 1`**
(Theorem 2, `arXiv:2208.07717v1`, Subsection `\ref{sec110}`): for every integer-order SIHUR
solution `P` starting in `feasibleRegion p`, `P(t) → D₀` as `t → ∞`. -/
theorem tendsto_dfe_of_basicReproNumber_lt_one {p : SIHURParams} (hp : p.IsBiological)
    (hR₀ : basicReproNumber p < 1) {P : ℝ → SIHURState} (hsol : IsSIHURSolution p P)
    (hP0 : P 0 ∈ feasibleRegion p) :
    Tendsto P atTop (𝓝 (dfe p)) := by
  let Q : ℝ → SIHURState := fun s ↦ P (1 + s)
  have hQ_sol : IsSIHURSolution p Q := fun s hs ↦ by
    have hds : HasDerivAt (fun r : ℝ ↦ 1 + r) 1 s := by
      simpa using (hasDerivAt_id s).const_add 1
    have hd := (hsol (1 + s) (by linarith)).scomp s hds
    rw [one_smul] at hd
    exact hd
  have hQ0_mem : Q 0 ∈ feasibleRegion p := by
    simpa [Q] using mem_feasibleRegion_of_isSIHURSolution hp hsol hP0 1 zero_le_one
  have hQ0_pos : 0 < totalPop (Q 0) := by
    simpa [Q] using (totalPop_pos_and_mem_nonnegOrthant hp hsol hP0.1).1 1 zero_lt_one
  have hQ_tend := tendsto_dfe_of_basicReproNumber_lt_one_of_pos hp hR₀ hQ_sol hQ0_mem hQ0_pos
  have hshift : Tendsto (fun t : ℝ ↦ t + -1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id
  simpa [Q, Function.comp_def, add_neg_cancel_left] using hQ_tend.comp hshift

private lemma linear_ode_upper_bound (y : ℝ → ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hy0 : 0 ≤ y 0)
    (hy_cont : ContinuousOn y (Ici 0))
    (hy_deriv : ∀ s ≥ (0 : ℝ), HasDerivAt y (deriv y s) s)
    (hy_ineq : ∀ s ≥ (0 : ℝ), deriv y s ≤ b - a * y s) :
    ∀ s ≥ (0 : ℝ), y s ≤ y 0 + b / a := by
  intro s hs
  let z : ℝ → ℝ := fun r ↦ (y r - b / a) * Real.exp (a * r)
  have hz_mono : MonotoneOn (fun r ↦ -z r) (Icc 0 s) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s)
      (((hy_cont.mono Icc_subset_Ici_self).sub continuousOn_const).mul (by fun_prop)).neg
      (fun r hr ↦ by
        rw [interior_Icc] at hr
        have har : HasDerivAt (fun u ↦ a * u) a r := by simpa using (hasDerivAt_id' r).const_mul a
        have hd := ((hy_deriv r hr.1.le).sub_const (b / a)).mul
          ((Real.hasDerivAt_exp (a * r)).comp r har)
        simp only [Function.comp_apply] at hd
        exact hd.neg.hasDerivWithinAt)
      (fun r hr ↦ by
        rw [interior_Icc] at hr
        have hineq := hy_ineq r hr.1.le
        have hab : a * (b / a) = b := mul_div_cancel₀ b ha.ne'
        have hfac : -(deriv y r * Real.exp (a * r) +
            (y r - b / a) * (Real.exp (a * r) * a)) =
            (b - a * y r - deriv y r) * Real.exp (a * r) := by
          calc -(deriv y r * Real.exp (a * r) + (y r - b / a) * (Real.exp (a * r) * a))
            _ = (a * (b / a) - a * y r - deriv y r) * Real.exp (a * r) := by ring
            _ = (b - a * y r - deriv y r) * Real.exp (a * r) := by rw [hab]
        rw [hfac]
        exact mul_nonneg (sub_nonneg.mpr hineq) (Real.exp_pos _).le)
  have hle := hz_mono ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
  have hz0 : z 0 = y 0 - b / a := by simp [z]
  have hzs : z s ≤ y 0 - b / a := by linarith
  have hmul := mul_le_mul_of_nonneg_right hzs (Real.exp_pos (-a * s)).le
  have hL : z s * Real.exp (-a * s) = y s - b / a := by
    dsimp only [z]
    rw [mul_assoc, ← Real.exp_add]
    have hzero : a * s + -a * s = 0 := by ring
    rw [hzero, Real.exp_zero, mul_one]
  have hR : (y 0 - b / a) * Real.exp (-a * s) ≤ max 0 (y 0 - b / a) := by
    calc (y 0 - b / a) * Real.exp (-a * s)
      _ ≤ max 0 (y 0 - b / a) * Real.exp (-a * s) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
      _ ≤ max 0 (y 0 - b / a) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (le_max_left _ _)
          rw [Real.exp_le_one_iff]
          nlinarith
      _ = max 0 (y 0 - b / a) := mul_one _
  have hmax : max 0 (y 0 - b / a) ≤ y 0 :=
    max_le hy0 (by linarith [div_nonneg hb ha.le])
  linarith

private lemma dfe_trajectory_bounds {p : SIHURParams} (hp : p.IsBiological)
    (hR₀ : basicReproNumber p < 1) {P : ℝ → SIHURState} (hsol : IsSIHURSolution p P)
    (hP0 : P 0 ∈ feasibleRegion p)
    {wL cI cH cU cR cS : ℝ}
    (hwL : wL = lyapunovWeight₁ p + lyapunovWeight₂ p + lyapunovWeight₃ p)
    (hcI : cI = p.k₁ * wL)
    (hcH : cH = 1 + (p.γ₁ / p.k₂) * cI)
    (hcU : cU = 1 + (p.γ₂ * cI + p.τ * cH) / p.k₃)
    (hcR : cR = 1 + (p.θ₁ * cI + p.θ₂ * cH + p.θ₃ * cU) / p.μ)
    (hcS : cS = 1 + (p.β * (cI + p.q * cH + p.m * cU)) / p.μ) :
    ∀ t ≥ (0 : ℝ),
      |susceptible (P t) - p.Λ / p.μ| ≤ cS * ‖P 0 - dfe p‖ ∧
      infected (P t) ≤ cI * ‖P 0 - dfe p‖ ∧
      hospitalized (P t) ≤ cH * ‖P 0 - dfe p‖ ∧
      icu (P t) ≤ cU * ‖P 0 - dfe p‖ ∧
      recovered (P t) ≤ cR * ‖P 0 - dfe p‖ := by
  have hk₁ := hp.k₁_pos; have hk₂ := hp.k₂_pos; have hk₃ := hp.k₃_pos; have hμ := hp.hμ
  have hwL_pos : 0 < wL := by
    rw [hwL]
    linarith [lyapunovWeight₁_pos hp, lyapunovWeight₂_nonneg hp, lyapunovWeight₃_nonneg hp]
  have hcI_pos : 0 < cI := by rw [hcI]; exact mul_pos hk₁ hwL_pos
  have hcH_pos : 0 < cH := by rw [hcH]; have := hp.hγ₁; positivity
  have hcU_pos : 0 < cU := by rw [hcU]; have := hp.hγ₂; have := hp.hτ; positivity
  have hinv := mem_feasibleRegion_of_isSIHURSolution hp hsol hP0
  have hP_cont : ContinuousOn P (Ici 0) := fun s hs ↦ (hsol s hs).continuousAt.continuousWithinAt
  have hcoord0 (i : Fin 5) : |P 0 i - dfe p i| ≤ ‖P 0 - dfe p‖ := by
    simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (P 0 - dfe p) i
  have hdfei (i : Fin 5) (hi : i ≠ 0) : dfe p i = 0 := by
    fin_cases i <;> simp_all [dfe_def, mkState_apply]
  have hS0_diff : |susceptible (P 0) - p.Λ / p.μ| ≤ ‖P 0 - dfe p‖ := hcoord0 0
  have hzero0 (i : Fin 5) (hi : i ≠ 0) : P 0 i ≤ ‖P 0 - dfe p‖ := by
    have h := hcoord0 i
    rw [hdfei i hi, sub_zero, abs_of_nonneg (hP0.1 i)] at h
    exact h
  have hL0_le : lyapunovFunc p (P 0) ≤ wL * ‖P 0 - dfe p‖ := by
    unfold lyapunovFunc; rw [hwL]
    have h1 := mul_le_mul_of_nonneg_left (hzero0 1 (by decide)) (lyapunovWeight₁_pos hp).le
    have h2 := mul_le_mul_of_nonneg_left (hzero0 2 (by decide)) (lyapunovWeight₂_nonneg hp)
    have h3 := mul_le_mul_of_nonneg_left (hzero0 3 (by decide)) (lyapunovWeight₃_nonneg hp)
    change lyapunovWeight₁ p * P 0 1 + lyapunovWeight₂ p * P 0 2 + lyapunovWeight₃ p * P 0 3 ≤ _
    linarith
  have hcoord_deriv (i : Fin 5) (s : ℝ) (hs : 0 ≤ s) :
      HasDerivAt (fun r ↦ P r i) (sihurField p (P s) i) s := by
    change HasDerivAt (EuclideanSpace.proj i ∘ P)
      (EuclideanSpace.proj i (sihurField p (P s))) s
    exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt s (hsol s hs)
  have hI_bound : ∀ s ≥ (0 : ℝ), infected (P s) ≤ cI * ‖P 0 - dfe p‖ := by
    intro s hs
    have hLs_mono : lyapunovFunc p (P s) ≤ lyapunovFunc p (P 0) := by
      have hL_cont : ContinuousOn (fun r ↦ lyapunovFunc p (P r)) (Icc 0 s) :=
        (((EuclideanSpace.proj (1 : Fin 5)).continuous.comp_continuousOn
          (hP_cont.mono Icc_subset_Ici_self)).const_mul _).add
          (((EuclideanSpace.proj (2 : Fin 5)).continuous.comp_continuousOn
            (hP_cont.mono Icc_subset_Ici_self)).const_mul _) |>.add
          (((EuclideanSpace.proj (3 : Fin 5)).continuous.comp_continuousOn
            (hP_cont.mono Icc_subset_Ici_self)).const_mul _)
      have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s) hL_cont.neg
        (fun r hr ↦ by
          rw [interior_Icc] at hr
          have hd := (((hcoord_deriv 1 r hr.1.le).const_mul (lyapunovWeight₁ p)).add
            ((hcoord_deriv 2 r hr.1.le).const_mul (lyapunovWeight₂ p))).add
            ((hcoord_deriv 3 r hr.1.le).const_mul (lyapunovWeight₃ p))
          exact hd.neg.hasDerivWithinAt)
        (fun r hr ↦ by
          rw [interior_Icc] at hr
          have hdrift := lyapunovDrift_le hp (hinv r hr.1.le).1
          have hnonpos : (basicReproNumber p - 1) * infected (P r) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith) ((hinv r hr.1.le).1 1)
          unfold lyapunovFunc at hdrift
          simp only [infected_def, hospitalized_def, icu_def] at hdrift
          rw [infected_def] at hnonpos
          change -(lyapunovWeight₁ p * (sihurField p (P r)).ofLp 1 +
            lyapunovWeight₂ p * (sihurField p (P r)).ofLp 2 +
            lyapunovWeight₃ p * (sihurField p (P r)).ofLp 3) ≥ 0
          linarith)
      have h0s := hmono ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
      dsimp only [Pi.neg_apply] at h0s
      linarith
    have hL_lb : (1 / p.k₁) * infected (P s) ≤ lyapunovFunc p (P s) := by
      unfold lyapunovFunc lyapunovWeight₁; rw [infected_def, hospitalized_def, icu_def]
      have h2 := mul_nonneg (lyapunovWeight₂_nonneg hp) ((hinv s hs).1 2)
      have h3 := mul_nonneg (lyapunovWeight₃_nonneg hp) ((hinv s hs).1 3)
      linarith
    have h1 : infected (P s) ≤ p.k₁ * lyapunovFunc p (P 0) := by
      rw [one_div, inv_mul_eq_div, div_le_iff₀ hk₁] at hL_lb
      nlinarith
    have h2 : p.k₁ * lyapunovFunc p (P 0) ≤ cI * ‖P 0 - dfe p‖ := by
      rw [hcI]
      calc p.k₁ * lyapunovFunc p (P 0) ≤ p.k₁ * (wL * ‖P 0 - dfe p‖) :=
            mul_le_mul_of_nonneg_left hL0_le hk₁.le
        _ = p.k₁ * wL * ‖P 0 - dfe p‖ := by ring
    exact h1.trans h2
  have hH_bound : ∀ s ≥ (0 : ℝ), hospitalized (P s) ≤ cH * ‖P 0 - dfe p‖ := by
    let bH := p.γ₁ * (cI * ‖P 0 - dfe p‖)
    have hbH : 0 ≤ bH := mul_nonneg hp.hγ₁ (mul_nonneg hcI_pos.le (norm_nonneg _))
    have hb := linear_ode_upper_bound (fun r ↦ P r 2) p.k₂ bH hk₂ hbH (hP0.1 2)
      ((EuclideanSpace.proj (2 : Fin 5)).continuous.comp_continuousOn hP_cont)
      (fun s hs ↦ (hcoord_deriv 2 s hs).deriv ▸ hcoord_deriv 2 s hs)
      (fun s hs ↦ by
        rw [(hcoord_deriv 2 s hs).deriv]
        change hospitalized (sihurField p (P s)) ≤ bH - p.k₂ * hospitalized (P s)
        rw [hospitalized_sihurField]
        have := mul_le_mul_of_nonneg_left (hI_bound s hs) hp.hγ₁
        dsimp only [bH]; linarith)
    intro s hs
    have h1 := hb s hs
    have h0 := hzero0 2 (by decide)
    have hring : bH / p.k₂ = (p.γ₁ / p.k₂) * cI * ‖P 0 - dfe p‖ := by dsimp only [bH]; ring
    rw [hcH]
    calc hospitalized (P s)
      _ ≤ P 0 2 + bH / p.k₂ := h1
      _ ≤ ‖P 0 - dfe p‖ + (p.γ₁ / p.k₂) * cI * ‖P 0 - dfe p‖ := by linarith
      _ = (1 + (p.γ₁ / p.k₂) * cI) * ‖P 0 - dfe p‖ := by ring
  have hU_bound : ∀ s ≥ (0 : ℝ), icu (P s) ≤ cU * ‖P 0 - dfe p‖ := by
    let bU := (p.γ₂ * cI + p.τ * cH) * ‖P 0 - dfe p‖
    have hbU : 0 ≤ bU :=
      mul_nonneg (add_nonneg (mul_nonneg hp.hγ₂ hcI_pos.le) (mul_nonneg hp.hτ hcH_pos.le))
        (norm_nonneg _)
    have hb := linear_ode_upper_bound (fun r ↦ P r 3) p.k₃ bU hk₃ hbU (hP0.1 3)
      ((EuclideanSpace.proj (3 : Fin 5)).continuous.comp_continuousOn hP_cont)
      (fun s hs ↦ (hcoord_deriv 3 s hs).deriv ▸ hcoord_deriv 3 s hs)
      (fun s hs ↦ by
        rw [(hcoord_deriv 3 s hs).deriv]
        change icu (sihurField p (P s)) ≤ bU - p.k₃ * icu (P s)
        rw [icu_sihurField]
        have := mul_le_mul_of_nonneg_left (hI_bound s hs) hp.hγ₂
        have := mul_le_mul_of_nonneg_left (hH_bound s hs) hp.hτ
        dsimp only [bU]; linarith)
    intro s hs
    have h1 := hb s hs
    have h0 := hzero0 3 (by decide)
    have hring : bU / p.k₃ = (p.γ₂ * cI + p.τ * cH) / p.k₃ * ‖P 0 - dfe p‖ := by
      dsimp only [bU]; ring
    rw [hcU]
    calc icu (P s)
      _ ≤ P 0 3 + bU / p.k₃ := h1
      _ ≤ ‖P 0 - dfe p‖ + (p.γ₂ * cI + p.τ * cH) / p.k₃ * ‖P 0 - dfe p‖ := by linarith
      _ = (1 + (p.γ₂ * cI + p.τ * cH) / p.k₃) * ‖P 0 - dfe p‖ := by ring
  have hR_bound : ∀ s ≥ (0 : ℝ), recovered (P s) ≤ cR * ‖P 0 - dfe p‖ := by
    let bR := (p.θ₁ * cI + p.θ₂ * cH + p.θ₃ * cU) * ‖P 0 - dfe p‖
    have hbR : 0 ≤ bR :=
      mul_nonneg
        (add_nonneg (add_nonneg (mul_nonneg hp.hθ₁ hcI_pos.le) (mul_nonneg hp.hθ₂ hcH_pos.le))
          (mul_nonneg hp.hθ₃ hcU_pos.le))
        (norm_nonneg _)
    have hb := linear_ode_upper_bound (fun r ↦ P r 4) p.μ bR hμ hbR (hP0.1 4)
      ((EuclideanSpace.proj (4 : Fin 5)).continuous.comp_continuousOn hP_cont)
      (fun s hs ↦ (hcoord_deriv 4 s hs).deriv ▸ hcoord_deriv 4 s hs)
      (fun s hs ↦ by
        rw [(hcoord_deriv 4 s hs).deriv]
        change recovered (sihurField p (P s)) ≤ bR - p.μ * recovered (P s)
        rw [recovered_sihurField]
        have := mul_le_mul_of_nonneg_left (hI_bound s hs) hp.hθ₁
        have := mul_le_mul_of_nonneg_left (hH_bound s hs) hp.hθ₂
        have := mul_le_mul_of_nonneg_left (hU_bound s hs) hp.hθ₃
        dsimp only [bR]; linarith)
    intro s hs
    have h1 := hb s hs
    have h0 := hzero0 4 (by decide)
    have hring : bR / p.μ = (p.θ₁ * cI + p.θ₂ * cH + p.θ₃ * cU) / p.μ * ‖P 0 - dfe p‖ := by
      dsimp only [bR]; ring
    rw [hcR]
    calc recovered (P s)
      _ ≤ P 0 4 + bR / p.μ := h1
      _ ≤ ‖P 0 - dfe p‖ + (p.θ₁ * cI + p.θ₂ * cH + p.θ₃ * cU) / p.μ * ‖P 0 - dfe p‖ := by linarith
      _ = (1 + (p.θ₁ * cI + p.θ₂ * cH + p.θ₃ * cU) / p.μ) * ‖P 0 - dfe p‖ := by ring
  have hS_bound : ∀ t ≥ (0 : ℝ), |susceptible (P t) - p.Λ / p.μ| ≤ cS * ‖P 0 - dfe p‖ := by
    intro t ht
    have hS_upper : susceptible (P t) ≤ p.Λ / p.μ := by
      have htot := (hinv t ht).2
      rw [totalPop_eq_sum, Fin.sum_univ_five] at htot
      have := (hinv t ht).1 1; have := (hinv t ht).1 2
      have := (hinv t ht).1 3; have := (hinv t ht).1 4
      change P t 0 ≤ p.Λ / p.μ; linarith
    have h0_nn : 0 ≤ p.Λ / p.μ - susceptible (P 0) := by
      have htot := hP0.2
      rw [totalPop_eq_sum, Fin.sum_univ_five] at htot
      have := hP0.1 1; have := hP0.1 2; have := hP0.1 3; have := hP0.1 4
      change 0 ≤ p.Λ / p.μ - P 0 0; linarith
    let bS := p.β * (cI + p.q * cH + p.m * cU) * ‖P 0 - dfe p‖
    have hbS : 0 ≤ bS :=
      mul_nonneg
        (mul_nonneg hp.hβ.le (add_nonneg (add_nonneg hcI_pos.le (mul_nonneg hp.hq hcH_pos.le))
          (mul_nonneg hp.hm hcU_pos.le)))
        (norm_nonneg _)
    have hS_cont : ContinuousOn (fun r ↦ p.Λ / p.μ - P r 0) (Ici 0) :=
      continuousOn_const.sub
        ((EuclideanSpace.proj (0 : Fin 5)).continuous.comp_continuousOn hP_cont)
    have hb := linear_ode_upper_bound (fun r ↦ p.Λ / p.μ - P r 0) p.μ bS hμ hbS h0_nn
      hS_cont
      (fun s hs ↦ ((hasDerivAt_const s (p.Λ / p.μ)).sub (hcoord_deriv 0 s hs)).deriv ▸
        ((hasDerivAt_const s (p.Λ / p.μ)).sub (hcoord_deriv 0 s hs)))
      (fun s hs ↦ by
        have hdS : HasDerivAt (fun r ↦ p.Λ / p.μ - P r 0) (0 - sihurField p (P s) 0) s :=
          (hasDerivAt_const s (p.Λ / p.μ)).sub (hcoord_deriv 0 s hs)
        rw [hdS.deriv]
        change 0 - susceptible (sihurField p (P s)) ≤ bS - p.μ * (p.Λ / p.μ - susceptible (P s))
        rw [susceptible_sihurField]
        have hΛ : p.Λ = p.μ * (p.Λ / p.μ) := by field_simp [hμ.ne']
        have hφS : forceOfInfection p (P s) * susceptible (P s) ≤ bS := by
          rw [forceOfInfection_def]
          have hinf : infected (P s) + p.q * hospitalized (P s) + p.m * icu (P s) ≤
              (cI + p.q * cH + p.m * cU) * ‖P 0 - dfe p‖ := by
            have := hI_bound s hs
            have := mul_le_mul_of_nonneg_left (hH_bound s hs) hp.hq
            have := mul_le_mul_of_nonneg_left (hU_bound s hs) hp.hm
            linarith
          rcases eq_or_lt_of_le (totalPop_nonneg (hinv s hs).1) with hN0 | hNpos
          · rw [← hN0, div_zero, zero_mul]; exact hbS
          · have hSN : susceptible (P s) / totalPop (P s) ≤ 1 := by
              rw [div_le_one hNpos, totalPop_def, susceptible_def, infected_def, hospitalized_def,
                icu_def, recovered_def]
              linarith [(hinv s hs).1 1, (hinv s hs).1 2, (hinv s hs).1 3, (hinv s hs).1 4]
            have hinf_nn : 0 ≤ (cI + p.q * cH + p.m * cU) * ‖P 0 - dfe p‖ :=
              mul_nonneg (add_nonneg (add_nonneg hcI_pos.le (mul_nonneg hp.hq hcH_pos.le))
                (mul_nonneg hp.hm hcU_pos.le)) (norm_nonneg _)
            calc p.β * (infected (P s) + p.q * hospitalized (P s) + p.m * icu (P s)) /
                  totalPop (P s) * susceptible (P s)
              _ = p.β * (infected (P s) + p.q * hospitalized (P s) + p.m * icu (P s)) *
                    (susceptible (P s) / totalPop (P s)) := by ring
              _ ≤ p.β * ((cI + p.q * cH + p.m * cU) * ‖P 0 - dfe p‖) * 1 :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hinf hp.hβ.le) hSN
                    (div_nonneg ((hinv s hs).1 0) hNpos.le) (mul_nonneg hp.hβ.le hinf_nn)
              _ = bS := by dsimp only [bS]; ring
        linarith)
    have h1 := hb t ht
    have h0_le : p.Λ / p.μ - susceptible (P 0) ≤ ‖P 0 - dfe p‖ := by
      rw [abs_sub_comm, abs_of_nonneg h0_nn] at hS0_diff; exact hS0_diff
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hS_upper)]
    have hring : bS / p.μ = p.β * (cI + p.q * cH + p.m * cU) / p.μ * ‖P 0 - dfe p‖ := by
      dsimp only [bS]; ring
    rw [hcS]
    calc p.Λ / p.μ - susceptible (P t)
      _ ≤ (p.Λ / p.μ - susceptible (P 0)) + bS / p.μ := h1
      _ ≤ ‖P 0 - dfe p‖ + p.β * (cI + p.q * cH + p.m * cU) / p.μ * ‖P 0 - dfe p‖ := by linarith
      _ = (1 + p.β * (cI + p.q * cH + p.m * cU) / p.μ) * ‖P 0 - dfe p‖ := by ring
  exact fun t ht ↦ ⟨hS_bound t ht, hI_bound t ht, hH_bound t ht, hU_bound t ht, hR_bound t ht⟩

/-- **Lyapunov stability of `D₀` in `Υ` when `R₀ < 1`** (Theorem 2, `arXiv:2208.07717v1`,
Subsection `\ref{sec110}`): for every `ε > 0`, there exists `δ > 0` such that any integer-order
SIHUR solution `P` starting in `feasibleRegion p` with `‖P 0 - dfe p‖ < δ` satisfies
`‖P t - dfe p‖ < ε` for all `t ≥ 0`. -/
theorem lyapunovStable_dfe_of_basicReproNumber_lt_one {p : SIHURParams} (hp : p.IsBiological)
    (hR₀ : basicReproNumber p < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {P : ℝ → SIHURState}, IsSIHURSolution p P →
      P 0 ∈ feasibleRegion p → ‖P 0 - dfe p‖ < δ →
      ∀ t ≥ (0 : ℝ), ‖P t - dfe p‖ < ε := by
  generalize hwL : lyapunovWeight₁ p + lyapunovWeight₂ p + lyapunovWeight₃ p = wL
  generalize hcI : p.k₁ * wL = cI
  generalize hcH : 1 + (p.γ₁ / p.k₂) * cI = cH
  generalize hcU : 1 + (p.γ₂ * cI + p.τ * cH) / p.k₃ = cU
  generalize hcR : 1 + (p.θ₁ * cI + p.θ₂ * cH + p.θ₃ * cU) / p.μ = cR
  generalize hcS : 1 + (p.β * (cI + p.q * cH + p.m * cU)) / p.μ = cS
  generalize hM : cS + cI + cH + cU + cR = M
  generalize hC : 5 * M + 1 = C
  have hwL_pos : 0 < wL := by
    rw [← hwL]
    linarith [lyapunovWeight₁_pos hp, lyapunovWeight₂_nonneg hp, lyapunovWeight₃_nonneg hp]
  have hcI_pos : 0 < cI := by rw [← hcI]; exact mul_pos hp.k₁_pos hwL_pos
  have hcH_pos : 0 < cH := by rw [← hcH]; have := hp.hγ₁; have := hp.k₂_pos; positivity
  have hcU_pos : 0 < cU := by
    rw [← hcU]; have := hp.hγ₂; have := hp.hτ; have := hp.k₃_pos; positivity
  have hcR_pos : 0 < cR := by
    rw [← hcR]; have := hp.hθ₁; have := hp.hθ₂; have := hp.hθ₃; have := hp.hμ; positivity
  have hcS_pos : 0 < cS := by
    rw [← hcS]; have := hp.hβ; have := hp.hq; have := hp.hm; have := hp.hμ; positivity
  have hM_nn : 0 ≤ M := by rw [← hM]; linarith
  have hC_pos : 0 < C := by rw [← hC]; linarith
  have hhalfB_pos : 0 < p.Λ / (2 * p.μ) := div_pos hp.hΛ (mul_pos two_pos hp.hμ)
  refine ⟨min (ε / C) (p.Λ / (2 * p.μ)), lt_min (div_pos hε hC_pos) hhalfB_pos,
    fun {P} hsol hP0 hdist0 t ht ↦ ?_⟩
  have hdist_eps : ‖P 0 - dfe p‖ < ε / C := lt_of_lt_of_le hdist0 (min_le_left _ _)
  have hdist_B : ‖P 0 - dfe p‖ < p.Λ / (2 * p.μ) := lt_of_lt_of_le hdist0 (min_le_right _ _)
  have _hN0 : 0 < totalPop (P 0) := by
    have hS0 : |susceptible (P 0) - p.Λ / p.μ| ≤ ‖P 0 - dfe p‖ := by
      simpa [Real.norm_eq_abs, PiLp.sub_apply, dfe_def, mkState_apply, susceptible_def] using
        PiLp.norm_apply_le (P 0 - dfe p) 0
    have hS0_gt : p.Λ / (2 * p.μ) < susceptible (P 0) := by
      have hsub : p.Λ / p.μ - susceptible (P 0) < p.Λ / (2 * p.μ) :=
        (le_abs_self (p.Λ / p.μ - susceptible (P 0))).trans_lt
          (by simpa [abs_sub_comm] using hS0.trans_lt hdist_B)
      have hB_split : p.Λ / p.μ = 2 * (p.Λ / (2 * p.μ)) := by ring
      linarith
    rw [totalPop_def, susceptible_def, infected_def, hospitalized_def, icu_def, recovered_def]
    rw [susceptible_def] at hS0_gt
    have := hP0.1 1; have := hP0.1 2; have := hP0.1 3; have := hP0.1 4
    linarith
  have hinv := mem_feasibleRegion_of_isSIHURSolution hp hsol hP0
  obtain ⟨hS_b, hI_b, hH_b, hU_b, hR_b⟩ :=
    dfe_trajectory_bounds hp hR₀ hsol hP0 hwL.symm hcI.symm hcH.symm hcU.symm hcR.symm
      hcS.symm t ht
  have hdfei (i : Fin 5) (hi : i ≠ 0) : dfe p i = 0 := by
    fin_cases i <;> simp_all [dfe_def, mkState_apply]
  have hcoord_t (i : Fin 5) : |(P t - dfe p) i| ≤ M * ‖P 0 - dfe p‖ := by
    have hd_nn := norm_nonneg (P 0 - dfe p)
    fin_cases i
    · have h0 : |(P t - dfe p) 0| ≤ cS * ‖P 0 - dfe p‖ := by
        have hdfe0 : dfe p 0 = p.Λ / p.μ := by simp [dfe_def, mkState_apply]
        rw [PiLp.sub_apply, hdfe0]; exact hS_b
      exact h0.trans (mul_le_mul_of_nonneg_right (by rw [← hM]; linarith) hd_nn)
    · have h1 : |(P t - dfe p) 1| ≤ cI * ‖P 0 - dfe p‖ := by
        rw [PiLp.sub_apply, hdfei 1 (by decide), sub_zero, abs_of_nonneg ((hinv t ht).1 1)]
        exact hI_b
      exact h1.trans (mul_le_mul_of_nonneg_right (by rw [← hM]; linarith) hd_nn)
    · have h2 : |(P t - dfe p) 2| ≤ cH * ‖P 0 - dfe p‖ := by
        rw [PiLp.sub_apply, hdfei 2 (by decide), sub_zero, abs_of_nonneg ((hinv t ht).1 2)]
        exact hH_b
      exact h2.trans (mul_le_mul_of_nonneg_right (by rw [← hM]; linarith) hd_nn)
    · have h3 : |(P t - dfe p) 3| ≤ cU * ‖P 0 - dfe p‖ := by
        rw [PiLp.sub_apply, hdfei 3 (by decide), sub_zero, abs_of_nonneg ((hinv t ht).1 3)]
        exact hU_b
      exact h3.trans (mul_le_mul_of_nonneg_right (by rw [← hM]; linarith) hd_nn)
    · have h4 : |(P t - dfe p) 4| ≤ cR * ‖P 0 - dfe p‖ := by
        rw [PiLp.sub_apply, hdfei 4 (by decide), sub_zero, abs_of_nonneg ((hinv t ht).1 4)]
        exact hR_b
      exact h4.trans (mul_le_mul_of_nonneg_right (by rw [← hM]; linarith) hd_nn)
  rw [← sq_lt_sq₀ (norm_nonneg _) hε.le, EuclideanSpace.real_norm_sq_eq]
  have hsum_le : ∑ i : Fin 5, (P t - dfe p) i ^ 2 ≤ (5 * M * ‖P 0 - dfe p‖) ^ 2 := by
    have hterm (i : Fin 5) : (P t - dfe p) i ^ 2 ≤ (M * ‖P 0 - dfe p‖) ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq.mpr (by
        rw [abs_abs, abs_of_nonneg (mul_nonneg hM_nn (norm_nonneg _))]
        exact hcoord_t i)
    calc ∑ i : Fin 5, (P t - dfe p) i ^ 2
      _ ≤ ∑ _i : Fin 5, (M * ‖P 0 - dfe p‖) ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = 5 * (M * ‖P 0 - dfe p‖) ^ 2 := by simp
      _ ≤ 25 * (M * ‖P 0 - dfe p‖) ^ 2 := by nlinarith [sq_nonneg (M * ‖P 0 - dfe p‖)]
      _ = (5 * M * ‖P 0 - dfe p‖) ^ 2 := by ring
  have hlt_ε : 5 * M * ‖P 0 - dfe p‖ < ε := by
    rw [lt_div_iff₀ hC_pos] at hdist_eps
    have hMC : 5 * M ≤ C := by rw [← hC]; linarith
    calc 5 * M * ‖P 0 - dfe p‖
      _ ≤ C * ‖P 0 - dfe p‖ := mul_le_mul_of_nonneg_right hMC (norm_nonneg _)
      _ < ε := by rw [mul_comm]; exact hdist_eps
  calc ∑ i : Fin 5, (P t - dfe p) i ^ 2
    _ ≤ (5 * M * ‖P 0 - dfe p‖) ^ 2 := hsum_le
    _ < ε ^ 2 := sq_lt_sq.mpr (by
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM_nn) (norm_nonneg _)),
          abs_of_pos hε]
        exact hlt_ε)

/-- **Counterexample to the paper's published Lyapunov weight `Ψ₂` (`SIURDmodel.tex`, line 397)**:
with `Ψ₂_paper = β m τ / (k₁ k₂ k₃)`, at any state `P = (Λ/μ, 0, H, 0, 0) ∈ ℝ₊⁵` with `H > 0`
and `q > 0`, the directional derivative of the paper's Lyapunov functional equals
`β q H Λ / (k₁ (Λ + μ H)) > 0`, even when `R₀ < 1`. -/
theorem erratum_paperLyapunov_positive_drift {p : SIHURParams} (hp : p.IsBiological)
    (hq : 0 < p.q) {H : ℝ} (hH : 0 < H) :
    let psi1 : ℝ := 1 / p.k₁
    let psi2Paper : ℝ := p.β * p.m * p.τ / (p.k₁ * p.k₂ * p.k₃)
    let psi3 : ℝ := p.β * p.m / (p.k₁ * p.k₃)
    let P : SIHURState := mkState (p.Λ / p.μ) 0 H 0 0
    psi1 * infected (sihurField p P) + psi2Paper * hospitalized (sihurField p P) +
      psi3 * icu (sihurField p P) = (p.β * p.q * H * p.Λ) / (p.k₁ * (p.Λ + p.μ * H)) ∧
    0 < (p.β * p.q * H * p.Λ) / (p.k₁ * (p.Λ + p.μ * H)) := by
  intro psi1 psi2Paper psi3 P
  have hk₁ := hp.k₁_pos
  have hk₂ := hp.k₂_pos
  have hk₃ := hp.k₃_pos
  have hμ := hp.hμ
  have hΛ := hp.hΛ
  have hid : psi1 * infected (sihurField p P) + psi2Paper * hospitalized (sihurField p P) +
      psi3 * icu (sihurField p P) = (p.β * p.q * H * p.Λ) / (p.k₁ * (p.Λ + p.μ * H)) := by
    dsimp only [psi1, psi2Paper, psi3, P]
    simp only [infected_sihurField, hospitalized_sihurField, icu_sihurField,
      susceptible_mkState, infected_mkState, hospitalized_mkState, icu_mkState,
      forceOfInfection_def, totalPop_mkState]
    have hden : p.Λ + p.μ * H ≠ 0 := by positivity
    have hden2 : p.Λ / p.μ + 0 + H + 0 + 0 ≠ 0 := by
      have : 0 < p.Λ / p.μ + 0 + H + 0 + 0 := by positivity
      exact this.ne'
    field_simp [hk₁.ne', hk₂.ne', hk₃.ne', hμ.ne', hden, hden2]
    ring
  refine ⟨hid, ?_⟩
  have := hp.hβ
  positivity

/-- **Subcritical positive-drift counterexample to the paper's published Lyapunov weight `Ψ₂`
(`SIURDmodel.tex`, line 397)**: there exist biological parameters `p` (`sampleBiologicalParams`)
satisfying `basicReproNumber p < 1` and `0 < p.q`, and a nonnegative state
`P = (Λ/μ, 0, 1, 0, 0) ∈ ODE.nonnegOrthant (Fin 5)`, at which the directional derivative of the
paper's unadjusted Lyapunov functional is strictly positive. -/
theorem exists_subcritical_paperLyapunov_positive_drift :
    ∃ p : SIHURParams, p.IsBiological ∧ basicReproNumber p < 1 ∧ 0 < p.q ∧
      ∃ P ∈ ODE.nonnegOrthant (Fin 5),
        let psi1 : ℝ := 1 / p.k₁
        let psi2Paper : ℝ := p.β * p.m * p.τ / (p.k₁ * p.k₂ * p.k₃)
        let psi3 : ℝ := p.β * p.m / (p.k₁ * p.k₃)
        0 < psi1 * infected (sihurField p P) + psi2Paper * hospitalized (sihurField p P) +
          psi3 * icu (sihurField p P) := by
  let p : SIHURParams := SIHURParams.sampleBiologicalParams
  have hp : p.IsBiological := SIHURParams.sampleBiologicalParams_isBiological
  have hR₀ : basicReproNumber p < 1 := by
    dsimp only [p]
    rw [basicReproNumber_def, SIHURParams.k₁_def, SIHURParams.k₂_def, SIHURParams.k₃_def,
      SIHURParams.sampleBiologicalParams_def]
    norm_num
  have hq : 0 < p.q := by
    dsimp only [p]
    rw [SIHURParams.sampleBiologicalParams_def]
    norm_num
  let P : SIHURState := mkState (p.Λ / p.μ) 0 1 0 0
  have hP_nn : P ∈ ODE.nonnegOrthant (Fin 5) := fun i ↦ by
    fin_cases i
    · exact div_nonneg hp.hΛ.le hp.hμ.le
    · exact le_rfl
    · exact zero_le_one
    · exact le_rfl
    · exact le_rfl
  obtain ⟨hid, hpos⟩ := erratum_paperLyapunov_positive_drift hp hq zero_lt_one
  refine ⟨p, hp, hR₀, hq, P, hP_nn, ?_⟩
  dsimp only
  rw [hid]
  exact hpos

/-- **Subcritical positive-drift counterexample inside the feasible region `Υ`**: for
`p = sampleBiologicalParams` (`R₀ < 1`) and `P = (3Λ/(4μ), 0, Λ/(4μ), 0, 0) ∈ feasibleRegion p`,
the directional derivative of the paper's unadjusted Lyapunov functional is strictly positive. -/
theorem exists_subcritical_paperLyapunov_positive_drift_mem_feasibleRegion :
    ∃ p : SIHURParams, p.IsBiological ∧ basicReproNumber p < 1 ∧
      ∃ P ∈ feasibleRegion p,
        let psi1 : ℝ := 1 / p.k₁
        let psi2Paper : ℝ := p.β * p.m * p.τ / (p.k₁ * p.k₂ * p.k₃)
        let psi3 : ℝ := p.β * p.m / (p.k₁ * p.k₃)
        0 < psi1 * infected (sihurField p P) + psi2Paper * hospitalized (sihurField p P) +
          psi3 * icu (sihurField p P) := by
  let p : SIHURParams := SIHURParams.sampleBiologicalParams
  have hp : p.IsBiological := SIHURParams.sampleBiologicalParams_isBiological
  have hR₀ : basicReproNumber p < 1 := by
    dsimp only [p]
    rw [basicReproNumber_def, SIHURParams.k₁_def, SIHURParams.k₂_def, SIHURParams.k₃_def,
      SIHURParams.sampleBiologicalParams_def]
    norm_num
  let P : SIHURState := mkState (3 * (p.Λ / p.μ) / 4) 0 (p.Λ / (4 * p.μ)) 0 0
  have hP_nn : P ∈ ODE.nonnegOrthant (Fin 5) := fun i ↦ by
    have hΛ := hp.hΛ.le
    have hμ := hp.hμ.le
    fin_cases i
    · change 0 ≤ 3 * (p.Λ / p.μ) / 4; positivity
    · exact le_rfl
    · change 0 ≤ p.Λ / (4 * p.μ); positivity
    · exact le_rfl
    · exact le_rfl
  have hP_tot : totalPop P ≤ p.Λ / p.μ := by
    dsimp only [P]
    rw [totalPop_mkState]
    have hring : 3 * (p.Λ / p.μ) / 4 + 0 + p.Λ / (4 * p.μ) + 0 + 0 = p.Λ / p.μ := by ring
    exact hring.le
  have hP_mem : P ∈ feasibleRegion p := ⟨hP_nn, hP_tot⟩
  refine ⟨p, hp, hR₀, P, hP_mem, ?_⟩
  dsimp only [p, P]
  simp only [infected_sihurField, hospitalized_sihurField, icu_sihurField,
    susceptible_mkState, infected_mkState, hospitalized_mkState, icu_mkState]
  rw [forceOfInfection_def, totalPop_mkState, SIHURParams.k₁_def, SIHURParams.k₂_def,
    SIHURParams.k₃_def, SIHURParams.sampleBiologicalParams_def]
  norm_num

end GlobalAttractivityAndStability

end Papers.arxiv_2208_07717
