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
public import PaperLib.Analysis.FractionalCalculus.CaputoInstability
public import PaperLib.Analysis.ODE.IndirectLyapunov

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Filter.AtTopBot.Ring

/-!
# Local and Global Nonlinear Instability of the Disease-Free Equilibrium when `R₀ > 1`

Formalizes the supercritical instability halves of Subsection 5.1.1 (`\label{sec109}`, Theorem 1)
and Subsection 5.1.2 (`\label{sec110}`, Theorem 2) of Saleh and Abed-Elhameed, *A new fractional
model in Caputo sense for studying the dynamics of COVID-19 spread in France*
(`arXiv:2208.07717v1`):

- **Local nonlinear indirect Lyapunov instability (`0 < α < 1` and `α = 1`, Theorem 1)**:
  combines $C^2$ smoothness of `sihurField p` at `dfe p` (`contDiffAt_sihurField_dfe`), the
  Fréchet derivative `hasFDerivAt_sihurField_dfe`, and the positive real eigenvalue $r > 0$ of
  $J_{D_0}$ (`exists_pos_eigenvalue_jacobianDFE_of_basicReproNumber_gt_one`) to prove both
  Caputo fractional instability (`not_isCaputoLyapunovStable_dfe_of_basicReproNumber_gt_one`,
  `not_isCaputoLocallyAsymptoticallyStable_dfe_of_basicReproNumber_gt_one`) and integer-order
  indirect Lyapunov instability
  (`not_isLyapunovStable_euclidean_dfe_of_basicReproNumber_gt_one`,
  `not_isLocallyAsymptoticallyStable_euclidean_dfe_of_basicReproNumber_gt_one`).
- **Left-eigenvector instability functional (`unstableWeight₂`, `unstableWeight₃`,
  `unstableLyapunovFunc`)**: using the strictly positive real eigenvalue $r > 0$ of $J_{D_0}$
  supplied by `exists_pos_eigenvalue_jacobianDFE_of_basicReproNumber_gt_one`, defines nonnegative
  weights $w_1 = 1$, $w_3 = \beta m / (k_3 + r)$, and $w_2 = (\beta q + \tau w_3) / (k_2 + r)$
  satisfying $w^T J_{\mathrm{inf}} = r w^T$, so that $W(P) = I + w_2 H + w_3 U$ obeys
  $\nabla W \cdot \mathrm{sihurField}(P) \ge \frac{r}{2} W(P)$ in an explicit neighborhood of $D_0$
  inside $\Upsilon$.
- **Nonlinear Lyapunov instability in $\Upsilon$ (`unstable_dfe_of_basicReproNumber_gt_one`)**:
  exhibits a uniform escape radius $\eta > 0$ such that arbitrarily close to $D_0$ inside $\Upsilon$
  there exist initial states $P_0 = (\Lambda / \mu - \varepsilon_0, \varepsilon_0, 0, 0, 0) \in
  \Upsilon$ whose trajectories grow exponentially in $W(P(t))$ until exiting the
  $\eta$-neighborhood of $D_0$.
- **Direct negation of Lyapunov stability in $\Upsilon$
  (`not_lyapunovStable_dfe_of_basicReproNumber_gt_one`)**: combines
  `unstable_dfe_of_basicReproNumber_gt_one` with global trajectory existence in $\Upsilon$
  (`exists_isSIHURSolution_mem_feasibleRegion`).

## Main declarations

- `not_isCaputoLyapunovStable_dfe_of_basicReproNumber_gt_one`,
  `not_isCaputoLocallyAsymptoticallyStable_dfe_of_basicReproNumber_gt_one`,
  `not_isLyapunovStable_euclidean_dfe_of_basicReproNumber_gt_one`,
  `not_isLocallyAsymptoticallyStable_euclidean_dfe_of_basicReproNumber_gt_one`:
  nonlinear Caputo fractional (`0 < α < 1`) and integer-order (`α = 1`) local instability of $D_0$
  when $R_0 > 1$ (Theorem 1).
- `Papers.«arxiv-2208.07717».unstable_dfe_of_basicReproNumber_gt_one`: nonlinear Lyapunov
  instability of $D_0$ in $\Upsilon$ when $R_0 > 1$ (Theorem 2).
- `Papers.«arxiv-2208.07717».not_lyapunovStable_dfe_of_basicReproNumber_gt_one`: direct negation of
  Lyapunov stability of $D_0$ in $\Upsilon$ when $R_0 > 1$.

## Source correspondence

- `SIURDmodel.tex` (`arXiv:2208.07717v1`):
  - Subsection `\label{sec109}`, Theorem 1:
    `not_isCaputoLyapunovStable_dfe_of_basicReproNumber_gt_one`,
    `not_isCaputoLocallyAsymptoticallyStable_dfe_of_basicReproNumber_gt_one`,
    `not_isLyapunovStable_euclidean_dfe_of_basicReproNumber_gt_one`,
    `not_isLocallyAsymptoticallyStable_euclidean_dfe_of_basicReproNumber_gt_one`.
  - Subsection `\label{sec110}`, Theorem 2:
    `unstable_dfe_of_basicReproNumber_gt_one`,
    `not_lyapunovStable_dfe_of_basicReproNumber_gt_one`.
-/

public section

namespace Papers.arxiv_2208_07717

open Filter Polynomial Set
open scoped Topology

/-! ### 1. Positive Eigenvalue Left-Eigenvector Functional -/

section InstabilityFunctional

private lemma charCoeffC₁_eq (p : SIHURParams) :
    charCoeffC₁ p = p.k₁ + p.k₂ + p.k₃ - p.k₁ * reproR₁ p := rfl

private lemma charCoeffC₂_eq (p : SIHURParams) :
    charCoeffC₂ p =
      p.k₂ * p.k₃ + p.k₁ * p.k₂ * (1 - reproR₂ p) + p.k₁ * p.k₃ * (1 - reproR₄ p) -
        p.k₁ * (p.k₂ + p.k₃) * reproR₁ p := rfl

private lemma charCoeffC₃_eq (p : SIHURParams) :
    charCoeffC₃ p = p.k₁ * p.k₂ * p.k₃ * (1 - basicReproNumber p) := rfl

private lemma infectedCharPoly_eq (p : SIHURParams) :
    infectedCharPoly p =
      X ^ 3 + C (charCoeffC₁ p) * X ^ 2 + C (charCoeffC₂ p) * X + C (charCoeffC₃ p) := rfl

private lemma exists_pos_cubic_root_of_basicReproNumber_gt_one {p : SIHURParams}
    (hp : p.IsBiological) (hR₀ : 1 < basicReproNumber p) :
    ∃ r : ℝ, 0 < r ∧ r ^ 3 + charCoeffC₁ p * r ^ 2 + charCoeffC₂ p * r + charCoeffC₃ p = 0 := by
  obtain ⟨r, hr_pos, hroot⟩ := exists_pos_eigenvalue_jacobianDFE_of_basicReproNumber_gt_one hp hR₀
  simp only [charpoly_jacobianDFE hp.k₁_pos.ne' hp.k₂_pos.ne' hp.k₃_pos.ne',
    infectedCharPoly_eq, map_mul, map_pow, map_add, aeval_X, aeval_C] at hroot
  have hcast :
      (((r + p.μ) ^ 2 *
        (r ^ 3 + charCoeffC₁ p * r ^ 2 + charCoeffC₂ p * r + charCoeffC₃ p) : ℝ) : ℂ) = 0 := by
    push_cast; exact hroot
  have hreal := Complex.ofReal_eq_zero.mp hcast
  exact ⟨r, hr_pos, (mul_eq_zero.mp hreal).resolve_left (sq_pos_of_pos (add_pos hr_pos hp.hμ)).ne'⟩

private noncomputable def unstableWeight₃ (p : SIHURParams) (r : ℝ) : ℝ :=
  p.β * p.m / (p.k₃ + r)

private noncomputable def unstableWeight₂ (p : SIHURParams) (r : ℝ) : ℝ :=
  (p.β * p.q + p.τ * unstableWeight₃ p r) / (p.k₂ + r)

private noncomputable def unstableLyapunovFunc (p : SIHURParams) (r : ℝ) (P : SIHURState) : ℝ :=
  infected P + unstableWeight₂ p r * hospitalized P + unstableWeight₃ p r * icu P

private lemma unstableWeight₃_nonneg {p : SIHURParams} (hp : p.IsBiological) {r : ℝ} (hr : 0 < r) :
    0 ≤ unstableWeight₃ p r := by
  unfold unstableWeight₃
  have := hp.hβ.le; have := hp.hm; have := hp.k₃_pos; positivity

private lemma unstableWeight₂_nonneg {p : SIHURParams} (hp : p.IsBiological) {r : ℝ} (hr : 0 < r) :
    0 ≤ unstableWeight₂ p r := by
  unfold unstableWeight₂
  have := hp.hβ.le; have := hp.hq; have := hp.hτ; have := hp.k₂_pos
  have := unstableWeight₃_nonneg hp hr; positivity

private lemma unstableLyapunovFunc_le_bound {p : SIHURParams} (hp : p.IsBiological) {r : ℝ}
    (hr : 0 < r) {P : SIHURState} (hP : P ∈ feasibleRegion p) :
    unstableLyapunovFunc p r P ≤
      (1 + unstableWeight₂ p r + unstableWeight₃ p r) * (p.Λ / p.μ) := by
  have hcoord (i : Fin 5) : P i ≤ p.Λ / p.μ := by
    have hle : P i ≤ totalPop P := by
      rw [totalPop_eq_sum]
      exact Finset.single_le_sum (fun j _ ↦ hP.1 j) (Finset.mem_univ i)
    exact hle.trans hP.2
  unfold unstableLyapunovFunc
  rw [infected_def, hospitalized_def, icu_def]
  have h1 := hcoord 1
  have h2 := mul_le_mul_of_nonneg_left (hcoord 2) (unstableWeight₂_nonneg hp hr)
  have h3 := mul_le_mul_of_nonneg_left (hcoord 3) (unstableWeight₃_nonneg hp hr)
  linarith

private lemma unstable_left_eigenvector_identities {p : SIHURParams} (hp : p.IsBiological)
    {r : ℝ} (hr : 0 < r)
    (hcubic : r ^ 3 + charCoeffC₁ p * r ^ 2 + charCoeffC₂ p * r + charCoeffC₃ p = 0) :
    ((p.β - p.k₁) + unstableWeight₂ p r * p.γ₁ + unstableWeight₃ p r * p.γ₂ = r) ∧
    ((p.β * p.q) - unstableWeight₂ p r * p.k₂ + unstableWeight₃ p r * p.τ =
      r * unstableWeight₂ p r) ∧
    ((p.β * p.m) - unstableWeight₃ p r * p.k₃ = r * unstableWeight₃ p r) := by
  have hk₁ := hp.k₁_pos; have hk₂ := hp.k₂_pos; have hk₃ := hp.k₃_pos
  have hk₂r : 0 < p.k₂ + r := add_pos hk₂ hr
  have hk₃r : 0 < p.k₃ + r := add_pos hk₃ hr
  refine ⟨?_, ?_, ?_⟩
  · have hnum :
        ((p.β - p.k₁) + unstableWeight₂ p r * p.γ₁ + unstableWeight₃ p r * p.γ₂ - r) *
          ((p.k₂ + r) * (p.k₃ + r)) =
        -(r ^ 3 + charCoeffC₁ p * r ^ 2 + charCoeffC₂ p * r + charCoeffC₃ p) := by
      unfold unstableWeight₂ unstableWeight₃
      rw [charCoeffC₁_eq, charCoeffC₂_eq, charCoeffC₃_eq, basicReproNumber_def, reproR₁_def,
        reproR₂_def, reproR₄_def]
      field_simp [hk₁.ne', hk₂.ne', hk₃.ne', hk₂r.ne', hk₃r.ne']; ring
    rw [hcubic, neg_zero, mul_eq_zero] at hnum
    exact sub_eq_zero.mp (hnum.resolve_right (mul_pos hk₂r hk₃r).ne')
  · unfold unstableWeight₂ unstableWeight₃; field_simp [hk₂r.ne', hk₃r.ne']; ring
  · unfold unstableWeight₃; field_simp [hk₃r.ne']; ring

private lemma unstableLyapunovFunc_sihurField_eq {p : SIHURParams} (hp : p.IsBiological)
    {r : ℝ} (hr : 0 < r)
    (hcubic : r ^ 3 + charCoeffC₁ p * r ^ 2 + charCoeffC₂ p * r + charCoeffC₃ p = 0)
    {P : SIHURState} (hN : totalPop P ≠ 0) :
    unstableLyapunovFunc p r (sihurField p P) =
      r * unstableLyapunovFunc p r P -
        p.β * (1 - susceptible P / totalPop P) *
          (infected P + p.q * hospitalized P + p.m * icu P) := by
  obtain ⟨hid1, hid2, hid3⟩ := unstable_left_eigenvector_identities hp hr hcubic
  unfold unstableLyapunovFunc
  simp only [infected_sihurField, hospitalized_sihurField, icu_sihurField, forceOfInfection_def]
  have hφS :
      p.β * (infected P + p.q * hospitalized P + p.m * icu P) / totalPop P * susceptible P =
        p.β * (infected P + p.q * hospitalized P + p.m * icu P) -
          p.β * (1 - susceptible P / totalPop P) *
            (infected P + p.q * hospitalized P + p.m * icu P) := by
    field_simp [hN]; ring
  rw [hφS]
  calc (p.β * (infected P + p.q * hospitalized P + p.m * icu P) -
          p.β * (1 - susceptible P / totalPop P) *
            (infected P + p.q * hospitalized P + p.m * icu P) - p.k₁ * infected P) +
        unstableWeight₂ p r * (p.γ₁ * infected P - p.k₂ * hospitalized P) +
        unstableWeight₃ p r * (p.γ₂ * infected P + p.τ * hospitalized P - p.k₃ * icu P)
    _ = ((p.β - p.k₁) + unstableWeight₂ p r * p.γ₁ + unstableWeight₃ p r * p.γ₂) * infected P +
          ((p.β * p.q) - unstableWeight₂ p r * p.k₂ + unstableWeight₃ p r * p.τ) *
            hospitalized P +
          ((p.β * p.m) - unstableWeight₃ p r * p.k₃) * icu P -
          p.β * (1 - susceptible P / totalPop P) *
            (infected P + p.q * hospitalized P + p.m * icu P) := by ring
    _ = (r * infected P) + (r * unstableWeight₂ p r * hospitalized P) +
          (r * unstableWeight₃ p r * icu P) -
          p.β * (1 - susceptible P / totalPop P) *
            (infected P + p.q * hospitalized P + p.m * icu P) := by rw [hid1, hid2, hid3]
    _ = r * (infected P + unstableWeight₂ p r * hospitalized P + unstableWeight₃ p r * icu P) -
          p.β * (1 - susceptible P / totalPop P) *
            (infected P + p.q * hospitalized P + p.m * icu P) := by ring

private lemma infection_sum_le_unstableLyapunovFunc {p : SIHURParams} (hp : p.IsBiological)
    {r : ℝ} (hr : 0 < r) {P : SIHURState} (hP : P ∈ ODE.nonnegOrthant (Fin 5)) :
    p.β * (infected P + p.q * hospitalized P + p.m * icu P) ≤
      (p.β + (p.k₂ + r) + (p.k₃ + r)) * unstableLyapunovFunc p r P := by
  let K : ℝ := p.β + (p.k₂ + r) + (p.k₃ + r)
  have hk₂r : 0 < p.k₂ + r := add_pos hp.k₂_pos hr
  have hk₃r : 0 < p.k₃ + r := add_pos hp.k₃_pos hr
  have h1 : p.β * infected P ≤ K * infected P := by
    rw [infected_def]; exact mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (hP 1)
  have h2 : p.β * (p.q * hospitalized P) ≤ K * (unstableWeight₂ p r * hospitalized P) := by
    rw [hospitalized_def]
    have hw₂ : p.β * p.q ≤ (p.k₂ + r) * unstableWeight₂ p r := by
      unfold unstableWeight₂; rw [mul_div_cancel₀ _ hk₂r.ne']
      linarith [mul_nonneg hp.hτ (unstableWeight₃_nonneg hp hr)]
    calc p.β * (p.q * P 2) = (p.β * p.q) * P 2 := by ring
      _ ≤ ((p.k₂ + r) * unstableWeight₂ p r) * P 2 := mul_le_mul_of_nonneg_right hw₂ (hP 2)
      _ ≤ K * (unstableWeight₂ p r * P 2) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith [hp.hβ])
            (mul_nonneg (unstableWeight₂_nonneg hp hr) (hP 2))
  have h3 : p.β * (p.m * icu P) ≤ K * (unstableWeight₃ p r * icu P) := by
    rw [icu_def]
    have hw₃ : p.β * p.m = (p.k₃ + r) * unstableWeight₃ p r := by
      unfold unstableWeight₃; rw [mul_div_cancel₀ _ hk₃r.ne']
    calc p.β * (p.m * P 3) = ((p.k₃ + r) * unstableWeight₃ p r) * P 3 := by rw [← mul_assoc, hw₃]
      _ ≤ K * (unstableWeight₃ p r * P 3) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith [hp.hβ])
            (mul_nonneg (unstableWeight₃_nonneg hp hr) (hP 3))
  unfold unstableLyapunovFunc; linarith

private lemma unstableLyapunovFunc_sihurField_ge_half {p : SIHURParams} (hp : p.IsBiological)
    {r : ℝ} (hr : 0 < r)
    (hcubic : r ^ 3 + charCoeffC₁ p * r ^ 2 + charCoeffC₂ p * r + charCoeffC₃ p = 0)
    {P : SIHURState} (hP : P ∈ feasibleRegion p)
    (hdist :
      ‖P - dfe p‖ <
        min ((p.Λ / p.μ) / 2)
          ((r / (2 * (p.β + (p.k₂ + r) + (p.k₃ + r)))) * ((p.Λ / p.μ) / 2) / 5)) :
    (r / 2) * unstableLyapunovFunc p r P ≤ unstableLyapunovFunc p r (sihurField p P) := by
  let B : ℝ := p.Λ / p.μ
  let K : ℝ := p.β + (p.k₂ + r) + (p.k₃ + r)
  let η : ℝ := min (B / 2) ((r / (2 * K)) * (B / 2) / 5)
  have hB_pos : 0 < B := div_pos hp.hΛ hp.hμ
  have hK_pos : 0 < K := by dsimp only [K]; linarith [hp.hβ, hp.k₂_pos, hp.k₃_pos]
  have hcoord (i : Fin 5) : |P.ofLp i - (dfe p).ofLp i| < η :=
    lt_of_le_of_lt (by simpa [Real.norm_eq_abs, PiLp.sub_apply] using
      PiLp.norm_apply_le (P - dfe p) i) hdist
  have hS_gt : B / 2 < susceptible P := by
    have h0 := hcoord 0
    have hdfe0 : (dfe p).ofLp 0 = B := by simp [dfe_def, mkState_apply, B]
    rw [hdfe0, abs_sub_comm] at h0
    have hsub : B - P.ofLp 0 < B / 2 := (le_abs_self _).trans_lt (h0.trans_le (min_le_left _ _))
    change B / 2 < P.ofLp 0; linarith
  have hN_ge : B / 2 ≤ totalPop P := by
    rw [totalPop_def, susceptible_def, infected_def, hospitalized_def, icu_def, recovered_def]
    rw [susceptible_def] at hS_gt
    change B / 2 < P.ofLp 0 at hS_gt
    have := hP.1 1; have := hP.1 2; have := hP.1 3; have := hP.1 4
    change B / 2 ≤ P.ofLp 0 + P.ofLp 1 + P.ofLp 2 + P.ofLp 3 + P.ofLp 4; linarith
  have hN_pos : 0 < totalPop P := lt_of_lt_of_le (half_pos hB_pos) hN_ge
  have hinf_coord {i : Fin 5} (hi : i ≠ 0) : P.ofLp i < η := by
    have hi_eq : (dfe p).ofLp i = 0 := by
      fin_cases i
      · exact absurd rfl hi
      all_goals simp [dfe_def, mkState_apply]
    have h := hcoord i; rwa [hi_eq, sub_zero, abs_of_nonneg (hP.1 i)] at h
  have hrem_le : infected P + hospitalized P + icu P + recovered P ≤ (r / (2 * K)) * (B / 2) := by
    rw [infected_def, hospitalized_def, icu_def, recovered_def]
    have h1 := hinf_coord (by decide : (1 : Fin 5) ≠ 0)
    have h2 := hinf_coord (by decide : (2 : Fin 5) ≠ 0)
    have h3 := hinf_coord (by decide : (3 : Fin 5) ≠ 0)
    have h4 := hinf_coord (by decide : (4 : Fin 5) ≠ 0)
    have hη_le : η ≤ (r / (2 * K)) * (B / 2) / 5 := min_le_right _ _
    have hX_pos : 0 < (r / (2 * K)) * (B / 2) := by positivity
    change P.ofLp 1 + P.ofLp 2 + P.ofLp 3 + P.ofLp 4 ≤ (r / (2 * K)) * (B / 2)
    linarith
  have hfrac_le : 1 - susceptible P / totalPop P ≤ r / (2 * K) := by
    have hN_ne : totalPop P ≠ 0 := hN_pos.ne'
    have hdiff :
        1 - susceptible P / totalPop P =
          (infected P + hospitalized P + icu P + recovered P) / totalPop P := by
      rw [totalPop_def] at hN_ne ⊢
      field_simp [hN_ne]; ring
    rw [hdiff, div_le_iff₀ hN_pos]
    exact hrem_le.trans (mul_le_mul_of_nonneg_left hN_ge (by positivity))
  have hinf_sum_nn : 0 ≤ p.β * (infected P + p.q * hospitalized P + p.m * icu P) := by
    rw [infected_def, hospitalized_def, icu_def]
    have := hp.hβ.le; have := hp.hq; have := hp.hm
    have := hP.1 1; have := hP.1 2; have := hP.1 3; positivity
  have hrem_term :
      p.β * (1 - susceptible P / totalPop P) *
        (infected P + p.q * hospitalized P + p.m * icu P) ≤
        (r / 2) * unstableLyapunovFunc p r P := by
    have hcomm :
        p.β * (1 - susceptible P / totalPop P) *
          (infected P + p.q * hospitalized P + p.m * icu P) =
          (1 - susceptible P / totalPop P) *
            (p.β * (infected P + p.q * hospitalized P + p.m * icu P)) := by ring
    rw [hcomm]
    calc (1 - susceptible P / totalPop P) *
            (p.β * (infected P + p.q * hospitalized P + p.m * icu P))
      _ ≤ (r / (2 * K)) * (K * unstableLyapunovFunc p r P) :=
          mul_le_mul hfrac_le (infection_sum_le_unstableLyapunovFunc hp hr hP.1)
            hinf_sum_nn (by positivity)
      _ = (r / 2) * unstableLyapunovFunc p r P := by field_simp [hK_pos.ne']
  rw [unstableLyapunovFunc_sihurField_eq hp hr hcubic hN_pos.ne']; linarith

end InstabilityFunctional

/-! ### 2. Nonlinear Lyapunov Instability of `D₀` in `Υ` (`R₀ > 1`) -/

section NonlinearInstability

private lemma unstableLyapunovFunc_exp_lower_bound {p : SIHURParams} (hp : p.IsBiological)
    {r : ℝ} (hr : 0 < r)
    (hcubic : r ^ 3 + charCoeffC₁ p * r ^ 2 + charCoeffC₂ p * r + charCoeffC₃ p = 0)
    {P : ℝ → SIHURState} (hsol : IsSIHURSolution p P)
    (hinv : ∀ t ≥ (0 : ℝ), P t ∈ feasibleRegion p)
    (hstay : ∀ t ≥ (0 : ℝ),
      ‖P t - dfe p‖ <
        min ((p.Λ / p.μ) / 2)
          ((r / (2 * (p.β + (p.k₂ + r) + (p.k₃ + r)))) * ((p.Λ / p.μ) / 2) / 5)) :
    ∀ t ≥ (0 : ℝ),
      unstableLyapunovFunc p r (P 0) * Real.exp ((r / 2) * t) ≤
        unstableLyapunovFunc p r (P t) := by
  have hP_cont : ContinuousOn P (Ici 0) := fun t ht ↦ (hsol t ht).continuousAt.continuousWithinAt
  have hW_cont : ContinuousOn (fun t ↦ unstableLyapunovFunc p r (P t)) (Ici 0) := by
    unfold unstableLyapunovFunc
    exact (((EuclideanSpace.proj (1 : Fin 5)).continuous.comp_continuousOn hP_cont).add
      (((EuclideanSpace.proj (2 : Fin 5)).continuous.comp_continuousOn hP_cont).const_mul _)).add
      (((EuclideanSpace.proj (3 : Fin 5)).continuous.comp_continuousOn hP_cont).const_mul _)
  have hW_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt (fun s ↦ unstableLyapunovFunc p r (P s))
        (unstableLyapunovFunc p r (sihurField p (P t))) t := by
    intro t ht
    have hcoord (i : Fin 5) : HasDerivAt (fun s ↦ P s i) (sihurField p (P t) i) t := by
      change HasDerivAt (EuclideanSpace.proj i ∘ P)
        (EuclideanSpace.proj i (sihurField p (P t))) t
      exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t (hsol t ht)
    exact ((hcoord 1).add ((hcoord 2).const_mul _)).add ((hcoord 3).const_mul _)
  intro t ht
  let z : ℝ → ℝ := fun s ↦ unstableLyapunovFunc p r (P s) * Real.exp (-(r / 2) * s)
  have hz_mono : MonotoneOn z (Icc 0 t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
      ((hW_cont.mono Icc_subset_Ici_self).mul (by fun_prop))
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        have hrs : HasDerivAt (fun u ↦ -(r / 2) * u) (-(r / 2)) s := by
          simpa using (hasDerivAt_id' s).const_mul (-(r / 2))
        exact ((hW_deriv s hs.1.le).mul
          ((Real.hasDerivAt_exp (-(r / 2) * s)).comp s hrs)).hasDerivWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        have hge := unstableLyapunovFunc_sihurField_ge_half hp hr hcubic
          (hinv s hs.1.le) (hstay s hs.1.le)
        have hfac :
            unstableLyapunovFunc p r (sihurField p (P s)) * Real.exp (-(r / 2) * s) +
              unstableLyapunovFunc p r (P s) * (Real.exp (-(r / 2) * s) * -(r / 2)) =
              (unstableLyapunovFunc p r (sihurField p (P s)) -
                (r / 2) * unstableLyapunovFunc p r (P s)) * Real.exp (-(r / 2) * s) := by ring
        dsimp only [Function.comp_apply]
        rw [hfac]; exact mul_nonneg (sub_nonneg.mpr hge) (Real.exp_pos _).le)
  have hle := hz_mono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hz0 : z 0 = unstableLyapunovFunc p r (P 0) := by simp [z]
  have hmul := mul_le_mul_of_nonneg_right (hz0 ▸ hle) (Real.exp_pos ((r / 2) * t)).le
  have hR : z t * Real.exp ((r / 2) * t) = unstableLyapunovFunc p r (P t) := by
    dsimp only [z]; rw [mul_assoc, ← Real.exp_add]
    have hzero : -(r / 2) * t + (r / 2) * t = 0 := by ring
    rw [hzero, Real.exp_zero, mul_one]
  linarith

/-- **Nonlinear Lyapunov instability of the disease-free equilibrium `D₀` in `Υ` when `R₀ > 1`**
(Theorem 2, `arXiv:2208.07717v1`, Subsection `\ref{sec110}`): there exists an escape radius
`η > 0` such that for every `δ > 0`, there is an initial state `P₀ ∈ feasibleRegion p` with
`‖P₀ - dfe p‖ < δ` from which every integer-order SIHUR trajectory `P` exits the
`η`-neighborhood of `dfe p` at some finite time `t ≥ 0`. -/
theorem unstable_dfe_of_basicReproNumber_gt_one {p : SIHURParams} (hp : p.IsBiological)
    (hR₀ : 1 < basicReproNumber p) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ →
      ∃ P₀ ∈ feasibleRegion p, ‖P₀ - dfe p‖ < δ ∧
        ∀ {P : ℝ → SIHURState}, IsSIHURSolution p P → P 0 = P₀ →
          ∃ t ≥ (0 : ℝ), η ≤ ‖P t - dfe p‖ := by
  obtain ⟨r, hr_pos, hcubic⟩ := exists_pos_cubic_root_of_basicReproNumber_gt_one hp hR₀
  let B : ℝ := p.Λ / p.μ
  let K : ℝ := p.β + (p.k₂ + r) + (p.k₃ + r)
  let η : ℝ := min (B / 2) ((r / (2 * K)) * (B / 2) / 5)
  have hB_pos : 0 < B := div_pos hp.hΛ hp.hμ
  have hK_pos : 0 < K := by dsimp only [K]; linarith [hp.hβ, hp.k₂_pos, hp.k₃_pos]
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  refine ⟨η, hη_pos, fun δ hδ ↦ ?_⟩
  let ε₀ : ℝ := min (δ / 2) (B / 2)
  have hε₀_pos : 0 < ε₀ := lt_min (half_pos hδ) (half_pos hB_pos)
  let P₀ : SIHURState := mkState (B - ε₀) ε₀ 0 0 0
  have hP₀_mem : P₀ ∈ feasibleRegion p := by
    have hε₀_le : ε₀ ≤ B / 2 := min_le_right _ _
    refine ⟨fun i ↦ ?_, by simp [P₀, B]⟩
    fin_cases i <;> simp [P₀] <;> linarith
  have hP₀_dist : ‖P₀ - dfe p‖ < δ := by
    rw [← sq_lt_sq₀ (norm_nonneg _) hδ.le, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_five]
    have h0 : (P₀ - dfe p) 0 = -ε₀ := by simp [P₀, dfe_def, mkState_apply, B]
    have h1 : (P₀ - dfe p) 1 = ε₀ := by simp [P₀, dfe_def, mkState_apply]
    have h2 : (P₀ - dfe p) 2 = 0 := by simp [P₀, dfe_def, mkState_apply]
    have h3 : (P₀ - dfe p) 3 = 0 := by simp [P₀, dfe_def, mkState_apply]
    have h4 : (P₀ - dfe p) 4 = 0 := by simp [P₀, dfe_def, mkState_apply]
    rw [h0, h1, h2, h3, h4]
    have hsq : (2 * ε₀) ^ 2 ≤ δ ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_pos (mul_pos two_pos hε₀_pos),
        abs_of_pos hδ]; linarith [min_le_left (δ / 2) (B / 2)])
    nlinarith [sq_pos_of_pos hε₀_pos]
  refine ⟨P₀, hP₀_mem, hP₀_dist, fun {P} hsol hP0 ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  have hinv : ∀ t ≥ (0 : ℝ), P t ∈ feasibleRegion p :=
    mem_feasibleRegion_of_isSIHURSolution hp hsol (hP0.symm ▸ hP₀_mem)
  have hlb := unstableLyapunovFunc_exp_lower_bound hp hr_pos hcubic hsol hinv hnot
  have hW0 : unstableLyapunovFunc p r (P 0) = ε₀ := by rw [hP0]; simp [unstableLyapunovFunc, P₀]
  let M : ℝ := (1 + unstableWeight₂ p r + unstableWeight₃ p r) * B
  have htend : Tendsto (fun t : ℝ ↦ ε₀ * Real.exp ((r / 2) * t)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop (half_pos hr_pos))).const_mul_atTop hε₀_pos
  obtain ⟨t, ht0, hgt⟩ :=
    ((eventually_ge_atTop (0 : ℝ)).and (htend.eventually (eventually_gt_atTop M))).exists
  have hub_t : unstableLyapunovFunc p r (P t) ≤ M :=
    unstableLyapunovFunc_le_bound hp hr_pos (hinv t ht0)
  have hlb_t : ε₀ * Real.exp ((r / 2) * t) ≤ unstableLyapunovFunc p r (P t) := by
    simpa [hW0] using hlb t ht0
  linarith

/-- **Direct negation of Lyapunov stability of `D₀` in `Υ` when `R₀ > 1`**: combines
`unstable_dfe_of_basicReproNumber_gt_one` with `exists_isSIHURSolution_mem_feasibleRegion`. -/
theorem not_lyapunovStable_dfe_of_basicReproNumber_gt_one {p : SIHURParams} (hp : p.IsBiological)
    (hR₀ : 1 < basicReproNumber p) :
    ¬ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ {P : ℝ → SIHURState}, IsSIHURSolution p P →
      P 0 ∈ feasibleRegion p → ‖P 0 - dfe p‖ < δ → ∀ t ≥ (0 : ℝ), ‖P t - dfe p‖ < ε := by
  intro hstab
  obtain ⟨η, hη, hinstab⟩ := unstable_dfe_of_basicReproNumber_gt_one hp hR₀
  obtain ⟨δ, hδ, hbound⟩ := hstab η hη
  obtain ⟨P₀, hP₀_mem, hP₀_dist, hescape⟩ := hinstab δ hδ
  obtain ⟨P, hP0, hsol, _⟩ := exists_isSIHURSolution_mem_feasibleRegion hp hP₀_mem
  obtain ⟨t, ht, hge⟩ := hescape hsol hP0
  have hlt := hbound hsol (hP0.symm ▸ hP₀_mem) (hP0.symm ▸ hP₀_dist) t ht
  linarith

end NonlinearInstability

/-! ### 3. Local Nonlinear Indirect Lyapunov Instability of `D₀` (`0 < α < 1` and `α =
  1`, `R₀ > 1`) -/

section LocalNonlinearInstability

/-- **Nonlinear Caputo fractional Lyapunov instability of `D₀` (`0 < α < 1`, `R₀ > 1`)**
(Theorem 1, `arXiv:2208.07717v1`, Subsection `\ref{sec109}`, Equations
`\eqref{E100}`–`\eqref{E104}`): when `p.IsBiological`, `1 < R₀`, and `0 < α < 1`, the
disease-free equilibrium `dfe p` is not Caputo Lyapunov stable of order `α` for
`sihurField p`. -/
theorem not_isCaputoLyapunovStable_dfe_of_basicReproNumber_gt_one
    {p : SIHURParams} (hp : p.IsBiological) (hR₀ : 1 < basicReproNumber p)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ¬ ODE.IsCaputoLyapunovStable α (sihurField p) (dfe p) :=
  ODE.not_isCaputoLyapunovStable_of_pos_eigenvalue_of_contDiffAt hα0 hα1
    (sihurField_dfe hp.hμ.ne') (contDiffAt_sihurField_dfe hp.hΛ hp.hμ 2)
    (hasFDerivAt_sihurField_dfe hp.hΛ.ne' hp.hμ.ne')
    (exists_pos_eigenvalue_jacobianDFE_of_basicReproNumber_gt_one hp hR₀)

/-- **Nonlinear Caputo fractional local asymptotic instability of `D₀` (`0 < α < 1`,
`R₀ > 1`)** (Theorem 1, `arXiv:2208.07717v1`, Subsection `\ref{sec109}`): when `p.IsBiological`,
`1 < R₀`, and `0 < α < 1`, `dfe p` is not Caputo locally asymptotically stable of order `α`. -/
theorem not_isCaputoLocallyAsymptoticallyStable_dfe_of_basicReproNumber_gt_one
    {p : SIHURParams} (hp : p.IsBiological) (hR₀ : 1 < basicReproNumber p)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ¬ ODE.IsCaputoLocallyAsymptoticallyStable α (sihurField p) (dfe p) :=
  fun h ↦ not_isCaputoLyapunovStable_dfe_of_basicReproNumber_gt_one hp hR₀ hα0 hα1
    h.isCaputoLyapunovStable

/-- **Nonlinear integer-order indirect Lyapunov instability of `D₀` (`α = 1`, `R₀ > 1`)**
(Theorem 1, `arXiv:2208.07717v1`, Subsection `\ref{sec109}`, Equations `\eqref{E099}`):
when `p.IsBiological` and `1 < R₀`, the disease-free equilibrium `dfe p` is not Lyapunov
stable for the integer-order ODE system governed by `sihurField p`. -/
theorem not_isLyapunovStable_euclidean_dfe_of_basicReproNumber_gt_one
    {p : SIHURParams} (hp : p.IsBiological) (hR₀ : 1 < basicReproNumber p) :
    ¬ ODE.IsLyapunovStable (sihurField p) (dfe p) := by
  obtain ⟨r, hr, hroot⟩ := exists_pos_eigenvalue_jacobianDFE_of_basicReproNumber_gt_one hp hR₀
  exact ODE.not_isLyapunovStable_euclidean_of_contDiffAt_matrix_exists_re_pos
    (sihurField_dfe hp.hμ.ne') (contDiffAt_sihurField_dfe hp.hΛ hp.hμ 1)
    ((hasFDerivAt_sihurField_dfe hp.hΛ.ne' hp.hμ.ne').congr_fderiv (by ext v; simp))
    ⟨(r : ℂ), hroot, by simpa using hr⟩

/-- **Nonlinear integer-order local asymptotic instability of `D₀` (`α = 1`, `R₀ > 1`)**
(Theorem 1, `arXiv:2208.07717v1`, Subsection `\ref{sec109}`): when `p.IsBiological` and
`1 < R₀`, `dfe p` is not locally asymptotically stable for the integer-order ODE system. -/
theorem not_isLocallyAsymptoticallyStable_euclidean_dfe_of_basicReproNumber_gt_one
    {p : SIHURParams} (hp : p.IsBiological) (hR₀ : 1 < basicReproNumber p) :
    ¬ ODE.IsLocallyAsymptoticallyStable (sihurField p) (dfe p) :=
  fun h ↦ not_isLyapunovStable_euclidean_dfe_of_basicReproNumber_gt_one hp hR₀
    h.isLyapunovStable

end LocalNonlinearInstability

end Papers.arxiv_2208_07717
