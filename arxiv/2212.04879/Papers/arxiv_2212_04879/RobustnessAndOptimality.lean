module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georges Bastin, Jean-Michel Coron, Amaury
   Hayat, "Diffusion and robustness of boundary feedback stabilization of hyperbolic systems",
   arXiv:2212.04879, https://arxiv.org/abs/2212.04879, DOI:
   https://doi.org/10.1007/s00498-022-00335-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_04879.ViscousSpectrum

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Robustness Under Velocity Uncertainty and Asymptotic Optimality of the $-\ln 2$ Decay Bound

Lean 4 formalization under standard Lean axioms of the robustness of the maximal spectral abscissa
$\sigma_{\eta,\varepsilon}$ with respect to transport-velocity / delay perturbations $\varepsilon$
in the presence of viscosity $\eta > 0$, together with an unconditional proof via Rouché's theorem
that $-\ln 2$ is an asymptotic lower bound on the unperturbed maximal spectral abscissa
$\sigma_\eta$ for all sufficiently small $\eta > 0$, from Georges Bastin, Jean-Michel Coron, and
Amaury Hayat, *Diffusion and robustness of boundary feedback stabilization of hyperbolic systems*
(`arXiv:2212.04879v1`, Section 4 Conjecture 1 lower-bound optimality and Section 5 Theorem 2).

## Main declarations

- **Robustness of the viscous closed-loop spectrum and maximal spectral abscissa**:
  - `Papers.arxiv_2212_04879.mem_viscousClosedLoopSpectrum_of_tendsto`: closed-graph sequential
    limit property of $\mathcal{S}_{\eta,\varepsilon}$ as $(\varepsilon_n, s_n) \to (\varepsilon_0,
    \bar{s})$.
  - `Papers.arxiv_2212_04879.exists_nhds_viscousMaxAbscissa_le_add`,
    `Papers.arxiv_2212_04879.exists_eps_viscousMaxAbscissa_le_add`: upper semicontinuity of
    $\varepsilon \mapsto \sigma_{\eta,\varepsilon}$ for fixed $\eta > 0$.
  - `Papers.arxiv_2212_04879.exists_eps_viscousMaxAbscissa_le_neg_log_two_add_two_mul`:
    robustness of the $-\ln 2 + \delta$ spectral abscissa bound under small velocity uncertainty
    $\varepsilon \in (-\varepsilon_1, \varepsilon_1)$.
  - `Papers.arxiv_2212_04879.exists_eps_viscousMaxAbscissa_neg_of_neg`: preservation of a strict
    exponential decay margin under small velocity perturbations whenever $\sigma_{\eta,0} < 0$.
- **Unconditional asymptotic lower-bound optimality of $-\ln 2$ via Rouché's theorem**:
  - `Papers.arxiv_2212_04879.exists_eta_mem_unperturbedSpectrum_re_ge`: for every $\delta > 0$,
    there exists $\eta_1 > 0$ such that every $\eta \in (0, \eta_1)$ admits an eigenvalue
    $s \in \mathcal{S}_\eta$ with $\mathrm{Re}(s) \ge -\ln 2 - \delta$.
  - `Papers.arxiv_2212_04879.exists_eta_neg_log_two_sub_le_unperturbedMaxAbscissa`,
    `Papers.arxiv_2212_04879.eventually_neg_log_two_sub_le_unperturbedMaxAbscissa`,
    `Papers.arxiv_2212_04879.exists_mem_Ioo_neg_log_two_sub_le_unperturbedMaxAbscissa`:
    unconditional $-\ln 2 - \delta$ lower bounds on $\sigma_\eta$ as $\eta \to 0^+$.

## Source correspondence

- `arxiv-2022-12-09.tex` (`arXiv:2212.04879v1`):
  - Section 4, Conjecture 1 (`\label{conj1}`, lines 373–381): unconditional lower-bound half
    $-\ln 2 - \delta \le \sigma_\eta$ proved for all sufficiently small $\eta > 0$ via Rouché's
    theorem (`exists_eta_mem_unperturbedSpectrum_re_ge`,
    `exists_eta_neg_log_two_sub_le_unperturbedMaxAbscissa`,
    `exists_mem_Ioo_neg_log_two_sub_le_unperturbedMaxAbscissa`).
  - Section 5, Theorem 2 (`\label{th2}`, lines 628–692): robustness of the viscous closed-loop
    maximal abscissa under transport-velocity perturbations
    (`exists_eps_viscousMaxAbscissa_le_neg_log_two_add_two_mul`).
-/

public section

namespace Papers.arxiv_2212_04879

/-! ### Robustness of the viscous closed-loop maximal spectral abscissa -/

/-- Closed-graph sequential limit property of `viscousClosedLoopSpectrum`: for $\eta > 0$, if
$s_n \in \mathcal{S}_{\eta,\varepsilon_n}$ with $\varepsilon_n \to \varepsilon_0$ and
$s_n \to \bar{s}$, then $\bar{s} \in \mathcal{S}_{\eta,\varepsilon_0}$. -/
theorem mem_viscousClosedLoopSpectrum_of_tendsto {η ε₀ : ℝ} (hη : 0 < η) {sBar : ℂ}
    {ε : ℕ → ℝ} {s : ℕ → ℂ}
    (hmem : ∀ n, s n ∈ viscousClosedLoopSpectrum η (ε n))
    (hε : Filter.Tendsto ε Filter.atTop (nhds ε₀))
    (hs : Filter.Tendsto s Filter.atTop (nhds sBar)) :
    sBar ∈ viscousClosedLoopSpectrum η ε₀ := by
  rw [viscousClosedLoopSpectrum_iff_denom]
  have hD : Filter.Tendsto (fun n ↦ viscousTransferDenom η (ε n) (s n)) Filter.atTop
      (nhds (viscousTransferDenom η ε₀ sBar)) :=
    ((continuous_viscousTransferDenom hη.ne').tendsto (ε₀, sBar)).comp (hε.prodMk_nhds hs)
  have hexp : Filter.Tendsto (fun n ↦ Complex.exp (-s n)) Filter.atTop
      (nhds (Complex.exp (-sBar))) :=
    (Complex.continuous_exp.tendsto (-sBar)).comp hs.neg
  have hlim : Filter.Tendsto
      (fun n ↦ 1 - viscousTransferDenom η (ε n) (s n) * Complex.exp (-s n) -
        viscousTransferDenom η (ε n) (s n) ^ 2)
      Filter.atTop
      (nhds (1 - viscousTransferDenom η ε₀ sBar * Complex.exp (-sBar) -
        viscousTransferDenom η ε₀ sBar ^ 2)) :=
    ((tendsto_const_nhds.sub (hD.mul hexp)).sub (hD.pow 2))
  have hzero : Filter.Tendsto
      (fun n ↦ 1 - viscousTransferDenom η (ε n) (s n) * Complex.exp (-s n) -
        viscousTransferDenom η (ε n) (s n) ^ 2)
      Filter.atTop (nhds (0 : ℂ)) := by
    rw [funext fun n ↦ (viscousClosedLoopSpectrum_iff_denom η (ε n) (s n)).mp (hmem n)]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hlim hzero

/-- Upper semicontinuity of the maximal spectral abscissa $\varepsilon \mapsto
\sigma_{\eta,\varepsilon}$ at any nominal perturbation $\varepsilon_0 \in \mathbb{R}$ for fixed
viscosity $\eta > 0$: if $\sigma_{\eta,\varepsilon_0} \le M$ and $\delta > 0$, then
$\sigma_{\eta,\varepsilon} \le M + \delta$ for all $\varepsilon$ sufficiently close to
$\varepsilon_0$. -/
theorem exists_nhds_viscousMaxAbscissa_le_add {η ε₀ M δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (hσ : viscousMaxAbscissa η ε₀ ≤ M) :
    ∃ ε₁ > 0, ∀ ε ∈ Set.Ioo (ε₀ - ε₁) (ε₀ + ε₁),
      viscousMaxAbscissa η ε ≤ M + δ := by
  by_contra h
  push Not at h
  have hex : ∀ n : ℕ, ∃ p : ℝ × ℂ,
      p.1 ∈ Set.Ioo (ε₀ - 1 / ((n : ℝ) + 1)) (ε₀ + 1 / ((n : ℝ) + 1)) ∧
        p.2 ∈ viscousClosedLoopSpectrum η p.1 ∧ M + δ < p.2.re := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨ε, hε_mem, hgt⟩ := h (1 / ((n : ℝ) + 1)) hpos
    obtain ⟨s, hs_mem, hs_re⟩ := (lt_viscousMaxAbscissa_iff hη ε (M + δ)).mp hgt
    exact ⟨(ε, s), hε_mem, hs_mem, hs_re⟩
  choose p hp using hex
  let ε : ℕ → ℝ := fun n ↦ (p n).1
  let s : ℕ → ℂ := fun n ↦ (p n).2
  have hε_dist : ∀ n : ℕ, |ε n - ε₀| ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    rw [abs_sub_le_iff]
    exact ⟨by linarith [(hp n).1.2], by linarith [(hp n).1.1]⟩
  have h1_le : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n ↦
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hε_bdd : ∀ n : ℕ, |ε n| ≤ |ε₀| + 1 := by
    intro n
    have htri : |ε n| ≤ |ε n - ε₀| + |ε₀| := by
      simpa using abs_add_le (ε n - ε₀) ε₀
    linarith [hε_dist n, h1_le n]
  have hε_lim : Filter.Tendsto ε Filter.atTop (nhds ε₀) := by
    rw [Metric.tendsto_nhds]
    intro r hr
    have h_inv : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [(Metric.tendsto_nhds.mp h_inv) r hr] with n hn
    rw [Real.dist_eq] at hn ⊢
    rw [sub_zero, abs_of_pos (by positivity)] at hn
    exact (hε_dist n).trans_lt hn
  obtain ⟨R, _, hR⟩ := exists_norm_bound_viscousClosedLoopSpectrum hη (M + δ) (|ε₀| + 1)
  have hs_ball : ∀ n : ℕ, s n ∈ Metric.closedBall (0 : ℂ) R := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hR (ε n) (hε_bdd n) (s n) (hp n).2.1 (hp n).2.2.le
  obtain ⟨sBar, _, φ, hφ_mono, hs_sub⟩ :=
    (isCompact_closedBall (0 : ℂ) R).tendsto_subseq hs_ball
  have hmem_bar : sBar ∈ viscousClosedLoopSpectrum η ε₀ :=
    mem_viscousClosedLoopSpectrum_of_tendsto hη
      (fun k ↦ (hp (φ k)).2.1)
      (hε_lim.comp hφ_mono.tendsto_atTop)
      hs_sub
  have hsBar_le : sBar.re ≤ M := (le_viscousMaxAbscissa_of_mem hη hmem_bar).trans hσ
  have hre_lim : Filter.Tendsto (fun k ↦ (s (φ k)).re) Filter.atTop (nhds sBar.re) :=
    (Complex.continuous_re.tendsto sBar).comp hs_sub
  have hsBar_ge : M + δ ≤ sBar.re :=
    ge_of_tendsto' hre_lim (fun k ↦ (hp (φ k)).2.2.le)
  linarith

/-- Upper semicontinuity of the maximal spectral abscissa at nominal unit transport velocity
($\varepsilon = 0$): for $\eta > 0$, $\delta > 0$, and $\sigma_{\eta,0} \le M$, there exists
$\varepsilon_1 > 0$ such that $\sigma_{\eta,\varepsilon} \le M + \delta$ for every
$\varepsilon \in (-\varepsilon_1, \varepsilon_1)$. -/
theorem exists_eps_viscousMaxAbscissa_le_add {η M δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (hσ : viscousMaxAbscissa η 0 ≤ M) :
    ∃ ε₁ > 0, ∀ ε ∈ Set.Ioo (-ε₁) ε₁,
      viscousMaxAbscissa η ε ≤ M + δ := by
  obtain ⟨ε₁, hε₁, hbound⟩ := exists_nhds_viscousMaxAbscissa_le_add hη hδ hσ
  refine ⟨ε₁, hε₁, fun ε hε ↦ hbound ε ?_⟩
  simpa using hε

/-- Robustness of the $-\ln 2$ stability margin under small velocity perturbations: if $\delta > 0$,
$\eta > 0$, and $\sigma_{\eta,0} \le -\ln 2 + \delta$, then there exists $\varepsilon_1 > 0$ such
that $\sigma_{\eta,\varepsilon} \le -\ln 2 + 2\delta$ for all
$\varepsilon \in (-\varepsilon_1, \varepsilon_1)$. -/
theorem exists_eps_viscousMaxAbscissa_le_neg_log_two_add_two_mul
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hσ : viscousMaxAbscissa η 0 ≤ -Real.log 2 + δ) :
    ∃ ε₁ > 0, ∀ ε ∈ Set.Ioo (-ε₁) ε₁,
      viscousMaxAbscissa η ε ≤ -Real.log 2 + 2 * δ := by
  obtain ⟨ε₁, hε₁, hbound⟩ := exists_eps_viscousMaxAbscissa_le_add hη hδ hσ
  refine ⟨ε₁, hε₁, fun ε hε ↦ ?_⟩
  linarith [hbound ε hε]

/-- Whenever the unperturbed viscous closed-loop system has strictly negative maximal spectral
abscissa $\sigma_{\eta,0} < 0$ for $\eta > 0$, there exist a uniform decay margin $\gamma > 0$ and
a perturbation threshold $\varepsilon_1 > 0$ such that $\sigma_{\eta,\varepsilon} \le -\gamma$ for
all $\varepsilon \in (-\varepsilon_1, \varepsilon_1)$. -/
theorem exists_eps_viscousMaxAbscissa_neg_of_neg {η : ℝ} (hη : 0 < η)
    (hσ : viscousMaxAbscissa η 0 < 0) :
    ∃ γ > 0, ∃ ε₁ > 0, ∀ ε ∈ Set.Ioo (-ε₁) ε₁, viscousMaxAbscissa η ε ≤ -γ := by
  set γ : ℝ := -viscousMaxAbscissa η 0 / 2
  have hγ : 0 < γ := div_pos (neg_pos.mpr hσ) zero_lt_two
  obtain ⟨ε₁, hε₁, hbound⟩ := exists_eps_viscousMaxAbscissa_le_add hη hγ le_rfl
  refine ⟨γ, hγ, ε₁, hε₁, fun ε hε ↦ ?_⟩
  have hle := hbound ε hε
  linarith [show viscousMaxAbscissa η 0 + γ = -γ by simp only [γ]; ring]

/-! ### Unconditional asymptotic optimality lower bound for $-\ln 2$ via Rouché's theorem -/

private lemma exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have h2 : (1 / 2 : ℝ) * Real.exp (1 / 2) ≤ Real.exp (-1 / 2) * Real.exp (1 / 2) :=
    mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
  rw [← Real.exp_add] at h2
  norm_num at h2
  linarith

private lemma norm_exp_sub_one_le_two_mul {v : ℂ} (hv : ‖v‖ ≤ 1 / 2) :
    ‖Complex.exp v - 1‖ ≤ 2 * ‖v‖ := by
  have hbound : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 2), ‖deriv Complex.exp z‖ ≤ 2 := by
    intro z hz
    rw [Complex.deriv_exp, Complex.norm_exp]
    have hz_norm : ‖z‖ ≤ 1 / 2 := by simpa using hz
    exact (Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans hz_norm)).trans exp_half_le_two
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
    (fun z _ ↦ Complex.differentiableAt_exp) hbound
    (convex_closedBall (0 : ℂ) (1 / 2))
    (Metric.mem_closedBall_self (by norm_num))
    (by simpa using hv)
  simpa using hmvt

private noncomputable def roucheModel (w : ℂ) : ℂ :=
  Complex.exp (2 * w) - 1

private lemma analyticOnNhd_roucheModel (S : Set ℂ) : AnalyticOnNhd ℂ roucheModel S :=
  ((analyticOnNhd_const.mul analyticOnNhd_id).cexp).sub analyticOnNhd_const

private lemma roucheModel_zero : roucheModel 0 = 0 := by
  simp [roucheModel]

private lemma le_norm_roucheModel_of_mem_sphere {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 8) {w : ℂ}
    (hw : w ∈ Metric.sphere (0 : ℂ) r) :
    r ≤ ‖roucheModel w‖ := by
  let g : ℂ → ℂ := fun u ↦ Complex.exp (2 * u) - 1 - 2 * u
  have hg_deriv : ∀ u : ℂ, HasDerivAt g (2 * (Complex.exp (2 * u) - 1)) u := by
    intro u
    have h2u : HasDerivAt (fun z : ℂ ↦ 2 * z) 2 u := by
      simpa using (hasDerivAt_id u).const_mul (2 : ℂ)
    have hexp : HasDerivAt (fun z : ℂ ↦ Complex.exp (2 * z)) (Complex.exp (2 * u) * 2) u :=
      (Complex.hasDerivAt_exp (2 * u)).comp u h2u
    convert (hexp.sub (hasDerivAt_const u (1 : ℂ))).sub h2u using 1
    ring
  have hg_bound : ∀ u ∈ Metric.closedBall (0 : ℂ) r, ‖deriv g u‖ ≤ 1 := by
    intro u hu
    rw [(hg_deriv u).deriv, norm_mul, Complex.norm_ofNat]
    have hu_norm : ‖u‖ ≤ r := by simpa using hu
    have h2u_norm : ‖(2 : ℂ) * u‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_ofNat]
      linarith
    have hexp_le := norm_exp_sub_one_le_two_mul h2u_norm
    rw [norm_mul, Complex.norm_ofNat] at hexp_le
    linarith
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
    (fun u _ ↦ (hg_deriv u).differentiableAt) hg_bound
    (convex_closedBall (0 : ℂ) r)
    (Metric.mem_closedBall_self hr0)
    (Metric.sphere_subset_closedBall hw)
  have hgw : ‖g w‖ ≤ r := by
    have hw_norm : ‖w‖ = r := by simpa using hw
    have hg0 : g 0 = 0 := by simp [g]
    simpa [hg0, hw_norm] using hmvt
  have h2w_norm : ‖(2 : ℂ) * w‖ = 2 * r := by
    have hw_norm : ‖w‖ = r := by simpa using hw
    rw [norm_mul, Complex.norm_ofNat, hw_norm]
  have htri : ‖(2 : ℂ) * w‖ ≤ ‖roucheModel w‖ + ‖g w‖ := by
    rw [show (2 : ℂ) * w = roucheModel w - g w by simp only [roucheModel, g]; ring]
    exact norm_sub_le _ _
  linarith

private noncomputable def optMode (η : ℝ) : ℕ :=
  Nat.floor (Real.sqrt (Real.log 2) / (2 * Real.pi * Real.sqrt η))

private noncomputable def optTheta (η : ℝ) : ℝ :=
  (4 * (optMode η : ℝ) + 1) * Real.pi

private noncomputable def optShift (η : ℝ) : ℝ :=
  optTheta η ^ 2 * η / 4

private lemma optTheta_nonneg (η : ℝ) : 0 ≤ optTheta η := by
  unfold optTheta
  positivity

private lemma exp_I_mul_optTheta_div_two (η : ℝ) :
    Complex.exp (Complex.I * ((optTheta η / 2 : ℝ) : ℂ)) = Complex.I := by
  have hangle : optTheta η / 2 = Real.pi / 2 + (optMode η : ℝ) * (2 * Real.pi) := by
    unfold optTheta
    ring
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hangle,
    Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

private lemma exp_neg_I_mul_optTheta_div_two (η : ℝ) :
    Complex.exp (-Complex.I * ((optTheta η / 2 : ℝ) : ℂ)) = -Complex.I := by
  rw [neg_mul, Complex.exp_neg, exp_I_mul_optTheta_div_two, Complex.inv_I]

private lemma tendsto_optTheta_mul_sqrt :
    Filter.Tendsto (fun η : ℝ ↦ optTheta η * Real.sqrt η)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * Real.sqrt (Real.log 2))) := by
  have hsqrt0 : Filter.Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by simpa using Real.continuous_sqrt.tendsto 0)
  have hlow : Filter.Tendsto
      (fun η : ℝ ↦ 2 * Real.sqrt (Real.log 2) - 3 * Real.pi * Real.sqrt η)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * Real.sqrt (Real.log 2))) := by
    simpa using tendsto_const_nhds.sub (hsqrt0.const_mul (3 * Real.pi))
  have hhigh : Filter.Tendsto
      (fun η : ℝ ↦ 2 * Real.sqrt (Real.log 2) + Real.pi * Real.sqrt η)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * Real.sqrt (Real.log 2))) := by
    simpa using tendsto_const_nhds.add (hsqrt0.const_mul Real.pi)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    set x : ℝ := Real.sqrt (Real.log 2) / (2 * Real.pi * Real.sqrt η)
    have hsqrt_pos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hlt : x - 1 < (optMode η : ℝ) := by
      unfold optMode
      linarith [Nat.lt_floor_add_one x]
    have hmul : 4 * Real.pi * Real.sqrt η * (x - 1) ≤
        4 * Real.pi * Real.sqrt η * (optMode η : ℝ) :=
      mul_le_mul_of_nonneg_left hlt.le (by positivity)
    have hx_cancel : 4 * Real.pi * Real.sqrt η * x = 2 * Real.sqrt (Real.log 2) := by
      simp only [x]
      field_simp [hpi_pos.ne', hsqrt_pos.ne']
      ring
    have htheta_eq : optTheta η * Real.sqrt η =
        4 * Real.pi * Real.sqrt η * (optMode η : ℝ) + Real.pi * Real.sqrt η := by
      unfold optTheta
      ring
    linarith
  · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    set x : ℝ := Real.sqrt (Real.log 2) / (2 * Real.pi * Real.sqrt η)
    have hsqrt_pos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hx_nonneg : 0 ≤ x := by positivity
    have hle : (optMode η : ℝ) ≤ x := Nat.floor_le hx_nonneg
    have hmul : 4 * Real.pi * Real.sqrt η * (optMode η : ℝ) ≤
        4 * Real.pi * Real.sqrt η * x :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    have hx_cancel : 4 * Real.pi * Real.sqrt η * x = 2 * Real.sqrt (Real.log 2) := by
      simp only [x]
      field_simp [hpi_pos.ne', hsqrt_pos.ne']
      ring
    have htheta_eq : optTheta η * Real.sqrt η =
        4 * Real.pi * Real.sqrt η * (optMode η : ℝ) + Real.pi * Real.sqrt η := by
      unfold optTheta
      ring
    linarith

private lemma tendsto_optShift :
    Filter.Tendsto optShift (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log 2)) := by
  have hsq : Filter.Tendsto (fun η : ℝ ↦ (optTheta η * Real.sqrt η) ^ 2 / 4)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((2 * Real.sqrt (Real.log 2)) ^ 2 / 4)) :=
    (tendsto_optTheta_mul_sqrt.pow 2).div_const 4
  have hval : (2 * Real.sqrt (Real.log 2)) ^ 2 / 4 = Real.log 2 := by
    rw [mul_pow, Real.sq_sqrt (Real.log_nonneg (by norm_num))]
    ring
  rw [hval] at hsq
  refine hsq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  unfold optShift
  rw [mul_pow, Real.sq_sqrt hη.le]

private lemma tendsto_optTheta_mul_eta :
    Filter.Tendsto (fun η : ℝ ↦ optTheta η * η) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hsqrt0 : Filter.Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by simpa using Real.continuous_sqrt.tendsto 0)
  have hprod : Filter.Tendsto (fun η : ℝ ↦ (optTheta η * Real.sqrt η) * Real.sqrt η)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * Real.sqrt (Real.log 2) * 0)) :=
    tendsto_optTheta_mul_sqrt.mul hsqrt0
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  rw [mul_assoc, Real.mul_self_sqrt hη.le]

private noncomputable def optZ (η : ℝ) (w : ℂ) : ℂ :=
  1 + 2 * (η : ℂ) * w + Complex.I * ((optTheta η * η : ℝ) : ℂ)

private noncomputable def optS (η : ℝ) (w : ℂ) : ℂ :=
  (optZ η w ^ 2 - 1) / (4 * (η : ℂ))

private noncomputable def optX (η : ℝ) (w : ℂ) : ℂ :=
  (1 + optZ η w) / 2 * Complex.exp ((optZ η w - 1) / (2 * (η : ℂ))) -
    (1 - optZ η w) / 2 * Complex.exp (-(optZ η w + 1) / (2 * (η : ℂ)))

private noncomputable def optEntire (η : ℝ) (w : ℂ) : ℂ :=
  optZ η w ^ 2 - optZ η w * optX η w * Complex.exp (-optS η w) - optX η w ^ 2

private lemma analyticOnNhd_optEntire (η : ℝ) (S : Set ℂ) :
    AnalyticOnNhd ℂ (optEntire η) S := by
  have hz : AnalyticOnNhd ℂ (optZ η) S :=
    (analyticOnNhd_const.add (analyticOnNhd_const.mul analyticOnNhd_id)).add analyticOnNhd_const
  have hs : AnalyticOnNhd ℂ (optS η) S := by
    unfold optS
    simp_rw [div_eq_mul_inv]
    exact ((hz.pow 2).sub analyticOnNhd_const).mul analyticOnNhd_const
  have hx : AnalyticOnNhd ℂ (optX η) S := by
    unfold optX
    simp_rw [div_eq_mul_inv]
    exact (((analyticOnNhd_const.add hz).mul analyticOnNhd_const).mul
      (((hz.sub analyticOnNhd_const).mul analyticOnNhd_const).cexp)).sub
      (((analyticOnNhd_const.sub hz).mul analyticOnNhd_const).mul
        ((((hz.add analyticOnNhd_const).neg).mul analyticOnNhd_const).cexp))
  unfold optEntire
  exact ((hz.pow 2).sub ((hz.mul hx).mul hs.neg.cexp)).sub (hx.pow 2)

private lemma optS_eq_decomp {η : ℝ} (hη : 0 < η) (w : ℂ) :
    optS η w = w + Complex.I * ((optTheta η / 2 : ℝ) : ℂ) - (optShift η : ℂ) +
      ((η : ℂ) * w ^ 2 + Complex.I * ((optTheta η * η : ℝ) : ℂ) * w) := by
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
  unfold optS optZ optShift
  push_cast
  field_simp [hηc]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma optX_sub_limit {η : ℝ} (hη : 0 < η) (w : ℂ) :
    optX η w - Complex.I * Complex.exp w =
      (optZ η w - 1) / 2 * (Complex.I * Complex.exp w) -
        (1 - optZ η w) / 2 * Complex.exp (-(optZ η w + 1) / (2 * (η : ℂ))) := by
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
  have hexp1 : (optZ η w - 1) / (2 * (η : ℂ)) =
      w + Complex.I * ((optTheta η / 2 : ℝ) : ℂ) := by
    unfold optZ
    push_cast
    field_simp [hηc]
    ring
  have hexp1_val : Complex.exp ((optZ η w - 1) / (2 * (η : ℂ))) =
      Complex.I * Complex.exp w := by
    rw [hexp1, Complex.exp_add, exp_I_mul_optTheta_div_two, mul_comm]
  unfold optX
  rw [hexp1_val]
  ring

private lemma norm_exp_neg_optZ_add_one_le {η r : ℝ} (hη : 0 < η) (hr : r ≤ 1 / 8) {w : ℂ}
    (hw : ‖w‖ ≤ r) :
    ‖Complex.exp (-(optZ η w + 1) / (2 * (η : ℂ)))‖ ≤ 2 := by
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
  have harg : -(optZ η w + 1) / (2 * (η : ℂ)) =
      -(((1 / η : ℝ) : ℂ)) - w - Complex.I * ((optTheta η / 2 : ℝ) : ℂ) := by
    unfold optZ
    push_cast
    field_simp [hηc]
    ring
  rw [Complex.norm_exp, harg]
  have hre : (-(((1 / η : ℝ) : ℂ)) - w - Complex.I * ((optTheta η / 2 : ℝ) : ℂ)).re =
      -(1 / η) - w.re := by
    simp
  rw [hre]
  have hw_neg_re : -w.re ≤ ‖w‖ := by
    simpa using Complex.re_le_norm (-w)
  have h1η_pos : 0 < 1 / η := by positivity
  exact (Real.exp_le_exp.mpr (by linarith)).trans exp_half_le_two

private lemma eventually_rouche_approx {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 8) :
    ∀ᶠ η in nhdsWithin 0 (Set.Ioi 0),
      ∀ w ∈ Metric.closedBall (0 : ℂ) r, ‖roucheModel w - optEntire η w‖ < r := by
  let eZ : ℝ → ℝ := fun η ↦ 2 * η * r + optTheta η * η
  let eS : ℝ → ℝ := fun η ↦ η * r ^ 2 + optTheta η * η * r
  let eE : ℝ → ℝ := fun η ↦ 12 * eS η + 2 * |Real.exp (optShift η) - 2|
  have hη0 : Filter.Tendsto (fun η : ℝ ↦ η) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
  have heZ0 : Filter.Tendsto eZ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [eZ] using ((hη0.const_mul 2).mul_const r).add tendsto_optTheta_mul_eta
  have heS0 : Filter.Tendsto eS (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [eS] using (hη0.mul_const (r ^ 2)).add (tendsto_optTheta_mul_eta.mul_const r)
  have hexpShift : Filter.Tendsto (fun η : ℝ ↦ |Real.exp (optShift η) - 2|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hexp2 : Filter.Tendsto (fun η : ℝ ↦ Real.exp (optShift η))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
      have h := (Real.continuous_exp.tendsto (Real.log 2)).comp tendsto_optShift
      rwa [Real.exp_log (by norm_num)] at h
    have hsub : Filter.Tendsto (fun η : ℝ ↦ Real.exp (optShift η) - 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using hexp2.sub_const 2
    simpa using hsub.abs
  have heE0 : Filter.Tendsto eE (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [eE] using (heS0.const_mul 12).add (hexpShift.const_mul 2)
  have htot0 : Filter.Tendsto (fun η : ℝ ↦ 38 * eZ η + 2 * eE η)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (heZ0.const_mul 38).add (heE0.const_mul 2)
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_order.mp heZ0).2 (1 / 2) (by norm_num),
    (tendsto_order.mp heS0).2 (1 / 2) (by norm_num),
    (tendsto_order.mp hexpShift).2 1 (by norm_num),
    (tendsto_order.mp heE0).2 1 (by norm_num),
    (tendsto_order.mp htot0).2 r hr0] with η (hη : 0 < η) heZ_lt heS_lt hexp_lt heE_lt htot_lt
  intro w hw_mem
  have hw : ‖w‖ ≤ r := by simpa using hw_mem
  have hθ_nonneg : 0 ≤ optTheta η := optTheta_nonneg η
  have hz_sub : ‖optZ η w - 1‖ ≤ eZ η := by
    have hrew : optZ η w - 1 =
        ((2 * η : ℝ) : ℂ) * w + Complex.I * ((optTheta η * η : ℝ) : ℂ) := by
      unfold optZ; push_cast; ring
    rw [hrew]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    exact add_le_add (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2 * η)) le_rfl
  have heZ_nonneg : 0 ≤ eZ η := (norm_nonneg _).trans hz_sub
  have hz_norm : ‖optZ η w‖ ≤ 2 := by
    have htri : ‖optZ η w‖ ≤ ‖(1 : ℂ)‖ + ‖optZ η w - 1‖ := by
      simpa using norm_add_le (1 : ℂ) (optZ η w - 1)
    rw [norm_one] at htri
    linarith
  set X₀ : ℂ := Complex.I * Complex.exp w
  set E₀ : ℂ := -2 * Complex.I * Complex.exp (-w)
  have hX₀_norm : ‖X₀‖ ≤ 2 := by
    simp only [X₀, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]
    exact (Real.exp_le_exp.mpr ((Complex.re_le_norm w).trans (hw.trans (by linarith)))).trans
      exp_half_le_two
  have hnegI_exp_norm : ‖-Complex.I * Complex.exp (-w)‖ ≤ 2 := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_exp]
    have hneg_re : (-w).re ≤ ‖w‖ := by simpa using Complex.re_le_norm (-w)
    exact (Real.exp_le_exp.mpr (hneg_re.trans (hw.trans (by linarith)))).trans exp_half_le_two
  have hE₀_norm : ‖E₀‖ ≤ 4 := by
    rw [show E₀ = (2 : ℂ) * (-Complex.I * Complex.exp (-w)) by simp only [E₀]; ring,
      norm_mul, Complex.norm_ofNat]
    linarith
  have hX_sub : ‖optX η w - X₀‖ ≤ 2 * eZ η := by
    rw [optX_sub_limit hη w]
    have hterm_a : ‖(optZ η w - 1) / 2 * (Complex.I * Complex.exp w)‖ ≤ eZ η / 2 * 2 := by
      rw [norm_mul, norm_div, Complex.norm_ofNat]
      change ‖optZ η w - 1‖ / 2 * ‖X₀‖ ≤ eZ η / 2 * 2
      exact mul_le_mul (div_le_div_of_nonneg_right hz_sub (by norm_num)) hX₀_norm
        (norm_nonneg _) (by positivity)
    have hterm_b :
        ‖(1 - optZ η w) / 2 * Complex.exp (-(optZ η w + 1) / (2 * (η : ℂ)))‖ ≤
          eZ η / 2 * 2 := by
      rw [norm_mul, norm_div, Complex.norm_ofNat, norm_sub_rev]
      exact mul_le_mul (div_le_div_of_nonneg_right hz_sub (by norm_num))
        (norm_exp_neg_optZ_add_one_le hη hr hw) (norm_nonneg _) (by positivity)
    exact (norm_sub_le _ _).trans (by linarith)
  have hX_norm : ‖optX η w‖ ≤ 3 := by
    have htri : ‖optX η w‖ ≤ ‖X₀‖ + ‖optX η w - X₀‖ := by
      simpa using norm_add_le X₀ (optX η w - X₀)
    linarith
  set δs : ℂ := (η : ℂ) * w ^ 2 + Complex.I * ((optTheta η * η : ℝ) : ℂ) * w
  have hδs_norm : ‖δs‖ ≤ eS η := by
    simp only [δs, eS]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hη.le, norm_pow,
      norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hw2 : ‖w‖ ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [norm_nonneg w]) hw
    exact add_le_add (mul_le_mul_of_nonneg_left hw2 hη.le)
      (mul_le_mul_of_nonneg_left hw (by positivity))
  have heS_nonneg : 0 ≤ eS η := (norm_nonneg _).trans hδs_norm
  have hE_sub : ‖Complex.exp (-optS η w) - E₀‖ ≤ eE η := by
    have hexp_s : Complex.exp (-optS η w) =
        (-Complex.I * Complex.exp (-w)) *
          (((Real.exp (optShift η) : ℝ) : ℂ) * Complex.exp (-δs)) := by
      have hneg_s : -optS η w =
          -w + (-Complex.I * ((optTheta η / 2 : ℝ) : ℂ)) + (optShift η : ℂ) + (-δs) := by
        rw [optS_eq_decomp hη w]; simp only [δs]; ring
      rw [hneg_s, Complex.exp_add, Complex.exp_add, Complex.exp_add,
        exp_neg_I_mul_optTheta_div_two, Complex.ofReal_exp]
      ring
    have hdiff_E : Complex.exp (-optS η w) - E₀ =
        (-Complex.I * Complex.exp (-w)) *
          ((((Real.exp (optShift η) : ℝ) : ℂ) * (Complex.exp (-δs) - 1)) +
            (((Real.exp (optShift η) - 2 : ℝ) : ℂ))) := by
      rw [hexp_s]; simp only [E₀]; push_cast; ring
    rw [hdiff_E, norm_mul]
    have hexp_δs : ‖Complex.exp (-δs) - 1‖ ≤ 2 * eS η := by
      have hneg_le : ‖-δs‖ ≤ 1 / 2 := by rw [norm_neg]; linarith
      have h := norm_exp_sub_one_le_two_mul hneg_le
      rw [norm_neg] at h
      linarith
    have hexp_c_le : Real.exp (optShift η) ≤ 3 := by
      linarith [(abs_lt.mp hexp_lt).2]
    have hinner : ‖(((Real.exp (optShift η) : ℝ) : ℂ) * (Complex.exp (-δs) - 1)) +
        (((Real.exp (optShift η) - 2 : ℝ) : ℂ))‖ ≤
        6 * eS η + |Real.exp (optShift η) - 2| := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
        Complex.norm_real, Real.norm_eq_abs]
      have hmul_c : Real.exp (optShift η) * ‖Complex.exp (-δs) - 1‖ ≤ 3 * (2 * eS η) :=
        mul_le_mul hexp_c_le hexp_δs (norm_nonneg _) (by norm_num)
      linarith
    have hprod_le : ‖-Complex.I * Complex.exp (-w)‖ *
        ‖(((Real.exp (optShift η) : ℝ) : ℂ) * (Complex.exp (-δs) - 1)) +
          (((Real.exp (optShift η) - 2 : ℝ) : ℂ))‖ ≤
        2 * (6 * eS η + |Real.exp (optShift η) - 2|) :=
      mul_le_mul hnegI_exp_norm hinner (norm_nonneg _) (by norm_num)
    simp only [eE]
    linarith
  have hE_norm : ‖Complex.exp (-optS η w)‖ ≤ 5 := by
    have htri : ‖Complex.exp (-optS η w)‖ ≤ ‖E₀‖ + ‖Complex.exp (-optS η w) - E₀‖ := by
      simpa using norm_add_le E₀ (Complex.exp (-optS η w) - E₀)
    linarith
  have hX₀E₀ : X₀ * E₀ = 2 := by
    simp only [X₀, E₀]
    calc (Complex.I * Complex.exp w) * (-2 * Complex.I * Complex.exp (-w))
        = (-2 * Complex.I ^ 2) * (Complex.exp w * Complex.exp (-w)) := by ring
      _ = 2 * Complex.exp (w + -w) := by rw [Complex.I_sq, ← Complex.exp_add]; ring
      _ = 2 := by simp
  have hX₀_sq : X₀ ^ 2 = -Complex.exp (2 * w) := by
    simp only [X₀]
    rw [mul_pow, Complex.I_sq, ← Complex.exp_nat_mul]
    ring
  have hmodel_diff : roucheModel w - optEntire η w =
      (1 - optZ η w ^ 2) +
        (optZ η w * optX η w * Complex.exp (-optS η w) - X₀ * E₀) +
        (optX η w ^ 2 - X₀ ^ 2) := by
    unfold roucheModel optEntire
    rw [hX₀E₀, hX₀_sq]
    ring
  have hterm1 : ‖1 - optZ η w ^ 2‖ ≤ 3 * eZ η := by
    rw [show 1 - optZ η w ^ 2 = -(optZ η w + 1) * (optZ η w - 1) by ring,
      norm_mul, norm_neg]
    have hz1 : ‖optZ η w + 1‖ ≤ 3 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    exact (mul_le_mul hz1 hz_sub (norm_nonneg _) (by norm_num)).trans (by linarith)
  have hterm2 : ‖optZ η w * optX η w * Complex.exp (-optS η w) - X₀ * E₀‖ ≤
      25 * eZ η + 2 * eE η := by
    rw [show optZ η w * optX η w * Complex.exp (-optS η w) - X₀ * E₀ =
        (optZ η w - 1) * optX η w * Complex.exp (-optS η w) +
          (optX η w - X₀) * Complex.exp (-optS η w) +
          X₀ * (Complex.exp (-optS η w) - E₀) by ring]
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    have hp1 : ‖optZ η w - 1‖ * ‖optX η w‖ * ‖Complex.exp (-optS η w)‖ ≤ eZ η * 3 * 5 := by
      have hab : ‖optZ η w - 1‖ * ‖optX η w‖ ≤ eZ η * 3 :=
        mul_le_mul hz_sub hX_norm (norm_nonneg _) heZ_nonneg
      exact mul_le_mul hab hE_norm (norm_nonneg _) (by positivity)
    have hp2 : ‖optX η w - X₀‖ * ‖Complex.exp (-optS η w)‖ ≤ (2 * eZ η) * 5 :=
      mul_le_mul hX_sub hE_norm (norm_nonneg _) (by positivity)
    have hp3 : ‖X₀‖ * ‖Complex.exp (-optS η w) - E₀‖ ≤ 2 * eE η :=
      mul_le_mul hX₀_norm hE_sub (norm_nonneg _) (by norm_num)
    linarith
  have hterm3 : ‖optX η w ^ 2 - X₀ ^ 2‖ ≤ 10 * eZ η := by
    rw [show optX η w ^ 2 - X₀ ^ 2 = (optX η w + X₀) * (optX η w - X₀) by ring, norm_mul]
    have hx_sum : ‖optX η w + X₀‖ ≤ 5 := (norm_add_le _ _).trans (by linarith)
    exact (mul_le_mul hx_sum hX_sub (norm_nonneg _) (by norm_num)).trans (by linarith)
  rw [hmodel_diff]
  have htri_all : ‖(1 - optZ η w ^ 2) +
      (optZ η w * optX η w * Complex.exp (-optS η w) - X₀ * E₀) +
      (optX η w ^ 2 - X₀ ^ 2)‖ ≤
      ‖1 - optZ η w ^ 2‖ +
        ‖optZ η w * optX η w * Complex.exp (-optS η w) - X₀ * E₀‖ +
        ‖optX η w ^ 2 - X₀ ^ 2‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

private lemma mem_unperturbedSpectrum_optS_of_optEntire_eq_zero {η r : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hr : r ≤ 1 / 8) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) r) (hzero : optEntire η w = 0) :
    optS η w ∈ unperturbedSpectrum η := by
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
  have hw_norm : ‖w‖ < r := by simpa using hw
  have hw_re_ge : -(1 / 8 : ℝ) ≤ w.re := by
    have hneg : -w.re ≤ ‖w‖ := by simpa using Complex.re_le_norm (-w)
    linarith
  have hz_re_pos : 0 < (optZ η w).re := by
    have hre : (optZ η w).re = 1 + 2 * η * w.re := by
      unfold optZ
      simp [Complex.add_re, Complex.mul_re]
    rw [hre]
    nlinarith
  have hz_ne : optZ η w ≠ 0 := fun h0 ↦ by simp [h0] at hz_re_pos
  have hdisc : viscousDisc η 0 (optS η w) = optZ η w ^ 2 := by
    rw [viscousDisc_zero_eps]
    unfold optS
    field_simp [hηc]
    ring
  have hcSqrt : cSqrt (viscousDisc η 0 (optS η w)) = optZ η w := by
    rw [hdisc]
    exact cSqrt_of_re_pos_sq hz_re_pos
  have hX_eq : optX η w = optZ η w * viscousTransferDenom η 0 (optS η w) := by
    have hid := cSqrt_mul_viscousTransferDenom hη.ne' 0 (optS η w)
    dsimp only at hid
    rw [hcSqrt, viscousLambda1_def, viscousLambda2_def, hcSqrt] at hid
    rw [hid]
    unfold optX
    have h10 : ((1 + (0 : ℝ) : ℝ) : ℂ) = 1 := by norm_num
    rw [h10]
    congr 2
    · congr 1; ring
    · congr 1; ring
  rw [unperturbedSpectrum_iff_denom]
  set D : ℂ := viscousTransferDenom η 0 (optS η w)
  have hfactor : optZ η w ^ 2 * (1 - D * Complex.exp (-optS η w) - D ^ 2) = 0 := by
    calc optZ η w ^ 2 * (1 - D * Complex.exp (-optS η w) - D ^ 2)
        = optZ η w ^ 2 - optZ η w * (optZ η w * D) * Complex.exp (-optS η w) -
            (optZ η w * D) ^ 2 := by ring
      _ = optEntire η w := by unfold optEntire; rw [hX_eq]
      _ = 0 := hzero
  exact (mul_eq_zero.mp hfactor).resolve_left (pow_ne_zero 2 hz_ne)

/-- Unconditional Rouché eigenvalue witness near $-\ln 2$: for every $\delta > 0$, there exists
$\eta_1 > 0$ such that every viscosity $\eta \in (0, \eta_1)$ admits an unperturbed closed-loop
eigenvalue $s \in \mathcal{S}_\eta$ satisfying $\mathrm{Re}(s) \ge -\ln 2 - \delta$. -/
theorem exists_eta_mem_unperturbedSpectrum_re_ge {δ : ℝ} (hδ : 0 < δ) :
    ∃ η₁ > 0, ∀ η ∈ Set.Ioo 0 η₁, ∃ s ∈ unperturbedSpectrum η,
      -Real.log 2 - δ ≤ s.re := by
  set r : ℝ := min (δ / 2) (1 / 8)
  have hr0 : 0 < r := lt_min (by positivity) (by norm_num)
  have hr_le_δ : r ≤ δ / 2 := min_le_left _ _
  have hr_le : r ≤ 1 / 8 := min_le_right _ _
  have hη_lim : Filter.Tendsto (fun η : ℝ ↦ η) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
  have heS_lim : Filter.Tendsto (fun η : ℝ ↦ η * r ^ 2 + optTheta η * η * r)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (hη_lim.mul_const (r ^ 2)).add (tendsto_optTheta_mul_eta.mul_const r)
  have hev : ∀ᶠ η in nhdsWithin 0 (Set.Ioi 0),
      ∃ s ∈ unperturbedSpectrum η, -Real.log 2 - δ ≤ s.re := by
    filter_upwards [self_mem_nhdsWithin,
      (tendsto_order.mp hη_lim).2 1 (by norm_num),
      (tendsto_order.mp tendsto_optShift).2 (Real.log 2 + δ / 4) (by linarith),
      (tendsto_order.mp heS_lim).2 (δ / 4) (by positivity),
      eventually_rouche_approx hr0 hr_le] with η (hη : 0 < η) hη1 hshift_lt heS_lt hrouche
    have hball0 : ∃ z ∈ Metric.ball (0 : ℂ) r, roucheModel z = 0 :=
      ⟨0, Metric.mem_ball_self hr0, roucheModel_zero⟩
    have hball_eta : ∃ w ∈ Metric.ball (0 : ℂ) r, optEntire η w = 0 :=
      (TauCeti.rouche_exists_eq_zero_iff
        (analyticOnNhd_roucheModel (Metric.closedBall (0 : ℂ) r))
        (analyticOnNhd_optEntire η (Metric.closedBall (0 : ℂ) r))
        (fun w hw ↦ (hrouche w (Metric.sphere_subset_closedBall hw)).trans_le
          (le_norm_roucheModel_of_mem_sphere hr0.le hr_le hw))).mp hball0
    obtain ⟨w, hw_ball, hw_zero⟩ := hball_eta
    refine ⟨optS η w,
      mem_unperturbedSpectrum_optS_of_optEntire_eq_zero hη hη1.le hr_le hw_ball hw_zero, ?_⟩
    have hw_norm : ‖w‖ < r := by simpa using hw_ball
    have hw_re : -r ≤ w.re := by
      have hneg : -w.re ≤ ‖w‖ := by simpa using Complex.re_le_norm (-w)
      linarith
    set δs : ℂ := (η : ℂ) * w ^ 2 + Complex.I * ((optTheta η * η : ℝ) : ℂ) * w
    have hδs_norm : ‖δs‖ ≤ η * r ^ 2 + optTheta η * η * r := by
      simp only [δs]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hη.le, norm_pow,
        norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (optTheta_nonneg η) hη.le)]
      have hw2 : ‖w‖ ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [norm_nonneg w]) hw_norm.le
      exact add_le_add (mul_le_mul_of_nonneg_left hw2 hη.le)
        (mul_le_mul_of_nonneg_left hw_norm.le (mul_nonneg (optTheta_nonneg η) hη.le))
    have hδs_re : -(δ / 4) ≤ δs.re := by
      have hneg : -δs.re ≤ ‖δs‖ := by simpa using Complex.re_le_norm (-δs)
      linarith
    have hs_re : (optS η w).re = w.re - optShift η + δs.re := by
      rw [optS_eq_decomp hη w]
      simp [δs]
    linarith
  rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨η₁, hη₁_pos, hη₁⟩
  refine ⟨η₁, hη₁_pos, fun η hη_ioo ↦ hη₁ ⟨?_, hη_ioo.1⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hη_ioo.1]
  exact hη_ioo.2

/-- Unconditional asymptotic lower bound on the unperturbed maximal spectral abscissa
$\sigma_\eta$: for every $\delta > 0$, there exists $\eta_1 > 0$ such that
$-\ln 2 - \delta \le \sigma_\eta$ for all $\eta \in (0, \eta_1)$, proving that the decay rate
$\ln 2$ cannot be improved as $\eta \to 0^+$. -/
theorem exists_eta_neg_log_two_sub_le_unperturbedMaxAbscissa {δ : ℝ} (hδ : 0 < δ) :
    ∃ η₁ > 0, ∀ η ∈ Set.Ioo 0 η₁,
      -Real.log 2 - δ ≤ unperturbedMaxAbscissa η := by
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := exists_eta_mem_unperturbedSpectrum_re_ge hδ
  refine ⟨η₁, hη₁_pos, fun η hη ↦ ?_⟩
  obtain ⟨s, hs_mem, hs_re⟩ := hη₁ η hη
  exact hs_re.trans (le_unperturbedMaxAbscissa_of_mem hη.1 hs_mem)

/-- Filter formulation of the unconditional $-\ln 2$ lower bound on `unperturbedMaxAbscissa` along
$\eta \to 0^+$. -/
theorem eventually_neg_log_two_sub_le_unperturbedMaxAbscissa {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ η in nhdsWithin 0 (Set.Ioi 0),
      -Real.log 2 - δ ≤ unperturbedMaxAbscissa η := by
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := exists_eta_neg_log_two_sub_le_unperturbedMaxAbscissa hδ
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds hη₁_pos)] with η hη0 hηlt
  exact hη₁ η ⟨hη0, hηlt⟩

/-- Existential small-viscosity witness form of the $-\ln 2$ optimality lower bound: for every
$\delta > 0$ and $\eta_1 > 0$, there exists $\eta \in (0, \eta_1)$ such that
$-\ln 2 - \delta \le \sigma_\eta$. -/
theorem exists_mem_Ioo_neg_log_two_sub_le_unperturbedMaxAbscissa {δ η₁ : ℝ}
    (hδ : 0 < δ) (hη₁ : 0 < η₁) :
    ∃ η ∈ Set.Ioo 0 η₁, -Real.log 2 - δ ≤ unperturbedMaxAbscissa η := by
  obtain ⟨η₂, hη₂_pos, hη₂⟩ := exists_eta_neg_log_two_sub_le_unperturbedMaxAbscissa hδ
  set η : ℝ := min η₁ η₂ / 2
  have hmin : 0 < min η₁ η₂ := lt_min hη₁ hη₂_pos
  refine ⟨η, ⟨by positivity, (half_lt_self hmin).trans_le (min_le_left _ _)⟩, ?_⟩
  exact hη₂ η ⟨by positivity, (half_lt_self hmin).trans_le (min_le_right _ _)⟩

end Papers.arxiv_2212_04879
