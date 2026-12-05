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

public import Mathlib.Topology.Instances.EReal.Lemmas
public import Papers.arxiv_2212_04879.AuxiliaryRoots
public import Papers.arxiv_2212_04879.InviscidControl
public import Papers.arxiv_2212_04879.RobustnessAndOptimality

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Closed-Loop Viscous Stability, Asymptotic Optimality, and Combined Robust Stabilization

Lean 4 formalization under standard Lean axioms of:
1. Frequency-domain open-loop elimination for the viscous BVP (`viscousOpenLoop_freq_elim`) and
   non-degenerate real exponential-mode solutions of the time-domain closed-loop viscous PDE
   (`exists_nondegenerate_closedLoopViscousSolution`).
2. Cluster-point bound on eigenvalues as viscosity vanishes (`Lemma 2`):
   every extended-real or real adherent point of $(\mathrm{Re}\,s_n)$ for
   $s_n \in \mathcal{S}_{\eta_n}$ as $\eta_n \to 0^+$ satisfies $\bar{r} \le -\ln 2$, while no
   subsequence admits a finite complex cluster point in $\mathbb{C}$.
3. Small-viscosity closed-loop stability (`Theorem 1`): for every $\delta > 0$,
   $\sigma_\eta \le -\ln 2 + \delta$ for all sufficiently small $\eta > 0$.
4. Unconditional proof of the paper's optimality conjecture (`Conjecture 1`):
   $\lim_{\eta \to 0^+} \sigma_\eta = -\ln 2$, in contrast with the inviscid deadbeat spectrum
   `dynClosedLoopSpectrum v 0 1 = ∅` for $v > 0$ (`Remark 1`).
5. Combined robust exponential stabilization (`Theorem 1` + `Theorem 2`): for every sufficiently
   small viscosity $\eta > 0$, there exists $\varepsilon_1 > 0$ such that
   $\sigma_{\eta,\varepsilon} \le -\frac{1}{2} \ln 2 < 0$ uniformly for
   $\varepsilon \in (-\varepsilon_1, \varepsilon_1)$.

From Georges Bastin, Jean-Michel Coron, and Amaury Hayat, *Diffusion and robustness of boundary
feedback stabilization of hyperbolic systems* (`arXiv:2212.04879v1`, Sections 3, 4, and 5).

## Main declarations

- `Papers.arxiv_2212_04879.viscousOpenLoop_freq_elim`,
  `Papers.arxiv_2212_04879.exists_nondegenerate_closedLoopViscousSolution`: frequency-domain
  open-loop transfer elimination and non-degenerate time-domain closed-loop PDE witness.
- `Papers.arxiv_2212_04879.ereal_re_le_neg_log_two_of_mapClusterPt_unperturbedSpectrum`,
  `Papers.arxiv_2212_04879.ereal_re_le_neg_log_two_of_tendsto_subseq_unperturbedSpectrum`,
  `Papers.arxiv_2212_04879.re_le_neg_log_two_of_mapClusterPt_re_unperturbedSpectrum`,
  `Papers.arxiv_2212_04879.re_le_neg_log_two_of_tendsto_subseq_re_unperturbedSpectrum`,
  `Papers.arxiv_2212_04879.not_tendsto_subseq_unperturbedSpectrum`,
  `Papers.arxiv_2212_04879.not_mapClusterPt_unperturbedSpectrum`: Lemma 2 in extended-real and
  real-part cluster-point forms, together with non-existence of finite complex cluster points in
  $\mathbb{C}$.
- `Papers.arxiv_2212_04879.exists_eta_unperturbedMaxAbscissa_le_neg_log_two_add`,
  `Papers.arxiv_2212_04879.exists_tendsto_re_unperturbedSpectrum`,
  `Papers.arxiv_2212_04879.exists_mapClusterPt_ereal_re_unperturbedSpectrum`,
  `Papers.arxiv_2212_04879.eventually_unperturbedMaxAbscissa_le_neg_log_two_add`,
  `Papers.arxiv_2212_04879.exists_eta_forall_mem_unperturbedSpectrum_re_le`: Theorem 1 upper
  bound $\sigma_\eta \le -\ln 2 + \delta$ for small $\eta > 0$ and non-vacuity eigenvalue sequence
  witnesses converging in real part to $-\ln 2$.
- `Papers.arxiv_2212_04879.eventually_unperturbedMaxAbscissa_mem_Icc_neg_log_two`,
  `Papers.arxiv_2212_04879.tendsto_unperturbedMaxAbscissa_nhdsWithin_zero_right`,
  `Papers.arxiv_2212_04879.exists_mem_Ioo_unperturbedMaxAbscissa_mem_Icc_neg_log_two`,
  `Papers.arxiv_2212_04879.loss_of_continuity_spectralAbscissa`: unconditional two-sided
  asymptotic optimality (`Conjecture 1`) and discontinuity at $\eta = 0$ (`Remark 1`).
- `Papers.arxiv_2212_04879.exists_eta_eps_viscousMaxAbscissa_le_neg_log_two_add`,
  `Papers.arxiv_2212_04879.exists_eta_eps_viscousMaxAbscissa_neg`: combined small-viscosity
  robustness theorem (`Theorem 1` + `Theorem 2`).

## Source correspondence

- `arxiv-2022-12-09.tex` (`arXiv:2212.04879v1`):
  - Section 3 (`\label{sectionopenloop}`, lines 292–305, `\eqref{fsystf}`):
    `viscousOpenLoop_freq_elim`.
  - Section 4:
    - Lemma 2 (`\label{lemma2}`, lines 438–558):
      `ereal_re_le_neg_log_two_of_mapClusterPt_unperturbedSpectrum`,
      `re_le_neg_log_two_of_mapClusterPt_re_unperturbedSpectrum`,
      `not_mapClusterPt_unperturbedSpectrum`.
    - Theorem 1 (`\label{thmln2}`, lines 364–372 and lines 560–571):
      `exists_eta_unperturbedMaxAbscissa_le_neg_log_two_add`,
      `exists_tendsto_re_unperturbedSpectrum`,
      `exists_mapClusterPt_ereal_re_unperturbedSpectrum`.
    - Conjecture 1 (`\label{conj1}`, lines 373–381):
      `exists_mem_Ioo_unperturbedMaxAbscissa_mem_Icc_neg_log_two`,
      `tendsto_unperturbedMaxAbscissa_nhdsWithin_zero_right`.
    - Remark 1 (`Loss of continuity of the spectral abscissa`, lines 382–384):
      `loss_of_continuity_spectralAbscissa`.
  - Section 5: combined `Theorem 1` + `Theorem 2`
    (`exists_eta_eps_viscousMaxAbscissa_le_neg_log_two_add`,
    `exists_eta_eps_viscousMaxAbscissa_neg`).
-/

public section

namespace Papers.arxiv_2212_04879

/-! ### Frequency-domain open-loop elimination and real-mode time-domain PDE witness -/

/-- Algebraic elimination of the frequency-domain viscous open-loop system outside the pole locus
`1 - f_η(s)^2 = 0`: every pair `(y₁, y₂)` satisfying `SatisfiesFreqViscousBVP η 0 s` with
`y₁ 0 = y₂ 1 + uHat`, `y₂ 0 = y₁ 1`, and `yHat = y₁ 1` satisfies
`yHat = viscousOpenLoopTransfer η s * uHat`. -/
theorem viscousOpenLoop_freq_elim {η : ℝ} (hη : 0 < η) {s yHat uHat : ℂ}
    {y₁ y₂ : ℝ → ℂ}
    (hy₁ : SatisfiesFreqViscousBVP η 0 s y₁)
    (hy₂ : SatisfiesFreqViscousBVP η 0 s y₂)
    (hdenom : viscousTransferDenom η 0 s ≠ 0)
    (hpole : 1 - unperturbedTransfer η s ^ 2 ≠ 0)
    (hbc₁ : y₁ 0 = y₂ 1 + uHat)
    (hbc₂ : y₂ 0 = y₁ 1)
    (hY : yHat = y₁ 1) :
    yHat = viscousOpenLoopTransfer η s * uHat := by
  have hf₁ : y₁ 1 = unperturbedTransfer η s * y₁ 0 := by
    rw [unperturbedTransfer_def]
    exact hy₁.apply_one_eq_viscousTransfer_mul hη hdenom
  have hf₂ : y₂ 1 = unperturbedTransfer η s * y₂ 0 := by
    rw [unperturbedTransfer_def]
    exact hy₂.apply_one_eq_viscousTransfer_mul hη hdenom
  have hloop : (1 - unperturbedTransfer η s ^ 2) * y₁ 1 =
      unperturbedTransfer η s * uHat := by
    calc
      (1 - unperturbedTransfer η s ^ 2) * y₁ 1
          = y₁ 1 - unperturbedTransfer η s * (unperturbedTransfer η s * y₁ 1) := by ring
      _ = y₁ 1 - unperturbedTransfer η s * y₂ 1 := by rw [← hbc₂, ← hf₂]
      _ = y₁ 1 - unperturbedTransfer η s * (y₁ 0 - uHat) := by
          rw [show y₁ 0 - uHat = y₂ 1 by linear_combination hbc₁]
      _ = y₁ 1 - unperturbedTransfer η s * y₁ 0 + unperturbedTransfer η s * uHat := by ring
      _ = unperturbedTransfer η s * uHat := by rw [← hf₁, sub_self, zero_add]
  rw [hY, viscousOpenLoopTransfer_def, div_mul_eq_mul_div, eq_div_iff hpole, mul_comm]
  exact hloop

private lemma satisfiesAdvectionDiffusionPDE_real_mode {η ε x₀ : ℝ} {φ : ℝ → ℂ}
    (hbvp : SatisfiesFreqViscousBVP η ε (x₀ : ℂ) φ) :
    SatisfiesAdvectionDiffusionPDE η (1 + ε) (fun t x ↦ Real.exp (x₀ * t) * (φ x).re) ∧
      ∀ t : ℝ, deriv (fun x ↦ Real.exp (x₀ * t) * (φ x).re) 1 = 0 := by
  rw [satisfiesFreqViscousBVP_def] at hbvp
  rcases hbvp with ⟨hcd, hode, hderiv1⟩
  let reφ : ℝ → ℝ := fun x ↦ (φ x).re
  have hreφ_cd : ContDiff ℝ 2 reφ := Complex.reCLM.contDiff.comp hcd
  have hφ_diff : Differentiable ℝ φ := hcd.differentiable (by decide)
  have hdφ_diff : Differentiable ℝ (deriv φ) := hcd.differentiable_deriv_two
  have hd_reφ : ∀ x : ℝ, deriv reφ x = (deriv φ x).re := fun x ↦ by
    have h := (Complex.reCLM.hasFDerivAt.comp x (hφ_diff x).hasDerivAt.hasFDerivAt)
    have h' : HasDerivAt reφ (deriv φ x).re x := by
      simpa [reφ, Function.comp_def] using h.hasDerivAt
    exact h'.deriv
  have hd2_reφ : ∀ x : ℝ, deriv (deriv reφ) x = (deriv (deriv φ) x).re := fun x ↦ by
    have heq : deriv reφ = fun ξ ↦ (deriv φ ξ).re := funext hd_reφ
    rw [heq]
    have h := (Complex.reCLM.hasFDerivAt.comp x (hdφ_diff x).hasDerivAt.hasFDerivAt)
    have h' : HasDerivAt (fun ξ ↦ (deriv φ ξ).re) (deriv (deriv φ) x).re x := by
      simpa [Function.comp_def] using h.hasDerivAt
    exact h'.deriv
  have hpde_joint : Differentiable ℝ (Function.uncurry
      (fun t x : ℝ ↦ Real.exp (x₀ * t) * reφ x)) := by
    have ht : Differentiable ℝ (fun p : ℝ × ℝ ↦ Real.exp (x₀ * p.1)) :=
      Real.differentiable_exp.comp ((differentiable_const x₀).mul differentiable_fst)
    have hx : Differentiable ℝ (fun p : ℝ × ℝ ↦ reφ p.2) :=
      (hreφ_cd.differentiable (by decide)).comp differentiable_snd
    exact ht.mul hx
  have hpde_cd : ∀ t : ℝ, ContDiff ℝ 2 (fun x : ℝ ↦ Real.exp (x₀ * t) * reφ x) :=
    fun t ↦ contDiff_const.mul hreφ_cd
  have hdt : ∀ t x : ℝ,
      deriv (fun τ ↦ Real.exp (x₀ * τ) * reφ x) t = x₀ * Real.exp (x₀ * t) * reφ x := by
    intro t x
    have h : HasDerivAt (fun τ ↦ Real.exp (x₀ * τ) * reφ x)
        ((Real.exp (x₀ * t) * (x₀ * 1)) * reφ x) t :=
      ((Real.hasDerivAt_exp (x₀ * t)).comp t
        ((hasDerivAt_id t).const_mul x₀)).mul_const (reφ x)
    rw [h.deriv]; ring
  have hdx : ∀ t x : ℝ,
      deriv (fun ξ ↦ Real.exp (x₀ * t) * reφ ξ) x = Real.exp (x₀ * t) * deriv reφ x := by
    intro t x
    exact (((hreφ_cd.differentiable (by decide) x).hasDerivAt).const_mul _).deriv
  have hdxx : ∀ t x : ℝ,
      deriv (deriv (fun ξ ↦ Real.exp (x₀ * t) * reφ ξ)) x =
        Real.exp (x₀ * t) * deriv (deriv reφ) x := by
    intro t x
    have hfn : deriv (fun ξ ↦ Real.exp (x₀ * t) * reφ ξ) =
        fun ξ ↦ Real.exp (x₀ * t) * deriv reφ ξ := funext (hdx t)
    rw [hfn]
    exact (((hreφ_cd.differentiable_deriv_two x).hasDerivAt).const_mul _).deriv
  refine ⟨?_, fun t ↦ ?_⟩
  · rw [satisfiesAdvectionDiffusionPDE_def]
    refine ⟨hpde_joint, hpde_cd, fun t x ↦ ?_⟩
    rw [hdt t x, hdx t x, hdxx t x, hd_reφ x, hd2_reφ x]
    have hre_ode := congrArg Complex.re (hode x)
    simp only [Complex.zero_re, Complex.sub_re, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre_ode
    calc
      x₀ * Real.exp (x₀ * t) * reφ x + (1 + ε) * (Real.exp (x₀ * t) * (deriv φ x).re) -
          η * (Real.exp (x₀ * t) * (deriv (deriv φ) x).re)
          = Real.exp (x₀ * t) * (x₀ * (φ x).re + (1 + ε) * (deriv φ x).re -
              η * (deriv (deriv φ) x).re) := by simp [reφ]; ring
      _ = 0 := by rw [hre_ode, mul_zero]
  · rw [hdx t 1, hd_reφ 1, hderiv1, Complex.zero_re, mul_zero]

/-- Non-vacuous time-domain inhabitation of `IsClosedLoopViscousSolution η ε`: for every
$\eta > 0$ and $\varepsilon \in \mathbb{R}$, there exists a smooth real exponential-mode solution
$(y_1, y_2)$ satisfying `y₂ 0 1 = 1` (and in particular `y₂ ≠ 0`). -/
theorem exists_nondegenerate_closedLoopViscousSolution {η : ℝ} (hη : 0 < η) (ε : ℝ) :
    ∃ y₁ y₂ : ℝ → ℝ → ℝ, IsClosedLoopViscousSolution η ε y₁ y₂ ∧ y₂ 0 1 = 1 := by
  obtain ⟨x₀, hx₀⟩ := exists_real_mem_viscousClosedLoopSpectrum hη ε
  have hchar : 1 - viscousTransferDenom η ε (x₀ : ℂ) * Complex.exp (-(x₀ : ℂ)) -
      viscousTransferDenom η ε (x₀ : ℂ) ^ 2 = 0 :=
    (viscousClosedLoopSpectrum_iff_denom η ε (x₀ : ℂ)).mp hx₀
  let D : ℂ := viscousTransferDenom η ε (x₀ : ℂ)
  let φ₁ : ℝ → ℂ := freqViscousSol η ε (x₀ : ℂ) D
  let φ₂ : ℝ → ℂ := freqViscousSol η ε (x₀ : ℂ) 1
  have hD_im : D.im = 0 := viscousTransferDenom_im_ofReal η ε x₀ hη
  have hD_eq : D = (D.re : ℂ) := Complex.ext rfl hD_im
  have hchar_real : 1 - D.re * Real.exp (-x₀) - D.re ^ 2 = 0 := by
    have hre := congrArg Complex.re hchar
    change (1 - D * Complex.exp (-(x₀ : ℂ)) - D ^ 2).re = 0 at hre
    rw [hD_eq, ← Complex.ofReal_neg, ← Complex.ofReal_exp] at hre
    have hcast :
        (1 - (D.re : ℂ) * ((Real.exp (-x₀) : ℝ) : ℂ) - (D.re : ℂ) ^ 2).re =
          1 - D.re * Real.exp (-x₀) - D.re ^ 2 := by
      norm_cast
    linarith
  have h1 := satisfiesAdvectionDiffusionPDE_real_mode
    (satisfiesFreqViscousBVP_freqViscousSol hη ε (x₀ : ℂ) D)
  have h2 := satisfiesAdvectionDiffusionPDE_real_mode
    (satisfiesFreqViscousBVP_freqViscousSol hη ε (x₀ : ℂ) 1)
  refine ⟨fun t x ↦ Real.exp (x₀ * t) * (φ₁ x).re,
    fun t x ↦ Real.exp (x₀ * t) * (φ₂ x).re, ?_, ?_⟩
  · rw [isClosedLoopViscousSolution_def, isOpenLoopViscousSolution_def]
    refine ⟨h1.1, h2.1, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ⟨h1.2 t, h2.2 t⟩, fun _ ↦ rfl⟩
    · simp only [φ₁, φ₂, freqViscousSol_zero, freqViscousSol_one, Complex.one_re]
      have hD2_re : (D * D).re = D.re ^ 2 := by rw [hD_eq]; norm_cast; ring
      have hexp_sub : Real.exp (x₀ * (t - 1)) = Real.exp (x₀ * t) * Real.exp (-x₀) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hD2_re, hexp_sub]
      linear_combination -Real.exp (x₀ * t) * hchar_real
    · simp only [φ₂, φ₁, freqViscousSol_zero, freqViscousSol_one, mul_one, D]
  · simp [φ₂]

/-! ### Asymptotic analysis near $\bar{z} = 1$ and proof of Lemma 2 -/

private lemma tendsto_aux_exp_sum_of_tendsto_one {η : ℕ → ℝ} (hη_pos : ∀ n, 0 < η n)
    (hη_lim : Filter.Tendsto η Filter.atTop (nhds 0)) {z : ℕ → ℂ}
    (hz : ∀ n, z n ∈ nonzeroAuxRoots (η n)) (hz_lim : Filter.Tendsto z Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n ↦
      Complex.exp ((z n - 1) / (η n : ℂ)) +
        ((1 + (z n - 1)) / (1 + (z n - 1) / 2)) *
          Complex.exp (-((z n - 1) ^ 2) / (4 * (η n : ℂ))))
      Filter.atTop (nhds 1) := by
  let y : ℕ → ℂ := fun n ↦ z n - 1
  have hy_lim : Filter.Tendsto y Filter.atTop (nhds 0) := by
    simpa [y] using hz_lim.sub_const (1 : ℂ)
  have hinv_atTop : Filter.Tendsto (fun n ↦ 1 / η n) Filter.atTop Filter.atTop := by
    have h0 : Filter.Tendsto η Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hη_lim, Filter.Eventually.of_forall hη_pos⟩
    exact (tendsto_inv_nhdsGT_zero.comp h0).congr fun n ↦ (one_div (η n)).symm
  have hexp_inv0 : Filter.Tendsto (fun n ↦ Real.exp (-1 / η n)) Filter.atTop (nhds 0) := by
    have hneg : Filter.Tendsto (fun n ↦ -1 / η n) Filter.atTop Filter.atBot :=
      (Filter.tendsto_neg_atTop_atBot.comp hinv_atTop).congr fun n ↦ by
        dsimp only [Function.comp_apply]
        ring
    exact Real.tendsto_exp_atBot.comp hneg
  have hexp_half0 :
      Filter.Tendsto (fun n ↦ Real.exp (-1 / (2 * η n))) Filter.atTop (nhds 0) := by
    have hdiv : Filter.Tendsto (fun n ↦ -(1 / η n) / 2) Filter.atTop Filter.atBot :=
      (Filter.tendsto_neg_atTop_atBot.comp hinv_atTop).atBot_div_const (by norm_num)
    exact (Real.tendsto_exp_atBot.comp hdiv).congr fun n ↦ congrArg Real.exp (by ring)
  have hden_lim : Filter.Tendsto (fun n ↦ 1 + y n / 2) Filter.atTop (nhds (1 : ℂ)) := by
    simpa using tendsto_const_nhds.add (hy_lim.div_const 2)
  have h1y_lim : Filter.Tendsto (fun n ↦ 1 + y n) Filter.atTop (nhds (1 : ℂ)) := by
    simpa using tendsto_const_nhds.add hy_lim
  have hq_lim : Filter.Tendsto (fun n ↦ (1 + y n) / (1 + y n / 2)) Filter.atTop (nhds (1 : ℂ)) := by
    have h := (h1y_lim.div hden_lim one_ne_zero).congr fun _ ↦ rfl
    rwa [div_one] at h
  have hr_lim :
      Filter.Tendsto (fun n ↦ (y n / 2) / (1 + y n / 2)) Filter.atTop (nhds (0 : ℂ)) := by
    have hhy : Filter.Tendsto (fun n ↦ y n / 2) Filter.atTop (nhds (0 : ℂ)) := by
      simpa using hy_lim.div_const (2 : ℂ)
    rw [← zero_div (1 : ℂ)]
    exact (hhy.div hden_lim one_ne_zero).congr fun _ ↦ rfl
  have hE1 :
      Filter.Tendsto (fun n ↦ Complex.exp (-1 / (η n : ℂ))) Filter.atTop (nhds (0 : ℂ)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hexp_inv0
    have hre : (-1 / (η n : ℂ)).re = -1 / η n := by
      rw [show (-1 / (η n : ℂ)) = ((-1 / η n : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    rw [Complex.norm_exp, hre]
  have hE2 : Filter.Tendsto (fun n ↦ Complex.exp (-2 / (η n : ℂ) - y n / (η n : ℂ)))
      Filter.atTop (nhds (0 : ℂ)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hy_half : ∀ᶠ n in Filter.atTop, ‖y n‖ < 1 / 2 := by
      simpa only [dist_zero_right] using (Metric.tendsto_nhds.mp hy_lim) (1 / 2) (by norm_num)
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp_inv0
    filter_upwards [hy_half] with n hn
    have hη := hη_pos n
    have hy_re : -(1 / 2 : ℝ) ≤ (y n).re :=
      neg_le_of_abs_le ((Complex.abs_re_le_norm (y n)).trans hn.le)
    have hre : (-2 / (η n : ℂ) - y n / (η n : ℂ)).re = (-2 - (y n).re) / η n := by
      rw [show -2 / (η n : ℂ) - y n / (η n : ℂ) = (-2 - y n) / (η n : ℂ) by ring,
        Complex.div_ofReal_re, Complex.sub_re, Complex.neg_re, Complex.re_ofNat]
    rw [Complex.norm_exp, hre]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hη.le)
  have hE3 : Filter.Tendsto (fun n ↦ Complex.exp (-((1 + y n / 2) ^ 2) / (η n : ℂ)))
      Filter.atTop (nhds (0 : ℂ)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hy_half : ∀ᶠ n in Filter.atTop, ‖y n‖ < 1 / 2 := by
      simpa only [dist_zero_right] using (Metric.tendsto_nhds.mp hy_lim) (1 / 2) (by norm_num)
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp_half0
    filter_upwards [hy_half] with n hn
    have hη := hη_pos n
    have hare : |(y n).re| ≤ 1 / 2 := (Complex.abs_re_le_norm (y n)).trans hn.le
    have haim : |(y n).im| ≤ 1 / 2 := (Complex.abs_im_le_norm (y n)).trans hn.le
    obtain ⟨ha_lo, _⟩ := abs_le.mp hare
    obtain ⟨hb_lo, hb_hi⟩ := abs_le.mp haim
    have hsq_re : ((1 + y n / 2) ^ 2).re = (1 + (y n).re / 2) ^ 2 - ((y n).im / 2) ^ 2 := by
      rw [sq, Complex.mul_re]
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
      have hdiv_re : (y n / (2 : ℂ)).re = (y n).re / 2 := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
      have hdiv_im : (y n / (2 : ℂ)).im = (y n).im / 2 := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im]
      rw [hdiv_re, hdiv_im]
      ring
    have hhalf_le : 1 / 2 ≤ ((1 + y n / 2) ^ 2).re := by
      rw [hsq_re]
      have h1 : (3 / 4 : ℝ) ≤ 1 + (y n).re / 2 := by linarith
      have h2 : ((y n).im / 2) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hre : (-((1 + y n / 2) ^ 2) / (η n : ℂ)).re = -(((1 + y n / 2) ^ 2).re) / η n := by
      rw [Complex.div_ofReal_re, Complex.neg_re]
    rw [Complex.norm_exp, hre]
    exact Real.exp_le_exp.mpr (by
      rw [neg_div, neg_div, ← div_div]
      exact neg_le_neg (div_le_div_of_nonneg_right hhalf_le hη.le))
  have hrhs : Filter.Tendsto (fun n ↦
      ((1 + y n) / (1 + y n / 2)) ^ 2 -
        2 * ((y n / 2) / (1 + y n / 2)) * Complex.exp (-1 / (η n : ℂ)) -
        ((y n / 2) / (1 + y n / 2)) ^ 2 * Complex.exp (-2 / (η n : ℂ) - y n / (η n : ℂ)) -
        ((1 + y n) * (y n / 2) / (1 + y n / 2) ^ 2) *
          Complex.exp (-((1 + y n / 2) ^ 2) / (η n : ℂ)))
      Filter.atTop (nhds (1 : ℂ)) := by
    have h1 := hq_lim.pow 2
    have h2 := ((tendsto_const_nhds (x := (2 : ℂ))).mul hr_lim).mul hE1
    have h3 := ((hr_lim.pow 2).mul hE2)
    have h4 := ((hq_lim.mul hr_lim).mul hE3)
    rw [mul_zero] at h4
    have h4' : Filter.Tendsto (fun n ↦
        ((1 + y n) * (y n / 2) / (1 + y n / 2) ^ 2) *
          Complex.exp (-((1 + y n / 2) ^ 2) / (η n : ℂ)))
        Filter.atTop (nhds 0) := by
      refine h4.congr fun n ↦ ?_
      rw [div_mul_div_comm, ← sq]
    simpa using (((h1.sub h2).sub h3).sub h4')
  refine hrhs.congr' ?_
  have hy_half : ∀ᶠ n in Filter.atTop, ‖y n‖ < 1 / 2 := by
    simpa only [dist_zero_right] using (Metric.tendsto_nhds.mp hy_lim) (1 / 2) (by norm_num)
  filter_upwards [hy_half] with n hn
  have hden_ne : 1 + y n / 2 ≠ 0 := by
    intro h0
    have hnorm := congrArg (‖·‖) h0
    have h1 : 1 - ‖y n / 2‖ ≤ ‖1 + y n / 2‖ := by
      have htri := norm_sub_le (1 + y n / 2) (y n / 2)
      simp only [add_sub_cancel_right, norm_one] at htri
      linarith
    have h2 : ‖y n / 2‖ < 1 / 4 := by
      rw [norm_div, Complex.norm_ofNat]
      linarith
    rw [h0, norm_zero] at h1
    linarith
  have hηc : (η n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hη_pos n).ne'
  have heq : auxCharEq (η n) (z n) = 0 := (mem_nonzeroAuxRoots_iff.mp (hz n)).2
  have hz_eq : z n = 1 + y n := by simp [y]
  rw [hz_eq, auxCharEq_def, auxCharX_def] at heq
  set E1 : ℂ := Complex.exp (y n / (2 * (η n : ℂ)))
  set E2 : ℂ := Complex.exp (-1 / (η n : ℂ) - y n / (2 * (η n : ℂ)))
  set E3 : ℂ := Complex.exp (-y n / (2 * (η n : ℂ)) - y n ^ 2 / (4 * (η n : ℂ)))
  have harg1 : -(1 - (1 + y n)) / (2 * (η n : ℂ)) = y n / (2 * (η n : ℂ)) := by ring
  have harg2 : -(1 + (1 + y n)) / (2 * (η n : ℂ)) =
      -1 / (η n : ℂ) - y n / (2 * (η n : ℂ)) := by field_simp [hηc]; ring
  have harg3 : -((1 + y n) ^ 2 - 1) / (4 * (η n : ℂ)) =
      -y n / (2 * (η n : ℂ)) - y n ^ 2 / (4 * (η n : ℂ)) := by field_simp [hηc]; ring
  have hE1_sq : E1 ^ 2 = Complex.exp (y n / (η n : ℂ)) := by
    rw [sq, ← Complex.exp_add]; congr 1; field_simp [hηc]; ring
  have hE1E2 : E1 * E2 = Complex.exp (-1 / (η n : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hE2_sq : E2 ^ 2 = Complex.exp (-2 / (η n : ℂ) - y n / (η n : ℂ)) := by
    rw [sq, ← Complex.exp_add]; congr 1; field_simp [hηc]; ring
  have hE3E1 : E3 * E1 = Complex.exp (-(y n ^ 2) / (4 * (η n : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; field_simp [hηc]; ring
  have hE3E2 : E3 * E2 = Complex.exp (-((1 + y n / 2) ^ 2) / (η n : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; field_simp [hηc]; ring
  have hcoef1 : (1 + (1 + y n)) / 2 = 1 + y n / 2 := by ring
  have hcoef2 : (1 - (1 + y n)) / 2 = -(y n / 2) := by ring
  rw [harg1, harg2, harg3, hcoef1, hcoef2, neg_mul, sub_neg_eq_add] at heq
  change ((1 + y n / 2) * E1 + y n / 2 * E2) ^ 2 +
      (1 + y n) * E3 * ((1 + y n / 2) * E1 + y n / 2 * E2) - (1 + y n) ^ 2 = 0 at heq
  have heq_div := congrArg (· / (1 + y n / 2) ^ 2) heq
  rw [zero_div] at heq_div
  have hrewrite :
      (((1 + y n / 2) * E1 + y n / 2 * E2) ^ 2 +
        (1 + y n) * E3 * ((1 + y n / 2) * E1 + y n / 2 * E2) - (1 + y n) ^ 2) /
          (1 + y n / 2) ^ 2 =
        (E1 ^ 2 + ((1 + y n) / (1 + y n / 2)) * (E3 * E1)) -
          (((1 + y n) / (1 + y n / 2)) ^ 2 -
            2 * ((y n / 2) / (1 + y n / 2)) * (E1 * E2) -
            ((y n / 2) / (1 + y n / 2)) ^ 2 * E2 ^ 2 -
            ((1 + y n) * (y n / 2) / (1 + y n / 2) ^ 2) * (E3 * E2)) := by
    set d : ℂ := 1 + y n / 2
    have hd_sq : d ^ 2 ≠ 0 := pow_ne_zero 2 hden_ne
    rw [div_eq_iff hd_sq]
    have ht1 : ((1 + y n) / d * (E3 * E1)) * d ^ 2 = (1 + y n) * d * (E3 * E1) := by
      rw [mul_comm ((1 + y n) / d) (E3 * E1), mul_assoc (E3 * E1),
        show d ^ 2 = d * d by ring, ← mul_assoc ((1 + y n) / d), div_mul_cancel₀ _ hden_ne]
      ring
    have ht2 : ((1 + y n) / d) ^ 2 * d ^ 2 = (1 + y n) ^ 2 := by
      rw [div_pow, div_mul_cancel₀ _ hd_sq]
    have ht3 : (2 * ((y n / 2) / d) * (E1 * E2)) * d ^ 2 = 2 * (y n / 2) * d * (E1 * E2) := by
      rw [mul_comm (2 * ((y n / 2) / d)) (E1 * E2), mul_assoc (E1 * E2),
        show 2 * ((y n / 2) / d) * d ^ 2 = 2 * (((y n / 2) / d * d) * d) by ring,
        div_mul_cancel₀ _ hden_ne]
      ring
    have ht4 : ((y n / 2) / d) ^ 2 * E2 ^ 2 * d ^ 2 = (y n / 2) ^ 2 * E2 ^ 2 := by
      rw [div_pow, mul_comm (((y n / 2) ^ 2) / d ^ 2) (E2 ^ 2), mul_assoc,
        div_mul_cancel₀ _ hd_sq]
      ring
    have ht5 : (((1 + y n) * (y n / 2) / d ^ 2) * (E3 * E2)) * d ^ 2 =
        (1 + y n) * (y n / 2) * (E3 * E2) := by
      rw [mul_comm (((1 + y n) * (y n / 2) / d ^ 2)) (E3 * E2), mul_assoc,
        div_mul_cancel₀ _ hd_sq]
      ring
    calc
      ((d * E1 + y n / 2 * E2) ^ 2 + (1 + y n) * E3 * (d * E1 + y n / 2 * E2) - (1 + y n) ^ 2)
        = (E1 ^ 2 * d ^ 2 + (1 + y n) * d * (E3 * E1)) -
            ((1 + y n) ^ 2 - 2 * (y n / 2) * d * (E1 * E2) - (y n / 2) ^ 2 * E2 ^ 2 -
              (1 + y n) * (y n / 2) * (E3 * E2)) := by ring
      _ = (E1 ^ 2 * d ^ 2 + ((1 + y n) / d * (E3 * E1)) * d ^ 2) -
            (((1 + y n) / d) ^ 2 * d ^ 2 - (2 * ((y n / 2) / d) * (E1 * E2)) * d ^ 2 -
              ((y n / 2) / d) ^ 2 * E2 ^ 2 * d ^ 2 -
              (((1 + y n) * (y n / 2) / d ^ 2) * (E3 * E2)) * d ^ 2) := by
          rw [ht1, ht2, ht3, ht4, ht5]
      _ = (E1 ^ 2 + ((1 + y n) / d) * (E3 * E1) -
            (((1 + y n) / d) ^ 2 - 2 * ((y n / 2) / d) * (E1 * E2) -
              ((y n / 2) / d) ^ 2 * E2 ^ 2 -
              ((1 + y n) * (y n / 2) / d ^ 2) * (E3 * E2))) * d ^ 2 := by ring
  rw [hrewrite, sub_eq_zero, hE1_sq, hE1E2, hE2_sq, hE3E1, hE3E2] at heq_div
  exact heq_div.symm

private lemma ereal_re_le_neg_log_two_of_tendsto_one {η : ℕ → ℝ} (hη_pos : ∀ n, 0 < η n)
    (hη_lim : Filter.Tendsto η Filter.atTop (nhds 0)) {z : ℕ → ℂ}
    (hz : ∀ n, z n ∈ nonzeroAuxRoots (η n)) (hz_lim : Filter.Tendsto z Filter.atTop (nhds 1))
    {rBar : EReal}
    (hs_lim : Filter.Tendsto
      (fun n ↦ ((((z n ^ 2 - 1) / (4 * (η n : ℂ))).re : ℝ) : EReal))
      Filter.atTop (nhds rBar)) :
    rBar ≤ ((-Real.log 2 : ℝ) : EReal) := by
  let y : ℕ → ℂ := fun n ↦ z n - 1
  let a : ℕ → ℝ := fun n ↦ (y n).re
  let b : ℕ → ℝ := fun n ↦ (y n).im
  have hy_lim : Filter.Tendsto y Filter.atTop (nhds 0) := by
    simpa [y] using hz_lim.sub_const (1 : ℂ)
  have ha_lim : Filter.Tendsto a Filter.atTop (nhds 0) :=
    ((Complex.continuous_re.tendsto 0).comp hy_lim).congr fun _ ↦ rfl
  have hb_lim : Filter.Tendsto b Filter.atTop (nhds 0) :=
    ((Complex.continuous_im.tendsto 0).comp hy_lim).congr fun _ ↦ rfl
  have hs_re_eq : ∀ n : ℕ, ((z n ^ 2 - 1) / (4 * (η n : ℂ))).re =
      (a n ^ 2 - b n ^ 2) / (4 * η n) + a n / (2 * η n) := fun n ↦ by
    have hη := hη_pos n
    have hz_eq : z n ^ 2 - 1 = 2 * y n + y n ^ 2 := by simp [y]; ring
    have h4η : (4 * (η n : ℂ)) = ((4 * η n : ℝ) : ℂ) := by push_cast; rfl
    rw [hz_eq, h4η, Complex.div_ofReal_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero, sq, Complex.mul_re, ← sq, ← sq]
    change (2 * a n + (a n ^ 2 - b n ^ 2)) / (4 * η n) = _
    field_simp [hη.ne']
    ring
  have h_eq22 := tendsto_aux_exp_sum_of_tendsto_one hη_pos hη_lim hz hz_lim
  obtain ⟨aBar, φ, hφ, haBar_lim⟩ :=
    CompactSpace.tendsto_subseq (fun n ↦ ((a n / (2 * η n) : ℝ) : EReal))
  let η' : ℕ → ℝ := η ∘ φ
  let y' : ℕ → ℂ := y ∘ φ
  let a' : ℕ → ℝ := a ∘ φ
  let b' : ℕ → ℝ := b ∘ φ
  let sRe' : ℕ → ℝ := fun k ↦ ((z (φ k) ^ 2 - 1) / (4 * (η' k : ℂ))).re
  have hη'_pos : ∀ k, 0 < η' k := fun k ↦ hη_pos (φ k)
  have ha'_lim : Filter.Tendsto a' Filter.atTop (nhds 0) :=
    ha_lim.comp hφ.tendsto_atTop
  have hb'_lim : Filter.Tendsto b' Filter.atTop (nhds 0) :=
    hb_lim.comp hφ.tendsto_atTop
  have hsRe'_lim : Filter.Tendsto (fun k ↦ ((sRe' k : ℝ) : EReal)) Filter.atTop (nhds rBar) :=
    hs_lim.comp hφ.tendsto_atTop
  have h_eq22' : Filter.Tendsto (fun k ↦
      Complex.exp (y' k / (η' k : ℂ)) +
        ((1 + y' k) / (1 + y' k / 2)) * Complex.exp (-(y' k ^ 2) / (4 * (η' k : ℂ))))
      Filter.atTop (nhds 1) :=
    (h_eq22.comp hφ.tendsto_atTop).congr fun _ ↦ rfl
  induction aBar using EReal.rec with
  | bot =>
    have ha_bot : Filter.Tendsto (fun k ↦ a' k / (2 * η' k)) Filter.atTop Filter.atBot :=
      EReal.tendsto_coe_nhds_bot_iff.mp (haBar_lim.congr fun _ ↦ rfl)
    have hs_bot : Filter.Tendsto sRe' Filter.atTop Filter.atBot := by
      have hhalf : Filter.Tendsto (fun k ↦ (a' k / (2 * η' k)) * (1 / 2 : ℝ))
          Filter.atTop Filter.atBot :=
        ha_bot.atBot_mul_const (by norm_num)
      refine Filter.tendsto_atBot_mono' Filter.atTop ?_ hhalf
      have hev1 : ∀ᶠ k in Filter.atTop, -1 ≤ a' k :=
        ha'_lim.eventually (le_mem_nhds (by norm_num))
      have hev2 : ∀ᶠ k in Filter.atTop, a' k / (2 * η' k) ≤ 0 :=
        ha_bot.eventually (Filter.eventually_le_atBot 0)
      filter_upwards [hev1, hev2] with k hk1 hk2
      have hη := hη'_pos k
      have hs_eq : sRe' k = (a' k ^ 2 - b' k ^ 2) / (4 * η' k) + a' k / (2 * η' k) :=
        hs_re_eq (φ k)
      have hb_le : -b' k ^ 2 / (4 * η' k) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
      have ha_prod : a' k ^ 2 / (4 * η' k) + a' k / (2 * η' k) =
          (a' k / (2 * η' k)) * (1 + a' k / 2) := by
        field_simp [hη.ne']
        ring
      have hle_half : (a' k / (2 * η' k)) * (1 + a' k / 2) ≤ (a' k / (2 * η' k)) * (1 / 2) :=
        mul_le_mul_of_nonpos_left (by linarith) hk2
      calc sRe' k = (a' k ^ 2 / (4 * η' k) + a' k / (2 * η' k)) + -b' k ^ 2 / (4 * η' k) := by
            rw [hs_eq]; ring
        _ ≤ a' k ^ 2 / (4 * η' k) + a' k / (2 * η' k) := by linarith
        _ ≤ (a' k / (2 * η' k)) * (1 / 2) := by rw [ha_prod]; exact hle_half
    have hbot_ereal : Filter.Tendsto (fun k ↦ ((sRe' k : ℝ) : EReal)) Filter.atTop (nhds ⊥) :=
      EReal.tendsto_coe_nhds_bot_iff.mpr hs_bot
    rw [tendsto_nhds_unique hsRe'_lim hbot_ereal]
    exact bot_le
  | top =>
    have ha_top : Filter.Tendsto (fun k ↦ a' k / (2 * η' k)) Filter.atTop Filter.atTop :=
      EReal.tendsto_coe_nhds_top_iff.mp (haBar_lim.congr fun _ ↦ rfl)
    let mult : ℕ → ℝ := fun k ↦
      Real.exp ((a' k ^ 2 - b' k ^ 2) / (4 * η' k) - a' k / (2 * η' k))
    have hexp_atBot : Filter.Tendsto
        (fun k ↦ (a' k ^ 2 - b' k ^ 2) / (4 * η' k) - a' k / (2 * η' k))
        Filter.atTop Filter.atBot := by
      have hhalf : Filter.Tendsto (fun k ↦ -(a' k / (2 * η' k)) * (1 / 2 : ℝ))
          Filter.atTop Filter.atBot :=
        (Filter.tendsto_neg_atTop_atBot.comp ha_top).atBot_mul_const (by norm_num)
      refine Filter.tendsto_atBot_mono' Filter.atTop ?_ hhalf
      have hev1 : ∀ᶠ k in Filter.atTop, a' k ≤ 1 :=
        ha'_lim.eventually (ge_mem_nhds (by norm_num))
      have hev2 : ∀ᶠ k in Filter.atTop, 0 ≤ a' k / (2 * η' k) :=
        ha_top.eventually (Filter.eventually_ge_atTop 0)
      filter_upwards [hev1, hev2] with k hk1 hk2
      have hη := hη'_pos k
      have hb_le : -b' k ^ 2 / (4 * η' k) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
      have ha_prod : a' k ^ 2 / (4 * η' k) - a' k / (2 * η' k) =
          -(a' k / (2 * η' k)) * (1 - a' k / 2) := by
        field_simp [hη.ne']
        ring
      have hle_half : -(a' k / (2 * η' k)) * (1 - a' k / 2) ≤ -(a' k / (2 * η' k)) * (1 / 2) :=
        mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.mpr hk2)
      calc (a' k ^ 2 - b' k ^ 2) / (4 * η' k) - a' k / (2 * η' k)
          = (a' k ^ 2 / (4 * η' k) - a' k / (2 * η' k)) + -b' k ^ 2 / (4 * η' k) := by ring
        _ ≤ a' k ^ 2 / (4 * η' k) - a' k / (2 * η' k) := by linarith
        _ ≤ -(a' k / (2 * η' k)) * (1 / 2) := by rw [ha_prod]; exact hle_half
    have hmult0 : Filter.Tendsto mult Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hexp_atBot
    have hneg_a0 : Filter.Tendsto (fun k ↦ Real.exp (-(a' k / (2 * η' k))))
        Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp ha_top)
    have hq_norm : Filter.Tendsto (fun k ↦ ‖(1 + y' k) / (1 + y' k / 2)‖)
        Filter.atTop (nhds (1 : ℝ)) := by
      have hy' : Filter.Tendsto y' Filter.atTop (nhds 0) :=
        (hy_lim.comp hφ.tendsto_atTop).congr fun _ ↦ rfl
      have hden : Filter.Tendsto (fun k ↦ 1 + y' k / 2) Filter.atTop (nhds (1 : ℂ)) := by
        simpa using tendsto_const_nhds.add (hy'.div_const 2)
      have hnum : Filter.Tendsto (fun k ↦ 1 + y' k) Filter.atTop (nhds (1 : ℂ)) := by
        simpa using tendsto_const_nhds.add hy'
      have hq : Filter.Tendsto (fun k ↦ (1 + y' k) / (1 + y' k / 2))
          Filter.atTop (nhds (1 : ℂ)) := by
        have h := (hnum.div hden one_ne_zero).congr fun _ ↦ rfl
        rwa [div_one] at h
      have hqn := hq.norm
      rwa [norm_one] at hqn
    have hterm2_0 : Filter.Tendsto (fun k ↦
        ‖(mult k : ℂ) * (((1 + y' k) / (1 + y' k / 2)) *
          Complex.exp (-(y' k ^ 2) / (4 * (η' k : ℂ))))‖)
        Filter.atTop (nhds 0) := by
      have hprod_eq : ∀ k : ℕ,
          ‖(mult k : ℂ) * (((1 + y' k) / (1 + y' k / 2)) *
            Complex.exp (-(y' k ^ 2) / (4 * (η' k : ℂ))))‖ =
          ‖(1 + y' k) / (1 + y' k / 2)‖ * Real.exp (-(a' k / (2 * η' k))) := fun k ↦ by
        have hη := hη'_pos k
        have hre : (-(y' k ^ 2) / (4 * (η' k : ℂ))).re = -(a' k ^ 2 - b' k ^ 2) / (4 * η' k) := by
          have h4η : (4 * (η' k : ℂ)) = ((4 * η' k : ℝ) : ℂ) := by push_cast; rfl
          rw [h4η, Complex.div_ofReal_re, Complex.neg_re, sq, Complex.mul_re, ← sq, ← sq]
          rfl
        dsimp only [mult]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
          Complex.norm_exp, hre, mul_left_comm, ← Real.exp_add]
        congr 2
        field_simp [hη.ne']
        ring
      simp_rw [hprod_eq]
      simpa using hq_norm.mul hneg_a0
    have hsum_0 : Filter.Tendsto (fun k ↦
        ‖(mult k : ℂ) * (Complex.exp (y' k / (η' k : ℂ)) +
          ((1 + y' k) / (1 + y' k / 2)) * Complex.exp (-(y' k ^ 2) / (4 * (η' k : ℂ))))‖)
        Filter.atTop (nhds 0) := by
      have h0 := (Complex.continuous_ofReal.tendsto 0).comp hmult0
      simpa using (h0.mul h_eq22').norm
    have hexp_s0 : Filter.Tendsto (fun k ↦ Real.exp (sRe' k)) Filter.atTop (nhds 0) := by
      have hadd := hsum_0.add hterm2_0
      rw [add_zero] at hadd
      refine squeeze_zero (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_) hadd
      have hnorm_first : Real.exp (sRe' k) = ‖(mult k : ℂ) * Complex.exp (y' k / (η' k : ℂ))‖ := by
        have hη := hη'_pos k
        have hre : (y' k / (η' k : ℂ)).re = a' k / η' k := by
          rw [Complex.div_ofReal_re]; rfl
        dsimp only [sRe', mult]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
          Complex.norm_exp, hre, ← Real.exp_add]
        dsimp only [η', a', b', Function.comp_apply]
        rw [hs_re_eq (φ k)]
        congr 1
        field_simp [hη.ne']
        ring
      rw [hnorm_first]
      set U := (mult k : ℂ) * Complex.exp (y' k / (η' k : ℂ))
      set V := (mult k : ℂ) * (((1 + y' k) / (1 + y' k / 2)) *
        Complex.exp (-(y' k ^ 2) / (4 * (η' k : ℂ))))
      have hU : U = (U + V) - V := by ring
      have htri : ‖U‖ ≤ ‖U + V‖ + ‖V‖ := by
        conv_lhs => rw [hU]
        exact norm_sub_le (U + V) V
      have hUV : U + V = (mult k : ℂ) * (Complex.exp (y' k / (η' k : ℂ)) +
          ((1 + y' k) / (1 + y' k / 2)) * Complex.exp (-(y' k ^ 2) / (4 * (η' k : ℂ)))) := by
        simp only [U, V]; ring
      rwa [hUV] at htri
    have hs_bot : Filter.Tendsto sRe' Filter.atTop Filter.atBot := by
      have h := Real.tendsto_log_nhdsGT_zero.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hexp_s0, Filter.Eventually.of_forall fun k ↦ Real.exp_pos _⟩)
      exact h.congr fun k ↦ by dsimp only [Function.comp_apply]; exact Real.log_exp (sRe' k)
    have hbot_ereal : Filter.Tendsto (fun k ↦ ((sRe' k : ℝ) : EReal)) Filter.atTop (nhds ⊥) :=
      EReal.tendsto_coe_nhds_bot_iff.mpr hs_bot
    rw [tendsto_nhds_unique hsRe'_lim hbot_ereal]
    exact bot_le
  | coe a₀ =>
    have ha2η_lim : Filter.Tendsto (fun k ↦ a' k / (2 * η' k)) Filter.atTop (nhds a₀) :=
      EReal.tendsto_coe.mp (haBar_lim.congr fun _ ↦ rfl)
    have ha_sq_lim : Filter.Tendsto (fun k ↦ a' k ^ 2 / (4 * η' k)) Filter.atTop (nhds 0) := by
      have hprod := (ha'_lim.div_const 2).mul ha2η_lim
      rw [zero_div, zero_mul] at hprod
      refine hprod.congr fun k ↦ ?_
      ring
    have hab_lim : Filter.Tendsto (fun k ↦ a' k * b' k / (2 * η' k)) Filter.atTop (nhds 0) := by
      have hprod := hb'_lim.mul ha2η_lim
      rw [zero_mul] at hprod
      refine hprod.congr fun k ↦ ?_
      ring
    let w : ℕ → ℂ := fun k ↦
      ((1 + y' k) / (1 + y' k / 2)) *
        Complex.exp (-((a' k ^ 2 / (4 * η' k) : ℝ) : ℂ) -
          Complex.I * ((a' k * b' k / (2 * η' k) : ℝ) : ℂ))
    have hw_lim : Filter.Tendsto w Filter.atTop (nhds (1 : ℂ)) := by
      have hy' : Filter.Tendsto y' Filter.atTop (nhds 0) :=
        (hy_lim.comp hφ.tendsto_atTop).congr fun _ ↦ rfl
      have hden : Filter.Tendsto (fun k ↦ 1 + y' k / 2) Filter.atTop (nhds (1 : ℂ)) := by
        simpa using tendsto_const_nhds.add (hy'.div_const 2)
      have hnum : Filter.Tendsto (fun k ↦ 1 + y' k) Filter.atTop (nhds (1 : ℂ)) := by
        simpa using tendsto_const_nhds.add hy'
      have hq : Filter.Tendsto (fun k ↦ (1 + y' k) / (1 + y' k / 2)) Filter.atTop (nhds 1) := by
        have h := (hnum.div hden one_ne_zero).congr fun _ ↦ rfl
        rwa [div_one] at h
      have harg : Filter.Tendsto (fun k ↦
          -((a' k ^ 2 / (4 * η' k) : ℝ) : ℂ) -
            Complex.I * ((a' k * b' k / (2 * η' k) : ℝ) : ℂ))
          Filter.atTop (nhds (0 : ℂ)) := by
        have h1 := (Complex.continuous_ofReal.tendsto 0).comp ha_sq_lim
        have h2 := (Complex.continuous_ofReal.tendsto 0).comp hab_lim
        simpa using h1.neg.sub (tendsto_const_nhds.mul h2)
      simpa [w] using hq.mul (Complex.continuous_exp.tendsto 0 |>.comp harg)
    have hsplit_exp : ∀ k : ℕ,
        Complex.exp (y' k / (η' k : ℂ)) +
          ((1 + y' k) / (1 + y' k / 2)) * Complex.exp (-(y' k ^ 2) / (4 * (η' k : ℂ))) =
        ((Real.exp (a' k / η' k) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((b' k / η' k : ℝ) : ℂ)) +
          w k * ((Real.exp (b' k ^ 2 / (4 * η' k)) : ℝ) : ℂ) := fun k ↦ by
      have hη := hη'_pos k
      have hy_decomp : y' k = (a' k : ℂ) + Complex.I * (b' k : ℂ) := by
        exact Complex.ext (by simp [a', b', a, b, y']) (by simp [a', b', a, b, y'])
      have harg_y : y' k / (η' k : ℂ) =
          ((a' k / η' k : ℝ) : ℂ) + Complex.I * ((b' k / η' k : ℝ) : ℂ) := by
        rw [hy_decomp]
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hη.ne']
      have harg_y2 : -(y' k ^ 2) / (4 * (η' k : ℂ)) =
          (-((a' k ^ 2 / (4 * η' k) : ℝ) : ℂ) -
            Complex.I * ((a' k * b' k / (2 * η' k) : ℝ) : ℂ)) +
            ((b' k ^ 2 / (4 * η' k) : ℝ) : ℂ) := by
        rw [hy_decomp]
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hη.ne']
        ring_nf
        rw [Complex.I_sq]
        ring
      rw [harg_y, Complex.exp_add, Complex.ofReal_exp, harg_y2, Complex.exp_add,
        Complex.ofReal_exp]
      dsimp only [w]
      ring
    have hlim_split : Filter.Tendsto (fun k ↦
        ((Real.exp (a' k / η' k) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((b' k / η' k : ℝ) : ℂ)) +
          w k * ((Real.exp (b' k ^ 2 / (4 * η' k)) : ℝ) : ℂ))
        Filter.atTop (nhds 1) := h_eq22'.congr fun k ↦ (hsplit_exp k)
    have ha_exp_lim : Filter.Tendsto (fun k ↦ Real.exp (a' k / η' k))
        Filter.atTop (nhds (Real.exp (2 * a₀))) := by
      have h2a : Filter.Tendsto (fun k ↦ a' k / η' k) Filter.atTop (nhds (2 * a₀)) := by
        have h := ha2η_lim.const_mul 2
        refine h.congr fun k ↦ ?_
        ring
      exact (Real.continuous_exp.tendsto (2 * a₀)).comp h2a
    have hre_split : Filter.Tendsto (fun k ↦
        Real.exp (a' k / η' k) * Real.cos (b' k / η' k) +
          (w k).re * Real.exp (b' k ^ 2 / (4 * η' k)))
        Filter.atTop (nhds 1) := by
      have hre := (Complex.continuous_re.tendsto 1).comp hlim_split
      refine hre.congr fun k ↦ ?_
      simp only [Function.comp_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, mul_zero, sub_zero]
      have hcos : (Complex.exp (Complex.I * ((b' k / η' k : ℝ) : ℂ))).re =
          Real.cos (b' k / η' k) := by
        rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
      rw [hcos]
    have hbdd_b : ∃ C : ℝ, ∀ k : ℕ, Real.exp (b' k ^ 2 / (4 * η' k)) ≤ C := by
      have hev_w : ∀ᶠ k in Filter.atTop, 1 / 2 ≤ (w k).re :=
        ((Complex.continuous_re.tendsto 1).comp hw_lim).eventually (le_mem_nhds (by norm_num))
      have hev_a : ∀ᶠ k in Filter.atTop, Real.exp (a' k / η' k) ≤ Real.exp (2 * a₀) + 1 :=
        ha_exp_lim.eventually (ge_mem_nhds (by linarith))
      have hev_s : ∀ᶠ k in Filter.atTop,
          Real.exp (a' k / η' k) * Real.cos (b' k / η' k) +
            (w k).re * Real.exp (b' k ^ 2 / (4 * η' k)) ≤ 2 :=
        hre_split.eventually (ge_mem_nhds (by norm_num))
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hev_w.and (hev_a.and hev_s))
      let M : ℝ := max (2 * (2 + Real.exp (2 * a₀) + 1))
        ((Finset.range (K + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩
          fun k ↦ Real.exp (b' k ^ 2 / (4 * η' k)))
      refine ⟨M, fun k ↦ ?_⟩
      rcases le_or_gt K k with hk | hk
      · obtain ⟨hwk, hak, hsk⟩ := hK k hk
        have hcos_ge : -1 ≤ Real.cos (b' k / η' k) := Real.neg_one_le_cos _
        have hterm1 : -(Real.exp (2 * a₀) + 1) ≤
            Real.exp (a' k / η' k) * Real.cos (b' k / η' k) := by
          have h1 : -Real.exp (a' k / η' k) ≤ Real.exp (a' k / η' k) * Real.cos (b' k / η' k) := by
            nlinarith [Real.exp_pos (a' k / η' k)]
          linarith
        have hterm2 : 1 / 2 * Real.exp (b' k ^ 2 / (4 * η' k)) ≤
            (w k).re * Real.exp (b' k ^ 2 / (4 * η' k)) :=
          mul_le_mul_of_nonneg_right hwk (Real.exp_pos _).le
        have hbound : Real.exp (b' k ^ 2 / (4 * η' k)) ≤ 2 * (2 + Real.exp (2 * a₀) + 1) := by
          linarith
        exact hbound.trans (le_max_left _ _)
      · exact (Finset.le_sup' (fun j ↦ Real.exp (b' j ^ 2 / (4 * η' j)))
          (Finset.mem_range.mpr (Nat.lt_succ_of_lt hk))).trans (le_max_right _ _)
    obtain ⟨C, hC⟩ := hbdd_b
    have hcorr_0 : Filter.Tendsto (fun k ↦
        (w k - 1) * ((Real.exp (b' k ^ 2 / (4 * η' k)) : ℝ) : ℂ))
        Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hwnorm : Filter.Tendsto (fun k ↦ ‖w k - 1‖ * |C|) Filter.atTop (nhds 0) := by
        have hw0 : Filter.Tendsto (fun k ↦ ‖w k - 1‖) Filter.atTop (nhds 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mp (by simpa using hw_lim.sub_const 1)
        simpa using hw0.mul_const |C|
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hwnorm
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left ((hC k).trans (le_abs_self C)) (norm_nonneg _)
    have hlim_clean : Filter.Tendsto (fun k ↦
        ((Real.exp (a' k / η' k) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((b' k / η' k : ℝ) : ℂ)) +
          ((Real.exp (b' k ^ 2 / (4 * η' k)) : ℝ) : ℂ))
        Filter.atTop (nhds 1) := by
      have h := hlim_split.sub hcorr_0
      rw [sub_zero] at h
      refine h.congr fun k ↦ ?_
      ring
    have him_sin0 : Filter.Tendsto (fun k ↦ Real.exp (a' k / η' k) * Real.sin (b' k / η' k))
        Filter.atTop (nhds 0) := by
      have him := (Complex.continuous_im.tendsto 1).comp hlim_clean
      simp only [Complex.one_im] at him
      refine him.congr fun k ↦ ?_
      simp only [Function.comp_apply, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      have hsin : (Complex.exp (Complex.I * ((b' k / η' k : ℝ) : ℂ))).im =
          Real.sin (b' k / η' k) := by
        rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
      rw [hsin]
    have hsin0 : Filter.Tendsto (fun k ↦ Real.sin (b' k / η' k)) Filter.atTop (nhds 0) := by
      have hdiv := him_sin0.div ha_exp_lim (Real.exp_ne_zero _)
      rw [zero_div] at hdiv
      refine hdiv.congr fun k ↦ ?_
      dsimp only [Pi.div_apply]
      rw [mul_div_cancel_left₀ _ (Real.exp_ne_zero _)]
    have hcos_sq : Filter.Tendsto (fun k ↦ Real.cos (b' k / η' k) ^ 2)
        Filter.atTop (nhds 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hsin0.pow 2)
      rw [show (1 : ℝ) - 0 ^ 2 = 1 by norm_num] at h
      refine h.congr fun k ↦ ?_
      linarith [Real.sin_sq_add_cos_sq (b' k / η' k)]
    have hre_clean : Filter.Tendsto (fun k ↦
        Real.exp (a' k / η' k) * Real.cos (b' k / η' k) + Real.exp (b' k ^ 2 / (4 * η' k)))
        Filter.atTop (nhds 1) := by
      have hre := (Complex.continuous_re.tendsto 1).comp hlim_clean
      simp only [Complex.one_re] at hre
      refine hre.congr fun k ↦ ?_
      simp only [Function.comp_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have hcos : (Complex.exp (Complex.I * ((b' k / η' k : ℝ) : ℂ))).re =
          Real.cos (b' k / η' k) := by
        rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
      rw [hcos]
    have hcos_neg_one : Filter.Tendsto (fun k ↦ Real.cos (b' k / η' k))
        Filter.atTop (nhds (-1)) := by
      have hprod_le : ∀ᶠ k in Filter.atTop,
          Real.exp (a' k / η' k) * Real.cos (b' k / η' k) < Real.exp (2 * a₀) / 4 := by
        filter_upwards [hre_clean.eventually (gt_mem_nhds (by linarith [Real.exp_pos (2 * a₀)] :
          (1 : ℝ) < 1 + Real.exp (2 * a₀) / 4))] with k hk
        have hexp_ge : 1 ≤ Real.exp (b' k ^ 2 / (4 * η' k)) :=
          Real.one_le_exp (div_nonneg (sq_nonneg _) (by positivity [hη'_pos k]))
        linarith
      have ha_half : ∀ᶠ k in Filter.atTop, Real.exp (2 * a₀) / 2 < Real.exp (a' k / η' k) :=
        ha_exp_lim.eventually (lt_mem_nhds (by linarith [Real.exp_pos (2 * a₀)]))
      have hcos_lt : ∀ᶠ k in Filter.atTop, Real.cos (b' k / η' k) < 1 / 2 := by
        filter_upwards [hprod_le, ha_half] with k hpk hak
        have hpos := Real.exp_pos (2 * a₀)
        nlinarith
      have hcos_neg : ∀ᶠ k in Filter.atTop, Real.cos (b' k / η' k) < 0 := by
        have hsq_gt : ∀ᶠ k in Filter.atTop, 1 / 4 < Real.cos (b' k / η' k) ^ 2 :=
          hcos_sq.eventually (lt_mem_nhds (by norm_num))
        filter_upwards [hcos_lt, hsq_gt] with k hlt hsq
        nlinarith
      have hsqrt_lim : Filter.Tendsto (fun k ↦ -Real.sqrt (Real.cos (b' k / η' k) ^ 2))
          Filter.atTop (nhds (-1)) := by
        simpa using ((Real.continuous_sqrt.tendsto 1).comp hcos_sq).neg
      refine hsqrt_lim.congr' ?_
      filter_upwards [hcos_neg] with k hneg
      rw [Real.sqrt_sq_eq_abs, abs_of_neg hneg, neg_neg]
    have hb_exp_lim : Filter.Tendsto (fun k ↦ Real.exp (b' k ^ 2 / (4 * η' k)))
        Filter.atTop (nhds (1 + Real.exp (2 * a₀))) := by
      have h := hre_clean.sub (ha_exp_lim.mul hcos_neg_one)
      rw [show (1 : ℝ) - Real.exp (2 * a₀) * (-1) = 1 + Real.exp (2 * a₀) by ring] at h
      refine h.congr fun k ↦ ?_
      ring
    have hexp_neg_s_lim : Filter.Tendsto (fun k ↦ Real.exp (-sRe' k))
        Filter.atTop (nhds (Real.exp (-a₀) + Real.exp a₀)) := by
      have ha_sq_neg : Filter.Tendsto (fun k ↦ -(a' k ^ 2 / (4 * η' k)))
          Filter.atTop (nhds 0) := by
        simpa using ha_sq_lim.neg
      have h1 : Filter.Tendsto (fun k ↦ Real.exp (-(a' k ^ 2 / (4 * η' k))))
          Filter.atTop (nhds 1) := by
        have h := ((Real.continuous_exp.tendsto 0).comp ha_sq_neg).congr fun _ ↦ rfl
        rwa [Real.exp_zero] at h
      have h2 : Filter.Tendsto (fun k ↦ Real.exp (-(a' k / (2 * η' k))))
          Filter.atTop (nhds (Real.exp (-a₀))) :=
        ((Real.continuous_exp.tendsto (-a₀)).comp ha2η_lim.neg).congr fun _ ↦ rfl
      have hprod := (hb_exp_lim.mul h1).mul h2
      have hlim_eq : (1 + Real.exp (2 * a₀)) * 1 * Real.exp (-a₀) =
          Real.exp (-a₀) + Real.exp a₀ := by
        calc (1 + Real.exp (2 * a₀)) * 1 * Real.exp (-a₀)
            = Real.exp (-a₀) + Real.exp (2 * a₀) * Real.exp (-a₀) := by ring
          _ = Real.exp (-a₀) + Real.exp (2 * a₀ + -a₀) := by rw [← Real.exp_add]
          _ = Real.exp (-a₀) + Real.exp a₀ := by congr 1; ring
      rw [hlim_eq] at hprod
      refine hprod.congr fun k ↦ ?_
      dsimp only [sRe', η', a', b', Function.comp_apply]
      rw [← Real.exp_add, ← Real.exp_add, hs_re_eq (φ k)]
      congr 1
      ring
    have hsum_ge_two : 2 ≤ Real.exp (-a₀) + Real.exp a₀ := by
      have hsq : 0 ≤ (Real.exp a₀ - 1) ^ 2 := sq_nonneg _
      have hmul : Real.exp (2 * a₀) + 1 = Real.exp a₀ * (Real.exp (-a₀) + Real.exp a₀) := by
        rw [mul_add, ← Real.exp_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero, two_mul,
          add_comm]
      have hpow : Real.exp (2 * a₀) = Real.exp a₀ ^ 2 := by rw [two_mul, Real.exp_add, sq]
      have hexp_pos := Real.exp_pos a₀
      nlinarith
    have hsRe'_real : Filter.Tendsto sRe' Filter.atTop
        (nhds (-Real.log (Real.exp (-a₀) + Real.exp a₀))) := by
      have hne : Real.exp (-a₀) + Real.exp a₀ ≠ 0 := by linarith
      have hlog := (Real.continuousAt_log hne).tendsto.comp hexp_neg_s_lim
      have hlog_neg := hlog.neg
      refine hlog_neg.congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      rw [Real.log_exp, neg_neg]
    have hreal_le : -Real.log (Real.exp (-a₀) + Real.exp a₀) ≤ -Real.log 2 :=
      neg_le_neg (Real.log_le_log (by norm_num) hsum_ge_two)
    have hcoe_lim : Filter.Tendsto (fun k ↦ ((sRe' k : ℝ) : EReal)) Filter.atTop
        (nhds ((-Real.log (Real.exp (-a₀) + Real.exp a₀) : ℝ) : EReal)) :=
      EReal.tendsto_coe.mpr hsRe'_real
    rw [tendsto_nhds_unique hsRe'_lim hcoe_lim]
    exact EReal.coe_le_coe_iff.mpr hreal_le

/-!
### Lemma 2, Theorem 1, and Conjecture 1
-/

/-- **Lemma 2 — extended-real cluster-point form**: along any positive
viscosity sequence $\eta_n \to 0^+$ and any associated sequence $s_n \in \mathcal{S}_{\eta_n}$,
every cluster point $\bar{r} \in [-\infty, +\infty]$ of $(\mathrm{Re}\,s_n)_{n \in \mathbb{N}}$
satisfies $\bar{r} \le -\ln 2$. -/
theorem ereal_re_le_neg_log_two_of_mapClusterPt_unperturbedSpectrum {η : ℕ → ℝ}
    (hη_pos : ∀ n, 0 < η n) (hη_lim : Filter.Tendsto η Filter.atTop (nhds 0))
    {s : ℕ → ℂ} (hs : ∀ n, s n ∈ unperturbedSpectrum (η n)) {rBar : EReal}
    (hcluster : MapClusterPt rBar Filter.atTop (fun n ↦ (((s n).re : ℝ) : EReal))) :
    rBar ≤ ((-Real.log 2 : ℝ) : EReal) := by
  obtain ⟨φ₀, hφ₀, hs_sub₀⟩ := hcluster.tendsto_subseq
  have hev_eta : ∀ᶠ k in Filter.atTop, η (φ₀ k) ≤ 1 / 12 :=
    (hη_lim.comp hφ₀.tendsto_atTop).eventually (ge_mem_nhds (by norm_num))
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev_eta
  let φ : ℕ → ℕ := fun k ↦ φ₀ (K + k)
  have hφ : StrictMono φ := fun a b hab ↦ hφ₀ (by omega)
  let η₁ : ℕ → ℝ := η ∘ φ
  let s₁ : ℕ → ℂ := s ∘ φ
  let z₁ : ℕ → ℂ := fun k ↦ cSqrt (viscousDisc (η₁ k) 0 (s₁ k))
  have hη₁_pos : ∀ k, 0 < η₁ k := fun k ↦ hη_pos (φ k)
  have hη₁_le : ∀ k, η₁ k ≤ 1 / 12 := fun k ↦ hK (K + k) (Nat.le_add_right K k)
  have hη₁_lim : Filter.Tendsto η₁ Filter.atTop (nhds 0) :=
    hη_lim.comp hφ.tendsto_atTop
  have hz₁_mem : ∀ k, z₁ k ∈ nonzeroAuxRoots (η₁ k) := fun k ↦
    cSqrt_viscousDisc_mem_nonzeroAuxRoots_of_mem_unperturbedSpectrum
      (hη₁_pos k) (hη₁_le k) (hs (φ k))
  have hs₁_lim : Filter.Tendsto (fun k ↦ (((s₁ k).re : ℝ) : EReal)) Filter.atTop (nhds rBar) :=
    hs_sub₀.comp (StrictMono.tendsto_atTop (fun a b hab ↦ by omega))
  have hs₁_eq : ∀ k, s₁ k = (z₁ k ^ 2 - 1) / (4 * (η₁ k : ℂ)) := fun k ↦ by
    have hηc : (η₁ k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hη₁_pos k).ne'
    dsimp only [z₁]
    rw [sq_cSqrt, viscousDisc_zero_eps]
    field_simp [hηc]
    ring
  obtain ⟨qBar, ψ, hψ, hqBar_lim⟩ :=
    CompactSpace.tendsto_subseq (fun k ↦ (((z₁ k ^ 2).re : ℝ) : EReal))
  have hqBar_le : qBar ≤ 1 :=
    ereal_re_sq_le_one_of_tendsto_subseq_nonzeroAuxRoots hη₁_pos hη₁_lim hz₁_mem hψ hqBar_lim
  rcases hqBar_le.lt_or_eq with hq_lt | rfl
  · obtain ⟨c, hc_pos, hc_lt⟩ : ∃ c : ℝ, 0 < c ∧ qBar < ((1 - c : ℝ) : EReal) := by
      induction qBar using EReal.rec with
      | bot => exact ⟨1 / 2, by norm_num, EReal.bot_lt_coe _⟩
      | coe x =>
        have hx : x < 1 := EReal.coe_lt_coe_iff.mp hq_lt
        exact ⟨(1 - x) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      | top => exact absurd hq_lt (not_lt_of_ge le_top)
    have hev_z : ∀ᶠ m in Filter.atTop, (z₁ (ψ m) ^ 2).re < 1 - c := by
      have h := hqBar_lim.eventually (gt_mem_nhds hc_lt)
      filter_upwards [h] with m hm
      exact EReal.coe_lt_coe_iff.mp hm
    have hinv_atTop : Filter.Tendsto (fun m ↦ -c / (4 * η₁ (ψ m))) Filter.atTop Filter.atBot := by
      have hηψ_lim : Filter.Tendsto (fun m ↦ η₁ (ψ m)) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
        tendsto_nhdsWithin_iff.mpr ⟨hη₁_lim.comp hψ.tendsto_atTop,
          Filter.Eventually.of_forall fun m ↦ hη₁_pos (ψ m)⟩
      have hdiv : Filter.Tendsto (fun m ↦ -(η₁ (ψ m))⁻¹ * (c / 4)) Filter.atTop Filter.atBot :=
        (Filter.tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.comp hηψ_lim)).atBot_mul_const
          (by positivity)
      refine hdiv.congr fun m ↦ ?_
      ring
    have hs_bot : Filter.Tendsto (fun m ↦ (s₁ (ψ m)).re) Filter.atTop Filter.atBot := by
      refine Filter.tendsto_atBot_mono' Filter.atTop ?_ hinv_atTop
      filter_upwards [hev_z] with m hm
      have hη := hη₁_pos (ψ m)
      have hre : (s₁ (ψ m)).re = ((z₁ (ψ m) ^ 2).re - 1) / (4 * η₁ (ψ m)) := by
        rw [hs₁_eq (ψ m)]
        have h4η : (4 * (η₁ (ψ m) : ℂ)) = ((4 * η₁ (ψ m) : ℝ) : ℂ) := by push_cast; rfl
        rw [h4η, Complex.div_ofReal_re, Complex.sub_re, Complex.one_re]
      rw [hre]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hs_bot_ereal :
        Filter.Tendsto (fun m ↦ (((s₁ (ψ m)).re : ℝ) : EReal)) Filter.atTop (nhds ⊥) :=
      EReal.tendsto_coe_nhds_bot_iff.mpr hs_bot
    have hs_rBar :
        Filter.Tendsto (fun m ↦ (((s₁ (ψ m)).re : ℝ) : EReal)) Filter.atTop (nhds rBar) :=
      hs₁_lim.comp hψ.tendsto_atTop
    rw [tendsto_nhds_unique hs_rBar hs_bot_ereal]
    exact bot_le
  · have hq_real : Filter.Tendsto (fun m ↦ (z₁ (ψ m) ^ 2).re) Filter.atTop (nhds 1) :=
      EReal.tendsto_coe.mp hqBar_lim
    have hev_re_ge : ∀ᶠ m in Filter.atTop, 3 / 4 ≤ (z₁ (ψ m) ^ 2).re :=
      hq_real.eventually (le_mem_nhds (by norm_num))
    have hev_eta48 : ∀ᶠ m in Filter.atTop, η₁ (ψ m) < 1 / 48 :=
      (hη₁_lim.comp hψ.tendsto_atTop).eventually (gt_mem_nhds (by norm_num))
    have hev_ball : ∀ᶠ m in Filter.atTop, z₁ (ψ m) ∈ Metric.closedBall (0 : ℂ) 2 := by
      filter_upwards [hev_re_ge, hev_eta48] with m hm_sq hm_η
      have habs := abs_re_lt_one_add_of_re_sq_ge_of_mem_nonzeroAuxRoots (δ := 1 / 2)
        (hη₁_pos (ψ m)) (by linarith) (hz₁_mem (ψ m)) (by linarith)
      have hre2 : (z₁ (ψ m)).re ^ 2 ≤ 9 / 4 := by
        have hsq : |(z₁ (ψ m)).re| ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg (z₁ (ψ m)).re]
        rw [sq_abs] at hsq
        linarith
      have hdiff : (z₁ (ψ m) ^ 2).re = (z₁ (ψ m)).re ^ 2 - (z₁ (ψ m)).im ^ 2 := by
        rw [sq, Complex.mul_re, ← sq, ← sq]
      have him2 : (z₁ (ψ m)).im ^ 2 ≤ 3 / 2 := by linarith
      have hnorm_sq : ‖z₁ (ψ m)‖ ^ 2 ≤ 4 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
        linarith
      rw [Metric.mem_closedBall, dist_zero_right]
      nlinarith [norm_nonneg (z₁ (ψ m))]
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hev_ball
    let τ : ℕ → ℕ := fun k ↦ ψ (M₀ + k)
    have hτ : StrictMono τ := fun a b hab ↦ hψ (by omega)
    have hball_all : ∀ k : ℕ, z₁ (τ k) ∈ Metric.closedBall (0 : ℂ) 2 := fun k ↦
      hM₀ (M₀ + k) (Nat.le_add_right M₀ k)
    obtain ⟨zBar, _, χ, hχ, hzBar_lim⟩ :=
      (isCompact_closedBall (0 : ℂ) 2).tendsto_subseq hball_all
    have hcomp_strict : StrictMono (τ ∘ χ) := hτ.comp hχ
    have hsq_lim : Filter.Tendsto (fun k ↦ (z₁ (τ (χ k)) ^ 2).re) Filter.atTop (nhds 1) :=
      hq_real.comp (StrictMono.tendsto_atTop (fun a b hab ↦ by
        have h := hχ hab; omega))
    have hzBar_sq_re : (zBar ^ 2).re = 1 := by
      have h1 : Filter.Tendsto (fun k ↦ (z₁ (τ (χ k)) ^ 2).re) Filter.atTop
          (nhds ((zBar ^ 2).re)) :=
        (Complex.continuous_re.comp (continuous_pow 2)).continuousAt.tendsto.comp hzBar_lim
      exact tendsto_nhds_unique h1 hsq_lim
    have hzBar_cases : zBar = 1 ∨ zBar = -1 :=
      eq_one_or_eq_neg_one_of_tendsto_subseq_nonzeroAuxRoots hη₁_pos hη₁_lim hz₁_mem
        hcomp_strict hzBar_lim hzBar_sq_re
    let η₂ : ℕ → ℝ := fun k ↦ η₁ (τ (χ k))
    let z₂ : ℕ → ℂ := fun k ↦ if zBar = 1 then z₁ (τ (χ k)) else -z₁ (τ (χ k))
    have hη₂_pos : ∀ k, 0 < η₂ k := fun k ↦ hη₁_pos (τ (χ k))
    have hη₂_lim : Filter.Tendsto η₂ Filter.atTop (nhds 0) :=
      hη₁_lim.comp hcomp_strict.tendsto_atTop
    have hz₂_mem : ∀ k, z₂ k ∈ nonzeroAuxRoots (η₂ k) := fun k ↦ by
      dsimp only [z₂]
      split_ifs
      · exact hz₁_mem (τ (χ k))
      · exact neg_mem_nonzeroAuxRoots_iff.mpr (hz₁_mem (τ (χ k)))
    have hz₂_lim : Filter.Tendsto z₂ Filter.atTop (nhds 1) := by
      dsimp only [z₂]
      split_ifs with h1
      · rw [h1] at hzBar_lim
        exact hzBar_lim.congr fun _ ↦ rfl
      · have hm1 : zBar = -1 := hzBar_cases.resolve_left h1
        rw [hm1] at hzBar_lim
        have hneg : Filter.Tendsto (fun k ↦ -z₁ (τ (χ k))) Filter.atTop (nhds (-(-1 : ℂ))) :=
          hzBar_lim.neg.congr fun _ ↦ rfl
        rwa [neg_neg] at hneg
    have hs₂_lim : Filter.Tendsto
        (fun k ↦ ((((z₂ k ^ 2 - 1) / (4 * (η₂ k : ℂ))).re : ℝ) : EReal))
        Filter.atTop (nhds rBar) := by
      have hs_sub := hs₁_lim.comp hcomp_strict.tendsto_atTop
      refine hs_sub.congr fun k ↦ ?_
      have hz2_sq : z₂ k ^ 2 = z₁ (τ (χ k)) ^ 2 := by
        dsimp only [z₂]
        split_ifs <;> simp
      rw [hz2_sq, ← hs₁_eq (τ (χ k))]
      rfl
    exact ereal_re_le_neg_log_two_of_tendsto_one hη₂_pos hη₂_lim hz₂_mem hz₂_lim hs₂_lim

private lemma mapClusterPt_of_strictMono_tendsto {α : Type*} [TopologicalSpace α]
    {f : ℕ → α} {φ : ℕ → ℕ} (hφ : StrictMono φ) {x : α}
    (hlim : Filter.Tendsto (fun k ↦ f (φ k)) Filter.atTop (nhds x)) :
    MapClusterPt x Filter.atTop f := by
  rw [mapClusterPt_iff_frequently]
  intro s hs
  rw [Filter.frequently_atTop]
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hlim.eventually_mem hs)
  intro N
  exact ⟨φ (max N K), (le_max_left N K).trans (hφ.id_le _), hK (max N K) (le_max_right N K)⟩

/-- Subsequence form of `ereal_re_le_neg_log_two_of_mapClusterPt_unperturbedSpectrum`. -/
theorem ereal_re_le_neg_log_two_of_tendsto_subseq_unperturbedSpectrum {η : ℕ → ℝ}
    (hη_pos : ∀ n, 0 < η n) (hη_lim : Filter.Tendsto η Filter.atTop (nhds 0))
    {s : ℕ → ℂ} (hs : ∀ n, s n ∈ unperturbedSpectrum (η n)) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {rBar : EReal}
    (hlim : Filter.Tendsto (fun k ↦ (((s (φ k)).re : ℝ) : EReal)) Filter.atTop (nhds rBar)) :
    rBar ≤ ((-Real.log 2 : ℝ) : EReal) :=
  ereal_re_le_neg_log_two_of_mapClusterPt_unperturbedSpectrum hη_pos hη_lim hs
    (mapClusterPt_of_strictMono_tendsto hφ hlim)

/-- **Lemma 2 — real-part subsequence form**: along any positive viscosity
sequence $\eta_n \to 0^+$ and any associated sequence $s_n \in \mathcal{S}_{\eta_n}$, every
convergent subsequence $(\mathrm{Re}\,s_{\varphi(k)})_{k \in \mathbb{N}}$ with real limit
$\bar{r} \in \mathbb{R}$ satisfies $\bar{r} \le -\ln 2$. -/
theorem re_le_neg_log_two_of_tendsto_subseq_re_unperturbedSpectrum {η : ℕ → ℝ}
    (hη_pos : ∀ n, 0 < η n) (hη_lim : Filter.Tendsto η Filter.atTop (nhds 0))
    {s : ℕ → ℂ} (hs : ∀ n, s n ∈ unperturbedSpectrum (η n)) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {rBar : ℝ} (hlim : Filter.Tendsto (fun k ↦ (s (φ k)).re) Filter.atTop (nhds rBar)) :
    rBar ≤ -Real.log 2 :=
  EReal.coe_le_coe_iff.mp
    (ereal_re_le_neg_log_two_of_tendsto_subseq_unperturbedSpectrum hη_pos hη_lim hs hφ
      (EReal.tendsto_coe.mpr hlim))

/-- **Lemma 2 — real-part cluster-point form**: along any positive viscosity
sequence $\eta_n \to 0^+$ and any associated sequence $s_n \in \mathcal{S}_{\eta_n}$, every real
adherent point $\bar{r} \in \mathbb{R}$ of $(\mathrm{Re}\,s_n)_{n \in \mathbb{N}}$ satisfies
$\bar{r} \le -\ln 2$. -/
theorem re_le_neg_log_two_of_mapClusterPt_re_unperturbedSpectrum {η : ℕ → ℝ}
    (hη_pos : ∀ n, 0 < η n) (hη_lim : Filter.Tendsto η Filter.atTop (nhds 0))
    {s : ℕ → ℂ} (hs : ∀ n, s n ∈ unperturbedSpectrum (η n)) {rBar : ℝ}
    (hcluster : MapClusterPt rBar Filter.atTop (fun n ↦ (s n).re)) :
    rBar ≤ -Real.log 2 := by
  obtain ⟨φ, hφ, hlim⟩ := hcluster.tendsto_subseq
  exact re_le_neg_log_two_of_tendsto_subseq_re_unperturbedSpectrum hη_pos hη_lim hs hφ hlim

/-- Along any positive viscosity sequence $\eta_n \to 0^+$ and any associated spectral sequence
$s_n \in \mathcal{S}_{\eta_n}$, no subsequence $(s_{\varphi(k)})$ can converge to a finite
complex limit $\bar{s} \in \mathbb{C}$ (as every eigenvalue sequence escapes to
$\mathrm{Im}\,s_n \to \pm\infty$ or $\mathrm{Re}\,s_n \to -\infty$). -/
theorem not_tendsto_subseq_unperturbedSpectrum {η : ℕ → ℝ}
    (hη_pos : ∀ n, 0 < η n) (hη_lim : Filter.Tendsto η Filter.atTop (nhds 0))
    {s : ℕ → ℂ} (hs : ∀ n, s n ∈ unperturbedSpectrum (η n)) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (sBar : ℂ) :
    ¬ Filter.Tendsto (s ∘ φ) Filter.atTop (nhds sBar) := by
  intro hlim
  let η' : ℕ → ℝ := η ∘ φ
  let s' : ℕ → ℂ := s ∘ φ
  let z : ℕ → ℂ := fun k ↦ cSqrt (viscousDisc (η' k) 0 (s' k))
  have hη'_pos : ∀ k, 0 < η' k := fun k ↦ hη_pos (φ k)
  have hη'_lim : Filter.Tendsto η' Filter.atTop (nhds 0) :=
    hη_lim.comp hφ.tendsto_atTop
  have hη'_c : Filter.Tendsto (fun k ↦ (η' k : ℂ)) Filter.atTop (nhds 0) :=
    ((Complex.continuous_ofReal.tendsto 0).comp hη'_lim).congr fun _ ↦ rfl
  have hdisc_lim : Filter.Tendsto (fun k ↦ viscousDisc (η' k) 0 (s' k))
      Filter.atTop (nhds (1 : ℂ)) := by
    have h := (tendsto_const_nhds (x := (1 : ℂ))).add
      (((tendsto_const_nhds (x := (4 : ℂ))).mul hη'_c).mul hlim)
    simp only [viscousDisc_zero_eps]
    simpa only [mul_zero, zero_mul, add_zero] using h
  have hz_lim : Filter.Tendsto z Filter.atTop (nhds (1 : ℂ)) := by
    have h1_slit : (1 : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num))
    have h := (continuousAt_cSqrt h1_slit).tendsto.comp hdisc_lim
    rwa [cSqrt_one] at h
  have hl2_eq : ∀ k : ℕ, -viscousLambda2 (η' k) 0 (s' k) = 2 * s' k / (1 + z k) := fun k ↦ by
    have hηc : (η' k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hη'_pos k).ne'
    have hsum_ne : 1 + z k ≠ 0 := one_add_cSqrt_ne_zero (viscousDisc (η' k) 0 (s' k))
    have hdiff_sq : (z k - 1) * (1 + z k) = 4 * (η' k : ℂ) * s' k := by
      calc (z k - 1) * (1 + z k)
          = z k ^ 2 - 1 := by ring
        _ = viscousDisc (η' k) 0 (s' k) - 1 := by dsimp only [z]; rw [sq_cSqrt]
        _ = 4 * (η' k : ℂ) * s' k := by rw [viscousDisc_zero_eps]; ring
    rw [viscousLambda2_def, ← neg_div]
    have h10 : ((1 + (0 : ℝ) : ℝ) : ℂ) = 1 := by norm_num
    rw [h10, div_eq_div_iff (mul_ne_zero two_ne_zero hηc) hsum_ne]
    linear_combination hdiff_sq
  have hl2_lim : Filter.Tendsto (fun k ↦ -viscousLambda2 (η' k) 0 (s' k))
      Filter.atTop (nhds sBar) := by
    have haux : Filter.Tendsto (fun k ↦ 2 * s' k / (1 + z k))
        Filter.atTop (nhds (2 * sBar / (1 + 1))) :=
      ((tendsto_const_nhds (x := (2 : ℂ))).mul hlim).div
        ((tendsto_const_nhds (x := (1 : ℂ))).add hz_lim) (by norm_num)
    rw [show 2 * sBar / ((1 : ℂ) + 1) = sBar by ring] at haux
    exact haux.congr (fun k ↦ (hl2_eq k).symm)
  have hexp2_lim : Filter.Tendsto (fun k ↦ Complex.exp (-viscousLambda2 (η' k) 0 (s' k)))
      Filter.atTop (nhds (Complex.exp sBar)) :=
    (Complex.continuous_exp.tendsto sBar).comp hl2_lim
  have hexp1_lim : Filter.Tendsto (fun k ↦ Complex.exp (-viscousLambda1 (η' k) 0 (s' k)))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hη'_within : Filter.Tendsto η' Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hη'_lim, Filter.Eventually.of_forall hη'_pos⟩
    have hinv_bot : Filter.Tendsto (fun k ↦ -(η' k)⁻¹ * (1 / 2)) Filter.atTop Filter.atBot :=
      (Filter.tendsto_neg_atTop_atBot.comp
        (tendsto_inv_nhdsGT_zero.comp hη'_within)).atBot_mul_const (by norm_num)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (Real.tendsto_exp_atBot.comp hinv_bot)
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have h2η : (2 * (η' k : ℂ)) = ((2 * η' k : ℝ) : ℂ) := by push_cast; ring
    have hre : (-viscousLambda1 (η' k) 0 (s' k)).re = -(1 + (z k).re) / (2 * η' k) := by
      rw [viscousLambda1_def, h2η, ← neg_div, Complex.div_ofReal_re, Complex.neg_re,
        Complex.add_re, Complex.ofReal_re, add_zero]
    rw [hre]
    have hz_nn : 0 ≤ (z k).re := cSqrt_re_nonneg (viscousDisc (η' k) 0 (s' k))
    have hη := hη'_pos k
    calc -(1 + (z k).re) / (2 * η' k)
        ≤ -1 / (2 * η' k) := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = -(η' k)⁻¹ * (1 / 2) := by ring
  have hdenom_lim : Filter.Tendsto (fun k ↦ viscousTransferDenom (η' k) 0 (s' k))
      Filter.atTop (nhds (Complex.exp sBar)) := by
    have hc1 : Filter.Tendsto (fun k ↦ (1 + z k) / (2 * z k)) Filter.atTop (nhds (1 : ℂ)) := by
      have h := ((tendsto_const_nhds (x := (1 : ℂ))).add hz_lim).div
        ((tendsto_const_nhds (x := (2 : ℂ))).mul hz_lim) (by norm_num)
      rwa [show ((1 : ℂ) + 1) / (2 * 1) = 1 by norm_num] at h
    have hc2 : Filter.Tendsto (fun k ↦ (1 - z k) / (2 * z k)) Filter.atTop (nhds (0 : ℂ)) := by
      have h := ((tendsto_const_nhds (x := (1 : ℂ))).sub hz_lim).div
        ((tendsto_const_nhds (x := (2 : ℂ))).mul hz_lim) (by norm_num)
      rwa [show ((1 : ℂ) - 1) / (2 * 1) = 0 by norm_num] at h
    have hcomb : Filter.Tendsto (fun k ↦
        (1 + z k) / (2 * z k) * Complex.exp (-viscousLambda2 (η' k) 0 (s' k)) -
          (1 - z k) / (2 * z k) * Complex.exp (-viscousLambda1 (η' k) 0 (s' k)))
        Filter.atTop (nhds (Complex.exp sBar)) := by
      have h := (hc1.mul hexp2_lim).sub (hc2.mul hexp1_lim)
      simpa only [one_mul, zero_mul, sub_zero] using h
    refine hcomb.congr' ?_
    filter_upwards [hdisc_lim.eventually_ne one_ne_zero] with k hdisc_ne
    have hηc : (η' k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hη'_pos k).ne'
    have hz_ne : z k ≠ 0 := cSqrt_ne_zero hdisc_ne
    rw [viscousTransferDenom_eq_div (hη'_pos k).ne' hdisc_ne,
      viscousLambda1_sub_viscousLambda2 (hη'_pos k).ne']
    set E1 : ℂ := Complex.exp (-viscousLambda1 (η' k) 0 (s' k))
    set E2 : ℂ := Complex.exp (-viscousLambda2 (η' k) 0 (s' k))
    have h10 : ((1 + (0 : ℝ) : ℝ) : ℂ) = 1 := by norm_num
    have hl1 : viscousLambda1 (η' k) 0 (s' k) = (1 + z k) / (2 * (η' k : ℂ)) := by
      rw [viscousLambda1_def, h10]
    have hl2 : viscousLambda2 (η' k) 0 (s' k) = (1 - z k) / (2 * (η' k : ℂ)) := by
      rw [viscousLambda2_def, h10]
    rw [hl1, hl2, eq_div_iff (div_ne_zero hz_ne hηc)]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hηc) hz_ne)
    have lhs_eq :
        (2 * (η' k : ℂ) * z k) *
          (((1 + z k) / (2 * z k) * E2 - (1 - z k) / (2 * z k) * E1) * (z k / (η' k : ℂ))) =
        ((1 + z k) * E2 - (1 - z k) * E1) * z k := by
      calc (2 * (η' k : ℂ) * z k) *
            (((1 + z k) / (2 * z k) * E2 - (1 - z k) / (2 * z k) * E1) * (z k / (η' k : ℂ)))
          = (((1 + z k) * ((2 * z k) / (2 * z k)) * E2 -
                (1 - z k) * ((2 * z k) / (2 * z k)) * E1) * ((η' k : ℂ) / (η' k : ℂ))) *
              z k := by ring
        _ = ((1 + z k) * E2 - (1 - z k) * E1) * z k := by
            simp only [div_self (mul_ne_zero two_ne_zero hz_ne), div_self hηc, mul_one]
    have rhs_eq :
        (2 * (η' k : ℂ) * z k) *
          ((1 + z k) / (2 * (η' k : ℂ)) * E2 - (1 - z k) / (2 * (η' k : ℂ)) * E1) =
        ((1 + z k) * E2 - (1 - z k) * E1) * z k := by
      calc (2 * (η' k : ℂ) * z k) *
            ((1 + z k) / (2 * (η' k : ℂ)) * E2 - (1 - z k) / (2 * (η' k : ℂ)) * E1)
          = ((1 + z k) * ((2 * (η' k : ℂ)) / (2 * (η' k : ℂ))) * E2 -
              (1 - z k) * ((2 * (η' k : ℂ)) / (2 * (η' k : ℂ))) * E1) * z k := by ring
        _ = ((1 + z k) * E2 - (1 - z k) * E1) * z k := by
            simp only [div_self (mul_ne_zero two_ne_zero hηc), mul_one]
    exact lhs_eq.trans rhs_eq.symm
  have hexp_neg_lim : Filter.Tendsto (fun k ↦ Complex.exp (-s' k))
      Filter.atTop (nhds (Complex.exp (-sBar))) :=
    (Complex.continuous_exp.tendsto (-sBar)).comp hlim.neg
  have hchar_lim : Filter.Tendsto (fun k ↦
      1 - viscousTransferDenom (η' k) 0 (s' k) * Complex.exp (-s' k) -
        viscousTransferDenom (η' k) 0 (s' k) ^ 2)
      Filter.atTop (nhds (-(Complex.exp sBar ^ 2))) := by
    have h := ((tendsto_const_nhds (x := (1 : ℂ))).sub (hdenom_lim.mul hexp_neg_lim)).sub
      (hdenom_lim.pow 2)
    have hlim_eq : 1 - Complex.exp sBar * Complex.exp (-sBar) - Complex.exp sBar ^ 2 =
        -(Complex.exp sBar ^ 2) := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      ring
    rwa [hlim_eq] at h
  have hchar_zero : Filter.Tendsto (fun k ↦
      1 - viscousTransferDenom (η' k) 0 (s' k) * Complex.exp (-s' k) -
        viscousTransferDenom (η' k) 0 (s' k) ^ 2)
      Filter.atTop (nhds (0 : ℂ)) := by
    have h0 : ∀ k : ℕ,
        1 - viscousTransferDenom (η' k) 0 (s' k) * Complex.exp (-s' k) -
          viscousTransferDenom (η' k) 0 (s' k) ^ 2 = 0 := fun k ↦
      (unperturbedSpectrum_iff_denom (η' k) (s' k)).mp (hs (φ k))
    rw [funext h0]
    exact tendsto_const_nhds
  have heq0 : -(Complex.exp sBar ^ 2) = 0 := tendsto_nhds_unique hchar_lim hchar_zero
  exact neg_ne_zero.mpr (pow_ne_zero 2 (Complex.exp_ne_zero sBar)) heq0

/-- No complex number $\bar{s} \in \mathbb{C}$ can be a cluster point of an eigenvalue sequence
$s_n \in \mathcal{S}_{\eta_n}$ along $\eta_n \to 0^+$. -/
theorem not_mapClusterPt_unperturbedSpectrum {η : ℕ → ℝ}
    (hη_pos : ∀ n, 0 < η n) (hη_lim : Filter.Tendsto η Filter.atTop (nhds 0))
    {s : ℕ → ℂ} (hs : ∀ n, s n ∈ unperturbedSpectrum (η n)) (sBar : ℂ) :
    ¬ MapClusterPt sBar Filter.atTop s := by
  intro hcluster
  obtain ⟨φ, hφ, hlim⟩ := hcluster.tendsto_subseq
  exact not_tendsto_subseq_unperturbedSpectrum hη_pos hη_lim hs hφ sBar hlim

/-- **Theorem 1**: for every $\delta > 0$, there exists $\eta_1 > 0$ such that
for all $\eta \in (0, \eta_1)$, the maximal spectral abscissa $\sigma_\eta$ satisfies
$\sigma_\eta \le -\ln 2 + \delta$. -/
theorem exists_eta_unperturbedMaxAbscissa_le_neg_log_two_add {δ : ℝ} (hδ : 0 < δ) :
    ∃ η₁ > 0, ∀ η ∈ Set.Ioo 0 η₁, unperturbedMaxAbscissa η ≤ -Real.log 2 + δ := by
  by_contra h
  push Not at h
  have hex : ∀ n : ℕ, ∃ p : ℝ × ℂ,
      p.1 ∈ Set.Ioo 0 (1 / ((n : ℝ) + 1)) ∧
        p.2 ∈ unperturbedSpectrum p.1 ∧ -Real.log 2 + δ < p.2.re := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨η, hη_mem, hgt⟩ := h (1 / ((n : ℝ) + 1)) hpos
    obtain ⟨s, hs_mem, hs_re⟩ :=
      (lt_unperturbedMaxAbscissa_iff hη_mem.1 (-Real.log 2 + δ)).mp hgt
    exact ⟨(η, s), hη_mem, hs_mem, hs_re⟩
  choose p hp using hex
  let η : ℕ → ℝ := fun n ↦ (p n).1
  let s : ℕ → ℂ := fun n ↦ (p n).2
  have hη_pos : ∀ n : ℕ, 0 < η n := fun n ↦ (hp n).1.1
  have hη_lim : Filter.Tendsto η Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat ?_ ?_
    · exact fun n ↦ (hp n).1.1.le
    · exact fun n ↦ (hp n).1.2.le
  obtain ⟨rBar, φ, hφ, hrBar_lim⟩ :=
    CompactSpace.tendsto_subseq (fun n ↦ (((s n).re : ℝ) : EReal))
  have hrBar_le : rBar ≤ ((-Real.log 2 : ℝ) : EReal) :=
    ereal_re_le_neg_log_two_of_tendsto_subseq_unperturbedSpectrum
      hη_pos hη_lim (fun n ↦ (hp n).2.1) hφ hrBar_lim
  have hrBar_ge : ((-Real.log 2 + δ : ℝ) : EReal) ≤ rBar := by
    refine ge_of_tendsto hrBar_lim (Filter.Eventually.of_forall fun k ↦ ?_)
    exact EReal.coe_le_coe_iff.mpr (hp (φ k)).2.2.le
  have hlt : ((-Real.log 2 : ℝ) : EReal) < ((-Real.log 2 + δ : ℝ) : EReal) :=
    EReal.coe_lt_coe_iff.mpr (by linarith)
  exact not_lt_of_ge (hrBar_ge.trans hrBar_le) hlt

/-- Non-vacuity witness for Lemma 2: there exist a positive viscosity sequence
$\eta_n \to 0^+$ and associated eigenvalues $s_n \in \mathcal{S}_{\eta_n}$ whose real parts
converge to $-\ln 2$. -/
theorem exists_tendsto_re_unperturbedSpectrum :
    ∃ (η : ℕ → ℝ) (s : ℕ → ℂ),
      (∀ n, 0 < η n) ∧ Filter.Tendsto η Filter.atTop (nhds 0) ∧
        (∀ n, s n ∈ unperturbedSpectrum (η n)) ∧
        Filter.Tendsto (fun n ↦ (s n).re) Filter.atTop (nhds (-Real.log 2)) := by
  have hex : ∀ n : ℕ, ∃ p : ℝ × ℂ,
      p.1 ∈ Set.Ioo 0 (1 / ((n : ℝ) + 1)) ∧ p.2 ∈ unperturbedSpectrum p.1 ∧
        -Real.log 2 - 1 / ((n : ℝ) + 1) ≤ p.2.re ∧
        p.2.re ≤ -Real.log 2 + 1 / ((n : ℝ) + 1) := by
    intro n
    have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨η_lo, hη_lo, hlo⟩ := exists_eta_mem_unperturbedSpectrum_re_ge hδ
    obtain ⟨η_hi, hη_hi, hhi⟩ := exists_eta_unperturbedMaxAbscissa_le_neg_log_two_add hδ
    set m : ℝ := min (min η_lo η_hi) (1 / ((n : ℝ) + 1))
    have hm_pos : 0 < m := lt_min (lt_min hη_lo hη_hi) hδ
    set η : ℝ := m / 2
    have hη_pos : 0 < η := half_pos hm_pos
    have hη_lt_m : η < m := half_lt_self hm_pos
    have hη_lo_mem : η ∈ Set.Ioo 0 η_lo :=
      ⟨hη_pos, hη_lt_m.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
    have hη_hi_mem : η ∈ Set.Ioo 0 η_hi :=
      ⟨hη_pos, hη_lt_m.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
    have hη_n_mem : η ∈ Set.Ioo 0 (1 / ((n : ℝ) + 1)) :=
      ⟨hη_pos, hη_lt_m.trans_le (min_le_right _ _)⟩
    obtain ⟨s, hs_mem, hs_ge⟩ := hlo η hη_lo_mem
    have hs_le : s.re ≤ -Real.log 2 + 1 / ((n : ℝ) + 1) :=
      (le_unperturbedMaxAbscissa_of_mem hη_pos hs_mem).trans (hhi η hη_hi_mem)
    exact ⟨(η, s), hη_n_mem, hs_mem, hs_ge, hs_le⟩
  choose p hp using hex
  let η : ℕ → ℝ := fun n ↦ (p n).1
  let s : ℕ → ℂ := fun n ↦ (p n).2
  refine ⟨η, s, fun n ↦ (hp n).1.1, ?_, fun n ↦ (hp n).2.1, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat ?_ ?_
    · exact fun n ↦ (hp n).1.1.le
    · exact fun n ↦ (hp n).1.2.le
  · have hlow : Filter.Tendsto (fun n : ℕ ↦ -Real.log 2 - 1 / ((n : ℝ) + 1))
        Filter.atTop (nhds (-Real.log 2)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := -Real.log 2)).sub
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hhigh : Filter.Tendsto (fun n : ℕ ↦ -Real.log 2 + 1 / ((n : ℝ) + 1))
        Filter.atTop (nhds (-Real.log 2)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := -Real.log 2)).add
        tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh
      (fun n ↦ (hp n).2.2.1) (fun n ↦ (hp n).2.2.2)

/-- Extended-real cluster-point non-vacuity witness for Lemma 2: there exist
$\eta_n \to 0^+$ and $s_n \in \mathcal{S}_{\eta_n}$ having $(-\ln 2 : \overline{\mathbb{R}})$ as
a cluster point of $(\mathrm{Re}\,s_n)$. -/
theorem exists_mapClusterPt_ereal_re_unperturbedSpectrum :
    ∃ (η : ℕ → ℝ) (s : ℕ → ℂ),
      (∀ n, 0 < η n) ∧ Filter.Tendsto η Filter.atTop (nhds 0) ∧
        (∀ n, s n ∈ unperturbedSpectrum (η n)) ∧
        MapClusterPt ((-Real.log 2 : ℝ) : EReal) Filter.atTop
          (fun n ↦ (((s n).re : ℝ) : EReal)) := by
  obtain ⟨η, s, hη_pos, hη_lim, hs, hs_re⟩ := exists_tendsto_re_unperturbedSpectrum
  exact ⟨η, s, hη_pos, hη_lim, hs,
    mapClusterPt_of_strictMono_tendsto strictMono_id (EReal.tendsto_coe.mpr hs_re)⟩

/-- Filter formulation of Theorem 1: for every $\delta > 0$, eventually as $\eta \to 0^+$,
$\sigma_\eta \le -\ln 2 + \delta$. -/
theorem eventually_unperturbedMaxAbscissa_le_neg_log_two_add {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ η in nhdsWithin 0 (Set.Ioi 0), unperturbedMaxAbscissa η ≤ -Real.log 2 + δ := by
  obtain ⟨η₁, hη₁, hbound⟩ := exists_eta_unperturbedMaxAbscissa_le_neg_log_two_add hδ
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds hη₁)] with η hη0 hηlt
  exact hbound η ⟨hη0, hηlt⟩

/-- Eigenvalue-wise form of Theorem 1: for every $\delta > 0$, there exists $\eta_1 > 0$ such that
for all $\eta \in (0, \eta_1)$ and every eigenvalue $s \in \mathcal{S}_\eta$,
$\mathrm{Re}\,s \le -\ln 2 + \delta$. -/
theorem exists_eta_forall_mem_unperturbedSpectrum_re_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ η₁ > 0, ∀ η ∈ Set.Ioo 0 η₁, ∀ s ∈ unperturbedSpectrum η,
      s.re ≤ -Real.log 2 + δ := by
  obtain ⟨η₁, hη₁, hbound⟩ := exists_eta_unperturbedMaxAbscissa_le_neg_log_two_add hδ
  exact ⟨η₁, hη₁, fun η hη s hs ↦ (le_unperturbedMaxAbscissa_of_mem hη.1 hs).trans (hbound η hη)⟩

/-- Unconditional two-sided small-viscosity interval bound (`Conjecture 1` strengthened): for
every $\delta > 0$, there exists $\eta_1 > 0$ such that for all $\eta \in (0, \eta_1)$,
$-\ln 2 - \delta \le \sigma_\eta \le -\ln 2 + \delta$. -/
theorem eventually_unperturbedMaxAbscissa_mem_Icc_neg_log_two {δ : ℝ} (hδ : 0 < δ) :
    ∃ η₁ > 0, ∀ η ∈ Set.Ioo 0 η₁,
      -Real.log 2 - δ ≤ unperturbedMaxAbscissa η ∧
        unperturbedMaxAbscissa η ≤ -Real.log 2 + δ := by
  obtain ⟨η_lo, hη_lo, hlo⟩ := exists_eta_neg_log_two_sub_le_unperturbedMaxAbscissa hδ
  obtain ⟨η_hi, hη_hi, hhi⟩ := exists_eta_unperturbedMaxAbscissa_le_neg_log_two_add hδ
  refine ⟨min η_lo η_hi, lt_min hη_lo hη_hi, fun η hη ↦ ?_⟩
  exact ⟨hlo η ⟨hη.1, hη.2.trans_le (min_le_left _ _)⟩,
    hhi η ⟨hη.1, hη.2.trans_le (min_le_right _ _)⟩⟩

/-- Exact small-viscosity limit of the maximal spectral abscissa:
$\lim_{\eta \to 0^+} \sigma_\eta = -\ln 2$, proving `Conjecture 1` unconditionally. -/
theorem tendsto_unperturbedMaxAbscissa_nhdsWithin_zero_right :
    Filter.Tendsto unperturbedMaxAbscissa (nhdsWithin 0 (Set.Ioi 0)) (nhds (-Real.log 2)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η₁, hη₁, hbound⟩ := eventually_unperturbedMaxAbscissa_mem_Icc_neg_log_two (half_pos hε)
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds hη₁)] with η hη0 hηlt
  obtain ⟨hlo, hhi⟩ := hbound η ⟨hη0, hηlt⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Conjecture 1, unconditionally proved**: for every $\delta > 0$ and
$\eta_1 > 0$, there exists $\eta \in (0, \eta_1)$ such that
$-\ln 2 - \delta \le \sigma_\eta \le -\ln 2 + \delta$. -/
theorem exists_mem_Ioo_unperturbedMaxAbscissa_mem_Icc_neg_log_two {δ η₁ : ℝ}
    (hδ : 0 < δ) (hη₁ : 0 < η₁) :
    ∃ η ∈ Set.Ioo 0 η₁,
      -Real.log 2 - δ ≤ unperturbedMaxAbscissa η ∧
        unperturbedMaxAbscissa η ≤ -Real.log 2 + δ := by
  obtain ⟨η₂, hη₂, hbound⟩ := eventually_unperturbedMaxAbscissa_mem_Icc_neg_log_two hδ
  set η : ℝ := min η₁ η₂ / 2
  have hmin : 0 < min η₁ η₂ := lt_min hη₁ hη₂
  exact ⟨η, ⟨by positivity, (half_lt_self hmin).trans_le (min_le_left _ _)⟩,
    hbound η ⟨by positivity, (half_lt_self hmin).trans_le (min_le_right _ _)⟩⟩

/-- **Remark 1 (Loss of continuity of the spectral abscissa at $\eta = 0$)**: for any positive
inviscid transport velocity $v > 0$, the transit delay `inviscidDelay v` is positive and the
nominal inviscid deadbeat system has empty closed-loop spectrum `dynClosedLoopSpectrum v 0 1 = ∅`
(finite-time stability, infinite decay rate), while the viscous maximal spectral abscissa
$\sigma_\eta$ converges to the finite threshold $-\ln 2$ as $\eta \to 0^+$. -/
theorem loss_of_continuity_spectralAbscissa {v : ℝ} (hv : 0 < v) :
    0 < inviscidDelay v ∧
      dynClosedLoopSpectrum v 0 1 = ∅ ∧
      Filter.Tendsto unperturbedMaxAbscissa (nhdsWithin 0 (Set.Ioi 0)) (nhds (-Real.log 2)) :=
  ⟨inviscidDelay_pos hv, dynClosedLoopSpectrum_deadbeat v,
    tendsto_unperturbedMaxAbscissa_nhdsWithin_zero_right⟩

/-! ### Combined small-viscosity robust exponential stabilization (Theorem 1 + Theorem 2) -/

/-- **Combined Theorem 1 + Theorem 2**: for every $\delta > 0$, there exists $\eta_1 > 0$ such
that for every $\eta \in (0, \eta_1)$, there exists a velocity-uncertainty threshold
$\varepsilon_1 > 0$ for which $\sigma_{\eta,\varepsilon} \le -\ln 2 + 2\delta$ for all
$\varepsilon \in (-\varepsilon_1, \varepsilon_1)$. -/
theorem exists_eta_eps_viscousMaxAbscissa_le_neg_log_two_add {δ : ℝ} (hδ : 0 < δ) :
    ∃ η₁ > 0, ∀ η ∈ Set.Ioo 0 η₁, ∃ ε₁ > 0, ∀ ε ∈ Set.Ioo (-ε₁) ε₁,
      viscousMaxAbscissa η ε ≤ -Real.log 2 + 2 * δ := by
  obtain ⟨η₁, hη₁, hbound⟩ := exists_eta_unperturbedMaxAbscissa_le_neg_log_two_add hδ
  refine ⟨η₁, hη₁, fun η hη ↦ ?_⟩
  exact exists_eps_viscousMaxAbscissa_le_neg_log_two_add_two_mul hδ hη.1
    (by simpa [unperturbedMaxAbscissa_def] using hbound η hη)

/-- **Uniform robust exponential stabilization by arbitrarily small diffusion**: there exists
$\eta_1 > 0$ such that for every viscosity $\eta \in (0, \eta_1)$, there exists a delay/velocity
perturbation radius $\varepsilon_1 > 0$ such that $\sigma_{\eta,\varepsilon} \le -\frac{1}{2}\ln 2
< 0$ for all $\varepsilon \in (-\varepsilon_1, \varepsilon_1)$. -/
theorem exists_eta_eps_viscousMaxAbscissa_neg :
    ∃ η₁ > 0, ∀ η ∈ Set.Ioo 0 η₁, ∃ ε₁ > 0, ∀ ε ∈ Set.Ioo (-ε₁) ε₁,
      viscousMaxAbscissa η ε ≤ -Real.log 2 / 2 ∧ viscousMaxAbscissa η ε < 0 := by
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hδ : 0 < Real.log 2 / 4 := by positivity
  obtain ⟨η₁, hη₁, hbound⟩ := exists_eta_eps_viscousMaxAbscissa_le_neg_log_two_add hδ
  refine ⟨η₁, hη₁, fun η hη ↦ ?_⟩
  obtain ⟨ε₁, hε₁, hε⟩ := hbound η hη
  refine ⟨ε₁, hε₁, fun ε hε_mem ↦ ?_⟩
  have hle : viscousMaxAbscissa η ε ≤ -Real.log 2 / 2 := by
    have h := hε ε hε_mem
    linarith
  exact ⟨hle, hle.trans_lt (by linarith)⟩

end Papers.arxiv_2212_04879

