module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto De Marchi, "Proximal gradient
   methods beyond monotony", arXiv:2211.04827, https://arxiv.org/abs/2211.04827, DOI:
   https://doi.org/10.46298/jnsao-2023-10290. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04827.Algorithm
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Lipschitz

import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.Gradient

/-!
# Well-Definedness of the Adaptive Nonmonotone Proximal Gradient Method

Formalizes the well-definedness results for De Marchi's adaptive nonmonotone proximal gradient
(`NMPG`) algorithm (`arXiv:2211.04827`): proximal-operator existence up to the maximum stepsize
`γMax`, proximal iterate convergence under vanishing stepsizes, vanishing scaled step-difference
under repeated line-search rejection, finite inner-loop termination under non-M-stationarity,
local Lipschitz continuity of `∇f`, or positive stopping tolerance `ε > 0`, and recursive
construction of infinite `NMPGTrace` sequences.

## Main declarations

* `Papers.arxiv_2211_04827.isHighOrderProxBounded_two_of_γMax_lt_threshold`,
  `Papers.arxiv_2211_04827.nonempty_proxOp_of_le_γMax`,
  `Papers.arxiv_2211_04827.exists_proxTrialSeq_of_le_γMax`:
  quadratic prox-boundedness and nonemptiness of proximal evaluations for stepsizes `0 < γ ≤ γMax`.
* `Papers.arxiv_2211_04827.tendsto_proxOp_of_tendsto_zero`:
  convergence of proximal trial points `z_j → xPrev` and values
  `(g (z_j)).toReal → (g xPrev).toReal` as `γ_j → 0`.
* `Papers.arxiv_2211_04827.exists_ls_accept_of_not_isMStationary`,
  `Papers.arxiv_2211_04827.backtrackAccept_of_not_isMStationary`:
  finite backtracking acceptance and `NMPGBacktrackAccept` construction when `xPrev` is not
  M-stationary.
* `Papers.arxiv_2211_04827.exists_ls_accept_of_locallyLipschitzAt`,
  `Papers.arxiv_2211_04827.backtrackAccept_of_locallyLipschitzAt`:
  finite backtracking acceptance and `NMPGBacktrackAccept` construction when `∇f` is locally
  Lipschitz near `xPrev`.
* `Papers.arxiv_2211_04827.exists_termination_or_ls_accept_of_pos_eps`,
  `Papers.arxiv_2211_04827.wellDefinedness_step`:
  finite inner-loop termination for `ε > 0` and the combined three-case well-definedness theorem.
* `Papers.arxiv_2211_04827.nmpgTraceOfLocallyLipschitz`,
  `Papers.arxiv_2211_04827.exists_nmpgTrace_of_locallyLipschitz`:
  recursive construction and existence of an infinite `NMPGTrace` from any `x0 ∈ effDom g` when
  `∇f` is locally Lipschitz.

## Source correspondence

Read against `TeX/Alg/NMPG.tex` and
`TeX/Text/NmConvergence.tex` (Section 4):

* Assumption `(A1)-(A2)` proximal existence up to `γMax`: `nonempty_proxOp_of_le_γMax`.
  Blanket assumption `(A3)` (`(⊥ : EReal) < ⨅ x, TauCeti.erealCompositeObj f g x`) is not needed for
  single-step line-search finite termination (cf. `NmConvergence.tex`) and appears in
  `Algorithm.lean` for lower-boundedness of `{Φ_k}`.
* Lemma `thm:finite:LS` part `thm:finite:LS:nonMstationary`:
  `exists_ls_accept_of_not_isMStationary`, `backtrackAccept_of_not_isMStationary`.
* Lemma `thm:finite:LS` part `thm:finite:LS:locallyLipschitz`:
  `exists_ls_accept_of_locallyLipschitzAt`, `backtrackAccept_of_locallyLipschitzAt`.
* Lemma `thm:finite:LS` part `thm:finite:LS:epsnonzero`:
  `exists_termination_or_ls_accept_of_pos_eps`.
* Combined Lemma `thm:finite:LS` and infinite trace generation:
  `wellDefinedness_step`, `nmpgTraceOfLocallyLipschitz`, `exists_nmpgTrace_of_locallyLipschitz`.

## Formalization Notes

Two explicit conditions are added to make `thm:finite:LS` hold unconditionally as stated:

1. **Threshold `ENNReal.ofReal params.γMax < VariationalAnalysis.highOrderProxThreshold g 2`**:
   blanket assumption `(A2)` (`VariationalAnalysis.IsHighOrderProxBounded g 2`) only guarantees
   `0 < VariationalAnalysis.highOrderProxThreshold g 2`, so arbitrary trial stepsizes
   `γ ∈ (0, γMax]` in `alg:NMPG` may exceed the prox-boundedness threshold unless `γMax` lies
   strictly below it.
2. **Iteration state invariants `xPrev ∈ effDom g` and `TauCeti.compositeObj f g xPrev ≤ ΦPrev`**:
   finite termination of an arbitrary outer step starting at `(xPrev, ΦPrev)` relies on these
   invariants (propagated along any `NMPGTrace` from `x0 ∈ effDom g`).

Additionally, in case `(iii)` (`0 < ε`), finite termination occurs either via the residual
stopping condition `nmpgResidual f xPrev γ_m xTrial_m ≤ ε` or via line-search acceptance, matching
the discussion preceding `thm:finite:LS` rather than claiming line-search acceptance alone when
`xPrev` is already M-stationary.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2211_04827

/-! ### Proximal Nonemptiness up to `γMax` -/

section ProximalNonemptiness

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
/-- Any parameter bound `ENNReal.ofReal params.γMax < highOrderProxThreshold g 2` implies
quadratic prox-boundedness `VariationalAnalysis.IsHighOrderProxBounded g 2`. -/
theorem isHighOrderProxBounded_two_of_γMax_lt_threshold
    {g : X → EReal} {params : NMPGParams}
    (hγMax : ENNReal.ofReal params.γMax < VariationalAnalysis.highOrderProxThreshold g 2) :
    VariationalAnalysis.IsHighOrderProxBounded g 2 :=
  VariationalAnalysis.isHighOrderProxBounded_iff_pos_threshold.2 (lt_of_le_of_lt bot_le hγMax)

/-- Every proximal evaluation with stepsize `0 < γ ≤ params.γMax` is nonempty provided
`ENNReal.ofReal params.γMax < VariationalAnalysis.highOrderProxThreshold g 2`. -/
theorem nonempty_proxOp_of_le_γMax
    {g : X → EReal} (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_lsc : LowerSemicontinuous g) {params : NMPGParams}
    (hγMax : ENNReal.ofReal params.γMax < VariationalAnalysis.highOrderProxThreshold g 2)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ params.γMax) (y : X) :
    (VariationalAnalysis.highOrderProxOp g 2 γ y).Nonempty :=
  VariationalAnalysis.nonempty_highOrderProxOp hg_prop hg_lsc one_lt_two hγ_pos
    ((ENNReal.ofReal_le_ofReal hγ_le).trans_lt hγMax) y

/-- Existence of a sequence of proximal trial points along any backtracking stepsize schedule
starting from `γ0 ≤ params.γMax` when `ENNReal.ofReal params.γMax < highOrderProxThreshold g 2`.
-/
theorem exists_proxTrialSeq_of_le_γMax
    {g : X → EReal} (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_lsc : LowerSemicontinuous g) {params : NMPGParams}
    (hγMax : ENNReal.ofReal params.γMax < VariationalAnalysis.highOrderProxThreshold g 2)
    {γ0 : ℝ} (hγ0_pos : 0 < γ0) (hγ0_le : γ0 ≤ params.γMax)
    {βTrial : ℕ → ℝ} (hβ_pos : ∀ j, 0 < βTrial j) (hβ_le : ∀ j, βTrial j ≤ 1)
    (xPrev grad : X) :
    ∃ xTrial : ℕ → X, ∀ j : ℕ,
      xTrial j ∈ VariationalAnalysis.highOrderProxOp g 2 (nmpgBacktrackGamma γ0 βTrial j)
        (xPrev - nmpgBacktrackGamma γ0 βTrial j • grad) := by
  have hex : ∀ j : ℕ, (VariationalAnalysis.highOrderProxOp g 2
      (nmpgBacktrackGamma γ0 βTrial j)
      (xPrev - nmpgBacktrackGamma γ0 βTrial j • grad)).Nonempty := fun j ↦ by
    refine nonempty_proxOp_of_le_γMax hg_prop hg_lsc hγMax
      (nmpgBacktrackGamma_pos hγ0_pos hβ_pos j) ?_ _
    exact (nmpgBacktrackGamma_le_init hγ0_pos.le (fun i ↦ (hβ_pos i).le) hβ_le j).trans hγ0_le
  choose xTrial hxTrial using hex
  exact ⟨xTrial, hxTrial⟩

end ProximalNonemptiness

/-! ### Vanishing Stepsizes and Line-Search Rejection Analysis -/

section VanishingStepsize

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Under properness, lower semicontinuity, and quadratic prox-boundedness of `g`, any sequence of
proximal trial points `zSeq j ∈ prox_{γSeq j g}(xPrev - γSeq j • ∇f(xPrev))` at `xPrev ∈ effDom g`
with `0 < γSeq j → 0` converges to `xPrev` and attains `(g (zSeq j)).toReal → (g xPrev).toReal`. -/
theorem tendsto_proxOp_of_tendsto_zero
    {f : X → ℝ} {g : X → EReal} {xPrev : X}
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_lsc : LowerSemicontinuous g)
    (hg_prox : VariationalAnalysis.IsHighOrderProxBounded g 2)
    (hxPrev : xPrev ∈ effDom g)
    {γSeq : ℕ → ℝ} (hγ_pos : ∀ j, 0 < γSeq j) (hγ_lim : Tendsto γSeq atTop (𝓝 0))
    {zSeq : ℕ → X}
    (hz_mem : ∀ j, zSeq j ∈ VariationalAnalysis.highOrderProxOp g 2 (γSeq j)
      (xPrev - γSeq j • gradient f xPrev)) :
    Tendsto zSeq atTop (𝓝 xPrev) ∧
      Tendsto (fun j ↦ (g (zSeq j)).toReal) atTop (𝓝 (g xPrev).toReal) := by
  obtain ⟨γ₀, hγ₀_pos, b, hb⟩ := isHighOrderProxBounded_two_iff_exists_bddBelow.1 hg_prox
  let A : ℝ := (g xPrev).toReal - b + ‖xPrev‖ ^ 2 / γ₀
  let B : ℝ := ‖gradient f xPrev‖
  have hB_nonneg : 0 ≤ B := norm_nonneg _
  have hprox_ineq : ∀ j : ℕ,
      (g (zSeq j)).toReal + ⟪gradient f xPrev, zSeq j - xPrev⟫ +
        ‖zSeq j - xPrev‖ ^ 2 / (2 * γSeq j) ≤ (g xPrev).toReal := fun j ↦
    proxOp2_toReal_le_self (hγ_pos j) (hz_mem j) (hg_prop.ne_bot xPrev) hxPrev
  have hquad_ineq : ∀ j : ℕ,
      (1 / (2 * γSeq j) - 1 / γ₀) * ‖zSeq j - xPrev‖ ^ 2 ≤ A + B * ‖zSeq j - xPrev‖ := by
    intro j
    have hbj := hb (zSeq j)
    have hbot_j := VariationalAnalysis.apply_ne_bot_of_mem_highOrderProxOp (hz_mem j)
    have htop_j := VariationalAnalysis.apply_ne_top_of_mem_highOrderProxOp (hz_mem j)
    rw [← EReal.coe_toReal htop_j hbot_j, ← EReal.coe_add, EReal.coe_le_coe_iff] at hbj
    have hnorm_z : ‖zSeq j‖ ^ 2 ≤ 2 * ‖zSeq j - xPrev‖ ^ 2 + 2 * ‖xPrev‖ ^ 2 := by
      have htri : ‖zSeq j‖ ≤ ‖zSeq j - xPrev‖ + ‖xPrev‖ := by
        simpa only [sub_add_cancel] using norm_add_le (zSeq j - xPrev) xPrev
      nlinarith [norm_nonneg (zSeq j), norm_nonneg (zSeq j - xPrev), norm_nonneg xPrev,
        sq_nonneg (‖zSeq j - xPrev‖ - ‖xPrev‖)]
    have hdiv_z : ‖zSeq j‖ ^ 2 / (2 * γ₀) ≤ ‖zSeq j - xPrev‖ ^ 2 / γ₀ + ‖xPrev‖ ^ 2 / γ₀ := by
      have h1 := div_le_div_of_nonneg_right hnorm_z (by positivity : (0 : ℝ) ≤ 2 * γ₀)
      have h2 : (2 * ‖zSeq j - xPrev‖ ^ 2 + 2 * ‖xPrev‖ ^ 2) / (2 * γ₀) =
          ‖zSeq j - xPrev‖ ^ 2 / γ₀ + ‖xPrev‖ ^ 2 / γ₀ := by
        field_simp [hγ₀_pos.ne']
      linarith
    have hcs : -⟪gradient f xPrev, zSeq j - xPrev⟫ ≤ B * ‖zSeq j - xPrev‖ := by
      simpa only [B, inner_neg_left, norm_neg] using
        real_inner_le_norm (-gradient f xPrev) (zSeq j - xPrev)
    have hp := hprox_ineq j
    have hdiv_eq : ‖zSeq j - xPrev‖ ^ 2 / (2 * γSeq j) =
        (1 / (2 * γSeq j)) * ‖zSeq j - xPrev‖ ^ 2 := by ring
    have hsub_eq : (1 / (2 * γSeq j) - 1 / γ₀) * ‖zSeq j - xPrev‖ ^ 2 =
        ‖zSeq j - xPrev‖ ^ 2 / (2 * γSeq j) - ‖zSeq j - xPrev‖ ^ 2 / γ₀ := by ring
    rw [hsub_eq]
    dsimp only [A]
    linarith
  have hz_tend : Tendsto zSeq atTop (𝓝 xPrev) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let K : ℝ := (2 * B + 1) / ε + (2 * max A 0 + 1) / ε ^ 2
    have hK_pos : 0 < K := by dsimp only [K]; positivity
    let γCut : ℝ := 1 / (2 * (K + 1 / γ₀))
    have hγCut_pos : 0 < γCut := by dsimp only [γCut]; positivity
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hγ_lim).2 γCut hγCut_pos)
    refine ⟨N, fun j hj ↦ ?_⟩
    rw [dist_eq_norm]
    by_contra hge
    push Not at hge
    set d : ℝ := ‖zSeq j - xPrev‖
    have hγj_lt : γSeq j < γCut := hN j hj
    have hK_le : K ≤ 1 / (2 * γSeq j) - 1 / γ₀ := by
      have h1 : K + 1 / γ₀ < 1 / (2 * γSeq j) := by
        rw [lt_div_iff₀ (mul_pos two_pos (hγ_pos j))]
        have h2 : γSeq j * (2 * (K + 1 / γ₀)) < γCut * (2 * (K + 1 / γ₀)) :=
          mul_lt_mul_of_pos_right hγj_lt (by positivity)
        have h3 : γCut * (2 * (K + 1 / γ₀)) = 1 := by
          dsimp only [γCut]
          field_simp
        linarith
      linarith
    have h1 : 2 * B * d + d ≤ ((2 * B + 1) / ε) * d ^ 2 := by
      have hd_sq : ε * d ≤ d * d := mul_le_mul_of_nonneg_right hge (hε.le.trans hge)
      have hdiv : (2 * B + 1) * d ≤ ((2 * B + 1) / ε) * (d * d) := by
        calc (2 * B + 1) * d = ((2 * B + 1) / ε) * (ε * d) := by field_simp [hε.ne']
          _ ≤ ((2 * B + 1) / ε) * (d * d) :=
              mul_le_mul_of_nonneg_left hd_sq (by positivity)
      linarith [show d * d = d ^ 2 by ring]
    have h2 : 2 * max A 0 + 1 ≤ ((2 * max A 0 + 1) / ε ^ 2) * d ^ 2 := by
      have hd_sq : ε ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hε.le hge 2
      calc 2 * max A 0 + 1 = ((2 * max A 0 + 1) / ε ^ 2) * ε ^ 2 := by field_simp [hε.ne']
        _ ≤ ((2 * max A 0 + 1) / ε ^ 2) * d ^ 2 :=
            mul_le_mul_of_nonneg_left hd_sq (by positivity)
    have hKd : K * d ^ 2 = ((2 * B + 1) / ε) * d ^ 2 + ((2 * max A 0 + 1) / ε ^ 2) * d ^ 2 := by
      dsimp only [K]; ring
    have hquad_j : (1 / (2 * γSeq j) - 1 / γ₀) * d ^ 2 ≤ A + B * d := hquad_ineq j
    have hK_mul : K * d ^ 2 ≤ (1 / (2 * γSeq j) - 1 / γ₀) * d ^ 2 :=
      mul_le_mul_of_nonneg_right hK_le (sq_nonneg d)
    have hmaxA : A ≤ max A 0 := le_max_left A 0
    have hmax0 : 0 ≤ max A 0 := le_max_right A 0
    have hBd_nonneg : 0 ≤ B * d := mul_nonneg hB_nonneg (hε.le.trans hge)
    have hd_pos : 0 < d := hε.trans_le hge
    linarith
  refine ⟨hz_tend, tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb_top ↦ ?_⟩⟩
  · have hlt_ereal : (a : EReal) < g xPrev := by
      rw [← coe_toReal_of_mem_effDom hg_prop hxPrev, EReal.coe_lt_coe_iff]
      exact ha
    filter_upwards [hz_tend.eventually (hg_lsc xPrev (a : EReal) hlt_ereal)] with j hj
    have hbot_j := VariationalAnalysis.apply_ne_bot_of_mem_highOrderProxOp (hz_mem j)
    have htop_j := VariationalAnalysis.apply_ne_top_of_mem_highOrderProxOp (hz_mem j)
    rw [gt_iff_lt, ← EReal.coe_toReal htop_j hbot_j, EReal.coe_lt_coe_iff] at hj
    exact hj
  · have hupper : Tendsto (fun j ↦ (g xPrev).toReal + B * ‖zSeq j - xPrev‖)
        atTop (𝓝 (g xPrev).toReal) := by
      simpa only [sub_self, norm_zero, mul_zero, add_zero] using
        (tendsto_const_nhds (x := (g xPrev).toReal)).add
          ((hz_tend.sub (tendsto_const_nhds (x := xPrev))).norm.const_mul B)
    filter_upwards [(tendsto_order.1 hupper).2 b hb_top] with j hj
    have hcs : -⟪gradient f xPrev, zSeq j - xPrev⟫ ≤ B * ‖zSeq j - xPrev‖ := by
      simpa only [B, inner_neg_left, norm_neg] using
        real_inner_le_norm (-gradient f xPrev) (zSeq j - xPrev)
    have hp := hprox_ineq j
    have hsq_nonneg : 0 ≤ ‖zSeq j - xPrev‖ ^ 2 / (2 * γSeq j) :=
      div_nonneg (sq_nonneg _) (mul_pos two_pos (hγ_pos j)).le
    linarith

private lemma ls_rejected_forall_implies_fpr_tendsto_zero
    {params : NMPGParams} {f : X → ℝ} {g : X → EReal} {xPrev : X} {ΦPrev : ℝ}
    (hf : ContDiff ℝ 1 f)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_lsc : LowerSemicontinuous g)
    (hg_prox : VariationalAnalysis.IsHighOrderProxBounded g 2)
    (hxPrev : xPrev ∈ effDom g)
    (hΦPrev : TauCeti.compositeObj f g xPrev ≤ ΦPrev)
    {γSeq αSeq : ℕ → ℝ} {zSeq : ℕ → X}
    (hγ_pos : ∀ j, 0 < γSeq j)
    (hγ_lim : Tendsto γSeq atTop (𝓝 0))
    (hα_ge : ∀ j, params.αMin ≤ αSeq j)
    (hz_mem : ∀ j, zSeq j ∈ VariationalAnalysis.highOrderProxOp g 2 (γSeq j)
      (xPrev - γSeq j • gradient f xPrev))
    (hrej : ∀ j, ΦPrev - nmpgDelta (αSeq j) (γSeq j) xPrev (zSeq j) <
      TauCeti.compositeObj f g (zSeq j)) :
    (∀ j, zSeq j ≠ xPrev) ∧
      Tendsto zSeq atTop (𝓝 xPrev) ∧
      Tendsto (fun j ↦ (g (zSeq j)).toReal) atTop (𝓝 (g xPrev).toReal) ∧
      Tendsto (fun j ↦ (1 / γSeq j) * ‖zSeq j - xPrev‖) atTop (𝓝 0) := by
  have hz_ne : ∀ j, zSeq j ≠ xPrev := by
    intro j heq
    have hlt := hrej j
    rw [heq, nmpgDelta_def, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at hlt
    linarith
  obtain ⟨hz_tend, hg_tend⟩ :=
    tendsto_proxOp_of_tendsto_zero hg_prop hg_lsc hg_prox hxPrev hγ_pos hγ_lim hz_mem
  have hmvt : ∀ j : ℕ, ∃ t ∈ Ioo (0 : ℝ) 1,
      f (zSeq j) - f xPrev = ⟪gradient f (xPrev + t • (zSeq j - xPrev)), zSeq j - xPrev⟫ := by
    intro j
    let d : X := zSeq j - xPrev
    let ψ : ℝ → ℝ := fun s ↦ f (xPrev + s • d)
    have hψ_cont : ContinuousOn ψ (Icc (0 : ℝ) 1) :=
      (hf.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
    have hψ_deriv : ∀ s ∈ Ioo (0 : ℝ) 1,
        HasDerivAt ψ ⟪gradient f (xPrev + s • d), d⟫ s := fun s _ ↦ by
      have hlin : HasDerivAt (fun u : ℝ ↦ xPrev + u • d) d s := by
        simpa only [one_smul] using ((hasDerivAt_id' s).smul_const d).const_add xPrev
      have hd : HasDerivAt ψ ((fderiv ℝ f (xPrev + s • d)) d) s :=
        HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := X) (E := ℝ) s
          ((hf.differentiable one_ne_zero (xPrev + s • d)).hasFDerivAt) hlin
      rwa [← inner_gradient_left] at hd
    obtain ⟨t, ht_mem, ht_eq⟩ := exists_hasDerivAt_eq_slope ψ
      (fun s ↦ ⟪gradient f (xPrev + s • d), d⟫) zero_lt_one hψ_cont hψ_deriv
    refine ⟨t, ht_mem, ?_⟩
    have hψ1 : ψ 1 = f (zSeq j) := by
      simp only [ψ, d, one_smul, add_sub_cancel]
    have hψ0 : ψ 0 = f xPrev := by
      simp only [ψ, zero_smul, add_zero]
    rw [ht_eq, hψ1, hψ0, sub_zero, div_one]
  choose t ht_mem ht_eq using hmvt
  let ξ : ℕ → X := fun j ↦ xPrev + t j • (zSeq j - xPrev)
  have hξ_tend : Tendsto ξ atTop (𝓝 xPrev) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun j ↦ norm_nonneg _) (fun j ↦ ?_)
      (tendsto_iff_norm_sub_tendsto_zero.1 hz_tend)
    have hsub : ξ j - xPrev = t j • (zSeq j - xPrev) := add_sub_cancel_left xPrev _
    rw [hsub, norm_smul, Real.norm_of_nonneg (ht_mem j).1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) (ht_mem j).2.le
  have hbound : ∀ j : ℕ,
      (1 / γSeq j) * ‖zSeq j - xPrev‖ ≤
        (2 / params.αMin) * ‖gradient f (ξ j) - gradient f xPrev‖ := by
    intro j
    have hprox := proxOp2_toReal_le_self (hγ_pos j) (hz_mem j) (hg_prop.ne_bot xPrev) hxPrev
    have hdelta := nmpgDelta_le_of_ge (hα_ge j) (hγ_pos j) xPrev (zSeq j)
    have hlt := hrej j
    rw [TauCeti.compositeObj_def] at hlt hΦPrev
    have hstrict : f xPrev + (g xPrev).toReal -
        (1 - params.αMin) / (2 * γSeq j) * ‖zSeq j - xPrev‖ ^ 2 <
        f (zSeq j) + (g (zSeq j)).toReal := by linarith
    have hmvt_j : f (zSeq j) - f xPrev = ⟪gradient f (ξ j), zSeq j - xPrev⟫ := ht_eq j
    have hinner_diff : ⟪gradient f (ξ j), zSeq j - xPrev⟫ -
        ⟪gradient f xPrev, zSeq j - xPrev⟫ =
        ⟪gradient f (ξ j) - gradient f xPrev, zSeq j - xPrev⟫ :=
      (inner_sub_left _ _ _).symm
    have hcoef_eq : ‖zSeq j - xPrev‖ ^ 2 / (2 * γSeq j) -
        (1 - params.αMin) / (2 * γSeq j) * ‖zSeq j - xPrev‖ ^ 2 =
        params.αMin / (2 * γSeq j) * ‖zSeq j - xPrev‖ ^ 2 := by ring
    have hcs := real_inner_le_norm (gradient f (ξ j) - gradient f xPrev) (zSeq j - xPrev)
    have hnorm_lt : params.αMin / (2 * γSeq j) * ‖zSeq j - xPrev‖ ^ 2 ≤
        ‖gradient f (ξ j) - gradient f xPrev‖ * ‖zSeq j - xPrev‖ := by
      linarith
    have hpos_norm : 0 < ‖zSeq j - xPrev‖ := norm_sub_pos_iff.2 (hz_ne j)
    have hrewrite : params.αMin / (2 * γSeq j) * ‖zSeq j - xPrev‖ ^ 2 =
        (params.αMin / 2 * ((1 / γSeq j) * ‖zSeq j - xPrev‖)) * ‖zSeq j - xPrev‖ := by ring
    rw [hrewrite] at hnorm_lt
    have hdiv := le_of_mul_le_mul_right hnorm_lt hpos_norm
    have hmul := mul_le_mul_of_nonneg_left hdiv
      (div_pos two_pos params.αMin_pos).le
    have hlhs : 2 / params.αMin * (params.αMin / 2 * ((1 / γSeq j) * ‖zSeq j - xPrev‖)) =
        (1 / γSeq j) * ‖zSeq j - xPrev‖ := by
      field_simp [params.αMin_pos.ne']
    linarith
  have hgrad_lim : Tendsto (fun j ↦ (2 / params.αMin) * ‖gradient f (ξ j) - gradient f xPrev‖)
      atTop (𝓝 0) := by
    have hcont : Continuous (gradient f) := hf.continuous_gradient one_ne_zero
    have hzero : Tendsto (fun j ↦ ‖gradient f (ξ j) - gradient f xPrev‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, sub_self, norm_zero] using
        (((hcont.tendsto xPrev).comp hξ_tend).sub (tendsto_const_nhds (x := gradient f xPrev))).norm
    simpa only [mul_zero] using hzero.const_mul (2 / params.αMin)
  have hfpr_lim : Tendsto (fun j ↦ (1 / γSeq j) * ‖zSeq j - xPrev‖) atTop (𝓝 0) :=
    squeeze_zero (fun j ↦ mul_nonneg (one_div_nonneg.2 (hγ_pos j).le) (norm_nonneg _))
      hbound hgrad_lim
  exact ⟨hz_ne, hz_tend, hg_tend, hfpr_lim⟩

private lemma nmpgBacktrackGamma_pos_and_tendsto_zero
    {params : NMPGParams} {γ0 : ℝ} (hγ0_pos : 0 < γ0)
    {βTrial : ℕ → ℝ} (hβ_ge : ∀ j, params.βMin ≤ βTrial j)
    (hβ_le : ∀ j, βTrial j ≤ params.βMax) :
    (∀ j, 0 < nmpgBacktrackGamma γ0 βTrial j) ∧
      Tendsto (nmpgBacktrackGamma γ0 βTrial) atTop (𝓝 0) :=
  ⟨nmpgBacktrackGamma_pos hγ0_pos fun j ↦ params.βMin_pos.trans_le (hβ_ge j),
    nmpgBacktrackGamma_tendsto_zero hγ0_pos.le
      (fun j ↦ (params.βMin_pos.trans_le (hβ_ge j)).le) hβ_le params.βMax_lt_one⟩

end VanishingStepsize

/-! ### Finite Backtracking Termination: Non-M-Stationary Case -/

section NonMStationary

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- If `xPrev ∈ effDom g` with `compositeObj f g xPrev ≤ ΦPrev` is not M-stationary for `f + g`,
then any proximal backtracking trial sequence terminates at the line-search condition in finitely
many steps. -/
theorem exists_ls_accept_of_not_isMStationary
    {params : NMPGParams} {f : X → ℝ} {g : X → EReal} {xPrev : X} {ΦPrev : ℝ}
    (hf : ContDiff ℝ 1 f)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_lsc : LowerSemicontinuous g)
    (hg_prox : VariationalAnalysis.IsHighOrderProxBounded g 2)
    (hxPrev : xPrev ∈ effDom g)
    (hΦPrev : TauCeti.compositeObj f g xPrev ≤ ΦPrev)
    {γ0 : ℝ} (hγ0_pos : 0 < γ0)
    {αTrial βTrial : ℕ → ℝ}
    (hα_ge : ∀ j, params.αMin ≤ αTrial j)
    (hβ_ge : ∀ j, params.βMin ≤ βTrial j)
    (hβ_le : ∀ j, βTrial j ≤ params.βMax)
    {xTrial : ℕ → X}
    (hxTrial : ∀ j, xTrial j ∈ VariationalAnalysis.highOrderProxOp g 2
      (nmpgBacktrackGamma γ0 βTrial j)
      (xPrev - nmpgBacktrackGamma γ0 βTrial j • gradient f xPrev))
    (hNotM : ¬ IsMStationary (TauCeti.erealCompositeObj f g) xPrev) :
    ∃ m : ℕ, TauCeti.compositeObj f g (xTrial m) ≤
      ΦPrev - nmpgDelta (αTrial m) (nmpgBacktrackGamma γ0 βTrial m) xPrev (xTrial m) := by
  by_contra hnone
  push Not at hnone
  let γSeq : ℕ → ℝ := nmpgBacktrackGamma γ0 βTrial
  obtain ⟨hγ_pos, hγ_lim⟩ := nmpgBacktrackGamma_pos_and_tendsto_zero hγ0_pos hβ_ge hβ_le
  obtain ⟨_, hz_lim, hg_lim, hfpr_lim⟩ :=
    ls_rejected_forall_implies_fpr_tendsto_zero hf hg_prop hg_lsc hg_prox hxPrev hΦPrev
      hγ_pos hγ_lim hα_ge hxTrial hnone
  let dSeq : ℕ → X := fun j ↦ (1 / γSeq j) • (xPrev - xTrial j) - gradient f xPrev
  have hd_mem : ∀ j : ℕ, innerSL ℝ (dSeq j) ∈ VariationalAnalysis.limitingSubdiff g (xTrial j) :=
    fun j ↦ VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff g (xTrial j)
      (mem_innerFrechetSubdiff_of_mem_proxOp (hγ_pos j) (hxTrial j)).2
  have hscaled_lim : Tendsto (fun j ↦ (1 / γSeq j) • (xPrev - xTrial j)) atTop (𝓝 (0 : X)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine hfpr_lim.congr fun j ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 (hγ_pos j).le), norm_sub_rev]
  have hd_lim : Tendsto dSeq atTop (𝓝 (-gradient f xPrev)) := by
    simpa only [zero_sub] using hscaled_lim.sub tendsto_const_nhds
  have hdual_lim :
      Tendsto (fun j ↦ innerSL ℝ (dSeq j)) atTop (𝓝 (innerSL ℝ (-gradient f xPrev))) :=
    ((innerSL ℝ).continuous.tendsto (-gradient f xPrev)).comp hd_lim
  have hlim_subdiff :
      innerSL ℝ (-gradient f xPrev) ∈ VariationalAnalysis.limitingSubdiff g xPrev :=
    VariationalAnalysis.mem_limitingSubdiff_of_tendsto (hg_prop.ne_bot xPrev) hxPrev
      hd_mem hz_lim hg_lim hdual_lim
  have hinner_subdiff :
      (0 : X) - gradient f xPrev ∈ VariationalAnalysis.innerLimitingSubdiff g xPrev := by
    rw [zero_sub, VariationalAnalysis.mem_innerLimitingSubdiff_iff]
    exact hlim_subdiff
  exact hNotM ((mem_innerLimitingSubdiff_erealCompositeObj_iff hf.contDiffAt).2 hinner_subdiff)

/-- Constructs an accepted backtracking step `NMPGBacktrackAccept` via `Nat.find` when `xPrev` is
not M-stationary for `f + g`. -/
def backtrackAccept_of_not_isMStationary
    {params : NMPGParams} {f : X → ℝ} {g : X → EReal} {xPrev : X} {ΦPrev : ℝ}
    (hf : ContDiff ℝ 1 f)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_lsc : LowerSemicontinuous g)
    (hg_prox : VariationalAnalysis.IsHighOrderProxBounded g 2)
    (hxPrev : xPrev ∈ effDom g)
    (hΦPrev : TauCeti.compositeObj f g xPrev ≤ ΦPrev)
    {γ0 : ℝ} (hγ0_ge : params.γMin ≤ γ0) (hγ0_le : γ0 ≤ params.γMax)
    {αTrial βTrial : ℕ → ℝ}
    (hα_ge : ∀ j, params.αMin ≤ αTrial j) (hα_le : ∀ j, αTrial j ≤ params.αMax)
    (hβ_ge : ∀ j, params.βMin ≤ βTrial j) (hβ_le : ∀ j, βTrial j ≤ params.βMax)
    {xTrial : ℕ → X}
    (hxTrial : ∀ j, xTrial j ∈ VariationalAnalysis.highOrderProxOp g 2
      (nmpgBacktrackGamma γ0 βTrial j)
      (xPrev - nmpgBacktrackGamma γ0 βTrial j • gradient f xPrev))
    {p : ℝ} (hp_ge : params.pMin ≤ p) (hp_le : p ≤ 1)
    (hNotM : ¬ IsMStationary (TauCeti.erealCompositeObj f g) xPrev) :
    NMPGBacktrackAccept params f g xPrev ΦPrev :=
  let hex : ∃ m : ℕ, TauCeti.compositeObj f g (xTrial m) ≤
      ΦPrev - nmpgDelta (αTrial m) (nmpgBacktrackGamma γ0 βTrial m) xPrev (xTrial m) :=
    exists_ls_accept_of_not_isMStationary hf hg_prop hg_lsc hg_prox hxPrev hΦPrev
      (params.γMin_pos.trans_le hγ0_ge) hα_ge hβ_ge hβ_le hxTrial hNotM
  let m : ℕ := @Nat.find _ (Classical.decPred _) hex
  { backtrackCount := m
    γ0 := γ0
    γ0_ge := hγ0_ge
    γ0_le := hγ0_le
    αTrial := αTrial
    αTrial_ge := hα_ge
    αTrial_le := hα_le
    βTrial := βTrial
    βTrial_ge := hβ_ge
    βTrial_le := hβ_le
    xTrial := xTrial
    xTrial_mem := fun j _ ↦ hxTrial j
    ls_rejected := fun j hj ↦ not_le.1 (@Nat.find_min _ (Classical.decPred _) hex j hj)
    ls_accepted := @Nat.find_spec _ (Classical.decPred _) hex
    p := p
    p_ge := hp_ge
    p_le := hp_le }

end NonMStationary

/-! ### Finite Backtracking Termination: Local Lipschitz Gradient Case -/

section LocalLipschitz

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

private lemma apply_le_add_inner_add_div_norm_sq_ball
    {f : X → ℝ} {xPrev : X} {r : ℝ} {L : ℝ≥0}
    (hf : ContDiff ℝ 1 f)
    (hlip : LipschitzOnWith L (gradient f) (Metric.ball xPrev r))
    {z : X} (hz : z ∈ Metric.ball xPrev r) :
    f z ≤ f xPrev + ⟪gradient f xPrev, z - xPrev⟫ + (L : ℝ) / 2 * ‖z - xPrev‖ ^ 2 := by
  let φ : ℝ → ℝ := f ∘ AffineMap.lineMap (k := ℝ) xPrev z
  let B : ℝ → ℝ := fun t ↦
    f xPrev + t * ⟪gradient f xPrev, z - xPrev⟫ + (L : ℝ) * ‖z - xPrev‖ ^ 2 * (t * t / 2)
  have hφ : ∀ t : ℝ,
      HasDerivAt φ ⟪gradient f (AffineMap.lineMap (k := ℝ) xPrev z t), z - xPrev⟫ t := fun t ↦ by
    have hd : HasDerivAt φ
        ((fderiv ℝ f (AffineMap.lineMap (k := ℝ) xPrev z t)) (z - xPrev)) t :=
      HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := X) (E := ℝ) t
        ((hf.differentiable one_ne_zero (AffineMap.lineMap (k := ℝ) xPrev z t)).hasFDerivAt)
        AffineMap.hasDerivAt_lineMap
    rwa [← inner_gradient_left] at hd
  have hB : ∀ t : ℝ,
      HasDerivAt B (⟪gradient f xPrev, z - xPrev⟫ + (L : ℝ) * ‖z - xPrev‖ ^ 2 * t) t :=
    fun t ↦ by
      have hid := (hasDerivAt_id' t).mul_const ⟪gradient f xPrev, z - xPrev⟫
      rw [one_mul] at hid
      have hss : HasDerivAt ((fun s : ℝ ↦ s) * (fun s : ℝ ↦ s)) (1 * t + t * 1) t :=
        HasDerivAt.mul (hasDerivAt_id' t) (hasDerivAt_id' t)
      change HasDerivAt (fun s : ℝ ↦ s * s) (1 * t + t * 1) t at hss
      have hcm := (hss.div_const (2 : ℝ)).const_mul ((L : ℝ) * ‖z - xPrev‖ ^ 2)
      rw [show (L : ℝ) * ‖z - xPrev‖ ^ 2 * ((1 * t + t * 1) / 2) =
        (L : ℝ) * ‖z - xPrev‖ ^ 2 * t by ring] at hcm
      exact (hid.const_add (f xPrev)).add hcm
  have hr_pos : 0 < r := (dist_nonneg).trans_lt (Metric.mem_ball.1 hz)
  have hx_ball : xPrev ∈ Metric.ball xPrev r := Metric.mem_ball_self hr_pos
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ⟪gradient f (AffineMap.lineMap (k := ℝ) xPrev z t), z - xPrev⟫ ≤
        ⟪gradient f xPrev, z - xPrev⟫ + (L : ℝ) * ‖z - xPrev‖ ^ 2 * t := by
    intro t ht
    have hline_sub : AffineMap.lineMap (k := ℝ) xPrev z t - xPrev = t • (z - xPrev) := by
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_right]
    have hline_ball : AffineMap.lineMap (k := ℝ) xPrev z t ∈ Metric.ball xPrev r := by
      rw [Metric.mem_ball, dist_eq_norm, hline_sub, norm_smul, Real.norm_of_nonneg ht.1]
      have hle : t * ‖z - xPrev‖ ≤ 1 * ‖z - xPrev‖ :=
        mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg _)
      rw [one_mul] at hle
      exact hle.trans_lt (by simpa only [Metric.mem_ball, dist_eq_norm] using hz)
    have hlip_t := hlip.dist_le_mul (AffineMap.lineMap (k := ℝ) xPrev z t) hline_ball xPrev hx_ball
    rw [dist_eq_norm, dist_eq_norm, hline_sub, norm_smul, Real.norm_of_nonneg ht.1] at hlip_t
    have hcs := real_inner_le_norm
      (gradient f (AffineMap.lineMap (k := ℝ) xPrev z t) - gradient f xPrev) (z - xPrev)
    rw [inner_sub_left] at hcs
    have hmul : ‖gradient f (AffineMap.lineMap (k := ℝ) xPrev z t) - gradient f xPrev‖ *
        ‖z - xPrev‖ ≤ (L : ℝ) * ‖z - xPrev‖ ^ 2 * t := by
      nlinarith [mul_le_mul_of_nonneg_right hlip_t (norm_nonneg (z - xPrev))]
    linarith
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (fun t _ ↦ (hφ t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hφ t).hasDerivWithinAt) (by simp [φ, B])
    (fun t _ ↦ (hB t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hB t).hasDerivWithinAt) hbound (right_mem_Icc.2 zero_le_one)
  have hφ1 : φ 1 = f z := by simp only [φ, Function.comp_apply, AffineMap.lineMap_apply_one]
  have hB1 : B 1 = f xPrev + ⟪gradient f xPrev, z - xPrev⟫ + (L : ℝ) / 2 * ‖z - xPrev‖ ^ 2 := by
    simp only [B, one_mul]
    ring
  rwa [hφ1, hB1] at hle

/-- If `∇f` is locally Lipschitz in a neighborhood of `xPrev ∈ effDom g` with
`compositeObj f g xPrev ≤ ΦPrev`, then any proximal backtracking trial sequence satisfies the
line-search acceptance inequality in finitely many steps. -/
theorem exists_ls_accept_of_locallyLipschitzAt
    {params : NMPGParams} {f : X → ℝ} {g : X → EReal} {xPrev : X} {ΦPrev : ℝ}
    (hf : ContDiff ℝ 1 f)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_lsc : LowerSemicontinuous g)
    (hg_prox : VariationalAnalysis.IsHighOrderProxBounded g 2)
    (hxPrev : xPrev ∈ effDom g)
    (hΦPrev : TauCeti.compositeObj f g xPrev ≤ ΦPrev)
    {γ0 : ℝ} (hγ0_pos : 0 < γ0)
    {αTrial βTrial : ℕ → ℝ}
    (hα_ge : ∀ j, params.αMin ≤ αTrial j)
    (hβ_ge : ∀ j, params.βMin ≤ βTrial j)
    (hβ_le : ∀ j, βTrial j ≤ params.βMax)
    {xTrial : ℕ → X}
    (hxTrial : ∀ j, xTrial j ∈ VariationalAnalysis.highOrderProxOp g 2
      (nmpgBacktrackGamma γ0 βTrial j)
      (xPrev - nmpgBacktrackGamma γ0 βTrial j • gradient f xPrev))
    (hlip : ∃ L : ℝ≥0, ∃ U ∈ 𝓝 xPrev, LipschitzOnWith L (gradient f) U) :
    ∃ m : ℕ, TauCeti.compositeObj f g (xTrial m) ≤
      ΦPrev - nmpgDelta (αTrial m) (nmpgBacktrackGamma γ0 βTrial m) xPrev (xTrial m) := by
  obtain ⟨L, U, hU, hLip⟩ := hlip
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 hU
  let γSeq : ℕ → ℝ := nmpgBacktrackGamma γ0 βTrial
  obtain ⟨hγ_pos, hγ_lim⟩ := nmpgBacktrackGamma_pos_and_tendsto_zero hγ0_pos hβ_ge hβ_le
  obtain ⟨hz_tend, _⟩ :=
    tendsto_proxOp_of_tendsto_zero hg_prop hg_lsc hg_prox hxPrev hγ_pos hγ_lim hxTrial
  have hL_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hγ_cut_pos : 0 < params.αMin / ((L : ℝ) + 1) := div_pos params.αMin_pos hL_pos
  have hev_ball : ∀ᶠ j in atTop, xTrial j ∈ Metric.ball xPrev r :=
    hz_tend.eventually (Metric.ball_mem_nhds xPrev hr_pos)
  have hev_γ : ∀ᶠ j in atTop, γSeq j < params.αMin / ((L : ℝ) + 1) :=
    (tendsto_order.1 hγ_lim).2 (params.αMin / ((L : ℝ) + 1)) hγ_cut_pos
  obtain ⟨m, hm_ball, hm_γ⟩ := (hev_ball.and hev_γ).exists
  refine ⟨m, ?_⟩
  have hquad := apply_le_add_inner_add_div_norm_sq_ball hf (hLip.mono hr_sub) hm_ball
  have hprox := proxOp2_toReal_le_self (hγ_pos m) (hxTrial m) (hg_prop.ne_bot xPrev) hxPrev
  have hL_le : (L : ℝ) / 2 ≤ αTrial m / (2 * γSeq m) := by
    have h1 : γSeq m * ((L : ℝ) + 1) ≤ params.αMin := (lt_div_iff₀ hL_pos).1 hm_γ |>.le
    have h2 : γSeq m * (L : ℝ) ≤ αTrial m := by
      have hγm_nn : 0 ≤ γSeq m := (hγ_pos m).le
      nlinarith [hα_ge m]
    rw [div_le_div_iff₀ two_pos (mul_pos two_pos (hγ_pos m))]
    linarith
  have hquad_alpha : (L : ℝ) / 2 * ‖xTrial m - xPrev‖ ^ 2 ≤
      αTrial m / (2 * γSeq m) * ‖xTrial m - xPrev‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hL_le (sq_nonneg _)
  rw [TauCeti.compositeObj_def] at hΦPrev ⊢
  rw [nmpgDelta_def]
  have hcalc : (1 - αTrial m) / (2 * γSeq m) * ‖xTrial m - xPrev‖ ^ 2 =
      ‖xTrial m - xPrev‖ ^ 2 / (2 * γSeq m) -
        αTrial m / (2 * γSeq m) * ‖xTrial m - xPrev‖ ^ 2 := by ring
  dsimp only [γSeq] at hprox hquad_alpha hcalc
  linarith

/-- Constructs an accepted backtracking step `NMPGBacktrackAccept` via `Nat.find` when `∇f` is
locally Lipschitz in a neighborhood of `xPrev`. -/
def backtrackAccept_of_locallyLipschitzAt
    {params : NMPGParams} {f : X → ℝ} {g : X → EReal} {xPrev : X} {ΦPrev : ℝ}
    (hf : ContDiff ℝ 1 f)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_lsc : LowerSemicontinuous g)
    (hg_prox : VariationalAnalysis.IsHighOrderProxBounded g 2)
    (hxPrev : xPrev ∈ effDom g)
    (hΦPrev : TauCeti.compositeObj f g xPrev ≤ ΦPrev)
    {γ0 : ℝ} (hγ0_ge : params.γMin ≤ γ0) (hγ0_le : γ0 ≤ params.γMax)
    {αTrial βTrial : ℕ → ℝ}
    (hα_ge : ∀ j, params.αMin ≤ αTrial j) (hα_le : ∀ j, αTrial j ≤ params.αMax)
    (hβ_ge : ∀ j, params.βMin ≤ βTrial j) (hβ_le : ∀ j, βTrial j ≤ params.βMax)
    {xTrial : ℕ → X}
    (hxTrial : ∀ j, xTrial j ∈ VariationalAnalysis.highOrderProxOp g 2
      (nmpgBacktrackGamma γ0 βTrial j)
      (xPrev - nmpgBacktrackGamma γ0 βTrial j • gradient f xPrev))
    {p : ℝ} (hp_ge : params.pMin ≤ p) (hp_le : p ≤ 1)
    (hlip : ∃ L : ℝ≥0, ∃ U ∈ 𝓝 xPrev, LipschitzOnWith L (gradient f) U) :
    NMPGBacktrackAccept params f g xPrev ΦPrev :=
  let hex : ∃ m : ℕ, TauCeti.compositeObj f g (xTrial m) ≤
      ΦPrev - nmpgDelta (αTrial m) (nmpgBacktrackGamma γ0 βTrial m) xPrev (xTrial m) :=
    exists_ls_accept_of_locallyLipschitzAt hf hg_prop hg_lsc hg_prox hxPrev hΦPrev
      (params.γMin_pos.trans_le hγ0_ge) hα_ge hβ_ge hβ_le hxTrial hlip
  let m : ℕ := @Nat.find _ (Classical.decPred _) hex
  { backtrackCount := m
    γ0 := γ0
    γ0_ge := hγ0_ge
    γ0_le := hγ0_le
    αTrial := αTrial
    αTrial_ge := hα_ge
    αTrial_le := hα_le
    βTrial := βTrial
    βTrial_ge := hβ_ge
    βTrial_le := hβ_le
    xTrial := xTrial
    xTrial_mem := fun j _ ↦ hxTrial j
    ls_rejected := fun j hj ↦ not_le.1 (@Nat.find_min _ (Classical.decPred _) hex j hj)
    ls_accepted := @Nat.find_spec _ (Classical.decPred _) hex
    p := p
    p_ge := hp_ge
    p_le := hp_le }

end LocalLipschitz

/-! ### Positive Stopping Tolerance, Combined Well-Definedness, and Infinite Traces -/

section PositiveEpsAndCombined

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- For any positive tolerance `0 < ε`, any proximal backtracking trial sequence from
`xPrev ∈ effDom g` with `compositeObj f g xPrev ≤ ΦPrev` triggers either the residual stopping
criterion `nmpgResidual ≤ ε` or line-search acceptance in finitely many steps. -/
theorem exists_termination_or_ls_accept_of_pos_eps
    {params : NMPGParams} {f : X → ℝ} {g : X → EReal} {xPrev : X} {ΦPrev : ℝ}
    (hf : ContDiff ℝ 1 f)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_lsc : LowerSemicontinuous g)
    (hg_prox : VariationalAnalysis.IsHighOrderProxBounded g 2)
    (hxPrev : xPrev ∈ effDom g)
    (hΦPrev : TauCeti.compositeObj f g xPrev ≤ ΦPrev)
    {γ0 : ℝ} (hγ0_pos : 0 < γ0)
    {αTrial βTrial : ℕ → ℝ}
    (hα_ge : ∀ j, params.αMin ≤ αTrial j)
    (hβ_ge : ∀ j, params.βMin ≤ βTrial j)
    (hβ_le : ∀ j, βTrial j ≤ params.βMax)
    {xTrial : ℕ → X}
    (hxTrial : ∀ j, xTrial j ∈ VariationalAnalysis.highOrderProxOp g 2
      (nmpgBacktrackGamma γ0 βTrial j)
      (xPrev - nmpgBacktrackGamma γ0 βTrial j • gradient f xPrev))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, nmpgResidual f xPrev (nmpgBacktrackGamma γ0 βTrial m) (xTrial m) ≤ ε ∨
      TauCeti.compositeObj f g (xTrial m) ≤
        ΦPrev - nmpgDelta (αTrial m) (nmpgBacktrackGamma γ0 βTrial m) xPrev (xTrial m) := by
  by_cases hls : ∃ m : ℕ, TauCeti.compositeObj f g (xTrial m) ≤
      ΦPrev - nmpgDelta (αTrial m) (nmpgBacktrackGamma γ0 βTrial m) xPrev (xTrial m)
  · obtain ⟨m, hm⟩ := hls
    exact ⟨m, Or.inr hm⟩
  · push Not at hls
    let γSeq : ℕ → ℝ := nmpgBacktrackGamma γ0 βTrial
    obtain ⟨hγ_pos, hγ_lim⟩ := nmpgBacktrackGamma_pos_and_tendsto_zero hγ0_pos hβ_ge hβ_le
    obtain ⟨_, hz_lim, _, hfpr_lim⟩ :=
      ls_rejected_forall_implies_fpr_tendsto_zero hf hg_prop hg_lsc hg_prox hxPrev hΦPrev
        hγ_pos hγ_lim hα_ge hxTrial hls
    have hgrad_diff_lim :
        Tendsto (fun j ↦ ‖gradient f xPrev - gradient f (xTrial j)‖) atTop (𝓝 0) := by
      have hcont : Continuous (gradient f) := hf.continuous_gradient one_ne_zero
      simpa only [Function.comp_def, sub_self, norm_zero] using
        ((tendsto_const_nhds (x := gradient f xPrev)).sub ((hcont.tendsto xPrev).comp hz_lim)).norm
    have hres_bound : ∀ j : ℕ,
        nmpgResidual f xPrev (γSeq j) (xTrial j) ≤
          (1 / γSeq j) * ‖xTrial j - xPrev‖ + ‖gradient f xPrev - gradient f (xTrial j)‖ := by
      intro j
      rw [nmpgResidual_def]
      have hrew : (1 / γSeq j) • (xTrial j - xPrev) - gradient f (xTrial j) + gradient f xPrev =
          (1 / γSeq j) • (xTrial j - xPrev) + (gradient f xPrev - gradient f (xTrial j)) := by
        abel
      rw [hrew]
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 (hγ_pos j).le)]
    have hsum_lim :
        Tendsto (fun j ↦
          (1 / γSeq j) * ‖xTrial j - xPrev‖ + ‖gradient f xPrev - gradient f (xTrial j)‖)
          atTop (𝓝 0) := by
      simpa only [add_zero] using hfpr_lim.add hgrad_diff_lim
    have hres_lim : Tendsto (fun j ↦ nmpgResidual f xPrev (γSeq j) (xTrial j)) atTop (𝓝 0) :=
      squeeze_zero (fun j ↦ nmpgResidual_nonneg _ _ _ _) hres_bound hsum_lim
    obtain ⟨m, hm⟩ := ((tendsto_order.1 hres_lim).2 ε hε).exists
    exact ⟨m, Or.inl hm.le⟩

/-- Combined inner-loop finite-termination theorem: under `ContDiff ℝ 1 f`, properness, lower
semicontinuity, and quadratic prox-boundedness of `g`, and state invariants `xPrev ∈ effDom g` and
`compositeObj f g xPrev ≤ ΦPrev`, if `xPrev` is not M-stationary, `∇f` is locally Lipschitz near
`xPrev`, or `0 < ε`, then the inner backtracking loop terminates in finitely many steps via either
line-search acceptance or the `ε`-residual stopping criterion. -/
theorem wellDefinedness_step
    {params : NMPGParams} {f : X → ℝ} {g : X → EReal} {xPrev : X} {ΦPrev : ℝ}
    (hf : ContDiff ℝ 1 f)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_lsc : LowerSemicontinuous g)
    (hg_prox : VariationalAnalysis.IsHighOrderProxBounded g 2)
    (hxPrev : xPrev ∈ effDom g)
    (hΦPrev : TauCeti.compositeObj f g xPrev ≤ ΦPrev)
    {γ0 : ℝ} (hγ0_pos : 0 < γ0)
    {αTrial βTrial : ℕ → ℝ}
    (hα_ge : ∀ j, params.αMin ≤ αTrial j)
    (hβ_ge : ∀ j, params.βMin ≤ βTrial j)
    (hβ_le : ∀ j, βTrial j ≤ params.βMax)
    {xTrial : ℕ → X}
    (hxTrial : ∀ j, xTrial j ∈ VariationalAnalysis.highOrderProxOp g 2
      (nmpgBacktrackGamma γ0 βTrial j)
      (xPrev - nmpgBacktrackGamma γ0 βTrial j • gradient f xPrev))
    (ε : ℝ)
    (hcase : ¬ IsMStationary (TauCeti.erealCompositeObj f g) xPrev ∨
      (∃ L : ℝ≥0, ∃ U ∈ 𝓝 xPrev, LipschitzOnWith L (gradient f) U) ∨
      0 < ε) :
    ∃ m : ℕ, TauCeti.compositeObj f g (xTrial m) ≤
        ΦPrev - nmpgDelta (αTrial m) (nmpgBacktrackGamma γ0 βTrial m) xPrev (xTrial m) ∨
      (0 < ε ∧ nmpgResidual f xPrev (nmpgBacktrackGamma γ0 βTrial m) (xTrial m) ≤ ε) := by
  rcases hcase with hNotM | hLip | hε
  · obtain ⟨m, hm⟩ := exists_ls_accept_of_not_isMStationary hf hg_prop hg_lsc hg_prox hxPrev hΦPrev
      hγ0_pos hα_ge hβ_ge hβ_le hxTrial hNotM
    exact ⟨m, Or.inl hm⟩
  · obtain ⟨m, hm⟩ := exists_ls_accept_of_locallyLipschitzAt hf hg_prop hg_lsc hg_prox hxPrev hΦPrev
      hγ0_pos hα_ge hβ_ge hβ_le hxTrial hLip
    exact ⟨m, Or.inl hm⟩
  · obtain ⟨m, hm⟩ := exists_termination_or_ls_accept_of_pos_eps hf hg_prop hg_lsc hg_prox hxPrev
      hΦPrev hγ0_pos hα_ge hβ_ge hβ_le hxTrial hε
    rcases hm with hres | hacc
    · exact ⟨m, Or.inr ⟨hε, hres⟩⟩
    · exact ⟨m, Or.inl hacc⟩

end PositiveEpsAndCombined

section TraceConstruction

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

/-- Constructs a concrete infinite `NMPGTrace params f g x0` starting from any `x0 ∈ effDom g`
under `ContDiff ℝ 1 f`, `LocallyLipschitz (gradient f)`, properness and lower semicontinuity of `g`,
and the threshold bound `ENNReal.ofReal params.γMax < highOrderProxThreshold g 2`. -/
def nmpgTraceOfLocallyLipschitz
    {params : NMPGParams} {f : X → ℝ} {g : X → EReal} {x0 : X}
    (hx0 : x0 ∈ effDom g)
    (hf : ContDiff ℝ 1 f)
    (hf_lip : LocallyLipschitz (gradient f))
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_lsc : LowerSemicontinuous g)
    (hγMax : ENNReal.ofReal params.γMax < VariationalAnalysis.highOrderProxThreshold g 2) :
    NMPGTrace params f g x0 :=
  let hg_prox : VariationalAnalysis.IsHighOrderProxBounded g 2 :=
    isHighOrderProxBounded_two_of_γMax_lt_threshold hγMax
  let hex (xPrev : X) (j : ℕ) :
      (VariationalAnalysis.highOrderProxOp g 2
        (nmpgBacktrackGamma params.γMin (fun _ ↦ params.βMin) j)
        (xPrev - nmpgBacktrackGamma params.γMin (fun _ ↦ params.βMin) j •
          gradient f xPrev)).Nonempty :=
    nonempty_proxOp_of_le_γMax hg_prop hg_lsc hγMax
      (nmpgBacktrackGamma_pos params.γMin_pos (fun _ ↦ params.βMin_pos) j)
      ((nmpgBacktrackGamma_le_init params.γMin_pos.le (fun _ ↦ params.βMin_pos.le)
        (fun _ ↦ params.βMin_lt_one.le) j).trans params.γMin_le_γMax)
      _
  let nextStep (q : {q : X × ℝ // q.1 ∈ effDom g ∧ TauCeti.compositeObj f g q.1 ≤ q.2}) :
      NMPGBacktrackAccept params f g q.1.1 q.1.2 :=
    backtrackAccept_of_locallyLipschitzAt hf hg_prop hg_lsc hg_prox q.2.1 q.2.2
      le_rfl params.γMin_le_γMax (fun _ ↦ le_rfl) (fun _ ↦ params.αMin_le_αMax)
      (fun _ ↦ le_rfl) (fun _ ↦ params.βMin_le_βMax)
      (xTrial := fun j ↦ (hex q.1.1 j).some)
      (fun j ↦ (hex q.1.1 j).some_mem)
      le_rfl params.pMin_le_one (hf_lip q.1.1)
  let build : ℕ → Σ q : {q : X × ℝ // q.1 ∈ effDom g ∧ TauCeti.compositeObj f g q.1 ≤ q.2},
      NMPGBacktrackAccept params f g q.1.1 q.1.2 :=
    Nat.rec
      ⟨⟨(x0, TauCeti.compositeObj f g x0), hx0, le_rfl⟩,
        nextStep ⟨(x0, TauCeti.compositeObj f g x0), hx0, le_rfl⟩⟩
      (fun _ cur ↦
        let qNext : {q : X × ℝ // q.1 ∈ effDom g ∧ TauCeti.compositeObj f g q.1 ≤ q.2} :=
          ⟨(cur.2.xNext, cur.2.ΦNext), cur.2.xNext_mem_effDom.1, by
            have hacc : TauCeti.compositeObj f g cur.2.xNext ≤ cur.1.1.2 := by
              have h1 : TauCeti.compositeObj f g cur.2.xNext ≤ cur.1.1.2 - cur.2.δ :=
                cur.2.ls_accepted
              linarith [cur.2.δ_nonneg]
            have hp0 : 0 ≤ cur.2.p := params.pMin_pos.le.trans cur.2.p_ge
            have hp1 : 0 ≤ 1 - cur.2.p := sub_nonneg.2 cur.2.p_le
            have hΦ : cur.2.ΦNext = (1 - cur.2.p) * cur.1.1.2 +
                cur.2.p * TauCeti.compositeObj f g cur.2.xNext := rfl
            nlinarith⟩
        ⟨qNext, nextStep qNext⟩)
  { x := fun k ↦ (build k).1.1.1
    Φ := fun k ↦ (build k).1.1.2
    step := fun k ↦ (build k).2
    x0_mem := hx0
    x_zero := rfl
    Φ_zero := rfl
    x_succ := fun _ ↦ rfl
    Φ_succ := fun _ ↦ rfl }

/-- Existence of an infinite `NMPGTrace` starting from any `x0 ∈ effDom g` under `ContDiff ℝ 1 f`,
`LocallyLipschitz (gradient f)`, properness and lower semicontinuity of `g`, and the stepsize
threshold `ENNReal.ofReal params.γMax < VariationalAnalysis.highOrderProxThreshold g 2`. -/
theorem exists_nmpgTrace_of_locallyLipschitz
    {params : NMPGParams} {f : X → ℝ} {g : X → EReal} {x0 : X}
    (hx0 : x0 ∈ effDom g)
    (hf : ContDiff ℝ 1 f)
    (hf_lip : LocallyLipschitz (gradient f))
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_lsc : LowerSemicontinuous g)
    (hγMax : ENNReal.ofReal params.γMax < VariationalAnalysis.highOrderProxThreshold g 2) :
    Nonempty (NMPGTrace params f g x0) :=
  ⟨nmpgTraceOfLocallyLipschitz hx0 hf hf_lip hg_prop hg_lsc hγMax⟩

end TraceConstruction

end Papers.arxiv_2211_04827
end
