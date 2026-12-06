module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Bisewski and Grigori Jasnovidov,
   "On the speed of convergence of Piterbarg constants", arXiv:2209.13972v1,
   https://arxiv.org/abs/2209.13972. Original paper copyright (c) 2022 Krzysztof Bisewski and
   Grigori Jasnovidov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode for the
   disclaimer of warranties in Section 5). Modifications: mathematical statements and proofs
   translated and formalized in Lean 4; no endorsement by the original authors is implied.
   See Papers/arxiv_2209_13972/README.md for full attribution details. -/

public import PaperLib.Probability.Gaussian.Extreme.GaussianWalkAsymptotics
public import Papers.arxiv_2209_13972.Defs

import PaperLib.Probability.BrownianMotion.ReflectionHitting.IncrementTail
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Exact Brownian Speed of Convergence of Piterbarg Constants (`arXiv:2209.13972v1`)

This module formalizes under standard Lean axioms the exact `√δ` small-mesh asymptotic expansion
of discrete Piterbarg constants in the Brownian case `α = 1` (`arXiv:2209.13972v1`, Section 2.2
and Section 3):

1. **Positivity of the Euler–Riemann zeta constant**: `0 < -(riemannZeta (1 / 2)).re / √Real.pi`
   (`neg_riemannZeta_half_re_div_sqrt_pi_pos`), with `(riemannZeta (1 / 2)).im = 0`
   (`riemannZeta_half_im_eq_zero`).
2. **Discrete-grid MGF identification at `α = 1`**: for `IsTwoSidedFBM (1 / 2) B P`,
   `0 < δ`, and `0 < d`, `U_δ = sup_{k ∈ ℕ} Z_1(k δ)` equals `walkAllTimeMax` of the i.i.d.
   `N(-(1 + d) δ, 2 δ)` step sequence `P`-almost surely, giving `∫ ω, exp (θ * U_δ ω) ∂P =
   gaussianWalkMGF θ ((1 + d) / 2) (2 * δ)` (`θ < 1 + d`) and
   `discretePiterbargConst B P 1 δ d (Set.Ici 0) = gaussianWalkMGF 1 ((1 + d) / 2) (2 * δ)`.
3. **One-sided and two-sided exact `√δ` asymptotics**: Siegmund's walk MGF asymptotic at `θ = 1`
   settles `K = Set.Ici 0`, and decomposing `a^2 - b^2 = 2 a (a - b) - (a - b)^2` into a Laplace
   term at `θ = -d` and an `o(√δ)` stretched-exponential remainder settles `K = Set.univ`, giving
   `P_1(d, K) - P_1^δ(d, K) ~ -(ζ(1 / 2).re / √π) √δ P_1^δ(d, K)` (`K = Set.Ici 0 ∨ K = Set.univ`).

## Main declarations

* `Papers.arxiv_2209_13972.neg_riemannZeta_half_re_div_sqrt_pi_pos`,
  `Papers.arxiv_2209_13972.ae_sSup_nat_grid_one_eq_walkAllTimeMax`,
  `Papers.arxiv_2209_13972.integral_exp_mul_sSup_nat_grid_one_eq_gaussianWalkMGF`,
  `Papers.arxiv_2209_13972.discretePiterbargConst_one_Ici_eq_gaussianWalkMGF`.
* `Papers.arxiv_2209_13972.tendsto_piterbargConst_one_Ici_sub_div_sqrt`,
  `Papers.arxiv_2209_13972.piterbargConst_one_Ici_sub_discrete_isEquivalent`,
  `Papers.arxiv_2209_13972.tendsto_piterbargConst_one_univ_sub_div_sqrt`,
  `Papers.arxiv_2209_13972.piterbargConst_one_univ_sub_discrete_isEquivalent`,
  `Papers.arxiv_2209_13972.tendsto_piterbargConst_one_sub_div_sqrt`,
  `Papers.arxiv_2209_13972.tendsto_piterbargConst_one_sub_discrete_div`,
  `Papers.arxiv_2209_13972.piterbargConst_one_sub_discretePiterbargConst_isEquivalent`.

## Source correspondence

* `speed_of_convergence_piterbarg_01_11_2022.tex`
  (`arXiv:2209.13972v1`), Theorem 2.3 (, lines 262–271) and lines 449–517:
  `neg_riemannZeta_half_re_div_sqrt_pi_pos`, `tendsto_piterbargConst_one_Ici_sub_div_sqrt`,
  `piterbargConst_one_Ici_sub_discrete_isEquivalent`,
  `tendsto_piterbargConst_one_univ_sub_div_sqrt`,
  `piterbargConst_one_univ_sub_discrete_isEquivalent`, `tendsto_piterbargConst_one_sub_div_sqrt`,
  `tendsto_piterbargConst_one_sub_discrete_div`,
  `piterbargConst_one_sub_discretePiterbargConst_isEquivalent`.
-/

public section

open Asymptotics Filter Finset MeasureTheory PaperLib.Probability PaperLib.ProbabilityTheory
  ProbabilityTheory Set
open scoped Asymptotics ENNReal NNReal Real Topology

namespace Papers.arxiv_2209_13972

/-! ### 1. Zeta Boundary-Layer Constant Positivity and Ratio-Equivalence Helper -/

section ZetaPositivity

/-- Strict positivity of `-(riemannZeta (1 / 2)).re / √Real.pi` (paired with
`(riemannZeta (1 / 2)).im = 0` from `ProbabilityTheory.riemannZeta_half_im_eq_zero`). -/
theorem neg_riemannZeta_half_re_div_sqrt_pi_pos : 0 < -(riemannZeta (1 / 2)).re / √Real.pi := by
  rw [← siegmundZetaConst_def]; exact siegmundZetaConst_pos

private lemma tendsto_ratio_one_of_tendsto_sub_div_sqrt {L : ℝ} {g : ℝ → ℝ} (hL : 0 < L)
    (htend : Tendsto (fun δ : ℝ ↦ (L - g δ) / √δ) (𝓝[>] 0)
      (𝓝 (-(riemannZeta (1 / 2)).re / √Real.pi * L))) :
    Tendsto (fun δ : ℝ ↦ (L - g δ) / (-(riemannZeta (1 / 2)).re / √Real.pi * √δ * g δ))
      (𝓝[>] 0) (𝓝 1) := by
  let c : ℝ := -(riemannZeta (1 / 2)).re / √Real.pi
  have hc : 0 < c := neg_riemannZeta_half_re_div_sqrt_pi_pos
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have hdiff : Tendsto (fun δ : ℝ ↦ L - g δ) (𝓝[>] 0) (𝓝 0) := by
    have hmul := htend.mul hsqrt; rw [mul_zero] at hmul; refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr hδ).ne'
  have hg : Tendsto g (𝓝[>] 0) (𝓝 L) := by
    have hsub := (tendsto_const_nhds (x := L)).sub hdiff; rw [sub_zero] at hsub
    exact hsub.congr fun δ ↦ sub_sub_cancel L (g δ)
  have hdiv := htend.div (hg.const_mul c) (mul_ne_zero hc.ne' hL.ne')
  rw [div_self (mul_ne_zero hc.ne' hL.ne')] at hdiv; refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ _
  dsimp only [Pi.div_apply, c]; rw [div_div]; congr 1; ring

end ZetaPositivity

/-! ### 2. Discrete-Grid MGF Identification at `α = 1` -/

section DiscreteGridMGF

variable {Ω : Type*} [MeasurableSpace Ω] {B : ℝ → Ω → ℝ} {P : Measure Ω}

omit [MeasurableSpace Ω] in
private lemma sSup_walkSum_univ_eq_walkAllTimeMax (X : ℕ → Ω → ℝ) (ω : Ω) :
    sSup ((fun k : ℕ ↦ walkSum X k ω) '' Set.univ) = walkAllTimeMax X ω := by
  have hbdd_iff : BddAbove ((fun k : ℕ ↦ walkSum X k ω) '' Set.univ) ↔
      BddAbove (Set.range fun m : ℕ ↦ walkMax X m ω) := by
    refine ⟨fun ⟨M, hM⟩ ↦ ⟨M, ?_⟩, fun ⟨M, hM⟩ ↦ ⟨M, ?_⟩⟩
    · rintro _ ⟨m, rfl⟩; dsimp only; rw [walkMax_def]
      exact Finset.sup'_le _ _ fun k _ ↦ hM ⟨k, mem_univ k, rfl⟩
    · rintro _ ⟨k, _, rfl⟩; exact (walkSum_le_walkMax X le_rfl ω).trans (hM ⟨k, rfl⟩)
  by_cases hbdd : BddAbove (Set.range fun m : ℕ ↦ walkMax X m ω)
  · have hbddS : BddAbove ((fun k : ℕ ↦ walkSum X k ω) '' Set.univ) := hbdd_iff.mpr hbdd
    refine le_antisymm (csSup_le ⟨walkSum X 0 ω, 0, mem_univ 0, rfl⟩ fun _ ⟨k, _, hk⟩ ↦
      hk ▸ (walkSum_le_walkMax X le_rfl ω).trans (walkMax_le_walkAllTimeMax hbdd k)) ?_
    rw [walkAllTimeMax_def]; refine csSup_le ⟨walkMax X 0 ω, 0, rfl⟩ ?_
    rintro _ ⟨m, rfl⟩; dsimp only; rw [walkMax_def]
    exact Finset.sup'_le _ _ fun k _ ↦ le_csSup hbddS ⟨k, mem_univ k, rfl⟩
  · rw [Real.sSup_of_not_bddAbove (hbdd_iff.not.mpr hbdd), walkAllTimeMax_def,
      Real.sSup_of_not_bddAbove hbdd]

omit [MeasurableSpace Ω] in
private lemma walkSum_grid_increment_eq_piterbargDriftProcess {δ : ℝ} (hδ : 0 ≤ δ) (d : ℝ)
    {ω : Ω} (h0 : B 0 ω = 0) (k : ℕ) :
    walkSum (fun (j : ℕ) ω' ↦
      √2 * (B (((j : ℝ) + 1) * δ) ω' - B ((j : ℝ) * δ) ω') - (1 + d) * δ) k ω =
      piterbargDriftProcess B 1 d ((k : ℝ) * δ) ω := by
  induction k with
  | zero =>
    rw [walkSum_zero, Nat.cast_zero, zero_mul, piterbargDriftProcess_zero B one_ne_zero d ω,
      h0, mul_zero]
  | succ k ih =>
    rw [walkSum_succ, ih, piterbargDriftProcess_apply, piterbargDriftProcess_apply,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hδ),
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg (k + 1)) hδ), Real.rpow_one, Real.rpow_one,
      Nat.cast_add, Nat.cast_one]; ring

/-- For a two-sided Brownian motion `B` (`α = 1`) and `0 ≤ δ`, `sup_{k ∈ ℕ} Z_1(k δ)` equals
`walkAllTimeMax` of the drifted forward grid increments `P`-almost surely. -/
theorem ae_sSup_nat_grid_one_eq_walkAllTimeMax
    (hB : IsTwoSidedFBM (1 / 2) B P) {δ : ℝ} (hδ : 0 ≤ δ) (d : ℝ) :
    (fun ω ↦ sSup ((fun k : ℕ ↦ piterbargDriftProcess B 1 d ((k : ℝ) * δ) ω) '' Set.univ)) =ᵐ[P]
    walkAllTimeMax (fun (k : ℕ) ω ↦
      √2 * (B (((k : ℝ) + 1) * δ) ω - B ((k : ℝ) * δ) ω) - (1 + d) * δ) := by
  filter_upwards [hB.eval_zero_ae_eq_zero (by norm_num)] with ω h0
  have hfn : (fun k : ℕ ↦ piterbargDriftProcess B 1 d ((k : ℝ) * δ) ω) =
      fun k : ℕ ↦ walkSum (fun (j : ℕ) ω' ↦
        √2 * (B (((j : ℝ) + 1) * δ) ω' - B ((j : ℝ) * δ) ω') - (1 + d) * δ) k ω :=
    funext fun k ↦ (walkSum_grid_increment_eq_piterbargDriftProcess hδ d h0 k).symm
  change sSup ((fun k : ℕ ↦ piterbargDriftProcess B 1 d ((k : ℝ) * δ) ω) '' Set.univ) = _
  rw [hfn, sSup_walkSum_univ_eq_walkAllTimeMax]

/-- **Discrete-grid MGF identification at `α = 1`**: for a two-sided Brownian motion `B`, `0 < d`,
`0 < δ`, and `θ < 1 + d`, `exp (θ * U_δ)` is integrable under `P` with mean
`gaussianWalkMGF θ ((1 + d) / 2) (2 * δ)`. -/
theorem integral_exp_mul_sSup_nat_grid_one_eq_gaussianWalkMGF
    (hB : IsTwoSidedFBM (1 / 2) B P)
    {d δ θ : ℝ} (hd : 0 < d) (hδ : 0 < δ) (hθ : θ < 1 + d) :
    Integrable (fun ω ↦ Real.exp
        (θ * sSup ((fun k : ℕ ↦ piterbargDriftProcess B 1 d ((k : ℝ) * δ) ω) '' Set.univ))) P ∧
      ∫ ω, Real.exp
          (θ * sSup ((fun k : ℕ ↦ piterbargDriftProcess B 1 d ((k : ℝ) * δ) ω) '' Set.univ)) ∂P =
        gaussianWalkMGF θ ((1 + d) / 2) (2 * δ) := by
  let X : ℕ → Ω → ℝ := fun k ω ↦
    √2 * (B (((k : ℝ) + 1) * δ) ω - B ((k : ℝ) * δ) ω) - (1 + d) * δ
  have hind : iIndepFun X P := (hB.iIndepFun_grid_increments_of_half hδ).comp
    (fun _ z ↦ √2 * z - (1 + d) * δ) (fun _ ↦ by fun_prop)
  have hX : ∀ j : ℕ, HasLaw (X j) (gaussianReal (-((1 + d) / 2) * (2 * δ)) ((2 * δ).toNNReal)) P :=
    fun j ↦ by
      have hinc := hB.hasLaw_grid_increment_of_half hδ j
      refine ⟨(hinc.aemeasurable.const_mul √2).sub_const ((1 + d) * δ), ?_⟩
      let φ : ℝ → ℝ := (fun y : ℝ ↦ y + -(1 + d) * δ) ∘ fun z : ℝ ↦ √2 * z
      have hφ : Measurable φ := by dsimp [φ]; fun_prop
      rw [show X j = φ ∘ fun ω ↦ B (((j : ℝ) + 1) * δ) ω - B ((j : ℝ) * δ) ω by
          ext ω; dsimp [X, φ]; ring,
        ← AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable hinc.aemeasurable, hinc.map_eq,
        show φ = (fun y : ℝ ↦ y + -(1 + d) * δ) ∘ fun z : ℝ ↦ √2 * z from rfl,
        ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
        gaussianReal_map_add_const]
      congr 1; · ring
      apply NNReal.coe_injective; simp [Real.sq_sqrt zero_le_two, Real.coe_toNNReal δ hδ.le,
        Real.coe_toNNReal (2 * δ) (by positivity)]
  obtain ⟨_, hintW, hEW⟩ := integral_exp_mul_walkAllTimeMax_gaussian_eq hind
    (by linarith : 0 < (1 + d) / 2) (by positivity : 0 < 2 * δ)
    (by linarith : θ < 2 * ((1 + d) / 2)) hX
  have hae_exp : (fun ω ↦ Real.exp (θ * walkAllTimeMax X ω)) =ᵐ[P] fun ω ↦ Real.exp
      (θ * sSup ((fun k : ℕ ↦ piterbargDriftProcess B 1 d ((k : ℝ) * δ) ω) '' Set.univ)) :=
    (ae_sSup_nat_grid_one_eq_walkAllTimeMax hB hδ.le d).symm.mono fun _ hω ↦ by dsimp only; rw [hω]
  exact ⟨hintW.congr hae_exp, (integral_congr_ae hae_exp.symm).trans hEW⟩

/-- **Closed-form one-sided discrete Piterbarg constant at `α = 1`**: for a two-sided Brownian
motion `B`, `0 < δ`, and `0 < d`,
`discretePiterbargConst B P 1 δ d (Set.Ici 0) = gaussianWalkMGF 1 ((1 + d) / 2) (2 * δ)`. -/
theorem discretePiterbargConst_one_Ici_eq_gaussianWalkMGF
    (hB : IsTwoSidedFBM (1 / 2) B P) {δ : ℝ} (hδ : 0 < δ) {d : ℝ} (hd : 0 < d) :
    discretePiterbargConst B P 1 δ d (Set.Ici 0) = gaussianWalkMGF 1 ((1 + d) / 2) (2 * δ) := by
  rw [discretePiterbargConst_one_Ici_eq hB hδ hd]
  simpa only [one_mul] using (integral_exp_mul_sSup_nat_grid_one_eq_gaussianWalkMGF hB hd hδ
    (by linarith : (1 : ℝ) < 1 + d)).2

end DiscreteGridMGF

/-! ### 3. One-Sided Brownian Speed of Convergence (`K = Set.Ici 0`) -/

section OneSidedBrownianSpeed

variable {Ω : Type*} [MeasurableSpace Ω] {B : ℝ → Ω → ℝ} {P : Measure Ω}

private lemma tendsto_piterbarg_gaussianWalkMGF_sub_div_sqrt {θ d : ℝ} (hd : 0 < d)
    (hθ : θ < 1 + d) :
    Tendsto (fun δ : ℝ ↦
        ((1 + d) / (1 + d - θ) - gaussianWalkMGF θ ((1 + d) / 2) (2 * δ)) / √δ)
      (𝓝[>] 0) (𝓝 (θ * siegmundZetaConst * ((1 + d) / (1 + d - θ)))) := by
  have hμ : 0 < (1 + d) / 2 := by linarith
  have hθ' : θ < 2 * ((1 + d) / 2) := by linarith
  have hbase := tendsto_gaussianWalkMGF_sub_div_sqrt hμ hθ'
  have h2 : Tendsto (fun δ : ℝ ↦ 2 * δ) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using
        ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (2 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      exact mul_pos two_pos hδ
  have hcomp := (hbase.comp h2).const_mul √2
  rw [show 2 * ((1 + d) / 2) = 1 + d by ring,
    show √2 * (θ * (siegmundZetaConst / √2) * ((1 + d) / (1 + d - θ))) =
      θ * siegmundZetaConst * ((1 + d) / (1 + d - θ)) by
      field_simp [(Real.sqrt_pos.mpr two_pos).ne']] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  dsimp only [Function.comp_apply]
  rw [Real.sqrt_mul zero_le_two]
  field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr hδ).ne']

/-- **One-sided `√δ` limit for Brownian Piterbarg constants (`K = Set.Ici 0`)**: as `δ → 0+`,
`(piterbargConst B P 1 d (Set.Ici 0) - discretePiterbargConst B P 1 δ d (Set.Ici 0)) / √δ`
converges to `-(riemannZeta (1 / 2)).re / √Real.pi * piterbargConst B P 1 d (Set.Ici 0)`. -/
theorem tendsto_piterbargConst_one_Ici_sub_div_sqrt
    (hB : IsTwoSidedFBM (1 / 2) B P) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun δ : ℝ ↦ (piterbargConst B P 1 d (Set.Ici 0) -
        discretePiterbargConst B P 1 δ d (Set.Ici 0)) / √δ) (𝓝[>] 0)
      (𝓝 (-(riemannZeta (1 / 2)).re / √Real.pi * piterbargConst B P 1 d (Set.Ici 0))) := by
  have hm := tendsto_piterbarg_gaussianWalkMGF_sub_div_sqrt hd (by linarith : (1 : ℝ) < 1 + d)
  have hL : (1 + d) / (1 + d - 1) = piterbargConst B P 1 d (Set.Ici 0) := by
    rw [piterbargConst_one_Ici hB hd]; field_simp [hd.ne']; ring
  rw [show 1 * siegmundZetaConst * ((1 + d) / (1 + d - 1)) =
    -(riemannZeta (1 / 2)).re / √Real.pi * piterbargConst B P 1 d (Set.Ici 0) by
    rw [hL, siegmundZetaConst_def, one_mul]] at hm
  refine hm.congr' ?_; filter_upwards [self_mem_nhdsWithin] with δ hδ
  rw [hL, discretePiterbargConst_one_Ici_eq_gaussianWalkMGF hB hδ hd]

/-- **One-sided Brownian Piterbarg asymptotic equivalence (`K = Set.Ici 0`)**: as `δ → 0+`,
`piterbargConst B P 1 d (Set.Ici 0) - discretePiterbargConst B P 1 δ d (Set.Ici 0)` is
asymptotically equivalent to
`-(riemannZeta (1 / 2)).re / √Real.pi * √δ * discretePiterbargConst B P 1 δ d (Set.Ici 0)`. -/
theorem piterbargConst_one_Ici_sub_discrete_isEquivalent
    (hB : IsTwoSidedFBM (1 / 2) B P) {d : ℝ} (hd : 0 < d) :
    (fun δ : ℝ ↦ piterbargConst B P 1 d (Set.Ici 0) - discretePiterbargConst B P 1 δ d (Set.Ici 0))
      ~[𝓝[>] (0 : ℝ)]
    (fun δ : ℝ ↦ -(riemannZeta (1 / 2)).re / √Real.pi * √δ *
      discretePiterbargConst B P 1 δ d (Set.Ici 0)) :=
  isEquivalent_of_tendsto_one (tendsto_ratio_one_of_tendsto_sub_div_sqrt
    (by rw [piterbargConst_one_Ici hB hd]; positivity)
    (tendsto_piterbargConst_one_Ici_sub_div_sqrt hB hd))

end OneSidedBrownianSpeed

/-! ### 4. Two-Sided Physical-Space Decomposition and Stretched-Exponential Tail Remainder -/

section TwoSidedBrownianSpeed

variable {Ω : Type*} [MeasurableSpace Ω] {B : ℝ → Ω → ℝ} {P : Measure Ω}

private noncomputable abbrev driftSupIci (B : ℝ → Ω → ℝ) (d : ℝ) (ω : Ω) : ℝ :=
  sSup ((fun t : ℝ ↦ piterbargDriftProcess B 1 d t ω) '' Set.Ici 0)

private noncomputable abbrev driftSupGrid (B : ℝ → Ω → ℝ) (d δ : ℝ) (ω : Ω) : ℝ :=
  sSup ((fun k : ℕ ↦ piterbargDriftProcess B 1 d ((k : ℝ) * δ) ω) '' Set.univ)

private lemma measurable_tail_measureReal (Z : Ω → ℝ) :
    Measurable (fun x : ℝ ↦ P.real {ω | x < Z ω}) :=
  (Antitone.measurable fun _ _ hxy ↦ measure_mono fun _ h ↦ lt_of_le_of_lt hxy h).ennreal_toReal

private lemma exists_clean_pos_brownian {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) :
    ∃ W₀ : ℝ≥0 → Ω → ℝ, IsBrownianReal W₀ P ∧ (∀ ω, Continuous (W₀ · ω)) ∧
      (∀ u, Measurable (W₀ u)) ∧ ∀ᵐ ω ∂P, ∀ u : ℝ≥0, W u ω = W₀ u ω := by
  classical
  let N₀ : Set Ω := toMeasurable P {ω | ¬ Continuous (W · ω)}
  have hN₀_ae : ∀ᵐ ω ∂P, ω ∉ N₀ :=
    compl_mem_ae_iff.mpr ((measure_toMeasurable _).trans (ae_iff.mp hW.cont))
  have hW₁_cont (ω : Ω) : Continuous (fun u ↦ if ω ∈ N₀ then 0 else W u ω) := by
    by_cases hω : ω ∈ N₀
    · simpa only [ite_eq_left hω] using continuous_const
    · simpa only [ite_eq_right hω] using
        (by by_contra hnc; exact hω (subset_toMeasurable P _ hnc) : Continuous (W · ω))
  let f : Ω → C(ℝ≥0, ℝ) := fun ω ↦ ⟨fun u ↦ if ω ∈ N₀ then 0 else W u ω, hW₁_cont ω⟩
  have hf_ae : AEMeasurable f P := (ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ).mpr
    fun u _ ↦ (hW.aemeasurable u).congr (hN₀_ae.mono fun _ hω ↦ (ite_eq_right hω).symm)
  have hWW₀ : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, W u ω = hf_ae.mk f ω u := by
    filter_upwards [hN₀_ae, hf_ae.ae_eq_mk] with ω h0 hmk u
    exact (ite_eq_right h0).symm.trans (DFunLike.congr_fun hmk u)
  exact ⟨fun u ω ↦ hf_ae.mk f ω u, ⟨hW.toIsPreBrownianReal.congr fun u ↦ hWW₀.mono fun _ h ↦ h u,
    .of_forall fun ω ↦ (hf_ae.mk f ω).continuous⟩, fun ω ↦ (hf_ae.mk f ω).continuous,
    fun u ↦ (ContinuousMap.measurable_eval u).comp hf_ae.measurable_mk, hWW₀⟩

private lemma ae_sSup_nat_grid_nonneg_and_le
    (hB : IsTwoSidedFBM (1 / 2) B P) {d δ : ℝ} (hd : 0 < d) (hδ : 0 ≤ δ) :
    ∀ᵐ ω ∂P, 0 ≤ driftSupGrid B d δ ω ∧ driftSupGrid B d δ ω ≤ driftSupIci B d ω := by
  filter_upwards [ae_bddAbove_piterbargDriftProcess_one_Ici hB hd,
    hB.eval_zero_ae_eq_zero (by norm_num)] with ω hbdd h0
  have hle : ∀ k : ℕ, piterbargDriftProcess B 1 d ((k : ℝ) * δ) ω ≤ driftSupIci B d ω :=
    fun k ↦ le_csSup hbdd ⟨(k : ℝ) * δ, mul_nonneg (Nat.cast_nonneg k) hδ, rfl⟩
  have hz : piterbargDriftProcess B 1 d ((0 : ℕ) * δ) ω = 0 := by
    rw [Nat.cast_zero, zero_mul, piterbargDriftProcess_zero B one_ne_zero d ω, h0, mul_zero]
  exact ⟨hz ▸ le_csSup ⟨_, by rintro _ ⟨k, _, rfl⟩; exact hle k⟩ ⟨0, mem_univ 0, rfl⟩,
    csSup_le ⟨_, 0, mem_univ 0, rfl⟩ (by rintro _ ⟨k, _, rfl⟩; exact hle k)⟩

private lemma tail_diff_nonneg_and_sq_le (hB : IsTwoSidedFBM (1 / 2) B P)
    {d δ x : ℝ} (hd : 0 < d) (hδ : 0 ≤ δ) (hx : 0 ≤ x) :
    (0 ≤ P.real {ω | x < driftSupIci B d ω} - P.real {ω | x < driftSupGrid B d δ ω}) ∧
      Real.exp x * (P.real {ω | x < driftSupIci B d ω} -
        P.real {ω | x < driftSupGrid B d δ ω}) ^ 2 ≤ Real.exp (-(2 * d + 1) * x) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hae := ae_sSup_nat_grid_nonneg_and_le hB hd hδ
  have hnn : 0 ≤ P.real {ω | x < driftSupIci B d ω} - P.real {ω | x < driftSupGrid B d δ ω} :=
    sub_nonneg.mpr (ENNReal.toReal_mono (measure_ne_top P _)
      (measure_mono_ae (hae.mono fun _ hω hlt ↦ hlt.trans_le hω.2)))
  have hsub_le : P.real {ω | x < driftSupIci B d ω} - P.real {ω | x < driftSupGrid B d δ ω} ≤
      Real.exp (-(1 + d) * x) := by
    linarith [(measureReal_nonneg : 0 ≤ P.real {ω | x < driftSupGrid B d δ ω}),
      measureReal_sSup_piterbargDriftProcess_one_Ici_gt hB hd hx]
  refine ⟨hnn, (by gcongr : _ ≤ Real.exp x * (Real.exp (-(1 + d) * x)) ^ 2).trans_eq ?_⟩
  rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

private lemma one_sub_integral_exp_neg_mul_eq [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY_nn : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hY_meas : AEMeasurable Y P) {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-d * x) * P.real {ω | x < Y ω}) (Set.Ioi 0) ∧
      1 - ∫ ω, Real.exp (-d * Y ω) ∂P =
        d * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-d * x) * P.real {ω | x < Y ω} := by
  let g : ℝ → ℝ := fun t ↦ d * Real.exp (-d * t)
  have hg_cont : Continuous g := by fun_prop
  have hg_ivl : ∀ y : ℝ, ∫ t in (0 : ℝ)..y, g t = 1 - Real.exp (-d * y) := fun y ↦ by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) y, HasDerivAt (fun s : ℝ ↦ -Real.exp (-d * s)) (g t) t :=
      fun t _ ↦ by convert (((hasDerivAt_id' t).const_mul (-d)).exp).neg using 1; dsimp [g]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont.intervalIntegrable 0 y),
      mul_zero, Real.exp_zero]; ring
  have hlin := lintegral_comp_eq_lintegral_meas_lt_mul P hY_nn hY_meas
    (fun t _ ↦ hg_cont.intervalIntegrable 0 t) (.of_forall fun t ↦ by dsimp [g]; positivity)
  have hlhs_congr : (∫⁻ ω, ENNReal.ofReal (∫ t in (0 : ℝ)..Y ω, g t) ∂P) =
      ∫⁻ ω, ENNReal.ofReal (1 - Real.exp (-d * Y ω)) ∂P :=
    lintegral_congr fun ω ↦ congrArg ENNReal.ofReal (hg_ivl (Y ω))
  have hrhs_congr : (∫⁻ x in Set.Ioi (0 : ℝ), P {ω | x < Y ω} * ENNReal.ofReal (g x)) =
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (d * (Real.exp (-d * x) * P.real {ω | x < Y ω})) :=
    setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      dsimp only [g]; rw [ENNReal.ofReal_mul hd.le, ENNReal.ofReal_mul hd.le,
        ENNReal.ofReal_mul (Real.exp_pos _).le, Measure.real,
        ENNReal.ofReal_toReal (measure_ne_top P _)]; ring
  rw [hlhs_congr, hrhs_congr] at hlin
  have hexp_int : Integrable (fun ω ↦ Real.exp (-d * Y ω)) P := Integrable.of_bound
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp_aemeasurable
      hY_meas).aestronglyMeasurable 1 (hY_nn.mono fun _ hω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact Real.exp_le_one_iff.mpr (by nlinarith))
  have hint_tail : IntegrableOn (fun x : ℝ ↦ Real.exp (-d * x) * P.real {ω | x < Y ω}) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hd) 0).mono'
      (((by fun_prop : Measurable fun x : ℝ ↦ Real.exp (-d * x)).mul
        (measurable_tail_measureReal Y)).aestronglyMeasurable) (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) measureReal_nonneg)]
        exact mul_le_of_le_one_right (Real.exp_nonneg _)
          (by simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one))
  have hlhs_real := integral_eq_lintegral_of_nonneg_ae
    (hY_nn.mono fun _ hω ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))
    ((integrable_const 1).sub hexp_int).aestronglyMeasurable
  have hrhs_real := integral_eq_lintegral_of_nonneg_ae (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (.of_forall fun x ↦ mul_nonneg hd.le (mul_nonneg (Real.exp_nonneg (-d * x)) measureReal_nonneg))
    (hint_tail.const_mul d).aestronglyMeasurable
  have h1 : ∫ ω, (1 - Real.exp (-d * Y ω)) ∂P = 1 - ∫ ω, Real.exp (-d * Y ω) ∂P := by
    rw [integral_sub (integrable_const 1) hexp_int, integral_const, probReal_univ, smul_eq_mul,
      mul_one]
  exact ⟨hint_tail, by rw [← h1, hlhs_real, hlin, ← hrhs_real, integral_const_mul]⟩

private lemma measureReal_sSup_sub_nat_grid_gt_le (hB : IsTwoSidedFBM (1 / 2) B P)
    {d δ η : ℝ} (hd : 0 < d) (hδ : 0 < δ) (hη : 0 < η) {N : ℕ} (hN : 1 ≤ N) :
    P.real {ω | η < driftSupIci B d ω - driftSupGrid B d δ ω} ≤
      2 * Real.exp (-(1 + d / 2) * ((d / 4) * ((N : ℝ) * δ))) +
        4 * (N : ℝ) * Real.exp (-η ^ 2 / (4 * δ)) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  obtain ⟨W₀, hW₀_bm, hW₀_cont, hW₀_meas, hWW₀⟩ :=
    exists_clean_pos_brownian hB.isBrownianReal_pos_of_half
  let T : ℝ := (N : ℝ) * δ
  have hT_pos : 0 < T := mul_pos (by exact_mod_cast (zero_lt_one.trans_le hN)) hδ
  let Bsh : ℝ → Ω → ℝ := fun s ω ↦ B (s + T) ω - B T ω
  have hBsh : IsTwoSidedFBM (1 / 2) Bsh P := hB.shift_sub (by norm_num) T
  let E₁ : Set Ω := {ω | (d / 4) * T < driftSupIci B (d / 2) ω}
  let E₂ : Set Ω := {ω | (d / 4) * T < driftSupIci Bsh (d / 2) ω}
  let sk (k : ℕ) : ℝ≥0 := ⟨(k : ℝ) * δ, mul_nonneg (Nat.cast_nonneg k) hδ.le⟩
  let tk (k : ℕ) : ℝ≥0 := ⟨((k : ℝ) + 1) * δ, mul_nonneg (by positivity) hδ.le⟩
  let F (k : ℕ) : Set Ω := {ω | η / √2 < incrementRunningMaxAbs W₀ (sk k) (tk k) ω}
  have hae_sub : ∀ᵐ ω ∂P, ω ∈ {ω' | η < driftSupIci B d ω' - driftSupGrid B d δ ω'} →
      ω ∈ (E₁ ∪ E₂) ∪ ⋃ k ∈ Finset.range N, F k := by
    filter_upwards [hWW₀, ae_bddAbove_piterbargDriftProcess_one_Ici hB hd,
      ae_sSup_nat_grid_nonneg_and_le hB hd hδ.le,
      ae_bddAbove_piterbargDriftProcess_one_Ici hB (half_pos hd),
      ae_bddAbove_piterbargDriftProcess_one_Ici hBsh (half_pos hd)] with
      ω hωW hbdd ⟨hUδ_nn, _⟩ hbdd_half hbdd_sh hdiff
    have hbdd_grid : BddAbove
        ((fun k : ℕ ↦ piterbargDriftProcess B 1 d ((k : ℝ) * δ) ω) '' Set.univ) :=
      ⟨_, fun _ ⟨k, _, hk⟩ ↦ hk ▸ le_csSup hbdd ⟨_, mul_nonneg (Nat.cast_nonneg k) hδ.le, rfl⟩⟩
    have hlt_sup : driftSupGrid B d δ ω + η < driftSupIci B d ω := by
      change η < driftSupIci B d ω - driftSupGrid B d δ ω at hdiff; linarith
    obtain ⟨_, ⟨t, ht0 : 0 ≤ t, rfl⟩, ht_gt⟩ :=
      (lt_csSup_iff hbdd ⟨piterbargDriftProcess B 1 d 0 ω, 0, le_rfl, rfl⟩).mp hlt_sup
    rcases le_or_gt T t with hTt | htT
    · refine Or.inl ?_
      let u : ℝ := t - T; have hu0 : 0 ≤ u := sub_nonneg.mpr hTt
      have hZ_pos : 0 < √2 * B (u + T) ω - (1 + d) * (u + T) := by
        have h1 : 0 < piterbargDriftProcess B 1 d t ω := by linarith
        rwa [← sub_add_cancel t T, piterbargDriftProcess_apply,
          abs_of_nonneg (add_nonneg hu0 hT_pos.le), Real.rpow_one] at h1
      rcases lt_or_ge ((1 + 3 * d / 4) * T) (√2 * B T ω) with hBT_gt | hBT_le
      · have hZT : (d / 4) * T < piterbargDriftProcess B 1 (d / 2) T ω := by
          rw [piterbargDriftProcess_apply, abs_of_nonneg hT_pos.le, Real.rpow_one]; linarith
        exact Or.inl (hZT.trans_le (le_csSup hbdd_half ⟨T, hT_pos.le, rfl⟩))
      · have hZsh : (d / 4) * T < piterbargDriftProcess Bsh 1 (d / 2) u ω := by
          rw [piterbargDriftProcess_apply, abs_of_nonneg hu0, Real.rpow_one]; dsimp [Bsh]; nlinarith
        exact Or.inr (hZsh.trans_le (le_csSup hbdd_sh ⟨u, hu0, rfl⟩))
    · refine Or.inr ?_
      let k : ℕ := ⌊t / δ⌋₊; have ht_div_nn : 0 ≤ t / δ := div_nonneg ht0 hδ.le
      have hk_lt : k < N := (Nat.floor_lt ht_div_nn).mpr ((div_lt_iff₀ hδ).mpr htT)
      have hkt : (k : ℝ) * δ ≤ t := (mul_le_mul_of_nonneg_right (Nat.floor_le ht_div_nn)
        hδ.le).trans_eq (div_mul_cancel₀ t hδ.ne')
      have htk1 : t ≤ ((k : ℝ) + 1) * δ :=
        le_of_lt ((div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (t / δ)))
      have hk_le_Uδ : piterbargDriftProcess B 1 d ((k : ℝ) * δ) ω ≤ driftSupGrid B d δ ω :=
        le_csSup hbdd_grid ⟨k, mem_univ k, rfl⟩
      have hinc_gt : η < √2 * (B t ω - B ((k : ℝ) * δ) ω) := by
        have hdiff_k : η < piterbargDriftProcess B 1 d t ω -
            piterbargDriftProcess B 1 d ((k : ℝ) * δ) ω := by linarith
        rw [piterbargDriftProcess_apply, piterbargDriftProcess_apply, abs_of_nonneg ht0,
          abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hδ.le), Real.rpow_one, Real.rpow_one]
          at hdiff_k; nlinarith
      have habs_gt : η / √2 < |B t ω - B ((k : ℝ) * δ) ω| := by
        rw [div_lt_iff₀ (Real.sqrt_pos.mpr two_pos)]
        nlinarith [le_abs_self (B t ω - B ((k : ℝ) * δ) ω), Real.sqrt_pos.mpr two_pos]
      let ut : ℝ≥0 := ⟨t, ht0⟩
      have hut_mem : ut ∈ Icc (sk k) (tk k) := ⟨Subtype.mk_le_mk.mpr hkt, Subtype.mk_le_mk.mpr htk1⟩
      refine mem_biUnion (Finset.mem_range.mpr hk_lt) ?_
      change η / √2 < incrementRunningMaxAbs W₀ (sk k) (tk k) ω
      exact ((by rw [← hωW ut, ← hωW (sk k)]; rfl :
        |B t ω - B ((k : ℝ) * δ) ω| = |W₀ ut ω - W₀ (sk k) ω|) ▸ habs_gt).trans_le
        (le_incrementRunningMaxAbs_of_mem_Icc (hW₀_cont ω) hut_mem)
  have hmono : P.real {ω | η < driftSupIci B d ω - driftSupGrid B d δ ω} ≤
      P.real ((E₁ ∪ E₂) ∪ ⋃ k ∈ Finset.range N, F k) :=
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hae_sub)
  have hPE₁ : P.real E₁ = Real.exp (-(1 + d / 2) * ((d / 4) * T)) :=
    measureReal_sSup_piterbargDriftProcess_one_Ici_gt hB (half_pos hd) (by positivity)
  have hPE₂ : P.real E₂ = Real.exp (-(1 + d / 2) * ((d / 4) * T)) :=
    measureReal_sSup_piterbargDriftProcess_one_Ici_gt hBsh (half_pos hd) (by positivity)
  have hPF : ∀ k : ℕ, P.real (F k) ≤ 4 * Real.exp (-η ^ 2 / (4 * δ)) := fun k ↦ by
    have hlt_sk : sk k < tk k := Subtype.mk_lt_mk.mpr (by linarith)
    refine (hW₀_bm.toIsPreBrownianReal.measureReal_lt_incrementRunningMaxAbs_le (r := η / √2)
      (fun u ↦ (hW₀_meas u).stronglyMeasurable) hW₀_cont hlt_sk
      (div_nonneg hη.le (Real.sqrt_nonneg 2))).trans_eq ?_
    have hdt : (tk k : ℝ) - (sk k : ℝ) = δ := by change ((k : ℝ) + 1) * δ - (k : ℝ) * δ = δ; ring
    congr 2; rw [hdt, div_pow, Real.sq_sqrt zero_le_two]; ring
  calc P.real {ω | η < driftSupIci B d ω - driftSupGrid B d δ ω}
      ≤ (P.real E₁ + P.real E₂) + ∑ k ∈ Finset.range N, P.real (F k) :=
          (hmono.trans (measureReal_union_le _ _)).trans
            (add_le_add (measureReal_union_le _ _) (measureReal_biUnion_finset_le _ _))
    _ ≤ (Real.exp (-(1 + d / 2) * ((d / 4) * T)) + Real.exp (-(1 + d / 2) * ((d / 4) * T))) +
          ∑ _k ∈ Finset.range N, 4 * Real.exp (-η ^ 2 / (4 * δ)) := by
          rw [hPE₁, hPE₂]; exact add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ hPF k)
    _ = 2 * Real.exp (-(1 + d / 2) * ((d / 4) * ((N : ℝ) * δ))) +
          4 * (N : ℝ) * Real.exp (-η ^ 2 / (4 * δ)) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, T]; ring

private lemma integrableOn_exp_mul_tail_diff_sq
    (hB : IsTwoSidedFBM (1 / 2) B P) {d δ : ℝ} (hd : 0 < d) (hδ : 0 < δ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp x *
        (P.real {ω | x < driftSupIci B d ω} - P.real {ω | x < driftSupGrid B d δ ω}) ^ 2)
      (Set.Ioi 0) := by
  have hmeas := Real.continuous_exp.measurable.mul
    (((measurable_tail_measureReal (P := P) (driftSupIci B d)).sub
      (measurable_tail_measureReal (P := P) (driftSupGrid B d δ))).pow_const 2)
  refine (integrableOn_exp_mul_Ioi (by linarith : -(2 * d + 1) < 0) 0).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
  exact (tail_diff_nonneg_and_sq_le hB hd hδ.le hx.le).2

private lemma setIntegral_exp_mul_tail_diff_sq_div_sqrt_le
    (hB : IsTwoSidedFBM (1 / 2) B P) {d δ : ℝ}
    (hd : 0 < d) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let c₁ : ℝ := min (1 / 4) ((1 + d / 2) * (d / 4))
    let s : ℝ := δ ^ (1 / 8 : ℝ); let u : ℝ := (δ ^ (1 / 4 : ℝ))⁻¹
    (∫ x in Set.Ioi (0 : ℝ), Real.exp x *
      (P.real {ω | x < driftSupIci B d ω} - P.real {ω | x < driftSupGrid B d δ ω}) ^ 2) / √δ ≤
      (2 * (1 + d) ^ 2 / (2 * d + 1)) * s ^ 2 + 392 * (u ^ 12 * Real.exp (-c₁ * u)) +
        (1 / (2 * d + 1)) * (u ^ 2 * Real.exp (-((2 * d + 1) * c₁) * u)) := by
  intro c₁ s u; have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hc₁ : 0 < c₁ := lt_min (by norm_num) (by positivity)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hδ (1 / 8)
  have hs_le1 : s ≤ 1 := Real.rpow_le_one hδ.le hδ1 (by norm_num)
  have hs2_eq : s ^ 2 = δ ^ (1 / 4 : ℝ) := by
    dsimp [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]; norm_num
  have hs8_eq : s ^ 8 = δ := by dsimp [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]; norm_num
  have hsqrt_eq : √δ = s ^ 4 := by
    rw [← hs8_eq, show s ^ 8 = (s ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hu_eq : u = (s ^ 2)⁻¹ := by dsimp [u]; rw [hs2_eq]
  have hu_pos : 0 < u := by rw [hu_eq]; positivity
  have hu_ge1 : 1 ≤ u := by rw [hu_eq]; exact (one_le_inv₀ (by positivity)).mpr (by nlinarith)
  have hsqrt_inv : (√δ)⁻¹ = u ^ 2 := by rw [hsqrt_eq, hu_eq]; field_simp [hs_pos.ne']
  let η : ℝ := s ^ 3; let N : ℕ := ⌈u ^ 5⌉₊ + 1
  have hN_ge : u ^ 5 ≤ (N : ℝ) := (Nat.le_ceil (u ^ 5)).trans (by dsimp [N]; push_cast; linarith)
  have hN_le : (N : ℝ) ≤ 3 * u ^ 5 := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ u ^ 5)
    have hu5_ge1 : 1 ≤ u ^ 5 := one_le_pow₀ hu_ge1; dsimp [N]; push_cast; linarith
  have hT_ge : u ≤ (N : ℝ) * δ := by
    rw [show δ = (u ^ 4)⁻¹ by
      rw [← hs8_eq, show s ^ 8 = (s ^ 2) ^ 4 by ring, hu_eq]; field_simp [hs_pos.ne']]
    exact (by field_simp [hu_pos.ne'] : u = u ^ 5 * (u ^ 4)⁻¹).trans_le
      (mul_le_mul_of_nonneg_right hN_ge (by positivity))
  let Btail : ℝ := P.real {ω | η < driftSupIci B d ω - driftSupGrid B d δ ω}
  have hB_ub : Btail ≤ 14 * u ^ 5 * Real.exp (-c₁ * u) := by
    have hraw := measureReal_sSup_sub_nat_grid_gt_le hB hd hδ (by positivity : 0 < η)
      (Nat.le_add_left 1 ⌈u ^ 5⌉₊)
    have he1 : Real.exp (-(1 + d / 2) * ((d / 4) * ((N : ℝ) * δ))) ≤ Real.exp (-c₁ * u) :=
      Real.exp_le_exp.mpr (by
        linarith [mul_le_mul (min_le_right (1 / 4) ((1 + d / 2) * (d / 4))) hT_ge
          hu_pos.le (by positivity)])
    have he2 : Real.exp (-η ^ 2 / (4 * δ)) ≤ Real.exp (-c₁ * u) := by
      rw [show -η ^ 2 / (4 * δ) = -(1 / 4) * u by dsimp [η]; rw [← hs8_eq, hu_eq]; field_simp]
      exact Real.exp_le_exp.mpr (by nlinarith [min_le_left (1 / 4) ((1 + d / 2) * (d / 4))])
    have hu5_ge1 : 1 ≤ u ^ 5 := one_le_pow₀ hu_ge1
    have hstep := hraw.trans (add_le_add (mul_le_mul_of_nonneg_left he1 zero_le_two)
      (mul_le_mul (by linarith : 4 * (N : ℝ) ≤ 4 * (3 * u ^ 5)) he2 (Real.exp_nonneg _)
        (by positivity)))
    nlinarith [Real.exp_pos (-c₁ * u)]
  let R : ℝ := c₁ * u; have hR_pos : 0 < R := mul_pos hc₁ hu_pos
  let fn (x : ℝ) : ℝ :=
    Real.exp x * (P.real {ω | x < driftSupIci B d ω} - P.real {ω | x < driftSupGrid B d δ ω}) ^ 2
  have hfn_int : IntegrableOn fn (Set.Ioi 0) := integrableOn_exp_mul_tail_diff_sq hB hd hδ
  have hsplit_int : ∫ x in Set.Ioi (0 : ℝ), fn x =
      (∫ x in Set.Ioc 0 R, fn x) + ∫ x in Set.Ioi R, fn x := by
    rw [(Ioc_union_Ioi_eq_Ioi hR_pos.le).symm]
    exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hfn_int.mono_set Ioc_subset_Ioi_self) (hfn_int.mono_set (Ioi_subset_Ioi hR_pos.le))
  have htail_bound : ∫ x in Set.Ioi R, fn x ≤
      Real.exp (-((2 * d + 1) * c₁) * u) / (2 * d + 1) := by
    refine (setIntegral_mono_on (hfn_int.mono_set (Ioi_subset_Ioi hR_pos.le))
      (integrableOn_exp_mul_Ioi (by linarith : -(2 * d + 1) < 0) R) measurableSet_Ioi fun x hx ↦
      (tail_diff_nonneg_and_sq_le hB hd hδ.le (hR_pos.trans hx).le).2).trans_eq ?_
    rw [integral_exp_mul_Ioi (by linarith : -(2 * d + 1) < 0) R, neg_div_neg_eq]
    dsimp [R]; congr 2; ring
  have hbulk_bound : ∫ x in Set.Ioc 0 R, fn x ≤
      (2 * (1 + d) ^ 2 / (2 * d + 1)) * s ^ 6 + 392 * u ^ 10 * Real.exp (-c₁ * u) := by
    let g₁ (x : ℝ) : ℝ := 2 * (1 + d) ^ 2 * η ^ 2 * Real.exp (-(2 * d + 1) * x)
    let g₂ (x : ℝ) : ℝ := 2 * Btail ^ 2 * Real.exp x
    have hg₁_Ioi : IntegrableOn g₁ (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(2 * d + 1) < 0) 0).const_mul _
    have hg₁_int : IntegrableOn g₁ (Set.Ioc 0 R) := hg₁_Ioi.mono_set Ioc_subset_Ioi_self
    have hg₂_int : IntegrableOn g₂ (Set.Ioc 0 R) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR_pos.le).mp
        (Real.continuous_exp.intervalIntegrable 0 R)).const_mul _
    have hpt : ∀ x ∈ Set.Ioc 0 R, fn x ≤ g₁ x + g₂ x := fun x hx ↦ by
      have hinc : {ω | x + η < driftSupIci B d ω} ⊆
          {ω | x < driftSupGrid B d δ ω} ∪ {ω | η < driftSupIci B d ω - driftSupGrid B d δ ω} :=
        fun ω hω ↦ (lt_or_ge x (driftSupGrid B d δ ω)).elim Or.inl fun hge ↦ Or.inr (by
          change η < driftSupIci B d ω - driftSupGrid B d δ ω
          change x + η < driftSupIci B d ω at hω; linarith)
      have hprob_inc : P.real {ω | x + η < driftSupIci B d ω} ≤
          P.real {ω | x < driftSupGrid B d δ ω} + Btail :=
        (measureReal_mono hinc).trans (measureReal_union_le _ _)
      have ha_x := measureReal_sSup_piterbargDriftProcess_one_Ici_gt hB hd hx.1.le
      have ha_xη := measureReal_sSup_piterbargDriftProcess_one_Ici_gt hB hd
        (add_pos hx.1 (by positivity : 0 < η)).le
      have hdiff_exp : Real.exp (-(1 + d) * x) - Real.exp (-(1 + d) * (x + η)) ≤
          (1 + d) * η * Real.exp (-(1 + d) * x) := by
        rw [show Real.exp (-(1 + d) * x) - Real.exp (-(1 + d) * (x + η)) =
            (1 - Real.exp (-(1 + d) * η)) * Real.exp (-(1 + d) * x) by
          rw [sub_mul, one_mul, ← Real.exp_add]; congr 2; ring]
        exact mul_le_mul_of_nonneg_right
          (by linarith [Real.add_one_le_exp (-(1 + d) * η)]) (Real.exp_nonneg _)
      let A : ℝ := (1 + d) * η * Real.exp (-(1 + d) * x)
      have hsub_le : P.real {ω | x < driftSupIci B d ω} -
          P.real {ω | x < driftSupGrid B d δ ω} ≤ A + Btail := by
        dsimp [A, Btail]; linarith [hprob_inc, ha_x, ha_xη, hdiff_exp]
      have hsq_le : (P.real {ω | x < driftSupIci B d ω} -
          P.real {ω | x < driftSupGrid B d δ ω}) ^ 2 ≤ 2 * A ^ 2 + 2 * Btail ^ 2 := by
        nlinarith [pow_le_pow_left₀ (tail_diff_nonneg_and_sq_le hB hd hδ.le hx.1.le).1 hsub_le 2,
          sq_nonneg (A - Btail)]
      calc fn x ≤ Real.exp x * (2 * A ^ 2 + 2 * Btail ^ 2) :=
              mul_le_mul_of_nonneg_left hsq_le (Real.exp_nonneg _)
        _ = 2 * (1 + d) ^ 2 * η ^ 2 * (Real.exp x * (Real.exp (-(1 + d) * x)) ^ 2) +
              2 * Btail ^ 2 * Real.exp x := by dsimp [A]; ring
        _ = g₁ x + g₂ x := by
            dsimp [g₁, g₂]; congr 2; rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hmono := (setIntegral_mono_on (hfn_int.mono_set Ioc_subset_Ioi_self)
      (hg₁_int.add hg₂_int) measurableSet_Ioc hpt).trans_eq (integral_add hg₁_int hg₂_int)
    have hI₁ : ∫ x in Set.Ioc 0 R, g₁ x ≤ (2 * (1 + d) ^ 2 / (2 * d + 1)) * s ^ 6 := by
      refine (setIntegral_mono_set hg₁_Ioi
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ by dsimp [g₁]; positivity)
        (.of_forall Ioc_subset_Ioi_self)).trans_eq ?_
      dsimp only [g₁, η]; rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0,
        mul_zero, Real.exp_zero, neg_div_neg_eq]; ring
    have hI₂ : ∫ x in Set.Ioc 0 R, g₂ x ≤ 392 * u ^ 10 * Real.exp (-c₁ * u) := by
      have hint_exp : ∫ x in Set.Ioc 0 R, g₂ x = 2 * Btail ^ 2 * (Real.exp R - 1) := by
        dsimp only [g₂]; rw [integral_const_mul, ← intervalIntegral.integral_of_le hR_pos.le,
          integral_exp, Real.exp_zero]
      have hB2_le := pow_le_pow_left₀ measureReal_nonneg hB_ub 2; rw [hint_exp]
      calc 2 * Btail ^ 2 * (Real.exp R - 1)
          ≤ 2 * (14 * u ^ 5 * Real.exp (-c₁ * u)) ^ 2 * Real.exp (c₁ * u) := by
            dsimp only [R]; exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB2_le zero_le_two)
                (Real.exp_nonneg _))
        _ = 392 * u ^ 10 * (Real.exp (-c₁ * u) * (Real.exp (-c₁ * u) * Real.exp (c₁ * u))) := by
            ring
        _ = 392 * u ^ 10 * Real.exp (-c₁ * u) := by
            rw [← Real.exp_add, show -c₁ * u + c₁ * u = 0 by ring, Real.exp_zero, mul_one]
    linarith
  rw [div_eq_mul_inv, hsplit_int]
  refine (mul_le_mul_of_nonneg_right (add_le_add hbulk_bound htail_bound)
    (by positivity)).trans_eq ?_
  rw [add_mul, add_mul, show ((2 * (1 + d) ^ 2 / (2 * d + 1)) * s ^ 6) * (√δ)⁻¹ =
    (2 * (1 + d) ^ 2 / (2 * d + 1)) * s ^ 2 by rw [hsqrt_eq]; field_simp [hs_pos.ne'], hsqrt_inv]
  ring

private lemma tendsto_quadratic_tail_diff_div_sqrt
    (hB : IsTwoSidedFBM (1 / 2) B P) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun δ : ℝ ↦ (∫ x in Set.Ioi (0 : ℝ), Real.exp x *
        (P.real {ω | x < driftSupIci B d ω} - P.real {ω | x < driftSupGrid B d δ ω}) ^ 2) / √δ)
      (𝓝[>] 0) (𝓝 0) := by
  let c₁ : ℝ := min (1 / 4) ((1 + d / 2) * (d / 4))
  have hc₁ : 0 < c₁ := lt_min (by norm_num) (by positivity)
  let sFn (δ : ℝ) : ℝ := δ ^ (1 / 8 : ℝ); let uFn (δ : ℝ) : ℝ := (δ ^ (1 / 4 : ℝ))⁻¹
  have hs_lim : Tendsto sFn (𝓝[>] 0) (𝓝 0) := by
    simpa [sFn] using (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 8)).continuousAt
      (x := 0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hu_atTop : Tendsto uFn (𝓝[>] 0) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · simpa using (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).continuousAt
        (x := 0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with δ hδ using Real.rpow_pos_of_pos hδ (1 / 4)
  have hpow_exp : ∀ (n : ℕ) {c : ℝ}, 0 < c →
      Tendsto (fun δ : ℝ ↦ (uFn δ) ^ n * Real.exp (-c * uFn δ)) (𝓝[>] 0) (𝓝 0) := fun n {c} hc ↦ by
    have hmul := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
      (hu_atTop.const_mul_atTop' hc)).const_mul (c ^ n)⁻¹
    rw [mul_zero] at hmul; exact hmul.congr fun δ ↦ by
      dsimp only [Function.comp_apply]; rw [mul_pow, neg_mul]; field_simp [(pow_pos hc n).ne']
  have hmaj_lim : Tendsto (fun δ : ℝ ↦ (2 * (1 + d) ^ 2 / (2 * d + 1)) * (sFn δ) ^ 2 +
      392 * ((uFn δ) ^ 12 * Real.exp (-c₁ * uFn δ)) +
      (1 / (2 * d + 1)) * ((uFn δ) ^ 2 * Real.exp (-((2 * d + 1) * c₁) * uFn δ)))
      (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun δ : ℝ ↦ (2 * (1 + d) ^ 2 / (2 * d + 1)) * (sFn δ) ^ 2)
        (𝓝[>] 0) (𝓝 0) := by simpa using (hs_lim.pow 2).const_mul (2 * (1 + d) ^ 2 / (2 * d + 1))
    have h2 : Tendsto (fun δ : ℝ ↦ 392 * ((uFn δ) ^ 12 * Real.exp (-c₁ * uFn δ)))
        (𝓝[>] 0) (𝓝 0) := by simpa using (hpow_exp 12 hc₁).const_mul 392
    have h3 : Tendsto (fun δ : ℝ ↦
        (1 / (2 * d + 1)) * ((uFn δ) ^ 2 * Real.exp (-((2 * d + 1) * c₁) * uFn δ)))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (hpow_exp 2 (by positivity : 0 < (2 * d + 1) * c₁)).const_mul (1 / (2 * d + 1))
    simpa using (h1.add h2).add h3
  refine squeeze_zero' ?_ ?_ hmaj_lim
  · filter_upwards [self_mem_nhdsWithin] with δ _ using div_nonneg (setIntegral_nonneg
      measurableSet_Ioi fun _ _ ↦ mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)) (Real.sqrt_nonneg _)
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with δ ⟨hδ, hδ1⟩ using
      setIntegral_exp_mul_tail_diff_sq_div_sqrt_le hB hd hδ hδ1

private lemma piterbargConst_one_univ_sub_discrete_decomp
    (hB : IsTwoSidedFBM (1 / 2) B P) {δ : ℝ} (hδ : 0 < δ) {d : ℝ} (hd : 0 < d) :
    piterbargConst B P 1 d Set.univ - discretePiterbargConst B P 1 δ d Set.univ =
      2 * (piterbargConst B P 1 d (Set.Ici 0) - discretePiterbargConst B P 1 δ d (Set.Ici 0)) -
        (2 / d) * (gaussianWalkMGF (-d) ((1 + d) / 2) (2 * δ) - (1 + d) / (2 * d + 1)) +
        ∫ x in Set.Ioi (0 : ℝ), Real.exp x *
          (P.real {ω | x < driftSupIci B d ω} - P.real {ω | x < driftSupGrid B d δ ω}) ^ 2 := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let f2d (x : ℝ) : ℝ := Real.exp (-(2 * d + 1) * x)
  let fLinδ (x : ℝ) : ℝ := Real.exp (-d * x) * P.real {ω | x < driftSupGrid B d δ ω}
  let fQuad (x : ℝ) : ℝ :=
    Real.exp x * (P.real {ω | x < driftSupIci B d ω} - P.real {ω | x < driftSupGrid B d δ ω}) ^ 2
  have hint_2d : IntegrableOn f2d (Set.Ioi 0) := integrableOn_exp_mul_Ioi (by linarith) 0
  have hval_2d : ∫ x in Set.Ioi (0 : ℝ), f2d x = 1 / (2 * d + 1) := by
    dsimp [f2d]; rw [integral_exp_mul_Ioi (by linarith) 0, mul_zero, Real.exp_zero, neg_div_neg_eq]
  have hUδ_nn := (ae_sSup_nat_grid_nonneg_and_le hB hd hδ.le).mono fun _ h ↦ h.1
  have hUδ_meas : AEMeasurable (driftSupGrid B d δ) P := by
    rw [show driftSupGrid B d δ = fun ω ↦ ⨆ k : ℕ, piterbargDriftProcess B 1 d ((k : ℝ) * δ) ω by
      ext ω; dsimp [driftSupGrid]; rw [image_univ]; rfl]
    exact AEMeasurable.iSup fun _ ↦ ((hB.aemeasurable _).const_mul √2).sub_const _
  obtain ⟨hint_linδ, hlapδ⟩ := one_sub_integral_exp_neg_mul_eq hUδ_nn hUδ_meas hd
  rw [(integral_exp_mul_sSup_nat_grid_one_eq_gaussianWalkMGF hB hd hδ (by linarith)).2] at hlapδ
  have hint_linδ' : IntegrableOn fLinδ (Set.Ioi 0) := hint_linδ
  have hint_q : IntegrableOn fQuad (Set.Ioi 0) := integrableOn_exp_mul_tail_diff_sq hB hd hδ
  have hpt_sq : EqOn (fun x : ℝ ↦ Real.exp x * (P.real {ω | x < driftSupGrid B d δ ω}) ^ 2)
      (fun x : ℝ ↦ (f2d x - 2 * (f2d x - fLinδ x)) + fQuad x) (Set.Ioi 0) := fun x hx ↦ by
    dsimp only [f2d, fLinδ, fQuad]
    have ha := measureReal_sSup_piterbargDriftProcess_one_Ici_gt hB hd hx.le
    rw [ha, show Real.exp (-(2 * d + 1) * x) = Real.exp x * (Real.exp (-(1 + d) * x)) ^ 2 by
        rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring,
      show Real.exp (-d * x) = Real.exp x * Real.exp (-(1 + d) * x) by
        rw [← Real.exp_add]; congr 1; ring]; ring
  have hint_diff : IntegrableOn (fun x : ℝ ↦ f2d x - fLinδ x) (Set.Ioi 0) := hint_2d.sub hint_linδ'
  have hint_sub : IntegrableOn (fun x : ℝ ↦ f2d x - 2 * (f2d x - fLinδ x)) (Set.Ioi 0) :=
    hint_2d.sub (hint_diff.const_mul 2)
  have hIsqδ : ∫ x in Set.Ioi (0 : ℝ), Real.exp x * (P.real {ω | x < driftSupGrid B d δ ω}) ^ 2 =
      (∫ x in Set.Ioi (0 : ℝ), f2d x) -
        2 * ((∫ x in Set.Ioi (0 : ℝ), f2d x) - ∫ x in Set.Ioi (0 : ℝ), fLinδ x) +
        ∫ x in Set.Ioi (0 : ℝ), fQuad x := by
    rw [setIntegral_congr_fun measurableSet_Ioi hpt_sq, integral_add hint_sub hint_q,
      integral_sub hint_2d (hint_diff.const_mul 2), integral_const_mul,
      integral_sub hint_2d hint_linδ']
  have hval_linδ : ∫ x in Set.Ioi (0 : ℝ), fLinδ x =
      (1 - gaussianWalkMGF (-d) ((1 + d) / 2) (2 * δ)) / d := by
    rw [eq_div_iff hd.ne', mul_comm, ← hlapδ]
  rw [piterbargConst_one_univ hB hd, discretePiterbargConst_one_univ_eq_two_mul_sub hB hδ hd,
    piterbargConst_one_Ici hB hd]
  change (1 + 2 / d - 1 / (2 * d + 1)) -
    (2 * discretePiterbargConst B P 1 δ d (Set.Ici 0) - 1 -
      ∫ x in Set.Ioi (0 : ℝ), Real.exp x * (P.real {ω | x < driftSupGrid B d δ ω}) ^ 2) =
    2 * ((1 + 1 / d) - discretePiterbargConst B P 1 δ d (Set.Ici 0)) -
      (2 / d) * (gaussianWalkMGF (-d) ((1 + d) / 2) (2 * δ) - (1 + d) / (2 * d + 1)) +
      ∫ x in Set.Ioi (0 : ℝ), fQuad x
  rw [hIsqδ, hval_2d, hval_linδ]; field_simp [hd.ne', (by linarith : 2 * d + 1 ≠ 0)]; ring

/-- **Two-sided `√δ` limit for Brownian Piterbarg constants (`K = Set.univ`)**: as `δ → 0+`,
`(piterbargConst B P 1 d Set.univ - discretePiterbargConst B P 1 δ d Set.univ) / √δ`
converges to `-(riemannZeta (1 / 2)).re / √Real.pi * piterbargConst B P 1 d Set.univ`. -/
theorem tendsto_piterbargConst_one_univ_sub_div_sqrt
    (hB : IsTwoSidedFBM (1 / 2) B P) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun δ : ℝ ↦
        (piterbargConst B P 1 d Set.univ - discretePiterbargConst B P 1 δ d Set.univ) / √δ)
      (𝓝[>] 0) (𝓝 (-(riemannZeta (1 / 2)).re / √Real.pi * piterbargConst B P 1 d Set.univ)) := by
  have hIci := (tendsto_piterbargConst_one_Ici_sub_div_sqrt hB hd).const_mul 2
  have hm_negd := (tendsto_piterbarg_gaussianWalkMGF_sub_div_sqrt hd (by linarith : -d < 1 + d)).neg
  rw [show 1 + d - -d = 2 * d + 1 by ring] at hm_negd
  have hcomb := (hIci.sub (hm_negd.const_mul (2 / d))).add
    (tendsto_quadratic_tail_diff_div_sqrt hB hd)
  rw [show 2 * (-(riemannZeta (1 / 2)).re / √Real.pi * piterbargConst B P 1 d (Set.Ici 0)) -
      (2 / d) * (-(-d * siegmundZetaConst * ((1 + d) / (2 * d + 1)))) + 0 =
      -(riemannZeta (1 / 2)).re / √Real.pi * piterbargConst B P 1 d Set.univ by
    rw [piterbargConst_one_Ici hB hd, piterbargConst_one_univ hB hd, siegmundZetaConst_def]
    field_simp [hd.ne', (by linarith : 2 * d + 1 ≠ 0), (Real.sqrt_pos.mpr Real.pi_pos).ne']
    ring] at hcomb
  refine hcomb.congr' ?_; filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  rw [piterbargConst_one_univ_sub_discrete_decomp hB hδ hd]
  field_simp [(Real.sqrt_pos.mpr hδ).ne', hd.ne']; ring

private lemma piterbargConst_one_univ_pos
    (hB : IsTwoSidedFBM (1 / 2) B P) {d : ℝ} (hd : 0 < d) :
    0 < piterbargConst B P 1 d Set.univ := by
  rw [piterbargConst_one_univ hB hd, show 1 + 2 / d - 1 / (2 * d + 1) =
    (2 * d ^ 2 + 4 * d + 2) / (d * (2 * d + 1)) by
    field_simp [hd.ne', (by linarith : 2 * d + 1 ≠ 0)]; ring]; positivity

/-- **Two-sided Brownian Piterbarg asymptotic equivalence (`K = Set.univ`)**: as `δ → 0+`,
`piterbargConst B P 1 d Set.univ - discretePiterbargConst B P 1 δ d Set.univ` is asymptotically
equivalent to
`-(riemannZeta (1 / 2)).re / √Real.pi * √δ * discretePiterbargConst B P 1 δ d Set.univ`. -/
theorem piterbargConst_one_univ_sub_discrete_isEquivalent
    (hB : IsTwoSidedFBM (1 / 2) B P) {d : ℝ} (hd : 0 < d) :
    (fun δ : ℝ ↦ piterbargConst B P 1 d Set.univ - discretePiterbargConst B P 1 δ d Set.univ)
      ~[𝓝[>] (0 : ℝ)]
    (fun δ : ℝ ↦ -(riemannZeta (1 / 2)).re / √Real.pi * √δ *
      discretePiterbargConst B P 1 δ d Set.univ) :=
  isEquivalent_of_tendsto_one (tendsto_ratio_one_of_tendsto_sub_div_sqrt
    (piterbargConst_one_univ_pos hB hd) (tendsto_piterbargConst_one_univ_sub_div_sqrt hB hd))

end TwoSidedBrownianSpeed

/-! ### 5. Unified Brownian Speed of Convergence (`K = Set.Ici 0 ∨ K = Set.univ`) -/

section UnifiedBrownianSpeed

/-- **Unified `√δ` limit for Brownian Piterbarg constants**: for `0 < d` and
`K = Set.Ici 0 ∨ K = Set.univ`, `(piterbargConst B P 1 d K - discretePiterbargConst B P 1 δ d K) /
√δ` converges to `-(riemannZeta (1 / 2)).re / √Real.pi * piterbargConst B P 1 d K` as `δ → 0+`. -/
theorem tendsto_piterbargConst_one_sub_div_sqrt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ → Ω → ℝ} {d : ℝ} {K : Set ℝ}
    (hB : IsTwoSidedFBM (1 / 2) B P) (hd : 0 < d)
    (hK : K = Set.Ici 0 ∨ K = Set.univ) :
    Tendsto (fun δ : ℝ ↦ (piterbargConst B P 1 d K - discretePiterbargConst B P 1 δ d K) / √δ)
      (𝓝[>] 0) (𝓝 (-(riemannZeta (1 / 2)).re / √Real.pi * piterbargConst B P 1 d K)) :=
  hK.elim (fun h ↦ h ▸ tendsto_piterbargConst_one_Ici_sub_div_sqrt hB hd)
    (fun h ↦ h ▸ tendsto_piterbargConst_one_univ_sub_div_sqrt hB hd)

/-- **Unified unit-limit ratio for Brownian Piterbarg constants**: for `0 < d` and
`K = Set.Ici 0 ∨ K = Set.univ`, `(piterbargConst B P 1 d K - discretePiterbargConst B P 1 δ d K) /
(-(riemannZeta (1 / 2)).re / √Real.pi * √δ * discretePiterbargConst B P 1 δ d K) → 1` as `δ → 0+`.
-/
theorem tendsto_piterbargConst_one_sub_discrete_div
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ → Ω → ℝ} {d : ℝ} {K : Set ℝ}
    (hB : IsTwoSidedFBM (1 / 2) B P) (hd : 0 < d)
    (hK : K = Set.Ici 0 ∨ K = Set.univ) :
    Tendsto (fun δ : ℝ ↦ (piterbargConst B P 1 d K - discretePiterbargConst B P 1 δ d K) /
        (-(riemannZeta (1 / 2)).re / √Real.pi * √δ * discretePiterbargConst B P 1 δ d K))
      (𝓝[>] 0) (𝓝 1) := by
  rcases hK with rfl | rfl
  · exact tendsto_ratio_one_of_tendsto_sub_div_sqrt
      (by rw [piterbargConst_one_Ici hB hd]; positivity)
      (tendsto_piterbargConst_one_Ici_sub_div_sqrt hB hd)
  · exact tendsto_ratio_one_of_tendsto_sub_div_sqrt (piterbargConst_one_univ_pos hB hd)
      (tendsto_piterbargConst_one_univ_sub_div_sqrt hB hd)

/-- **Exact Brownian speed of convergence of Piterbarg constants**: for any two-sided Brownian
motion `B`, `0 < d`, and `K = Set.Ici 0 ∨ K = Set.univ`,
`piterbargConst B P 1 d K - discretePiterbargConst B P 1 δ d K` is asymptotically equivalent as
`δ → 0+` to `-(riemannZeta (1 / 2)).re / √Real.pi * √δ * discretePiterbargConst B P 1 δ d K`. -/
theorem piterbargConst_one_sub_discretePiterbargConst_isEquivalent
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ → Ω → ℝ} {d : ℝ} {K : Set ℝ}
    (hB : IsTwoSidedFBM (1 / 2) B P) (hd : 0 < d)
    (hK : K = Set.Ici 0 ∨ K = Set.univ) :
    (fun δ : ℝ ↦ piterbargConst B P 1 d K - discretePiterbargConst B P 1 δ d K) ~[𝓝[>] (0 : ℝ)]
      (fun δ : ℝ ↦ -(riemannZeta (1 / 2)).re / √Real.pi * √δ *
        discretePiterbargConst B P 1 δ d K) :=
  isEquivalent_of_tendsto_one (tendsto_piterbargConst_one_sub_discrete_div hB hd hK)

/-- **Concrete unconditional non-vacuity witness for Theorem 2.3**: for every `0 < d`, there exist a
probability measure `P` on `ℝ → ℝ` and an everywhere-continuous standard two-sided Brownian motion
`B` (`IsTwoSidedFBM (1 / 2) B P`) witnessing the closed-form values of `piterbargConst B P 1 d` and
the exact `√δ` asymptotic equivalence on both `Set.Ici 0` and `Set.univ`. -/
theorem exists_piterbargConst_one_speed_witness {d : ℝ} (hd : 0 < d) :
    ∃ (P : Measure (ℝ → ℝ)) (B : ℝ → (ℝ → ℝ) → ℝ),
      IsProbabilityMeasure P ∧ IsTwoSidedFBM (1 / 2) B P ∧ (∀ ω, Continuous (B · ω)) ∧
      piterbargConst B P 1 d (Set.Ici 0) = 1 + 1 / d ∧
      piterbargConst B P 1 d Set.univ = 1 + 2 / d - 1 / (2 * d + 1) ∧
      ∀ K : Set ℝ, K = Set.Ici 0 ∨ K = Set.univ →
        (fun δ : ℝ ↦ piterbargConst B P 1 d K - discretePiterbargConst B P 1 δ d K)
          ~[𝓝[>] (0 : ℝ)]
        (fun δ : ℝ ↦ -(riemannZeta (1 / 2)).re / √Real.pi * √δ *
          discretePiterbargConst B P 1 δ d K) := by
  obtain ⟨B, hB, hcont⟩ :=
    exists_continuous_isTwoSidedFBM (H := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨_, B, hB.isProbabilityMeasure, hB, hcont, piterbargConst_one_Ici hB hd,
    piterbargConst_one_univ hB hd, fun _ hK ↦
      piterbargConst_one_sub_discretePiterbargConst_isEquivalent hB hd hK⟩

end UnifiedBrownianSpeed

end Papers.arxiv_2209_13972
