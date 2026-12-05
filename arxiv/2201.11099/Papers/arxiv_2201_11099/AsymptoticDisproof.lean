module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, "On the behavior of
   multidimensional axisymmetric solutions of the repulsive Euler-Poisson equations",
   arXiv:2201.11099, https://arxiv.org/abs/2201.11099, DOI:
   https://doi.org/10.1016/j.physd.2022.133578. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2201_11099.CharacteristicFlow
public import Papers.arxiv_2201_11099.EulerPoissonSystem

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Papers.arxiv_2201_11099.PeriodAnalyticity
import Papers.arxiv_2201_11099.SimpleWaves

/-!
# Section 6 Support Remark and Disproof of Asymptotic Affinity

Formalization of:
1. **Section 6 Remark** (`Radial_EP_5.tex`, lines 1044–1048): admissible simple-wave initial data
   `(F₀, G₀)` have constant characteristic energy `charEnergy d (G₀ r) (F₀ r)` on `[0, ∞)` and
   cannot vanish at infinity or be compactly supported unless `(F₀, G₀) ≡ (0, 0)`.
2. **Disproof of asymptotic affinity** (`Theorem \ref{MT}` Part 2, lines 235–238;
   `Proposition \ref{Pr1}` Part 2, lines 816–818 & 823–824; Section 6, lines 948–951 & 1046–1048):
   for every `d ≥ 2` and every `ε > 0`, there exist `C²` simple-wave initial data `(F₀, G₀)` whose
   `C²`-norm on `[0, ∞)` is strictly less than `ε`, generating a global `C²` solution `(F, G, n, Φ)`
   in the polar, radial cold-plasma, simple-wave, and repulsive Euler–Poisson formulations with
   strictly positive density and global amplitude `< ε`, which is neither affine nor converges on
   `[0, 2]` (or `closedBall 0 2`) to any affine matrix pair `(𝔙(t) x, 𝔈(t) x)` or radially constant
   profile `(f(t), g(t))` as `t → ∞`, and whose spatial derivatives remain bounded away from `0` at
   every period return `t = k * T`.

## Main declarations

* `charEnergy_const_of_isSimpleWaveInitData`, `simpleWaveInitData_tendsto_zero_eq_zero`,
  `simpleWaveInitData_compactSupport_eq_zero`: Section 6 Remark (lines 1044–1048).
* `exists_small_charTraj`: sublevel-energy trapping producing arbitrarily small nontrivial periodic
  characteristic orbits.
* `contDiffOn_two_of_phaseShift`: `C²([0, ∞) × [0, ∞))` regularity upgrade for phase-shift
  simple-wave solutions when `τ ∈ C²(ℝ)`.
* `not_proposition1_asymptotic_affine`, `not_mainTheorem_asymptotic_affine`: counterexamples
  refuting asymptotic affinity in Theorem `\ref{MT}` Part 2 and Proposition `\ref{Pr1}` Part 2.

## Source correspondence

Corresponds to `Radial_EP_5.tex` (`arXiv:2201.11099v2`): Theorem `\ref{MT}` Part 2 (lines
235–238), Proposition `\ref{Pr1}` Part 2 (lines 816–818, 823–824), and Section 6 (lines 948–951,
1044–1048).

## Formalization Notes

See `README.md` (`## Refuted Key Results` and `## Formalization Notes`).
-/

open Filter Interval MeasureTheory Set Topology
open scoped ContDiff Matrix

namespace Papers.arxiv_2201_11099

public noncomputable section

/-! ### 1. Section 6 Remark: No Nonzero Compactly Supported or Decaying Simple-Wave Data -/

/-- **Section 6 Remark (constant energy along simple-wave data)**: for `1 ≤ d`, along any
`IsInitialData d F₀ G₀` satisfying `IsSimpleWaveInitData d F₀ G₀`, the characteristic mechanical
energy `r ↦ charEnergy d (G₀ r) (F₀ r)` is constant on `[0, ∞)`. -/
theorem charEnergy_const_of_isSimpleWaveInitData {d : ℕ} (hd : 1 ≤ d) {F₀ G₀ : ℝ → ℝ}
    (hinit : IsInitialData d F₀ G₀) (hsw : IsSimpleWaveInitData d F₀ G₀) :
    ∀ r ≥ 0, charEnergy d (G₀ r) (F₀ r) = charEnergy d (G₀ 0) (F₀ 0) := by
  obtain ⟨hF₀_2, hG₀_2, hn₀⟩ := (isInitialData_def d F₀ G₀).mp hinit
  have hF₀ := hF₀_2.of_le one_le_two
  have hG₀ := hG₀_2.of_le one_le_two
  have hG_lt : ∀ r ≥ 0, G₀ r < 1 / (d : ℝ) := lt_inv_dim_of_pos_density_profile hd hG₀
    fun r hr ↦ by rw [← radialDivProfile_def, ← radialDensityProfile_def]; exact hn₀ r hr
  let E_init : ℝ → ℝ := fun r ↦ charEnergy d (G₀ r) (F₀ r)
  have hderiv : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt E_init 0 (Ici 0) r := fun r hr ↦ by
    have hd_r := hasDerivWithinAt_charEnergy_init hd hF₀ hG₀ hr (hG_lt r hr)
    rw [(isSimpleWaveInitData_def d F₀ G₀).mp hsw r hr, mul_zero] at hd_r
    exact hd_r
  intro r hr
  exact Convex.is_const_of_fderivWithin_eq_zero (convex_Ici (0 : ℝ))
    (fun s hs ↦ (hderiv s hs).differentiableWithinAt)
    (fun s hs ↦ by
      simpa using (hderiv s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 s hs))
    hr self_mem_Ici

/-- **Section 6 Remark (`Radial_EP_5.tex`, lines 1044–1048)**: an admissible simple-wave initial
datum `(F₀, G₀)` cannot vanish as `r → ∞` unless `(F₀, G₀) ≡ (0, 0)` on `[0, ∞)`. -/
theorem simpleWaveInitData_tendsto_zero_eq_zero {d : ℕ} (hd : 1 ≤ d) {F₀ G₀ : ℝ → ℝ}
    (hinit : IsInitialData d F₀ G₀) (hsw : IsSimpleWaveInitData d F₀ G₀)
    (hF_lim : Tendsto F₀ atTop (𝓝 0)) (hG_lim : Tendsto G₀ atTop (𝓝 0)) :
    ∀ r ≥ 0, F₀ r = 0 ∧ G₀ r = 0 := by
  obtain ⟨_, hG₀_2, hn₀⟩ := (isInitialData_def d F₀ G₀).mp hinit
  have hG_lt : ∀ r ≥ 0, G₀ r < 1 / (d : ℝ) :=
    lt_inv_dim_of_pos_density_profile hd (hG₀_2.of_le one_le_two)
      fun r hr ↦ by rw [← radialDivProfile_def, ← radialDensityProfile_def]; exact hn₀ r hr
  have hconst := charEnergy_const_of_isSimpleWaveInitData hd hinit hsw
  have hE_lim : Tendsto (fun r ↦ charEnergy d (G₀ r) (F₀ r)) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun p : ℝ × ℝ ↦ charEnergy d p.1 p.2) (0, 0) :=
      (continuousOn_charEnergy hd).continuousAt
        ((isOpen_lt continuous_fst continuous_const).mem_nhds
          (show (0 : ℝ) < 1 / (d : ℝ) by positivity))
    simpa only [Function.comp_def, charEnergy_zero] using
      hcont.tendsto.comp (hG_lim.prodMk_nhds hF_lim)
  have hE_const_tend : Tendsto (fun r ↦ charEnergy d (G₀ r) (F₀ r)) atTop
      (𝓝 (charEnergy d (G₀ 0) (F₀ 0))) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun r hr ↦ (hconst r hr).symm)
  have hE0 : charEnergy d (G₀ 0) (F₀ 0) = 0 := tendsto_nhds_unique hE_const_tend hE_lim
  intro r hr
  have hEr : charEnergy d (G₀ r) (F₀ r) = 0 := (hconst r hr).trans hE0
  obtain ⟨hGr, hFr⟩ := (charEnergy_eq_zero_iff hd (hG_lt r hr)).mp hEr
  exact ⟨hFr, hGr⟩

/-- **Section 6 Remark (compact-support corollary)**: no nonzero compactly supported
`IsInitialData` is a simple wave on `[0, ∞)`. -/
theorem simpleWaveInitData_compactSupport_eq_zero {d : ℕ} (hd : 1 ≤ d) {F₀ G₀ : ℝ → ℝ}
    (hinit : IsInitialData d F₀ G₀) (hsw : IsSimpleWaveInitData d F₀ G₀)
    (hcs : ∃ R ≥ 0, ∀ r ≥ R, F₀ r = 0 ∧ G₀ r = 0) :
    ∀ r ≥ 0, F₀ r = 0 ∧ G₀ r = 0 := by
  obtain ⟨R, _, hR⟩ := hcs
  exact simpleWaveInitData_tendsto_zero_eq_zero hd hinit hsw
    (tendsto_const_nhds.congr' ((eventually_ge_atTop R).mono fun r hr ↦ (hR r hr).1.symm))
    (tendsto_const_nhds.congr' ((eventually_ge_atTop R).mono fun r hr ↦ (hR r hr).2.symm))

/-! ### 2. Small-Amplitude Energy-Barrier Trapping for Characteristic Orbits -/

/-- For every `d ≥ 2` and `η > 0`, there exists `G_b ∈ (0, 1 / d)` such that the periodic
characteristic trajectory starting at `(G_b, 0)` remains uniformly bounded by `η` in both
components for all `s ∈ ℝ`. -/
theorem exists_small_charTraj {d : ℕ} (hd : 2 ≤ d) {η : ℝ} (hη : 0 < η) :
    ∃ G_b : ℝ, 0 < G_b ∧ G_b < 1 / (d : ℝ) ∧
      ∀ s : ℝ, |(charTraj d G_b 0 s).1| ≤ η ∧ |(charTraj d G_b 0 s).2| ≤ η := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let η₁ : ℝ := min η (1 / (2 * (d : ℝ)))
  have hη₁_pos : 0 < η₁ := lt_min hη (by positivity)
  have hη₁_le : η₁ ≤ η := min_le_left _ _
  have hη₁_lt_inv : η₁ < 1 / (d : ℝ) := by
    have h1 : 1 / (2 * (d : ℝ)) < 1 / (d : ℝ) :=
      div_lt_div_of_pos_left zero_lt_one hd_pos (by linarith)
    exact (min_le_right _ _).trans_lt h1
  have hneg_lt_inv : -η₁ < 1 / (d : ℝ) := by linarith
  let s_lo : ℝ := newtonCoord d (-η₁)
  let s_hi : ℝ := newtonCoord d η₁
  have hs_lo_pos : 0 < s_lo := newtonCoord_pos hd1 hneg_lt_inv
  have hs_lo_lt1 : s_lo < 1 := (newtonCoord_lt_one_iff hd1 hneg_lt_inv).mpr (by linarith)
  have hs_hi_gt1 : 1 < s_hi := (one_lt_newtonCoord_iff hd1 hη₁_lt_inv).mpr hη₁_pos
  have hV_lo : 0 < newtonPotential d s_lo := by
    rw [← newtonPotential_one d]
    exact strictAntiOn_newtonPotential_Ioc hd1 ⟨hs_lo_pos, hs_lo_lt1.le⟩ ⟨zero_lt_one, le_rfl⟩
      hs_lo_lt1
  have hV_hi : 0 < newtonPotential d s_hi := by
    rw [← newtonPotential_one d]
    exact strictMonoOn_newtonPotential_Ici hd1 le_rfl hs_hi_gt1.le hs_hi_gt1
  let E_cap : ℝ :=
    (1 / 2 : ℝ) * min (min (newtonPotential d s_lo) (newtonPotential d s_hi))
      ((1 / 2 : ℝ) * (η₁ * s_lo) ^ 2)
  have hE_cap_pos : 0 < E_cap := by
    have hkin : 0 < (1 / 2 : ℝ) * (η₁ * s_lo) ^ 2 := by positivity
    have hmin : 0 < min (min (newtonPotential d s_lo) (newtonPotential d s_hi))
        ((1 / 2 : ℝ) * (η₁ * s_lo) ^ 2) := lt_min (lt_min hV_lo hV_hi) hkin
    exact mul_pos (by norm_num) hmin
  have hE_cont : ContinuousAt (fun G : ℝ ↦ charEnergy d G 0) 0 := by
    have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ {p : ℝ × ℝ | p.1 < 1 / (d : ℝ)} :=
      show (0 : ℝ) < 1 / (d : ℝ) by positivity
    have hca : ContinuousAt (fun p : ℝ × ℝ ↦ charEnergy d p.1 p.2) (0, 0) :=
      (continuousOn_charEnergy hd1).continuousAt
        ((isOpen_lt continuous_fst continuous_const).mem_nhds h0_mem)
    have hpair : ContinuousAt (fun G : ℝ ↦ (G, (0 : ℝ))) 0 :=
      continuousAt_id.prodMk continuousAt_const
    exact ContinuousAt.comp (g := fun p : ℝ × ℝ ↦ charEnergy d p.1 p.2)
      (f := fun G : ℝ ↦ (G, (0 : ℝ))) hca hpair
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hE_cont E_cap hE_cap_pos
  let G_b : ℝ := min (δ / 2) (η₁ / 2)
  have hGb_pos : 0 < G_b := lt_min (by positivity) (by positivity)
  have hGb_lt_inv : G_b < 1 / (d : ℝ) :=
    ((min_le_right _ _).trans_lt (half_lt_self hη₁_pos)).trans hη₁_lt_inv
  have hE_Gb : charEnergy d G_b 0 < E_cap := by
    have hdist : dist G_b 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hGb_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    have h := hδ hdist
    rw [Real.dist_eq, charEnergy_zero, sub_zero, abs_of_nonneg (charEnergy_nonneg hd1 hGb_lt_inv 0)]
      at h
    exact h
  refine ⟨G_b, hGb_pos, hGb_lt_inv, fun s ↦ ?_⟩
  let G := (charTraj d G_b 0 s).1
  let F := (charTraj d G_b 0 s).2
  have hG_lt : G < 1 / (d : ℝ) := charTraj_fst_lt hd (F₀ := 0) hGb_lt_inv s
  have hs_pos : 0 < newtonCoord d G := newtonCoord_pos hd1 hG_lt
  have hEs : charEnergy d G F = charEnergy d G_b 0 := charEnergy_charTraj hd (F₀ := 0) hGb_lt_inv s
  have hpot_lt : newtonPotential d (newtonCoord d G) < E_cap := by
    have hnn : 0 ≤ (1 / 2 : ℝ) * (F * newtonCoord d G) ^ 2 := by positivity
    rw [charEnergy_def] at hEs; linarith
  have hG_lo : -η₁ ≤ G := by
    by_contra! hlt
    have hns_lt : newtonCoord d G < s_lo := strictMonoOn_newtonCoord hd1 hG_lt hneg_lt_inv hlt
    have hV_gt : newtonPotential d s_lo < newtonPotential d (newtonCoord d G) :=
      strictAntiOn_newtonPotential_Ioc hd1 ⟨hs_pos, (hns_lt.trans hs_lo_lt1).le⟩
        ⟨hs_lo_pos, hs_lo_lt1.le⟩ hns_lt
    have hcap : E_cap ≤ newtonPotential d s_lo := by
      have hmin : min (min (newtonPotential d s_lo) (newtonPotential d s_hi))
          ((1 / 2 : ℝ) * (η₁ * s_lo) ^ 2) ≤ newtonPotential d s_lo :=
        (min_le_left _ _).trans (min_le_left _ _)
      dsimp [E_cap]; linarith [hV_lo]
    linarith
  have hG_hi : G ≤ η₁ := by
    by_contra! hgt
    have hs_hi_lt : s_hi < newtonCoord d G := strictMonoOn_newtonCoord hd1 hη₁_lt_inv hG_lt hgt
    have hV_gt : newtonPotential d s_hi < newtonPotential d (newtonCoord d G) :=
      strictMonoOn_newtonPotential_Ici hd1 hs_hi_gt1.le (hs_hi_gt1.trans hs_hi_lt).le hs_hi_lt
    have hcap : E_cap ≤ newtonPotential d s_hi := by
      have hmin : min (min (newtonPotential d s_lo) (newtonPotential d s_hi))
          ((1 / 2 : ℝ) * (η₁ * s_lo) ^ 2) ≤ newtonPotential d s_hi :=
        (min_le_left _ _).trans (min_le_right _ _)
      dsimp [E_cap]; linarith [hV_hi]
    linarith
  have hs_ge : s_lo ≤ newtonCoord d G :=
    (strictMonoOn_newtonCoord hd1).monotoneOn hneg_lt_inv hG_lt hG_lo
  have hkin_lt : (1 / 2 : ℝ) * (F * s_lo) ^ 2 ≤ (1 / 2 : ℝ) * (η₁ * s_lo) ^ 2 := by
    have hpot_nn := newtonPotential_nonneg hd1 hs_pos
    have hcap : E_cap ≤ (1 / 2 : ℝ) * (η₁ * s_lo) ^ 2 := by
      have hmin : min (min (newtonPotential d s_lo) (newtonPotential d s_hi))
          ((1 / 2 : ℝ) * (η₁ * s_lo) ^ 2) ≤ (1 / 2 : ℝ) * (η₁ * s_lo) ^ 2 := min_le_right _ _
      have hpos : 0 ≤ (1 / 2 : ℝ) * (η₁ * s_lo) ^ 2 := by positivity
      dsimp [E_cap]; linarith
    have hF_le : (F * s_lo) ^ 2 ≤ (F * newtonCoord d G) ^ 2 := by
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs_lo_pos.le hs_ge 2) (sq_nonneg F)
    rw [charEnergy_def] at hEs; linarith
  have hF_abs : |F| ≤ η₁ := by
    have h1 : (F * s_lo) ^ 2 ≤ (η₁ * s_lo) ^ 2 := by linarith
    have h2 : |F * s_lo| ≤ |η₁ * s_lo| := sq_le_sq.mp h1
    rw [abs_mul, abs_mul, abs_of_pos hs_lo_pos, abs_of_pos hη₁_pos] at h2
    exact le_of_mul_le_mul_right h2 hs_lo_pos
  exact ⟨(abs_le.mpr ⟨hG_lo, hG_hi⟩).trans hη₁_le, hF_abs.trans hη₁_le⟩

/-! ### 3. `C²` Regularity Upgrade for Global Phase-Shift Simple Waves -/

/-- Any global phase-shift simple-wave solution `(F, G)` associated with `τ : ℝ → ℝ`
(`ContDiff ℝ 2 τ`) and `G_b < 1 / d` is `ContDiffOn ℝ 2` on `[0, ∞) × [0, ∞)` (hence induces an
`IsEulerPoissonSolOn` solution via `isEulerPoissonSolOn_radialField`). -/
theorem contDiffOn_two_of_phaseShift {d : ℕ} (hd : 2 ≤ d) {G_b F_b : ℝ}
    (hGb : G_b < 1 / (d : ℝ)) {τ : ℝ → ℝ} (hτ : ContDiff ℝ 2 τ)
    (hq_pos : ∀ r₀ > 0, ∀ t ≥ 0, 0 < 1 + r₀ * derivWithin τ (Ici 0) r₀ *
      ((charTraj d G_b F_b (t + τ r₀)).2 - (charTraj d G_b F_b (τ r₀)).2))
    {F G : ℝ → ℝ → ℝ}
    (hchar : ∀ t ≥ 0, ∀ r₀ ≥ 0,
      F t (charRadiusCurve d (fun _ r ↦ (charTraj d G_b F_b (τ r)).1)
        (fun _ r ↦ (charTraj d G_b F_b (τ r)).2) r₀ t) =
        (charTraj d G_b F_b (t + τ r₀)).2 ∧
      G t (charRadiusCurve d (fun _ r ↦ (charTraj d G_b F_b (τ r)).1)
        (fun _ r ↦ (charTraj d G_b F_b (τ r)).2) r₀ t) =
        (charTraj d G_b F_b (t + τ r₀)).1)
    (hsurj : ∀ t ≥ 0, ∀ r ≥ 0, ∃ r₀ ≥ 0,
      charRadiusCurve d (fun _ r ↦ (charTraj d G_b F_b (τ r)).1)
        (fun _ r ↦ (charTraj d G_b F_b (τ r)).2) r₀ t = r) :
    ContDiffOn ℝ 2 (Function.uncurry F) (Ici 0 ×ˢ Ici 0) ∧
      ContDiffOn ℝ 2 (Function.uncurry G) (Ici 0 ×ˢ Ici 0) := by
  let γ := charTraj d G_b F_b
  let G₀ : ℝ → ℝ := fun r ↦ (γ (τ r)).1
  let F₀ : ℝ → ℝ := fun r ↦ (γ (τ r)).2
  have hγ_c2 : ContDiff ℝ 2 γ := (contDiffOn_univ.mp ((contDiffOn_charTraj hd).comp
    ((contDiff_const (c := (G_b, F_b))).prodMk contDiff_id).contDiffOn
    (s := univ) fun _ _ ↦ ⟨hGb, mem_univ _⟩)).of_le (by simp)
  have hG₀_lt : ∀ ρ : ℝ, G₀ ρ < 1 / (d : ℝ) := fun ρ ↦ charTraj_fst_lt hd hGb (τ ρ)
  have hG₀_c1 : ContDiffOn ℝ 1 G₀ univ :=
    (contDiff_fst.comp (hγ_c2.comp hτ)).of_le one_le_two |>.contDiffOn
  have hF₀_c1 : ContDiffOn ℝ 1 F₀ univ :=
    (contDiff_snd.comp (hγ_c2.comp hτ)).of_le one_le_two |>.contDiffOn
  have hsh : ∀ ρ s : ℝ, charTraj d (G₀ ρ) (F₀ ρ) s = γ (s + τ ρ) := fun ρ s ↦ by
    dsimp [G₀, F₀, γ]; rw [← charTraj_add hd hGb (τ ρ) s, add_comm]
  let R_ext : ℝ → ℝ → ℝ := fun t r₀ ↦ r₀ * Real.exp (∫ s in (0 : ℝ)..t, (γ (s + τ r₀)).2)
  have hR_eq : ∀ t : ℝ, ∀ r₀ ≥ 0,
      R_ext t r₀ = charRadiusCurve d (fun _ ↦ G₀) (fun _ ↦ F₀) r₀ t := fun t r₀ _ ↦ by
    dsimp [R_ext]; rw [charRadiusCurve_def]; simp_rw [hsh]
  let H : (ℝ × ℝ) → ℝ → ℝ := fun p s ↦ (γ (p.1 * s + τ p.2)).2
  have hH_c2 : ContDiffOn ℝ (2 : ℕ∞) H.uncurry (univ ×ˢ [[(0 : ℝ), 1]]) :=
    (contDiff_snd.comp (hγ_c2.comp (((contDiff_fst.comp contDiff_fst).mul contDiff_snd).add
      (hτ.comp (contDiff_snd.comp contDiff_fst))))).contDiffOn
  have hInt_c2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..1, H p s) :=
    contDiffOn_univ.mp (hH_c2.parametric_intervalIntegral (μ := volume) isOpen_univ)
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, R_ext p.1 p.2)
  have hΦ_c2 : ContDiff ℝ 2 Φ := contDiffOn_univ.mp
    ((contDiffOn_fst.prodMk (contDiffOn_snd.mul (contDiffOn_fst.mul hInt_c2.contDiffOn).exp)).congr
      fun p _ ↦ by
        dsimp [Φ, R_ext]
        rw [show (∫ s in (0 : ℝ)..p.1, (γ (s + τ p.2)).2) = p.1 * ∫ s in (0 : ℝ)..1, H p s by
          simpa only [mul_zero, mul_one, smul_eq_mul, H] using
            (intervalIntegral.smul_integral_comp_mul_left (fun s ↦ (γ (s + τ p.2)).2) p.1
              (a := 0) (b := 1)).symm])
  have hpoint : ∀ t₀ ≥ (0 : ℝ), ∀ r_pt ≥ 0, ∃ r₀ ≥ 0, R_ext t₀ r₀ = r_pt ∧
      ContDiffWithinAt ℝ 2 (Function.uncurry F) (Ici 0 ×ˢ Ici 0) (t₀, r_pt) ∧
      ContDiffWithinAt ℝ 2 (Function.uncurry G) (Ici 0 ×ˢ Ici 0) (t₀, r_pt) := by
    intro t₀ ht₀ r_pt hr_pt
    obtain ⟨r₀, hr₀_nn, hr₀_eq⟩ := hsurj t₀ ht₀ r_pt hr_pt
    have hR₀ : R_ext t₀ r₀ = r_pt := (hR_eq t₀ r₀ hr₀_nn).trans hr₀_eq
    have hR_r : HasDerivAt (R_ext t₀) (Real.exp (∫ s in (0 : ℝ)..t₀, (γ (s + τ r₀)).2) *
        charVarQ d G₀ F₀ r₀ t₀) r₀ := by
      have hd_r := hasDerivAt_charRadius_rad_open hd isOpen_univ (mem_univ r₀) hG₀_c1 hF₀_c1
        (fun ρ _ ↦ hG₀_lt ρ) t₀
      have hfun_eq : (fun ρ ↦ ρ * Real.exp (∫ s in (0 : ℝ)..t₀,
          (charTraj d (G₀ ρ) (F₀ ρ) s).2)) = R_ext t₀ := funext fun ρ ↦ by
        dsimp [R_ext]; simp_rw [hsh]
      rw [hfun_eq] at hd_r
      simpa only [hsh] using hd_r
    have hq_r₀_pos : 0 < charVarQ d G₀ F₀ r₀ t₀ := by
      rcases hr₀_nn.eq_or_lt with rfl | hr₀_pos
      · simp
      · rw [charVarQ_of_charTraj_phaseShift hd hGb (hτ.contDiffOn.of_le one_le_two) hr₀_pos t₀]
        exact hq_pos r₀ hr₀_pos t₀ ht₀
    let a : ℝ := (γ (t₀ + τ r₀)).2 * R_ext t₀ r₀
    let b : ℝ := Real.exp (∫ s in (0 : ℝ)..t₀, (γ (s + τ r₀)).2) * charVarQ d G₀ F₀ r₀ t₀
    have hb_pos : 0 < b := mul_pos (Real.exp_pos _) hq_r₀_pos
    have hR_t : HasDerivAt (fun t ↦ R_ext t r₀) a t₀ := by
      have hd_t := hasDerivAt_charRadiusCurve hd (fun _ ↦ G₀) (fun _ ↦ F₀) (hG₀_lt r₀) t₀
      have hfun_eq : charRadiusCurve d (fun _ ↦ G₀) (fun _ ↦ F₀) r₀ =
          fun t ↦ R_ext t r₀ := funext fun t ↦ (hR_eq t r₀ hr₀_nn).symm
      rw [hfun_eq] at hd_t
      simpa [a, hsh, R_ext] using hd_t
    let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
      { toFun := fun v ↦ (v.1, a * v.1 + b * v.2),
        invFun := fun w ↦ (w.1, (w.2 - a * w.1) / b),
        map_add' := fun _ _ ↦ by ext <;> simp; ring,
        map_smul' := fun _ _ ↦ by ext <;> simp; ring,
        left_inv := fun _ ↦ by ext <;> simp [hb_pos.ne'],
        right_inv := fun _ ↦ by ext <;> simp; field_simp [hb_pos.ne']; ring,
        continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
    have hΦ_at : ContDiffAt ℝ 2 Φ (t₀, r₀) := hΦ_c2.contDiffAt
    have hΦ_d : HasFDerivAt Φ (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (t₀, r₀) := by
      have hfd := (hΦ_at.differentiableAt (by norm_num)).hasFDerivAt
      have hc1 := (hfd.comp_hasDerivAt t₀ ((hasDerivAt_id' t₀).prodMk
        (hasDerivAt_const t₀ r₀))).unique ((hasDerivAt_id' t₀).prodMk hR_t)
      have hc2 := (hfd.comp_hasDerivAt r₀ ((hasDerivAt_const r₀ t₀).prodMk
        (hasDerivAt_id' r₀))).unique ((hasDerivAt_const r₀ t₀).prodMk hR_r)
      refine hfd.congr_fderiv (ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_)
      rw [show (u, v) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
        map_add, map_smul, map_smul, map_add, map_smul, map_smul, hc1, hc2]
      ext <;> simp [L, b]
    let Ψ := hΦ_at.localInverse hΦ_d (by norm_num)
    have hpt : (t₀, r_pt) = Φ (t₀, r₀) := Prod.ext rfl hR₀.symm
    have hΨ_c2 : ContDiffAt ℝ 2 Ψ (t₀, r_pt) := hpt ▸ hΦ_at.to_localInverse hΦ_d (by norm_num)
    have h1 : ∀ᶠ q in 𝓝 (t₀, r_pt), Φ (Ψ q) = q :=
      hpt ▸ (hΦ_at.hasStrictFDerivAt hΦ_d (by norm_num)).eventually_right_inverse
    have hΨ_vals : ∀ q ∈ Ici 0 ×ˢ Ici 0, Φ (Ψ q) = q →
        F q.1 q.2 = (γ (q.1 + τ (Ψ q).2)).2 ∧ G q.1 q.2 = (γ (q.1 + τ (Ψ q).2)).1 :=
      fun q hq hqΦ ↦ by
        have hq1 : (Ψ q).1 = q.1 := by simpa [Φ] using congrArg Prod.fst hqΦ
        have hqR : R_ext q.1 (Ψ q).2 = q.2 := by simpa [Φ, hq1] using congrArg Prod.snd hqΦ
        have hΨ_nn : 0 ≤ (Ψ q).2 := by
          by_contra! hneg; have hq2 : 0 ≤ q.2 := hq.2; dsimp [R_ext] at hqR; rw [← hqR] at hq2
          linarith [mul_neg_of_neg_of_pos hneg
            (Real.exp_pos (∫ s in (0 : ℝ)..q.1, (γ (s + τ (Ψ q).2)).2))]
        have hc := hchar q.1 hq.1 (Ψ q).2 hΨ_nn
        rw [← hR_eq q.1 (Ψ q).2 hΨ_nn, hqR] at hc
        exact hc
    have hloc_c2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ γ (q.1 + τ (Ψ q).2)) (t₀, r_pt) :=
      (hγ_c2.contDiffAt).comp _ (contDiffAt_fst.add (hτ.contDiffAt.comp _ (hΨ_c2.snd)))
    have hF_loc := (contDiffAt_snd.comp _ hloc_c2).contDiffWithinAt (s := Ici 0 ×ˢ Ici 0)
    have hG_loc := (contDiffAt_fst.comp _ hloc_c2).contDiffWithinAt (s := Ici 0 ×ˢ Ici 0)
    refine ⟨r₀, hr₀_nn, hR₀, ?_, ?_⟩
    · exact hF_loc.congr_of_eventuallyEq
        (by filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with q hqΦ hqS
            exact (hΨ_vals q hqS hqΦ).1)
        (hΨ_vals (t₀, r_pt) ⟨ht₀, hr_pt⟩ h1.self_of_nhds).1
    · exact hG_loc.congr_of_eventuallyEq
        (by filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with q hqΦ hqS
            exact (hΨ_vals q hqS hqΦ).2)
        (hΨ_vals (t₀, r_pt) ⟨ht₀, hr_pt⟩ h1.self_of_nhds).2
  exact ⟨fun ⟨t₀, r_pt⟩ ⟨ht₀, hr_pt⟩ ↦ (hpoint t₀ ht₀ r_pt hr_pt).choose_spec.2.2.1,
    fun ⟨t₀, r_pt⟩ ⟨ht₀, hr_pt⟩ ↦ (hpoint t₀ ht₀ r_pt hr_pt).choose_spec.2.2.2⟩

/-! ### 4. Disproof of Asymptotic Affinity (`\ref{MT}` Part 2 & `\ref{Pr1}` Part 2) -/

private lemma smoothTransition_deriv_eq_zero_of_nonpos' {x : ℝ} (hx : x ≤ 0) :
    deriv Real.smoothTransition x = 0 :=
  ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero x).hasDerivAt
    |>.hasDerivWithinAt.derivWithin (uniqueDiffOn_Iic 0 x hx) |>.symm.trans
    (((hasDerivWithinAt_const x (Iic 0) (0 : ℝ)).congr
      (fun _ hy ↦ Real.smoothTransition.zero_of_nonpos hy)
      (Real.smoothTransition.zero_of_nonpos hx)).derivWithin (uniqueDiffOn_Iic 0 x hx))

private lemma smoothTransition_deriv_eq_zero_of_one_le' {x : ℝ} (hx : 1 ≤ x) :
    deriv Real.smoothTransition x = 0 :=
  ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero x).hasDerivAt
    |>.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 1 x hx) |>.symm.trans
    (((hasDerivWithinAt_const x (Ici 1) (1 : ℝ)).congr
      (fun _ hy ↦ Real.smoothTransition.one_of_one_le hy)
      (Real.smoothTransition.one_of_one_le hx)).derivWithin (uniqueDiffOn_Ici 1 x hx))

private lemma smoothTransition_c2_bounds :
    ∃ Cφ : ℝ, 1 ≤ Cφ ∧
      (∀ x : ℝ, |deriv Real.smoothTransition x| ≤ Cφ ∧
        |deriv (deriv Real.smoothTransition) x| ≤ Cφ) ∧
      ∃ x₀ ∈ Ioo (0 : ℝ) 1, deriv Real.smoothTransition x₀ = 1 := by
  let φ := Real.smoothTransition
  have hφ_c2 : ContDiff ℝ 2 φ := Real.smoothTransition.contDiff
  have hφ'_c1 : ContDiff ℝ 1 (deriv φ) :=
    (contDiff_succ_iff_deriv.mp (hφ_c2 : ContDiff ℝ ((1 : ℕ∞) + 1) φ)).2.2
  have hφ_d1 : Differentiable ℝ φ := (hφ_c2.of_le one_le_two).differentiable one_ne_zero
  have hφ'_d1 : Differentiable ℝ (deriv φ) := hφ'_c1.differentiable one_ne_zero
  obtain ⟨x₀, hx₀, hx₀_d⟩ := exists_deriv_eq_slope φ zero_lt_one
    Real.smoothTransition.continuous.continuousOn fun x _ ↦ (hφ_d1 x).differentiableWithinAt
  dsimp [φ] at hx₀_d
  rw [Real.smoothTransition.one, Real.smoothTransition.zero] at hx₀_d; norm_num at hx₀_d
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφ_c2.continuous_deriv one_le_two).continuousOn
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφ'_c1.continuous_deriv le_rfl).continuousOn
  let Cφ := max 1 (max C₁ C₂)
  refine ⟨Cφ, le_max_left _ _, fun x ↦ ⟨?_, ?_⟩, x₀, hx₀, hx₀_d⟩
  · rcases le_or_gt x 0 with hx0 | hx0
    · rw [smoothTransition_deriv_eq_zero_of_nonpos' hx0, abs_zero]
      exact zero_le_one.trans (le_max_left _ _)
    · rcases le_or_gt 1 x with hx1 | hx1
      · rw [smoothTransition_deriv_eq_zero_of_one_le' hx1, abs_zero]
        exact zero_le_one.trans (le_max_left _ _)
      · exact (Real.norm_eq_abs _ ▸ hC₁ x ⟨hx0.le, hx1.le⟩).trans
          ((le_max_left _ _).trans (le_max_right _ _))
  · rcases le_or_gt x 0 with hx0 | hx0
    · have h0 : deriv (deriv φ) x = 0 :=
        ((hφ'_d1 x).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Iic 0 x hx0)).symm.trans
          (((hasDerivWithinAt_const x (Iic 0) (0 : ℝ)).congr
            (fun y hy ↦ smoothTransition_deriv_eq_zero_of_nonpos' hy)
            (smoothTransition_deriv_eq_zero_of_nonpos' hx0)).derivWithin
              (uniqueDiffOn_Iic 0 x hx0))
      rw [h0, abs_zero]; exact zero_le_one.trans (le_max_left _ _)
    · rcases le_or_gt 1 x with hx1 | hx1
      · have h0 : deriv (deriv φ) x = 0 :=
          ((hφ'_d1 x).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 1 x hx1)).symm.trans
            (((hasDerivWithinAt_const x (Ici 1) (0 : ℝ)).congr
              (fun y hy ↦ smoothTransition_deriv_eq_zero_of_one_le' hy)
              (smoothTransition_deriv_eq_zero_of_one_le' hx1)).derivWithin
                (uniqueDiffOn_Ici 1 x hx1))
        rw [h0, abs_zero]; exact zero_le_one.trans (le_max_left _ _)
      · exact (Real.norm_eq_abs _ ▸ hC₂ x ⟨hx0.le, hx1.le⟩).trans
          ((le_max_right _ _).trans (le_max_right _ _))

/-- **Disproof of asymptotic affinity (`Proposition \ref{Pr1}` Part 2 &
`Theorem \ref{MT}` Part 2)**: for every spatial dimension `d ≥ 2` and every `ε > 0`, there exist
`C²` simple-wave initial data `(F₀, G₀)` whose `C²`-norm on `[0, ∞)` is strictly less than `ε`,
generating a global `C²` solution `(F, G, n, Φ)` of the polar, cold-plasma, simple-wave, and
repulsive Euler–Poisson systems with `n > 0` and global amplitude `|F|, |G| < ε` that:
1. is not affine (`¬ IsAffineFieldOn d (Ici 0)`),
2. remains uniformly bounded away from every affine matrix field `(𝔙(t) x, 𝔈(t) x)` on
   `Metric.closedBall 0 2` (and from every radially constant profile `(f(t), g(t))` on `[0, 2]`)
   at all periodic return times `t = k * T`, and does not converge as `t → ∞` on `{1, 2}` /
   `{e₀, 2 • e₀}`,
3. has non-decaying spatial derivatives `F_r`, `G_r` at an explicit `r₀ ∈ [0, 2]` along both
   `t = k * T` and the characteristic `r(t)` (`prop2_s_nondecay_periodic`). -/
theorem not_proposition1_asymptotic_affine {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ F₀ G₀ : ℝ → ℝ, ∃ F G : ℝ → ℝ → ℝ, ∃ n Φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      ∃ T c₁ c₂ : ℝ, 0 < T ∧ 0 < c₁ ∧ 0 < c₂ ∧
        IsInitialData d F₀ G₀ ∧ IsSimpleWaveInitData d F₀ G₀ ∧
        (∀ r ≥ 0, |F₀ r| < ε ∧ |G₀ r| < ε ∧
          |derivWithin F₀ (Ici 0) r| < ε ∧ |derivWithin G₀ (Ici 0) r| < ε ∧
          |derivWithin (derivWithin F₀ (Ici 0)) (Ici 0) r| < ε ∧
          |derivWithin (derivWithin G₀ (Ici 0)) (Ici 0) r| < ε) ∧
        ContDiffOn ℝ 2 (Function.uncurry F) (Ici 0 ×ˢ Ici 0) ∧
        ContDiffOn ℝ 2 (Function.uncurry G) (Ici 0 ×ˢ Ici 0) ∧
        IsPolarColdPlasmaSolOn d (Ici 0) F G ∧
        IsColdPlasmaSolOn d (Ici 0) (fun t ↦ radialField (F t)) (fun t ↦ radialField (G t)) ∧
        IsSimpleWaveSolOn d (Ici 0) (fun t ↦ radialField (F t)) (fun t ↦ radialField (G t)) ∧
        IsEulerPoissonSolOn d 1 1 (Ici 0) n Φ (fun t ↦ radialField (F t)) ∧
        (∀ t ≥ 0, ∀ x, euclideanGrad (Φ t) x = -radialField (G t) x ∧ 0 < n t x) ∧
        (∀ r ≥ 0, F 0 r = F₀ r ∧ G 0 r = G₀ r) ∧
        (∀ t ≥ 0, ∀ r ≥ 0, |F t r| < ε ∧ |G t r| < ε ∧ 0 < radialDensityProfile d (G t) r) ∧
        ¬ IsAffineFieldOn d (Ici 0) (fun t ↦ radialField (F t)) (fun t ↦ radialField (G t)) ∧
        (∀ 𝔙 𝔈 : ℝ → Matrix (Fin d) (Fin d) ℝ, ∀ k : ℕ,
          ∃ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2,
            c₁ ≤ max ‖radialField (F ((k : ℝ) * T)) x -
                WithLp.toLp 2 (𝔙 ((k : ℝ) * T) *ᵥ x.ofLp)‖
              ‖radialField (G ((k : ℝ) * T)) x -
                WithLp.toLp 2 (𝔈 ((k : ℝ) * T) *ᵥ x.ofLp)‖) ∧
        (∀ f g : ℝ → ℝ, ∀ k : ℕ, ∃ r ∈ Icc (0 : ℝ) 2,
          c₁ ≤ max |F ((k : ℝ) * T) r - f ((k : ℝ) * T)|
            |G ((k : ℝ) * T) r - g ((k : ℝ) * T)|) ∧
        (∀ f g : ℝ → ℝ, ¬ (Tendsto (fun t ↦ F t 1 - f t) atTop (𝓝 0) ∧
          Tendsto (fun t ↦ F t 2 - f t) atTop (𝓝 0) ∧
          Tendsto (fun t ↦ G t 1 - g t) atTop (𝓝 0) ∧
          Tendsto (fun t ↦ G t 2 - g t) atTop (𝓝 0))) ∧
        (let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1;
          ∀ 𝔙 𝔈 : ℝ → Matrix (Fin d) (Fin d) ℝ,
            ¬ (Tendsto (fun t ↦ radialField (F t) e₀ - WithLp.toLp 2 (𝔙 t *ᵥ e₀.ofLp))
                atTop (𝓝 0) ∧
              Tendsto (fun t ↦ radialField (F t) (2 • e₀) -
                WithLp.toLp 2 (𝔙 t *ᵥ (2 • e₀).ofLp)) atTop (𝓝 0) ∧
              Tendsto (fun t ↦ radialField (G t) e₀ - WithLp.toLp 2 (𝔈 t *ᵥ e₀.ofLp))
                atTop (𝓝 0) ∧
              Tendsto (fun t ↦ radialField (G t) (2 • e₀) -
                WithLp.toLp 2 (𝔈 t *ᵥ (2 • e₀).ofLp)) atTop (𝓝 0))) ∧
        ∃ r₀ ∈ Icc (0 : ℝ) 2,
          (∀ k : ℕ, c₂ ≤ max |derivWithin (F ((k : ℝ) * T)) (Ici 0) r₀|
            |derivWithin (G ((k : ℝ) * T)) (Ici 0) r₀|) ∧
          ¬ Tendsto (fun t ↦ derivWithin (G t) (Ici 0)
            (charRadiusCurve d (fun _ ↦ G₀) (fun _ ↦ F₀) r₀ t)) atTop (𝓝 0) := by
  obtain ⟨G_b, hGb_pos, hGb_lt, hγ_small⟩ := exists_small_charTraj hd (half_pos hε)
  let γ := charTraj d G_b 0
  let T := charTrajectoryPeriod d G_b 0
  have hT_pos : 0 < T := charTrajectoryPeriod_pos hd hGb_lt
  have hne_b : (G_b, (0 : ℝ)) ≠ (0, 0) := fun h ↦ hGb_pos.ne' (congrArg Prod.fst h)
  have hper := periodic_charTraj hd (F₀ := 0) hGb_lt
  have hγ_c2 : ContDiff ℝ 2 γ := (contDiffOn_univ.mp ((contDiffOn_charTraj hd).comp
    ((contDiff_const (c := (G_b, (0 : ℝ)))).prodMk contDiff_id).contDiffOn
    (s := univ) fun _ _ ↦ ⟨hGb_lt, mem_univ _⟩)).of_le (by simp)
  let γ₁ : ℝ → ℝ := fun s ↦ (γ s).1
  let γ₂ : ℝ → ℝ := fun s ↦ (γ s).2
  have hγ₁_c2 : ContDiff ℝ 2 γ₁ := contDiff_fst.comp hγ_c2
  have hγ₂_c2 : ContDiff ℝ 2 γ₂ := contDiff_snd.comp hγ_c2
  have hγ₁'_c1 : ContDiff ℝ 1 (deriv γ₁) :=
    (contDiff_succ_iff_deriv.mp (hγ₁_c2 : ContDiff ℝ ((1 : ℕ∞) + 1) γ₁)).2.2
  have hγ₂'_c1 : ContDiff ℝ 1 (deriv γ₂) :=
    (contDiff_succ_iff_deriv.mp (hγ₂_c2 : ContDiff ℝ ((1 : ℕ∞) + 1) γ₂)).2.2
  obtain ⟨M₁₁, hM₁₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hγ₁_c2.continuous_deriv one_le_two).continuousOn (s := Icc (-1 : ℝ) 1)
  obtain ⟨M₁₂, hM₁₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hγ₁'_c1.continuous_deriv le_rfl).continuousOn (s := Icc (-1 : ℝ) 1)
  obtain ⟨M₂₁, hM₂₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hγ₂_c2.continuous_deriv one_le_two).continuousOn (s := Icc (-1 : ℝ) 1)
  obtain ⟨M₂₂, hM₂₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hγ₂'_c1.continuous_deriv le_rfl).continuousOn (s := Icc (-1 : ℝ) 1)
  let M_γ : ℝ := max 1 (max (max M₁₁ M₁₂) (max M₂₁ M₂₂))
  have hM_γ1 : 1 ≤ M_γ := le_max_left _ _
  have hM_γ_bd : ∀ u ∈ Icc (-1 : ℝ) 1,
      |deriv γ₁ u| ≤ M_γ ∧ |deriv (deriv γ₁) u| ≤ M_γ ∧
      |deriv γ₂ u| ≤ M_γ ∧ |deriv (deriv γ₂) u| ≤ M_γ := fun u hu ↦
    ⟨(Real.norm_eq_abs _ ▸ hM₁₁ u hu).trans
        (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)),
     (Real.norm_eq_abs _ ▸ hM₁₂ u hu).trans
        (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)),
     (Real.norm_eq_abs _ ▸ hM₂₁ u hu).trans
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)),
     (Real.norm_eq_abs _ ▸ hM₂₂ u hu).trans
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))⟩
  obtain ⟨Cφ, hCφ1, hφ_bd, x₀, hx₀, hx₀_d⟩ := smoothTransition_c2_bounds
  let M_b : ℝ := ε / 2
  have hn_amp : ∀ r : ℝ, |γ₂ r| ≤ M_b := fun r ↦ (hγ_small r).2
  let δ_sp : ℝ := 1 / (4 * (M_b + 1))
  have hδ_sp_pos : 0 < δ_sp := by positivity
  let α : ℝ := min (min (T / 2) 1) (min (δ_sp / (4 * Cφ)) (ε / (4 * M_γ * Cφ ^ 2)))
  have hα_pos : 0 < α := lt_min (lt_min (half_pos hT_pos) zero_lt_one)
    (lt_min (by positivity) (by positivity))
  have hα_lt_T : α < T :=
    (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hT_pos))
  have hα_le1 : α ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hα_sp : 4 * Cφ * α ≤ δ_sp :=
    (le_div_iff₀' (by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hα_eps : 4 * M_γ * Cφ ^ 2 * α ≤ ε :=
    (le_div_iff₀' (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  let φ := Real.smoothTransition
  let τ : ℝ → ℝ := fun r ↦ α * φ (r - 1)
  have hφ_c2 : ContDiff ℝ 2 φ := Real.smoothTransition.contDiff
  have hτ_c2 : ContDiff ℝ 2 τ :=
    contDiff_const.mul (hφ_c2.comp (contDiff_id.sub contDiff_const))
  have hτ_mem : ∀ r : ℝ, τ r ∈ Icc (-1 : ℝ) 1 := fun r ↦
    ⟨by have := Real.smoothTransition.nonneg (r - 1); dsimp [τ]; nlinarith,
     by have := Real.smoothTransition.le_one (r - 1); dsimp [τ]; nlinarith⟩
  have hτ_1 : τ 1 = 0 := by simp [τ, φ]
  have hτ_2 : τ 2 = α := by norm_num [τ, φ]
  have hτ_d : ∀ r : ℝ, HasDerivAt τ (α * deriv φ (r - 1)) r := fun r ↦ by
    have hd1 := ((hφ_c2.of_le one_le_two).differentiable one_ne_zero (r - 1)).hasDerivAt
    simpa [τ] using (hd1.comp r ((hasDerivAt_id' r).sub_const 1)).const_mul α
  have hτ_deriv : ∀ r ≥ 0, derivWithin τ (Ici 0) r = α * deriv φ (r - 1) := fun r hr ↦
    (hτ_d r).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 r hr)
  have hτ_sp : ∀ r ≥ 0, |r * derivWithin τ (Ici 0) r| ≤ δ_sp := fun r hr ↦ by
    rw [hτ_deriv r hr]
    rcases le_or_gt 2 r with hr2 | hr2
    · rw [smoothTransition_deriv_eq_zero_of_one_le' (by linarith), mul_zero, mul_zero, abs_zero]
      exact hδ_sp_pos.le
    · rw [abs_mul, abs_mul, abs_of_nonneg hr, abs_of_pos hα_pos]
      have hbd1 : α * |deriv φ (r - 1)| ≤ α * Cφ :=
        mul_le_mul_of_nonneg_left (hφ_bd (r - 1)).1 hα_pos.le
      have hbd2 : r * (α * |deriv φ (r - 1)|) ≤ 2 * (α * Cφ) :=
        mul_le_mul hr2.le hbd1 (by positivity) zero_le_two
      linarith
  have hn₀_lt : ∀ r ≥ 0, r * derivWithin τ (Ici 0) r * (γ (τ r)).2 < 1 := fun r hr ↦ by
    have h1 := mul_le_mul (hτ_sp r hr) (hn_amp (τ r)) (abs_nonneg _) hδ_sp_pos.le
    rw [← abs_mul] at h1
    have hδM : δ_sp * M_b ≤ 1 / 4 := by
      dsimp [δ_sp]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    exact (le_abs_self _).trans_lt (h1.trans_lt (by linarith))
  have hq_pos : ∀ r₀ > 0, ∀ t ≥ 0, 0 < 1 + r₀ * derivWithin τ (Ici 0) r₀ *
      ((γ (t + τ r₀)).2 - (γ (τ r₀)).2) := fun r₀ hr₀ t _ ↦ by
    have hdiff : |(γ (t + τ r₀)).2 - (γ (τ r₀)).2| ≤ 2 * M_b :=
      (abs_sub _ _).trans (by linarith [hn_amp (t + τ r₀), hn_amp (τ r₀)])
    have h1 := mul_le_mul (hτ_sp r₀ hr₀.le) hdiff (abs_nonneg _) hδ_sp_pos.le
    rw [← abs_mul] at h1
    have hδM : δ_sp * (2 * M_b) ≤ 1 / 2 := by
      dsimp [δ_sp]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    linarith [(abs_le.mp (h1.trans hδM)).1]
  let G₀ : ℝ → ℝ := fun r ↦ (γ (τ r)).1
  let F₀ : ℝ → ℝ := fun r ↦ (γ (τ r)).2
  have hphase := isInitialData_of_charTraj_phaseShift hd (F_b := 0) hGb_lt hτ_c2.contDiffOn
  have hinit : IsInitialData d F₀ G₀ := hphase.2.2.2 hn₀_lt
  have hsw : IsSimpleWaveInitData d F₀ G₀ := hphase.2.2.1
  obtain ⟨F, G, hpol, hcp, hsw_sol, h0, hn_pos, hchar, hsurj⟩ :=
    simpleWave_global_of_phaseShift hd (F_b := 0) hGb_lt hτ_c2.contDiffOn hn₀_lt hq_pos
  obtain ⟨hF_c2, hG_c2⟩ :=
    contDiffOn_two_of_phaseShift hd (F_b := 0) hGb_lt hτ_c2 hq_pos hchar hsurj
  have hep := isEulerPoissonSolOn_radialField (uniqueDiffOn_Ici 0) (convex_Ici 0) hpol hG_c2
  let n : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t x ↦ 1 - euclideanDiv (radialField (G t)) x
  let Φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t ↦ radialPotential (G t)
  have hG_slice : ∀ t ≥ 0, ContDiffOn ℝ 1 (G t) (Ici 0) := fun t ht ↦
    ((isPolarColdPlasmaSolOn_def d (Ici 0) F G).mp hpol).2.1.comp
      (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hr ↦ ⟨ht, hr⟩
  have hFG_small : ∀ t ≥ 0, ∀ r ≥ 0, |F t r| < ε ∧ |G t r| < ε := fun t ht r hr ↦ by
    obtain ⟨r₀, hr₀_nn, hr₀_eq⟩ := hsurj t ht r hr
    have hch := hchar t ht r₀ hr₀_nn
    rw [hr₀_eq] at hch
    rw [hch.1, hch.2]
    exact ⟨(hγ_small (t + τ r₀)).2.trans_lt (half_lt_self hε),
      (hγ_small (t + τ r₀)).1.trans_lt (half_lt_self hε)⟩
  have hcomp_bounds : ∀ {h : ℝ → ℝ}, ContDiff ℝ 2 h →
      (∀ u ∈ Icc (-1 : ℝ) 1, |deriv h u| ≤ M_γ ∧ |deriv (deriv h) u| ≤ M_γ) →
      ∀ r ≥ 0, |derivWithin (fun ρ ↦ h (τ ρ)) (Ici 0) r| < ε ∧
        |derivWithin (derivWithin (fun ρ ↦ h (τ ρ)) (Ici 0)) (Ici 0) r| < ε := by
    intro h hh_c2 hh_bd r hr
    have hh'_c1 : ContDiff ℝ 1 (deriv h) :=
      (contDiff_succ_iff_deriv.mp (hh_c2 : ContDiff ℝ ((1 : ℕ∞) + 1) h)).2.2
    have hφ'_c1 : ContDiff ℝ 1 (deriv φ) :=
      (contDiff_succ_iff_deriv.mp (hφ_c2 : ContDiff ℝ ((1 : ℕ∞) + 1) φ)).2.2
    have hht_d : ∀ ρ : ℝ, HasDerivAt (fun x ↦ h (τ x)) (deriv h (τ ρ) * (α * deriv φ (ρ - 1))) ρ :=
      fun ρ ↦ ((hh_c2.of_le one_le_two).differentiable one_ne_zero (τ ρ)).hasDerivAt.comp ρ
        (hτ_d ρ)
    have hd1_eq : ∀ ρ ≥ 0, derivWithin (fun x ↦ h (τ x)) (Ici 0) ρ =
        deriv h (τ ρ) * (α * deriv φ (ρ - 1)) := fun ρ hρ ↦
      (hht_d ρ).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 ρ hρ)
    have h1 : |derivWithin (fun ρ ↦ h (τ ρ)) (Ici 0) r| < ε := by
      rw [hd1_eq r hr, abs_mul, abs_mul, abs_of_pos hα_pos]
      have hle : |deriv h (τ r)| * (α * |deriv φ (r - 1)|) ≤ M_γ * (α * Cφ) :=
        mul_le_mul (hh_bd (τ r) (hτ_mem r)).1 (mul_le_mul_of_nonneg_left
          (hφ_bd (r - 1)).1 hα_pos.le) (by positivity) (zero_le_one.trans hM_γ1)
      have hmul : M_γ * (α * Cφ) ≤ M_γ * Cφ ^ 2 * α := by
        have h1 : Cφ ≤ Cφ ^ 2 := by nlinarith
        calc M_γ * (α * Cφ) = (M_γ * α) * Cφ := by ring
          _ ≤ (M_γ * α) * Cφ ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = M_γ * Cφ ^ 2 * α := by ring
      linarith
    have hdh_d : HasDerivAt (fun x ↦ deriv h (τ x))
        (deriv (deriv h) (τ r) * (α * deriv φ (r - 1))) r :=
      (hh'_c1.differentiable one_ne_zero (τ r)).hasDerivAt.comp r (hτ_d r)
    have hdφ_d : HasDerivAt (fun x ↦ α * deriv φ (x - 1))
        (α * deriv (deriv φ) (r - 1)) r := by
      simpa using (((hφ'_c1.differentiable one_ne_zero (r - 1)).hasDerivAt.comp r
        ((hasDerivAt_id' r).sub_const 1)).const_mul α)
    have hd2_eq : derivWithin (derivWithin (fun ρ ↦ h (τ ρ)) (Ici 0)) (Ici 0) r =
        deriv (deriv h) (τ r) * (α * deriv φ (r - 1)) * (α * deriv φ (r - 1)) +
        deriv h (τ r) * (α * deriv (deriv φ) (r - 1)) := by
      rw [derivWithin_congr (fun ρ hρ ↦ hd1_eq ρ hρ) (hd1_eq r hr)]
      exact (hdh_d.mul hdφ_d).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 r hr)
    have h2 : |derivWithin (derivWithin (fun ρ ↦ h (τ ρ)) (Ici 0)) (Ici 0) r| < ε := by
      rw [hd2_eq]
      have ha1 : |deriv (deriv h) (τ r) * (α * deriv φ (r - 1)) * (α * deriv φ (r - 1))| ≤
          M_γ * (α * Cφ) * (α * Cφ) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hα_pos]
        exact mul_le_mul (mul_le_mul (hh_bd (τ r) (hτ_mem r)).2
          (mul_le_mul_of_nonneg_left (hφ_bd (r - 1)).1 hα_pos.le) (by positivity)
          (zero_le_one.trans hM_γ1))
          (mul_le_mul_of_nonneg_left (hφ_bd (r - 1)).1 hα_pos.le) (by positivity) (by positivity)
      have ha2 : |deriv h (τ r) * (α * deriv (deriv φ) (r - 1))| ≤ M_γ * (α * Cφ) := by
        rw [abs_mul, abs_mul, abs_of_pos hα_pos]
        exact mul_le_mul (hh_bd (τ r) (hτ_mem r)).1
          (mul_le_mul_of_nonneg_left (hφ_bd (r - 1)).2 hα_pos.le) (by positivity)
          (zero_le_one.trans hM_γ1)
      have hsq : M_γ * (α * Cφ) * (α * Cφ) ≤ M_γ * Cφ ^ 2 * α := by
        have : α ^ 2 ≤ α := by nlinarith
        calc M_γ * (α * Cφ) * (α * Cφ) = (M_γ * Cφ ^ 2) * α ^ 2 := by ring
          _ ≤ (M_γ * Cφ ^ 2) * α := mul_le_mul_of_nonneg_left this (by positivity)
          _ = M_γ * Cφ ^ 2 * α := by ring
      have hlin : M_γ * (α * Cφ) ≤ M_γ * Cφ ^ 2 * α := by
        have h1 : Cφ ≤ Cφ ^ 2 := by nlinarith
        calc M_γ * (α * Cφ) = (M_γ * α) * Cφ := by ring
          _ ≤ (M_γ * α) * Cφ ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = M_γ * Cφ ^ 2 * α := by ring
      exact (abs_add_le _ _).trans_lt (by linarith)
    exact ⟨h1, h2⟩
  have hγ_alpha_ne : γ α ≠ γ 0 := fun h_eq ↦ by
    have hper_α : Function.Periodic γ α := fun t ↦ by
      dsimp [γ]
      have heq_t : charTraj d (γ α).1 (γ α).2 t = charTraj d (γ 0).1 (γ 0).2 t := by
        rw [h_eq]
      dsimp [γ] at heq_t
      rw [charTraj_zero] at heq_t
      have h1 := (charTraj_add hd (F₀ := 0) hGb_lt α t).symm
      rw [add_comm α t] at h1
      exact h1.symm.trans heq_t
    have hleast := (least_period_charTraj hd (F₀ := 0) hGb_lt hne_b hα_pos hper_α).1
    linarith
  let c₁ : ℝ := (1 / 2 : ℝ) * max |(γ α).2 - (γ 0).2| |(γ α).1 - (γ 0).1|
  have hc₁_pos : 0 < c₁ := by
    have hne_or : (γ α).2 ≠ (γ 0).2 ∨ (γ α).1 ≠ (γ 0).1 := by
      by_contra! h; exact hγ_alpha_ne (Prod.ext h.2 h.1)
    have hpos : 0 < max |(γ α).2 - (γ 0).2| |(γ α).1 - (γ 0).1| := by
      rcases hne_or with h | h
      · exact lt_max_of_lt_left (abs_pos.mpr (sub_ne_zero.mpr h))
      · exact lt_max_of_lt_right (abs_pos.mpr (sub_ne_zero.mpr h))
    positivity
  have hr_per_gen : ∀ (r₁ : ℝ) (k : ℕ),
      charRadiusCurve d (fun _ ↦ G₀) (fun _ ↦ F₀) r₁ ((k : ℝ) * T) = r₁ := fun r₁ k ↦ by
    rw [charRadiusCurve_def]
    have hsh (x : ℝ) : (charTraj d (G₀ r₁) (F₀ r₁) x).2 = (γ (x + τ r₁)).2 := by
      dsimp [G₀, F₀, γ]; rw [← charTraj_add hd hGb_lt (τ r₁) x, add_comm]
    simp_rw [hsh]
    have hper_snd : Function.Periodic (fun u ↦ (γ u).2) T := fun u ↦ congrArg Prod.snd (hper u)
    have hper_F : Function.Periodic (fun u ↦ (γ (u + τ r₁)).2) T := fun u ↦ by
      dsimp; rw [show u + T + τ r₁ = (u + τ r₁) + T by ring]; exact hper_snd _
    have hint_0T : (∫ x in (0 : ℝ)..T, (γ (x + τ r₁)).2) = 0 := by
      have hc := intervalIntegral.integral_comp_add_right (fun u ↦ (γ u).2) (τ r₁)
        (a := 0) (b := T)
      rw [zero_add, add_comm T (τ r₁), hper_snd.intervalIntegral_add_eq (τ r₁) 0, zero_add] at hc
      rw [hc]; exact integral_charTraj_snd_eq_zero hd hGb_lt
    have hper_int := hper_F.intervalIntegral_add_zsmul_eq (k : ℤ) 0
      (fun t₁ t₂ ↦ (hγ_c2.continuous.snd.comp
        (continuous_id.add continuous_const)).intervalIntegrable t₁ t₂)
    rw [zero_add, zero_add, hint_0T, smul_zero] at hper_int
    have hk_eq : ((k : ℤ) • T) = (k : ℝ) * T := by simp [zsmul_eq_mul]
    rw [← hk_eq, hper_int, Real.exp_zero, mul_one]
  have hret_pt : ∀ k : ℕ, ∀ r₁ ≥ 0,
      F ((k : ℝ) * T) r₁ = F₀ r₁ ∧ G ((k : ℝ) * T) r₁ = G₀ r₁ := fun k r₁ hr₁ ↦ by
    have hc := hchar ((k : ℝ) * T) (by positivity) r₁ hr₁
    rw [hr_per_gen r₁ k] at hc
    have hpk : charTraj d G_b 0 ((k : ℝ) * T + τ r₁) = charTraj d G_b 0 (τ r₁) := by
      rw [add_comm ((k : ℝ) * T) (τ r₁)]; exact (hper.nat_mul k) (τ r₁)
    rw [hpk] at hc; exact hc
  have hret_12 : ∀ k : ℕ, F ((k : ℝ) * T) 1 = (γ 0).2 ∧ G ((k : ℝ) * T) 1 = (γ 0).1 ∧
      F ((k : ℝ) * T) 2 = (γ α).2 ∧ G ((k : ℝ) * T) 2 = (γ α).1 := fun k ↦ by
    have h1 := hret_pt k 1 zero_le_one
    have h2 := hret_pt k 2 (by norm_num)
    dsimp [F₀, G₀] at h1 h2; rw [hτ_1] at h1; rw [hτ_2] at h2
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩
  have hnot_aff :
      ¬ IsAffineFieldOn d (Ici 0) (fun t ↦ radialField (F t)) (fun t ↦ radialField (G t)) := by
    intro haff
    have hconst := (isAffineFieldOn_radialField_iff (by omega : 1 ≤ d)
      (fun t ht ↦ (((isPolarColdPlasmaSolOn_def d (Ici 0) F G).mp hpol).1.comp
        (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hr ↦ ⟨ht, hr⟩).continuousOn)
      (fun t ht ↦ (hG_slice t ht).continuousOn)).mp haff
    have h1 := hconst 0 le_rfl 1 zero_le_one
    have h2 := hconst 0 le_rfl 2 (by norm_num)
    dsimp only [Function.comp_apply, Function.uncurry_apply_pair, id_eq] at h1 h2
    rw [(h0 1 zero_le_one).1, (h0 1 zero_le_one).2, (h0 0 le_rfl).1, (h0 0 le_rfl).2] at h1
    rw [(h0 2 (by norm_num)).1, (h0 2 (by norm_num)).2, (h0 0 le_rfl).1, (h0 0 le_rfl).2] at h2
    have heq12 : F₀ 2 = F₀ 1 ∧ G₀ 2 = G₀ 1 := ⟨h2.1.trans h1.1.symm, h2.2.trans h1.2.symm⟩
    dsimp [F₀, G₀] at heq12; rw [hτ_1, hτ_2] at heq12
    exact hγ_alpha_ne (Prod.ext heq12.2 heq12.1)
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have h2e₀_norm : ‖(2 : ℝ) • e₀‖ = 2 := by simp [e₀, norm_smul]
  have h2e₀_eq : (2 : ℕ) • e₀ = (2 : ℝ) • e₀ := by ext i; simp
  have hsep_mat : ∀ (k : ℕ) (M₁ M₂ : Matrix (Fin d) (Fin d) ℝ),
      ¬ (‖radialField (F ((k : ℝ) * T)) e₀ - WithLp.toLp 2 (M₁ *ᵥ e₀.ofLp)‖ < c₁ ∧
         ‖radialField (F ((k : ℝ) * T)) (2 • e₀) - WithLp.toLp 2 (M₁ *ᵥ (2 • e₀).ofLp)‖ < c₁ ∧
         ‖radialField (G ((k : ℝ) * T)) e₀ - WithLp.toLp 2 (M₂ *ᵥ e₀.ofLp)‖ < c₁ ∧
         ‖radialField (G ((k : ℝ) * T)) (2 • e₀) -
           WithLp.toLp 2 (M₂ *ᵥ (2 • e₀).ofLp)‖ < c₁) := by
    rintro k M₁ M₂ ⟨hlt1F, hlt2F, hlt1G, hlt2G⟩
    have hstep : ∀ (H : ℝ → ℝ) (M : Matrix (Fin d) (Fin d) ℝ),
        2 * |H 2 - H 1| ≤
          ‖radialField H (2 • e₀) - WithLp.toLp 2 (M *ᵥ (2 • e₀).ofLp)‖ +
          2 * ‖radialField H e₀ - WithLp.toLp 2 (M *ᵥ e₀.ofLp)‖ := fun H M ↦ by
      rw [h2e₀_eq]
      have hlin : WithLp.toLp 2 (M *ᵥ ((2 : ℝ) • e₀).ofLp) =
          (2 : ℝ) • WithLp.toLp 2 (M *ᵥ e₀.ofLp) := by
        ext i; simp [Matrix.mulVec_smul]
      have hrad : radialField H ((2 : ℝ) • e₀) - (2 : ℝ) • radialField H e₀ =
          (2 * (H 2 - H 1)) • e₀ := by
        rw [radialField_def, radialField_def, he₀_norm, h2e₀_norm, smul_smul, smul_smul, ← sub_smul]
        congr 1; ring
      have hdiff : (2 * (H 2 - H 1)) • e₀ =
          (radialField H ((2 : ℝ) • e₀) - WithLp.toLp 2 (M *ᵥ ((2 : ℝ) • e₀).ofLp)) -
          (2 : ℝ) • (radialField H e₀ - WithLp.toLp 2 (M *ᵥ e₀.ofLp)) := by
        rw [← hrad, hlin, smul_sub]; abel
      have hn : ‖(2 * (H 2 - H 1)) • e₀‖ = 2 * |H 2 - H 1| := by
        rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_two]
      rw [← hn, hdiff]
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_smul, Real.norm_of_nonneg zero_le_two]
    obtain ⟨hF1, hG1, hF2, hG2⟩ := hret_12 k
    have hF_bd := hstep (F ((k : ℝ) * T)) M₁
    have hG_bd := hstep (G ((k : ℝ) * T)) M₂
    rw [hF1, hF2] at hF_bd; rw [hG1, hG2] at hG_bd
    rcases le_total |(γ α).2 - (γ 0).2| |(γ α).1 - (γ 0).1| with h | h
    · have : c₁ = (1 / 2 : ℝ) * |(γ α).1 - (γ 0).1| := by dsimp [c₁]; rw [max_eq_right h]
      linarith
    · have : c₁ = (1 / 2 : ℝ) * |(γ α).2 - (γ 0).2| := by dsimp [c₁]; rw [max_eq_left h]
      linarith
  have h𝔙𝔈_k : ∀ 𝔙 𝔈 : ℝ → Matrix (Fin d) (Fin d) ℝ, ∀ k : ℕ,
      ∃ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2,
        c₁ ≤ max ‖radialField (F ((k : ℝ) * T)) x -
            WithLp.toLp 2 (𝔙 ((k : ℝ) * T) *ᵥ x.ofLp)‖
          ‖radialField (G ((k : ℝ) * T)) x -
            WithLp.toLp 2 (𝔈 ((k : ℝ) * T) *ᵥ x.ofLp)‖ := by
    intro 𝔙 𝔈 k
    have he₀_ball : e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2 := by
      simp [Metric.mem_closedBall, dist_zero_right, he₀_norm]
    have h2e₀_ball : 2 • e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2 := by
      rw [h2e₀_eq]; simp [Metric.mem_closedBall, dist_zero_right, h2e₀_norm]
    by_contra! hlt
    have hlt1 := max_lt_iff.mp (hlt e₀ he₀_ball)
    have hlt2 := max_lt_iff.mp (hlt (2 • e₀) h2e₀_ball)
    exact hsep_mat k (𝔙 ((k : ℝ) * T)) (𝔈 ((k : ℝ) * T)) ⟨hlt1.1, hlt2.1, hlt1.2, hlt2.2⟩
  have hsep_rad : ∀ (k : ℕ) (fVal gVal : ℝ),
      ¬ (|F ((k : ℝ) * T) 1 - fVal| < c₁ ∧ |F ((k : ℝ) * T) 2 - fVal| < c₁ ∧
         |G ((k : ℝ) * T) 1 - gVal| < c₁ ∧ |G ((k : ℝ) * T) 2 - gVal| < c₁) := by
    rintro k fVal gVal ⟨hF1_lt, hF2_lt, hG1_lt, hG2_lt⟩
    obtain ⟨hF1, hG1, hF2, hG2⟩ := hret_12 k
    have hF_tr : |(γ α).2 - (γ 0).2| ≤
        |F ((k : ℝ) * T) 2 - fVal| + |F ((k : ℝ) * T) 1 - fVal| := by
      rw [← hF2, ← hF1]
      calc |F ((k : ℝ) * T) 2 - F ((k : ℝ) * T) 1|
          = |(F ((k : ℝ) * T) 2 - fVal) - (F ((k : ℝ) * T) 1 - fVal)| := by ring_nf
        _ ≤ _ := abs_sub _ _
    have hG_tr : |(γ α).1 - (γ 0).1| ≤
        |G ((k : ℝ) * T) 2 - gVal| + |G ((k : ℝ) * T) 1 - gVal| := by
      rw [← hG2, ← hG1]
      calc |G ((k : ℝ) * T) 2 - G ((k : ℝ) * T) 1|
          = |(G ((k : ℝ) * T) 2 - gVal) - (G ((k : ℝ) * T) 1 - gVal)| := by ring_nf
        _ ≤ _ := abs_sub _ _
    rcases le_total |(γ α).2 - (γ 0).2| |(γ α).1 - (γ 0).1| with h | h
    · have : c₁ = (1 / 2 : ℝ) * |(γ α).1 - (γ 0).1| := by dsimp [c₁]; rw [max_eq_right h]
      linarith
    · have : c₁ = (1 / 2 : ℝ) * |(γ α).2 - (γ 0).2| := by dsimp [c₁]; rw [max_eq_left h]
      linarith
  have hfg_k : ∀ f g : ℝ → ℝ, ∀ k : ℕ, ∃ r ∈ Icc (0 : ℝ) 2,
      c₁ ≤ max |F ((k : ℝ) * T) r - f ((k : ℝ) * T)|
        |G ((k : ℝ) * T) r - g ((k : ℝ) * T)| := by
    intro f g k
    by_contra! hlt
    have hlt1 := max_lt_iff.mp (hlt 1 ⟨zero_le_one, by norm_num⟩)
    have hlt2 := max_lt_iff.mp (hlt 2 ⟨by norm_num, le_rfl⟩)
    exact hsep_rad k (f ((k : ℝ) * T)) (g ((k : ℝ) * T)) ⟨hlt1.1, hlt2.1, hlt1.2, hlt2.2⟩
  have hk_top : Tendsto (fun k : ℕ ↦ (k : ℝ) * T) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hT_pos
  have htend_fg : ∀ f g : ℝ → ℝ, ¬ (Tendsto (fun t ↦ F t 1 - f t) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ F t 2 - f t) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ G t 1 - g t) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ G t 2 - g t) atTop (𝓝 0)) := by
    rintro f g ⟨h1, h2, h3, h4⟩
    have hc_r : ‖(0 : ℝ)‖ < c₁ := by simpa using hc₁_pos
    have ha1 := ((h1.comp hk_top).norm.eventually (gt_mem_nhds hc_r))
    have ha2 := ((h2.comp hk_top).norm.eventually (gt_mem_nhds hc_r))
    have ha3 := ((h3.comp hk_top).norm.eventually (gt_mem_nhds hc_r))
    have ha4 := ((h4.comp hk_top).norm.eventually (gt_mem_nhds hc_r))
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ := (ha1.and (ha2.and (ha3.and ha4))).exists
    simp only [Function.comp_apply, Real.norm_eq_abs] at hk1 hk2 hk3 hk4
    exact hsep_rad k (f ((k : ℝ) * T)) (g ((k : ℝ) * T)) ⟨hk1, hk2, hk3, hk4⟩
  let r₀ : ℝ := 1 + x₀
  have hr₀_mem : r₀ ∈ Icc (0 : ℝ) 2 := ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
  have hr₀_pos : 0 < r₀ := by linarith [hx₀.1]
  have hτ'_r₀ : derivWithin τ (Ici 0) r₀ = α := by
    rw [hτ_deriv r₀ hr₀_mem.1]; dsimp [r₀]; rw [add_sub_cancel_left, hx₀_d, mul_one]
  have hne_r₀ : γ (τ r₀) ≠ (0, 0) := fun hγ0 ↦ by
    have hE := charEnergy_charTraj hd (F₀ := 0) hGb_lt (τ r₀)
    change charEnergy d (γ (τ r₀)).1 (γ (τ r₀)).2 = charEnergy d G_b 0 at hE
    rw [hγ0, charEnergy_zero] at hE
    have hE_pos : 0 < charEnergy d G_b 0 := charEnergy_pos_of_ne_zero (by omega) hGb_lt hne_b
    linarith
  have hvec_ne : charVecField d (γ (τ r₀)) ≠ (0, 0) := fun h0 ↦
    hne_r₀ ((charVecField_eq_zero_iff d (γ (τ r₀))).mp h0)
  let c₂ : ℝ :=
    max |α * (-(γ (τ r₀)).2 ^ 2 - (γ (τ r₀)).1)|
      |α * ((γ (τ r₀)).2 * (1 - (d : ℝ) * (γ (τ r₀)).1))|
  have hc₂_pos : 0 < c₂ := by
    rw [charVecField_def] at hvec_ne
    have hne_or : -(γ (τ r₀)).2 ^ 2 - (γ (τ r₀)).1 ≠ 0 ∨
        (γ (τ r₀)).2 - (d : ℝ) * (γ (τ r₀)).2 * (γ (τ r₀)).1 ≠ 0 := by
      by_contra! h; exact hvec_ne (Prod.ext h.2 h.1)
    rcases hne_or with h | h
    · exact lt_max_of_lt_left (abs_pos.mpr (mul_ne_zero hα_pos.ne' h))
    · exact lt_max_of_lt_right (abs_pos.mpr (mul_ne_zero hα_pos.ne'
        (by rw [show (γ (τ r₀)).2 * (1 - (d : ℝ) * (γ (τ r₀)).1) =
          (γ (τ r₀)).2 - (d : ℝ) * (γ (τ r₀)).2 * (γ (τ r₀)).1 by ring]; exact h)))
  have hderiv_kT : ∀ k : ℕ, derivWithin (F ((k : ℝ) * T)) (Ici 0) r₀ =
        α * (-(γ (τ r₀)).2 ^ 2 - (γ (τ r₀)).1) ∧
      derivWithin (G ((k : ℝ) * T)) (Ici 0) r₀ =
        α * ((γ (τ r₀)).2 * (1 - (d : ℝ) * (γ (τ r₀)).1)) := fun k ↦ by
    have hG₀_r₀ : G 0 r₀ < 1 / (d : ℝ) := by
      rw [(h0 r₀ hr₀_mem.1).2]; exact charTraj_fst_lt hd hGb_lt _
    have hjac := (polarSol_radon_jacobian_eq hd (I := Ici 0) le_rfl Subset.rfl (convex_Ici 0)
      (uniqueDiffOn_Ici 0) hpol hr₀_pos hG₀_r₀).2 ((k : ℝ) * T)
      (mul_nonneg (Nat.cast_nonneg k) hT_pos.le)
    have hr_eq : charRadiusCurve d G F r₀ ((k : ℝ) * T) = r₀ := by
      have h1 := hr_per_gen r₀ k
      rw [charRadiusCurve_def] at h1
      rw [charRadiusCurve_def, (h0 r₀ hr₀_mem.1).1, (h0 r₀ hr₀_mem.1).2]
      exact h1
    have hev : (fun ρ ↦ charTraj d (G 0 ρ) (F 0 ρ) ((k : ℝ) * T)) =ᶠ[𝓝 r₀]
        fun ρ ↦ charTraj d (G₀ ρ) (F₀ ρ) ((k : ℝ) * T) := by
      filter_upwards [Ioi_mem_nhds hr₀_pos] with x hx; rw [(h0 x hx.le).2, (h0 x hx.le).1]
    have hp1 : charVarP1 d (G 0) (F 0) r₀ ((k : ℝ) * T) =
        charVarP1 d G₀ F₀ r₀ ((k : ℝ) * T) := by
      rw [charVarP1_def, charVarP1_def]; congr 1; exact (hev.fun_comp Prod.snd).deriv_eq
    have hp2 : charVarP2 d (G 0) (F 0) r₀ ((k : ℝ) * T) =
        charVarP2 d G₀ F₀ r₀ ((k : ℝ) * T) := by
      rw [charVarP2_def, charVarP2_def]; congr 1; exact (hev.fun_comp Prod.fst).deriv_eq
    rw [hr_eq, charVarQ_congr hr₀_pos (fun x hx ↦ (h0 x hx).2) (fun x hx ↦ (h0 x hx).1) _,
      hp1, hp2] at hjac
    have hvar := charVar_of_charTraj_phaseShift hd (F_b := 0) hGb_lt
      (hτ_c2.contDiffOn.of_le one_le_two) hr₀_pos ((k : ℝ) * T)
    have hpk : charTraj d G_b 0 ((k : ℝ) * T + τ r₀) = charTraj d G_b 0 (τ r₀) := by
      rw [add_comm ((k : ℝ) * T) (τ r₀)]; exact (hper.nat_mul k) (τ r₀)
    have hq_eq : charVarQ d G₀ F₀ r₀ ((k : ℝ) * T) = 1 := by
      rw [hvar.1, hpk, sub_self, mul_zero, add_zero]
    have hp1_eq : charVarP1 d G₀ F₀ r₀ ((k : ℝ) * T) =
        r₀ * α * (-(γ (τ r₀)).2 ^ 2 - (γ (τ r₀)).1) := by
      rw [hvar.2.1, hpk, hτ'_r₀]
    have hp2_eq : charVarP2 d G₀ F₀ r₀ ((k : ℝ) * T) =
        r₀ * α * ((γ (τ r₀)).2 * (1 - (d : ℝ) * (γ (τ r₀)).1)) := by
      rw [hvar.2.2, hpk, hτ'_r₀]
    rw [hq_eq, one_mul, hp1_eq, hp2_eq] at hjac
    exact ⟨mul_left_cancel₀ hr₀_pos.ne' (by linarith [hjac.1]),
      mul_left_cancel₀ hr₀_pos.ne' (by linarith [hjac.2.1])⟩
  have hnondecay := prop2_s_nondecay_periodic hd (F_b := 0) hGb_lt hne_b
    (hτ_c2.contDiffOn.of_le one_le_two) hr₀_pos (by rw [hτ'_r₀]; exact hα_pos.ne') hpol h0
  refine ⟨F₀, G₀, F, G, n, Φ, T, c₁, c₂, hT_pos, hc₁_pos, hc₂_pos, hinit, hsw, fun r hr ↦ ?_,
    hF_c2, hG_c2, hpol, hcp, hsw_sol, hep, fun t ht x ↦ ?_, h0,
    fun t ht r hr ↦ ⟨(hFG_small t ht r hr).1, (hFG_small t ht r hr).2, hn_pos t ht r hr⟩,
    hnot_aff, h𝔙𝔈_k, hfg_k, htend_fg, ?_, r₀, hr₀_mem, fun k ↦ ?_, hnondecay.2.2⟩
  · have hG_b := hcomp_bounds hγ₁_c2 (fun u hu ↦ ⟨(hM_γ_bd u hu).1, (hM_γ_bd u hu).2.1⟩) r hr
    have hF_b := hcomp_bounds hγ₂_c2 (fun u hu ↦ ⟨(hM_γ_bd u hu).2.2.1, (hM_γ_bd u hu).2.2.2⟩) r hr
    exact ⟨(hγ_small (τ r)).2.trans_lt (half_lt_self hε),
      (hγ_small (τ r)).1.trans_lt (half_lt_self hε),
      hF_b.1, hG_b.1, hF_b.2, hG_b.2⟩
  · refine ⟨euclideanGrad_radialPotential (hG_slice t ht).continuousOn x, ?_⟩
    dsimp [n]
    rw [euclideanDiv_radialField (hG_slice t ht), ← radialDensityProfile_def]
    exact hn_pos t ht ‖x‖ (norm_nonneg x)
  · intro e₀'; rintro 𝔙 𝔈 ⟨h1, h2, h3, h4⟩
    have hc_v : ‖(0 : EuclideanSpace ℝ (Fin d))‖ < c₁ := by simpa using hc₁_pos
    have ha1 := ((h1.comp hk_top).norm.eventually (gt_mem_nhds hc_v))
    have ha2 := ((h2.comp hk_top).norm.eventually (gt_mem_nhds hc_v))
    have ha3 := ((h3.comp hk_top).norm.eventually (gt_mem_nhds hc_v))
    have ha4 := ((h4.comp hk_top).norm.eventually (gt_mem_nhds hc_v))
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ := (ha1.and (ha2.and (ha3.and ha4))).exists
    simp only [Function.comp_apply] at hk1 hk2 hk3 hk4
    exact hsep_mat k (𝔙 ((k : ℝ) * T)) (𝔈 ((k : ℝ) * T)) ⟨hk1, hk2, hk3, hk4⟩
  · rw [(hderiv_kT k).1, (hderiv_kT k).2]

/-- **Disproof of asymptotic affinity (`Theorem \ref{MT}` Part 2)**: for every
`d ≥ 2` (`d ≠ 4` included), there exist `C²` simple-wave initial data `(F₀, G₀)` generating a
global `C²` solution `(F, G, n, Φ)` of the polar, cold-plasma, simple-wave, and repulsive
Euler–Poisson systems with strictly positive density (`n > 0`) that is neither affine nor converges
on compact subsets (`[0, 2]` or `Metric.closedBall 0 2`) to any affine matrix field
`(𝔙(t) x, 𝔈(t) x)` or radially constant profile `(f(t), g(t))` as `t → ∞`. -/
theorem not_mainTheorem_asymptotic_affine {d : ℕ} (hd : 2 ≤ d) :
    ∃ F₀ G₀ : ℝ → ℝ, ∃ F G : ℝ → ℝ → ℝ, ∃ n Φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      ∃ T c₁ c₂ : ℝ, 0 < T ∧ 0 < c₁ ∧ 0 < c₂ ∧
        IsInitialData d F₀ G₀ ∧ IsSimpleWaveInitData d F₀ G₀ ∧
        ContDiffOn ℝ 2 (Function.uncurry F) (Ici 0 ×ˢ Ici 0) ∧
        ContDiffOn ℝ 2 (Function.uncurry G) (Ici 0 ×ˢ Ici 0) ∧
        IsPolarColdPlasmaSolOn d (Ici 0) F G ∧
        IsColdPlasmaSolOn d (Ici 0) (fun t ↦ radialField (F t)) (fun t ↦ radialField (G t)) ∧
        IsSimpleWaveSolOn d (Ici 0) (fun t ↦ radialField (F t)) (fun t ↦ radialField (G t)) ∧
        IsEulerPoissonSolOn d 1 1 (Ici 0) n Φ (fun t ↦ radialField (F t)) ∧
        (∀ t ≥ 0, ∀ x, euclideanGrad (Φ t) x = -radialField (G t) x ∧ 0 < n t x) ∧
        (∀ r ≥ 0, F 0 r = F₀ r ∧ G 0 r = G₀ r) ∧
        (∀ t ≥ 0, ∀ r ≥ 0, 0 < radialDensityProfile d (G t) r) ∧
        ¬ IsAffineFieldOn d (Ici 0) (fun t ↦ radialField (F t)) (fun t ↦ radialField (G t)) ∧
        (∀ 𝔙 𝔈 : ℝ → Matrix (Fin d) (Fin d) ℝ, ∀ k : ℕ,
          ∃ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2,
            c₁ ≤ max ‖radialField (F ((k : ℝ) * T)) x -
                WithLp.toLp 2 (𝔙 ((k : ℝ) * T) *ᵥ x.ofLp)‖
              ‖radialField (G ((k : ℝ) * T)) x -
                WithLp.toLp 2 (𝔈 ((k : ℝ) * T) *ᵥ x.ofLp)‖) ∧
        (∀ f g : ℝ → ℝ, ∀ k : ℕ, ∃ r ∈ Icc (0 : ℝ) 2,
          c₁ ≤ max |F ((k : ℝ) * T) r - f ((k : ℝ) * T)|
            |G ((k : ℝ) * T) r - g ((k : ℝ) * T)|) ∧
        (∀ f g : ℝ → ℝ, ¬ (Tendsto (fun t ↦ F t 1 - f t) atTop (𝓝 0) ∧
          Tendsto (fun t ↦ F t 2 - f t) atTop (𝓝 0) ∧
          Tendsto (fun t ↦ G t 1 - g t) atTop (𝓝 0) ∧
          Tendsto (fun t ↦ G t 2 - g t) atTop (𝓝 0))) ∧
        (let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1;
          ∀ 𝔙 𝔈 : ℝ → Matrix (Fin d) (Fin d) ℝ,
            ¬ (Tendsto (fun t ↦ radialField (F t) e₀ - WithLp.toLp 2 (𝔙 t *ᵥ e₀.ofLp))
                atTop (𝓝 0) ∧
              Tendsto (fun t ↦ radialField (F t) (2 • e₀) -
                WithLp.toLp 2 (𝔙 t *ᵥ (2 • e₀).ofLp)) atTop (𝓝 0) ∧
              Tendsto (fun t ↦ radialField (G t) e₀ - WithLp.toLp 2 (𝔈 t *ᵥ e₀.ofLp))
                atTop (𝓝 0) ∧
              Tendsto (fun t ↦ radialField (G t) (2 • e₀) -
                WithLp.toLp 2 (𝔈 t *ᵥ (2 • e₀).ofLp)) atTop (𝓝 0))) ∧
        ∃ r₀ ∈ Icc (0 : ℝ) 2,
          (∀ k : ℕ, c₂ ≤ max |derivWithin (F ((k : ℝ) * T)) (Ici 0) r₀|
            |derivWithin (G ((k : ℝ) * T)) (Ici 0) r₀|) ∧
          ¬ Tendsto (fun t ↦ derivWithin (G t) (Ici 0)
            (charRadiusCurve d (fun _ ↦ G₀) (fun _ ↦ F₀) r₀ t)) atTop (𝓝 0) := by
  obtain ⟨F₀, G₀, F, G, n, Φ, T, c₁, c₂, hT, hc₁, hc₂, hinit, hsw, -, hFc2, hGc2, hpol, hcp,
      hsw_sol, hep, hnΦ, h0, hamp, hnot_aff, h𝔙𝔈, hfg, htend_fg, htend_𝔙𝔈, r₀, hr₀, hder,
      hnondecay⟩ :=
    not_proposition1_asymptotic_affine hd zero_lt_one
  exact ⟨F₀, G₀, F, G, n, Φ, T, c₁, c₂, hT, hc₁, hc₂, hinit, hsw, hFc2, hGc2, hpol, hcp, hsw_sol,
    hep, hnΦ, h0, fun t ht r hr ↦ (hamp t ht r hr).2.2, hnot_aff, h𝔙𝔈, hfg, htend_fg, htend_𝔙𝔈,
    r₀, hr₀, hder, hnondecay⟩

end

end Papers.arxiv_2201_11099
