module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nataliya A. Balabanova, "A Hamiltonian approach for point vortices on non-orientable surfaces II:
the Klein bottle", arXiv:2202.06175v1, https://arxiv.org/abs/2202.06175.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2202_06175.TwoVortexRegionIIIIrrational
public import Papers.arxiv_2202_06175.TwoVortexRelEqDrifts

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Real-Analytic Identity Principle and A.E.-Nonzero Drift Integrals (Section 5)

Formalization of the Lebesgue almost-everywhere nonzero horizontal translational drift theorems in
Section 5 of `main.tex` (`arXiv:2202.06175v1`, Theorem 5.3,
lines 1028, 1031–1044):

- `twoVortex_regionI_ae_nonzero_xDrift`: unconditional a.e.-nonzero horizontal drift along Region I
  periodic orbits for all $\Gamma_1, \Gamma_2 \neq 0$ with $\Gamma_1 + \Gamma_2 \neq 0$, via
  the exact countable stationary locus `oneVortexVelX_eq_zero_iff`.
- `twoVortex_regionII_ae_nonzero_xDrift`: unconditional a.e.-nonzero horizontal drift along
  Region II periodic orbits for all $\Gamma_1, \Gamma_2 \neq 0$ with $\Gamma_2 - \Gamma_1 \neq 0$.
- `twoVortex_ae_nonzero_velX₁_half_pi` and
  `twoVortex_ae_nonzero_xDrift_regionIII_irrational_witness`:
  real-analytic nonvanishing of the Region III initial horizontal velocity over $C \in \mathbb{R}$
  (witnessed at $\pi/4$ via the Jacobi cotangent series) and a.e.-nonzero horizontal translational
  drift along global non-closed Region III trajectories on
  `TauCeti.KleinBottle × TauCeti.KleinBottle`.
- `twoVortex_ae_nonzero_xDrift_nRing_witness` and `twoVortex_ae_nonzero_xDrift_witness`:
  unconditional a.e.-nonzero horizontal drift for arbitrary $\Gamma \neq 0$ along the $2$-ring
  relative equilibrium family ($C$ between $0$ and $\Gamma\pi$) and across all $C \in \mathbb{R}$
  along the $\xi = 0$ relative equilibrium family.

## Main declarations

- `twoVortex_regionI_ae_nonzero_xDrift`, `twoVortex_regionII_ae_nonzero_xDrift`
- `twoVortex_ae_nonzero_velX₁_half_pi`,
  `twoVortex_ae_nonzero_xDrift_regionIII_irrational_witness`
- `twoVortex_ae_nonzero_xDrift_nRing_witness`, `twoVortex_ae_nonzero_xDrift_witness`

## Source correspondence

- `main.tex` (`arXiv:2202.06175v1`), Section 5, Theorem 5.3
  (lines 1028, 1031–1044).

## Source discrepancies

None beyond those documented in `TwoVortexClassification.lean` and `README.md`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Topology
open scoped ComplexConjugate Real UpperHalfPlane

namespace Papers.arxiv_2202_06175

private lemma ae_ne_zero_of_analyticOnNhd_Ioo {f : ℝ → ℝ} {a b : ℝ}
    (hf : AnalyticOnNhd ℝ f (Set.Ioo a b)) (hne : ∃ c ∈ Set.Ioo a b, f c ≠ 0) :
    ∀ᵐ c ∂(MeasureTheory.volume.restrict (Set.Ioo a b)), f c ≠ 0 := by
  obtain ⟨c₀, hc₀, hfc₀⟩ := hne
  let Z : Set ℝ := {x ∈ Set.Ioo a b | f x = 0}
  have hZ_count : Z.Countable := by
    have hisol : ∀ x ∈ Z, ∃ q₁ q₂ : ℚ, (q₁ : ℝ) < x ∧ x < (q₂ : ℝ) ∧
        ∀ y ∈ Set.Ioo (q₁ : ℝ) (q₂ : ℝ), y ∈ Set.Ioo a b ∧ (f y = 0 → y = x) := fun x hx ↦ by
      have hnot_freq : ¬ ∃ᶠ y in 𝓝[≠] x, f y = 0 := fun hfreq ↦ by
        have heq0 :=
          hf.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_Ioo hx.1 hfreq
        exact hfc₀ (heq0 hc₀)
      rw [Filter.not_frequently, eventually_nhdsWithin_iff] at hnot_freq
      rw [Metric.eventually_nhds_iff] at hnot_freq
      obtain ⟨δ, hδ_pos, hδ⟩ := hnot_freq
      let d : ℝ := min δ (min (x - a) (b - x))
      have hd_pos : 0 < d := lt_min hδ_pos (lt_min (sub_pos.mpr hx.1.1) (sub_pos.mpr hx.1.2))
      obtain ⟨q₁, _, hq₁_hi⟩ := exists_rat_btwn (sub_lt_self x hd_pos)
      obtain ⟨q₂, hq₂_lo, _⟩ := exists_rat_btwn (lt_add_of_pos_right x hd_pos)
      refine ⟨q₁, q₂, hq₁_hi, hq₂_lo, fun y hy ↦ ?_⟩
      have hy_Ioo : y ∈ Set.Ioo a b :=
        ⟨by linarith [hy.1, hx.1.1,
            show d ≤ x - a from (min_le_right _ _).trans (min_le_left _ _)],
          by linarith [hy.2, hx.1.2,
            show d ≤ b - x from (min_le_right _ _).trans (min_le_right _ _)]⟩
      refine ⟨hy_Ioo, fun hfy ↦ ?_⟩
      by_contra hyx
      have hdist : dist y x < δ := by
        rw [Real.dist_eq, abs_sub_lt_iff]
        have hd_le : d ≤ δ := min_le_left _ _
        exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
      exact hδ hdist hyx hfy
    choose q₁ q₂ hq₁ hq₂ huniq using fun x : Z ↦ hisol x.1 x.2
    have hinj : Function.Injective (fun x : Z ↦ (q₁ x, q₂ x)) := fun x y heq ↦ by
      have h1 : q₁ x = q₁ y := congrArg Prod.fst heq
      have h2 : q₂ x = q₂ y := congrArg Prod.snd heq
      have hy_mem : (y : ℝ) ∈ Set.Ioo (q₁ x : ℝ) (q₂ x : ℝ) := ⟨h1 ▸ hq₁ y, h2 ▸ hq₂ y⟩
      exact Subtype.ext ((huniq x (y : ℝ) hy_mem).2 y.2.2).symm
    exact hinj.countable
  have hmeas : MeasureTheory.volume.restrict (Set.Ioo a b) {c | ¬ f c ≠ 0} = 0 := by
    rw [MeasureTheory.Measure.restrict_apply₀' measurableSet_Ioo.nullMeasurableSet]
    have hsub : {c : ℝ | ¬ f c ≠ 0} ∩ Set.Ioo a b = Z := by
      ext c; simp [Z, and_comm]
    rw [hsub]
    exact hZ_count.measure_zero _
  exact MeasureTheory.ae_iff.mpr hmeas

private lemma ae_ne_zero_of_analyticOnNhd_univ {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f Set.univ) (hne : ∃ c : ℝ, f c ≠ 0) :
    ∀ᵐ c ∂MeasureTheory.volume, f c ≠ 0 := by
  obtain ⟨c₀, hfc₀⟩ := hne
  let Z : Set ℝ := {x : ℝ | f x = 0}
  have hZ_count : Z.Countable := by
    have hisol : ∀ x ∈ Z, ∃ q₁ q₂ : ℚ, (q₁ : ℝ) < x ∧ x < (q₂ : ℝ) ∧
        ∀ y ∈ Set.Ioo (q₁ : ℝ) (q₂ : ℝ), f y = 0 → y = x := fun x hx ↦ by
      have hnot_freq : ¬ ∃ᶠ y in 𝓝[≠] x, f y = 0 := fun hfreq ↦ by
        have heq0 := hf.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
          (Set.mem_univ x) hfreq
        exact hfc₀ (heq0 (Set.mem_univ c₀))
      rw [Filter.not_frequently, eventually_nhdsWithin_iff] at hnot_freq
      rw [Metric.eventually_nhds_iff] at hnot_freq
      obtain ⟨δ, hδ_pos, hδ⟩ := hnot_freq
      obtain ⟨q₁, _, hq₁_hi⟩ := exists_rat_btwn (sub_lt_self x hδ_pos)
      obtain ⟨q₂, hq₂_lo, _⟩ := exists_rat_btwn (lt_add_of_pos_right x hδ_pos)
      refine ⟨q₁, q₂, hq₁_hi, hq₂_lo, fun y hy hfy ↦ ?_⟩
      by_contra hyx
      have hdist : dist y x < δ := by
        rw [Real.dist_eq, abs_sub_lt_iff]
        exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
      exact hδ hdist hyx hfy
    choose q₁ q₂ hq₁ hq₂ huniq using fun x : Z ↦ hisol x.1 x.2
    have hinj : Function.Injective (fun x : Z ↦ (q₁ x, q₂ x)) := fun x y heq ↦ by
      have h1 : q₁ x = q₁ y := congrArg Prod.fst heq
      have h2 : q₂ x = q₂ y := congrArg Prod.snd heq
      have hy_mem : (y : ℝ) ∈ Set.Ioo (q₁ x : ℝ) (q₂ x : ℝ) := ⟨h1 ▸ hq₁ y, h2 ▸ hq₂ y⟩
      exact Subtype.ext (huniq x (y : ℝ) hy_mem y.2).symm
    exact hinj.countable
  exact MeasureTheory.ae_iff.mpr (by simpa [Z] using hZ_count.measure_zero MeasureTheory.volume)

private lemma oneVortexVelX_scale (Γ y : ℝ) :
    oneVortexVelX Γ y = Γ * oneVortexVelX 1 y := by
  rw [oneVortexVelX_def, oneVortexVelX_def]
  ring

private lemma twoVortexVelX₁_scale (Γ : ℝ) (z₁ z₂ : ℂ) :
    twoVortexVelX₁ Γ Γ z₁ z₂ = Γ * twoVortexVelX₁ 1 1 z₁ z₂ := by
  rw [twoVortexVelX₁_def, twoVortexVelX₁_def, oneVortexVelX_scale]
  ring

/-- Unconditional a.e.-nonzero horizontal drift along Region I periodic orbits (Theorem 5.3,
lines 1031–1041): for any $\Gamma_1, \Gamma_2 \neq 0$ with $\Gamma_1 + \Gamma_2 \neq 0$,
for Lebesgue-almost every momentum $C \in \mathbb{R}$, there exists a $T$-periodic Region I
`TwoVortexODESolution` with momentum $C$ whose net horizontal drift integrals are equal and
strictly nonzero. -/
theorem twoVortex_regionI_ae_nonzero_xDrift {Γ₁ Γ₂ : ℝ} (hΓ₁ : Γ₁ ≠ 0) (hΓ₂ : Γ₂ ≠ 0)
    (hsum : Γ₁ + Γ₂ ≠ 0) :
    ∀ᵐ C ∂MeasureTheory.volume,
      ∃ (S : TwoVortexODESolution Γ₁ Γ₂ (Set.Ici 0)) (T : ℝ),
        0 < T ∧
        (∀ t ∈ Set.Ici (0 : ℝ), S.xi (t + T) = S.xi t ∧ S.y₁ (t + T) = S.y₁ t ∧
          S.y₂ (t + T) = S.y₂ t) ∧
        (∀ t ∈ Set.Ici (0 : ℝ), Γ₁ * S.y₁ t + Γ₂ * S.y₂ t = C) ∧
        (∃ t_half ∈ Set.Ioo (0 : ℝ) T, S.xi t_half < 0 ∧ 0 < S.xi 0) ∧
        (∫ t in (0 : ℝ)..T, twoVortexVelX₁ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t)) =
          (∫ t in (0 : ℝ)..T, twoVortexVelX₂ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t)) ∧
        (∫ t in (0 : ℝ)..T, twoVortexVelX₁ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t)) ≠ 0 := by
  let Z : Set ℝ :=
    {C : ℝ | oneVortexVelX (Γ₁ + Γ₂) ((((0 : ℤ) : ℝ) * π * Γ₂ + C) / (Γ₁ + Γ₂)) = 0}
  have hZ_sub : Z ⊆ Set.range (fun k : ℤ ↦ (k : ℝ) * (π / 4) * (Γ₁ + Γ₂)) := by
    intro C hC
    rw [Set.mem_ofPred_eq, Int.cast_zero, zero_mul, zero_mul, zero_add,
      oneVortexVelX_eq_zero_iff hsum] at hC
    obtain ⟨k, hk⟩ := hC
    refine ⟨k, ?_⟩
    exact (div_eq_iff hsum).mp hk |>.symm
  have hZ_count : Z.Countable := (Set.countable_range _).mono hZ_sub
  have hae : ∀ᵐ C ∂MeasureTheory.volume,
      oneVortexVelX (Γ₁ + Γ₂) ((((0 : ℤ) : ℝ) * π * Γ₂ + C) / (Γ₁ + Γ₂)) ≠ 0 := by
    refine MeasureTheory.ae_iff.mpr ?_
    simpa [Z] using hZ_count.measure_zero MeasureTheory.volume
  filter_upwards [hae] with C hC_ne
  exact twoVortex_regionI_nonzero_xDrift hΓ₁ hΓ₂ hsum C 0 hC_ne

/-- Unconditional a.e.-nonzero horizontal drift along Region II periodic orbits (Theorem 5.3,
lines 1031–1041): for any $\Gamma_1, \Gamma_2 \neq 0$ with $\Gamma_2 - \Gamma_1 \neq 0$ and
either $\xi_0 = \pi$ or $\xi_0 = -\pi$, for Lebesgue-almost every momentum $C \in \mathbb{R}$,
there exists a $T$-periodic Region II `TwoVortexODESolution` with momentum $C$ whose net
horizontal drift integrals are equal and strictly nonzero. -/
theorem twoVortex_regionII_ae_nonzero_xDrift {Γ₁ Γ₂ : ℝ} (hΓ₁ : Γ₁ ≠ 0) (hΓ₂ : Γ₂ ≠ 0)
    (hdiff : Γ₂ - Γ₁ ≠ 0) {ξ₀ : ℝ} (hξ : ξ₀ = π ∨ ξ₀ = -π) :
    ∀ᵐ C ∂MeasureTheory.volume,
      ∃ (S : TwoVortexODESolution Γ₁ Γ₂ (Set.Ici 0)) (T : ℝ),
        0 < T ∧
        (∀ t ∈ Set.Ici (0 : ℝ), S.xi (t + T) = S.xi t ∧ S.y₁ (t + T) = S.y₁ t ∧
          S.y₂ (t + T) = S.y₂ t) ∧
        (∀ t ∈ Set.Ici (0 : ℝ), Γ₁ * S.y₁ t + Γ₂ * S.y₂ t = C) ∧
        (∃ t_half ∈ Set.Ioo (0 : ℝ) T, S.xi t_half < ξ₀ ∧ ξ₀ < S.xi 0) ∧
        (∫ t in (0 : ℝ)..T, twoVortexVelX₁ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t)) =
          (∫ t in (0 : ℝ)..T, twoVortexVelX₂ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t)) ∧
        (∫ t in (0 : ℝ)..T, twoVortexVelX₁ Γ₁ Γ₂ (S.z₁ t) (S.z₂ t)) ≠ 0 := by
  have hdiff' : Γ₁ - Γ₂ ≠ 0 := fun h ↦ hdiff (by linarith)
  let Z : Set ℝ :=
    {C : ℝ | oneVortexVelX (Γ₁ - Γ₂) ((((0 : ℤ) : ℝ) * π * Γ₂ - C) / (Γ₂ - Γ₁)) = 0}
  have hZ_sub : Z ⊆ Set.range (fun k : ℤ ↦ -(k : ℝ) * (π / 4) * (Γ₂ - Γ₁)) := by
    intro C hC
    rw [Set.mem_ofPred_eq, Int.cast_zero, zero_mul, zero_mul, zero_sub,
      oneVortexVelX_eq_zero_iff hdiff'] at hC
    obtain ⟨k, hk⟩ := hC
    refine ⟨k, ?_⟩
    have hnegC := (div_eq_iff hdiff).mp hk
    linarith
  have hZ_count : Z.Countable := (Set.countable_range _).mono hZ_sub
  have hae : ∀ᵐ C ∂MeasureTheory.volume,
      oneVortexVelX (Γ₁ - Γ₂) ((((0 : ℤ) : ℝ) * π * Γ₂ - C) / (Γ₂ - Γ₁)) ≠ 0 := by
    refine MeasureTheory.ae_iff.mpr ?_
    simpa [Z] using hZ_count.measure_zero MeasureTheory.volume
  filter_upwards [hae] with C hC_ne
  exact twoVortex_regionII_nonzero_xDrift hΓ₁ hΓ₂ hdiff C 0 hξ hC_ne

/-- Real-analyticity and Lebesgue almost-everywhere nonvanishing of the Region III initial
horizontal velocity $C \mapsto \dot{x}_1(\pi/2, i C / \Gamma_2)$ over $C \in \mathbb{R}$ for
arbitrary $\Gamma_1 \in \mathbb{R}$ and $\Gamma_2 \neq 0$. -/
theorem twoVortex_ae_nonzero_velX₁_half_pi {Γ₁ Γ₂ : ℝ} (hΓ₂ : Γ₂ ≠ 0) :
    ∀ᵐ C ∂MeasureTheory.volume,
      twoVortexVelX₁ Γ₁ Γ₂ (π / 2 : ℂ) (Complex.I * ((C / Γ₂ : ℝ) : ℂ)) ≠ 0 := by
  let f : ℝ → ℝ := fun C ↦ twoVortexVelX₁ Γ₁ Γ₂ (π / 2 : ℂ) (Complex.I * ((C / Γ₂ : ℝ) : ℂ))
  have hf_eq : f = fun C : ℝ ↦
      (Γ₂ / (2 * π)) *
        ((logDeriv tauHalf.thetaOne ((π / 4 : ℂ) - Complex.I * (((C / Γ₂) / 2 : ℝ) : ℂ))).im -
          (2 / π) * (C / Γ₂)) :=
    funext fun C ↦ twoVortexVelX₁_half_pi_imag Γ₁ Γ₂ (C / Γ₂)
  have hf_an : AnalyticOnNhd ℝ f Set.univ := by
    rw [hf_eq]
    intro C _
    let L : ℝ → ℂ := fun c ↦ (π / 4 : ℂ) - Complex.I * (((c / Γ₂) / 2 : ℝ) : ℂ)
    have hL : AnalyticAt ℝ L C :=
      analyticAt_const.sub (analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp
        (((analyticAt_id : AnalyticAt ℝ id C).div_const (c := Γ₂)).div_const (c := 2))))
    have htheta_ne : tauHalf.thetaOne (L C) ≠ 0 := by
      have hhalf : UpperHalfPlane.imagAxis (1 / 2) (by norm_num) = tauHalf := rfl
      rw [← hhalf, show L C = ((π / 4 : ℝ) : ℂ) + Complex.I * (((-((C / Γ₂) / 2) : ℝ) : ℂ)) by
        dsimp only [L]; push_cast; ring]
      exact UpperHalfPlane.thetaOne_imagAxis_ne_zero_of_mem_Ioo (by norm_num)
        (by positivity) (by linarith [Real.pi_pos])
    have hld : AnalyticAt ℝ (fun c ↦ logDeriv tauHalf.thetaOne (L c)) C := by
      have hfn : (fun c ↦ logDeriv tauHalf.thetaOne (L c)) =
          fun c ↦ deriv tauHalf.thetaOne (L c) / tauHalf.thetaOne (L c) :=
        funext fun c ↦ logDeriv_apply tauHalf.thetaOne (L c)
      rw [hfn]
      exact ((((UpperHalfPlane.differentiable_thetaOne tauHalf).analyticAt
          (L C)).deriv.restrictScalars).comp hL).div
        ((((UpperHalfPlane.differentiable_thetaOne tauHalf).analyticAt
          (L C)).restrictScalars).comp hL) htheta_ne
    have hlin : AnalyticAt ℝ (fun c : ℝ ↦ (2 / π) * (c / Γ₂)) C :=
      analyticAt_const.mul ((analyticAt_id : AnalyticAt ℝ id C).div_const (c := Γ₂))
    exact analyticAt_const.mul (((Complex.imCLM.analyticAt _).comp hld).sub hlin)
  have hf_ne : ∃ C₀ : ℝ, f C₀ ≠ 0 := by
    refine ⟨Γ₂ * (π / 4), ?_⟩
    dsimp only [f]
    rw [mul_div_cancel_left₀ _ hΓ₂]
    exact twoVortexVelX₁_half_pi_quarter_pi_ne_zero hΓ₂
  exact ae_ne_zero_of_analyticOnNhd_univ hf_an hf_ne

/-- Unconditional a.e.-nonzero horizontal translational drift along non-closed Region III
trajectories on `TauCeti.KleinBottle × TauCeti.KleinBottle` (Theorem 5.3, lines 1028, 1041):
for $\Gamma_1 = 1$, $\Gamma_2 = \sqrt{2}$, and Lebesgue-almost every momentum $C \in \mathbb{R}$,
the global non-closed Region III trajectory starting at $(\pi/2, 0, C/\sqrt{2})$ has momentum $C$,
stays in $[\delta_L, \pi - \delta_R] \subset (0, \pi)$, diverges monotonically in $y_1, y_2$,
alternates sign infinitely often in `kleinFundamentalY`, is non-periodic on
`TauCeti.KleinBottle × TauCeti.KleinBottle`, and exhibits nonzero horizontal displacement
$x_1(t) \neq x_1(0)$ and drift integral $\int_0^t \dot{x}_1\,\mathrm{d}s \neq 0$ for small
$t > 0$. -/
theorem twoVortex_ae_nonzero_xDrift_regionIII_irrational_witness :
    ∀ᵐ C ∂MeasureTheory.volume,
      ∃ (δ_L δ_R : ℝ) (S : TwoVortexODESolution 1 (Real.sqrt 2) (Set.Ici 0)),
        0 < δ_L ∧ δ_L < π / 2 ∧ π / 2 < π - δ_R ∧ 0 < δ_R ∧
        (∀ t ∈ Set.Ici (0 : ℝ), 1 * S.y₁ t + Real.sqrt 2 * S.y₂ t = C) ∧
        (∀ t ∈ Set.Ici (0 : ℝ), S.xi t ∈ Set.Icc δ_L (π - δ_R)) ∧
        StrictMonoOn S.y₁ (Set.Ici 0) ∧ StrictAntiOn S.y₂ (Set.Ici 0) ∧
        Filter.Tendsto (fun t ↦ |S.y₁ t|) Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun t ↦ |S.y₂ t|) Filter.atTop Filter.atTop ∧
        (∀ T₀ : ℝ, ∃ t_pos ≥ T₀, ∃ t_neg ≥ T₀,
          0 < kleinFundamentalY (S.y₁ t_pos) ∧ kleinFundamentalY (S.y₁ t_neg) < 0) ∧
        (¬ ∃ T > 0, ∀ t ∈ Set.Ici (0 : ℝ),
          kleinDoubleCover (coordToTorus (S.z₁ (t + T))) =
            kleinDoubleCover (coordToTorus (S.z₁ t)) ∧
          kleinDoubleCover (coordToTorus (S.z₂ (t + T))) =
            kleinDoubleCover (coordToTorus (S.z₂ t))) ∧
        ∃ T > 0, ∀ t ∈ Set.Ioc (0 : ℝ) T,
          S.x₁ t ≠ S.x₁ 0 ∧
          (∫ s in (0 : ℝ)..t, twoVortexVelX₁ 1 (Real.sqrt 2) (S.z₁ s) (S.z₂ s)) ≠ 0 := by
  let Γ₂ : ℝ := Real.sqrt 2
  have hΓ₂_pos : 0 < Γ₂ := by positivity
  filter_upwards [twoVortex_ae_nonzero_velX₁_half_pi (Γ₁ := 1) hΓ₂_pos.ne'] with C hC_ne
  obtain ⟨δ_L, δ_R, S, hL0, hL2, h2R, hR0, hxi0, hy1_0, hy2_0, hstrip, hy1, hy2, hy1_abs,
      hy2_abs, halt, hncl⟩ :=
    twoVortex_regionIII_global_irrational_family C
  have hmom : ∀ t ∈ Set.Ici (0 : ℝ), 1 * S.y₁ t + Γ₂ * S.y₂ t = C := fun t ht ↦ by
    have hconst := S.kleinMomentum_const (convex_Ici 0) ht le_rfl
    rw [hy1_0, hy2_0, mul_zero, zero_add, mul_div_cancel₀ _ hΓ₂_pos.ne'] at hconst
    exact hconst.symm
  have hv₀ : twoVortexVelX₁ 1 Γ₂ (S.z₁ 0) (S.z₂ 0) ≠ 0 := by
    have hx1 : S.x₁ 0 = π / 2 + S.x₂ 0 := by
      have hx := hxi0
      rw [S.xi_def] at hx
      linarith
    have hz1 : S.z₁ 0 = (π / 2 : ℂ) + ((S.x₂ 0 : ℝ) : ℂ) := by
      rw [S.z₁_def, hx1, hy1_0]
      push_cast
      ring
    have hz2 : S.z₂ 0 = Complex.I * ((C / Γ₂ : ℝ) : ℂ) + ((S.x₂ 0 : ℝ) : ℂ) := by
      rw [S.z₂_def, hy2_0]
      push_cast
      ring
    rw [hz1, hz2, twoVortexVelX₁_add_real]
    exact hC_ne
  exact ⟨δ_L, δ_R, S, hL0, hL2, h2R, hR0, hmom, hstrip, hy1, hy2, hy1_abs, hy2_abs, halt, hncl,
    twoVortex_nonzero_xDrift_of_velX₁_ne_zero S hv₀⟩

/-- Unconditional a.e.-nonzero horizontal drift witness on momentum $C$ between $0$ and
$\Gamma\pi$ for any $\Gamma \neq 0$, realized by the $N = 2$ ring relative equilibrium family
(`twoVortexODESolution_nRing_witness`, $y_0 = C / (2\Gamma) \in (0, \pi/2)$), proved via the $1 / y$
logarithmic-derivative pole of $\theta_1(iy)$ at $y \to 0^+$. -/
theorem twoVortex_ae_nonzero_xDrift_nRing_witness {Γ : ℝ} (hΓ : Γ ≠ 0) :
    ∀ᵐ C ∂(MeasureTheory.volume.restrict (Set.Ioo (min 0 (Γ * π)) (max 0 (Γ * π)))),
      ∃ (S : TwoVortexODESolution Γ Γ Set.univ) (v₀ : ℝ),
        v₀ ≠ 0 ∧ S.y₁ = (fun _ ↦ C / (2 * Γ)) ∧ S.y₂ = (fun _ ↦ C / (2 * Γ)) ∧
        (∀ t : ℝ, S.x₁ t = v₀ * t ∧ S.x₂ t = π + v₀ * t) ∧
        ∀ T > 0, (∫ t in (0 : ℝ)..T, twoVortexVelX₁ Γ Γ (S.z₁ t) (S.z₂ t)) ≠ 0 := by
  let v_fn : ℝ → ℝ := fun u ↦
    twoVortexVelX₁ 1 1 (Complex.I * ((u / 2 : ℝ) : ℂ))
      ((π : ℂ) + Complex.I * ((u / 2 : ℝ) : ℂ))
  have hne1 : tauHalf.thetaOne (-(π : ℂ) / 2) ≠ 0 := by
    intro h0
    rw [UpperHalfPlane.thetaOne_eq_zero_iff, PeriodPair.mem_lattice] at h0
    obtain ⟨m, n, hmn⟩ := h0
    simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one,
      coe_tauHalf] at hmn
    have hre := congrArg Complex.re hmn
    have h1 : ((-(π : ℂ) / 2) / (π : ℂ)).re = -1 / 2 := by
      rw [show (-(π : ℂ) / 2) / (π : ℂ) = (-1 / 2 : ℂ) by
        field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]]
      simp
    have h2 : ((m : ℂ) * (Complex.I * (1 / 2 : ℝ)) + (n : ℂ)).re = (n : ℝ) := by simp
    rw [h1, h2] at hre
    have hn2 : (2 * n : ℤ) = -1 := by exact_mod_cast (by linarith : 2 * (n : ℝ) = -1)
    omega
  have hne2_fn : ∀ u ∈ Set.Ioo (0 : ℝ) π,
      tauHalf.thetaTwo (-(π : ℂ) / 2 + Complex.I * ((u / 2 : ℝ) : ℂ)) ≠ 0 := fun u hu ↦ by
    rw [UpperHalfPlane.thetaTwo_def,
      show -(π : ℂ) / 2 + Complex.I * ((u / 2 : ℝ) : ℂ) + (π : ℂ) / 2 =
        Complex.I * ((u / 2 : ℝ) : ℂ) by ring]
    intro h0
    rw [UpperHalfPlane.thetaOne_eq_zero_iff, PeriodPair.mem_lattice] at h0
    obtain ⟨m, n, hmn⟩ := h0
    simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one,
      coe_tauHalf] at hmn
    have him := congrArg Complex.im hmn
    have h1 : (Complex.I * ((u / 2 : ℝ) : ℂ) / (π : ℂ)).im = u / (2 * π) := by
      have hdiv : Complex.I * ((u / 2 : ℝ) : ℂ) / (π : ℂ) =
          Complex.I * (((u / (2 * π) : ℝ) : ℂ)) := by
        push_cast; ring
      rw [hdiv, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have h2 : ((m : ℂ) * (Complex.I * (1 / 2 : ℝ)) + (n : ℂ)).im = (m : ℝ) * (1 / 2) := by simp
    rw [h1, h2] at him
    have h_eq : u = (m : ℝ) * π := by field_simp [Real.pi_ne_zero] at him ⊢; linarith
    have hm_gt : 0 < m := by
      exact_mod_cast (pos_of_mul_pos_left (by linarith [hu.1] : 0 < (m : ℝ) * π) Real.pi_pos.le)
    have hm_lt : m < 1 := by
      exact_mod_cast (lt_of_mul_lt_mul_right (by linarith [hu.2] : (m : ℝ) * π < 1 * π)
        Real.pi_pos.le)
    omega
  have hv_an : AnalyticOnNhd ℝ v_fn (Set.Ioo 0 π) := by
    intro u hu
    have hL₁ : AnalyticAt ℝ (fun c : ℝ ↦
        (Complex.I * ((c / 2 : ℝ) : ℂ) - ((π : ℂ) + Complex.I * ((c / 2 : ℝ) : ℂ))) / 2) u := by
      have hconst : (fun c : ℝ ↦
          (Complex.I * ((c / 2 : ℝ) : ℂ) - ((π : ℂ) + Complex.I * ((c / 2 : ℝ) : ℂ))) / 2) =
          fun _ ↦ -(π : ℂ) / 2 := funext fun c ↦ by ring
      rw [hconst]
      exact analyticAt_const
    have hL₂ : AnalyticAt ℝ (fun c : ℝ ↦
        (Complex.I * ((c / 2 : ℝ) : ℂ) -
          star ((π : ℂ) + Complex.I * ((c / 2 : ℝ) : ℂ))) / 2) u := by
      have harg : (fun c : ℝ ↦
          (Complex.I * ((c / 2 : ℝ) : ℂ) -
            star ((π : ℂ) + Complex.I * ((c / 2 : ℝ) : ℂ))) / 2) =
          fun c : ℝ ↦ -((π : ℂ) / 2) + Complex.I * ((c / 2 : ℝ) : ℂ) := by
        ext c
        simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
        ring
      rw [harg]
      exact analyticAt_const.add (analyticAt_const.mul
        ((Complex.ofRealCLM.analyticAt _).comp
          ((analyticAt_id : AnalyticAt ℝ id u).div_const (c := 2))))
    have han_ld : ∀ {f : ℂ → ℂ} {L : ℝ → ℂ}, Differentiable ℂ f → AnalyticAt ℝ L u →
        f (L u) ≠ 0 → AnalyticAt ℝ (fun c ↦ logDeriv f (L c)) u := fun {f L} hf hL hf0 ↦ by
      have hfn : (fun c ↦ logDeriv f (L c)) = fun c ↦ deriv f (L c) / f (L c) :=
        funext fun c ↦ logDeriv_apply f (L c)
      rw [hfn]
      exact (((hf.analyticAt (L u)).deriv.restrictScalars).comp hL).div
        (((hf.analyticAt (L u)).restrictScalars).comp hL) hf0
    have han_1v : AnalyticAt ℝ (fun c ↦ oneVortexVelX 1 (c / 2)) u := by
      have hfn : (fun c : ℝ ↦ oneVortexVelX 1 (c / 2)) =
          fun c ↦ (1 / (2 * π)) * (logDeriv tauTwo.thetaFour (2 * ((c / 2 : ℝ) : ℂ))).re :=
        funext fun c ↦ oneVortexVelX_eq_thetaFour 1 (c / 2)
      rw [hfn]
      refine analyticAt_const.mul ((Complex.reCLM.analyticAt _).comp
        (han_ld (UpperHalfPlane.differentiable_thetaFour tauTwo)
          (analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp
            ((analyticAt_id : AnalyticAt ℝ id u).div_const (c := 2)))) ?_))
      rw [show (2 : ℂ) * ((u / 2 : ℝ) : ℂ) = (u : ℂ) by push_cast; ring]
      intro h0
      exact (UpperHalfPlane.thetaFour_real_pos (t := 2) (by norm_num) u).1.ne' (by
        rw [show UpperHalfPlane.imagAxis 2 (by norm_num) = tauTwo from rfl, h0]; simp)
    have hfun_v : v_fn = fun c : ℝ ↦
        (1 / (4 * π)) * 1 *
          ((logDeriv tauHalf.thetaOne
              ((Complex.I * ((c / 2 : ℝ) : ℂ) -
                ((π : ℂ) + Complex.I * ((c / 2 : ℝ) : ℂ))) / 2)).im -
            (logDeriv tauHalf.thetaTwo
              ((Complex.I * ((c / 2 : ℝ) : ℂ) -
                star ((π : ℂ) + Complex.I * ((c / 2 : ℝ) : ℂ))) / 2)).im) -
          (1 / π ^ 2) * 1 * (c / 2) + oneVortexVelX 1 (c / 2) := by
      ext c; simp [v_fn, twoVortexVelX₁_def]
    rw [hfun_v]
    refine (((analyticAt_const.mul
      (((Complex.imCLM.analyticAt _).comp
          (han_ld (UpperHalfPlane.differentiable_thetaOne tauHalf) hL₁
            (by simpa only [show (Complex.I * ((u / 2 : ℝ) : ℂ) -
              ((π : ℂ) + Complex.I * ((u / 2 : ℝ) : ℂ))) / 2 = -(π : ℂ) / 2 by ring] using
              hne1))).sub
        ((Complex.imCLM.analyticAt _).comp
          (han_ld (UpperHalfPlane.differentiable_thetaTwo tauHalf) hL₂ ?_)))).sub
      (analyticAt_const.mul ((analyticAt_id : AnalyticAt ℝ id u).div_const (c := 2)))).add
      han_1v)
    simpa only [show (Complex.I * ((u / 2 : ℝ) : ℂ) -
        star ((π : ℂ) + Complex.I * ((u / 2 : ℝ) : ℂ))) / 2 =
      -(π : ℂ) / 2 + Complex.I * ((u / 2 : ℝ) : ℂ) by
      simp; ring] using hne2_fn u hu
  have hv_ne : ∃ u₀ ∈ Set.Ioo (0 : ℝ) π, v_fn u₀ ≠ 0 := by
    let g : ℂ → ℂ := dslope tauHalf.thetaOne 0
    have hg_an : ∀ z : ℂ, AnalyticAt ℂ g z := fun z ↦
      ((UpperHalfPlane.differentiable_thetaOne tauHalf).analyticAt z).dslope 0
    have hg_diff : Differentiable ℂ g := fun z ↦ (hg_an z).differentiableAt
    have hg_0 : g 0 ≠ 0 := by
      simpa [g] using UpperHalfPlane.deriv_thetaOne_zero_ne_zero tauHalf
    have hmul : ∀ w : ℂ, tauHalf.thetaOne w = w * g w := fun w ↦ by
      have hsm := sub_smul_dslope_of_zero (UpperHalfPlane.thetaOne_zero tauHalf) w
      simpa [sub_zero, smul_eq_mul, g] using hsm.symm
    have hld_eq : ∀ {w : ℂ}, w ≠ 0 → g w ≠ 0 →
        logDeriv tauHalf.thetaOne w = 1 / w + deriv g w / g w := fun {w} hw hgw ↦ by
      have hd : HasDerivAt tauHalf.thetaOne (1 * g w + w * deriv g w) w := by
        have hp := (hasDerivAt_id w).mul (hg_diff w).hasDerivAt
        exact hp.congr_of_eventuallyEq (Eventually.of_forall hmul)
      rw [logDeriv_apply, hd.deriv, hmul w]
      field_simp [hw, hgw]
    have hlim_neg_im : Filter.Tendsto
        (fun y : ℝ ↦ -(logDeriv tauHalf.thetaOne (Complex.I * (y : ℂ))).im)
        (𝓝[>] 0) Filter.atTop := by
      have hcont_g : ContinuousAt (fun y : ℝ ↦ (deriv g (Complex.I * (y : ℂ)) /
          g (Complex.I * (y : ℂ))).im) 0 := by
        have hderiv_c : Continuous (deriv g) :=
          continuous_iff_continuousAt.mpr fun z ↦ (hg_an z).deriv.continuousAt
        have hc_div : ContinuousAt (fun z : ℂ ↦ deriv g z / g z) 0 :=
          hderiv_c.continuousAt.div hg_diff.continuous.continuousAt hg_0
        have hc_iy : ContinuousAt (fun y : ℝ ↦ Complex.I * (y : ℂ)) 0 :=
          (continuous_const.mul Complex.continuous_ofReal).continuousAt
        exact Complex.continuous_im.continuousAt.comp (hc_div.comp_of_eq hc_iy (by simp))
      have hinv : Filter.Tendsto (fun y : ℝ ↦ y⁻¹) (𝓝[>] 0) Filter.atTop :=
        tendsto_inv_nhdsGT_zero
      have hsub : Filter.Tendsto (fun y : ℝ ↦ y⁻¹ -
          (deriv g (Complex.I * (y : ℂ)) / g (Complex.I * (y : ℂ))).im)
          (𝓝[>] 0) Filter.atTop :=
        (hinv.atTop_add (hcont_g.neg.tendsto.mono_left nhdsWithin_le_nhds)).congr
          fun y ↦ by simp [sub_eq_add_neg]
      refine hsub.congr' ?_
      have hev_ne : ∀ᶠ y : ℝ in 𝓝[>] 0, g (Complex.I * (y : ℂ)) ≠ 0 := by
        have hc_iy : ContinuousAt (fun y : ℝ ↦ Complex.I * (y : ℂ)) 0 :=
          (continuous_const.mul Complex.continuous_ofReal).continuousAt
        have hc0 : ContinuousAt (fun y : ℝ ↦ g (Complex.I * (y : ℂ))) 0 :=
          (hg_diff.continuous.continuousAt (x := (0 : ℂ))).comp_of_eq hc_iy (by simp)
        exact (hc0.eventually_ne (by simpa using hg_0)).filter_mono nhdsWithin_le_nhds
      filter_upwards [hev_ne, self_mem_nhdsWithin] with y hy_ne hy_pos
      have hy_pos' : 0 < y := hy_pos
      have hw_ne : Complex.I * (y : ℂ) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hy_pos'.ne')
      rw [hld_eq hw_ne hy_ne, Complex.add_im]
      have h1im : (1 / (Complex.I * (y : ℂ))).im = -(y⁻¹) := by
        rw [show 1 / (Complex.I * (y : ℂ)) = Complex.I * ((-(y⁻¹) : ℝ) : ℂ) by
          push_cast; field_simp [Complex.ofReal_ne_zero.mpr hy_pos'.ne']; rw [Complex.I_sq]; ring]
        simp
      rw [h1im]
      ring
    have hv_lim : Filter.Tendsto (fun y : ℝ ↦ v_fn (2 * y)) (𝓝[>] 0) Filter.atTop := by
      have hfn : ∀ y : ℝ, v_fn (2 * y) =
          (1 / (4 * π)) * (logDeriv tauHalf.thetaOne (-(π : ℂ) / 2)).im -
            (1 / π ^ 2) * y + oneVortexVelX 1 y +
            (1 / (4 * π)) * (-(logDeriv tauHalf.thetaOne (Complex.I * (y : ℂ))).im) := fun y ↦ by
        have hshift : logDeriv tauHalf.thetaTwo (-(π : ℂ) / 2 + Complex.I * (y : ℂ)) =
            logDeriv tauHalf.thetaOne (Complex.I * (y : ℂ)) := by
          have hfun : (tauHalf.thetaOne ∘ fun z : ℂ ↦ z + (π : ℂ) / 2) = tauHalf.thetaTwo :=
            funext fun z ↦ (UpperHalfPlane.thetaTwo_def tauHalf z).symm
          have hcomp := (UpperHalfPlane.differentiable_thetaOne tauHalf
            (-(π : ℂ) / 2 + Complex.I * (y : ℂ) + (π : ℂ) / 2)).hasDerivAt.scomp
            (-(π : ℂ) / 2 + Complex.I * (y : ℂ))
            ((hasDerivAt_id' _).add_const ((π : ℂ) / 2))
          rw [show -(π : ℂ) / 2 + Complex.I * (y : ℂ) + (π : ℂ) / 2 =
            Complex.I * (y : ℂ) by ring] at hcomp
          rw [hfun, one_smul] at hcomp
          have hd := hcomp.unique (UpperHalfPlane.differentiable_thetaTwo tauHalf _).hasDerivAt
          rw [logDeriv_apply, logDeriv_apply, hd, UpperHalfPlane.thetaTwo_def,
            show -(π : ℂ) / 2 + Complex.I * (y : ℂ) + (π : ℂ) / 2 =
              Complex.I * (y : ℂ) by ring]
        have ha1 : (Complex.I * (((2 * y / 2 : ℝ) : ℂ)) -
            ((π : ℂ) + Complex.I * ((2 * y / 2 : ℝ) : ℂ))) / 2 = -(π : ℂ) / 2 := by
          push_cast; ring
        have ha2 : (Complex.I * (((2 * y / 2 : ℝ) : ℂ)) -
            star ((π : ℂ) + Complex.I * ((2 * y / 2 : ℝ) : ℂ))) / 2 =
            -(π : ℂ) / 2 + Complex.I * (y : ℂ) := by
          simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
          push_cast; ring
        have him2 : ((π : ℂ) + Complex.I * ((2 * y / 2 : ℝ) : ℂ)).im = y := by simp
        have him1 : (Complex.I * ((2 * y / 2 : ℝ) : ℂ)).im = y := by simp
        dsimp only [v_fn]
        rw [twoVortexVelX₁_def, ha1, ha2, hshift, him2, him1]
        ring
      have hcont_rem : ContinuousAt (fun y : ℝ ↦
          (1 / (4 * π)) * (logDeriv tauHalf.thetaOne (-(π : ℂ) / 2)).im -
            (1 / π ^ 2) * y + oneVortexVelX 1 y) 0 :=
        ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).add
          (continuous_oneVortexVelX' 1).continuousAt)
      have hscaled : Filter.Tendsto
          (fun y : ℝ ↦ (1 / (4 * π)) * (-(logDeriv tauHalf.thetaOne (Complex.I * (y : ℂ))).im))
          (𝓝[>] 0) Filter.atTop :=
        hlim_neg_im.const_mul_atTop (by positivity)
      have hsum : Filter.Tendsto (fun y : ℝ ↦
          ((1 / (4 * π)) * (logDeriv tauHalf.thetaOne (-(π : ℂ) / 2)).im -
            (1 / π ^ 2) * y + oneVortexVelX 1 y) +
          (1 / (4 * π)) * (-(logDeriv tauHalf.thetaOne (Complex.I * (y : ℂ))).im))
          (𝓝[>] 0) Filter.atTop :=
        (hcont_rem.tendsto.mono_left nhdsWithin_le_nhds).add_atTop hscaled
      refine hsum.congr fun y ↦ ?_
      rw [hfn y]
    have hev_pos : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < v_fn (2 * y) := hv_lim.eventually (eventually_gt_atTop 0)
    obtain ⟨y₀, hv_pos, hy₀_pos, hy₀_lt⟩ :=
      (hev_pos.and (Ioo_mem_nhdsGT (half_pos Real.pi_pos))).exists
    exact ⟨2 * y₀, ⟨by linarith, by linarith⟩, hv_pos.ne'⟩
  have hdiv_mem : ∀ {C : ℝ}, C ∈ Set.Ioo (min 0 (Γ * π)) (max 0 (Γ * π)) →
      C / Γ ∈ Set.Ioo (0 : ℝ) π := fun {C} hC ↦ by
    rcases lt_or_gt_of_ne hΓ with hΓ_neg | hΓ_pos
    · rw [min_eq_right (mul_nonpos_of_nonpos_of_nonneg hΓ_neg.le Real.pi_pos.le),
        max_eq_left (mul_nonpos_of_nonpos_of_nonneg hΓ_neg.le Real.pi_pos.le)] at hC
      exact ⟨div_pos_of_neg_of_neg hC.2 hΓ_neg,
        (div_lt_iff_of_neg hΓ_neg).mpr (by linarith [hC.1])⟩
    · rw [min_eq_left (mul_nonneg hΓ_pos.le Real.pi_pos.le),
        max_eq_right (mul_nonneg hΓ_pos.le Real.pi_pos.le)] at hC
      exact ⟨div_pos hC.1 hΓ_pos, (div_lt_iff₀ hΓ_pos).mpr (by linarith [hC.2])⟩
  have hmul_mem : ∀ {u : ℝ}, u ∈ Set.Ioo (0 : ℝ) π →
      Γ * u ∈ Set.Ioo (min 0 (Γ * π)) (max 0 (Γ * π)) := fun {u} hu ↦ by
    rcases lt_or_gt_of_ne hΓ with hΓ_neg | hΓ_pos
    · rw [min_eq_right (mul_nonpos_of_nonpos_of_nonneg hΓ_neg.le Real.pi_pos.le),
        max_eq_left (mul_nonpos_of_nonpos_of_nonneg hΓ_neg.le Real.pi_pos.le)]
      exact ⟨mul_lt_mul_of_neg_left hu.2 hΓ_neg, mul_neg_of_neg_of_pos hΓ_neg hu.1⟩
    · rw [min_eq_left (mul_nonneg hΓ_pos.le Real.pi_pos.le),
        max_eq_right (mul_nonneg hΓ_pos.le Real.pi_pos.le)]
      exact ⟨mul_pos hΓ_pos hu.1, mul_lt_mul_of_pos_left hu.2 hΓ_pos⟩
  let w_fn : ℝ → ℝ := fun C ↦ Γ * v_fn (C / Γ)
  have hw_an : AnalyticOnNhd ℝ w_fn (Set.Ioo (min 0 (Γ * π)) (max 0 (Γ * π))) := fun C hC ↦ by
    let g : ℝ → ℝ := fun c ↦ c / Γ
    have hg : AnalyticAt ℝ g C := (analyticAt_id : AnalyticAt ℝ id C).div_const (c := Γ)
    exact analyticAt_const.mul ((hv_an (g C) (hdiv_mem hC)).comp hg)
  have hw_ne : ∃ C₀ ∈ Set.Ioo (min 0 (Γ * π)) (max 0 (Γ * π)), w_fn C₀ ≠ 0 := by
    obtain ⟨u₀, hu₀, hvu₀⟩ := hv_ne
    refine ⟨Γ * u₀, hmul_mem hu₀, ?_⟩
    dsimp only [w_fn]
    rw [mul_div_cancel_left₀ _ hΓ]
    exact mul_ne_zero hΓ hvu₀
  have hae := ae_ne_zero_of_analyticOnNhd_Ioo hw_an hw_ne
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with C hC_ne hC_mem
  have hmem := hdiv_mem hC_mem
  have hy_pos : 0 < C / (2 * Γ) := by
    rw [show C / (2 * Γ) = (C / Γ) / 2 by ring]; exact half_pos hmem.1
  have hy_lt : C / (2 * Γ) < π / 2 := by
    rw [show C / (2 * Γ) = (C / Γ) / 2 by ring]
    exact div_lt_div_of_pos_right hmem.2 two_pos
  obtain ⟨S, v₀, hSy1, hSy2, hSx⟩ :=
    twoVortexODESolution_nRing_witness hy_pos hy_lt 0 hΓ
  have hv0_eq : v₀ = w_fn C := by
    have h1 : S.z₁ 0 = Complex.I * (((C / Γ) / 2 : ℝ) : ℂ) := by
      rw [S.z₁_def, (hSx 0).1, hSy1]
      push_cast; ring
    have h2 : S.z₂ 0 = (π : ℂ) + Complex.I * (((C / Γ) / 2 : ℝ) : ℂ) := by
      rw [S.z₂_def, (hSx 0).2, hSy2]
      push_cast; ring
    have hd := S.hasDerivAt_x₁ 0 (Set.mem_univ 0)
    have hx_fn : S.x₁ = fun t ↦ v₀ * t := funext fun t ↦ by simpa using (hSx t).1
    have hd' : HasDerivAt S.x₁ v₀ 0 := by
      rw [hx_fn]; simpa using (hasDerivAt_id' (0 : ℝ)).const_mul v₀
    have heq := hd'.unique hd
    rw [← S.z₁_def, ← S.z₂_def, h1, h2, twoVortexVelX₁_scale] at heq
    simpa [w_fn, v_fn] using heq
  refine ⟨S, v₀, hv0_eq ▸ hC_ne, hSy1, hSy2, fun t ↦ ?_, fun T hT ↦ ?_⟩
  · simpa using hSx t
  · have hcongr : Set.EqOn (fun t ↦ twoVortexVelX₁ Γ Γ (S.z₁ t) (S.z₂ t)) (fun _ ↦ v₀)
        (Set.uIcc 0 T) := fun t _ ↦ by
      have hz1 : S.z₁ t = Complex.I * ((C / (2 * Γ) : ℝ) : ℂ) + ((v₀ * t : ℝ) : ℂ) := by
        rw [S.z₁_def, (hSx t).1, hSy1]; push_cast; ring
      have hz2 : S.z₂ t = ((π : ℂ) + Complex.I * ((C / (2 * Γ) : ℝ) : ℂ)) +
          ((v₀ * t : ℝ) : ℂ) := by
        rw [S.z₂_def, (hSx t).2, hSy2]; push_cast; ring
      dsimp only
      rw [hz1, hz2, twoVortexVelX₁_add_real, twoVortexVelX₁_scale]
      rw [show C / (2 * Γ) = (C / Γ) / 2 by ring]
      exact hv0_eq.symm
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero]
    exact mul_ne_zero hT.ne' (hv0_eq ▸ hC_ne)

/-- Unconditional a.e.-nonzero horizontal drift witness on all of $C \in \mathbb{R}$ for any
$\Gamma \neq 0$, realized by the $\xi = 0$ relative equilibrium family
(`twoVortex_relEq_xi_zero_exists`). -/
theorem twoVortex_ae_nonzero_xDrift_witness {Γ : ℝ} (hΓ : Γ ≠ 0) :
    ∀ᵐ C ∂MeasureTheory.volume,
      ∃ (S : TwoVortexODESolution Γ Γ Set.univ) (v₀ : ℝ),
        v₀ ≠ 0 ∧ (∀ t : ℝ, S.xi t = 0 ∧ S.y₁ t = (C / Γ - π / 2) / 2 ∧
          S.y₂ t = (C / Γ + π / 2) / 2 ∧ S.x₁ t = v₀ * t ∧ S.x₂ t = v₀ * t) ∧
        ∀ T > 0, (∫ t in (0 : ℝ)..T, twoVortexVelX₁ Γ Γ (S.z₁ t) (S.z₂ t)) ≠ 0 := by
  let v_rel : ℝ → ℝ := fun u ↦
    oneVortexVelX 1 ((u - π / 2) / 2) + oneVortexVelX 1 ((u - π / 2) / 2 + π / 4)
  have hv_an : AnalyticOnNhd ℝ v_rel Set.univ := by
    have h1v : ∀ y : ℝ, AnalyticAt ℝ (oneVortexVelX 1) y := fun y ↦ by
      have hfn : oneVortexVelX 1 =
          fun s : ℝ ↦ (1 / (2 * π)) * (logDeriv tauTwo.thetaFour (2 * (s : ℂ))).re :=
        funext (oneVortexVelX_eq_thetaFour 1)
      rw [hfn]
      have hL : AnalyticAt ℝ (fun s : ℝ ↦ (2 : ℂ) * Complex.ofRealCLM s) y :=
        analyticAt_const.mul (Complex.ofRealCLM.analyticAt y)
      have hne : tauTwo.thetaFour (2 * (y : ℂ)) ≠ 0 := by
        rw [show (2 : ℂ) * (y : ℂ) = ((2 * y : ℝ) : ℂ) by push_cast; ring]
        intro h0
        exact (UpperHalfPlane.thetaFour_real_pos (t := 2) (by norm_num) (2 * y)).1.ne' (by
          rw [show UpperHalfPlane.imagAxis 2 (by norm_num) = tauTwo from rfl, h0]; simp)
      have hld : AnalyticAt ℝ (fun s : ℝ ↦ logDeriv tauTwo.thetaFour (2 * (s : ℂ))) y := by
        have hfn' : (fun s : ℝ ↦ logDeriv tauTwo.thetaFour (2 * (s : ℂ))) =
            fun s : ℝ ↦ deriv tauTwo.thetaFour (2 * (s : ℂ)) /
              tauTwo.thetaFour (2 * (s : ℂ)) :=
          funext fun s ↦ logDeriv_apply _ _
        rw [hfn']
        exact (((UpperHalfPlane.differentiable_thetaFour tauTwo).analyticAt
          _).deriv.restrictScalars.comp hL).div
          (((UpperHalfPlane.differentiable_thetaFour tauTwo).analyticAt
            _).restrictScalars.comp hL) hne
      exact analyticAt_const.mul ((Complex.reCLM.analyticAt _).comp hld)
    intro u _
    have ha1 : AnalyticAt ℝ (fun c : ℝ ↦ (c - π / 2) / 2) u :=
      ((analyticAt_id : AnalyticAt ℝ id u).sub analyticAt_const).div_const (c := 2)
    have ha2 : AnalyticAt ℝ (fun c : ℝ ↦ (c - π / 2) / 2 + π / 4) u :=
      ha1.add analyticAt_const
    exact ((h1v _).comp ha1).add ((h1v _).comp ha2)
  let w_rel : ℝ → ℝ := fun C ↦ Γ * v_rel (C / Γ)
  have hw_an : AnalyticOnNhd ℝ w_rel Set.univ := fun C _ ↦ by
    let g : ℝ → ℝ := fun c ↦ c / Γ
    have hg : AnalyticAt ℝ g C := (analyticAt_id : AnalyticAt ℝ id C).div_const (c := Γ)
    exact analyticAt_const.mul ((hv_an (g C) (Set.mem_univ _)).comp hg)
  have hw_ne : ∃ C₀ : ℝ, w_rel C₀ ≠ 0 := by
    refine ⟨Γ * (2 * π / 3), ?_⟩
    have harg : (2 * π / 3 - π / 2) / 2 = π / 12 := by ring
    dsimp only [w_rel, v_rel]
    rw [mul_div_cancel_left₀ _ hΓ, harg]
    exact mul_ne_zero hΓ oneVortexVelX_one_twelfth_pos.ne'
  filter_upwards [ae_ne_zero_of_analyticOnNhd_univ hw_an hw_ne] with C hC_ne
  obtain ⟨S, htraj, hvel⟩ := twoVortex_relEq_xi_zero_exists 0 ((C / Γ - π / 2) / 2) hΓ
  have hw_eq : oneVortexVelX Γ ((C / Γ - π / 2) / 2) +
      oneVortexVelX Γ ((C / Γ - π / 2) / 2 + π / 4) = w_rel C := by
    rw [oneVortexVelX_scale Γ _, oneVortexVelX_scale Γ _]
    dsimp only [w_rel, v_rel]
    ring
  refine ⟨S, w_rel C, hC_ne, fun t ↦ ?_, fun T hT ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := htraj t
    exact ⟨h1, h2, by linarith, by simpa [hw_eq] using h4, by simpa [hw_eq] using h5⟩
  · have hcongr : Set.EqOn (fun t ↦ twoVortexVelX₁ Γ Γ (S.z₁ t) (S.z₂ t)) (fun _ ↦ w_rel C)
        (Set.uIcc 0 T) := fun t _ ↦ (hvel t).1.trans hw_eq
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero]
    exact mul_ne_zero hT.ne' hC_ne

end Papers.arxiv_2202_06175

end
