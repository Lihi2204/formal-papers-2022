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

public import Papers.arxiv_2201_11099.DeterminantAndDensity
public import Papers.arxiv_2201_11099.EulerPoissonBridge
public import Papers.arxiv_2201_11099.PeriodAnalyticity

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2201_11099.RadonLinearization

/-!
# Main Theorem (Finite-Time Blow-Up), Proposition 1 Part 1, and Section 7 Density Blow-Up

Synthesis formalization of the sound blow-up half of Theorem `\ref{MT}` (`Radial_EP_5.tex`, lines
233–250), Proposition `\ref{Pr1}` Part 1 (lines 816–881), Section 5.4 propagation of simple-wave
determinant vanishing along characteristics (lines 760–769), and Section 7 density blow-up
(`n → +∞` and `G_r → -∞` as `t → t_*⁻`, lines 1057–1071) for Olga S. Rozanova, *On the behavior of
multidimensional radially symmetric solutions of the repulsive Euler-Poisson equations*
(`arXiv:2201.11099v2`).

## Main declarations

* `exists_finite_blowup_time_of_nonSimpleWave`, `exists_first_radon_q_zero`: existence of a finite
  characteristic blow-up time (and first positive zero `t_*` of `q`) for non-simple-wave
  `IsInitialData d F₀ G₀` when `2 ≤ d` and `d ≠ 4`.
* `mainTheorem_polar_blowup_finite_time`, `mainTheorem_polar_blowup_nonSimpleWave`,
  `simpleWaveInitData_of_global_polarSol`, `mainTheorem_blowup_finite_time`,
  `mainTheorem_blowup_nonSimpleWave`, `mainTheorem_eulerPoisson_blowup_finite_time`,
  `mainTheorem_eulerPoisson_blowup_nonSimpleWave`: Theorem `\ref{MT}` Part 1 in polar, radial
  cold-plasma, and repulsive Euler–Poisson formulations, plus its global-solution contrapositive.
* `simpleWaveDet_zero_along_char_of_init`: Section 5.4 invariance of `simpleWaveDet = 0` along
  characteristics starting from simple-wave initial data.
* `proposition1_small_deviation_blowup`: Proposition `\ref{Pr1}` Part 1 (arbitrarily small `C²`
  non-simple-wave perturbations of `(0, 0)` satisfying `IsInitialData d` and blowing up).
* `density_blowup_exists_for_nonSimpleWave`: Section 7 blow-up (`G_r → -∞`, `r G_r → -∞`,
  `λ → -∞`, `n → +∞`) along the blowing-up characteristic for any `C¹` polar solution on `[0, t_*)`.

## Source correspondence

Corresponds to `Radial_EP_5.tex` (`arXiv:2201.11099v2`): Theorem `\ref{MT}` Part 1 (lines 233–250),
Section 5.4 (lines 760–769), Proposition `\ref{Pr1}` Part 1 (lines 816–881), and Section 7
(lines 1057–1071). The disproofs of asymptotic affinity are in `AsymptoticDisproof.lean`.

## Formalization Notes

See `AsymptoticDisproof.lean`, `DeterminantAndDensity.lean`, `DerivativeDynamics.lean`,
`RadonLinearization.lean`, `SimpleWaves.lean`, and `README.md` (`## Formalization Notes`).
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace Papers.arxiv_2201_11099

public noncomputable section

/-! ### 1. Theorem `\ref{MT}` Part 1: Finite-Time Blow-Up for Non-Simple-Wave Data -/

/-- For `2 ≤ d`, `d ≠ 4`, and non-simple-wave `IsInitialData d F₀ G₀`, there exists a positive
characteristic starting radius `r₀ > 0` and finite blow-up time `t_star > 0` where
`charVarQ d G₀ F₀ r₀ t_star = 0`. -/
theorem exists_finite_blowup_time_of_nonSimpleWave {d : ℕ} (hd : 2 ≤ d) (hd4 : d ≠ 4)
    {F₀ G₀ : ℝ → ℝ} (hinit : IsInitialData d F₀ G₀) (hnsw : ¬ IsSimpleWaveInitData d F₀ G₀) :
    ∃ r₀ > (0 : ℝ), ∃ t_star > (0 : ℝ),
      G₀ r₀ < 1 / (d : ℝ) ∧ charVarQ d G₀ F₀ r₀ t_star = 0 := by
  obtain ⟨r₀, hr₀, hne, hT'_ne, hT', hnoncol⟩ :=
    exists_non_simpleWave_turning_point hd hd4 hinit hnsw
  have hG₀_lt := lt_inv_dim_init hd hinit r₀ hr₀.le
  obtain ⟨hF₀_2, hG₀_2, _⟩ := (isInitialData_def d F₀ G₀).mp hinit
  have hmatr := hasDerivAt_charVar_matr hd (hG₀_2.of_le one_le_two) (hF₀_2.of_le one_le_two)
    hr₀ hG₀_lt
  have hsol : IsRadonCharSol d (fun t ↦ (charTraj d (G₀ r₀) (F₀ r₀) t).1)
      (fun t ↦ (charTraj d (G₀ r₀) (F₀ r₀) t).2)
      (charVarQ d G₀ F₀ r₀) (charVarP1 d G₀ F₀ r₀) (charVarP2 d G₀ F₀ r₀) :=
    (isRadonCharSol_iff _ _ _ _ _ _).mpr fun t ↦ (hmatr t).2.2.2
  obtain ⟨t_star, ht_pos, hqt⟩ := exists_pos_radon_q_eq_zero_of_deriv_ampPeriod_ne_zero hd
    hG₀_lt hne hT' hT'_ne hnoncol hsol (hmatr 0).1 (hmatr 0).2.1 (hmatr 0).2.2.1
  exact ⟨r₀, hr₀, t_star, ht_pos, hG₀_lt, hqt⟩

/-- Refinement of `exists_finite_blowup_time_of_nonSimpleWave`: returns the first positive time
`t_star > 0` where `charVarQ d G₀ F₀ r₀ t_star = 0`, so `0 < charVarQ d G₀ F₀ r₀ t` on
`[0, t_star)`. -/
theorem exists_first_radon_q_zero {d : ℕ} (hd : 2 ≤ d) (hd4 : d ≠ 4) {F₀ G₀ : ℝ → ℝ}
    (hinit : IsInitialData d F₀ G₀) (hnsw : ¬ IsSimpleWaveInitData d F₀ G₀) :
    ∃ r₀ > (0 : ℝ), ∃ t_star > (0 : ℝ), G₀ r₀ < 1 / (d : ℝ) ∧
      charVarQ d G₀ F₀ r₀ t_star = 0 ∧ ∀ t ∈ Ico 0 t_star, 0 < charVarQ d G₀ F₀ r₀ t := by
  obtain ⟨r₀, hr₀, T₀, hT₀_pos, hG₀_lt, hqT₀⟩ :=
    exists_finite_blowup_time_of_nonSimpleWave hd hd4 hinit hnsw
  obtain ⟨hF₀_2, hG₀_2, _⟩ := (isInitialData_def d F₀ G₀).mp hinit
  have hmatr := hasDerivAt_charVar_matr hd (hG₀_2.of_le one_le_two) (hF₀_2.of_le one_le_two)
    hr₀ hG₀_lt
  let q := charVarQ d G₀ F₀ r₀
  have hq_cont : Continuous q :=
    continuous_iff_continuousAt.mpr fun t ↦ (hmatr t).2.2.2.1.continuousAt
  let Z : Set ℝ := {t ∈ Icc 0 T₀ | q t = 0}
  have hZ_closed : IsClosed Z := isClosed_Icc.inter (isClosed_singleton.preimage hq_cont)
  let t_star : ℝ := sInf Z
  have ht_mem : t_star ∈ Z :=
    hZ_closed.csInf_mem ⟨T₀, ⟨⟨hT₀_pos.le, le_rfl⟩, hqT₀⟩⟩ ⟨0, fun _ ht ↦ ht.1.1⟩
  have hq0 : q 0 = 1 := charVarQ_zero d G₀ F₀ r₀
  have ht_pos : 0 < t_star := lt_of_le_of_ne ht_mem.1.1 fun h0 ↦ by
    have := ht_mem.2; rw [← h0, hq0] at this; norm_num at this
  refine ⟨r₀, hr₀, t_star, ht_pos, hG₀_lt, ht_mem.2, fun t ht ↦ ?_⟩
  by_contra hle; push Not at hle
  obtain ⟨τ, hτ, hqτ⟩ := intermediate_value_Icc' ht.1 hq_cont.continuousOn
    (show (0 : ℝ) ∈ Icc (q t) (q 0) from ⟨hle, hq0 ▸ zero_le_one⟩)
  have hτZ : τ ∈ Z := ⟨⟨hτ.1, hτ.2.trans (ht.2.le.trans ht_mem.1.2)⟩, hqτ⟩
  have hle_inf : t_star ≤ τ := csInf_le ⟨0, fun _ h ↦ h.1.1⟩ hτZ
  linarith [hτ.2, ht.2]

/-- **Theorem `\ref{MT}` Part 1 (polar finite-time blow-up)**: when `2 ≤ d`, `d ≠ 4`,
`IsInitialData d F₀ G₀`, and `¬ IsSimpleWaveInitData d F₀ G₀`, there exists `t_star > 0` such that
no `C¹` polar solution exists on `[0, T)` for any `T > t_star`. -/
theorem mainTheorem_polar_blowup_finite_time {d : ℕ} (hd : 2 ≤ d) (hd4 : d ≠ 4)
    {F₀ G₀ : ℝ → ℝ} (hinit : IsInitialData d F₀ G₀) (hnsw : ¬ IsSimpleWaveInitData d F₀ G₀) :
    ∃ t_star > (0 : ℝ), ∀ T > t_star,
      ¬ ∃ F G : ℝ → ℝ → ℝ, IsPolarColdPlasmaSolOn d (Ico 0 T) F G ∧
        ∀ r ≥ 0, F 0 r = F₀ r ∧ G 0 r = G₀ r := by
  obtain ⟨r₀, hr₀, t_star, ht_pos, _, hq0⟩ :=
    exists_finite_blowup_time_of_nonSimpleWave hd hd4 hinit hnsw
  refine ⟨t_star, ht_pos, fun T hT ⟨F, G, hpol, h0⟩ ↦ ?_⟩
  have hT_pos : 0 < T := ht_pos.trans hT
  have hjac := (polarSol_radon_jacobian_eq hd (left_mem_Ico.mpr hT_pos) Ico_subset_Ici_self
    (convex_Ico 0 T) (uniqueDiffOn_Ico 0 T) hpol hr₀
    (by rw [(h0 r₀ hr₀.le).2]; exact lt_inv_dim_init hd hinit r₀ hr₀.le)).2 t_star ⟨ht_pos.le, hT⟩
  have hq_eq := charVarQ_congr (d := d) hr₀ (fun r hr ↦ (h0 r hr).2) (fun r hr ↦ (h0 r hr).1)
    t_star
  linarith [hjac.2.2.1, hq_eq, hq0]

/-- **Theorem `\ref{MT}` Part 1 (polar no-global-solution form)**: when `2 ≤ d`, `d ≠ 4`,
`IsInitialData d F₀ G₀`, and `¬ IsSimpleWaveInitData d F₀ G₀`, no global `C¹` polar solution
exists on `[0, ∞)`. -/
theorem mainTheorem_polar_blowup_nonSimpleWave {d : ℕ} (hd : 2 ≤ d) (hd4 : d ≠ 4)
    {F₀ G₀ : ℝ → ℝ} (hinit : IsInitialData d F₀ G₀) (hnsw : ¬ IsSimpleWaveInitData d F₀ G₀) :
    ¬ ∃ F G : ℝ → ℝ → ℝ, IsPolarColdPlasmaSolOn d (Ici 0) F G ∧
      ∀ r ≥ 0, F 0 r = F₀ r ∧ G 0 r = G₀ r := by
  obtain ⟨t_star, _, hno⟩ := mainTheorem_polar_blowup_finite_time hd hd4 hinit hnsw
  rintro ⟨F, G, hpol, h0⟩
  rcases (isPolarColdPlasmaSolOn_def _ _ _ _).mp hpol with ⟨hF, hG, hGpde, hFpde⟩
  have hmono_deriv : ∀ {H : ℝ → ℝ → ℝ} {t r : ℝ},
      ContDiffOn ℝ 1 (Function.uncurry H) (Ici 0 ×ˢ Ici 0) →
      t ∈ Ico 0 (t_star + 1) → 0 ≤ r →
      derivWithin (fun s ↦ H s r) (Ico 0 (t_star + 1)) t =
        derivWithin (fun s ↦ H s r) (Ici 0) t := fun {H t r} hH ht hr ↦ by
    have hs := (hH.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ h ↦ ⟨h, hr⟩)
      |>.differentiableOn one_ne_zero t ht.1 |>.hasDerivWithinAt
    exact (hs.mono Ico_subset_Ici_self).derivWithin (uniqueDiffOn_Ico 0 (t_star + 1) t ht) |>.trans
      (hs.derivWithin (uniqueDiffOn_Ici 0 t ht.1)).symm
  exact hno (t_star + 1) (by linarith) ⟨F, G, (isPolarColdPlasmaSolOn_def _ _ _ _).mpr
    ⟨hF.mono (prod_mono Ico_subset_Ici_self Subset.rfl),
     hG.mono (prod_mono Ico_subset_Ici_self Subset.rfl),
     fun t ht r hr ↦ by rw [hmono_deriv hG ht hr]; exact hGpde t ht.1 r hr,
     fun t ht r hr ↦ by rw [hmono_deriv hF ht hr]; exact hFpde t ht.1 r hr⟩, h0⟩

/-- Contrapositive of Theorem `\ref{MT}` Part 1: any `C¹` global polar solution for `2 ≤ d`,
`d ≠ 4` starting from `IsInitialData d F₀ G₀` must have simple-wave initial data. -/
theorem simpleWaveInitData_of_global_polarSol {d : ℕ} (hd : 2 ≤ d) (hd4 : d ≠ 4)
    {F₀ G₀ : ℝ → ℝ} (hinit : IsInitialData d F₀ G₀)
    (hglob : ∃ F G : ℝ → ℝ → ℝ, IsPolarColdPlasmaSolOn d (Ici 0) F G ∧
      ∀ r ≥ 0, F 0 r = F₀ r ∧ G 0 r = G₀ r) :
    IsSimpleWaveInitData d F₀ G₀ := by
  by_contra hnsw
  exact mainTheorem_polar_blowup_nonSimpleWave hd hd4 hinit hnsw hglob

/-- **Section 5.4 characteristic propagation of `simpleWaveDet = 0`**: along any characteristic
starting from `r₀ > 0` (`G 0 r₀ < 1 / d`) where `simpleWaveInitDet d (F 0) (G 0) r₀ = 0`,
`simpleWaveDet I F G t (charRadiusCurve d G F r₀ t) = 0` for all `t ∈ I`. -/
theorem simpleWaveDet_zero_along_char_of_init {d : ℕ} (hd : 2 ≤ d) {I : Set ℝ}
    (hI0 : (0 : ℝ) ∈ I) (hI_sub : I ⊆ Ici 0) (hI_conv : Convex ℝ I)
    (hI_ud : UniqueDiffOn ℝ I) {F G : ℝ → ℝ → ℝ} (hpol : IsPolarColdPlasmaSolOn d I F G)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hG₀ : G 0 r₀ < 1 / (d : ℝ))
    (hinit_det : simpleWaveInitDet d (F 0) (G 0) r₀ = 0) {t : ℝ} (ht : t ∈ I) :
    simpleWaveDet I F G t (charRadiusCurve d G F r₀ t) = 0 := by
  let r := charRadiusCurve d G F r₀
  let Δ := fun s ↦ simpleWaveDet I F G s (r s)
  let c := fun s ↦ -(((d : ℝ) + 3) * F s (r s) + r s * derivWithin (F s) (Ici 0) (r s))
  have hr_cont : Continuous r :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_charRadiusCurve hd G F hG₀ s).continuousAt
  have hF_c1 := ((isPolarColdPlasmaSolOn_def d I F G).mp hpol).1
  have hc_cont : ContinuousOn c I := by
    have hr_nn : ∀ s ∈ I, (s, r s) ∈ I ×ˢ Ici 0 := fun s hs ↦
      ⟨hs, (charRadiusCurve_pos d G F hr₀ s).le⟩
    have hm : ContinuousOn (fun s ↦ (s, r s)) I := (continuous_id.prodMk hr_cont).continuousOn
    have hFr_c : ContinuousOn (fun s ↦ derivWithin (F s) (Ici 0) (r s)) I :=
      (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn
        (hF_c1.continuousOn_fderivWithin (hI_ud.prod (uniqueDiffOn_Ici 0)) le_rfl)).comp hm
        hr_nn).congr fun s hs ↦
          (derivWithin_rad_eq_fderiv hF_c1 hs (charRadiusCurve_pos d G F hr₀ s).le).2
    exact ((continuousOn_const.mul (hF_c1.continuousOn.comp hm hr_nn)).add
      (hr_cont.continuousOn.mul hFr_c)).neg
  have hexp := charRadius_eq_exp hI_conv (fun s hs ↦
    (simpleWaveDet_along_char_hasDerivWithinAt
      hd hI0 hI_sub hI_conv hI_ud hpol hr₀ hG₀ hs).congr_deriv (by dsimp [c])) hc_cont hI0 ht
  have hΔ0 : simpleWaveDet I F G 0 (charRadiusCurve d G F r₀ 0) = 0 := by
    rw [charRadiusCurve_zero, simpleWaveDet_eq_of_polarSol hpol hI0 hr₀.le, hinit_det]
  change simpleWaveDet I F G t (charRadiusCurve d G F r₀ t) = 0
  rw [hexp, hΔ0, zero_mul]

/-- **Theorem `\ref{MT}` Part 1 (radial cold-plasma finite-time blow-up)**: no `C¹` radial
cold-plasma solution of `\eqref{4}`, `\eqref{CD1}` exists past `t_star` for non-simple-wave
`IsInitialData d F₀ G₀` when `2 ≤ d` and `d ≠ 4`. -/
theorem mainTheorem_blowup_finite_time {d : ℕ} (hd : 2 ≤ d) (hd4 : d ≠ 4)
    {F₀ G₀ : ℝ → ℝ} (hinit : IsInitialData d F₀ G₀) (hnsw : ¬ IsSimpleWaveInitData d F₀ G₀) :
    ∃ t_star > (0 : ℝ), ∀ T > t_star, ¬ ∃ F G : ℝ → ℝ → ℝ,
      ContDiffOn ℝ 1 (Function.uncurry F) (Ico 0 T ×ˢ Ici 0) ∧
      ContDiffOn ℝ 1 (Function.uncurry G) (Ico 0 T ×ˢ Ici 0) ∧
      IsColdPlasmaSolOn d (Ico 0 T) (fun t ↦ radialField (F t)) (fun t ↦ radialField (G t)) ∧
      ∀ x : EuclideanSpace ℝ (Fin d),
        radialField (F 0) x = radialField F₀ x ∧ radialField (G 0) x = radialField G₀ x := by
  obtain ⟨t_star, ht_pos, hno⟩ := mainTheorem_polar_blowup_finite_time hd hd4 hinit hnsw
  obtain ⟨hF₀_2, hG₀_2, _⟩ := (isInitialData_def d F₀ G₀).mp hinit
  refine ⟨t_star, ht_pos, fun T hT ⟨F, G, hF_c1, hG_c1, hcp, h0⟩ ↦ ?_⟩
  exact hno T hT ⟨F, G,
    (isColdPlasmaSolOn_radialField_iff (by omega) (uniqueDiffOn_Ico 0 T) hF_c1 hG_c1).mp hcp,
    radialField_eq_at_zero_on (by omega) (left_mem_Ico.mpr (ht_pos.trans hT)) hF_c1 hG_c1
      (hF₀_2.of_le one_le_two).continuousOn (hG₀_2.of_le one_le_two).continuousOn h0⟩

/-- **Theorem `\ref{MT}` Part 1 (radial cold-plasma no-global-solution form)** on `[0, ∞)`. -/
theorem mainTheorem_blowup_nonSimpleWave {d : ℕ} (hd : 2 ≤ d) (hd4 : d ≠ 4)
    {F₀ G₀ : ℝ → ℝ} (hinit : IsInitialData d F₀ G₀) (hnsw : ¬ IsSimpleWaveInitData d F₀ G₀) :
    ¬ ∃ F G : ℝ → ℝ → ℝ,
      ContDiffOn ℝ 1 (Function.uncurry F) (Ici 0 ×ˢ Ici 0) ∧
      ContDiffOn ℝ 1 (Function.uncurry G) (Ici 0 ×ˢ Ici 0) ∧
      IsColdPlasmaSolOn d (Ici 0) (fun t ↦ radialField (F t)) (fun t ↦ radialField (G t)) ∧
      ∀ x : EuclideanSpace ℝ (Fin d),
        radialField (F 0) x = radialField F₀ x ∧ radialField (G 0) x = radialField G₀ x := by
  obtain ⟨hF₀_2, hG₀_2, _⟩ := (isInitialData_def d F₀ G₀).mp hinit
  rintro ⟨F, G, hF_c1, hG_c1, hcp, h0⟩
  exact mainTheorem_polar_blowup_nonSimpleWave hd hd4 hinit hnsw ⟨F, G,
    (isColdPlasmaSolOn_radialField_iff (by omega) (uniqueDiffOn_Ici 0) hF_c1 hG_c1).mp hcp,
    radialField_eq_at_zero_on (by omega) (mem_Ici.mpr le_rfl) hF_c1 hG_c1
      (hF₀_2.of_le one_le_two).continuousOn (hG₀_2.of_le one_le_two).continuousOn h0⟩

/-- **Theorem `\ref{MT}` Part 1 (repulsive Euler–Poisson finite-time blow-up)** (`\eqref{EP}` with
`k = 1, n₀ = 1` and `∇Φ = -E`): for `2 ≤ d`, `d ≠ 4`, and non-simple-wave `IsInitialData d F₀ G₀`,
no radial `C¹` Euler–Poisson solution with jointly continuous `div(n V)` exists past `t_star`. -/
theorem mainTheorem_eulerPoisson_blowup_finite_time {d : ℕ} (hd : 2 ≤ d) (hd4 : d ≠ 4)
    {F₀ G₀ : ℝ → ℝ} (hinit : IsInitialData d F₀ G₀) (hnsw : ¬ IsSimpleWaveInitData d F₀ G₀) :
    ∃ t_star > (0 : ℝ), ∀ T > t_star, ¬ ∃ F G : ℝ → ℝ → ℝ,
      ∃ n Φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiffOn ℝ 1 (Function.uncurry F) (Ico 0 T ×ˢ Ici 0) ∧
        ContDiffOn ℝ 1 (Function.uncurry G) (Ico 0 T ×ˢ Ici 0) ∧
        ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          euclideanDiv (fun y ↦ n p.1 y • radialField (F p.1) y) p.2) (Ico 0 T ×ˢ univ) ∧
        IsEulerPoissonSolOn d 1 1 (Ico 0 T) n Φ (fun t ↦ radialField (F t)) ∧
        (∀ t ∈ Ico 0 T, ∀ x, euclideanGrad (Φ t) x = -radialField (G t) x) ∧
        ∀ x : EuclideanSpace ℝ (Fin d),
          radialField (F 0) x = radialField F₀ x ∧ radialField (G 0) x = radialField G₀ x := by
  obtain ⟨t_star, ht_pos, hno⟩ := mainTheorem_polar_blowup_finite_time hd hd4 hinit hnsw
  obtain ⟨hF₀_2, hG₀_2, _⟩ := (isInitialData_def d F₀ G₀).mp hinit
  refine ⟨t_star, ht_pos, fun T hT ⟨F, G, n, Φ, hF_c1, hG_c1, hnt, hep, hΦ, h0⟩ ↦ ?_⟩
  have hT_pos : 0 < T := ht_pos.trans hT
  have hF_ti : ContDiffOn ℝ 1 (Function.uncurry F) (timeInterval (T : WithTop ℝ) ×ˢ Ici 0) := by
    rwa [timeInterval_coe]
  have hG_ti : ContDiffOn ℝ 1 (Function.uncurry G) (timeInterval (T : WithTop ℝ) ×ˢ Ici 0) := by
    rwa [timeInterval_coe]
  have hnt_ti : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      euclideanDiv (fun y ↦ n p.1 y • radialField (F p.1) y) p.2)
      (timeInterval (T : WithTop ℝ) ×ˢ univ) := by rwa [timeInterval_coe]
  have hep_ti : IsEulerPoissonSolOn d 1 1 (timeInterval (T : WithTop ℝ)) n Φ
      (fun t ↦ radialField (F t)) := by rwa [timeInterval_coe]
  have hΦ_ti : ∀ t ∈ timeInterval (T : WithTop ℝ), ∀ x,
      euclideanGrad (Φ t) x = -radialField (G t) x := fun t ht ↦ hΦ t (timeInterval_coe T ▸ ht)
  have hpol := polarSol_of_eulerPoissonSolOn_radial (by omega) (WithTop.coe_lt_coe.mpr hT_pos)
    hF_ti hG_ti hnt_ti hep_ti hΦ_ti
  rw [timeInterval_coe] at hpol
  exact hno T hT ⟨F, G, hpol, radialField_eq_at_zero_on (by omega) (left_mem_Ico.mpr hT_pos)
    hF_c1 hG_c1 (hF₀_2.of_le one_le_two).continuousOn (hG₀_2.of_le one_le_two).continuousOn h0⟩

/-- **Theorem `\ref{MT}` Part 1 (repulsive Euler–Poisson no-global-solution form)** on `[0, ∞)`. -/
theorem mainTheorem_eulerPoisson_blowup_nonSimpleWave {d : ℕ} (hd : 2 ≤ d) (hd4 : d ≠ 4)
    {F₀ G₀ : ℝ → ℝ} (hinit : IsInitialData d F₀ G₀) (hnsw : ¬ IsSimpleWaveInitData d F₀ G₀) :
    ¬ ∃ F G : ℝ → ℝ → ℝ, ∃ n Φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiffOn ℝ 1 (Function.uncurry F) (Ici 0 ×ˢ Ici 0) ∧
      ContDiffOn ℝ 1 (Function.uncurry G) (Ici 0 ×ˢ Ici 0) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        euclideanDiv (fun y ↦ n p.1 y • radialField (F p.1) y) p.2) (Ici 0 ×ˢ univ) ∧
      IsEulerPoissonSolOn d 1 1 (Ici 0) n Φ (fun t ↦ radialField (F t)) ∧
      (∀ t ∈ Ici 0, ∀ x, euclideanGrad (Φ t) x = -radialField (G t) x) ∧
      ∀ x : EuclideanSpace ℝ (Fin d),
        radialField (F 0) x = radialField F₀ x ∧ radialField (G 0) x = radialField G₀ x := by
  obtain ⟨hF₀_2, hG₀_2, _⟩ := (isInitialData_def d F₀ G₀).mp hinit
  rintro ⟨F, G, n, Φ, hF_c1, hG_c1, hnt, hep, hΦ, h0⟩
  have hF_ti : ContDiffOn ℝ 1 (Function.uncurry F) (timeInterval ⊤ ×ˢ Ici 0) := by
    rwa [timeInterval_top]
  have hG_ti : ContDiffOn ℝ 1 (Function.uncurry G) (timeInterval ⊤ ×ˢ Ici 0) := by
    rwa [timeInterval_top]
  have hnt_ti : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      euclideanDiv (fun y ↦ n p.1 y • radialField (F p.1) y) p.2) (timeInterval ⊤ ×ˢ univ) := by
    rwa [timeInterval_top]
  have hep_ti : IsEulerPoissonSolOn d 1 1 (timeInterval ⊤) n Φ
      (fun t ↦ radialField (F t)) := by rwa [timeInterval_top]
  have hΦ_ti : ∀ t ∈ timeInterval ⊤, ∀ x, euclideanGrad (Φ t) x = -radialField (G t) x :=
    fun t ht ↦ hΦ t (timeInterval_top ▸ ht)
  have hpol := polarSol_of_eulerPoissonSolOn_radial (by omega) (by simp) hF_ti hG_ti hnt_ti
    hep_ti hΦ_ti
  rw [timeInterval_top] at hpol
  exact mainTheorem_polar_blowup_nonSimpleWave hd hd4 hinit hnsw ⟨F, G, hpol,
    radialField_eq_at_zero_on (by omega) (mem_Ici.mpr le_rfl) hF_c1 hG_c1
      (hF₀_2.of_le one_le_two).continuousOn (hG₀_2.of_le one_le_two).continuousOn h0⟩

/-! ### 2. Proposition `\ref{Pr1}` Part 1: Small Non-Simple-Wave Perturbations Blow Up -/

/-- **Proposition `\ref{Pr1}` Part 1 (finite-time blow-up near the zero equilibrium)**: for any
`2 ≤ d`, `d ≠ 4`, and any `ε > 0`, there exist `C²([0, ∞))` initial data `(F₀, G₀)` whose
`C²`-norm on `[0, ∞)` is strictly less than `ε`, satisfying `IsInitialData d F₀ G₀` and
`¬ IsSimpleWaveInitData d F₀ G₀`, which blow up in finite time in the polar, radial cold-plasma,
and repulsive Euler–Poisson formulations. -/
theorem proposition1_small_deviation_blowup {d : ℕ} (hd : 2 ≤ d) (hd4 : d ≠ 4)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F₀ G₀ : ℝ → ℝ,
      IsInitialData d F₀ G₀ ∧ ¬ IsSimpleWaveInitData d F₀ G₀ ∧
      (∀ r ≥ 0, |F₀ r| < ε ∧ |G₀ r| < ε ∧
        |derivWithin F₀ (Ici 0) r| < ε ∧ |derivWithin G₀ (Ici 0) r| < ε ∧
        |derivWithin (derivWithin F₀ (Ici 0)) (Ici 0) r| < ε ∧
        |derivWithin (derivWithin G₀ (Ici 0)) (Ici 0) r| < ε) ∧
      (∃ t_star > (0 : ℝ), ∀ T > t_star, ¬ ∃ F G : ℝ → ℝ → ℝ,
        IsPolarColdPlasmaSolOn d (Ico 0 T) F G ∧ ∀ r ≥ 0, F 0 r = F₀ r ∧ G 0 r = G₀ r) ∧
      (¬ ∃ F G : ℝ → ℝ → ℝ, ContDiffOn ℝ 1 (Function.uncurry F) (Ici 0 ×ˢ Ici 0) ∧
        ContDiffOn ℝ 1 (Function.uncurry G) (Ici 0 ×ˢ Ici 0) ∧
        IsColdPlasmaSolOn d (Ici 0) (fun t ↦ radialField (F t)) (fun t ↦ radialField (G t)) ∧
        ∀ x : EuclideanSpace ℝ (Fin d),
          radialField (F 0) x = radialField F₀ x ∧ radialField (G 0) x = radialField G₀ x) ∧
      (¬ ∃ F G : ℝ → ℝ → ℝ, ∃ n Φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiffOn ℝ 1 (Function.uncurry F) (Ici 0 ×ˢ Ici 0) ∧
        ContDiffOn ℝ 1 (Function.uncurry G) (Ici 0 ×ˢ Ici 0) ∧
        ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          euclideanDiv (fun y ↦ n p.1 y • radialField (F p.1) y) p.2) (Ici 0 ×ˢ univ) ∧
        IsEulerPoissonSolOn d 1 1 (Ici 0) n Φ (fun t ↦ radialField (F t)) ∧
        (∀ t ∈ Ici 0, ∀ x, euclideanGrad (Φ t) x = -radialField (G t) x) ∧
        ∀ x : EuclideanSpace ℝ (Fin d),
          radialField (F 0) x = radialField F₀ x ∧ radialField (G 0) x = radialField G₀ x) := by
  let δ : ℝ := min (1 / (2 * (d : ℝ))) (ε / 10)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_dim : δ * (d : ℝ) ≤ 1 / 2 := by
    have h1 := min_le_left (1 / (2 * (d : ℝ))) (ε / 10)
    rw [le_div_iff₀ (by positivity)] at h1; dsimp [δ]; linarith
  have hδ_eps : δ ≤ ε / 10 := min_le_right _ _
  let F₀ : ℝ → ℝ := fun _ ↦ 0
  let G₀ : ℝ → ℝ := fun r ↦ δ * Real.exp (-r ^ 2)
  have hexp_le (r : ℝ) : Real.exp (-r ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hr_exp (r : ℝ) : |r| * Real.exp (-r ^ 2) ≤ 1 := by
    have h1 : |r| ≤ 1 + r ^ 2 := by nlinarith [sq_abs r, sq_nonneg (|r| - 1)]
    have h2 : 1 + r ^ 2 ≤ Real.exp (r ^ 2) := by linarith [Real.add_one_le_exp (r ^ 2)]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; linarith
  have hr2_exp (r : ℝ) : r ^ 2 * Real.exp (-r ^ 2) ≤ 1 := by
    have h1 : 1 + r ^ 2 ≤ Real.exp (r ^ 2) := by linarith [Real.add_one_le_exp (r ^ 2)]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; linarith
  have hG₀_d (r : ℝ) : HasDerivAt G₀ (-2 * δ * r * Real.exp (-r ^ 2)) r :=
    ((((hasDerivAt_id r).pow 2).neg.exp).const_mul δ).congr_deriv (by dsimp; ring)
  have hG₀'_d (r : ℝ) :
      HasDerivAt (fun x ↦ -2 * δ * x * Real.exp (-x ^ 2))
        (δ * (4 * r ^ 2 - 2) * Real.exp (-r ^ 2)) r :=
    ((((hasDerivAt_id r).const_mul (-2 * δ)).mul
      (((hasDerivAt_id r).pow 2).neg.exp)).congr_deriv (by dsimp; ring))
  have hF₀'_eq : ∀ r ≥ 0, derivWithin F₀ (Ici 0) r = 0 := fun r hr ↦
    (hasDerivWithinAt_const r (Ici 0) (0 : ℝ)).derivWithin (uniqueDiffOn_Ici 0 r hr)
  have hG₀'_eq : ∀ r ≥ 0, derivWithin G₀ (Ici 0) r = -2 * δ * r * Real.exp (-r ^ 2) :=
    fun r hr ↦ (hG₀_d r).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 r hr)
  have hG₀''_eq : ∀ r ≥ 0,
      derivWithin (derivWithin G₀ (Ici 0)) (Ici 0) r = δ * (4 * r ^ 2 - 2) * Real.exp (-r ^ 2) :=
    fun r hr ↦ by
      rw [derivWithin_congr (fun ρ hρ ↦ hG₀'_eq ρ hρ) (hG₀'_eq r hr)]
      exact (hG₀'_d r).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 r hr)
  have hinit : IsInitialData d F₀ G₀ := (isInitialData_def d F₀ G₀).mpr
    ⟨contDiff_const.contDiffOn,
     (contDiff_const.mul ((contDiff_id.pow 2).neg.exp)).contDiffOn,
     fun r hr ↦ by
       rw [radialDensityProfile_def, radialDivProfile_def, hG₀'_eq r hr]
       dsimp [G₀]
       have hdg : (d : ℝ) * (δ * Real.exp (-r ^ 2)) ≤ 1 / 2 := by
         calc (d : ℝ) * (δ * Real.exp (-r ^ 2)) = (δ * (d : ℝ)) * Real.exp (-r ^ 2) := by ring
           _ ≤ (1 / 2) * 1 := mul_le_mul hδ_dim (hexp_le r) (Real.exp_pos _).le (by norm_num)
           _ = 1 / 2 := mul_one _
       have hpos2 : 0 ≤ 2 * δ * r ^ 2 * Real.exp (-r ^ 2) := by positivity
       linarith⟩
  have hnsw : ¬ IsSimpleWaveInitData d F₀ G₀ := fun hsw ↦ by
    have h1 := (isSimpleWaveInitData_def d F₀ G₀).mp hsw 1 zero_le_one
    rw [simpleWaveInitDet_def, hF₀'_eq 1 zero_le_one, hG₀'_eq 1 zero_le_one] at h1
    dsimp [F₀, G₀] at h1
    have hneg : 0 < 2 * δ ^ 2 * Real.exp (-1) ^ 2 := by positivity
    nlinarith [show -((0 ^ 2 + δ * Real.exp (-1 ^ 2)) * (-2 * δ * 1 * Real.exp (-1 ^ 2))) =
      2 * δ ^ 2 * Real.exp (-1) ^ 2 by ring]
  refine ⟨F₀, G₀, hinit, hnsw, fun r hr ↦ ?_,
    mainTheorem_polar_blowup_finite_time hd hd4 hinit hnsw,
    mainTheorem_blowup_nonSimpleWave hd hd4 hinit hnsw,
    mainTheorem_eulerPoisson_blowup_nonSimpleWave hd hd4 hinit hnsw⟩
  have hF0 : |F₀ r| < ε := by simp [F₀, hε]
  have hG0 : |G₀ r| < ε := by
    rw [show G₀ r = δ * Real.exp (-r ^ 2) from rfl, abs_of_pos (mul_pos hδ_pos (Real.exp_pos _))]
    exact (mul_le_of_le_one_right hδ_pos.le (hexp_le r)).trans_lt (by linarith)
  have hF0' : |derivWithin F₀ (Ici 0) r| < ε := by rw [hF₀'_eq r hr, abs_zero]; exact hε
  have hG0' : |derivWithin G₀ (Ici 0) r| < ε := by
    rw [hG₀'_eq r hr, show -2 * δ * r * Real.exp (-r ^ 2) =
      (-2 * δ) * (r * Real.exp (-r ^ 2)) by ring, abs_mul, abs_mul, abs_neg, abs_two,
      abs_of_pos hδ_pos, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 := mul_le_mul_of_nonneg_left (hr_exp r) (by positivity : 0 ≤ 2 * δ)
    linarith
  have hF0'' : |derivWithin (derivWithin F₀ (Ici 0)) (Ici 0) r| < ε := by
    rw [derivWithin_congr (fun ρ hρ ↦ hF₀'_eq ρ hρ) (hF₀'_eq r hr),
      (hasDerivWithinAt_const r (Ici 0) (0 : ℝ)).derivWithin (uniqueDiffOn_Ici 0 r hr), abs_zero]
    exact hε
  have hG0'' : |derivWithin (derivWithin G₀ (Ici 0)) (Ici 0) r| < ε := by
    rw [hG₀''_eq r hr, show δ * (4 * r ^ 2 - 2) * Real.exp (-r ^ 2) =
      δ * ((4 * r ^ 2 - 2) * Real.exp (-r ^ 2)) by ring, abs_mul, abs_of_pos hδ_pos, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    have h1 : |4 * r ^ 2 - 2| * Real.exp (-r ^ 2) ≤ 6 := by
      have htri : |4 * r ^ 2 - 2| ≤ 4 * r ^ 2 + 2 :=
        (abs_sub (4 * r ^ 2) 2).trans_eq
          (by rw [abs_of_nonneg (by positivity), abs_of_pos zero_lt_two])
      have hmul := mul_le_mul_of_nonneg_right htri (Real.exp_pos (-r ^ 2)).le
      linarith [hr2_exp r, hexp_le r]
    exact (mul_le_mul_of_nonneg_left h1 hδ_pos.le).trans_lt (by linarith)
  exact ⟨hF0, hG0, hF0', hG0', hF0'', hG0''⟩

/-! ### 3. Section 7 Characteristic Blow-Up of Derivative `G_r`, `λ`, and Density `n` -/

/-- **Section 7 density and spatial-derivative blow-up** (`Radial_EP_5.tex`, lines 1057–1071):
for `2 ≤ d`, `d ≠ 4`, and non-simple-wave `IsInitialData d F₀ G₀`, there exists `r₀ > 0` and
`t_star > 0` such that along `r(t) = charRadiusCurve d (fun _ ↦ G₀) (fun _ ↦ F₀) r₀ t`, for any
`C¹` polar solution `(F, G)` on `[0, t_star)` matching `(F₀, G₀)` at `t = 0`, we have
`G_r(t, r(t)) → -∞`, `r(t) G_r(t, r(t)) → -∞`, `λ(t, r(t)) → -∞`, and `n(t, r(t)) → +∞` as
`t → t_star⁻`. -/
theorem density_blowup_exists_for_nonSimpleWave {d : ℕ} (hd : 2 ≤ d) (hd4 : d ≠ 4)
    {F₀ G₀ : ℝ → ℝ} (hinit : IsInitialData d F₀ G₀) (hnsw : ¬ IsSimpleWaveInitData d F₀ G₀) :
    ∃ r₀ > (0 : ℝ), ∃ t_star > (0 : ℝ),
      (¬ ∃ F G : ℝ → ℝ → ℝ, IsPolarColdPlasmaSolOn d (Ico 0 (t_star + 1)) F G ∧
        ∀ r ≥ 0, F 0 r = F₀ r ∧ G 0 r = G₀ r) ∧
      ∀ F G : ℝ → ℝ → ℝ, IsPolarColdPlasmaSolOn d (Ico 0 t_star) F G →
        (∀ r ≥ 0, F 0 r = F₀ r ∧ G 0 r = G₀ r) →
        let r := charRadiusCurve d (fun _ ↦ G₀) (fun _ ↦ F₀) r₀
        Tendsto (fun t ↦ derivWithin (G t) (Ici 0) (r t)) (𝓝[<] t_star) atBot ∧
        Tendsto (fun t ↦ r t * derivWithin (G t) (Ici 0) (r t)) (𝓝[<] t_star) atBot ∧
        Tendsto (fun t ↦ radialDivProfile d (G t) (r t)) (𝓝[<] t_star) atBot ∧
        Tendsto (fun t ↦ radialDensityProfile d (G t) (r t)) (𝓝[<] t_star) atTop := by
  obtain ⟨r₀, hr₀, t_star, ht_star, hG₀_lt, hq_zero, hq_pos⟩ :=
    exists_first_radon_q_zero hd hd4 hinit hnsw
  obtain ⟨hF₀_2, hG₀_2, hn₀⟩ := (isInitialData_def d F₀ G₀).mp hinit
  have hblow := density_blowup_along_char_at_first_zero hd (hF₀_2.of_le one_le_two)
    (hG₀_2.of_le one_le_two) hn₀ hr₀ ht_star hq_pos hq_zero
  refine ⟨r₀, hr₀, t_star, ht_star, ?_, fun F G hpol h0 ↦ ?_⟩
  · rintro ⟨F, G, hpol, h0⟩
    have hjac := (polarSol_radon_jacobian_eq hd (left_mem_Ico.mpr (by linarith : 0 < t_star + 1))
      Ico_subset_Ici_self (convex_Ico 0 (t_star + 1)) (uniqueDiffOn_Ico 0 (t_star + 1)) hpol hr₀
      (by rw [(h0 r₀ hr₀.le).2]; exact hG₀_lt)).2 t_star ⟨ht_star.le, by linarith⟩
    have hq_eq := charVarQ_congr (d := d) hr₀ (fun r hr ↦ (h0 r hr).2) (fun r hr ↦ (h0 r hr).1)
      t_star
    linarith [hjac.2.2.1, hq_eq, hq_zero]
  · intro r
    obtain ⟨_, hv_bot, hlam_bot, hn_top⟩ := hblow.2.2.2.2 F G hpol h0
    have hr_cont : Continuous r := continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_charRadiusCurve hd (fun _ ↦ G₀) (fun _ ↦ F₀) hG₀_lt t).continuousAt
    have hr_pos : 0 < r t_star := charRadiusCurve_pos _ _ _ hr₀ t_star
    have hinv_lim : Tendsto (fun t ↦ (r t)⁻¹) (𝓝[<] t_star) (𝓝 (r t_star)⁻¹) :=
      ((hr_cont.continuousAt.inv₀ hr_pos.ne').tendsto).mono_left nhdsWithin_le_nhds
    have hv_neg : Tendsto (fun t ↦ -(r t * derivWithin (G t) (Ici 0) (r t)))
        (𝓝[<] t_star) atTop :=
      tendsto_neg_atBot_atTop.comp hv_bot
    have hneg_gr : Tendsto (fun t ↦ -derivWithin (G t) (Ici 0) (r t)) (𝓝[<] t_star) atTop := by
      refine (hinv_lim.pos_mul_atTop (inv_pos.mpr hr_pos) hv_neg).congr fun t ↦ ?_
      have hrt : r t ≠ 0 := (charRadiusCurve_pos _ _ _ hr₀ t).ne'
      field_simp [hrt]
    exact ⟨by simpa only [Function.comp_def, neg_neg] using tendsto_neg_atTop_atBot.comp hneg_gr,
      hv_bot, hlam_bot, hn_top⟩

/-- **Non-degenerate standing-hypothesis and PDE-solution witness**: for every dimension `2 ≤ d`,
there exist non-zero initial data `(F₀, G₀)` satisfying `IsInitialData d F₀ G₀ ∧
¬ IsSimpleWaveInitData d F₀ G₀` as well as non-zero global solutions to `IsPolarColdPlasmaSolOn`,
`IsAffineColdPlasmaSolOn`, `IsColdPlasmaSolOn`, `IsSimpleWaveSolOn`, and `IsEulerPoissonSolOn`. -/
theorem nonTrivialSolutions_and_data_witness (d : ℕ) (hd : 2 ≤ d) :
    (∃ F₀ G₀ : ℝ → ℝ, IsInitialData d F₀ G₀ ∧ ¬ IsSimpleWaveInitData d F₀ G₀) ∧
    (∃ F G : ℝ → ℝ → ℝ, ∃ n Φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      IsPolarColdPlasmaSolOn d univ F G ∧
      IsAffineColdPlasmaSolOn d univ (fun t ↦ radialField (F t)) (fun t ↦ radialField (G t)) ∧
      IsColdPlasmaSolOn d univ (fun t ↦ radialField (F t)) (fun t ↦ radialField (G t)) ∧
      IsSimpleWaveSolOn d univ (fun t ↦ radialField (F t)) (fun t ↦ radialField (G t)) ∧
      IsEulerPoissonSolOn d 1 1 univ n Φ (fun t ↦ radialField (F t)) ∧
      F 0 0 ≠ 0 ∧ G 0 0 ≠ 0 ∧ ∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), 0 < n t x) := by
  refine ⟨⟨fun _ ↦ 0, fun r ↦ -r ^ 2, isInitialData_zero_neg_sq_and_not_simpleWave d⟩, ?_⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hg₀ : 1 / (2 * (d : ℝ)) < 1 / (d : ℝ) :=
    div_lt_div_of_pos_left zero_lt_one hd_pos (by linarith)
  obtain ⟨hpol, haff, hcp, -, -, hpos⟩ := affine_global_smooth_pos_density hd (f₀ := 1) hg₀
  have hF_c1 := ((isPolarColdPlasmaSolOn_def d univ _ _).mp hpol).1
  have hG_c1 := ((isPolarColdPlasmaSolOn_def d univ _ _).mp hpol).2.1
  have hsw := isSimpleWaveSolOn_of_isAffineColdPlasmaSolOn_radialField (by omega) hF_c1 hG_c1 haff
  have hc_cinf : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ charTraj d (1 / (2 * (d : ℝ))) 1 t) :=
    contDiffOn_univ.mp ((contDiffOn_charTraj hd).comp
      ((contDiff_const (c := (1 / (2 * (d : ℝ)), (1 : ℝ)))).prodMk contDiff_id).contDiffOn
      fun t _ ↦ ⟨hg₀, mem_univ t⟩)
  have hG_c2 : ContDiffOn ℝ 2
      (Function.uncurry fun t (_ : ℝ) ↦ (charTraj d (1 / (2 * (d : ℝ))) 1 t).1)
      (univ ×ˢ Ici 0) :=
    (((contDiff_fst.comp hc_cinf).comp contDiff_fst).of_le (by simp)).contDiffOn
  have hep := isEulerPoissonSolOn_radialField uniqueDiffOn_univ convex_univ hpol hG_c2
  refine ⟨fun t _ ↦ (charTraj d (1 / (2 * (d : ℝ))) 1 t).2,
    fun t _ ↦ (charTraj d (1 / (2 * (d : ℝ))) 1 t).1,
    fun t x ↦ 1 - euclideanDiv (radialField (fun _ ↦ (charTraj d (1 / (2 * (d : ℝ))) 1 t).1)) x,
    fun t x ↦ radialPotential (fun _ ↦ (charTraj d (1 / (2 * (d : ℝ))) 1 t).1) x,
    hpol, haff, hcp, hsw, hep, ?_, ?_, hpos⟩
  · dsimp only; rw [charTraj_zero]; exact one_ne_zero
  · dsimp only; rw [charTraj_zero]; positivity

end

end Papers.arxiv_2201_11099
