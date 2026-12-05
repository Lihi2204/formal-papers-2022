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

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2201_11099.EulerPoissonSystem
public import Papers.arxiv_2201_11099.PeriodAsymptotics

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Analytic.Complexification.Neighborhood
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Real-Analyticity of the Period Function, Isolated Critical Points, and Turning-Point Selection

Proof that the energy- and amplitude-parametrized characteristic oscillation periods
`energyPeriod d` and `ampPeriod d` are real-analytic on `(0, ∞)` and `(0, 1 / d)` for `d ≥ 2`,
that `(ampPeriod d)'` has only finitely many zeros on any compact subinterval of `(0, 1 / d)`
when `d ≠ 4` (`\label{MT}` / Section 5 of Olga S. Rozanova, *On the behavior of multidimensional
radially symmetric solutions of the repulsive Euler-Poisson equations*, `arXiv:2201.11099v2`), and
existence of a positive turning-point radius `r₀ > 0` with `(ampPeriod d)'(G_+(r₀)) ≠ 0` for
non-simple-wave initial data.

## Main declarations

* `analyticOnNhd_potShape`, `analyticOnNhd_potXi`, `analyticOnNhd_potPsi`,
  `analyticOnNhd_deriv_potPsi`: real-analyticity of the potential shape factor `h_d(s)`, smooth
  coordinate `ξ_d(s)`, and inverse `ψ_d` with its derivative.
* `analyticOnNhd_energyPeriod`, `analyticOnNhd_ampPeriod`: real-analyticity of `energyPeriod d` on
  `(0, ∞)` and `ampPeriod d` on `(0, 1 / d)` for `2 ≤ d`.
* `finite_deriv_ampPeriod_eq_zero_on_Icc`, `exists_mem_Ioo_deriv_ampPeriod_ne_zero`: non-constancy
  and finiteness of critical points of `ampPeriod d` for `2 ≤ d`, `d ≠ 4`.
* `hasDerivWithinAt_charEnergy_init`, `exists_non_simpleWave_turning_point`: spatial derivative of
  `charEnergy` along Cauchy data `(G₀, F₀)` and turning-point selection for non-simple-wave data.

## Source correspondence

Corresponds to `Radial_EP_5.tex` (`arXiv:2201.11099v2`): Section 5 proof of Theorem `\label{MT}`
(analyticity and non-constancy of the period `T(G_+)` for `d ≥ 2`, `d ≠ 4`, lines 709–930).

## Formalization Notes

None.
-/

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2201_11099

public noncomputable section

/-! ### 1. Real-Analyticity of `potShape`, `potXi`, `potPsi`, and `deriv (potPsi d)` -/

private lemma analyticAt_rpow_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x₀ : E} (θ : ℝ) (hf : AnalyticAt ℝ f x₀) (hf0 : 0 < f x₀) :
    AnalyticAt ℝ (fun x ↦ f x ^ θ) x₀ := by
  refine ((((analyticAt_log hf0).comp hf).mul (analyticAt_const (v := θ))).rexp').congr ?_
  filter_upwards [hf.continuousAt.eventually (Ioi_mem_nhds hf0)] with x hx
  exact (Real.rpow_def_of_pos hx θ).symm

private lemma potShape_arg_pos' {s u : ℝ} (hs : 0 < s) (hu : u ∈ Icc 0 1) :
    0 < 1 + u * (s - 1) := by
  rw [show 1 + u * (s - 1) = (1 - u) + u * s by ring]
  rcases eq_or_lt_of_le hu.1 with rfl | h <;> nlinarith [hu.2]

/-- Real-analyticity of the normalized potential shape factor `potShape d` on `(0, ∞)`. -/
theorem analyticOnNhd_potShape (d : ℕ) : AnalyticOnNhd ℝ (potShape d) (Ioi 0) := by
  intro s₀ hs₀
  let Fℂ : ℂ × ℂ → ℂ := fun p ↦
    (1 - p.2) * (1 + ((d : ℂ) - 1) * ((1 + p.2 * (p.1 - 1)) ^ d)⁻¹)
  let K : Set ℂ := Complex.ofReal '' Icc (0 : ℝ) 1
  let φ : ℝ → ℂ := fun u ↦ ((projIcc (0 : ℝ) 1 zero_le_one u : ℝ) : ℂ)
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hφ : Continuous φ :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_projIcc)
  have hφK : ∀ u : ℝ, φ u ∈ K := fun u ↦ ⟨_, (projIcc (0 : ℝ) 1 zero_le_one u).2, rfl⟩
  have hf : ∀ y ∈ K, AnalyticAt ℂ Fℂ ((s₀ : ℂ), y) := by
    rintro y ⟨u, hu, rfl⟩
    have hne : ((1 + (u : ℂ) * ((s₀ : ℂ) - 1)) ^ d) ≠ 0 := by
      exact_mod_cast pow_ne_zero d (potShape_arg_pos' hs₀ hu).ne'
    have hlin : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ 1 + p.2 * (p.1 - 1)) ((s₀ : ℂ), (u : ℂ)) :=
      analyticAt_const.add (analyticAt_snd.mul (analyticAt_fst.sub analyticAt_const))
    exact (analyticAt_const.sub analyticAt_snd).mul
      (analyticAt_const.add (analyticAt_const.mul ((hlin.pow d).inv hne)))
  have hg : Integrable (fun _ : ℝ ↦ (1 : ℂ)) μ := integrableOn_const (measure_Ioc_lt_top.ne)
  have hℂ : AnalyticAt ℂ (fun q : ℂ ↦ ∫ u in Ioc (0 : ℝ) 1, (1 : ℂ) • Fℂ (q, φ u)) (s₀ : ℂ) :=
    TauCeti.analyticAt_integral_smul hK hφ hφK hf hg
  have hℝ : AnalyticAt ℝ
      (fun s : ℝ ↦ (2 / (d : ℝ)) *
        Complex.reCLM (∫ u in Ioc (0 : ℝ) 1, (1 : ℂ) • Fℂ ((s : ℂ), φ u))) s₀ :=
    analyticAt_const.mul
      ((Complex.reCLM.analyticAt _).comp
        ((hℂ.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt s₀)))
  refine hℝ.congr (eventually_of_mem (Ioi_mem_nhds hs₀) fun s hs ↦ ?_)
  dsimp only [Complex.ofRealCLM_apply, Complex.reCLM_apply]
  have hintegrand : ∀ u ∈ Ioc (0 : ℝ) 1,
      (1 : ℂ) • Fℂ ((s : ℂ), φ u) =
        (((1 - u) * (1 + ((d : ℝ) - 1) * (1 + u * (s - 1)) ^ (-(d : ℤ))) : ℝ) : ℂ) := by
    intro u hu
    have hu_eq : (projIcc (0 : ℝ) 1 zero_le_one u : ℝ) = u :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one (Ioc_subset_Icc_self hu))
    simp only [one_smul, Fℂ, φ, hu_eq]
    push_cast
    rw [zpow_neg, zpow_natCast]
  rw [setIntegral_congr_fun measurableSet_Ioc hintegrand, integral_complex_ofReal,
    Complex.ofReal_re, ← intervalIntegral.integral_of_le zero_le_one, potShape_def]

/-- Real-analyticity of the signed smooth coordinate `potXi d` on `(0, ∞)` for `1 ≤ d`. -/
theorem analyticOnNhd_potXi {d : ℕ} (hd : 1 ≤ d) : AnalyticOnNhd ℝ (potXi d) (Ioi 0) := by
  intro s hs
  have hrpow : AnalyticAt ℝ (fun x ↦ Real.sqrt (potShape d x)) s := by
    simpa only [Real.sqrt_eq_rpow] using
      analyticAt_rpow_of_pos (1 / 2 : ℝ) (analyticOnNhd_potShape d s hs) (potShape_pos hd hs)
  have hmul : AnalyticAt ℝ (fun x ↦ (x - 1) * Real.sqrt (potShape d x)) s :=
    (analyticAt_id.sub analyticAt_const).mul hrpow
  rw [show potXi d = fun x ↦ (x - 1) * Real.sqrt (potShape d x) from funext (potXi_def d)]
  exact hmul

/-- Global real-analyticity of the smooth inverse `potPsi d` on `ℝ` for `2 ≤ d`. -/
theorem analyticOnNhd_potPsi {d : ℕ} (hd : 2 ≤ d) : AnalyticOnNhd ℝ (potPsi d) univ := by
  have hd1 : 1 ≤ d := Nat.one_le_of_lt hd
  intro x₀ _
  have hs₀ : 0 < potPsi d x₀ := potPsi_pos hd x₀
  have hxi : AnalyticAt ℝ (potXi d) (potPsi d x₀) :=
    analyticOnNhd_potXi hd1 (potPsi d x₀) hs₀
  let f' := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ (potXi_deriv_pos hd1 hs₀).ne')
  have hf' : HasFDerivAt (potXi d) (f' : ℝ →L[ℝ] ℝ) (potPsi d x₀) :=
    hxi.differentiableAt.hasDerivAt
  have hstrict : HasStrictFDerivAt (potXi d) (f' : ℝ →L[ℝ] ℝ) (potPsi d x₀) :=
    hxi.hasStrictFDerivAt.congr_fderiv hf'.fderiv
  have hinv := hstrict.analyticAt_localInverse hxi
  rw [potXi_potPsi hd x₀] at hinv
  have hcont := hstrict.localInverse_continuousAt
  have hright := hstrict.eventually_right_inverse
  rw [potXi_potPsi hd x₀] at hcont hright
  have hpos_near : ∀ᶠ y in 𝓝 x₀,
      0 < hstrict.localInverse (potXi d) f' (potPsi d x₀) y := by
    have h0 : hstrict.localInverse (potXi d) f' (potPsi d x₀) x₀ = potPsi d x₀ := by
      simpa [potXi_potPsi hd x₀] using hstrict.localInverse_apply_image
    exact hcont.eventually (Ioi_mem_nhds (h0.symm ▸ hs₀))
  refine hinv.congr ?_
  filter_upwards [hright, hpos_near] with y hy1 hy2
  exact (existsUnique_potXi_eq hd y).unique ⟨hy2, hy1⟩ ⟨potPsi_pos hd y, potXi_potPsi hd y⟩

/-- Global real-analyticity of `deriv (potPsi d)` on `ℝ` for `2 ≤ d`. -/
theorem analyticOnNhd_deriv_potPsi {d : ℕ} (hd : 2 ≤ d) :
    AnalyticOnNhd ℝ (deriv (potPsi d)) univ :=
  (analyticOnNhd_potPsi hd).deriv

/-! ### 2. Real-Analyticity of `energyPeriod` and `ampPeriod` -/

/-- Real-analyticity of the energy-parametrized period `energyPeriod d` on `(0, ∞)` for
`2 ≤ d`. -/
theorem analyticOnNhd_energyPeriod {d : ℕ} (hd : 2 ≤ d) :
    AnalyticOnNhd ℝ (energyPeriod d) (Ioi 0) := by
  have hderiv_pi : AnalyticOnNhd ℝ (fun x : Fin 1 → ℝ ↦ deriv (potPsi d) (x 0)) univ := by
    intro x _
    have hcoord : AnalyticAt ℝ (fun y : Fin 1 → ℝ ↦ y 0) x :=
      analyticAt_pi_iff.mp (analyticAt_id (𝕜 := ℝ) (E := Fin 1 → ℝ) (z := x)) (0 : Fin 1)
    exact (analyticOnNhd_deriv_potPsi hd (x 0) (mem_univ _)).comp_of_eq hcoord rfl
  obtain ⟨W, hW_open, hW_real, -, Φℂ, hΦℂ, hΦℂ_eq, -⟩ :=
    hderiv_pi.exists_complexification isOpen_univ
  intro E₀ hE₀
  have hsqrt_re : AnalyticAt ℝ (fun x : Fin 1 → ℝ ↦ Real.sqrt (2 * x 0)) (fun _ ↦ E₀) := by
    have hcoord : AnalyticAt ℝ (fun y : Fin 1 → ℝ ↦ y 0) (fun _ : Fin 1 ↦ E₀) :=
      analyticAt_pi_iff.mp
        (analyticAt_id (𝕜 := ℝ) (E := Fin 1 → ℝ) (z := fun _ : Fin 1 ↦ E₀)) (0 : Fin 1)
    have h2x : AnalyticAt ℝ (fun x : Fin 1 → ℝ ↦ 2 * x 0) (fun _ ↦ E₀) :=
      analyticAt_const.mul hcoord
    have hpos : 0 < 2 * E₀ := mul_pos two_pos hE₀
    simpa only [Real.sqrt_eq_rpow] using analyticAt_rpow_of_pos (1 / 2 : ℝ) h2x hpos
  obtain ⟨r, hr, Rℂ, hRℂ, hRℂ_eq, -⟩ := hsqrt_re.exists_complexification
  let K : Set ℂ := Complex.ofReal '' Icc (-1 : ℝ) 1
  have hpi_le : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  let φ : ℝ → ℂ := fun θ ↦
    ((Real.sin (projIcc (-Real.pi / 2) (Real.pi / 2) hpi_le θ : ℝ) : ℝ) : ℂ)
  let μ : Measure ℝ := volume.restrict (Ioc (-Real.pi / 2) (Real.pi / 2))
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hφ : Continuous φ := Complex.continuous_ofReal.comp
    (Real.continuous_sin.comp (continuous_subtype_val.comp continuous_projIcc))
  have hφK : ∀ θ : ℝ, φ θ ∈ K := fun θ ↦
    ⟨_, ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩, rfl⟩
  let constPi : ℂ →L[ℂ] (Fin 1 → ℂ) :=
    ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℂ ℂ
  let f : ℂ × ℂ → ℂ := fun p ↦ Φℂ (fun _ ↦ Rℂ (constPi p.1) * p.2)
  have hf : ∀ y ∈ K, AnalyticAt ℂ f ((E₀ : ℂ), y) := by
    rintro y ⟨u, -, rfl⟩
    have hR_at : AnalyticAt ℂ (fun q : ℂ ↦ Rℂ (constPi q)) (E₀ : ℂ) :=
      (hRℂ _ (Metric.mem_ball_self hr)).comp (constPi.analyticAt (E₀ : ℂ))
    have hfst : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ p.1) ((E₀ : ℂ), (u : ℂ)) := analyticAt_fst
    have harg : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ (fun _ : Fin 1 ↦ Rℂ (constPi p.1) * p.2))
        ((E₀ : ℂ), (u : ℂ)) :=
      analyticAt_pi_iff.mpr fun _ ↦ (hR_at.comp_of_eq hfst rfl).mul analyticAt_snd
    have hR_val : Rℂ (constPi (E₀ : ℂ)) = (Real.sqrt (2 * E₀) : ℂ) :=
      hRℂ_eq (fun _ ↦ E₀) (Metric.mem_ball_self hr)
    have hmem : (fun _ : Fin 1 ↦ Rℂ (constPi (E₀ : ℂ)) * (u : ℂ)) ∈ W := by
      rw [hR_val, ← Complex.ofReal_mul]
      exact (hW_real (fun _ ↦ Real.sqrt (2 * E₀) * u)).mpr (mem_univ _)
    exact (hΦℂ _ hmem).comp harg
  have hg : Integrable (fun _ : ℝ ↦ (1 : ℂ)) μ := integrableOn_const (measure_Ioc_lt_top.ne)
  have hℂ : AnalyticAt ℂ
      (fun q : ℂ ↦ ∫ θ in Ioc (-Real.pi / 2) (Real.pi / 2), (1 : ℂ) • f (q, φ θ)) (E₀ : ℂ) :=
    TauCeti.analyticAt_integral_smul hK hφ hφK hf hg
  have hℝ : AnalyticAt ℝ
      (fun E : ℝ ↦ 2 * Complex.reCLM
        (∫ θ in Ioc (-Real.pi / 2) (Real.pi / 2), (1 : ℂ) • f ((E : ℂ), φ θ))) E₀ :=
    analyticAt_const.mul
      ((Complex.reCLM.analyticAt _).comp
        ((hℂ.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt E₀)))
  have hball_mem : {E : ℝ | (fun _ : Fin 1 ↦ E) ∈ Metric.ball (fun _ : Fin 1 ↦ E₀) r} ∈ 𝓝 E₀ :=
    ((continuous_pi fun _ : Fin 1 ↦ continuous_id).continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds _ hr))
  refine hℝ.congr
    (eventually_of_mem (Filter.inter_mem (Ioi_mem_nhds hE₀) hball_mem) fun E hE ↦ ?_)
  have hRE : Rℂ (constPi (E : ℂ)) = (Real.sqrt (2 * E) : ℂ) := hRℂ_eq (fun _ ↦ E) hE.2
  have hintegrand : ∀ θ ∈ Ioc (-Real.pi / 2) (Real.pi / 2),
      (1 : ℂ) • f ((E : ℂ), φ θ) =
        ((deriv (potPsi d) (Real.sqrt (2 * E) * Real.sin θ) : ℝ) : ℂ) := by
    intro θ hθ
    have hθ_eq : (projIcc (-Real.pi / 2) (Real.pi / 2) hpi_le θ : ℝ) = θ :=
      congrArg Subtype.val (projIcc_of_mem hpi_le (Ioc_subset_Icc_self hθ))
    simp only [one_smul, f, φ, hθ_eq, hRE]
    rw [← Complex.ofReal_mul]
    exact hΦℂ_eq (fun _ ↦ Real.sqrt (2 * E) * Real.sin θ) (mem_univ _)
  dsimp only [Complex.ofRealCLM_apply, Complex.reCLM_apply]
  rw [setIntegral_congr_fun measurableSet_Ioc hintegrand, integral_complex_ofReal,
    Complex.ofReal_re, ← intervalIntegral.integral_of_le hpi_le,
    ← energyPeriod_eq_integral_sin hd hE.1]

/-- Real-analyticity of the amplitude-parametrized period `ampPeriod d` on `(0, 1 / d)` for
`2 ≤ d`. -/
theorem analyticOnNhd_ampPeriod {d : ℕ} (hd : 2 ≤ d) :
    AnalyticOnNhd ℝ (ampPeriod d) (Ioo 0 (1 / (d : ℝ))) := by
  have hd1 : 1 ≤ d := Nat.one_le_of_lt hd
  intro Gp hGp
  have hnc_an : AnalyticAt ℝ (newtonCoord d) Gp := by
    have hlin : AnalyticAt ℝ (fun G : ℝ ↦ 1 - (d : ℝ) * G) Gp :=
      analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
    have hpos : 0 < 1 - (d : ℝ) * Gp := by
      have : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
      have h1 : (d : ℝ) * Gp < (d : ℝ) * (1 / (d : ℝ)) :=
        mul_lt_mul_of_pos_left hGp.2 this
      rw [mul_one_div_cancel this.ne'] at h1
      linarith
    rw [show newtonCoord d = fun G ↦ (1 - (d : ℝ) * G) ^ (-1 / (d : ℝ)) from
      funext (newtonCoord_def d)]
    exact analyticAt_rpow_of_pos (-1 / (d : ℝ)) hlin hpos
  have hs_pos : 0 < newtonCoord d Gp := newtonCoord_pos hd1 hGp.2
  have hpot_an : AnalyticAt ℝ (newtonPotential d) (newtonCoord d Gp) := by
    by_cases hd2 : d = 2
    · subst hd2
      have hfn : newtonPotential 2 =
          fun s : ℝ ↦ (s ^ 2 - 1) * (4 : ℝ)⁻¹ - (1 / 2) * Real.log s :=
        funext fun s ↦ by rw [newtonPotential_two, div_eq_mul_inv]
      rw [hfn]
      exact (((analyticAt_id.pow 2).sub analyticAt_const).mul analyticAt_const).sub
        (analyticAt_const.mul (analyticAt_log hs_pos))
    · have hfn : newtonPotential d = fun s : ℝ ↦
          (s ^ 2 - 1) * (2 * (d : ℝ))⁻¹ +
            (s ^ (2 - (d : ℤ)) - 1) * ((d : ℝ) * ((d : ℝ) - 2))⁻¹ :=
        funext fun s ↦ by rw [newtonPotential_of_ne_two hd2, div_eq_mul_inv, div_eq_mul_inv]
      rw [hfn]
      exact (((analyticAt_id.pow 2).sub analyticAt_const).mul analyticAt_const).add
        (((AnalyticAt.zpow (n := 2 - (d : ℤ)) analyticAt_id hs_pos.ne').sub
          analyticAt_const).mul analyticAt_const)
  have hE_an : AnalyticAt ℝ (fun G : ℝ ↦ charEnergy d G 0) Gp := by
    have hfn : (fun G : ℝ ↦ charEnergy d G 0) = fun G : ℝ ↦ newtonPotential d (newtonCoord d G) :=
      funext fun G ↦ by simp [charEnergy_def]
    rw [hfn]
    exact hpot_an.comp hnc_an
  have hE_pos : 0 < charEnergy d Gp 0 :=
    charEnergy_pos_of_ne_zero hd1 hGp.2 fun h ↦ hGp.1.ne' (congrArg Prod.fst h)
  have hcomp : AnalyticAt ℝ (fun G ↦ energyPeriod d (charEnergy d G 0)) Gp :=
    AnalyticAt.comp (f := fun G ↦ charEnergy d G 0) (g := energyPeriod d)
      (analyticOnNhd_energyPeriod hd (charEnergy d Gp 0) hE_pos) hE_an
  exact hcomp.congr (eventually_of_mem (isOpen_Ioo.mem_nhds hGp) fun G hG ↦
    (ampPeriod_eq_energyPeriod hd hG.2).symm)

/-! ### 3. Non-Constancy and Finitely Many Critical Points for `d ≠ 4` -/

private lemma tendsto_ampPeriod_zero {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (ampPeriod d) (𝓝[>] 0) (𝓝 (2 * Real.pi)) := by
  let c : ℝ := ((d : ℝ) - 1) * ((d : ℝ) - 4) / 24
  have hsq : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      |>.trans_eq (by norm_num)
  have hlin : Tendsto (fun ε : ℝ ↦ 2 * Real.pi * (1 + c * ε ^ 2)) (𝓝[>] 0) (𝓝 (2 * Real.pi)) := by
    simpa using (tendsto_const_nhds (x := 2 * Real.pi)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := c)).mul hsq))
  have hdiff : Tendsto (fun ε : ℝ ↦ ampPeriod d ε - 2 * Real.pi * (1 + c * ε ^ 2))
      (𝓝[>] 0) (𝓝 0) :=
    (ampPeriod_asymptotic hd).tendsto_zero_of_tendsto hsq
  simpa using hdiff.add hlin

private lemma exists_deriv_ampPeriod_ne_zero {d : ℕ} (hd : 2 ≤ d) (hd4 : d ≠ 4) :
    ∃ Gp ∈ Ioo 0 (1 / (d : ℝ)), deriv (ampPeriod d) Gp ≠ 0 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  by_contra hall
  push Not at hall
  have hdiff : ∀ Gp ∈ Ioo 0 (1 / (d : ℝ)), DifferentiableAt ℝ (ampPeriod d) Gp := fun Gp hGp ↦
    (analyticOnNhd_ampPeriod hd Gp hGp).differentiableAt
  have hconst : ∀ x ∈ Ioo 0 (1 / (d : ℝ)), ∀ y ∈ Ioo 0 (1 / (d : ℝ)),
      ampPeriod d x = ampPeriod d y := fun x hx y hy ↦ by
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · have hsub : Icc x y ⊆ Ioo 0 (1 / (d : ℝ)) :=
        fun z hz ↦ ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2⟩
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (ampPeriod d) (deriv (ampPeriod d)) hxy
        (fun z hz ↦ (hdiff z (hsub hz)).continuousAt.continuousWithinAt)
        (fun z hz ↦ (hdiff z (hsub (Ioo_subset_Icc_self hz))).hasDerivAt)
      have hξ0 : deriv (ampPeriod d) ξ = 0 := hall ξ (hsub (Ioo_subset_Icc_self hξ))
      rw [hξ0] at hslope
      exact (sub_eq_zero.mp
        ((div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hxy.ne'))).symm
    · rfl
    · have hsub : Icc y x ⊆ Ioo 0 (1 / (d : ℝ)) :=
        fun z hz ↦ ⟨hy.1.trans_le hz.1, hz.2.trans_lt hx.2⟩
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (ampPeriod d) (deriv (ampPeriod d)) hyx
        (fun z hz ↦ (hdiff z (hsub hz)).continuousAt.continuousWithinAt)
        (fun z hz ↦ (hdiff z (hsub (Ioo_subset_Icc_self hz))).hasDerivAt)
      have hξ0 : deriv (ampPeriod d) ξ = 0 := hall ξ (hsub (Ioo_subset_Icc_self hξ))
      rw [hξ0] at hslope
      exact sub_eq_zero.mp
        ((div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hyx.ne'))
  let p₀ : ℝ := 1 / (2 * (d : ℝ))
  have hp₀ : p₀ ∈ Ioo 0 (1 / (d : ℝ)) := by
    refine ⟨by positivity, ?_⟩
    exact one_div_lt_one_div_of_lt hd_pos (by linarith)
  have hC0 : ampPeriod d p₀ = 2 * Real.pi := by
    have hev : (fun _ : ℝ ↦ ampPeriod d p₀) =ᶠ[𝓝[>] 0] ampPeriod d :=
      eventually_of_mem (Ioo_mem_nhdsGT (one_div_pos.mpr hd_pos)) fun Gp hGp ↦
        hconst p₀ hp₀ Gp hGp
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev) (tendsto_ampPeriod_zero hd)
  have hC1 : ampPeriod d p₀ = Real.pi * Real.sqrt d := by
    have hev : (fun _ : ℝ ↦ ampPeriod d p₀) =ᶠ[𝓝[<] (1 / (d : ℝ))] ampPeriod d :=
      eventually_of_mem (Ioo_mem_nhdsLT (one_div_pos.mpr hd_pos)) fun Gp hGp ↦
        hconst p₀ hp₀ Gp hGp
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev) (tendsto_ampPeriod_inv_dim hd)
  have hsqrt : Real.sqrt d = 2 := by
    nlinarith [Real.pi_pos, hC0, hC1]
  have hd_eq : (d : ℝ) = 4 := by
    calc (d : ℝ) = Real.sqrt d ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg d)).symm
      _ = 4 := by rw [hsqrt]; norm_num
  exact hd4 (by exact_mod_cast hd_eq)

/-- On any compact `[a, b] ⊆ (0, 1 / d)`, `deriv (ampPeriod d)` has finitely many zeros when
`2 ≤ d` and `d ≠ 4`. -/
theorem finite_deriv_ampPeriod_eq_zero_on_Icc {d : ℕ} (hd : 2 ≤ d) (hd4 : d ≠ 4) {a b : ℝ}
    (ha : 0 < a) (hb : b < 1 / (d : ℝ)) :
    {Gp ∈ Icc a b | deriv (ampPeriod d) Gp = 0}.Finite := by
  obtain ⟨Gp₀, hGp₀, hne⟩ := exists_deriv_ampPeriod_ne_zero hd hd4
  exact (analyticOnNhd_ampPeriod hd).deriv.finite_setOf_mem_and_eq_zero_of_isCompact
    isPreconnected_Ioo hGp₀ hne isCompact_Icc fun _ hx ↦ ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩

/-- Every nonempty open subinterval `(a, b) ⊆ (0, 1 / d)` contains a point where
`deriv (ampPeriod d) Gp ≠ 0` when `2 ≤ d` and `d ≠ 4`. -/
theorem exists_mem_Ioo_deriv_ampPeriod_ne_zero {d : ℕ} (hd : 2 ≤ d) (hd4 : d ≠ 4) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1 / (d : ℝ)) :
    ∃ Gp ∈ Ioo a b, deriv (ampPeriod d) Gp ≠ 0 := by
  obtain ⟨Gp₀, hGp₀, hne⟩ := exists_deriv_ampPeriod_ne_zero hd hd4
  by_contra hzero
  push Not at hzero
  let c : ℝ := (a + b) / 2
  have hc_mem : c ∈ Ioo a b := by dsimp [c]; exact ⟨by linarith, by linarith⟩
  have hsub : Ioo a b ⊆ Ioo 0 (1 / (d : ℝ)) :=
    fun _ hx ↦ ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩
  have hfreq : ∃ᶠ z in 𝓝[≠] c, deriv (ampPeriod d) z = 0 :=
    (eventually_of_mem (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hc_mem)) hzero).frequently
  have heq : EqOn (deriv (ampPeriod d)) (fun _ ↦ 0) (Ioo 0 (1 / (d : ℝ))) :=
    (analyticOnNhd_ampPeriod hd).deriv.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
      isPreconnected_Ioo (hsub hc_mem) hfreq
  exact hne (heq hGp₀)

/-! ### 4. Energy Derivative and Turning-Point Selection for Non-Simple-Wave Data -/

/-- Spatial half-line derivative of `charEnergy d (G₀ ρ) (F₀ ρ)` along `C¹([0, ∞))` data
`(F₀, G₀)` in terms of `simpleWaveInitDet`. -/
theorem hasDerivWithinAt_charEnergy_init {d : ℕ} (hd : 1 ≤ d) {F₀ G₀ : ℝ → ℝ}
    (hF₀ : ContDiffOn ℝ 1 F₀ (Ici 0)) (hG₀ : ContDiffOn ℝ 1 G₀ (Ici 0)) {r : ℝ} (hr : 0 ≤ r)
    (hGr : G₀ r < 1 / (d : ℝ)) :
    HasDerivWithinAt (fun ρ ↦ charEnergy d (G₀ ρ) (F₀ ρ))
      ((newtonCoord d (G₀ r) ^ 2 / (1 - (d : ℝ) * G₀ r)) * simpleWaveInitDet d F₀ G₀ r)
      (Ici 0) r := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hp : 0 < 1 - (d : ℝ) * G₀ r := by
    rw [lt_div_iff₀ hd_pos, mul_comm] at hGr
    linarith
  have hF_d : HasDerivWithinAt F₀ (derivWithin F₀ (Ici 0) r) (Ici 0) r := by
    have h := (hF₀.differentiableOn one_ne_zero r hr).hasDerivWithinAt
    rwa [← h.derivWithin (uniqueDiffOn_Ici 0 r hr)]
  have hG_d : HasDerivWithinAt G₀ (derivWithin G₀ (Ici 0) r) (Ici 0) r := by
    have h := (hG₀.differentiableOn one_ne_zero r hr).hasDerivWithinAt
    rwa [← h.derivWithin (uniqueDiffOn_Ici 0 r hr)]
  let s₀ : ℝ := newtonCoord d (G₀ r)
  have hs₀ : 0 < s₀ := newtonCoord_pos hd hGr
  have hs_d : HasDerivWithinAt (fun ρ ↦ newtonCoord d (G₀ ρ))
      (s₀ / (1 - (d : ℝ) * G₀ r) * derivWithin G₀ (Ici 0) r) (Ici 0) r := by
    have h1d : HasDerivWithinAt (fun ρ ↦ 1 - (d : ℝ) * G₀ ρ)
        (-(d : ℝ) * derivWithin G₀ (Ici 0) r) (Ici 0) r :=
      ((hasDerivWithinAt_const r (Ici 0) (1 : ℝ)).sub (hG_d.const_mul (d : ℝ))).congr_deriv
        (by ring)
    refine ((h1d.rpow_const (p := -1 / (d : ℝ)) (Or.inl hp.ne')).congr_deriv ?_).congr
      (fun ρ _ ↦ by rw [newtonCoord_def]) (by rw [newtonCoord_def])
    have hmul : (1 - (d : ℝ) * G₀ r) ^ (-1 / (d : ℝ) - 1) * (1 - (d : ℝ) * G₀ r) = s₀ := by
      dsimp [s₀]
      rw [newtonCoord_def, ← Real.rpow_add_one hp.ne', sub_add_cancel]
    calc (-(d : ℝ) * derivWithin G₀ (Ici 0) r) * (-1 / (d : ℝ)) *
          (1 - (d : ℝ) * G₀ r) ^ (-1 / (d : ℝ) - 1)
        = (1 - (d : ℝ) * G₀ r) ^ (-1 / (d : ℝ) - 1) * derivWithin G₀ (Ici 0) r := by
            field_simp [hd_ne]
      _ = (s₀ / (1 - (d : ℝ) * G₀ r)) * derivWithin G₀ (Ici 0) r := by
            rw [← hmul]; field_simp [hp.ne']
  have hkin_d : HasDerivWithinAt (fun ρ ↦ (1 / 2 : ℝ) * (F₀ ρ * newtonCoord d (G₀ ρ)) ^ 2)
      (s₀ ^ 2 * F₀ r * derivWithin F₀ (Ici 0) r +
        (s₀ ^ 2 / (1 - (d : ℝ) * G₀ r)) * F₀ r ^ 2 * derivWithin G₀ (Ici 0) r) (Ici 0) r := by
    have hprod := hF_d.mul hs_d
    refine ((((hprod.pow 2).const_mul (1 / 2 : ℝ))).congr_deriv ?_)
    change (1 / 2 : ℝ) * (2 * (F₀ r * s₀) ^ (2 - 1) *
        (derivWithin F₀ (Ici 0) r * s₀ +
          F₀ r * (s₀ / (1 - (d : ℝ) * G₀ r) * derivWithin G₀ (Ici 0) r))) = _
    field_simp [hp.ne']; ring
  have hforce : newtonForceNeg d s₀ = s₀ * G₀ r := by
    have hinv := invNewtonCoord_newtonCoord hd hGr
    rw [invNewtonCoord_def] at hinv
    have hsz : s₀ ^ (-(d : ℤ)) = 1 - (d : ℝ) * G₀ r := by
      dsimp [s₀]
      field_simp [hd_ne] at hinv
      linarith
    have hz : s₀ ^ (1 - (d : ℤ)) = s₀ * s₀ ^ (-(d : ℤ)) := by
      rw [← zpow_one_add₀ hs₀.ne', show (1 : ℤ) + -(d : ℤ) = 1 - (d : ℤ) by ring]
    rw [newtonForceNeg_def, hz, hsz]
    field_simp [hd_ne]; ring
  have hpot_d : HasDerivWithinAt (fun ρ ↦ newtonPotential d (newtonCoord d (G₀ ρ)))
      ((s₀ ^ 2 / (1 - (d : ℝ) * G₀ r)) * G₀ r * derivWithin G₀ (Ici 0) r) (Ici 0) r := by
    refine ((hasDerivAt_newtonPotential hd hs₀).comp_hasDerivWithinAt r hs_d).congr_deriv ?_
    rw [hforce]
    ring
  refine ((hkin_d.add hpot_d).congr
    (fun ρ _ ↦ by dsimp only [Pi.add_apply]; rw [charEnergy_def])
    (by dsimp only [Pi.add_apply]; rw [charEnergy_def])).congr_deriv ?_
  rw [simpleWaveInitDet_def]
  field_simp [hp.ne']
  ring

/-- **Turning-point selector for non-simple-wave initial data**: if `(F₀, G₀)` satisfies
`IsInitialData d F₀ G₀` and `¬ IsSimpleWaveInitData d F₀ G₀` (`2 ≤ d`, `d ≠ 4`), there exists a
positive radius `r₀ > 0` where `(G₀ r₀, F₀ r₀) ≠ (0, 0)`, `ampPeriod d` is differentiable at
`G_+ = charRootPos d (G₀ r₀) (F₀ r₀)` with `(ampPeriod d)'(G_+) ≠ 0`, and the non-collinearity
determinant `(r₀ * F₀'(r₀)) * F₀(r₀)(1 - d G₀(r₀)) + (r₀ * G₀'(r₀)) * (F₀(r₀)^2 + G₀(r₀))` is
nonzero. -/
theorem exists_non_simpleWave_turning_point {d : ℕ} (hd : 2 ≤ d) (hd4 : d ≠ 4) {F₀ G₀ : ℝ → ℝ}
    (hinit : IsInitialData d F₀ G₀) (hnsw : ¬ IsSimpleWaveInitData d F₀ G₀) :
    ∃ r₀ > (0 : ℝ), (G₀ r₀, F₀ r₀) ≠ (0, 0) ∧
      deriv (ampPeriod d) (charRootPos d (G₀ r₀) (F₀ r₀)) ≠ 0 ∧
      HasDerivAt (ampPeriod d) (deriv (ampPeriod d) (charRootPos d (G₀ r₀) (F₀ r₀)))
        (charRootPos d (G₀ r₀) (F₀ r₀)) ∧
      (r₀ * derivWithin F₀ (Ici 0) r₀) * (F₀ r₀ * (1 - (d : ℝ) * G₀ r₀)) +
        (r₀ * derivWithin G₀ (Ici 0) r₀) * (F₀ r₀ ^ 2 + G₀ r₀) ≠ 0 := by
  have hd1 : 1 ≤ d := Nat.one_le_of_lt hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  rw [isInitialData_def] at hinit
  rcases hinit with ⟨hF₀_2, hG₀_2, hn₀⟩
  have hF₀ : ContDiffOn ℝ 1 F₀ (Ici 0) := hF₀_2.of_le (by norm_num)
  have hG₀ : ContDiffOn ℝ 1 G₀ (Ici 0) := hG₀_2.of_le (by norm_num)
  have hG_lt : ∀ r ≥ 0, G₀ r < 1 / (d : ℝ) := by
    refine lt_inv_dim_of_pos_density_profile hd1 hG₀ fun r hr ↦ ?_
    simpa only [radialDensityProfile_def, radialDivProfile_def] using hn₀ r hr
  have hdet_cont : ContinuousOn (simpleWaveInitDet d F₀ G₀) (Ici 0) := by
    have hFn : ContinuousOn (derivWithin F₀ (Ici 0)) (Ici 0) :=
      hF₀.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
    have hGn : ContinuousOn (derivWithin G₀ (Ici 0)) (Ici 0) :=
      hG₀.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
    have hfn : simpleWaveInitDet d F₀ G₀ = fun r ↦
        F₀ r * (1 - (d : ℝ) * G₀ r) * derivWithin F₀ (Ici 0) r +
          (F₀ r ^ 2 + G₀ r) * derivWithin G₀ (Ici 0) r := funext (simpleWaveInitDet_def d F₀ G₀)
    rw [hfn]
    exact ((hF₀.continuousOn.mul (continuousOn_const.sub (continuousOn_const.mul
      hG₀.continuousOn))).mul hFn).add
      (((hF₀.continuousOn.pow 2).add hG₀.continuousOn).mul hGn)
  have hnot : ∃ r₁ ≥ 0, simpleWaveInitDet d F₀ G₀ r₁ ≠ 0 := by
    by_contra h0
    push Not at h0
    rw [isSimpleWaveInitData_def] at hnsw
    exact hnsw h0
  obtain ⟨r₁, hr₁, hdet₁⟩ := hnot
  obtain ⟨δ, hδ, hδ_ne⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hdet_cont r₁ hr₁).tendsto (isOpen_ne.mem_nhds hdet₁))
  let a : ℝ := r₁ + δ / 4
  let b : ℝ := r₁ + δ / 2
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a, b]; linarith
  have hdet_ab : ∀ r ∈ Icc a b, simpleWaveInitDet d F₀ G₀ r ≠ 0 := fun r hr ↦ by
    have hr_nn : r ∈ Ici (0 : ℝ) := ha_pos.le.trans hr.1
    have hdist : dist r r₁ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by dsimp [a] at hr; linarith [hr.1])]
      dsimp [b] at hr; linarith [hr.2]
    exact hδ_ne ⟨hdist, hr_nn⟩
  let E_init : ℝ → ℝ := fun r ↦ charEnergy d (G₀ r) (F₀ r)
  have hE_cont : ContinuousOn E_init (Icc a b) := by
    have hsub : Set.MapsTo (fun r : ℝ ↦ (G₀ r, F₀ r)) (Icc a b) {p : ℝ × ℝ | p.1 < 1 / (d : ℝ)} :=
      fun r hr ↦ hG_lt r (ha_pos.le.trans hr.1)
    have hG_ab : ContinuousOn G₀ (Icc a b) :=
      hG₀.continuousOn.mono fun (_ : ℝ) (hr : _ ∈ Icc a b) ↦ ha_pos.le.trans hr.1
    have hF_ab : ContinuousOn F₀ (Icc a b) :=
      hF₀.continuousOn.mono fun (_ : ℝ) (hr : _ ∈ Icc a b) ↦ ha_pos.le.trans hr.1
    exact (continuousOn_charEnergy hd1).comp (hG_ab.prodMk hF_ab) hsub
  have hE_deriv : ∀ r ∈ Ioo a b, HasDerivAt E_init
      ((newtonCoord d (G₀ r) ^ 2 / (1 - (d : ℝ) * G₀ r)) * simpleWaveInitDet d F₀ G₀ r) r :=
    fun r hr ↦ by
      have hr_pos : 0 < r := ha_pos.trans hr.1
      exact (hasDerivWithinAt_charEnergy_init hd1 hF₀ hG₀ hr_pos.le
        (hG_lt r hr_pos.le)).hasDerivAt (Ici_mem_nhds hr_pos)
  have hE_ne : E_init a ≠ E_init b := by
    intro hEq
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope E_init _ hab hE_cont hE_deriv
    have hpre : newtonCoord d (G₀ ξ) ^ 2 / (1 - (d : ℝ) * G₀ ξ) ≠ 0 := by
      have hξ_nn : 0 ≤ ξ := ha_pos.le.trans hξ.1.le
      have hGξ := hG_lt ξ hξ_nn
      have hp : 0 < 1 - (d : ℝ) * G₀ ξ := by
        rw [lt_div_iff₀ hd_pos, mul_comm] at hGξ; linarith
      exact div_ne_zero (pow_ne_zero 2 (newtonCoord_pos hd1 hGξ).ne') hp.ne'
    have h0 : (newtonCoord d (G₀ ξ) ^ 2 / (1 - (d : ℝ) * G₀ ξ)) *
        simpleWaveInitDet d F₀ G₀ ξ = 0 := by
      rw [hslope, hEq, sub_self, zero_div]
    exact hdet_ab ξ (Ioo_subset_Icc_self hξ) ((mul_eq_zero.mp h0).resolve_left hpre)
  let E_lo : ℝ := min (E_init a) (E_init b)
  let E_hi : ℝ := max (E_init a) (E_init b)
  have hE_lo_nn : 0 ≤ E_lo := le_min
    (charEnergy_nonneg hd1 (hG_lt a ha_pos.le) (F₀ a))
    (charEnergy_nonneg hd1 (hG_lt b (ha_pos.trans hab).le) (F₀ b))
  have hE_lohi : E_lo < E_hi := by
    rcases lt_or_gt_of_ne hE_ne with h | h
    · simpa [E_lo, E_hi, min_eq_left h.le, max_eq_right h.le] using h
    · simpa [E_lo, E_hi, min_eq_right h.le, max_eq_left h.le] using h
  have hE_hi_pos : 0 < E_hi := lt_of_le_of_lt hE_lo_nn hE_lohi
  let Gp_lo : ℝ := if h : 0 < E_lo then invNewtonCoord d (newtonRootPos d E_lo) else 0
  let Gp_hi : ℝ := invNewtonCoord d (newtonRootPos d E_hi)
  have hGp_lo_nn : 0 ≤ Gp_lo := by
    dsimp [Gp_lo]
    split_ifs with h
    · have h1 : 1 < newtonRootPos d E_lo := (newtonRootPos_spec hd h).1
      rw [← invNewtonCoord_one d]
      exact (strictMonoOn_invNewtonCoord hd1 zero_lt_one (zero_lt_one.trans h1) h1).le
    · exact le_rfl
  have hGp_hi_lt : Gp_hi < 1 / (d : ℝ) :=
    invNewtonCoord_lt_inv_dim hd1 (zero_lt_one.trans (newtonRootPos_spec hd hE_hi_pos).1)
  have hGp_lt : Gp_lo < Gp_hi := by
    dsimp [Gp_lo, Gp_hi]
    split_ifs with h
    · have hs1 := (newtonRootPos_spec hd h).1
      have hs2 := (newtonRootPos_spec hd hE_hi_pos).1
      have hlt_s : newtonRootPos d E_lo < newtonRootPos d E_hi := by
        by_contra hge
        push Not at hge
        have hmono := (strictMonoOn_newtonPotential_Ici hd1).monotoneOn hs2.le hs1.le hge
        rw [(newtonRootPos_spec hd h).2, (newtonRootPos_spec hd hE_hi_pos).2] at hmono
        linarith
      exact strictMonoOn_invNewtonCoord hd1 (zero_lt_one.trans hs1) (zero_lt_one.trans hs2) hlt_s
    · have hs2 := (newtonRootPos_spec hd hE_hi_pos).1
      rw [← invNewtonCoord_one d]
      exact strictMonoOn_invNewtonCoord hd1 zero_lt_one (zero_lt_one.trans hs2) hs2
  have hGp_lo_lt : Gp_lo < 1 / (d : ℝ) := hGp_lt.trans hGp_hi_lt
  have hE_Gp_lo : charEnergy d Gp_lo 0 = E_lo := by
    dsimp [Gp_lo]
    split_ifs with h
    · have hs := zero_lt_one.trans (newtonRootPos_spec hd h).1
      rw [charEnergy_def, zero_mul, zero_pow two_ne_zero, mul_zero, zero_add,
        newtonCoord_invNewtonCoord hd1 hs, (newtonRootPos_spec hd h).2]
    · have h0 : E_lo = 0 := le_antisymm (not_lt.mp h) hE_lo_nn
      rw [h0, charEnergy_zero]
  have hE_Gp_hi : charEnergy d Gp_hi 0 = E_hi := by
    have hs := zero_lt_one.trans (newtonRootPos_spec hd hE_hi_pos).1
    rw [charEnergy_def, zero_mul, zero_pow two_ne_zero, mul_zero, zero_add,
      newtonCoord_invNewtonCoord hd1 hs, (newtonRootPos_spec hd hE_hi_pos).2]
  obtain ⟨Gp₀, hGp₀_mem, hGp₀_deriv⟩ :=
    exists_mem_Ioo_deriv_ampPeriod_ne_zero hd hd4 hGp_lo_nn hGp_lt hGp_hi_lt.le
  have hGp₀_pos : 0 < Gp₀ := hGp_lo_nn.trans_lt hGp₀_mem.1
  have hGp₀_lt : Gp₀ < 1 / (d : ℝ) := hGp₀_mem.2.trans hGp_hi_lt
  have hE_between : E_lo < charEnergy d Gp₀ 0 ∧ charEnergy d Gp₀ 0 < E_hi := by
    have hnc1 : 1 ≤ newtonCoord d Gp_lo := by
      rw [← newtonCoord_zero d]
      exact (strictMonoOn_newtonCoord hd1).monotoneOn
        (one_div_pos.mpr hd_pos) hGp_lo_lt hGp_lo_nn
    have hnc_lo : newtonCoord d Gp_lo < newtonCoord d Gp₀ :=
      strictMonoOn_newtonCoord hd1 hGp_lo_lt hGp₀_lt hGp₀_mem.1
    have hnc_hi : newtonCoord d Gp₀ < newtonCoord d Gp_hi :=
      strictMonoOn_newtonCoord hd1 hGp₀_lt hGp_hi_lt hGp₀_mem.2
    have hpot_lo : newtonPotential d (newtonCoord d Gp_lo) <
        newtonPotential d (newtonCoord d Gp₀) :=
      strictMonoOn_newtonPotential_Ici hd1 hnc1 (hnc1.trans hnc_lo.le) hnc_lo
    have hpot_hi : newtonPotential d (newtonCoord d Gp₀) <
        newtonPotential d (newtonCoord d Gp_hi) :=
      strictMonoOn_newtonPotential_Ici hd1 (hnc1.trans hnc_lo.le)
        (hnc1.trans (hnc_lo.trans hnc_hi).le) hnc_hi
    have hE_simp : ∀ G, charEnergy d G 0 = newtonPotential d (newtonCoord d G) := fun G ↦ by
      simp [charEnergy_def]
    rw [← hE_Gp_lo, ← hE_Gp_hi, hE_simp Gp_lo, hE_simp Gp₀, hE_simp Gp_hi]
    exact ⟨hpot_lo, hpot_hi⟩
  have hmem_uIcc : charEnergy d Gp₀ 0 ∈ uIcc (E_init a) (E_init b) :=
    ⟨hE_between.1.le, hE_between.2.le⟩
  obtain ⟨r₀, hr₀_uIcc, hr₀_E⟩ :=
    intermediate_value_uIcc (by rwa [uIcc_of_le hab.le]) hmem_uIcc
  have hr₀_mem : r₀ ∈ Icc a b := by rwa [uIcc_of_le hab.le] at hr₀_uIcc
  have hr₀_pos : 0 < r₀ := ha_pos.trans_le hr₀_mem.1
  have hr₀_G : G₀ r₀ < 1 / (d : ℝ) := hG_lt r₀ hr₀_pos.le
  have hGp₀_E_pos : 0 < charEnergy d Gp₀ 0 :=
    charEnergy_pos_of_ne_zero hd1 hGp₀_lt fun h ↦ hGp₀_pos.ne' (congrArg Prod.fst h)
  have hne : (G₀ r₀, F₀ r₀) ≠ (0, 0) := fun h ↦ by
    rcases Prod.mk.inj h with ⟨hG0, hF0⟩
    have h0 : E_init r₀ = 0 := by simp [E_init, hG0, hF0]
    linarith [h0, hr₀_E, hGp₀_E_pos]
  have hroot : charRootPos d (G₀ r₀) (F₀ r₀) = Gp₀ := by
    have hiff := (charEnergy_zero_snd_eq_iff hd hr₀_G hne hGp₀_lt).mp hr₀_E.symm
    have hneg := (charRootNeg_spec hd hr₀_G hne).1
    exact (hiff.resolve_left fun h ↦ by linarith).symm
  have hT'_hasDeriv : HasDerivAt (ampPeriod d)
      (deriv (ampPeriod d) (charRootPos d (G₀ r₀) (F₀ r₀))) (charRootPos d (G₀ r₀) (F₀ r₀)) := by
    rw [hroot]
    exact (analyticOnNhd_ampPeriod hd Gp₀ ⟨hGp₀_pos, hGp₀_lt⟩).differentiableAt.hasDerivAt
  refine ⟨r₀, hr₀_pos, hne, by rwa [hroot], hT'_hasDeriv, ?_⟩
  have hfac : (r₀ * derivWithin F₀ (Ici 0) r₀) * (F₀ r₀ * (1 - (d : ℝ) * G₀ r₀)) +
      (r₀ * derivWithin G₀ (Ici 0) r₀) * (F₀ r₀ ^ 2 + G₀ r₀) =
      r₀ * simpleWaveInitDet d F₀ G₀ r₀ := by
    rw [simpleWaveInitDet_def]; ring
  rw [hfac]
  exact mul_ne_zero hr₀_pos.ne' (hdet_ab r₀ hr₀_mem)

end

end Papers.arxiv_2201_11099
