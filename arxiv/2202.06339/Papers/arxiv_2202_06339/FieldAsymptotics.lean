module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Douglas Wright, "A simple model of
   radiating solitary waves", arXiv:2202.06339, https://arxiv.org/abs/2202.06339. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_06339.AmplitudeAsymptotics
public import Papers.arxiv_2202_06339.MovingFrameProfile
public import Papers.arxiv_2202_06339.ProfileSpectra

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Moving-Frame Radiation Asymptotics and Canonical Profile Specializations

This module combines the long-time solitary-wave amplitude asymptotics
(`Papers.arxiv_2202_06339.AmplitudeAsymptotics`), the moving-frame Duhamel transfer engine and
asymptotic spatial profile analysis (`Papers.arxiv_2202_06339.MovingFrameProfile`), and the
Section 5 solitary-wave profile spectra (`Papers.arxiv_2202_06339.ProfileSpectra`) to establish
Theorem 4.2 (, `\eqref{third}` and `\eqref{fourth}`) and the explicit decay-rate
specializations in J. Douglas Wright, "A simple model of radiating solitary waves"
(`arXiv:2202.06339v1`), proved under standard Lean axioms.

## Main declarations

- **Stationary-frame solution transfer (Corollary 4.1)**:
  `Papers.arxiv_2202_06339.tendsto_cexp_neg_mul_isModelSolution_atTop`.
- **Moving-frame radiation asymptotics (Theorem 4.2 )**:
  `Papers.arxiv_2202_06339.exists_movingFrame_zero_init_asymptotics`,
  `Papers.arxiv_2202_06339.exists_isModelSolution_movingFrame_asymptotics`,
  `Papers.arxiv_2202_06339.exists_movingFrame_core_approx`.
- **Section 5 canonical solitary-wave profile specializations**:
  `Papers.arxiv_2202_06339.exists_sech_amplitude_asymptotics`,
  `Papers.arxiv_2202_06339.exists_gaussianProfile_amplitude_asymptotics`,
  `Papers.arxiv_2202_06339.exists_peakonProfile_amplitude_asymptotics`,
  `Papers.arxiv_2202_06339.exists_tentKernel_amplitude_asymptotics`,
  `Papers.arxiv_2202_06339.exists_tentKernel_zero_damping_even_pi`.

## Source correspondence

- `simplestmodel.tex` (`arXiv:2202.06339v1`):
  - Section 4 (`lines 642–652`), Corollary 4.1:
    `tendsto_cexp_neg_mul_isModelSolution_atTop`.
  - Section 4 (`lines 684–699`), Theorem 4.2 (, `\eqref{third}`, `\eqref{fourth}`):
    `exists_movingFrame_zero_init_asymptotics`,
    `exists_isModelSolution_movingFrame_asymptotics`.
  - Section 4 (`lines 724–738`): `exists_movingFrame_core_approx`.
  - Section 5 (`lines 780–816`), Subsections 5.1–5.4:
    `exists_sech_amplitude_asymptotics`, `exists_gaussianProfile_amplitude_asymptotics`,
    `exists_peakonProfile_amplitude_asymptotics`, `exists_tentKernel_amplitude_asymptotics`,
    `exists_tentKernel_zero_damping_even_pi`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2202_06339

open Filter MeasureTheory Metric Set Topology

/-! ### 1. Stationary-Frame Solution Transfer (Corollary 4.1) -/

/-- Almost-everywhere stationary-frame asymptotic limit for any global solution `(ψ, a)`
satisfying `IsModelSolution` with `ψ 0 = hψ₀_l2.toLp ψ₀` and `a 0 = a₀`: at every `t : ℝ`,
`ψ t` agrees almost everywhere with `spacetimeField`, whose `exp (-i ω t)`-modulated values
converge pointwise as `t → +∞`. -/
theorem tendsto_cexp_neg_mul_isModelSolution_atTop {ρ : ℝ} (hρ : 0 < ρ)
    {q : ℝ → ℝ} (hq : MeasureTheory.MemExpW1Infty ρ q)
    {ψ₀ : ℝ → ℂ} (hψ₀ : MemLp (fun x ↦ Real.exp (ρ * |x|) • ψ₀ x) ⊤ volume)
    (ω a₀ : ℝ) {ψ : ℝ → Lp ℂ 2 (volume : Measure ℝ)} {a : ℝ → ℝ}
    (hsol : IsModelSolution q (hq.memLp_two hρ) ω ψ a)
    (hψ0 : ψ 0 =
      (MeasureTheory.memLp_of_memLp_top_exp_mul_abs hρ hψ₀ one_le_two).toLp ψ₀)
    (ha0 : a 0 = a₀) :
    let hψ₀_l2 := MeasureTheory.memLp_of_memLp_top_exp_mul_abs hρ hψ₀ one_le_two
    (∀ t : ℝ, ⇑(ψ t) =ᵐ[volume] fun x ↦ spacetimeField q (hq.memLp_two hρ) ω ψ₀ hψ₀_l2 a₀ x t) ∧
    (∀ t : ℝ, a t = modelAmp q (hq.memLp_two hρ) ω ψ₀ hψ₀_l2 a₀ t) ∧
    ∀ x : ℝ, Tendsto
      (fun t : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) *
        spacetimeField q (hq.memLp_two hρ) ω ψ₀ hψ₀_l2 a₀ x t)
      atTop (𝓝 (ψ₀ x + (ω : ℂ) * ∫ s in Set.Ioi (0 : ℝ),
        Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ)) *
          (modelAmp q (hq.memLp_two hρ) ω ψ₀ hψ₀_l2 a₀ s : ℂ) * (q (x - s) : ℂ))) := by
  dsimp only
  let hψ₀_l2 := MeasureTheory.memLp_of_memLp_top_exp_mul_abs hρ hψ₀ one_le_two
  have hflow : ∀ t : ℝ, (ψ t, a t) =
      (modelField q (hq.memLp_two hρ) ω ψ₀ hψ₀_l2 a₀ t,
        modelAmp q (hq.memLp_two hρ) ω ψ₀ hψ₀_l2 a₀ t) := by
    intro t
    have h1 := eq_modelFlowLp_of_isModelSolution hsol t
    rw [hψ0, ha0] at h1
    rw [modelField_def, modelAmp_def]
    exact h1
  refine ⟨fun t ↦ ?_, fun t ↦ (Prod.ext_iff.mp (hflow t)).2,
    fun x ↦ (tendsto_cexp_neg_mul_spacetimeField_atTop hρ hq hψ₀ ω a₀ x).2⟩
  have hψt : ψ t = modelField q (hq.memLp_two hρ) ω ψ₀ hψ₀_l2 a₀ t := congrArg Prod.fst (hflow t)
  rw [hψt]
  exact modelField_ae_eq_spacetimeField q (hq.memLp_two hρ) ω ψ₀ hψ₀_l2 a₀ t

/-! ### 2. Moving-Frame Radiation Asymptotics (Theorem 4.2) -/

private lemma free_shift_exp_bound_and_tendsto {ρ C₀ : ℝ} (hρ : 0 < ρ)
    {ψ₀ : ℝ → ℂ} (hψ₀_pt : ∀ x : ℝ, Real.exp (ρ * |x|) * ‖ψ₀ x‖ ≤ C₀)
    (ω l ρ' : ℝ) (hρ' : ρ' < ρ / 2) :
    let u : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ (t + l)
    MeasureTheory.ExpBoundedOnIci ρ' u ∧
      Tendsto (fun t : ℝ ↦ Real.exp (ρ' * t) * ‖u t‖) atTop (𝓝 0) := by
  dsimp only
  have hC₀ : 0 ≤ C₀ := (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)).trans (hψ₀_pt 0)
  have hnorm_u : ∀ t : ℝ, ‖Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ (t + l)‖ =
      ‖ψ₀ (t + l)‖ := fun t ↦ by
    rw [norm_mul, show Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hbd_t : ∀ t : ℝ, 0 ≤ t →
      Real.exp (ρ' * t) * ‖Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ (t + l)‖ ≤
        (C₀ * Real.exp (ρ * |l|)) * Real.exp (-(ρ - ρ') * t) := fun t ht ↦ by
    have htri : t ≤ |t + l| + |l| := by
      simpa [abs_of_nonneg ht, abs_neg] using abs_add_le (t + l) (-l)
    have hexp : Real.exp (ρ * t) ≤ Real.exp (ρ * |t + l|) * Real.exp (ρ * |l|) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    have hstep1 : Real.exp (ρ * t) * ‖ψ₀ (t + l)‖ ≤ C₀ * Real.exp (ρ * |l|) :=
      ((mul_le_mul_of_nonneg_right hexp (norm_nonneg _)).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right (hψ₀_pt (t + l)) (Real.exp_pos _).le)
    rw [hnorm_u t]
    have he : Real.exp (ρ' * t) = Real.exp (ρ * t) * Real.exp (-(ρ - ρ') * t) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (ρ' * t) * ‖ψ₀ (t + l)‖
        = (Real.exp (ρ * t) * ‖ψ₀ (t + l)‖) * Real.exp (-(ρ - ρ') * t) := by
            linear_combination ‖ψ₀ (t + l)‖ * he
      _ ≤ (C₀ * Real.exp (ρ * |l|)) * Real.exp (-(ρ - ρ') * t) :=
            mul_le_mul_of_nonneg_right hstep1 (Real.exp_pos _).le
  refine ⟨(MeasureTheory.expBoundedOnIci_iff ρ' _).mpr ⟨C₀ * Real.exp (ρ * |l|), fun t ht ↦
    (hbd_t t ht).trans ((mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith : -(ρ - ρ') * t ≤ 0)) (by positivity)).trans_eq
      (by rw [Real.exp_zero, mul_one]))⟩,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero, Function.comp_def, id_eq] using
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
          (by linarith : -(ρ - ρ') < 0))).const_mul (C₀ * Real.exp (ρ * |l|)))
      (Eventually.of_forall fun _ ↦ by positivity)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hbd_t t ht)⟩

/-- **Zero-initial-field moving-frame asymptotics** (`\eqref{third}` of Theorem 4.2): if
`0 < ρ` and `e^{ρ|x|} q ∈ W^{1,∞}(ℝ; ℝ)`, then for all sufficiently large `ω`, the moving-frame
oscillator field with `ψ(0) = 0` and `a(0) = a₀` satisfies
`ψ(t + l, t) = a₀ ω r_ω σ_ω(l) e^{-θ_ω t} + η(l, t)` where `θ_ω = 2π² ‖q̂(ω)‖² (1 + O(1/ω))`,
`r_ω = 1 + O(1/ω)`, and `e^{ρ' t} ‖η(l, t)‖` is bounded and tends to `0` for every `ρ' < ρ / 2`
and every `l : ℝ`. -/
theorem exists_movingFrame_zero_init_asymptotics {ρ : ℝ} (hρ : 0 < ρ)
    {q : ℝ → ℝ} (hq : MeasureTheory.MemExpW1Infty ρ q) :
    ∃ ω₀ > 0, ∃ C > 0, ∀ ω : ℝ, ω₀ ≤ ω →
      ∃ θ : ℝ, 0 ≤ θ ∧ θ < ρ / 2 ∧
        (-(θ : ℝ) : ℂ) + laplaceKernel q ω (-(θ : ℝ) : ℂ) = 0 ∧
        let r := resolvResidue q ω θ
        1 / 2 ≤ r ∧
        |θ - 2 * Real.pi ^ 2 * ‖paperFourierReal q ω‖ ^ 2| ≤
          (C / ω) * (2 * Real.pi ^ 2 * ‖paperFourierReal q ω‖ ^ 2) ∧
        |r - 1| ≤ C / ω ∧
        ∀ a₀ : ℝ, ∃ η : ℝ → ℝ → ℂ,
          (∀ l t : ℝ, spacetimeField q (hq.memLp_two hρ) ω 0 MemLp.zero a₀ (t + l) t =
            (a₀ : ℂ) * (ω : ℂ) * (r : ℂ) * asymptoticProfile q θ ω l *
              Complex.exp (-(θ : ℂ) * (t : ℂ)) + η l t) ∧
          (∀ l : ℝ, ∀ ρ' < ρ / 2, MeasureTheory.ExpBoundedOnIci ρ' (η l) ∧
            Tendsto (fun t : ℝ ↦ Real.exp (ρ' * t) * ‖η l t‖) atTop (𝓝 0)) := by
  obtain ⟨ω₀, hω₀, C, hC, hmain⟩ := exists_pole_and_modelAmp_asymptotics hρ hq
  have h0 : MemLp (fun x : ℝ ↦ Real.exp (ρ * |x|) • (0 : ℝ → ℂ) x) ⊤ volume := by simp
  refine ⟨ω₀, hω₀, C, hC, fun ω hω ↦ ?_⟩
  obtain ⟨θ, hθ0, hθ_lt, hzero, _, hr_half, herr, hr_err, hasymp⟩ := hmain ω hω
  refine ⟨θ, hθ0, hθ_lt, hzero, hr_half, herr, hr_err, fun a₀ ↦ ?_⟩
  obtain ⟨b, _, hb_eq, hb_dec⟩ := hasymp h0 a₀
  have hdecomp := duhamel_movingFrame_decomp hρ hq ω 0 hθ_lt
    (continuous_modelAmp q (hq.memLp_two hρ) ω 0 MemLp.zero a₀)
    (fun s ↦ by
      have h := hb_eq s
      simp only [laplaceForcing_zero_init, Complex.zero_re, add_zero] at h
      exact h)
    (fun ρ' hρ' ↦ (hb_dec ρ' hρ').1)
  refine ⟨_, fun l t ↦ ?_, hdecomp.2⟩
  rw [spacetimeField_def, hdecomp.1 l t]
  simp only [Pi.zero_apply, mul_zero, zero_add, Complex.ofReal_mul]
  ring

private lemma exists_movingFrame_asymptotics {ρ : ℝ} (hρ : 0 < ρ)
    {q : ℝ → ℝ} (hq : MeasureTheory.MemExpW1Infty ρ q)
    {ψ₀ : ℝ → ℂ} (hψ₀ : MemLp (fun x ↦ Real.exp (ρ * |x|) • ψ₀ x) ⊤ volume)
    (hψ₀_l2 : MemLp ψ₀ 2 volume :=
      MeasureTheory.memLp_of_memLp_top_exp_mul_abs hρ hψ₀ one_le_two) :
    ∃ ω₀ > 0, ∃ C > 0, ∀ ω : ℝ, ω₀ ≤ ω →
      ∃ θ : ℝ, 0 ≤ θ ∧ θ < ρ / 2 ∧
        (-(θ : ℝ) : ℂ) + laplaceKernel q ω (-(θ : ℝ) : ℂ) = 0 ∧
        let r := resolvResidue q ω θ
        1 / 2 ≤ r ∧
        |θ - 2 * Real.pi ^ 2 * ‖paperFourierReal q ω‖ ^ 2| ≤
          (C / ω) * (2 * Real.pi ^ 2 * ‖paperFourierReal q ω‖ ^ 2) ∧
        |r - 1| ≤ C / ω ∧
        ∀ a₀ : ℝ,
          ∃ β : ℝ, β = a₀ + (laplaceForcing q ω ψ₀ (-(θ : ℝ) : ℂ)).re ∧
            ∃ η : ℝ → ℝ → ℂ,
              (∀ l t : ℝ, spacetimeField q (hq.memLp_two hρ) ω ψ₀ hψ₀_l2 a₀ (t + l) t =
                (β : ℂ) * (ω : ℂ) * (r : ℂ) * asymptoticProfile q θ ω l *
                  Complex.exp (-(θ : ℂ) * (t : ℂ)) + η l t) ∧
              (∀ l : ℝ, ∀ ρ' < ρ / 2,
                MeasureTheory.ExpBoundedOnIci ρ'
                  (fun t : ℝ ↦ η l t - Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ (t + l)) ∧
                Tendsto (fun t : ℝ ↦ Real.exp (ρ' * t) *
                  ‖η l t - Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ (t + l)‖)
                  atTop (𝓝 0)) := by
  obtain ⟨ω₀, hω₀, C, hC, hmain⟩ := exists_pole_and_modelAmp_asymptotics hρ hq
  refine ⟨ω₀, hω₀, C, hC, fun ω hω ↦ ?_⟩
  obtain ⟨θ, hθ0, hθ_lt, hzero, _, hr_half, herr, hr_err, hasymp⟩ := hmain ω hω
  refine ⟨θ, hθ0, hθ_lt, hzero, hr_half, herr, hr_err, fun a₀ ↦ ?_⟩
  obtain ⟨b, _, hb_eq, hb_dec⟩ := hasymp hψ₀ a₀
  let β : ℝ := a₀ + (laplaceForcing q ω ψ₀ (-(θ : ℝ) : ℂ)).re
  let r : ℝ := resolvResidue q ω θ
  have hdecomp := duhamel_movingFrame_decomp hρ hq ω ψ₀ hθ_lt
    (continuous_modelAmp q (hq.memLp_two hρ) ω ψ₀ hψ₀_l2 a₀)
    hb_eq (fun ρ' hρ' ↦ (hb_dec ρ' hρ').1)
  let η : ℝ → ℝ → ℂ := fun l t ↦
    Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ (t + l) +
      ((ω : ℂ) * (∫ s in (0 : ℝ)..t,
        Complex.exp (Complex.I * (ω : ℂ) * ((t - s : ℝ) : ℂ)) *
          (modelAmp q (hq.memLp_two hρ) ω ψ₀ hψ₀_l2 a₀ s : ℂ) * (q (t + l - s) : ℂ)) -
        ((β * r : ℝ) : ℂ) * (ω : ℂ) * asymptoticProfile q θ ω l *
          Complex.exp (-(θ : ℂ) * (t : ℂ)))
  refine ⟨β, rfl, η, fun l t ↦ ?_, fun l ρ' hρ' ↦ ?_⟩
  · rw [spacetimeField_def, hdecomp.1 l t]
    dsimp only [η, β, r]
    push_cast
    ring
  · have hsub_pt : ∀ t : ℝ, η l t - Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ (t + l) =
        (ω : ℂ) * (∫ s in (0 : ℝ)..t,
          Complex.exp (Complex.I * (ω : ℂ) * ((t - s : ℝ) : ℂ)) *
            (modelAmp q (hq.memLp_two hρ) ω ψ₀ hψ₀_l2 a₀ s : ℂ) * (q (t + l - s) : ℂ)) -
          (((a₀ + (laplaceForcing q ω ψ₀ (-(θ : ℝ) : ℂ)).re) *
            resolvResidue q ω θ : ℝ) : ℂ) * (ω : ℂ) * asymptoticProfile q θ ω l *
            Complex.exp (-(θ : ℂ) * (t : ℂ)) := fun t ↦ by
      dsimp only [η, β, r]; ring
    simp only [hsub_pt]
    exact hdecomp.2 l ρ' hρ'

private lemma exists_movingFrame_asymptotics_of_pointwise_bound {ρ : ℝ} (hρ : 0 < ρ)
    {q : ℝ → ℝ} (hq : MeasureTheory.MemExpW1Infty ρ q)
    {ψ₀ : ℝ → ℂ} (hψ₀ : MemLp (fun x ↦ Real.exp (ρ * |x|) • ψ₀ x) ⊤ volume)
    (hψ₀_pt : ∃ C₀ : ℝ, ∀ x : ℝ, Real.exp (ρ * |x|) * ‖ψ₀ x‖ ≤ C₀) :
    let hψ₀_l2 := MeasureTheory.memLp_of_memLp_top_exp_mul_abs hρ hψ₀ one_le_two
    ∃ ω₀ > 0, ∃ C > 0, ∀ ω : ℝ, ω₀ ≤ ω →
      ∃ θ : ℝ, 0 ≤ θ ∧ θ < ρ / 2 ∧
        (-(θ : ℝ) : ℂ) + laplaceKernel q ω (-(θ : ℝ) : ℂ) = 0 ∧
        let r := resolvResidue q ω θ
        1 / 2 ≤ r ∧
        |θ - 2 * Real.pi ^ 2 * ‖paperFourierReal q ω‖ ^ 2| ≤
          (C / ω) * (2 * Real.pi ^ 2 * ‖paperFourierReal q ω‖ ^ 2) ∧
        |r - 1| ≤ C / ω ∧
        ∀ a₀ : ℝ,
          ∃ β : ℝ, β = a₀ + (laplaceForcing q ω ψ₀ (-(θ : ℝ) : ℂ)).re ∧
            ∃ η : ℝ → ℝ → ℂ,
              (∀ l t : ℝ, spacetimeField q (hq.memLp_two hρ) ω ψ₀ hψ₀_l2 a₀ (t + l) t =
                (β : ℂ) * (ω : ℂ) * (r : ℂ) * asymptoticProfile q θ ω l *
                  Complex.exp (-(θ : ℂ) * (t : ℂ)) + η l t) ∧
              (∀ l : ℝ, ∀ ρ' < ρ / 2, MeasureTheory.ExpBoundedOnIci ρ' (η l) ∧
                Tendsto (fun t : ℝ ↦ Real.exp (ρ' * t) * ‖η l t‖) atTop (𝓝 0)) := by
  dsimp only
  obtain ⟨C₀, hC₀_pt⟩ := hψ₀_pt
  obtain ⟨ω₀, hω₀, C, hC, hmain⟩ := exists_movingFrame_asymptotics hρ hq hψ₀
  refine ⟨ω₀, hω₀, C, hC, fun ω hω ↦ ?_⟩
  obtain ⟨θ, hθ0, hθ_lt, hzero, hr_half, herr, hr_err, hasymp⟩ := hmain ω hω
  refine ⟨θ, hθ0, hθ_lt, hzero, hr_half, herr, hr_err, fun a₀ ↦ ?_⟩
  obtain ⟨β, hβ, η, heq, hdec⟩ := hasymp a₀
  refine ⟨β, hβ, η, heq, fun l ρ' hρ' ↦ ?_⟩
  obtain ⟨hfree_bd, hfree_lim⟩ := free_shift_exp_bound_and_tendsto hρ hC₀_pt ω l ρ' hρ'
  obtain ⟨hint_bd, hint_lim⟩ := hdec l ρ' hρ'
  have hsplit : η l = (fun t : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ (t + l)) +
      fun t : ℝ ↦ η l t - Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ (t + l) :=
    funext fun t ↦ by dsimp only [Pi.add_apply]; ring
  refine ⟨hsplit ▸ hfree_bd.add hint_bd, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using hfree_lim.add hint_lim)
    (Eventually.of_forall fun _ ↦ by positivity)
    (Eventually.of_forall fun t ↦ ?_)
  calc Real.exp (ρ' * t) * ‖η l t‖
      = Real.exp (ρ' * t) *
          ‖Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ (t + l) +
            (η l t - Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ (t + l))‖ := by
        congr 2; ring
    _ ≤ Real.exp (ρ' * t) *
          (‖Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ (t + l)‖ +
            ‖η l t - Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ (t + l)‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le
    _ = Real.exp (ρ' * t) *
          ‖Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ (t + l)‖ +
        Real.exp (ρ' * t) *
          ‖η l t - Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ψ₀ (t + l)‖ := by ring

/-- **General moving-frame radiation asymptotics** (`\eqref{fourth}` of Theorem 4.2): if
`0 < ρ`, `e^{ρ|x|} q ∈ W^{1,∞}(ℝ; ℝ)`, and `e^{ρ|x|} ψ₀ ∈ L^∞(ℝ; ℂ)`, then for all sufficiently
large `ω` and any global solution `(ψ, a)` satisfying `IsModelSolution q (hq.memLp_two hρ) ω ψ a`
with `ψ 0 = hψ₀_l2.toLp ψ₀` and `a 0 = a₀`, there exist `β = a₀ + Re J_ω(-θ_ω) ∈ ℝ` and a
moving-frame remainder `η` such that `(ψ t)(t + l) = β ω r_ω σ_ω(l) e^{-θ_ω t} + η(l, t)` for
every `t : ℝ` and a.e. `l : ℝ`, with `ExpBoundedOnIci ρ' (η l)` and
`e^{ρ' t} ‖η(l, t)‖ → 0` as `t → +∞` for every `l : ℝ` and `ρ' < ρ / 2`. -/
theorem exists_isModelSolution_movingFrame_asymptotics {ρ : ℝ} (hρ : 0 < ρ)
    {q : ℝ → ℝ} (hq : MeasureTheory.MemExpW1Infty ρ q)
    {ψ₀ : ℝ → ℂ} (hψ₀ : MemLp (fun x ↦ Real.exp (ρ * |x|) • ψ₀ x) ⊤ volume)
    (hψ₀_l2 : MemLp ψ₀ 2 volume :=
      MeasureTheory.memLp_of_memLp_top_exp_mul_abs hρ hψ₀ one_le_two) :
    ∃ ω₀ > 0, ∃ C > 0, ∀ ω : ℝ, ω₀ ≤ ω →
      ∃ θ : ℝ, 0 ≤ θ ∧ θ < ρ / 2 ∧
        (-(θ : ℝ) : ℂ) + laplaceKernel q ω (-(θ : ℝ) : ℂ) = 0 ∧
        let r := resolvResidue q ω θ
        1 / 2 ≤ r ∧
        |θ - 2 * Real.pi ^ 2 * ‖paperFourierReal q ω‖ ^ 2| ≤
          (C / ω) * (2 * Real.pi ^ 2 * ‖paperFourierReal q ω‖ ^ 2) ∧
        |r - 1| ≤ C / ω ∧
        ∀ (ψ : ℝ → Lp ℂ 2 (volume : Measure ℝ)) (a : ℝ → ℝ) (a₀ : ℝ),
          IsModelSolution q (hq.memLp_two hρ) ω ψ a → ψ 0 = hψ₀_l2.toLp ψ₀ → a 0 = a₀ →
            ∃ β : ℝ, β = a₀ + (laplaceForcing q ω ψ₀ (-(θ : ℝ) : ℂ)).re ∧
              ∃ η : ℝ → ℝ → ℂ,
                (∀ t : ℝ, ∀ᵐ l : ℝ ∂volume, (ψ t) (t + l) =
                  (β : ℂ) * (ω : ℂ) * (r : ℂ) * asymptoticProfile q θ ω l *
                    Complex.exp (-(θ : ℂ) * (t : ℂ)) + η l t) ∧
                (∀ l : ℝ, ∀ ρ' < ρ / 2, MeasureTheory.ExpBoundedOnIci ρ' (η l) ∧
                  Tendsto (fun t : ℝ ↦ Real.exp (ρ' * t) * ‖η l t‖) atTop (𝓝 0)) := by
  let Uψ := hψ₀.toLp (fun x ↦ Real.exp (ρ * |x|) • ψ₀ x)
  let C₀ : ℝ := ‖Uψ‖
  let ψ₀' : ℝ → ℂ := fun x ↦ if Real.exp (ρ * |x|) * ‖ψ₀ x‖ ≤ C₀ then ψ₀ x else 0
  have hψ₀_ae : ψ₀ =ᵐ[volume] ψ₀' := by
    filter_upwards [hψ₀.coeFn_toLp, Lp.ae_norm_le_norm_top Uψ] with x hx₁ hx₂
    rw [hx₁, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at hx₂
    dsimp only [ψ₀']
    split_ifs with h
    · rfl
    · exact absurd hx₂ h
  have hψ₀'_pt : ∀ x : ℝ, Real.exp (ρ * |x|) * ‖ψ₀' x‖ ≤ C₀ := fun x ↦ by
    dsimp only [ψ₀']
    split_ifs with h
    · exact h
    · simpa only [norm_zero, mul_zero] using norm_nonneg Uψ
  have hψ₀' : MemLp (fun x ↦ Real.exp (ρ * |x|) • ψ₀' x) ⊤ volume :=
    hψ₀.ae_eq (hψ₀_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  let hψ₀'_l2 := MeasureTheory.memLp_of_memLp_top_exp_mul_abs hρ hψ₀' one_le_two
  have hψ₀'_l2_eq : hψ₀'_l2.toLp ψ₀' = hψ₀_l2.toLp ψ₀ :=
    Lp.ext ((hψ₀'_l2.coeFn_toLp.trans hψ₀_ae.symm).trans hψ₀_l2.coeFn_toLp.symm)
  have hlap_eq (ω : ℝ) (z : ℂ) : laplaceForcing q ω ψ₀' z = laplaceForcing q ω ψ₀ z := by
    have hj_eq (t : ℝ) : forcingJ q ω ψ₀' t = forcingJ q ω ψ₀ t := by
      rw [forcingJ_def, forcingJ_def]
      congr 1
      exact integral_congr_ae (hψ₀_ae.symm.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [laplaceForcing_def, laplaceForcing_def,
      show (fun t : ℝ ↦ (forcingJ q ω ψ₀' t : ℂ)) = fun t ↦ (forcingJ q ω ψ₀ t : ℂ) from
        funext fun t ↦ by rw [hj_eq t]]
  obtain ⟨ω₀, hω₀, C, hC, hmain⟩ :=
    exists_movingFrame_asymptotics_of_pointwise_bound hρ hq hψ₀' ⟨C₀, hψ₀'_pt⟩
  refine ⟨ω₀, hω₀, C, hC, fun ω hω ↦ ?_⟩
  obtain ⟨θ, hθ0, hθ_lt, hzero, hr_half, herr, hr_err, hasymp⟩ := hmain ω hω
  refine ⟨θ, hθ0, hθ_lt, hzero, hr_half, herr, hr_err, fun ψ a a₀ hsol hψ0 ha0 ↦ ?_⟩
  obtain ⟨β, hβ, η, heq, hdec⟩ := hasymp a₀
  have hβ' : β = a₀ + (laplaceForcing q ω ψ₀ (-(θ : ℝ) : ℂ)).re := by
    rw [hβ, hlap_eq]
  refine ⟨β, hβ', η, fun t ↦ ?_, hdec⟩
  have hψ0' : ψ 0 = hψ₀'_l2.toLp ψ₀' := hψ0.trans hψ₀'_l2_eq.symm
  have hae := (tendsto_cexp_neg_mul_isModelSolution_atTop hρ hq hψ₀' ω a₀ hsol hψ0' ha0).1 t
  have hae_shift := (measurePreserving_add_right (volume : Measure ℝ) t
    ).quasiMeasurePreserving.ae_eq_comp hae
  filter_upwards [hae_shift] with l hl
  dsimp only [Function.comp_apply] at hl
  rw [add_comm t l, hl, add_comm l t, heq l t]

/-- Combined high-frequency solitary-wave core approximation for the moving-frame asymptotic
profile: for `C¹` profiles with `q, deriv q ∈ MemExpW1Infty ρ` and large `ω`,
`‖asymptoticProfile q θ_ω ω l - i q(l) / ω‖ ≤ C₁ * θ_ω + C₂ / ω²`. -/
theorem exists_movingFrame_core_approx {ρ : ℝ} (hρ : 0 < ρ)
    {q : ℝ → ℝ} (hq : MeasureTheory.MemExpW1Infty ρ q) (hq1 : ContDiff ℝ 1 q)
    (hq' : MeasureTheory.MemExpW1Infty ρ (deriv q)) (l : ℝ) :
    ∃ ω₀ > 0, ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ ω : ℝ, ω₀ ≤ ω →
      ∃ θ : ℝ, 0 ≤ θ ∧ θ < ρ / 2 ∧
        (-(θ : ℝ) : ℂ) + laplaceKernel q ω (-(θ : ℝ) : ℂ) = 0 ∧
        ‖asymptoticProfile q θ ω l - Complex.I * (q l : ℂ) / (ω : ℂ)‖ ≤ C₁ * θ + C₂ / ω ^ 2 := by
  obtain ⟨ω₀, hω₀, _, _, hmain⟩ := exists_pole_and_modelAmp_asymptotics hρ hq
  obtain ⟨C₁, hC₁, C₂, hC₂, hcore⟩ := exists_norm_asymptoticProfile_sub_core_le hρ hq hq1 hq' l
  refine ⟨ω₀, hω₀, C₁, hC₁, C₂, hC₂, fun ω hω ↦ ?_⟩
  obtain ⟨θ, hθ0, hθ_lt, hzero, _, _, _, _, _⟩ := hmain ω hω
  exact ⟨θ, hθ0, hθ_lt, hzero, hcore ω θ (lt_of_lt_of_le hω₀ hω).ne' hθ0 hθ_lt.le⟩

/-! ### 3. Subsections 5.1–5.4 Canonical Profile Specializations -/

private lemma exists_strict_pos_damping_of_pos_spectrum {ρ : ℝ} (hρ : 0 < ρ)
    {q : ℝ → ℝ} (hq : MeasureTheory.MemExpW1Infty ρ q) {lead : ℝ → ℝ}
    (hspec : ∀ ω : ℝ, 2 * Real.pi ^ 2 * ‖paperFourierReal q ω‖ ^ 2 = lead ω)
    (hlead_pos : ∀ ω : ℝ, 0 < lead ω) :
    ∃ ω₀ > 0, ∃ C > 0, ∀ ω : ℝ, ω₀ ≤ ω →
      ∃ θ : ℝ, 0 < θ ∧ θ < ρ / 2 ∧
        (-(θ : ℝ) : ℂ) + laplaceKernel q ω (-(θ : ℝ) : ℂ) = 0 ∧
        let r := resolvResidue q ω θ
        1 / 2 ≤ r ∧
        |θ - lead ω| ≤ (C / ω) * lead ω ∧
        |r - 1| ≤ C / ω := by
  obtain ⟨ω₁, hω₁, C, hC, hmain⟩ := exists_pole_and_modelAmp_asymptotics hρ hq
  let ω₀ : ℝ := max ω₁ (2 * C)
  have hω₀ : 0 < ω₀ := lt_of_lt_of_le hω₁ (le_max_left _ _)
  refine ⟨ω₀, hω₀, C, hC, fun ω hω ↦ ?_⟩
  have hω_pos : 0 < ω := lt_of_lt_of_le hω₀ hω
  obtain ⟨θ, _, hθ_lt, hzero, _, hr_half, herr, hr_err, _⟩ :=
    hmain ω (le_trans (le_max_left _ _) hω)
  rw [hspec] at herr
  have hpos := hlead_pos ω
  have hC_half : C / ω ≤ 1 / 2 := (div_le_iff₀ hω_pos).mpr (by linarith [le_max_right ω₁ (2 * C)])
  have hθ_pos : 0 < θ := by
    have hlow := (abs_le.mp herr).1
    nlinarith
  exact ⟨θ, hθ_pos, hθ_lt, hzero, hr_half, herr, hr_err⟩

/-- **Subsection 5.1 (`q(x) = sech(x)`)**: for the hyperbolic secant profile `Real.sech` at
`ρ = 1`, the radiation damping rate satisfies `θ_ω = (π² / 2) sech²(π ω / 2) (1 + O(1 / ω))` and
is strictly positive for all sufficiently large `ω`. -/
theorem exists_sech_amplitude_asymptotics :
    ∃ ω₀ > 0, ∃ C > 0, ∀ ω : ℝ, ω₀ ≤ ω →
      ∃ θ : ℝ, 0 < θ ∧ θ < 1 / 2 ∧
        (-(θ : ℝ) : ℂ) + laplaceKernel Real.sech ω (-(θ : ℝ) : ℂ) = 0 ∧
        let r := resolvResidue Real.sech ω θ
        1 / 2 ≤ r ∧
        |θ - (Real.pi ^ 2 / 2) * (Real.cosh (Real.pi * ω / 2))⁻¹ ^ 2| ≤
          (C / ω) * ((Real.pi ^ 2 / 2) * (Real.cosh (Real.pi * ω / 2))⁻¹ ^ 2) ∧
        |r - 1| ≤ C / ω :=
  exists_strict_pos_damping_of_pos_spectrum zero_lt_one memExpW1Infty_sech
    two_pi_sq_norm_paperFourierReal_sech fun ω ↦ by
      rw [← two_pi_sq_norm_paperFourierReal_sech]
      exact two_pi_sq_norm_paperFourierReal_sech_pos ω

/-- **Subsection 5.2 (`q(x) = exp (-x²)`)**: for the Gaussian profile at any exponential weight
`ρ > 0`, the radiation damping rate satisfies `θ_ω = (π / 2) exp (-ω² / 2) (1 + O(1 / ω))` and is
strictly positive for all sufficiently large `ω`. -/
theorem exists_gaussianProfile_amplitude_asymptotics {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ω₀ > 0, ∃ C > 0, ∀ ω : ℝ, ω₀ ≤ ω →
      ∃ θ : ℝ, 0 < θ ∧ θ < ρ / 2 ∧
        (-(θ : ℝ) : ℂ) + laplaceKernel gaussianProfile ω (-(θ : ℝ) : ℂ) = 0 ∧
        let r := resolvResidue gaussianProfile ω θ
        1 / 2 ≤ r ∧
        |θ - (Real.pi / 2) * Real.exp (-(ω ^ 2) / 2)| ≤
          (C / ω) * ((Real.pi / 2) * Real.exp (-(ω ^ 2) / 2)) ∧
        |r - 1| ≤ C / ω :=
  exists_strict_pos_damping_of_pos_spectrum hρ (memExpW1Infty_gaussianProfile ρ)
    two_pi_sq_norm_paperFourierReal_gaussianProfile fun ω ↦ by
      rw [← two_pi_sq_norm_paperFourierReal_gaussianProfile]
      exact two_pi_sq_norm_paperFourierReal_gaussianProfile_pos ω

/-- **Subsection 5.3 (`q(x) = exp (-|x|)`)**: for the non-analytic peakon profile at `ρ = 1`, the
radiation damping rate satisfies `θ_ω = (2 / (1 + ω²)²) (1 + O(1 / ω))` and is strictly positive
for all sufficiently large `ω`. -/
theorem exists_peakonProfile_amplitude_asymptotics :
    ∃ ω₀ > 0, ∃ C > 0, ∀ ω : ℝ, ω₀ ≤ ω →
      ∃ θ : ℝ, 0 < θ ∧ θ < 1 / 2 ∧
        (-(θ : ℝ) : ℂ) + laplaceKernel peakonProfile ω (-(θ : ℝ) : ℂ) = 0 ∧
        let r := resolvResidue peakonProfile ω θ
        1 / 2 ≤ r ∧
        |θ - 2 / (1 + ω ^ 2) ^ 2| ≤ (C / ω) * (2 / (1 + ω ^ 2) ^ 2) ∧
        |r - 1| ≤ C / ω :=
  exists_strict_pos_damping_of_pos_spectrum zero_lt_one memExpW1Infty_peakonProfile
    two_pi_sq_norm_paperFourierReal_peakonProfile fun ω ↦ by
      rw [← two_pi_sq_norm_paperFourierReal_peakonProfile]
      exact two_pi_sq_norm_paperFourierReal_peakonProfile_pos ω

/-- **Subsection 5.4 (`q(x) = (1 - |x|)_+`)**: for the unit tent profile `Fourier.tentKernel` at
any exponential weight `ρ > 0`, the radiation damping rate satisfies
`θ_ω = (1 / 2) sinc(ω / 2)⁴ (1 + O(1 / ω))` for all sufficiently large `ω`. -/
theorem exists_tentKernel_amplitude_asymptotics {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ω₀ > 0, ∃ C > 0, ∀ ω : ℝ, ω₀ ≤ ω →
      ∃ θ : ℝ, 0 ≤ θ ∧ θ < ρ / 2 ∧
        (-(θ : ℝ) : ℂ) + laplaceKernel Fourier.tentKernel ω (-(θ : ℝ) : ℂ) = 0 ∧
        let r := resolvResidue Fourier.tentKernel ω θ
        1 / 2 ≤ r ∧
        |θ - (1 / 2) * Real.sinc (ω / 2) ^ 4| ≤
          (C / ω) * ((1 / 2) * Real.sinc (ω / 2) ^ 4) ∧
        |r - 1| ≤ C / ω := by
  obtain ⟨ω₀, hω₀, C, hC, hmain⟩ :=
    exists_pole_and_modelAmp_asymptotics hρ (memExpW1Infty_tentKernel ρ)
  refine ⟨ω₀, hω₀, C, hC, fun ω hω ↦ ?_⟩
  obtain ⟨θ, hθ0, hθ_lt, hzero, _, hr_half, herr, hr_err, _⟩ := hmain ω hω
  rw [two_pi_sq_norm_paperFourierReal_tentKernel] at herr
  exact ⟨θ, hθ0, hθ_lt, hzero, hr_half, herr, hr_err⟩

/-- **Resonance-vanishing zero damping for the unit tent profile**: when `ω = 2 * π * k` for a
sufficiently large nonzero integer `k`, the unique resolvent pole in `{Re(z) ≥ -ρ / 2}` sits
at `θ = 0` (`z = 0`), so the solitary-wave amplitude has zero exponential decay rate. -/
theorem exists_tentKernel_zero_damping_even_pi {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ω₀ > 0, ∀ k : ℤ, k ≠ 0 → ω₀ ≤ 2 * Real.pi * (k : ℝ) →
      let ω : ℝ := 2 * Real.pi * (k : ℝ)
      let r : ℝ := resolvResidue Fourier.tentKernel ω 0
      laplaceKernel Fourier.tentKernel ω 0 = 0 ∧
      1 / 2 ≤ r ∧
      ∀ a₀ : ℝ, ∃ b : ℝ → ℝ,
        (∀ t : ℝ, modelAmp Fourier.tentKernel
          ((memExpW1Infty_tentKernel ρ).memLp_two hρ) ω 0 MemLp.zero a₀ t =
          a₀ * r + b t) ∧
        (∀ ρ' < ρ / 2, MeasureTheory.ExpBoundedOnIci ρ' b ∧
          Tendsto (fun t : ℝ ↦ Real.exp (ρ' * t) * |b t|) atTop (𝓝 0)) := by
  obtain ⟨ω₀, hω₀, C, _, hmain⟩ :=
    exists_modelAmp_zero_init_asymptotics hρ (memExpW1Infty_tentKernel ρ)
  refine ⟨ω₀, hω₀, fun k hk hω_ge ↦ ?_⟩
  let ω : ℝ := 2 * Real.pi * (k : ℝ)
  obtain ⟨θ, hθ0, _, hzero, _, herr, _, hasymp⟩ := hmain ω hω_ge
  have hspec0 := two_pi_sq_norm_paperFourierReal_tentKernel_two_pi_mul hk
  rw [hspec0, mul_zero, abs_le] at herr
  have hθ_eq : θ = 0 := le_antisymm (by linarith [herr.2]) hθ0
  subst hθ_eq
  simp only [Complex.ofReal_zero, neg_zero, zero_add] at hzero hasymp
  simp only [zero_mul, Real.exp_zero, mul_one] at hasymp
  refine ⟨hzero, ?_, hasymp⟩
  obtain ⟨θ', _, _, _, hr_half, herr', _, _⟩ := hmain ω hω_ge
  have herr'' := herr'
  rw [hspec0, mul_zero, abs_le] at herr''
  have hθ'_eq : θ' = 0 := le_antisymm (by linarith [herr''.2]) (by linarith)
  subst hθ'_eq
  exact hr_half

end Papers.arxiv_2202_06339
