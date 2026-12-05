module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry E. Pelinovsky, Bjorn de Rijk,
   "Extinction of multiple shocks in the modular Burgers equation", arXiv:2205.06467 (2022-06-16),
   https://arxiv.org/abs/2205.06467, DOI: https://doi.org/10.1007/s11071-022-07873-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06467.ViscousShock

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Uniqueness and Characterization of Single-Interface Traveling Viscous Shocks

This module proves uniqueness and the full characterization of single-interface traveling viscous
shocks of the modular Burgers' equation connecting asymptotic states $U_- < 0 < U_+$.

## Main declarations

* `Papers.arxiv_2205_06467.viscousShock_unique`: any $C^1(\mathbb{R})$ single-interface
  profile solving the traveling-wave ODE off $\xi_0$ with negative values on $(-\infty, \xi_0)$,
  positive values on $(\xi_0, +\infty)$, and asymptotic limits $U_- < 0 < U_+$ has uniquely
  selected speed `viscousShockSpeed uPos uNeg` and profile `viscousShockProfile uPos uNeg ξ₀`.
* `Papers.arxiv_2205_06467.viscousShock_iff`: complete equivalence between the signed-ray
  traveling-wave ODE boundary-value conditions and
  `(c = viscousShockSpeed uPos uNeg ∧ U = viscousShockProfile uPos uNeg ξ₀)`.
* `Papers.arxiv_2205_06467.viscousShock_unique_of_ne_zero`: uniqueness under the single-interface
  nonvanishing assumption $U(\xi) \ne 0$ for all $\xi \ne \xi_0$, deducing the signs on
  $(-\infty, \xi_0)$ and $(\xi_0, +\infty)$ by the Intermediate Value Theorem.
* `Papers.arxiv_2205_06467.viscousShock_iff_of_ne_zero`: complete equivalence between the
  single-interface traveling-wave ODE boundary-value problem ($U(\xi_0) = 0$ and $U(\xi) \ne 0$
  for $\xi \ne \xi_0$) and
  `(c = viscousShockSpeed uPos uNeg ∧ U = viscousShockProfile uPos uNeg ξ₀)`.

## Source correspondence

- Paper: Dmitry E. Pelinovsky and Björn de Rijk, *Extinction of multiple shocks in the modular
  Burgers' equation* (`MBevaporation7.tex`, `arXiv:2205.06467`, updated 2022-06-16).
- `\label{shock}`, `\label{speed}` (Section 1, `MBevaporation7.tex:100-107`): `viscousShock_unique`,
  `viscousShock_iff`, `viscousShock_unique_of_ne_zero`, `viscousShock_iff_of_ne_zero`.

## Formalization notes

See `Papers/arxiv_2205_06467/README.md` (`## Formalization Notes`) for the sign discrepancy in
the displayed PDE for $z(t, x) = 1 - u(t, x)$ in Subsection 3.1 (`MBevaporation7.tex`, line 235)
of `arXiv:2205.06467` (updated 2022-06-16).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_06467

open Filter Set Topology

section TravelingShockUniqueness

private lemma deriv_neg_comp_neg_uniq (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun y ↦ -f (-y)) x = deriv f (-x) := by
  have h1 : (fun y ↦ -f (-y)) = -(fun y ↦ f (-y)) := rfl
  rw [h1, deriv.neg, deriv_comp_neg (f := f) (x := x), neg_neg]

private lemma shock_sub_pos_uniq {uPos uNeg : ℝ} (huNeg : uNeg < 0) (huPos : 0 < uPos) :
    0 < uPos - uNeg :=
  _root_.sub_pos.mpr (huNeg.trans huPos)

private lemma eq_of_continuous_of_hasDerivAt_zero_Ioi {f : ℝ → ℝ} {ξ₀ : ℝ}
    (hcont : Continuous f) (hderiv : ∀ ξ, ξ₀ < ξ → HasDerivAt f 0 ξ) :
    ∀ ξ, ξ₀ ≤ ξ → f ξ = f ξ₀ := by
  obtain ⟨C, hC⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun ξ hξ ↦ (hderiv ξ hξ).differentiableAt.differentiableWithinAt)
    (fun ξ hξ ↦ (hderiv ξ hξ).deriv)
  have hC_eq : C = f ξ₀ := by
    have hlim1 : Tendsto f (𝓝[>] ξ₀) (𝓝 C) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun ξ hξ ↦ (hC ξ hξ).symm)
    have hlim2 : Tendsto f (𝓝[>] ξ₀) (𝓝 (f ξ₀)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique hlim1 hlim2
  intro ξ hξ
  rcases hξ.eq_or_lt with rfl | hlt
  · rfl
  · exact (hC ξ hlt).trans hC_eq

private lemma right_ray_deriv_formula {k ξ₀ : ℝ} {U : ℝ → ℝ}
    (hU'_cont : Continuous (deriv U))
    (hU'_gt : DifferentiableOn ℝ (deriv U) (Ioi ξ₀))
    (hode_gt : ∀ ξ > ξ₀, deriv (deriv U) ξ = -k * deriv U ξ) :
    ∀ ξ, ξ₀ ≤ ξ → deriv U ξ = deriv U ξ₀ * Real.exp (k * (ξ₀ - ξ)) := by
  have hconst := eq_of_continuous_of_hasDerivAt_zero_Ioi
    (f := fun ξ ↦ Real.exp (k * (ξ - ξ₀)) * deriv U ξ)
    ((Real.continuous_exp.comp (continuous_const.mul
      (continuous_id.sub continuous_const))).mul hU'_cont)
    (fun ξ hξ ↦ by
      have hexp : HasDerivAt (fun y ↦ Real.exp (k * (y - ξ₀)))
          (k * Real.exp (k * (ξ - ξ₀))) ξ := by
        have hsub : HasDerivAt (fun y ↦ y - ξ₀) (1 - 0) ξ :=
          (hasDerivAt_id ξ).sub (hasDerivAt_const ξ ξ₀)
        have hlin : HasDerivAt (fun y ↦ k * (y - ξ₀)) k ξ :=
          (hsub.const_mul k).congr_deriv (by ring)
        exact hlin.exp.congr_deriv (by ring)
      have hdU' : HasDerivAt (deriv U) (-k * deriv U ξ) ξ := by
        have hd := (hU'_gt ξ hξ).differentiableAt (Ioi_mem_nhds hξ)
        exact hode_gt ξ hξ ▸ hd.hasDerivAt
      exact (hexp.mul hdU').congr_deriv (by ring))
  intro ξ hξ
  have hξ_eq := hconst ξ hξ
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul] at hξ_eq
  have hexp_inv : Real.exp (k * (ξ - ξ₀)) * Real.exp (k * (ξ₀ - ξ)) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  calc deriv U ξ
      = deriv U ξ * (Real.exp (k * (ξ - ξ₀)) * Real.exp (k * (ξ₀ - ξ))) := by
          rw [hexp_inv, mul_one]
    _ = (Real.exp (k * (ξ - ξ₀)) * deriv U ξ) * Real.exp (k * (ξ₀ - ξ)) := by ring
    _ = deriv U ξ₀ * Real.exp (k * (ξ₀ - ξ)) := by rw [hξ_eq]

private lemma right_ray_shock_determination {uPos k ξ₀ : ℝ} {U : ℝ → ℝ}
    (hU_c1 : ContDiff ℝ 1 U)
    (hU_zero : U ξ₀ = 0)
    (hU_pos : ∀ ξ > ξ₀, 0 < U ξ)
    (hU'_gt : DifferentiableOn ℝ (deriv U) (Ioi ξ₀))
    (hode_gt : ∀ ξ > ξ₀, deriv (deriv U) ξ = -k * deriv U ξ)
    (htop : Tendsto U atTop (𝓝 uPos)) :
    0 < k ∧ deriv U ξ₀ = uPos * k ∧
      ∀ ξ, ξ₀ ≤ ξ → U ξ = uPos * (1 - Real.exp (k * (ξ₀ - ξ))) := by
  obtain ⟨hU_diff, hU'_cont⟩ := contDiff_one_iff_deriv.mp hU_c1
  let A := deriv U ξ₀
  have hderiv_U : ∀ ξ, ξ₀ ≤ ξ → deriv U ξ = A * Real.exp (k * (ξ₀ - ξ)) :=
    right_ray_deriv_formula hU'_cont hU'_gt hode_gt
  have hk_ne_zero : k ≠ 0 := by
    intro hk0
    have hU_lin : ∀ ξ, ξ₀ ≤ ξ → U ξ = A * (ξ - ξ₀) := by
      have hconst := eq_of_continuous_of_hasDerivAt_zero_Ioi
        (f := fun ξ ↦ U ξ - A * (ξ - ξ₀))
        (hU_diff.continuous.sub (continuous_const.mul (continuous_id.sub continuous_const)))
        (fun ξ hξ ↦ by
          have h1 : HasDerivAt U A ξ := by
            have hd := (hU_diff ξ).hasDerivAt
            rw [hderiv_U ξ hξ.le, hk0, zero_mul, Real.exp_zero, mul_one] at hd
            exact hd
          have h2 : HasDerivAt (fun y ↦ A * (y - ξ₀)) A ξ := by
            have hsub : HasDerivAt (fun y ↦ y - ξ₀) (1 - 0) ξ :=
              (hasDerivAt_id ξ).sub (hasDerivAt_const ξ ξ₀)
            exact (hsub.const_mul A).congr_deriv (by ring)
          exact (h1.sub h2).congr_deriv (by ring))
      intro ξ hξ
      have h := hconst ξ hξ
      rw [hU_zero, sub_self, mul_zero, sub_zero] at h
      linarith
    have hA_pos : 0 < A := by
      have h1 := hU_pos (ξ₀ + 1) (by linarith)
      rw [hU_lin (ξ₀ + 1) (by linarith)] at h1
      linarith
    have hbig : ∀ᶠ ξ in atTop, uPos + 1 ≤ U ξ := by
      filter_upwards [eventually_ge_atTop (max ξ₀ (ξ₀ + (uPos + 1) / A))] with ξ hξ
      rw [hU_lin ξ (le_trans (le_max_left _ _) hξ)]
      have hξ2 : ξ₀ + (uPos + 1) / A ≤ ξ := le_trans (le_max_right _ _) hξ
      have := (div_le_iff₀ hA_pos).mp (by linarith : (uPos + 1) / A ≤ ξ - ξ₀)
      linarith
    have hlt : ∀ᶠ ξ in atTop, U ξ < uPos + 1 :=
      htop.eventually (Iio_mem_nhds (by linarith))
    obtain ⟨ξ, h1, h2⟩ := (hbig.and hlt).exists
    linarith
  have hU_exp : ∀ ξ, ξ₀ ≤ ξ → U ξ = (A / k) * (1 - Real.exp (k * (ξ₀ - ξ))) := by
    have hconst := eq_of_continuous_of_hasDerivAt_zero_Ioi
      (f := fun ξ ↦ U ξ - (A / k) * (1 - Real.exp (k * (ξ₀ - ξ))))
      (hU_diff.continuous.sub (continuous_const.mul
        (continuous_const.sub (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id))))))
      (fun ξ hξ ↦ by
        have h1 : HasDerivAt U (A * Real.exp (k * (ξ₀ - ξ))) ξ :=
          hderiv_U ξ hξ.le ▸ (hU_diff ξ).hasDerivAt
        have hlin : HasDerivAt (fun y ↦ k * (ξ₀ - y)) (-k) ξ := by
          have hsub : HasDerivAt (fun y ↦ ξ₀ - y) (0 - 1) ξ :=
            (hasDerivAt_const ξ ξ₀).sub (hasDerivAt_id ξ)
          exact (hsub.const_mul k).congr_deriv (by ring)
        have h2 : HasDerivAt (fun y ↦ (A / k) * (1 - Real.exp (k * (ξ₀ - y))))
            (A * Real.exp (k * (ξ₀ - ξ))) ξ := by
          refine (((hasDerivAt_const ξ (1 : ℝ)).sub hlin.exp).const_mul (A / k)).congr_deriv ?_
          field_simp [hk_ne_zero]
          ring
        exact (h1.sub h2).congr_deriv (by ring))
    intro ξ hξ
    have h := hconst ξ hξ
    rw [hU_zero, sub_self, mul_zero, Real.exp_zero, sub_self, mul_zero, sub_zero] at h
    linarith
  have hA_pos : 0 < A := by
    have h1 := hU_pos (ξ₀ + 1) (by linarith)
    rw [hU_exp (ξ₀ + 1) (by linarith)] at h1
    have hsub1 : ξ₀ - (ξ₀ + 1) = -1 := by ring
    rw [hsub1, mul_neg_one] at h1
    have hfac_pos : 0 < (1 - Real.exp (-k)) / k := by
      rcases lt_or_gt_of_ne hk_ne_zero with hk_neg | hk_pos
      · have hexp_gt : 1 < Real.exp (-k) := Real.one_lt_exp_iff.mpr (by linarith)
        exact div_pos_of_neg_of_neg (by linarith) hk_neg
      · have hexp_lt : Real.exp (-k) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        exact div_pos (by linarith) hk_pos
    have hrew : (A / k) * (1 - Real.exp (-k)) = A * ((1 - Real.exp (-k)) / k) := by ring
    rw [hrew] at h1
    exact pos_of_mul_pos_left h1 hfac_pos.le
  have hk_pos : 0 < k := by
    rcases lt_or_gt_of_ne hk_ne_zero with hk_neg | hk_pos
    · exfalso
      have hbig : ∀ᶠ ξ in atTop, uPos + 1 ≤ U ξ := by
        filter_upwards [eventually_ge_atTop (max ξ₀ (ξ₀ + (uPos + 1) / A))] with ξ hξ
        have hξ0 : ξ₀ ≤ ξ := le_trans (le_max_left _ _) hξ
        rw [hU_exp ξ hξ0]
        have hexp_ge : k * (ξ₀ - ξ) + 1 ≤ Real.exp (k * (ξ₀ - ξ)) :=
          Real.add_one_le_exp (k * (ξ₀ - ξ))
        have hquot_ge : ξ - ξ₀ ≤ (1 - Real.exp (k * (ξ₀ - ξ))) / k := by
          rw [le_div_iff_of_neg hk_neg]
          linarith
        have hU_ge : A * (ξ - ξ₀) ≤ (A / k) * (1 - Real.exp (k * (ξ₀ - ξ))) := by
          have := mul_le_mul_of_nonneg_left hquot_ge hA_pos.le
          linarith [show A * ((1 - Real.exp (k * (ξ₀ - ξ))) / k) =
            (A / k) * (1 - Real.exp (k * (ξ₀ - ξ))) by ring]
        have hξ2 : ξ₀ + (uPos + 1) / A ≤ ξ := le_trans (le_max_right _ _) hξ
        have hdiv : uPos + 1 ≤ A * (ξ - ξ₀) := by
          have := (div_le_iff₀ hA_pos).mp (by linarith : (uPos + 1) / A ≤ ξ - ξ₀)
          linarith
        exact hdiv.trans hU_ge
      have hlt : ∀ᶠ ξ in atTop, U ξ < uPos + 1 :=
        htop.eventually (Iio_mem_nhds (by linarith))
      obtain ⟨ξ, h1, h2⟩ := (hbig.and hlt).exists
      linarith
    · exact hk_pos
  have hAk_eq : A / k = uPos := by
    have hsub : Tendsto (fun ξ ↦ ξ₀ - ξ) atTop atBot := by
      simpa [sub_eq_add_neg, add_comm] using
        tendsto_atBot_add_const_right atTop ξ₀ tendsto_neg_atTop_atBot
    have hmul : Tendsto (fun ξ ↦ k * (ξ₀ - ξ)) atTop atBot :=
      Tendsto.const_mul_atBot hk_pos hsub
    have hlim : Tendsto (fun ξ ↦ (A / k) * (1 - Real.exp (k * (ξ₀ - ξ)))) atTop
        (𝓝 ((A / k) * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp hmul))
    rw [sub_zero, mul_one] at hlim
    have hlim_U : Tendsto U atTop (𝓝 (A / k)) := by
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop ξ₀] with ξ hξ
      exact (hU_exp ξ hξ).symm
    exact tendsto_nhds_unique hlim_U htop
  have hA_eq : A = uPos * k := by
    rw [← hAk_eq]
    exact (div_mul_cancel₀ A hk_pos.ne').symm
  refine ⟨hk_pos, hA_eq, fun ξ hξ ↦ ?_⟩
  rw [hU_exp ξ hξ, hAk_eq]

/-- Uniqueness of the traveling viscous shock speed and profile: any $C^1(\mathbb{R})$
single-interface profile $U$ with interface $\xi_0$, negative values on $(-\infty, \xi_0)$,
positive values on $(\xi_0, +\infty)$, differentiable slope off $\xi_0$ solving the traveling-wave
ODE $-c U' = (|U|)' + U''$ on $\mathbb{R} \setminus \{\xi_0\}$, and asymptotic limits
$U_- < 0 < U_+$ at $\mp \infty$ has speed `viscousShockSpeed uPos uNeg` and profile
`viscousShockProfile uPos uNeg ξ₀`. -/
theorem viscousShock_unique {uPos uNeg c ξ₀ : ℝ} {U : ℝ → ℝ}
    (huNeg : uNeg < 0) (huPos : 0 < uPos)
    (hU_c1 : ContDiff ℝ 1 U)
    (hU_zero : U ξ₀ = 0)
    (hU_neg : ∀ ξ < ξ₀, U ξ < 0)
    (hU_pos : ∀ ξ > ξ₀, 0 < U ξ)
    (hU'_lt : DifferentiableOn ℝ (deriv U) (Iio ξ₀))
    (hU'_gt : DifferentiableOn ℝ (deriv U) (Ioi ξ₀))
    (hode : ∀ ξ ≠ ξ₀, -c * deriv U ξ = deriv (fun y ↦ |U y|) ξ + deriv (deriv U) ξ)
    (htop : Tendsto U atTop (𝓝 uPos))
    (hbot : Tendsto U atBot (𝓝 uNeg)) :
    c = viscousShockSpeed uPos uNeg ∧ U = viscousShockProfile uPos uNeg ξ₀ := by
  have hode_gt : ∀ ξ > ξ₀, deriv (deriv U) ξ = -(1 + c) * deriv U ξ := by
    intro ξ hξ
    have habs : deriv (fun y ↦ |U y|) ξ = deriv U ξ := by
      refine EventuallyEq.deriv_eq ?_
      filter_upwards [Ioi_mem_nhds hξ] with y hy
      exact abs_of_pos (hU_pos y hy)
    have h := hode ξ hξ.ne'
    rw [habs] at h
    linarith
  obtain ⟨_, hA_right, hU_right⟩ :=
    right_ray_shock_determination hU_c1 hU_zero hU_pos hU'_gt hode_gt htop
  let V : ℝ → ℝ := fun ξ ↦ -U (-ξ)
  have hV_c1 : ContDiff ℝ 1 V := contDiff_neg.comp (hU_c1.comp contDiff_neg)
  have hV_deriv : deriv V = fun ξ ↦ deriv U (-ξ) := by
    ext ξ
    exact deriv_neg_comp_neg_uniq U ξ
  have hV_deriv2 : ∀ ξ, deriv (deriv V) ξ = -deriv (deriv U) (-ξ) := by
    intro ξ
    rw [hV_deriv]
    exact deriv_comp_neg (f := deriv U) (x := ξ)
  have hV'_gt : DifferentiableOn ℝ (deriv V) (Ioi (-ξ₀)) := by
    rw [hV_deriv]
    refine hU'_lt.comp differentiable_neg.differentiableOn ?_
    intro ξ hξ
    exact mem_Iio.mpr (by linarith [mem_Ioi.mp hξ])
  have hV_ode_gt : ∀ ξ > -ξ₀, deriv (deriv V) ξ = -(1 - c) * deriv V ξ := by
    intro ξ hξ
    have hneg_ξ : -ξ < ξ₀ := by linarith
    have habs : deriv (fun y ↦ |U y|) (-ξ) = -deriv U (-ξ) := by
      refine (EventuallyEq.deriv_eq ?_).trans deriv.neg
      filter_upwards [Iio_mem_nhds hneg_ξ] with y hy
      exact abs_of_neg (hU_neg y hy)
    have h := hode (-ξ) hneg_ξ.ne
    rw [habs] at h
    rw [hV_deriv2 ξ, hV_deriv]
    linarith
  have hV_top : Tendsto V atTop (𝓝 (-uNeg)) :=
    (hbot.comp tendsto_neg_atTop_atBot).neg
  obtain ⟨_, hA_left, hV_right⟩ :=
    right_ray_shock_determination hV_c1
      (by simp [V, hU_zero])
      (fun ξ hξ ↦ neg_pos.mpr (hU_neg (-ξ) (by linarith)))
      hV'_gt hV_ode_gt hV_top
  have hA_left' : deriv U ξ₀ = -uNeg * (1 - c) := by
    simpa [hV_deriv] using hA_left
  have hc_eq : c = viscousShockSpeed uPos uNeg := by
    have hden : uPos - uNeg ≠ 0 := (shock_sub_pos_uniq huNeg huPos).ne'
    have hmatch : uPos * (1 + c) = -uNeg * (1 - c) := hA_right.symm.trans hA_left'
    rw [viscousShockSpeed_def, eq_div_iff hden]
    linarith
  refine ⟨hc_eq, ?_⟩
  ext ξ
  rcases lt_or_ge ξ₀ ξ with hgt | hle
  · rw [hU_right ξ hgt.le, viscousShockProfile_of_lt hgt, hc_eq]
  · have hV_val := hV_right (-ξ) (by linarith)
    simp only [V, neg_neg] at hV_val
    rw [viscousShockProfile_of_le hle]
    have hexp : (1 - viscousShockSpeed uPos uNeg) * (-ξ₀ - -ξ) =
        (1 - viscousShockSpeed uPos uNeg) * (ξ - ξ₀) := by ring
    rw [hc_eq, hexp] at hV_val
    linarith

/-- Complete characterization of single-interface $C^1(\mathbb{R})$ traveling viscous shocks of the
modular Burgers' equation connecting $U_- < 0$ at $-\infty$ to $U_+ > 0$ at $+\infty$. -/
theorem viscousShock_iff {uPos uNeg c ξ₀ : ℝ} {U : ℝ → ℝ}
    (huNeg : uNeg < 0) (huPos : 0 < uPos) :
    (ContDiff ℝ 1 U ∧
      U ξ₀ = 0 ∧
      (∀ ξ < ξ₀, U ξ < 0) ∧
      (∀ ξ > ξ₀, 0 < U ξ) ∧
      DifferentiableOn ℝ (deriv U) (Iio ξ₀) ∧
      DifferentiableOn ℝ (deriv U) (Ioi ξ₀) ∧
      (∀ ξ ≠ ξ₀, -c * deriv U ξ = deriv (fun y ↦ |U y|) ξ + deriv (deriv U) ξ) ∧
      Tendsto U atTop (𝓝 uPos) ∧
      Tendsto U atBot (𝓝 uNeg)) ↔
      c = viscousShockSpeed uPos uNeg ∧ U = viscousShockProfile uPos uNeg ξ₀ := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact viscousShock_unique huNeg huPos h1 h2 h3 h4 h5 h6 h7 h8 h9
  · rintro ⟨rfl, rfl⟩
    refine ⟨contDiff_viscousShockProfile huNeg huPos ξ₀,
      viscousShockProfile_self uPos uNeg ξ₀,
      fun ξ hξ ↦ viscousShockProfile_neg_of_lt huNeg huPos hξ,
      fun ξ hξ ↦ viscousShockProfile_pos_of_gt huNeg huPos hξ,
      fun ξ hξ ↦
        (hasDerivAt_deriv_viscousShockProfile_of_lt hξ).differentiableAt.differentiableWithinAt,
      fun ξ hξ ↦
        (hasDerivAt_deriv_viscousShockProfile_of_gt hξ).differentiableAt.differentiableWithinAt,
      fun ξ hξ ↦ viscousShockProfile_ode huNeg huPos ξ₀ ξ hξ,
      tendsto_viscousShockProfile_atTop huNeg huPos ξ₀,
      tendsto_viscousShockProfile_atBot huNeg huPos ξ₀⟩

private lemma pos_of_gt_of_ne_zero {uPos ξ₀ : ℝ} {U : ℝ → ℝ}
    (huPos : 0 < uPos)
    (hU_cont : Continuous U)
    (hU_ne : ∀ ξ ≠ ξ₀, U ξ ≠ 0)
    (htop : Tendsto U atTop (𝓝 uPos)) :
    ∀ ξ > ξ₀, 0 < U ξ := by
  have hpre : IsPreconnected (U '' Ioi ξ₀) :=
    isPreconnected_Ioi.image U hU_cont.continuousOn
  have hsub : U '' Ioi ξ₀ ⊆ Iio 0 ∪ Ioi 0 := by
    rintro _ ⟨ξ, hξ, rfl⟩
    rcases lt_trichotomy (U ξ) 0 with hlt | heq | hgt
    · exact Or.inl hlt
    · exact False.elim (hU_ne ξ (mem_Ioi.mp hξ).ne' heq)
    · exact Or.inr hgt
  have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi 0) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    linarith [mem_Iio.mp hx1, mem_Ioi.mp hx2]
  obtain ⟨ξ₁, hξ₁_gt, hξ₁_pos⟩ :=
    ((eventually_gt_atTop ξ₀).and (htop.eventually (Ioi_mem_nhds huPos))).exists
  rcases hpre.subset_or_subset isOpen_Iio isOpen_Ioi hdisj hsub with hneg_sub | hpos_sub
  · exfalso
    have hlt : U ξ₁ < 0 := hneg_sub ⟨ξ₁, mem_Ioi.mpr hξ₁_gt, rfl⟩
    linarith
  · intro ξ hξ
    exact hpos_sub ⟨ξ, mem_Ioi.mpr hξ, rfl⟩

private lemma neg_of_lt_of_ne_zero {uNeg ξ₀ : ℝ} {U : ℝ → ℝ}
    (huNeg : uNeg < 0)
    (hU_cont : Continuous U)
    (hU_ne : ∀ ξ ≠ ξ₀, U ξ ≠ 0)
    (hbot : Tendsto U atBot (𝓝 uNeg)) :
    ∀ ξ < ξ₀, U ξ < 0 := by
  have hpre : IsPreconnected (U '' Iio ξ₀) :=
    isPreconnected_Iio.image U hU_cont.continuousOn
  have hsub : U '' Iio ξ₀ ⊆ Iio 0 ∪ Ioi 0 := by
    rintro _ ⟨ξ, hξ, rfl⟩
    rcases lt_trichotomy (U ξ) 0 with hlt | heq | hgt
    · exact Or.inl hlt
    · exact False.elim (hU_ne ξ (mem_Iio.mp hξ).ne heq)
    · exact Or.inr hgt
  have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi 0) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    linarith [mem_Iio.mp hx1, mem_Ioi.mp hx2]
  obtain ⟨ξ₁, hξ₁_lt, hξ₁_neg⟩ :=
    ((eventually_lt_atBot ξ₀).and (hbot.eventually (Iio_mem_nhds huNeg))).exists
  rcases hpre.subset_or_subset isOpen_Iio isOpen_Ioi hdisj hsub with hneg_sub | hpos_sub
  · intro ξ hξ
    exact hneg_sub ⟨ξ, mem_Iio.mpr hξ, rfl⟩
  · exfalso
    have hgt : 0 < U ξ₁ := hpos_sub ⟨ξ₁, mem_Iio.mpr hξ₁_lt, rfl⟩
    linarith

/-- Uniqueness of the traveling viscous shock speed and profile under the single-interface
nonvanishing condition: any $C^1(\mathbb{R})$ profile $U$ vanishing only at $\xi_0$, with
differentiable slope off $\xi_0$ solving the traveling-wave ODE
$-c U' = (|U|)' + U''$ on $\mathbb{R} \setminus \{\xi_0\}$ and asymptotic limits
$U_- < 0 < U_+$ at $\mp \infty$, has speed `viscousShockSpeed uPos uNeg` and profile
`viscousShockProfile uPos uNeg ξ₀`. -/
theorem viscousShock_unique_of_ne_zero {uPos uNeg c ξ₀ : ℝ} {U : ℝ → ℝ}
    (huNeg : uNeg < 0) (huPos : 0 < uPos)
    (hU_c1 : ContDiff ℝ 1 U)
    (hU_zero : U ξ₀ = 0)
    (hU_ne : ∀ ξ ≠ ξ₀, U ξ ≠ 0)
    (hU'_lt : DifferentiableOn ℝ (deriv U) (Iio ξ₀))
    (hU'_gt : DifferentiableOn ℝ (deriv U) (Ioi ξ₀))
    (hode : ∀ ξ ≠ ξ₀, -c * deriv U ξ = deriv (fun y ↦ |U y|) ξ + deriv (deriv U) ξ)
    (htop : Tendsto U atTop (𝓝 uPos))
    (hbot : Tendsto U atBot (𝓝 uNeg)) :
    c = viscousShockSpeed uPos uNeg ∧ U = viscousShockProfile uPos uNeg ξ₀ := by
  have hU_neg : ∀ ξ < ξ₀, U ξ < 0 :=
    neg_of_lt_of_ne_zero huNeg hU_c1.continuous hU_ne hbot
  have hU_pos : ∀ ξ > ξ₀, 0 < U ξ :=
    pos_of_gt_of_ne_zero huPos hU_c1.continuous hU_ne htop
  exact viscousShock_unique huNeg huPos hU_c1 hU_zero hU_neg hU_pos hU'_lt hU'_gt hode htop hbot

/-- Complete characterization of single-interface $C^1(\mathbb{R})$ traveling viscous shocks of the
modular Burgers' equation connecting $U_- < 0$ at $-\infty$ to $U_+ > 0$ at $+\infty$, formulated
with the single-interface nonvanishing condition $U(\xi) \ne 0$ for $\xi \ne \xi_0$. -/
theorem viscousShock_iff_of_ne_zero {uPos uNeg c ξ₀ : ℝ} {U : ℝ → ℝ}
    (huNeg : uNeg < 0) (huPos : 0 < uPos) :
    (ContDiff ℝ 1 U ∧
      U ξ₀ = 0 ∧
      (∀ ξ ≠ ξ₀, U ξ ≠ 0) ∧
      DifferentiableOn ℝ (deriv U) (Iio ξ₀) ∧
      DifferentiableOn ℝ (deriv U) (Ioi ξ₀) ∧
      (∀ ξ ≠ ξ₀, -c * deriv U ξ = deriv (fun y ↦ |U y|) ξ + deriv (deriv U) ξ) ∧
      Tendsto U atTop (𝓝 uPos) ∧
      Tendsto U atBot (𝓝 uNeg)) ↔
      c = viscousShockSpeed uPos uNeg ∧ U = viscousShockProfile uPos uNeg ξ₀ := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact viscousShock_unique_of_ne_zero huNeg huPos h1 h2 h3 h4 h5 h6 h7 h8
  · intro h
    obtain ⟨h1, h2, hneg, hpos, h4, h5, h6, h7, h8⟩ := (viscousShock_iff huNeg huPos).mpr h
    refine ⟨h1, h2, fun ξ hξ ↦ ?_, h4, h5, h6, h7, h8⟩
    rcases lt_or_gt_of_ne hξ with hlt | hgt
    · exact (hneg ξ hlt).ne
    · exact (hpos ξ hgt).ne'

end TravelingShockUniqueness

end Papers.arxiv_2205_06467
