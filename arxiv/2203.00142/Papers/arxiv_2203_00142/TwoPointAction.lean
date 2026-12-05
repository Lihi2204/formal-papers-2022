module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wuchen Li, Hansol Park, "Mean field
   Kuramoto models on graphs", arXiv:2203.00142v1, https://arxiv.org/abs/2203.00142. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00142.TwoPointDynamics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two-Point Variational Action, Coordinate Change, and Explicit Solutions

Formalization of Section 4's transformed-coordinate Hamiltonian ODE, action functionals, explicit
boundary-value minimizer (Proposition 4.2 with action erratum), and discrete divergence
(Proposition 4.3) of `arXiv:2203.00142v1` (*Mean field Kuramoto models on graphs* by Wuchen Li
and Hansol Park) under standard Lean axioms. Variational first variation, Euler–Lagrange critical
points, and the two-node `\eqref{F-17-0}` lift of Proposition 4.1 live in
`Papers.arxiv_2203_00142.TwoPointVariational`, while Example 4.1, entropy
potentials `\eqref{z-5}`, and induced weights `\eqref{z-6}` live in
`Papers.arxiv_2203_00142.TwoPointEntropy`.

## Main declarations

* `Papers.arxiv_2203_00142.SolvesTwoPointHamODEOn`,
  `Papers.arxiv_2203_00142.solvesTwoPointHamODEOn_kuramoto_iff`,
  `Papers.arxiv_2203_00142.twoPointGeneralHamiltonian`,
  `Papers.arxiv_2203_00142.xCoord`, `Papers.arxiv_2203_00142.twoPointAction`,
  `Papers.arxiv_2203_00142.xCoordAction`: general two-point Hamiltonian ODE (`\eqref{F-17-0}`
  reduction, line 949), spatial coordinate transformation (Proposition 4.1, line 984), and
  action functionals (`\eqref{A}` at line 965 and transformed action at lines 996–1000).
* `Papers.arxiv_2203_00142.proposition_4_1_ode`,
  `Papers.arxiv_2203_00142.proposition_4_1_action`: Proposition 4.1 coordinate change
  (`\eqref{z-1-0}`) and action invariance.
* `Papers.arxiv_2203_00142.xCoordAction_quad_unique_minimizer`,
  `Papers.arxiv_2203_00142.xBVP`, `Papers.arxiv_2203_00142.twoPointActionTrue`,
  `Papers.arxiv_2203_00142.proposition_4_2_action_erratum_counterexample`,
  `Papers.arxiv_2203_00142.proposition_4_2_explicit_solution`,
  `Papers.arxiv_2203_00142.twoPointDivergence`,
  `Papers.arxiv_2203_00142.proposition_4_3_divergence`: Propositions 4.2–4.3 and action erratum.

## Source correspondence

- Source file: `perturbation_220301_.tex` (`arXiv:2203.00142v1`).
- Section 4 (, `\eqref{F-17-0}`, `\eqref{A}`, `\eqref{z-1-0}`, Proposition 4.1
  coordinate reduction, Propositions 4.2–4.3, `\eqref{z-4-0}`, `\eqref{z-4}`).

## Formalization Notes

See `README.md#formalization-notes` for the verified counterexample and repair for
Proposition 4.2 (dropped `1/2` in the minimum action display at lines 1057–1059).
-/

public section

namespace Papers.arxiv_2203_00142

open Set Filter Topology MeasureTheory
open scoped BigOperators

section VariationalFormulation

private lemma const_of_hasDerivAt_zero_Icc {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt g 0 t) : g b = g a := by
  rcases hab.eq_or_lt with rfl | hlt
  · rfl
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ (0 : ℝ)) hlt
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hderiv t (Ioo_subset_Icc_self ht))
    rcases div_eq_zero_iff.mp hc.symm with hsub | h0
    · exact sub_eq_zero.mp hsub
    · exact absurd h0 (sub_ne_zero.mpr hlt.ne')

/-- Interval-restricted Hamiltonian two-point ODE system (Section 4, L949) for weight `θ` and
potential `F` on `Icc 0 T`. -/
structure SolvesTwoPointHamODEOn (T : ℝ) (θ F r S : ℝ → ℝ) : Prop where
  deriv_r : ∀ t ∈ Icc 0 T, HasDerivAt r (S t * θ (r t)) t
  deriv_S : ∀ t ∈ Icc 0 T, HasDerivAt S
    (-(1 / 2 : ℝ) * S t ^ 2 * deriv θ (r t) +
      deriv (fun u ↦ (θ u / 2) * deriv F u ^ 2) (r t)) t

/-- For `F(u) = -(κ/2)(u^2 + (1-u)^2)` and differentiable `θ`,
`SolvesTwoPointHamODEOn T θ F r S` is equivalent to `SolvesTwoPointSecondOrderOn T κ θ r S`. -/
theorem solvesTwoPointHamODEOn_kuramoto_iff {T κ : ℝ} {θ r S : ℝ → ℝ}
    (hθdiff : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ θ (r t)) :
    SolvesTwoPointHamODEOn T θ (fun u ↦ -(κ / 2) * (u ^ 2 + (1 - u) ^ 2)) r S ↔
      SolvesTwoPointSecondOrderOn T κ θ r S := by
  let F : ℝ → ℝ := fun u ↦ -(κ / 2) * (u ^ 2 + (1 - u) ^ 2)
  have hFd : ∀ u : ℝ, HasDerivAt F (-κ * (2 * u - 1)) u := fun u ↦
    ((((hasDerivAt_id u).fun_pow 2).fun_add
      (((hasDerivAt_id u).const_sub 1).fun_pow 2)).const_mul (-(κ / 2))).congr_deriv
      (by simp; ring)
  have hF_fn : (fun u ↦ (θ u / 2) * deriv F u ^ 2) =
      fun u ↦ (θ u / 2) * (κ ^ 2 * (2 * u - 1) ^ 2) := by ext u; rw [(hFd u).deriv]; ring
  have hVF_d : ∀ t ∈ Icc 0 T, HasDerivAt (fun u ↦ (θ u / 2) * deriv F u ^ 2)
      ((1 / 2 : ℝ) * κ ^ 2 * (2 * r t - 1) ^ 2 * deriv θ (r t) +
        2 * κ ^ 2 * (2 * r t - 1) * θ (r t)) (r t) := fun t ht ↦ by
    rw [hF_fn]
    have hq : HasDerivAt (fun u ↦ κ ^ 2 * (2 * u - 1) ^ 2) (4 * κ ^ 2 * (2 * r t - 1)) (r t) :=
      ((((hasDerivAt_id (r t)).const_mul 2).sub_const 1).fun_pow 2 |>.const_mul
        (κ ^ 2)).congr_deriv (by simp; ring)
    exact (((hθdiff t ht).hasDerivAt.div_const 2).fun_mul hq).congr_deriv (by ring)
  constructor <;> intro h <;> refine ⟨h.deriv_r, fun t ht ↦ ?_⟩ <;>
    exact (h.deriv_S t ht).congr_deriv (by rw [(hVF_d t ht).deriv]; ring)

/-- General two-point Hamiltonian `ℋ(r, S) = (θ(r)/2)(S^2 - (F'(r))^2)`. -/
noncomputable def twoPointGeneralHamiltonian (θ F : ℝ → ℝ) (r S : ℝ) : ℝ :=
  (θ r / 2) * (S ^ 2 - deriv F r ^ 2)

lemma twoPointGeneralHamiltonian_def (θ F : ℝ → ℝ) (r S : ℝ) :
    twoPointGeneralHamiltonian θ F r S = (θ r / 2) * (S ^ 2 - deriv F r ^ 2) := by rfl

/-- Conservation of `twoPointGeneralHamiltonian` along `SolvesTwoPointHamODEOn T θ F r S`. -/
theorem twoPointHamODEOn_hamiltonian_const {T : ℝ} {θ F r S : ℝ → ℝ}
    (hsol : SolvesTwoPointHamODEOn T θ F r S)
    (hθdiff : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ θ (r t))
    (hVFdiff : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ (fun u ↦ (θ u / 2) * deriv F u ^ 2) (r t)) :
    ∀ t ∈ Icc 0 T, twoPointGeneralHamiltonian θ F (r t) (S t) =
        twoPointGeneralHamiltonian θ F (r 0) (S 0) := fun t ht ↦
  const_of_hasDerivAt_zero_Icc (g := fun u ↦ twoPointGeneralHamiltonian θ F (r u) (S u))
    ht.1 fun s hs ↦ by
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hθs := (hθdiff s hsT).hasDerivAt.comp s (hsol.deriv_r s hsT)
    change HasDerivAt (fun u ↦ θ (r u)) _ s at hθs
    have hVFs := (hVFdiff s hsT).hasDerivAt.comp s (hsol.deriv_r s hsT)
    change HasDerivAt (fun u ↦ (θ (r u) / 2) * deriv F (r u) ^ 2) _ s at hVFs
    have heq : (fun u ↦ twoPointGeneralHamiltonian θ F (r u) (S u)) =
        fun u ↦ (θ (r u) / 2) * S u ^ 2 - (θ (r u) / 2) * deriv F (r u) ^ 2 := by
      ext u; rw [twoPointGeneralHamiltonian_def]; ring
    rw [heq]; exact (((hθs.div_const 2).fun_mul ((hsol.deriv_S s hsT).fun_pow 2)).fun_sub
      hVFs).congr_deriv (by ring)

/-- Transformed spatial coordinate `x(r) = ∫_{1/2}^r θ(u)^{-1/2} du` (Section 4, line 984). -/
noncomputable def xCoord (θ : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ u in (1 / 2 : ℝ)..r, (Real.sqrt (θ u))⁻¹

lemma xCoord_def (θ : ℝ → ℝ) (r : ℝ) :
    xCoord θ r = ∫ u in (1 / 2 : ℝ)..r, (Real.sqrt (θ u))⁻¹ := by rfl

/-- Two-point variational action functional in `r`-coordinates (Proposition 4.1, `\eqref{A}`). -/
noncomputable def twoPointAction (θ F r : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (deriv r t ^ 2 / (2 * θ (r t)) + (θ (r t) / 2) * deriv F (r t) ^ 2)

lemma twoPointAction_def (θ F r : ℝ → ℝ) :
    twoPointAction θ F r =
      ∫ t in (0 : ℝ)..1, (deriv r t ^ 2 / (2 * θ (r t)) + (θ (r t) / 2) * deriv F (r t) ^ 2) := by
  rfl

/-- Transformed Euclidean-coordinate action functional in `x`-coordinates
(Proposition 4.1, lines 996–1000). -/
noncomputable def xCoordAction (Fx x : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ((1 / 2 : ℝ) * deriv x t ^ 2 + (1 / 2 : ℝ) * deriv Fx (x t) ^ 2)

lemma xCoordAction_def (Fx x : ℝ → ℝ) :
    xCoordAction Fx x =
      ∫ t in (0 : ℝ)..1, ((1 / 2 : ℝ) * deriv x t ^ 2 + (1 / 2 : ℝ) * deriv Fx (x t) ^ 2) := by
  rfl

private lemma intervalIntegrable_Icc01 {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    IntervalIntegrable f volume 0 1 :=
  (hf.mono (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).subset).intervalIntegrable

private lemma deriv_quad_half (z : ℝ) : deriv (fun w : ℝ ↦ w ^ 2 / 2) z = z :=
  ((((hasDerivAt_id z).fun_pow 2).div_const 2).congr_deriv (by simp)).deriv

private lemma deriv_half_mul_sq (z : ℝ) : deriv (fun w : ℝ ↦ (1 / 2 : ℝ) * w ^ 2) z = z :=
  ((((hasDerivAt_id z).fun_pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by simp)).deriv

theorem hasDerivAt_xCoord {I : Set ℝ} {θ : ℝ → ℝ} (hI : IsOpen I) (hI_conv : Convex ℝ I)
    (hhalf : (1 / 2 : ℝ) ∈ I) (hθ_cont : ContinuousOn θ I) (hθ_pos : ∀ u ∈ I, 0 < θ u)
    {r : ℝ} (hr : r ∈ I) : HasDerivAt (xCoord θ) (Real.sqrt (θ r))⁻¹ r := by
  have hf_cont : ContinuousOn (fun u ↦ (Real.sqrt (θ u))⁻¹) I :=
    ContinuousOn.inv₀ (fun u hu ↦ (hθ_cont u hu).sqrt)
      fun u hu ↦ (Real.sqrt_pos.mpr (hθ_pos u hu)).ne'
  have hd := intervalIntegral.integral_hasDerivAt_right
    ((hf_cont.mono (hI_conv.ordConnected.uIcc_subset hhalf hr)).intervalIntegrable)
    (ContinuousOn.stronglyMeasurableAtFilter hI hf_cont r hr)
    (hf_cont.continuousAt (hI.mem_nhds hr))
  rwa [show (fun u ↦ ∫ x in (1 / 2 : ℝ)..u, (Real.sqrt (θ x))⁻¹) = xCoord θ from
    funext fun u ↦ (xCoord_def θ u).symm] at hd

theorem strictMonoOn_xCoord {I : Set ℝ} {θ : ℝ → ℝ} (hI : IsOpen I) (hI_conv : Convex ℝ I)
    (hhalf : (1 / 2 : ℝ) ∈ I) (hθ_cont : ContinuousOn θ I) (hθ_pos : ∀ u ∈ I, 0 < θ u) :
    StrictMonoOn (xCoord θ) I :=
  strictMonoOn_of_hasDerivWithinAt_pos hI_conv
    (fun _ hr ↦
      (hasDerivAt_xCoord hI hI_conv hhalf hθ_cont hθ_pos hr).continuousAt.continuousWithinAt)
    (fun _ hr ↦
      (hasDerivAt_xCoord hI hI_conv hhalf hθ_cont hθ_pos (interior_subset hr)).hasDerivWithinAt)
    (fun r hr ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hθ_pos r (interior_subset hr))))

private lemma deriv_comp_xCoord {I : Set ℝ} {θ F Fx : ℝ → ℝ} (hI : IsOpen I)
    (hI_conv : Convex ℝ I) (hhalf : (1 / 2 : ℝ) ∈ I) (hθ_cont : ContinuousOn θ I)
    (hθ_pos : ∀ u ∈ I, 0 < θ u) (hF_comp : ∀ u ∈ I, F u = Fx (xCoord θ u))
    (hFx_diff : ∀ z ∈ xCoord θ '' I, DifferentiableAt ℝ Fx z) {u : ℝ} (hu : u ∈ I) :
    deriv F u = deriv Fx (xCoord θ u) * (Real.sqrt (θ u))⁻¹ ∧
      (θ u / 2) * deriv F u ^ 2 = (1 / 2 : ℝ) * deriv Fx (xCoord θ u) ^ 2 := by
  have hev : F =ᶠ[𝓝 u] fun w ↦ Fx (xCoord θ w) :=
    Filter.eventually_of_mem (hI.mem_nhds hu) fun w hw ↦ hF_comp w hw
  have hdx : HasDerivAt (fun w ↦ Fx (xCoord θ w)) (deriv Fx (xCoord θ u) * (Real.sqrt (θ u))⁻¹)
      u :=
    (hFx_diff _ ⟨u, hu, rfl⟩).hasDerivAt.comp u
      (hasDerivAt_xCoord hI hI_conv hhalf hθ_cont hθ_pos hu)
  have hd : deriv F u = deriv Fx (xCoord θ u) * (Real.sqrt (θ u))⁻¹ := by
    rw [hev.deriv_eq, hdx.deriv]
  refine ⟨hd, ?_⟩; rw [hd, mul_pow, inv_pow, Real.sq_sqrt (hθ_pos u hu).le]
  field_simp [(hθ_pos u hu).ne']

/-- **Proposition 4.1 (ODE reduction, `\eqref{z-1-0}`)**: under `x(t) = xCoord θ (r(t))` and
`F(r) = Fx(x(r))`, a solution `(r, S)` of `SolvesTwoPointHamODEOn 1 θ F r S` transforms to
`dx/dt = S √(θ(r))` and `d²x/dt² = d/dx ((1/2) (F_x'(x))^2)`. -/
theorem proposition_4_1_ode {I : Set ℝ} {θ F Fx r S : ℝ → ℝ} (hI : IsOpen I)
    (hI_conv : Convex ℝ I) (hhalf : (1 / 2 : ℝ) ∈ I) (hθ_cont : ContinuousOn θ I)
    (hθ_pos : ∀ u ∈ I, 0 < θ u) (hθ_diff : ∀ t ∈ Icc 0 1, DifferentiableAt ℝ θ (r t))
    (hr_mem : ∀ t ∈ Icc 0 1, r t ∈ I) (hF_comp : ∀ u ∈ I, F u = Fx (xCoord θ u))
    (hFx_diff : ∀ z ∈ xCoord θ '' I, DifferentiableAt ℝ Fx z)
    (hFx'_diff : ∀ t ∈ Icc 0 1, DifferentiableAt ℝ (deriv Fx) (xCoord θ (r t)))
    (hsol : SolvesTwoPointHamODEOn 1 θ F r S) :
    let x : ℝ → ℝ := fun t ↦ xCoord θ (r t)
    (∀ t ∈ Icc 0 1, HasDerivAt x (S t * Real.sqrt (θ (r t))) t) ∧
    (∀ t ∈ Icc 0 1, HasDerivWithinAt (deriv x)
      (deriv (fun z ↦ (1 / 2 : ℝ) * deriv Fx z ^ 2) (x t)) (Icc 0 1) t) ∧
    (∀ t ∈ Ioo 0 1, HasDerivAt (deriv x)
      (deriv (fun z ↦ (1 / 2 : ℝ) * deriv Fx z ^ 2) (x t)) t) := by
  intro x
  have hx_d : ∀ t ∈ Icc 0 1, HasDerivAt x (S t * Real.sqrt (θ (r t))) t := fun t ht ↦ by
    have hpos := hθ_pos _ (hr_mem t ht)
    refine ((hasDerivAt_xCoord hI hI_conv hhalf hθ_cont hθ_pos (hr_mem t ht)).comp t
      (hsol.deriv_r t ht)).congr_deriv ?_
    have hsq2 : Real.sqrt (θ (r t)) ^ 2 = θ (r t) := Real.sq_sqrt hpos.le
    field_simp [(Real.sqrt_pos.mpr hpos).ne']; rw [hsq2]; ring
  have hS_sq_d : ∀ t ∈ Icc 0 1, HasDerivAt (fun s ↦ S s * Real.sqrt (θ (r s)))
      (deriv (fun z ↦ (1 / 2 : ℝ) * deriv Fx z ^ 2) (x t)) t := fun t ht ↦ by
    have hpos := hθ_pos _ (hr_mem t ht); have hsq_pos := Real.sqrt_pos.mpr hpos
    have hrt_d := ((hθ_diff t ht).hasDerivAt.comp t (hsol.deriv_r t ht)).sqrt hpos.ne'
    change HasDerivAt (fun y ↦ Real.sqrt (θ (r y)))
      (deriv θ (r t) * (S t * θ (r t)) / (2 * Real.sqrt (θ (r t)))) t at hrt_d
    have hev : (fun u ↦ (θ u / 2) * deriv F u ^ 2) =ᶠ[𝓝 (r t)]
        fun u ↦ (1 / 2 : ℝ) * deriv Fx (xCoord θ u) ^ 2 :=
      Filter.eventually_of_mem (hI.mem_nhds (hr_mem t ht)) fun u hu ↦
        (deriv_comp_xCoord hI hI_conv hhalf hθ_cont hθ_pos hF_comp hFx_diff hu).2
    have hFx_sq : HasDerivAt (fun z ↦ (1 / 2 : ℝ) * deriv Fx z ^ 2)
        (deriv Fx (x t) * deriv (deriv Fx) (x t)) (x t) :=
      (((hFx'_diff t ht).hasDerivAt.fun_pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by simp; ring)
    have hcomp_d := hFx_sq.comp (r t)
      (hasDerivAt_xCoord hI hI_conv hhalf hθ_cont hθ_pos (hr_mem t ht))
    change HasDerivAt (fun u ↦ (1 / 2 : ℝ) * deriv Fx (xCoord θ u) ^ 2) _ (r t) at hcomp_d
    have hVF_eq : deriv (fun u ↦ (θ u / 2) * deriv F u ^ 2) (r t) =
        deriv (fun z ↦ (1 / 2 : ℝ) * deriv Fx z ^ 2) (x t) * (Real.sqrt (θ (r t)))⁻¹ := by
      rw [hev.deriv_eq, hcomp_d.deriv, hFx_sq.deriv]
    refine ((hsol.deriv_S t ht).fun_mul hrt_d).congr_deriv ?_
    rw [hVF_eq]; have hsq2 : Real.sqrt (θ (r t)) ^ 2 = θ (r t) := Real.sq_sqrt hpos.le
    field_simp [hsq_pos.ne']; ring_nf; rw [hsq2]; ring
  refine ⟨hx_d, fun t ht ↦ (hS_sq_d t ht).hasDerivWithinAt.congr
      (fun s hs ↦ (hx_d s hs).deriv) (hx_d t ht).deriv,
    fun t ht ↦ (hS_sq_d t (Ioo_subset_Icc_self ht)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦
        (hx_d s (Ioo_subset_Icc_self hs)).deriv)⟩

/-- **Proposition 4.1 (action identity)**: under `x(t) = xCoord θ (r(t))` and `F(r) = Fx(x(r))`,
`twoPointAction θ F r = xCoordAction Fx x`. -/
theorem proposition_4_1_action {I : Set ℝ} {θ F Fx r : ℝ → ℝ} (hI : IsOpen I)
    (hI_conv : Convex ℝ I) (hhalf : (1 / 2 : ℝ) ∈ I) (hθ_cont : ContinuousOn θ I)
    (hθ_pos : ∀ u ∈ I, 0 < θ u) (hr_mem : ∀ t ∈ Icc 0 1, r t ∈ I)
    (hr_diff : ∀ t ∈ Icc 0 1, DifferentiableAt ℝ r t) (hF_comp : ∀ u ∈ I, F u = Fx (xCoord θ u))
    (hFx_diff : ∀ z ∈ xCoord θ '' I, DifferentiableAt ℝ Fx z) :
    twoPointAction θ F r = xCoordAction Fx (fun t ↦ xCoord θ (r t)) := by
  rw [twoPointAction_def, xCoordAction_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have ht' : t ∈ Icc 0 1 := by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht
  have hpos := hθ_pos _ (hr_mem t ht')
  have hdx : HasDerivAt (fun s ↦ xCoord θ (r s)) ((Real.sqrt (θ (r t)))⁻¹ * deriv r t) t :=
    (hasDerivAt_xCoord hI hI_conv hhalf hθ_cont hθ_pos (hr_mem t ht')).comp t
      (hr_diff t ht').hasDerivAt
  have hF2 :=
    (deriv_comp_xCoord hI hI_conv hhalf hθ_cont hθ_pos hF_comp hFx_diff (hr_mem t ht')).2
  rw [hdx.deriv, hF2, mul_pow, inv_pow, Real.sq_sqrt hpos.le]; field_simp [hpos.ne']

/-- Uniqueness and strict minimization of `xCoordAction (fun z ↦ z^2 / 2)` for solutions of
`x'' = x` on `[0, 1]` among `C¹` competitors sharing boundary values. -/
theorem xCoordAction_quad_unique_minimizer {x y : ℝ → ℝ}
    (hx_d : ∀ t ∈ Icc 0 1, HasDerivAt x (deriv x t) t)
    (hx'_d : ∀ t ∈ Icc 0 1, HasDerivAt (deriv x) (x t) t)
    (hy_d : ∀ t ∈ Icc 0 1, HasDerivAt y (deriv y t) t)
    (hy'_c : ContinuousOn (deriv y) (Icc 0 1)) (hy0 : y 0 = x 0) (hy1 : y 1 = x 1) :
    xCoordAction (fun z ↦ z ^ 2 / 2) x ≤ xCoordAction (fun z ↦ z ^ 2 / 2) y ∧
    ((∃ t ∈ Icc 0 1, y t ≠ x t) →
      xCoordAction (fun z ↦ z ^ 2 / 2) x < xCoordAction (fun z ↦ z ^ 2 / 2) y) := by
  have hx_c : ContinuousOn x (Icc 0 1) := fun t ht ↦ (hx_d t ht).continuousAt.continuousWithinAt
  have hx'_c : ContinuousOn (deriv x) (Icc 0 1) := fun t ht ↦
    (hx'_d t ht).continuousAt.continuousWithinAt
  have hy_c : ContinuousOn y (Icc 0 1) := fun t ht ↦ (hy_d t ht).continuousAt.continuousWithinAt
  let P : ℝ → ℝ :=
    fun t ↦ (1 / 2 : ℝ) * (deriv y t - deriv x t) ^ 2 + (1 / 2 : ℝ) * (y t - x t) ^ 2
  have hP_c : ContinuousOn P (Icc 0 1) :=
    (continuousOn_const.mul ((hy'_c.sub hx'_c).pow 2)).add
      (continuousOn_const.mul ((hy_c.sub hx_c).pow 2))
  have hC_c : ContinuousOn (fun t ↦ deriv x t * (deriv y t - deriv x t) + x t * (y t - x t))
      (Icc 0 1) := (hx'_c.mul (hy'_c.sub hx'_c)).add (hx_c.mul (hy_c.sub hx_c))
  have h_cross :
      ∫ t in (0 : ℝ)..1, (deriv x t * (deriv y t - deriv x t) + x t * (y t - x t)) = 0 := by
    have hcd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s ↦ deriv x s * (y s - x s))
        (deriv x t * (deriv y t - deriv x t) + x t * (y t - x t)) t := fun t ht ↦ by
      have ht' : t ∈ Icc (0 : ℝ) 1 := by
        simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht
      exact ((hx'_d t ht').fun_mul ((hy_d t ht').fun_sub (hx_d t ht'))).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hcd (intervalIntegrable_Icc01 hC_c),
      hy0, hy1, sub_self, sub_self, mul_zero, mul_zero, sub_zero]
  have hAx_i : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * deriv x t ^ 2 +
      (1 / 2 : ℝ) * deriv (fun w ↦ w ^ 2 / 2) (x t) ^ 2) volume 0 1 := by
    simp only [deriv_quad_half]
    exact intervalIntegrable_Icc01 ((continuousOn_const.mul (hx'_c.pow 2)).add
      (continuousOn_const.mul (hx_c.pow 2)))
  have hAy_i : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * deriv y t ^ 2 +
      (1 / 2 : ℝ) * deriv (fun w ↦ w ^ 2 / 2) (y t) ^ 2) volume 0 1 := by
    simp only [deriv_quad_half]
    exact intervalIntegrable_Icc01 ((continuousOn_const.mul (hy'_c.pow 2)).add
      (continuousOn_const.mul (hy_c.pow 2)))
  have hdiff : xCoordAction (fun z ↦ z ^ 2 / 2) y - xCoordAction (fun z ↦ z ^ 2 / 2) x =
      ∫ t in (0 : ℝ)..1, P t := by
    rw [xCoordAction_def, xCoordAction_def, ← intervalIntegral.integral_sub hAy_i hAx_i]
    have hsub : (fun t ↦ ((1 / 2 : ℝ) * deriv y t ^ 2 +
          (1 / 2 : ℝ) * deriv (fun w ↦ w ^ 2 / 2) (y t) ^ 2) -
          ((1 / 2 : ℝ) * deriv x t ^ 2 +
          (1 / 2 : ℝ) * deriv (fun w ↦ w ^ 2 / 2) (x t) ^ 2)) =
        fun t ↦ P t + (deriv x t * (deriv y t - deriv x t) + x t * (y t - x t)) := by
      ext t; simp only [deriv_quad_half, P]; ring
    rw [hsub, intervalIntegral.integral_add (intervalIntegrable_Icc01 hP_c)
      (intervalIntegrable_Icc01 hC_c), h_cross, add_zero]
  refine ⟨sub_nonneg.mp (hdiff ▸ intervalIntegral.integral_nonneg zero_le_one
      fun t _ ↦ by dsimp [P]; positivity), fun ⟨t₀, ht₀, hne⟩ ↦ sub_pos.mp ?_⟩
  rw [hdiff]
  exact intervalIntegral.integral_pos zero_lt_one hP_c (fun t _ ↦ by dsimp [P]; positivity)
    ⟨t₀, ht₀, add_pos_of_nonneg_of_pos (by positivity)
      (mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))⟩

/-- Explicit hyperbolic-sine boundary-value path `x*(t) = (x₀ sinh(1-t) + x₁ sinh t) / sinh 1`
(Proposition 4.2, `\eqref{z-4}`). -/
noncomputable def xBVP (x₀ x₁ t : ℝ) : ℝ :=
  (x₀ * Real.sinh (1 - t) + x₁ * Real.sinh t) / Real.sinh 1

lemma xBVP_def (x₀ x₁ t : ℝ) :
    xBVP x₀ x₁ t = (x₀ * Real.sinh (1 - t) + x₁ * Real.sinh t) / Real.sinh 1 := by rfl

/-- True minimum variational action for `F_x(x) = x^2 / 2` (Proposition 4.2, lines 1057–1059). -/
noncomputable def twoPointActionTrue (x₀ x₁ : ℝ) : ℝ :=
  (Real.cosh 1 / (2 * Real.sinh 1)) * (x₀ - x₁) ^ 2 +
    ((Real.cosh 1 - 1) / Real.sinh 1) * x₀ * x₁

lemma twoPointActionTrue_def (x₀ x₁ : ℝ) :
    twoPointActionTrue x₀ x₁ =
      (Real.cosh 1 / (2 * Real.sinh 1)) * (x₀ - x₁) ^ 2 +
        ((Real.cosh 1 - 1) / Real.sinh 1) * x₀ * x₁ := by rfl

/-- Literal printed action display in Proposition 4.2 (lines 1057–1059), erroneously omitting
the `1/2` factor. -/
noncomputable def twoPointActionPrinted (x₀ x₁ : ℝ) : ℝ :=
  (Real.cosh 1 / Real.sinh 1) * (x₀ - x₁) ^ 2 +
    ((2 * Real.cosh 1 - 1) / Real.sinh 1) * x₀ * x₁

lemma twoPointActionPrinted_def (x₀ x₁ : ℝ) :
    twoPointActionPrinted x₀ x₁ =
      (Real.cosh 1 / Real.sinh 1) * (x₀ - x₁) ^ 2 +
        ((2 * Real.cosh 1 - 1) / Real.sinh 1) * x₀ * x₁ := by rfl

lemma hasDerivAt_xBVP (x₀ x₁ t : ℝ) :
    HasDerivAt (xBVP x₀ x₁) ((-x₀ * Real.cosh (1 - t) + x₁ * Real.cosh t) / Real.sinh 1) t := by
  have h1 : HasDerivAt (fun s ↦ Real.sinh (1 - s)) (-Real.cosh (1 - t)) t := by
    simpa using ((hasDerivAt_id t).const_sub 1).sinh
  rw [show xBVP x₀ x₁ = fun s ↦ (x₀ * Real.sinh (1 - s) + x₁ * Real.sinh s) / Real.sinh 1 from
    funext (xBVP_def x₀ x₁)]
  exact (((h1.const_mul x₀).fun_add
    ((Real.hasDerivAt_sinh t).const_mul x₁)).div_const (Real.sinh 1)).congr_deriv (by ring)

lemma hasDerivAt_xBVP' (x₀ x₁ t : ℝ) :
    HasDerivAt (fun s ↦ (-x₀ * Real.cosh (1 - s) + x₁ * Real.cosh s) / Real.sinh 1)
      (xBVP x₀ x₁ t) t := by
  have h1 : HasDerivAt (fun s ↦ Real.cosh (1 - s)) (-Real.sinh (1 - t)) t := by
    simpa using ((hasDerivAt_id t).const_sub 1).cosh
  rw [xBVP_def]
  exact (((h1.const_mul (-x₀)).fun_add
    ((Real.hasDerivAt_cosh t).const_mul x₁)).div_const (Real.sinh 1)).congr_deriv (by ring)

theorem xCoordAction_xBVP_eq_true (x₀ x₁ : ℝ) :
    xCoordAction (fun z ↦ z ^ 2 / 2) (xBVP x₀ x₁) = twoPointActionTrue x₀ x₁ := by
  have hs1 : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.mpr one_pos).ne'
  let v : ℝ → ℝ := fun t ↦ (-x₀ * Real.cosh (1 - t) + x₁ * Real.cosh t) / Real.sinh 1
  have hv_eq : ∀ t : ℝ, deriv (xBVP x₀ x₁) t = v t := fun t ↦ (hasDerivAt_xBVP x₀ x₁ t).deriv
  have hanti : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s ↦ (1 / 2 : ℝ) * xBVP x₀ x₁ s * v s)
      ((1 / 2 : ℝ) * v t ^ 2 + (1 / 2 : ℝ) * xBVP x₀ x₁ t ^ 2) t := fun t _ ↦
    (((hasDerivAt_xBVP x₀ x₁ t).const_mul (1 / 2 : ℝ)).fun_mul
      (hasDerivAt_xBVP' x₀ x₁ t)).congr_deriv (by dsimp [v]; ring)
  have hv_c : Continuous v :=
    ((continuous_const.mul (Real.continuous_cosh.comp (continuous_const.sub continuous_id))).add
      (continuous_const.mul Real.continuous_cosh)).div_const (Real.sinh 1)
  have hx_c : Continuous (xBVP x₀ x₁) :=
    ((continuous_const.mul (Real.continuous_sinh.comp (continuous_const.sub continuous_id))).add
      (continuous_const.mul Real.continuous_sinh)).div_const (Real.sinh 1)
  have hint : IntervalIntegrable
      (fun t ↦ (1 / 2 : ℝ) * v t ^ 2 + (1 / 2 : ℝ) * xBVP x₀ x₁ t ^ 2) volume 0 1 :=
    ((continuous_const.mul (hv_c.pow 2)).add
      (continuous_const.mul (hx_c.pow 2))).intervalIntegrable 0 1
  rw [xCoordAction_def]; simp_rw [deriv_quad_half, hv_eq]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti hint, twoPointActionTrue_def]
  simp only [xBVP_def, v, sub_zero, sub_self, Real.sinh_zero, Real.cosh_zero, mul_zero, zero_add,
    add_zero, mul_one]
  field_simp [hs1]; ring

private lemma twoPointActionTrue_id_form (x₀ x₁ : ℝ) :
    twoPointActionTrue x₀ x₁ =
      ((Real.cosh 1 - 1) * (x₀ ^ 2 + x₁ ^ 2) + (x₀ - x₁) ^ 2) / (2 * Real.sinh 1) := by
  have hs1 : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.mpr one_pos).ne'
  rw [twoPointActionTrue_def]; field_simp [hs1]; ring

theorem twoPointActionTrue_nonneg (x₀ x₁ : ℝ) : 0 ≤ twoPointActionTrue x₀ x₁ := by
  have hs1 : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  have hc1 : 1 < Real.cosh 1 := Real.one_lt_cosh.mpr one_ne_zero
  rw [twoPointActionTrue_id_form]
  exact div_nonneg (add_nonneg (mul_nonneg (sub_pos.mpr hc1).le (by positivity)) (sq_nonneg _))
    (by positivity)

theorem twoPointActionTrue_eq_zero_iff (x₀ x₁ : ℝ) :
    twoPointActionTrue x₀ x₁ = 0 ↔ x₀ = 0 ∧ x₁ = 0 := by
  have hs1 : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  have hc1 : 1 < Real.cosh 1 := Real.one_lt_cosh.mpr one_ne_zero
  rw [twoPointActionTrue_id_form, div_eq_zero_iff, or_iff_left (mul_pos two_pos hs1).ne']
  refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ ↦ by subst h0; subst h1; ring⟩
  have hnn1 : 0 ≤ (Real.cosh 1 - 1) * (x₀ ^ 2 + x₁ ^ 2) :=
    mul_nonneg (sub_pos.mpr hc1).le (by positivity)
  have h1 : (Real.cosh 1 - 1) * (x₀ ^ 2 + x₁ ^ 2) = 0 := by linarith [sq_nonneg (x₀ - x₁)]
  have h2 : x₀ ^ 2 + x₁ ^ 2 = 0 := (mul_eq_zero.mp h1).resolve_left (sub_pos.mpr hc1).ne'
  exact ⟨sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg x₁]) (sq_nonneg x₀)),
    sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg x₀]) (sq_nonneg x₁))⟩

/-- Repaired Proposition 4.2 potential form (L1232–1242): with `ℱ₀ = x₀^2 / 2` and `ℱ₁ = x₁^2 / 2`,
the minimum action equals `(cosh 1 / sinh 1)(ℱ₀ + ℱ₁) ± (2 / sinh 1) √(ℱ₀ ℱ₁)`. -/
theorem twoPointActionTrue_potential_form (x₀ x₁ : ℝ) :
    let F₀ : ℝ := (1 / 2 : ℝ) * x₀ ^ 2
    let F₁ : ℝ := (1 / 2 : ℝ) * x₁ ^ 2
    twoPointActionTrue x₀ x₁ = (Real.cosh 1 / Real.sinh 1) * (F₀ + F₁) +
      if x₀ * x₁ ≤ 0 then (2 / Real.sinh 1) * Real.sqrt (F₀ * F₁)
      else -(2 / Real.sinh 1) * Real.sqrt (F₀ * F₁) := by
  intro F₀ F₁; have hs1 : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.mpr one_pos).ne'
  have hsqrt : Real.sqrt (F₀ * F₁) = (1 / 2 : ℝ) * |x₀ * x₁| := by
    dsimp [F₀, F₁]
    rw [show (1 / 2 : ℝ) * x₀ ^ 2 * ((1 / 2 : ℝ) * x₁ ^ 2) = ((1 / 2 : ℝ) * (x₀ * x₁)) ^ 2 by
        ring,
      Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [twoPointActionTrue_def, hsqrt]
  split_ifs with hsign
  · rw [abs_of_nonpos hsign]; dsimp [F₀, F₁]; field_simp [hs1]; ring
  · rw [abs_of_pos (not_le.mp hsign)]; dsimp [F₀, F₁]; field_simp [hs1]; ring

/-- **Proposition 4.2 Action Erratum Counterexample**: for `θ ≡ 1`, `F(u) = (u - 1/2)^2 / 2`,
and `r₀ = r₁ = 3/4` (`x₀ = x₁ = 1/4`), the admissible constant path `r ≡ 3/4` has action `1/32`,
matching `twoPointActionTrue (1/4) (1/4) ≤ 1/32 < 1/16 < twoPointActionPrinted (1/4) (1/4)`. -/
theorem proposition_4_2_action_erratum_counterexample :
    let θ : ℝ → ℝ := fun _ ↦ 1
    let F : ℝ → ℝ := fun u ↦ (u - 1 / 2) ^ 2 / 2
    let r : ℝ → ℝ := fun _ ↦ 3 / 4
    twoPointAction θ F r = 1 / 32 ∧ xCoord θ (3 / 4) = 1 / 4 ∧
    twoPointActionTrue (xCoord θ (3 / 4)) (xCoord θ (3 / 4)) ≤ twoPointAction θ F r ∧
    twoPointAction θ F r < 1 / 16 ∧
    1 / 16 < twoPointActionPrinted (xCoord θ (3 / 4)) (xCoord θ (3 / 4)) := by
  intro θ F r
  have hx : xCoord θ (3 / 4) = 1 / 4 := by
    rw [xCoord_def]; simp [θ, intervalIntegral.integral_const]; norm_num
  have hFd : deriv F (3 / 4) = 1 / 4 :=
    ((((hasDerivAt_id (3 / 4 : ℝ)).sub_const (1 / 2 : ℝ)).fun_pow 2).div_const 2 |>.congr_deriv
      (by norm_num)).deriv
  have hact : twoPointAction θ F r = 1 / 32 := by
    rw [twoPointAction_def]
    simp only [r, deriv_const', zero_pow two_ne_zero, zero_div, zero_add, hFd, θ]
    norm_num [intervalIntegral.integral_const]
  have hs1 : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  have hmin : twoPointActionTrue (1 / 4) (1 / 4) ≤ 1 / 32 := by
    rw [← xCoordAction_xBVP_eq_true (1 / 4) (1 / 4)]
    have hle := (xCoordAction_quad_unique_minimizer (x := xBVP (1 / 4) (1 / 4))
      (y := fun _ ↦ (1 / 4 : ℝ))
      (fun t _ ↦ (hasDerivAt_xBVP (1 / 4) (1 / 4) t).congr_deriv
        (hasDerivAt_xBVP (1 / 4) (1 / 4) t).deriv.symm)
      (fun t _ ↦ (hasDerivAt_xBVP' (1 / 4) (1 / 4) t).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ (hasDerivAt_xBVP (1 / 4) (1 / 4) s).deriv))
      (fun t _ ↦ (hasDerivAt_const t (1 / 4 : ℝ)).congr_deriv (deriv_const t (1 / 4 : ℝ)).symm)
      (by simp only [deriv_const']; exact continuousOn_const)
      (by simp [xBVP_def, Real.sinh_zero, hs1.ne'])
      (by simp [xBVP_def, Real.sinh_zero, hs1.ne'])).1
    have hconst : xCoordAction (fun z ↦ z ^ 2 / 2) (fun _ ↦ (1 / 4 : ℝ)) = 1 / 32 := by
      rw [xCoordAction_def]; simp only [deriv_const', zero_pow two_ne_zero, mul_zero, zero_add,
        deriv_quad_half]
      norm_num [intervalIntegral.integral_const]
    linarith
  have hprint : 1 / 16 < twoPointActionPrinted (1 / 4) (1 / 4) := by
    rw [twoPointActionPrinted_def]
    have hlt : Real.sinh 1 < Real.cosh 1 := by
      linarith [Real.cosh_sub_sinh 1, Real.exp_pos (-1 : ℝ)]
    have hc1 : 1 < Real.cosh 1 := Real.one_lt_cosh.mpr one_ne_zero
    have hgt1 : 1 < (2 * Real.cosh 1 - 1) / Real.sinh 1 := (one_lt_div hs1).mpr (by linarith)
    nlinarith
  rw [hx, hact]; exact ⟨rfl, rfl, hmin, by norm_num, hprint⟩

private lemma sinh_one_sub_add_sinh_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Real.sinh (1 - t) + Real.sinh t ≤ Real.sinh 1 := by
  have hexp : 2 * (Real.sinh 1 - Real.sinh (1 - t) - Real.sinh t) =
      (1 - Real.exp (-1)) * (Real.exp t - 1) * (Real.exp (1 - t) - 1) := by
    simp only [Real.sinh_eq, Real.exp_neg, Real.exp_sub]
    field_simp [(Real.exp_pos (1 : ℝ)).ne', (Real.exp_pos t).ne']; ring
  have hnn := mul_nonneg (mul_nonneg
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)))
    (sub_nonneg.mpr (Real.one_le_exp ht.1)))
    (sub_nonneg.mpr (Real.one_le_exp (sub_nonneg.mpr ht.2)))
  linarith

private lemma continuousAt_strictMono_inv {f g : ℝ → ℝ} {I : Set ℝ} {a' b' y : ℝ}
    (hsub : Icc a' b' ⊆ I) (hf_mono : StrictMonoOn f I) (hg_spec : ∀ {z : ℝ},
      z ∈ Ioo (f a') (f b') → g z ∈ Ioo a' b' ∧ f (g z) = z)
    (ha' : a' ∈ I) (hb' : b' ∈ I) (hy : y ∈ Ioo (f a') (f b')) : ContinuousAt g y := by
  rw [Metric.continuousAt_iff]; intro ε hε; obtain ⟨hgy_I, hgy_eq⟩ := hg_spec hy
  let ε₁ := min (ε / 2) (min ((g y - a') / 2) ((b' - g y) / 2))
  have hε₁ : 0 < ε₁ := lt_min (half_pos hε)
    (lt_min (half_pos (sub_pos.mpr hgy_I.1)) (half_pos (sub_pos.mpr hgy_I.2)))
  have h1 : ε₁ ≤ ε / 2 := min_le_left _ _
  have h2 : ε₁ ≤ (g y - a') / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : ε₁ ≤ (b' - g y) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let u₁ := g y - ε₁; let u₂ := g y + ε₁
  have hu₁ : u₁ ∈ Ioo a' b' := ⟨by linarith [hgy_I.1], by linarith [hgy_I.2]⟩
  have hu₂ : u₂ ∈ Ioo a' b' := ⟨by linarith [hgy_I.1], by linarith [hgy_I.2]⟩
  have hlt1 : f u₁ < y := hgy_eq ▸ hf_mono (hsub (Ioo_subset_Icc_self hu₁))
    (hsub (Ioo_subset_Icc_self hgy_I)) (by linarith : u₁ < g y)
  have hlt2 : y < f u₂ := hgy_eq ▸ hf_mono (hsub (Ioo_subset_Icc_self hgy_I))
    (hsub (Ioo_subset_Icc_self hu₂)) (by linarith : g y < u₂)
  refine ⟨min (y - f u₁) (f u₂ - y), lt_min (sub_pos.mpr hlt1) (sub_pos.mpr hlt2), fun y' hy' ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hy'
  have hlo : f u₁ < y' := by linarith [min_le_left (y - f u₁) (f u₂ - y)]
  have hhi : y' < f u₂ := by linarith [min_le_right (y - f u₁) (f u₂ - y)]
  obtain ⟨hgy'_I, hgy'_eq⟩ := hg_spec
    ⟨(hf_mono ha' (hsub (Ioo_subset_Icc_self hu₁)) hu₁.1).trans hlo,
      hhi.trans (hf_mono (hsub (Ioo_subset_Icc_self hu₂)) hb' hu₂.2)⟩
  have hu1_lt := (hf_mono.lt_iff_lt (hsub (Ioo_subset_Icc_self hu₁))
    (hsub (Ioo_subset_Icc_self hgy'_I))).mp (hgy'_eq.symm ▸ hlo)
  have hlt_u2 := (hf_mono.lt_iff_lt (hsub (Ioo_subset_Icc_self hgy'_I))
    (hsub (Ioo_subset_Icc_self hu₂))).mp (hgy'_eq.symm ▸ hhi)
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- **Proposition 4.2 (explicit variational minimizer and Hamiltonian solution)**: for open convex
`I ∋ 1/2`, positive `C¹` `θ` on `I`, `r₀, r₁ ∈ I`, and `F(r) = x(r)^2 / 2` on `I`, pulling back
`xBVP (x₀) (x₁)` along `xCoord θ` yields a `C¹` minimizer `(r, S)` solving
`SolvesTwoPointHamODEOn 1 θ F r S` with `r 0 = r₀`, `r 1 = r₁`, and action `twoPointActionTrue`. -/
theorem proposition_4_2_explicit_solution {I : Set ℝ} {θ F : ℝ → ℝ} (hI : IsOpen I)
    (hI_conv : Convex ℝ I) (hhalf : (1 / 2 : ℝ) ∈ I) (hθ_cont : ContinuousOn θ I)
    (hθ_pos : ∀ u ∈ I, 0 < θ u) (hθ_diff : ∀ u ∈ I, DifferentiableAt ℝ θ u)
    {r₀ r₁ : ℝ} (hr₀ : r₀ ∈ I) (hr₁ : r₁ ∈ I)
    (hF_comp : ∀ u ∈ I, F u = (1 / 2 : ℝ) * xCoord θ u ^ 2) :
    ∃ r S : ℝ → ℝ, r 0 = r₀ ∧ r 1 = r₁ ∧ (∀ t ∈ Icc 0 1, r t ∈ I) ∧
      (∀ t ∈ Icc 0 1, xCoord θ (r t) = xBVP (xCoord θ r₀) (xCoord θ r₁) t) ∧
      SolvesTwoPointHamODEOn 1 θ F r S ∧
      twoPointAction θ F r = twoPointActionTrue (xCoord θ r₀) (xCoord θ r₁) ∧
      (∀ y : ℝ → ℝ, (∀ t ∈ Icc 0 1, y t ∈ I) → (∀ t ∈ Icc 0 1, DifferentiableAt ℝ y t) →
        ContinuousOn (deriv y) (Icc 0 1) → y 0 = r₀ → y 1 = r₁ →
        twoPointAction θ F r ≤ twoPointAction θ F y ∧
          ((∃ t ∈ Icc 0 1, y t ≠ r t) → twoPointAction θ F r < twoPointAction θ F y)) := by
  have hmin_mem : ∀ {x y : ℝ}, x ∈ I → y ∈ I → min x y ∈ I := fun {x y} hx hy ↦ by
    rcases le_total x y with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  have hmax_mem : ∀ {x y : ℝ}, x ∈ I → y ∈ I → max x y ∈ I := fun {x y} hx hy ↦ by
    rcases le_total x y with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  let a : ℝ := min (min r₀ r₁) (1 / 2); let b : ℝ := max (max r₀ r₁) (1 / 2)
  have ha_mem : a ∈ I := hmin_mem (hmin_mem hr₀ hr₁) hhalf
  have hb_mem : b ∈ I := hmax_mem (hmax_mem hr₀ hr₁) hhalf
  obtain ⟨δa, hδa_pos, hδa⟩ := Metric.isOpen_iff.mp hI a ha_mem
  obtain ⟨δb, hδb_pos, hδb⟩ := Metric.isOpen_iff.mp hI b hb_mem
  let a' : ℝ := a - δa / 2; let b' : ℝ := b + δb / 2
  have ha'_lt : a' < a := by dsimp [a']; linarith [half_pos hδa_pos]
  have hb_lt' : b < b' := by dsimp [b']; linarith [half_pos hδb_pos]
  have ha'_mem : a' ∈ I := hδa (Metric.mem_ball.mpr (by
    rw [Real.dist_eq, abs_sub_comm]; simp [a', abs_of_pos (half_pos hδa_pos), hδa_pos]))
  have hb'_mem : b' ∈ I := hδb (Metric.mem_ball.mpr (by
    rw [Real.dist_eq]; simp [b', abs_of_pos (half_pos hδb_pos), hδb_pos]))
  have hsub_I : Icc a' b' ⊆ I := hI_conv.ordConnected.out ha'_mem hb'_mem
  have hab' : a' < b' :=
    ha'_lt.trans ((le_trans (min_le_right _ _) (le_max_right _ _)).trans_lt hb_lt')
  have hx_mono := strictMonoOn_xCoord hI hI_conv hhalf hθ_cont hθ_pos
  have hx_cont : ContinuousOn (xCoord θ) (Icc a' b') := fun u hu ↦
    (hasDerivAt_xCoord hI hI_conv hhalf hθ_cont hθ_pos (hsub_I hu)).continuousAt.continuousWithinAt
  let x₀ : ℝ := xCoord θ r₀; let x₁ : ℝ := xCoord θ r₁
  have hx_half : xCoord θ (1 / 2) = 0 := by rw [xCoord_def, intervalIntegral.integral_same]
  have hxa' : xCoord θ a' < min (min x₀ x₁) 0 := (hx_mono ha'_mem ha_mem ha'_lt).trans_le
    (le_min (le_min (hx_mono.monotoneOn ha_mem hr₀ (le_trans (min_le_left _ _) (min_le_left _ _)))
      (hx_mono.monotoneOn ha_mem hr₁ (le_trans (min_le_left _ _) (min_le_right _ _))))
      (hx_half ▸ hx_mono.monotoneOn ha_mem hhalf (min_le_right _ _)))
  have hxb' : max (max x₀ x₁) 0 < xCoord θ b' := (max_le (max_le
    (hx_mono.monotoneOn hr₀ hb_mem (le_trans (le_max_left _ _) (le_max_left _ _)))
    (hx_mono.monotoneOn hr₁ hb_mem (le_trans (le_max_right _ _) (le_max_left _ _))))
    (hx_half ▸ hx_mono.monotoneOn hhalf hb_mem (le_max_right _ _))).trans_lt
    (hx_mono hb_mem hb'_mem hb_lt')
  have h_inv_ex : ∀ y ∈ Ioo (xCoord θ a') (xCoord θ b'), ∃ u ∈ Ioo a' b', xCoord θ u = y := by
    intro y hy
    obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc hab'.le hx_cont ⟨hy.1.le, hy.2.le⟩
    exact ⟨u, ⟨lt_of_le_of_ne hu_mem.1 (fun h ↦ by linarith [h ▸ hu_eq, hy.1]),
      lt_of_le_of_ne hu_mem.2 (fun h ↦ by linarith [h ▸ hu_eq, hy.2])⟩, hu_eq⟩
  let r_of_x : ℝ → ℝ := fun y ↦
    if hy : y ∈ Ioo (xCoord θ a') (xCoord θ b') then Classical.choose (h_inv_ex y hy) else 1 / 2
  have hr_of_x_spec : ∀ {y : ℝ}, y ∈ Ioo (xCoord θ a') (xCoord θ b') →
      r_of_x y ∈ Ioo a' b' ∧ xCoord θ (r_of_x y) = y := fun {y} hy ↦ by
    dsimp only [r_of_x]; split_ifs
    exact Classical.choose_spec (h_inv_ex y hy)
  have hr_of_x_d : ∀ {y : ℝ}, y ∈ Ioo (xCoord θ a') (xCoord θ b') →
      HasDerivAt r_of_x (Real.sqrt (θ (r_of_x y))) y := fun {y} hy ↦ by
    have hry_mem := hsub_I (Ioo_subset_Icc_self (hr_of_x_spec hy).1)
    simpa [inv_inv] using (hasDerivAt_xCoord hI hI_conv hhalf hθ_cont hθ_pos
      hry_mem).of_local_left_inverse (continuousAt_strictMono_inv hsub_I hx_mono
        hr_of_x_spec ha'_mem hb'_mem hy)
      (inv_ne_zero (Real.sqrt_pos.mpr (hθ_pos _ hry_mem)).ne')
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy) fun w hw ↦ (hr_of_x_spec hw).2)
  have hxBVP_in : ∀ t ∈ Icc (0 : ℝ) 1, xBVP x₀ x₁ t ∈ Ioo (xCoord θ a') (xCoord θ b') := by
    intro t ht; have hs1 : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
    let w₀ : ℝ := Real.sinh (1 - t) / Real.sinh 1; let w₁ : ℝ := Real.sinh t / Real.sinh 1
    have hw₀ : 0 ≤ w₀ := div_nonneg (Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr ht.2)) hs1.le
    have hw₁ : 0 ≤ w₁ := div_nonneg (Real.sinh_nonneg_iff.mpr ht.1) hs1.le
    have hws : w₀ + w₁ ≤ 1 := by
      dsimp [w₀, w₁]; rw [← add_div, div_le_one hs1]; exact sinh_one_sub_add_sinh_le ht
    have hrep : xBVP x₀ x₁ t = w₀ * x₀ + w₁ * x₁ + (1 - w₀ - w₁) * 0 := by
      rw [xBVP_def]; dsimp [w₀, w₁]; ring
    have hge : min (min x₀ x₁) 0 ≤ xBVP x₀ x₁ t := by
      rw [hrep]; nlinarith [min_le_left (min x₀ x₁) 0, min_le_right (min x₀ x₁) 0,
        min_le_left x₀ x₁, min_le_right x₀ x₁]
    have hle : xBVP x₀ x₁ t ≤ max (max x₀ x₁) 0 := by
      rw [hrep]; nlinarith [le_max_left (max x₀ x₁) 0, le_max_right (max x₀ x₁) 0,
        le_max_left x₀ x₁, le_max_right x₀ x₁]
    exact ⟨hxa'.trans_le hge, hle.trans_lt hxb'⟩
  let r : ℝ → ℝ := fun t ↦ r_of_x (xBVP x₀ x₁ t)
  let S : ℝ → ℝ := fun t ↦
    ((-x₀ * Real.cosh (1 - t) + x₁ * Real.cosh t) / Real.sinh 1) / Real.sqrt (θ (r t))
  have hr_mem : ∀ t ∈ Icc (0 : ℝ) 1, r t ∈ I := fun t ht ↦
    hsub_I (Ioo_subset_Icc_self (hr_of_x_spec (hxBVP_in t ht)).1)
  have hr_x : ∀ t ∈ Icc (0 : ℝ) 1, xCoord θ (r t) = xBVP x₀ x₁ t := fun t ht ↦
    (hr_of_x_spec (hxBVP_in t ht)).2
  have hs1 : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.mpr one_pos).ne'
  have hr0_eq : r 0 = r₀ := hx_mono.injOn (hr_mem 0 ⟨le_rfl, zero_le_one⟩) hr₀ (by
    rw [hr_x 0 ⟨le_rfl, zero_le_one⟩]; simp [xBVP_def, Real.sinh_zero, hs1, x₀])
  have hr1_eq : r 1 = r₁ := hx_mono.injOn (hr_mem 1 ⟨zero_le_one, le_rfl⟩) hr₁ (by
    rw [hr_x 1 ⟨zero_le_one, le_rfl⟩]; simp [xBVP_def, Real.sinh_zero, hs1, x₁])
  have hr_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt r (S t * θ (r t)) t := fun t ht ↦ by
    have hpos := hθ_pos _ (hr_mem t ht)
    refine ((hr_of_x_d (hxBVP_in t ht)).comp t (hasDerivAt_xBVP x₀ x₁ t)).congr_deriv ?_
    have hsq2 : Real.sqrt (θ (r t)) ^ 2 = θ (r t) := Real.sq_sqrt hpos.le
    dsimp only [S]; dsimp only [r] at hpos hsq2 ⊢
    field_simp [(Real.sqrt_pos.mpr hpos).ne']; rw [hsq2]; ring
  have hFx_d : ∀ z : ℝ, DifferentiableAt ℝ (fun w : ℝ ↦ (1 / 2 : ℝ) * w ^ 2) z := fun z ↦
    (((hasDerivAt_id z).differentiableAt.pow 2).const_mul (1 / 2 : ℝ))
  have hS_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt S
      (-(1 / 2 : ℝ) * S t ^ 2 * deriv θ (r t) +
        deriv (fun u ↦ (θ u / 2) * deriv F u ^ 2) (r t)) t := fun t ht ↦ by
    have hpos := hθ_pos _ (hr_mem t ht); have hsq := Real.sqrt_pos.mpr hpos
    have hrt := ((hθ_diff _ (hr_mem t ht)).hasDerivAt.comp t (hr_d t ht)).sqrt hpos.ne'
    change HasDerivAt (fun s ↦ Real.sqrt (θ (r s)))
      (deriv θ (r t) * (S t * θ (r t)) / (2 * Real.sqrt (θ (r t)))) t at hrt
    have hev : (fun u ↦ (θ u / 2) * deriv F u ^ 2) =ᶠ[𝓝 (r t)]
        fun u ↦ (1 / 2 : ℝ) * xCoord θ u ^ 2 :=
      Filter.eventually_of_mem (hI.mem_nhds (hr_mem t ht)) fun u hu ↦ by
        dsimp only
        rw [(deriv_comp_xCoord hI hI_conv hhalf hθ_cont hθ_pos hF_comp
          (fun z _ ↦ hFx_d z) hu).2, deriv_half_mul_sq]
    have hVF_d : HasDerivAt (fun u ↦ (1 / 2 : ℝ) * xCoord θ u ^ 2)
        (xCoord θ (r t) * (Real.sqrt (θ (r t)))⁻¹) (r t) :=
      ((((hasDerivAt_xCoord hI hI_conv hhalf hθ_cont hθ_pos (hr_mem t ht)).fun_pow 2).const_mul
        (1 / 2 : ℝ))).congr_deriv (by ring)
    have hVF_eq : deriv (fun u ↦ (θ u / 2) * deriv F u ^ 2) (r t) =
        xBVP x₀ x₁ t / Real.sqrt (θ (r t)) := by
      rw [hev.deriv_eq, hVF_d.deriv, hr_x t ht, div_eq_mul_inv]
    refine ((hasDerivAt_xBVP' x₀ x₁ t).div hrt hsq.ne').congr_deriv ?_
    rw [hVF_eq]; dsimp [S]; have hsq2 : Real.sqrt (θ (r t)) ^ 2 = θ (r t) := Real.sq_sqrt hpos.le
    field_simp [hsq.ne']
    rw [show Real.sqrt (θ (r t)) ^ 3 = Real.sqrt (θ (r t)) ^ 2 * Real.sqrt (θ (r t)) by ring,
      hsq2]
    ring
  have hact_eq : twoPointAction θ F r = twoPointActionTrue x₀ x₁ := by
    have h1 := proposition_4_1_action hI hI_conv hhalf hθ_cont hθ_pos hr_mem
      (fun t ht ↦ (hr_d t ht).differentiableAt) hF_comp (fun z _ ↦ hFx_d z)
    have heq_f : (fun w : ℝ ↦ (1 / 2 : ℝ) * w ^ 2) = fun w ↦ w ^ 2 / 2 := by ext w; ring
    have hcongr : xCoordAction (fun w ↦ (1 / 2 : ℝ) * w ^ 2) (fun t ↦ xCoord θ (r t)) =
        xCoordAction (fun w ↦ w ^ 2 / 2) (xBVP x₀ x₁) := by
      rw [xCoordAction_def, xCoordAction_def, heq_f]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have ht' : t ∈ Icc (0 : ℝ) 1 := by
        simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht
      have hpos := hθ_pos _ (hr_mem t ht')
      have hcomp_d : HasDerivAt (fun s ↦ xCoord θ (r s)) (S t * Real.sqrt (θ (r t))) t := by
        refine ((hasDerivAt_xCoord hI hI_conv hhalf hθ_cont hθ_pos (hr_mem t ht')).comp t
          (hr_d t ht')).congr_deriv ?_
        have hsq2 : Real.sqrt (θ (r t)) ^ 2 = θ (r t) := Real.sq_sqrt hpos.le
        field_simp [(Real.sqrt_pos.mpr hpos).ne']; rw [hsq2]; exact mul_comm _ _
      have hS_eq : S t * Real.sqrt (θ (r t)) =
          (-x₀ * Real.cosh (1 - t) + x₁ * Real.cosh t) / Real.sinh 1 := by
        dsimp [S]; field_simp [(Real.sqrt_pos.mpr hpos).ne']
      rw [hcomp_d.deriv, hS_eq, (hasDerivAt_xBVP x₀ x₁ t).deriv, hr_x t ht']
    rw [h1, hcongr, xCoordAction_xBVP_eq_true]
  refine ⟨r, S, hr0_eq, hr1_eq, hr_mem, hr_x, ⟨hr_d, hS_d⟩, hact_eq, ?_⟩
  intro y hy_mem hy_diff hy'_c hy0 hy1
  have hy_act := proposition_4_1_action hI hI_conv hhalf hθ_cont hθ_pos hy_mem hy_diff hF_comp
    (fun z _ ↦ hFx_d z)
  have hxy_d : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ xCoord θ (y s)) (deriv (fun s ↦ xCoord θ (y s)) t) t := fun t ht ↦ by
    have hd := (hasDerivAt_xCoord hI hI_conv hhalf hθ_cont hθ_pos (hy_mem t ht)).comp t
      (hy_diff t ht).hasDerivAt
    rwa [← hd.deriv] at hd
  have hxy'_c : ContinuousOn (deriv (fun s ↦ xCoord θ (y s))) (Icc 0 1) := by
    refine ContinuousOn.congr ?_ fun t ht ↦
      ((hasDerivAt_xCoord hI hI_conv hhalf hθ_cont hθ_pos (hy_mem t ht)).comp t
        (hy_diff t ht).hasDerivAt).deriv
    have hy_c : ContinuousOn y (Icc 0 1) := fun t ht ↦
      (hy_diff t ht).continuousAt.continuousWithinAt
    exact (ContinuousOn.inv₀ (fun t ht ↦ ((hθ_cont.comp hy_c fun u hu ↦ hy_mem u hu) t ht).sqrt)
      fun t ht ↦ (Real.sqrt_pos.mpr (hθ_pos _ (hy_mem t ht))).ne').mul hy'_c
  have heq_f : (fun w : ℝ ↦ (1 / 2 : ℝ) * w ^ 2) = fun w ↦ w ^ 2 / 2 := by ext w; ring
  rw [hy_act, heq_f, hact_eq, ← xCoordAction_xBVP_eq_true x₀ x₁]
  have hmin := xCoordAction_quad_unique_minimizer (x := xBVP x₀ x₁)
    (y := fun s ↦ xCoord θ (y s))
    (fun t _ ↦ (hasDerivAt_xBVP x₀ x₁ t).congr_deriv (hasDerivAt_xBVP x₀ x₁ t).deriv.symm)
    (fun t _ ↦ (hasDerivAt_xBVP' x₀ x₁ t).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ (hasDerivAt_xBVP x₀ x₁ s).deriv))
    hxy_d hxy'_c (by simp [xBVP_def, Real.sinh_zero, hs1, hy0, x₀])
    (by simp [xBVP_def, Real.sinh_zero, hs1, hy1, x₁])
  refine ⟨hmin.1, fun ⟨t₀, ht₀, hne⟩ ↦ hmin.2 ⟨t₀, ht₀, fun heq ↦ hne ?_⟩⟩
  rw [← hr_x t₀ ht₀] at heq
  exact hx_mono.injOn (hy_mem t₀ ht₀) (hr_mem t₀ ht₀) heq

/-- Discrete two-point divergence `D(r₀, r₁) = A(r₀, r₁) - (1/2) A(r₀, r₀) - (1/2) A(r₁, r₁)`
(Proposition 4.3). -/
noncomputable def twoPointDivergence (θ : ℝ → ℝ) (r₀ r₁ : ℝ) : ℝ :=
  twoPointActionTrue (xCoord θ r₀) (xCoord θ r₁) -
    (1 / 2 : ℝ) * twoPointActionTrue (xCoord θ r₀) (xCoord θ r₀) -
    (1 / 2 : ℝ) * twoPointActionTrue (xCoord θ r₁) (xCoord θ r₁)

lemma twoPointDivergence_def (θ : ℝ → ℝ) (r₀ r₁ : ℝ) :
    twoPointDivergence θ r₀ r₁ =
      twoPointActionTrue (xCoord θ r₀) (xCoord θ r₁) -
        (1 / 2 : ℝ) * twoPointActionTrue (xCoord θ r₀) (xCoord θ r₀) -
        (1 / 2 : ℝ) * twoPointActionTrue (xCoord θ r₁) (xCoord θ r₁) := by rfl

/-- **Proposition 4.3**: for open convex `I ∋ 1/2` and positive continuous `θ` on `I`,
`D(r₀, r₁) = (1 / (2 sinh 1)) (∫_{r₀}^{r₁} θ(u)^{-1/2} du)^2`. -/
theorem proposition_4_3_divergence {I : Set ℝ} {θ : ℝ → ℝ} (hI_conv : Convex ℝ I)
    (hhalf : (1 / 2 : ℝ) ∈ I) (hθ_cont : ContinuousOn θ I) (hθ_pos : ∀ u ∈ I, 0 < θ u)
    {r₀ r₁ : ℝ} (hr₀ : r₀ ∈ I) (hr₁ : r₁ ∈ I) :
    twoPointDivergence θ r₀ r₁ =
      (1 / (2 * Real.sinh 1)) * (∫ u in r₀..r₁, (Real.sqrt (θ u))⁻¹) ^ 2 := by
  have hf_cont : ContinuousOn (fun u ↦ (Real.sqrt (θ u))⁻¹) I :=
    ContinuousOn.inv₀ (fun u hu ↦ (hθ_cont u hu).sqrt)
      fun u hu ↦ (Real.sqrt_pos.mpr (hθ_pos u hu)).ne'
  have hsub : xCoord θ r₁ - xCoord θ r₀ = ∫ u in r₀..r₁, (Real.sqrt (θ u))⁻¹ := by
    rw [xCoord_def, xCoord_def, intervalIntegral.integral_interval_sub_left
      ((hf_cont.mono (hI_conv.ordConnected.uIcc_subset hhalf hr₁)).intervalIntegrable)
      ((hf_cont.mono (hI_conv.ordConnected.uIcc_subset hhalf hr₀)).intervalIntegrable)]
  rw [← hsub, twoPointDivergence_def, twoPointActionTrue_def, twoPointActionTrue_def,
    twoPointActionTrue_def]
  field_simp [(Real.sinh_pos_iff.mpr one_pos).ne']; ring

end VariationalFormulation

end Papers.arxiv_2203_00142
