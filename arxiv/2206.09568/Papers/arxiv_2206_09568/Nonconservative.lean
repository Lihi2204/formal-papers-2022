module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuan Anh Dao, Murtazo Nazarov, "Monolithic
   parabolic regularization of the MHD equations and entropy principles", arXiv:2206.09568,
   https://arxiv.org/abs/2206.09568, DOI: https://doi.org/10.1016/j.cma.2022.115269. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09568.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Nonconservative Reformulation and Internal Energy Balance (`arXiv:2206.09568`)

Section 3 finite-difference consistency for the monolithic mass regularization, nonconservative
reformulation of the monolithic regularized MHD system under the solenoidal constraint `∇ ⋅ B = 0`,
and the kinetic, magnetic, and internal energy balance identities leading to the Laplacian internal
energy decomposition in Tuan Anh Dao and Murtazo Nazarov (*Monolithic parabolic regularization of
the MHD equations and entropy principles*, `arXiv:2206.09568`, `manuscript.tex`).

## Main declarations

- **Finite-difference consistency**: `monolithicMassFDStep`, `laxFriedrichsVisc`,
  `laxFriedrichsStep`, `laxFriedrichsStep_eq_rewritten`, `upwindVisc`, `upwindFlux`, `upwindStep`,
  `upwindStep_eq`, `monolithicMassFDStep_sub_div`, `laxFriedrichsVisc_cfl_tendsto`,
  `monolithicMassFDStep_spatial_tendsto`.
- **Nonconservative monolithic MHD equations**: `noncon_rho_of_isMonolithicMhdOn`,
  `noncon_m_of_isMonolithicMhdOn`, `noncon_E_of_isMonolithicMhdOn`, `noncon_B_of_isMonolithicMhdOn`.
- **Energy balance and Laplacian decomposition**: `vecJacobianMat_smul_eq`,
  `vecJacobianMat_momentum_eq`, `spaceDiv_mhdMagEnergyFlux`,
  `noncon_kinetic_energy_of_isMonolithicMhdOn`,
  `noncon_magnetic_energy_of_isMonolithicMhdOn`, `poynting_maxwell_cancellation`,
  `internal_energy_balance_of_isMonolithicMhdOn`, `laplacian_internal_energy_decomp`,
  `internal_energy_balance_expanded_of_isMonolithicMhdOn`.

## Source correspondence

- Section 3: `laxFriedrichsStep`, `laxFriedrichsStep_eq_rewritten`, `upwindStep`,
  `upwindStep_eq`, `monolithicMassFDStep_sub_div`, `laxFriedrichsVisc_cfl_tendsto`,
  `monolithicMassFDStep_spatial_tendsto`.
- Section 3.2 (`\label{eq:noncon_rho}`–`\label{eq:noncon_B}`): `noncon_rho_of_isMonolithicMhdOn`,
  `noncon_m_of_isMonolithicMhdOn`, `noncon_E_of_isMonolithicMhdOn`,
  `noncon_B_of_isMonolithicMhdOn`.
- Proof of `\label{lemma:entropy_equation}` (velocity-gradient identity `G_u`, line 315
  Poynting–Maxwell
  cancellation, and lines 333–335 Laplacian decomposition):
  `vecJacobianMat_momentum_eq`, `noncon_kinetic_energy_of_isMonolithicMhdOn`,
  `noncon_magnetic_energy_of_isMonolithicMhdOn`, `poynting_maxwell_cancellation`,
  `internal_energy_balance_of_isMonolithicMhdOn`, `laplacian_internal_energy_decomp`,
  `internal_energy_balance_expanded_of_isMonolithicMhdOn`.

## Formalization Notes

- In `manuscript.tex` (Section 3, just below `\label{eq:lax_friedrichs_rewritten}`), the prose
  states that under the CFL scaling $\delta t = \calO(\delta x)$, the Lax–Friedrichs viscosity
  $\epsilon_{LF} = \delta x^2 / (2 \delta t)$ vanishes as $\delta x \to \infty$; this should read
  $\delta x \to 0^+$ (recorded in `laxFriedrichsVisc_cfl_tendsto`).
- In `manuscript.tex` (proof of `\label{lemma:entropy_equation}`), the displayed identity between
  `\label{eq:minimum_entropy_s}` and the unnumbered entropy balance immediately following it writes
  $-\nabla \cdot \bl$ (where $\bl := \epsilon \nabla (\rho e)$ already carries $\epsilon$) on the
  right-hand side of a Laplacian combination from which $\epsilon$ was factored out; multiplying the
  entire identity by $\epsilon$ (or replacing $-\nabla \cdot \bl$ by $-\Delta (\rho e)$) makes both
  sides consistent and yields `laplacian_internal_energy_decomp`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2206_09568

open InnerProductSpace Laplacian Matrix
open scoped Gradient Topology

/-! ### Finite-difference consistency for the monolithic mass equation -/

/-- One-dimensional three-point finite-difference step for the monolithic regularized mass
equation `∂_t ρ + ∂_x m = ε ∂_{xx} ρ`. -/
def monolithicMassFDStep (ε δt δx : ℝ) (ρ m : ℤ → ℝ) (i : ℤ) : ℝ :=
  ρ i - (δt / (2 * δx)) * (m (i + 1) - m (i - 1)) +
    ε * (δt / δx ^ 2) * (ρ (i + 1) - 2 * ρ i + ρ (i - 1))

theorem monolithicMassFDStep_def (ε δt δx : ℝ) (ρ m : ℤ → ℝ) (i : ℤ) :
    monolithicMassFDStep ε δt δx ρ m i =
      ρ i - (δt / (2 * δx)) * (m (i + 1) - m (i - 1)) +
        ε * (δt / δx ^ 2) * (ρ (i + 1) - 2 * ρ i + ρ (i - 1)) := rfl

/-- Lax–Friedrichs numerical viscosity coefficient `ε_LF = δx² / (2 δt)`. -/
def laxFriedrichsVisc (δt δx : ℝ) : ℝ := δx ^ 2 / (2 * δt)

theorem laxFriedrichsVisc_def (δt δx : ℝ) : laxFriedrichsVisc δt δx = δx ^ 2 / (2 * δt) := rfl

/-- One-dimensional Lax–Friedrichs step for the mass conservation equation. -/
def laxFriedrichsStep (δt δx : ℝ) (ρ m : ℤ → ℝ) (i : ℤ) : ℝ :=
  (1 / 2 : ℝ) * (ρ (i - 1) + ρ (i + 1)) - (δt / (2 * δx)) * (m (i + 1) - m (i - 1))

theorem laxFriedrichsStep_def (δt δx : ℝ) (ρ m : ℤ → ℝ) (i : ℤ) :
    laxFriedrichsStep δt δx ρ m i =
      (1 / 2 : ℝ) * (ρ (i - 1) + ρ (i + 1)) - (δt / (2 * δx)) * (m (i + 1) - m (i - 1)) := rfl

/-- Rewriting the Lax–Friedrichs step as a central difference plus discrete Laplacian with
viscosity `laxFriedrichsVisc δt δx` for positive step sizes `δt, δx > 0`. -/
theorem laxFriedrichsStep_eq_rewritten {δt δx : ℝ} (hδt : 0 < δt) (hδx : 0 < δx)
    (ρ m : ℤ → ℝ) (i : ℤ) :
    laxFriedrichsStep δt δx ρ m i =
      monolithicMassFDStep (laxFriedrichsVisc δt δx) δt δx ρ m i := by
  rw [laxFriedrichsStep_def, monolithicMassFDStep_def, laxFriedrichsVisc_def]
  field_simp [hδt.ne', hδx.ne']
  ring

/-- Upwind numerical viscosity coefficient `ε_Up = (1 / 2) * δx * uMax`. -/
def upwindVisc (δx uMax : ℝ) : ℝ := (1 / 2 : ℝ) * δx * uMax

theorem upwindVisc_def (δx uMax : ℝ) : upwindVisc δx uMax = (1 / 2 : ℝ) * δx * uMax := rfl

/-- Conservative two-point Rusanov / upwind numerical flux for the mass equation with wave-speed
bound `uMax`. -/
def upwindFlux (uMax ρL ρR mL mR : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (mL + mR) - (1 / 2 : ℝ) * uMax * (ρR - ρL)

theorem upwindFlux_def (uMax ρL ρR mL mR : ℝ) :
    upwindFlux uMax ρL ρR mL mR = (1 / 2 : ℝ) * (mL + mR) - (1 / 2 : ℝ) * uMax * (ρR - ρL) := rfl

/-- One-dimensional conservative upwind step in flux-difference form using `upwindFlux`. -/
def upwindStep (δt δx uMax : ℝ) (ρ m : ℤ → ℝ) (i : ℤ) : ℝ :=
  ρ i - (δt / δx) *
    (upwindFlux uMax (ρ i) (ρ (i + 1)) (m i) (m (i + 1)) -
      upwindFlux uMax (ρ (i - 1)) (ρ i) (m (i - 1)) (m i))

theorem upwindStep_def (δt δx uMax : ℝ) (ρ m : ℤ → ℝ) (i : ℤ) :
    upwindStep δt δx uMax ρ m i =
      ρ i - (δt / δx) *
        (upwindFlux uMax (ρ i) (ρ (i + 1)) (m i) (m (i + 1)) -
          upwindFlux uMax (ρ (i - 1)) (ρ i) (m (i - 1)) (m i)) := rfl

/-- Equivalence of the conservative upwind step with the central-difference plus discrete-Laplacian
monolithic mass step with viscosity `upwindVisc δx uMax` for `δx > 0`. -/
theorem upwindStep_eq {δt δx : ℝ} (hδx : 0 < δx) (uMax : ℝ) (ρ m : ℤ → ℝ) (i : ℤ) :
    upwindStep δt δx uMax ρ m i =
      monolithicMassFDStep (upwindVisc δx uMax) δt δx ρ m i := by
  simp only [upwindStep_def, upwindFlux_def, monolithicMassFDStep_def, upwindVisc_def]
  field_simp [hδx.ne']
  ring

/-- Difference-quotient form of `monolithicMassFDStep` matching the discrete monolithic regularized
mass equation `(ρ_i^{n+1} - ρ_i^n) / δt + (m_{i+1}^n - m_{i-1}^n) / (2 δx) =
ε (ρ_{i+1}^n - 2 ρ_i^n + ρ_{i-1}^n) / δx²`. -/
theorem monolithicMassFDStep_sub_div {ε δt δx : ℝ} (hδt : 0 < δt) (ρ m : ℤ → ℝ) (i : ℤ) :
    (monolithicMassFDStep ε δt δx ρ m i - ρ i) / δt + (m (i + 1) - m (i - 1)) / (2 * δx) =
      ε * ((ρ (i + 1) - 2 * ρ i + ρ (i - 1)) / δx ^ 2) := by
  rw [monolithicMassFDStep_def]
  field_simp [hδt.ne']
  ring

/-- Under the CFL scaling `δt = C * δx` with `C > 0`, the Lax–Friedrichs viscosity coefficient
`laxFriedrichsVisc (C * δx) δx` vanishes as `δx → 0⁺`. -/
theorem laxFriedrichsVisc_cfl_tendsto {C : ℝ} (hC : 0 < C) :
    Filter.Tendsto (fun δx ↦ laxFriedrichsVisc (C * δx) δx) (𝓝[>] 0) (𝓝 0) := by
  have heq : (fun δx ↦ laxFriedrichsVisc (C * δx) δx) =ᶠ[𝓝[>] 0] fun δx ↦ δx / (2 * C) := by
    filter_upwards [self_mem_nhdsWithin] with δx hδx
    have hδx_ne : δx ≠ 0 := ne_of_gt hδx
    rw [laxFriedrichsVisc_def]
    field_simp [hC.ne', hδx_ne]
  refine Filter.Tendsto.congr' heq.symm ?_
  have hlim : Filter.Tendsto (fun δx : ℝ ↦ δx / (2 * C)) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) / (2 * C))) :=
    continuousAt_id.div_const (2 * C)
  rw [zero_div] at hlim
  exact hlim.mono_left nhdsWithin_le_nhds

private lemma centralDiff_tendsto_deriv {m : ℝ → ℝ} {x : ℝ} (hm : DifferentiableAt ℝ m x) :
    Filter.Tendsto (fun h : ℝ ↦ (m (x + h) - m (x - h)) / (2 * h))
      (𝓝[>] 0) (𝓝 (deriv m x)) := by
  have hpos : Filter.Tendsto (fun h : ℝ ↦ h⁻¹ * (m (x + h) - m x)) (𝓝[>] 0) (𝓝 (deriv m x)) :=
    hm.hasDerivAt.tendsto_slope_zero_right
  have hneg_map : Filter.Tendsto (fun h : ℝ ↦ -h) (𝓝[>] (0 : ℝ)) (𝓝[<] 0) :=
    Filter.tendsto_inf.mpr
      ⟨by simpa using (continuousAt_neg (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds,
        Filter.tendsto_principal.mpr
          (by filter_upwards [self_mem_nhdsWithin] with h hh; exact neg_lt_zero.mpr hh)⟩
  have hneg : Filter.Tendsto (fun h : ℝ ↦ (-h)⁻¹ * (m (x + -h) - m x))
      (𝓝[>] 0) (𝓝 (deriv m x)) :=
    hm.hasDerivAt.tendsto_slope_zero_left.comp hneg_map
  have heq : (fun h : ℝ ↦ (m (x + h) - m (x - h)) / (2 * h)) =ᶠ[𝓝[>] 0]
      fun h : ℝ ↦ (1 / 2 : ℝ) * (h⁻¹ * (m (x + h) - m x)) +
        (1 / 2 : ℝ) * ((-h)⁻¹ * (m (x + -h) - m x)) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hne : h ≠ 0 := ne_of_gt hh
    rw [sub_eq_add_neg x h]
    field_simp [hne]
    ring
  refine Filter.Tendsto.congr' heq.symm ?_
  have havg := (hpos.const_mul (1 / 2 : ℝ)).add (hneg.const_mul (1 / 2 : ℝ))
  have hval : (1 / 2 : ℝ) * deriv m x + (1 / 2 : ℝ) * deriv m x = deriv m x := by ring
  rwa [hval] at havg

private lemma secondDiff_tendsto_laplacian {ρ : ℝ → ℝ} {x : ℝ} (hρ : ContDiffAt ℝ 2 ρ x) :
    Filter.Tendsto (fun h : ℝ ↦ (ρ (x + h) - 2 * ρ x + ρ (x - h)) / h ^ 2)
      (𝓝[>] 0) (𝓝 (Δ ρ x)) := by
  have hev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ ρ y :=
    (hρ.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  rcases Metric.eventually_nhds_iff.mp hev with ⟨r, hr, hdiff_ball⟩
  have hρ1 : DifferentiableAt ℝ (deriv ρ) x := by
    have hf1 : DifferentiableAt ℝ (fderiv ℝ ρ) x :=
      (hρ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hdrv : deriv ρ = fun y ↦ fderiv ℝ ρ y 1 := funext fun y ↦ by rw [fderiv_apply_one_eq_deriv]
    rw [hdrv]
    exact hf1.clm_apply (differentiableAt_const (1 : ℝ))
  have hlim_deriv : Filter.Tendsto
      (fun c : ℝ ↦ (deriv ρ (x + c) - deriv ρ (x - c)) / (2 * c)) (𝓝[>] 0) (𝓝 (Δ ρ x)) := by
    rw [laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one]
    exact centralDiff_tendsto_deriv hρ1
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim_deriv ⊢
  intro ε hε
  rcases hlim_deriv ε hε with ⟨δ, hδ, hδ_bound⟩
  refine ⟨min r δ, lt_min hr hδ, fun h hh0 hhr ↦ ?_⟩
  have hh_pos : 0 < h := hh0
  have hh_lt : h < min r δ := by simpa [Real.dist_eq, sub_zero, abs_of_pos hh_pos] using hhr
  have hh_r : h < r := lt_of_lt_of_le hh_lt (min_le_left _ _)
  have hh_δ : h < δ := lt_of_lt_of_le hh_lt (min_le_right _ _)
  let g : ℝ → ℝ := fun s ↦ ρ (x + s) + ρ (x - s) - 2 * ρ x
  have hball_mem : ∀ s ∈ Set.Icc (0 : ℝ) h, x + s ∈ Metric.ball x r ∧ x - s ∈ Metric.ball x r := by
    intro s hs
    have hs_abs : |s| < r := by rw [abs_of_nonneg hs.1]; exact lt_of_le_of_lt hs.2 hh_r
    constructor <;> simpa [Metric.mem_ball, Real.dist_eq] using hs_abs
  have hg_cont : ContinuousOn g (Set.Icc 0 h) := fun s hs ↦
    (((hdiff_ball (hball_mem s hs).1).continuousAt.comp_continuousWithinAt
      (continuousAt_const.add continuousAt_id).continuousWithinAt).add
      ((hdiff_ball (hball_mem s hs).2).continuousAt.comp_continuousWithinAt
        (continuousAt_const.sub continuousAt_id).continuousWithinAt)).sub
      continuousWithinAt_const
  have hg_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) h,
      HasDerivAt g (deriv ρ (x + s) - deriv ρ (x - s)) s := by
    intro s hs
    have hms := hball_mem s ⟨hs.1.le, hs.2.le⟩
    have hp : HasDerivAt (fun s ↦ ρ (x + s)) (deriv ρ (x + s)) s := by
      simpa [Function.comp_def] using
        ((hdiff_ball hms.1).hasDerivAt).comp s ((hasDerivAt_id s).const_add x)
    have hm : HasDerivAt (fun s ↦ ρ (x - s)) (-deriv ρ (x - s)) s := by
      simpa [Function.comp_def] using
        ((hdiff_ball hms.2).hasDerivAt).comp s ((hasDerivAt_const s x).sub (hasDerivAt_id s))
    simpa [g, sub_eq_add_neg] using (hp.fun_add hm).fun_sub (hasDerivAt_const s (2 * ρ x))
  have hq_cont : ContinuousOn (fun s : ℝ ↦ s ^ 2) (Set.Icc 0 h) := by fun_prop
  have hq_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) h, HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * s) s :=
    fun s _ ↦ by simpa using (hasDerivAt_id s).fun_pow 2
  rcases exists_ratio_hasDerivAt_eq_ratio_slope g (fun s ↦ deriv ρ (x + s) - deriv ρ (x - s))
      hh_pos hg_cont hg_deriv (fun s : ℝ ↦ s ^ 2) (fun s : ℝ ↦ 2 * s) hq_cont hq_deriv with
    ⟨c, hc, hratio⟩
  have hc_pos : 0 < c := hc.1
  have hc_lt_δ : c < δ := lt_trans hc.2 hh_δ
  have hslope_eq : (ρ (x + h) - 2 * ρ x + ρ (x - h)) / h ^ 2 =
      (deriv ρ (x + c) - deriv ρ (x - c)) / (2 * c) := by
    have hg0 : g 0 = 0 := by simp [g]; ring
    have hgh : g h = ρ (x + h) - 2 * ρ x + ρ (x - h) := by simp [g]; ring
    rw [hg0, sub_zero, hgh, zero_pow two_ne_zero, sub_zero] at hratio
    have hh_ne : h ≠ 0 := hh_pos.ne'
    have hc_ne : c ≠ 0 := hc_pos.ne'
    field_simp [hh_ne, hc_ne]
    rw [show 2 * (ρ (x + h) - 2 * ρ x + ρ (x - h)) * c =
        (ρ (x + h) - 2 * ρ x + ρ (x - h)) * (2 * c) by ring, ← hratio]
  rw [hslope_eq]
  exact hδ_bound hc_pos (by simpa [Real.dist_eq, sub_zero, abs_of_pos hc_pos] using hc_lt_δ)

/-- Spatial finite-difference consistency of `monolithicMassFDStep`: for a `C²` density `ρ` and
differentiable momentum `m` on `ℝ`, the discrete time increment on a uniform grid of spacing `δx`
converges to `-deriv m x + ε * Δ ρ x` as `δx → 0⁺` for every fixed `δt > 0`. -/
theorem monolithicMassFDStep_spatial_tendsto {ε δt : ℝ} (hδt : 0 < δt) {ρ m : ℝ → ℝ} {x : ℝ}
    (hρ : ContDiffAt ℝ 2 ρ x) (hm : DifferentiableAt ℝ m x) :
    Filter.Tendsto (fun δx : ℝ ↦ (monolithicMassFDStep ε δt δx
        (fun i : ℤ ↦ ρ (x + i * δx)) (fun i : ℤ ↦ m (x + i * δx)) 0 - ρ x) / δt)
      (𝓝[>] 0) (𝓝 (-deriv m x + ε * Δ ρ x)) := by
  have heq : (fun δx : ℝ ↦ (monolithicMassFDStep ε δt δx
        (fun i : ℤ ↦ ρ (x + i * δx)) (fun i : ℤ ↦ m (x + i * δx)) 0 - ρ x) / δt) =ᶠ[𝓝[>] 0]
      fun δx : ℝ ↦ -((m (x + δx) - m (x - δx)) / (2 * δx)) +
        ε * ((ρ (x + δx) - 2 * ρ x + ρ (x - δx)) / δx ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with δx _
    have h0 := monolithicMassFDStep_sub_div (ε := ε) (δx := δx) hδt
      (fun i : ℤ ↦ ρ (x + i * δx)) (fun i : ℤ ↦ m (x + i * δx)) 0
    simp only [Int.cast_zero, zero_mul, add_zero, zero_add, zero_sub, Int.cast_one, one_mul,
      Int.cast_neg, neg_mul] at h0
    rw [← sub_eq_add_neg x δx] at h0
    linarith [h0]
  refine Filter.Tendsto.congr' heq.symm ?_
  exact (centralDiff_tendsto_deriv hm).neg.add ((secondDiff_tendsto_laplacian hρ).const_mul ε)

/-! ### Local differential-operator and calculus helper lemmas -/

private lemma spaceDiv_congr_nhds {d : ℕ} {v w : Vec d → Vec d} {x : Vec d}
    (h : v =ᶠ[𝓝 x] w) : spaceDiv v x = spaceDiv w x := by
  rw [spaceDiv_def, spaceDiv_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (fun y ↦ v y i) =ᶠ[𝓝 x] (fun y ↦ w y i) :=
    h.mono fun y hy ↦ congrArg (fun z : Vec d ↦ z i) hy
  rw [hi.fderiv_eq]

private lemma tensorDiv_congr_nhds {d : ℕ} {S T : Vec d → Matrix (Fin d) (Fin d) ℝ} {x : Vec d}
    (h : S =ᶠ[𝓝 x] T) : tensorDiv S x = tensorDiv T x := by
  ext i
  rw [tensorDiv_apply, tensorDiv_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hji : (fun y ↦ S y j i) =ᶠ[𝓝 x] (fun y ↦ T y j i) :=
    h.mono fun y hy ↦ congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M j i) hy
  rw [hji.fderiv_eq]

private lemma vec_coord_diff {d : ℕ} {v : Vec d → Vec d} {x : Vec d}
    (hv : DifferentiableAt ℝ v x) (i : Fin d) : DifferentiableAt ℝ (fun y ↦ v y i) x :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).differentiableAt.fun_comp' x hv

private lemma mhdVelocity_diff_time {d : ℕ} {U : ℝ → Vec d → MhdState d} {t : ℝ} {x : Vec d}
    (hρ_ne : mhdDensity (U t x) ≠ 0)
    (hρt : DifferentiableAt ℝ (fun s ↦ mhdDensity (U s x)) t)
    (hmt : DifferentiableAt ℝ (fun s ↦ mhdMomentum (U s x)) t) :
    DifferentiableAt ℝ (fun s ↦ mhdVelocity (U s x)) t := by
  have heq : (fun s ↦ mhdVelocity (U s x)) =
      fun s ↦ (mhdDensity (U s x))⁻¹ • mhdMomentum (U s x) :=
    funext fun s ↦ mhdVelocity_def (U s x)
  rw [heq]
  exact (hρt.inv hρ_ne).smul hmt

private lemma mhdVelocity_diff_space {d : ℕ} {U : Vec d → MhdState d} {x : Vec d}
    (hρ_ne : mhdDensity (U x) ≠ 0)
    (hρx : DifferentiableAt ℝ (fun y ↦ mhdDensity (U y)) x)
    (hmx : DifferentiableAt ℝ (fun y ↦ mhdMomentum (U y)) x) :
    DifferentiableAt ℝ (fun y ↦ mhdVelocity (U y)) x := by
  have heq : (fun y ↦ mhdVelocity (U y)) =
      fun y ↦ (mhdDensity (U y))⁻¹ • mhdMomentum (U y) :=
    funext fun y ↦ mhdVelocity_def (U y)
  rw [heq]
  exact (hρx.inv hρ_ne).smul hmx

private lemma mhdSpecificTotalEnergy_diff_time {d : ℕ} {U : ℝ → Vec d → MhdState d} {t : ℝ}
    {x : Vec d} (hρ_ne : mhdDensity (U t x) ≠ 0)
    (hρt : DifferentiableAt ℝ (fun s ↦ mhdDensity (U s x)) t)
    (hEt : DifferentiableAt ℝ (fun s ↦ mhdTotalEnergy (U s x)) t) :
    DifferentiableAt ℝ (fun s ↦ mhdSpecificTotalEnergy (U s x)) t := by
  have heq : (fun s ↦ mhdSpecificTotalEnergy (U s x)) =
      fun s ↦ mhdTotalEnergy (U s x) / mhdDensity (U s x) :=
    funext fun s ↦ mhdSpecificTotalEnergy_def (U s x)
  rw [heq]
  exact hEt.fun_div hρt hρ_ne

private lemma mhdSpecificTotalEnergy_diff_space {d : ℕ} {U : Vec d → MhdState d} {x : Vec d}
    (hρ_ne : mhdDensity (U x) ≠ 0)
    (hρx : DifferentiableAt ℝ (fun y ↦ mhdDensity (U y)) x)
    (hEx : DifferentiableAt ℝ (fun y ↦ mhdTotalEnergy (U y)) x) :
    DifferentiableAt ℝ (fun y ↦ mhdSpecificTotalEnergy (U y)) x := by
  have heq : (fun y ↦ mhdSpecificTotalEnergy (U y)) =
      fun y ↦ mhdTotalEnergy (U y) * (mhdDensity (U y))⁻¹ :=
    funext fun y ↦ by rw [mhdSpecificTotalEnergy_def, div_eq_mul_inv]
  rw [heq]
  exact DifferentiableAt.fun_mul (a := fun y ↦ mhdTotalEnergy (U y))
    (b := fun y ↦ (mhdDensity (U y))⁻¹) hEx (hρx.inv hρ_ne)

private lemma half_norm_sq_diff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] {v : E → G} {x : E}
    (hv : DifferentiableAt ℝ v x) :
    DifferentiableAt ℝ (fun y ↦ (1 / 2 : ℝ) * ‖v y‖ ^ 2) x := by
  rw [show (fun y ↦ (1 / 2 : ℝ) * ‖v y‖ ^ 2) = fun y ↦ (1 / 2 : ℝ) * ⟪v y, v y⟫_ℝ from
    funext fun y ↦ by rw [real_inner_self_eq_norm_sq]]
  exact (hv.inner ℝ hv).const_mul (1 / 2 : ℝ)

private lemma half_norm_sq_fderiv_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] {v : E → G} {x w : E}
    (hv : DifferentiableAt ℝ v x) :
    fderiv ℝ (fun y ↦ (1 / 2 : ℝ) * ‖v y‖ ^ 2) x w = ⟪v x, fderiv ℝ v x w⟫_ℝ := by
  have hinner : (fun y ↦ (1 / 2 : ℝ) * ‖v y‖ ^ 2) = fun y ↦ (1 / 2 : ℝ) * ⟪v y, v y⟫_ℝ :=
    funext fun y ↦ by rw [real_inner_self_eq_norm_sq]
  rw [hinner, fderiv_const_mul (hv.inner ℝ hv), smul_apply, smul_eq_mul,
    fderiv_inner_apply ℝ hv hv, real_inner_comm (fderiv ℝ v x w) (v x)]
  ring

private lemma half_norm_sq_deriv {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {v : ℝ → G} {t : ℝ} (hv : DifferentiableAt ℝ v t) :
    deriv (fun s ↦ (1 / 2 : ℝ) * ‖v s‖ ^ 2) t = ⟪v t, deriv v t⟫_ℝ := by
  have hinner : (fun s ↦ (1 / 2 : ℝ) * ‖v s‖ ^ 2) = fun s ↦ (1 / 2 : ℝ) * ⟪v s, v s⟫_ℝ :=
    funext fun s ↦ by rw [real_inner_self_eq_norm_sq]
  have hd : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ⟪v s, v s⟫_ℝ)
      ((1 / 2 : ℝ) * (⟪v t, deriv v t⟫_ℝ + ⟪deriv v t, v t⟫_ℝ)) t :=
    (hv.hasDerivAt.inner ℝ hv.hasDerivAt).const_mul (1 / 2 : ℝ)
  rw [hinner, hd.deriv, real_inner_comm (deriv v t) (v t)]
  ring

private lemma mhdSpecificKineticEnergy_diff_time {d : ℕ} {U : ℝ → Vec d → MhdState d} {t : ℝ}
    {x : Vec d} (hρ_ne : mhdDensity (U t x) ≠ 0)
    (hρt : DifferentiableAt ℝ (fun s ↦ mhdDensity (U s x)) t)
    (hmt : DifferentiableAt ℝ (fun s ↦ mhdMomentum (U s x)) t) :
    DifferentiableAt ℝ (fun s ↦ mhdSpecificKineticEnergy (U s x)) t := by
  rw [show (fun s ↦ mhdSpecificKineticEnergy (U s x)) =
      fun s ↦ (1 / 2 : ℝ) * ‖mhdVelocity (U s x)‖ ^ 2 from
    funext fun s ↦ mhdSpecificKineticEnergy_def (U s x)]
  exact half_norm_sq_diff (mhdVelocity_diff_time hρ_ne hρt hmt)

private lemma mhdSpecificKineticEnergy_diff_space {d : ℕ} {U : Vec d → MhdState d} {x : Vec d}
    (hρ_ne : mhdDensity (U x) ≠ 0)
    (hρx : DifferentiableAt ℝ (fun y ↦ mhdDensity (U y)) x)
    (hmx : DifferentiableAt ℝ (fun y ↦ mhdMomentum (U y)) x) :
    DifferentiableAt ℝ (fun y ↦ mhdSpecificKineticEnergy (U y)) x := by
  rw [show (fun y ↦ mhdSpecificKineticEnergy (U y)) =
      fun y ↦ (1 / 2 : ℝ) * ‖mhdVelocity (U y)‖ ^ 2 from
    funext fun y ↦ mhdSpecificKineticEnergy_def (U y)]
  exact half_norm_sq_diff (mhdVelocity_diff_space hρ_ne hρx hmx)

private lemma mhdSpecificMagneticEnergy_diff_time {d : ℕ} {U : ℝ → Vec d → MhdState d} {t : ℝ}
    {x : Vec d} (hρ_ne : mhdDensity (U t x) ≠ 0)
    (hρt : DifferentiableAt ℝ (fun s ↦ mhdDensity (U s x)) t)
    (hBt : DifferentiableAt ℝ (fun s ↦ mhdMagnetic (U s x)) t) :
    DifferentiableAt ℝ (fun s ↦ mhdSpecificMagneticEnergy (U s x)) t := by
  rw [show (fun s ↦ mhdSpecificMagneticEnergy (U s x)) =
      fun s ↦ ((1 / 2 : ℝ) * ‖mhdMagnetic (U s x)‖ ^ 2) / mhdDensity (U s x) from
    funext fun s ↦ mhdSpecificMagneticEnergy_def (U s x)]
  exact (half_norm_sq_diff hBt).fun_div hρt hρ_ne

private lemma mhdSpecificMagneticEnergy_diff_space {d : ℕ} {U : Vec d → MhdState d} {x : Vec d}
    (hρ_ne : mhdDensity (U x) ≠ 0)
    (hρx : DifferentiableAt ℝ (fun y ↦ mhdDensity (U y)) x)
    (hBx : DifferentiableAt ℝ (fun y ↦ mhdMagnetic (U y)) x) :
    DifferentiableAt ℝ (fun y ↦ mhdSpecificMagneticEnergy (U y)) x := by
  rw [show (fun y ↦ mhdSpecificMagneticEnergy (U y)) =
      fun y ↦ ((1 / 2 : ℝ) * ‖mhdMagnetic (U y)‖ ^ 2) * (mhdDensity (U y))⁻¹ from
    funext fun y ↦ by rw [mhdSpecificMagneticEnergy_def, div_eq_mul_inv]]
  exact DifferentiableAt.fun_mul (a := fun y ↦ (1 / 2 : ℝ) * ‖mhdMagnetic (U y)‖ ^ 2)
    (b := fun y ↦ (mhdDensity (U y))⁻¹) (half_norm_sq_diff hBx) (hρx.inv hρ_ne)

private lemma mhdMomentum_eventually_eq_smul {d : ℕ} {E : Type*} [TopologicalSpace E]
    (U : E → MhdState d) {x : E} (hρ_ne : mhdDensity (U x) ≠ 0)
    (hρc : ContinuousAt (fun y ↦ mhdDensity (U y)) x) :
    (fun y ↦ mhdMomentum (U y)) =ᶠ[𝓝 x] fun y ↦ mhdDensity (U y) • mhdVelocity (U y) := by
  filter_upwards [hρc.eventually_ne hρ_ne] with y hy
  rw [mhdVelocity_def, smul_inv_smul₀ hy]

private lemma mhdTotalEnergy_eventually_eq_mul {d : ℕ} {E : Type*} [TopologicalSpace E]
    (U : E → MhdState d) {x : E} (hρ_ne : mhdDensity (U x) ≠ 0)
    (hρc : ContinuousAt (fun y ↦ mhdDensity (U y)) x) :
    (fun y ↦ mhdTotalEnergy (U y)) =ᶠ[𝓝 x]
      fun y ↦ mhdDensity (U y) * mhdSpecificTotalEnergy (U y) := by
  filter_upwards [hρc.eventually_ne hρ_ne] with y hy
  rw [mhdSpecificTotalEnergy_def, mul_div_cancel₀ _ hy]

private lemma half_norm_sq_magnetic_eventually_eq_mul {d : ℕ} {E : Type*} [TopologicalSpace E]
    (U : E → MhdState d) {x : E} (hρ_ne : mhdDensity (U x) ≠ 0)
    (hρc : ContinuousAt (fun y ↦ mhdDensity (U y)) x) :
    (fun y ↦ (1 / 2 : ℝ) * ‖mhdMagnetic (U y)‖ ^ 2) =ᶠ[𝓝 x]
      fun y ↦ mhdDensity (U y) * mhdSpecificMagneticEnergy (U y) := by
  filter_upwards [hρc.eventually_ne hρ_ne] with y hy
  rw [mhdSpecificMagneticEnergy_def, mul_div_cancel₀ _ hy]

private lemma mhdSpecificMagneticEnergy_mul_density {d : ℕ} {U : MhdState d}
    (hρ_ne : mhdDensity U ≠ 0) :
    mhdSpecificMagneticEnergy U * mhdDensity U = (1 / 2 : ℝ) * ‖mhdMagnetic U‖ ^ 2 := by
  rw [mhdSpecificMagneticEnergy_def, div_mul_cancel₀ _ hρ_ne]

/-- Spatial Jacobian identity `∇(ρ u) = (∇ρ) ⊗ u + ρ ∇u`. -/
theorem vecJacobianMat_smul_eq {d : ℕ} (ρ : Vec d → ℝ) (u : Vec d → Vec d) (x : Vec d)
    (hρ : DifferentiableAt ℝ ρ x) (hu : DifferentiableAt ℝ u x) :
    vecJacobianMat (fun y ↦ ρ y • u y) x =
      outerProd (spaceGrad ρ x) (u x) + ρ x • vecJacobianMat u x := by
  ext j i
  simp only [vecJacobianMat_apply, PiLp.smul_apply, smul_eq_mul, Matrix.add_apply,
    Matrix.smul_apply, outerProd_apply, spaceGrad_apply]
  rw [fderiv_fun_mul hρ (vec_coord_diff hu i), add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul]
  ring

/-- Viscous velocity-gradient identity `ε ρ ∇u = ε ∇(ρ u) - (ε ∇ρ) ⊗ u` (`G_u`). -/
theorem vecJacobianMat_momentum_eq {d : ℕ} (ε : ℝ) (ρ : Vec d → ℝ) (u : Vec d → Vec d)
    (x : Vec d) (hρ : DifferentiableAt ℝ ρ x) (hu : DifferentiableAt ℝ u x) :
    ε • (ρ x • vecJacobianMat u x) =
      ε • vecJacobianMat (fun y ↦ ρ y • u y) x - outerProd (ε • spaceGrad ρ x) (u x) := by
  rw [vecJacobianMat_smul_eq ρ u x hρ hu, smul_add]
  ext j i
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, outerProd_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

/-- Spatial divergence of `mhdMagEnergyFlux` equals the negated divergence of the Poynting
flux `β ⋅ u`. -/
theorem spaceDiv_mhdMagEnergyFlux {d : ℕ} (U : Vec d → MhdState d) (x : Vec d) :
    spaceDiv (fun y ↦ mhdMagEnergyFlux (U y)) x =
      -spaceDiv (fun y ↦ WithLp.toLp 2
        (maxwellStress (mhdMagnetic (U y)) *ᵥ (mhdVelocity (U y)).ofLp)) x := by
  have heq : (fun y ↦ mhdMagEnergyFlux (U y)) =
      fun y ↦ -WithLp.toLp 2 (maxwellStress (mhdMagnetic (U y)) *ᵥ (mhdVelocity (U y)).ofLp) :=
    funext fun y ↦ by ext i; rw [mhdMagEnergyFlux_def]; rfl
  rw [heq, spaceDiv_neg]

/-! ### Nonconservative reformulation of the monolithic regularized MHD system -/

/-- Nonconservative mass equation `∂_t ρ + u ⋅ ∇ρ + ρ (∇ ⋅ u) = ε Δρ` for a solution of
`IsMonolithicMhdOn` with nonzero density `ρ(t, x) ≠ 0`. -/
theorem noncon_rho_of_isMonolithicMhdOn {d : ℕ} {p : MhdState d → ℝ} {ε : ℝ}
    {U : ℝ → Vec d → MhdState d} {D : Set (ℝ × Vec d)} {t : ℝ} {x : Vec d}
    (hMHD : IsMonolithicMhdOn p ε U D) (hD : (t, x) ∈ D)
    (hρ_ne : mhdDensity (U t x) ≠ 0)
    (hρx : DifferentiableAt ℝ (fun y ↦ mhdDensity (U t y)) x)
    (hmx : DifferentiableAt ℝ (fun y ↦ mhdMomentum (U t y)) x) :
    deriv (fun s ↦ mhdDensity (U s x)) t +
        dirDerivScalar (mhdVelocity (U t x)) (fun y ↦ mhdDensity (U t y)) x +
        mhdDensity (U t x) * spaceDiv (fun y ↦ mhdVelocity (U t y)) x =
      ε * Δ (fun y ↦ mhdDensity (U t y)) x := by
  rcases (isMonolithicMhdOn_iff p ε U D).mp hMHD t x hD with ⟨hMass, _, _, _, _⟩
  have hux : DifferentiableAt ℝ (fun y ↦ mhdVelocity (U t y)) x :=
    mhdVelocity_diff_space hρ_ne hρx hmx
  have hdiv : spaceDiv (fun y ↦ mhdEulerMassFlux (U t y)) x =
      dirDerivScalar (mhdVelocity (U t x)) (fun y ↦ mhdDensity (U t y)) x +
        mhdDensity (U t x) * spaceDiv (fun y ↦ mhdVelocity (U t y)) x := by
    have hflux : (fun y ↦ mhdEulerMassFlux (U t y)) =ᶠ[𝓝 x]
        fun y ↦ mhdDensity (U t y) • mhdVelocity (U t y) := by
      filter_upwards [mhdMomentum_eventually_eq_smul (U t) hρ_ne hρx.continuousAt] with y hy
      rw [mhdEulerMassFlux_def, hy]
    rw [spaceDiv_congr_nhds hflux, spaceDiv_smul_vec hρx hux, dirDerivScalar_def]
  linarith [hMass, hdiv]

/-- Nonconservative momentum equation `ρ (∂_t u + (u ⋅ ∇) u) + u ε Δρ + ∇p - ∇ ⋅ β = ε Δm`
for a solution of `IsMonolithicMhdOn` with nonzero density `ρ(t, x) ≠ 0`. -/
theorem noncon_m_of_isMonolithicMhdOn {d : ℕ} {p : MhdState d → ℝ} {ε : ℝ}
    {U : ℝ → Vec d → MhdState d} {D : Set (ℝ × Vec d)} {t : ℝ} {x : Vec d}
    (hMHD : IsMonolithicMhdOn p ε U D) (hD : (t, x) ∈ D)
    (hρ_ne : mhdDensity (U t x) ≠ 0)
    (hρt : DifferentiableAt ℝ (fun s ↦ mhdDensity (U s x)) t)
    (hmt : DifferentiableAt ℝ (fun s ↦ mhdMomentum (U s x)) t)
    (hρx : DifferentiableAt ℝ (fun y ↦ mhdDensity (U t y)) x)
    (hmx : DifferentiableAt ℝ (fun y ↦ mhdMomentum (U t y)) x)
    (hpx : DifferentiableAt ℝ (fun y ↦ p (U t y)) x) :
    mhdDensity (U t x) • (deriv (fun s ↦ mhdVelocity (U s x)) t +
          dirDerivVec (mhdVelocity (U t x)) (fun y ↦ mhdVelocity (U t y)) x) +
        (ε * Δ (fun y ↦ mhdDensity (U t y)) x) • mhdVelocity (U t x) +
        spaceGrad (fun y ↦ p (U t y)) x -
        tensorDiv (fun y ↦ maxwellStress (mhdMagnetic (U t y))) x =
      ε • Δ (fun y ↦ mhdMomentum (U t y)) x := by
  rcases (isMonolithicMhdOn_iff p ε U D).mp hMHD t x hD with ⟨hMass, hMom, _, _, _⟩
  have hut : DifferentiableAt ℝ (fun s ↦ mhdVelocity (U s x)) t :=
    mhdVelocity_diff_time hρ_ne hρt hmt
  have hux : DifferentiableAt ℝ (fun y ↦ mhdVelocity (U t y)) x :=
    mhdVelocity_diff_space hρ_ne hρx hmx
  have hdmt : deriv (fun s ↦ mhdMomentum (U s x)) t =
      deriv (fun s ↦ mhdDensity (U s x)) t • mhdVelocity (U t x) +
        mhdDensity (U t x) • deriv (fun s ↦ mhdVelocity (U s x)) t := by
    have heq := mhdMomentum_eventually_eq_smul (fun s ↦ U s x) hρ_ne hρt.continuousAt
    rw [heq.deriv_eq, deriv_fun_smul hρt hut, add_comm]
  have hdiv_euler : tensorDiv (fun y ↦ mhdEulerMomFlux p (U t y)) x =
      spaceDiv (fun y ↦ mhdMomentum (U t y)) x • mhdVelocity (U t x) +
        mhdDensity (U t x) • dirDerivVec (mhdVelocity (U t x)) (fun y ↦ mhdVelocity (U t y)) x +
        spaceGrad (fun y ↦ p (U t y)) x := by
    have hsplit : (fun y ↦ mhdEulerMomFlux p (U t y)) =
        fun y ↦ outerProd (mhdMomentum (U t y)) (mhdVelocity (U t y)) +
          p (U t y) • (1 : Matrix (Fin d) (Fin d) ℝ) :=
      funext fun y ↦ mhdEulerMomFlux_def p (U t y)
    have hdiff1 : ∀ j i : Fin d, DifferentiableAt ℝ
        (fun y ↦ outerProd (mhdMomentum (U t y)) (mhdVelocity (U t y)) j i) x := fun j i ↦ by
      simp only [outerProd_apply]
      exact (vec_coord_diff hmx j).mul (vec_coord_diff hux i)
    have hdiff2 : ∀ j i : Fin d, DifferentiableAt ℝ
        (fun y ↦ (p (U t y) • (1 : Matrix (Fin d) (Fin d) ℝ)) j i) x := fun j i ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact hpx.mul (differentiableAt_const _)
    rw [hsplit, tensorDiv_add hdiff1 hdiff2, tensorDiv_outerProd hmx hux, tensorDiv_smul_one]
    have hm_eq : mhdMomentum (U t x) = mhdDensity (U t x) • mhdVelocity (U t x) := by
      rw [mhdVelocity_def, smul_inv_smul₀ hρ_ne]
    rw [hm_eq, map_smul, dirDerivVec_def]
  have hdiv_mass : deriv (fun s ↦ mhdDensity (U s x)) t +
      spaceDiv (fun y ↦ mhdMomentum (U t y)) x = ε * Δ (fun y ↦ mhdDensity (U t y)) x := by
    simpa only [mhdEulerMassFlux_def] using hMass
  rw [hdmt, hdiv_euler, tensorDiv_mhdMagMomFlux] at hMom
  calc
    mhdDensity (U t x) • (deriv (fun s ↦ mhdVelocity (U s x)) t +
          dirDerivVec (mhdVelocity (U t x)) (fun y ↦ mhdVelocity (U t y)) x) +
        (ε * Δ (fun y ↦ mhdDensity (U t y)) x) • mhdVelocity (U t x) +
        spaceGrad (fun y ↦ p (U t y)) x -
        tensorDiv (fun y ↦ maxwellStress (mhdMagnetic (U t y))) x
      = (deriv (fun s ↦ mhdDensity (U s x)) t • mhdVelocity (U t x) +
          mhdDensity (U t x) • deriv (fun s ↦ mhdVelocity (U s x)) t) +
        (spaceDiv (fun y ↦ mhdMomentum (U t y)) x • mhdVelocity (U t x) +
          mhdDensity (U t x) • dirDerivVec (mhdVelocity (U t x)) (fun y ↦ mhdVelocity (U t y)) x +
          spaceGrad (fun y ↦ p (U t y)) x) +
        (-tensorDiv (fun y ↦ maxwellStress (mhdMagnetic (U t y))) x) := by
          rw [← hdiv_mass, add_smul, smul_add]; abel
    _ = ε • Δ (fun y ↦ mhdMomentum (U t y)) x := hMom

/-- Nonconservative total-energy equation
`ρ (∂_t ℰ + u ⋅ ∇ℰ) + ℰ ε Δρ + ∇ ⋅ (p u) + ∇ ⋅ (-β ⋅ u) = ε ΔE` for a solution of
`IsMonolithicMhdOn` with nonzero density `ρ(t, x) ≠ 0`, where `ℰ = E / ρ`. -/
theorem noncon_E_of_isMonolithicMhdOn {d : ℕ} {p : MhdState d → ℝ} {ε : ℝ}
    {U : ℝ → Vec d → MhdState d} {D : Set (ℝ × Vec d)} {t : ℝ} {x : Vec d}
    (hMHD : IsMonolithicMhdOn p ε U D) (hD : (t, x) ∈ D)
    (hρ_ne : mhdDensity (U t x) ≠ 0)
    (hρt : DifferentiableAt ℝ (fun s ↦ mhdDensity (U s x)) t)
    (hEt : DifferentiableAt ℝ (fun s ↦ mhdTotalEnergy (U s x)) t)
    (hρx : DifferentiableAt ℝ (fun y ↦ mhdDensity (U t y)) x)
    (hmx : DifferentiableAt ℝ (fun y ↦ mhdMomentum (U t y)) x)
    (hEx : DifferentiableAt ℝ (fun y ↦ mhdTotalEnergy (U t y)) x)
    (hpx : DifferentiableAt ℝ (fun y ↦ p (U t y)) x) :
    mhdDensity (U t x) * (deriv (fun s ↦ mhdSpecificTotalEnergy (U s x)) t +
          dirDerivScalar (mhdVelocity (U t x)) (fun y ↦ mhdSpecificTotalEnergy (U t y)) x) +
        mhdSpecificTotalEnergy (U t x) * (ε * Δ (fun y ↦ mhdDensity (U t y)) x) +
        spaceDiv (fun y ↦ p (U t y) • mhdVelocity (U t y)) x +
        spaceDiv (fun y ↦ mhdMagEnergyFlux (U t y)) x =
      ε * Δ (fun y ↦ mhdTotalEnergy (U t y)) x := by
  rcases (isMonolithicMhdOn_iff p ε U D).mp hMHD t x hD with ⟨hMass, _, hEng, _, _⟩
  have hℰt : DifferentiableAt ℝ (fun s ↦ mhdSpecificTotalEnergy (U s x)) t :=
    mhdSpecificTotalEnergy_diff_time hρ_ne hρt hEt
  have hℰx : DifferentiableAt ℝ (fun y ↦ mhdSpecificTotalEnergy (U t y)) x :=
    mhdSpecificTotalEnergy_diff_space hρ_ne hρx hEx
  have hux : DifferentiableAt ℝ (fun y ↦ mhdVelocity (U t y)) x :=
    mhdVelocity_diff_space hρ_ne hρx hmx
  have hdEt : deriv (fun s ↦ mhdTotalEnergy (U s x)) t =
      deriv (fun s ↦ mhdDensity (U s x)) t * mhdSpecificTotalEnergy (U t x) +
        mhdDensity (U t x) * deriv (fun s ↦ mhdSpecificTotalEnergy (U s x)) t := by
    have heq := mhdTotalEnergy_eventually_eq_mul (fun s ↦ U s x) hρ_ne hρt.continuousAt
    rw [heq.deriv_eq, deriv_fun_mul hρt hℰt]
  have hdiv_euler : spaceDiv (fun y ↦ mhdEulerEnergyFlux p (U t y)) x =
      mhdDensity (U t x) *
          dirDerivScalar (mhdVelocity (U t x)) (fun y ↦ mhdSpecificTotalEnergy (U t y)) x +
        mhdSpecificTotalEnergy (U t x) * spaceDiv (fun y ↦ mhdMomentum (U t y)) x +
        spaceDiv (fun y ↦ p (U t y) • mhdVelocity (U t y)) x := by
    have heq_flux : (fun y ↦ mhdEulerEnergyFlux p (U t y)) =ᶠ[𝓝 x]
        fun y ↦ mhdSpecificTotalEnergy (U t y) • mhdMomentum (U t y) +
          p (U t y) • mhdVelocity (U t y) := by
      filter_upwards [hρx.continuousAt.eventually_ne hρ_ne] with y hy
      rw [mhdEulerEnergyFlux_def, add_smul, mhdSpecificTotalEnergy_def, div_eq_mul_inv,
        mhdVelocity_def, smul_smul]
    have hdiff1 : DifferentiableAt ℝ
        (fun y ↦ mhdSpecificTotalEnergy (U t y) • mhdMomentum (U t y)) x :=
      hℰx.smul hmx
    have hdiff2 : DifferentiableAt ℝ (fun y ↦ p (U t y) • mhdVelocity (U t y)) x :=
      hpx.smul hux
    rw [spaceDiv_congr_nhds heq_flux, spaceDiv_add hdiff1 hdiff2, spaceDiv_smul_vec hℰx hmx]
    have hm_eq : mhdMomentum (U t x) = mhdDensity (U t x) • mhdVelocity (U t x) := by
      rw [mhdVelocity_def, smul_inv_smul₀ hρ_ne]
    rw [hm_eq, map_smul, smul_eq_mul, dirDerivScalar_def]
  have hdiv_mass : deriv (fun s ↦ mhdDensity (U s x)) t +
      spaceDiv (fun y ↦ mhdMomentum (U t y)) x = ε * Δ (fun y ↦ mhdDensity (U t y)) x := by
    simpa only [mhdEulerMassFlux_def] using hMass
  have hmul : (deriv (fun s ↦ mhdDensity (U s x)) t +
      spaceDiv (fun y ↦ mhdMomentum (U t y)) x) * mhdSpecificTotalEnergy (U t x) =
      (ε * Δ (fun y ↦ mhdDensity (U t y)) x) * mhdSpecificTotalEnergy (U t x) :=
    congrArg (· * mhdSpecificTotalEnergy (U t x)) hdiv_mass
  rw [hdEt, hdiv_euler] at hEng
  linarith [hEng, hmul]

/-- Nonconservative magnetic induction equation `∂_t B + B (∇ ⋅ u) + (u ⋅ ∇) B - (B ⋅ ∇) u = ε ΔB`
for a solution of `IsMonolithicMhdOn` with nonzero density `ρ(t, x) ≠ 0`, explicitly canceling
`(∇ ⋅ B) u` via the divergence-free constraint `∇ ⋅ B = 0`. -/
theorem noncon_B_of_isMonolithicMhdOn {d : ℕ} {p : MhdState d → ℝ} {ε : ℝ}
    {U : ℝ → Vec d → MhdState d} {D : Set (ℝ × Vec d)} {t : ℝ} {x : Vec d}
    (hMHD : IsMonolithicMhdOn p ε U D) (hD : (t, x) ∈ D)
    (hρ_ne : mhdDensity (U t x) ≠ 0)
    (hρx : DifferentiableAt ℝ (fun y ↦ mhdDensity (U t y)) x)
    (hmx : DifferentiableAt ℝ (fun y ↦ mhdMomentum (U t y)) x)
    (hBx : DifferentiableAt ℝ (fun y ↦ mhdMagnetic (U t y)) x) :
    deriv (fun s ↦ mhdMagnetic (U s x)) t +
        spaceDiv (fun y ↦ mhdVelocity (U t y)) x • mhdMagnetic (U t x) +
        dirDerivVec (mhdVelocity (U t x)) (fun y ↦ mhdMagnetic (U t y)) x -
        dirDerivVec (mhdMagnetic (U t x)) (fun y ↦ mhdVelocity (U t y)) x =
      ε • Δ (fun y ↦ mhdMagnetic (U t y)) x := by
  rcases (isMonolithicMhdOn_iff p ε U D).mp hMHD t x hD with ⟨_, _, _, hBeq, hdivB⟩
  have hux : DifferentiableAt ℝ (fun y ↦ mhdVelocity (U t y)) x :=
    mhdVelocity_diff_space hρ_ne hρx hmx
  have hsplit : (fun y ↦ mhdMagBFlux (U t y)) =
      fun y ↦ outerProd (mhdVelocity (U t y)) (mhdMagnetic (U t y)) -
        outerProd (mhdMagnetic (U t y)) (mhdVelocity (U t y)) :=
    funext fun y ↦ mhdMagBFlux_def (U t y)
  have hdiff1 : ∀ j i : Fin d, DifferentiableAt ℝ
      (fun y ↦ outerProd (mhdVelocity (U t y)) (mhdMagnetic (U t y)) j i) x := fun j i ↦ by
    simp only [outerProd_apply]
    exact (vec_coord_diff hux j).mul (vec_coord_diff hBx i)
  have hdiff2 : ∀ j i : Fin d, DifferentiableAt ℝ
      (fun y ↦ outerProd (mhdMagnetic (U t y)) (mhdVelocity (U t y)) j i) x := fun j i ↦ by
    simp only [outerProd_apply]
    exact (vec_coord_diff hBx j).mul (vec_coord_diff hux i)
  rw [hsplit, tensorDiv_sub hdiff1 hdiff2, tensorDiv_outerProd hux hBx,
    tensorDiv_outerProd hBx hux, hdivB, zero_smul, zero_add,
    ← dirDerivVec_def (mhdVelocity (U t x)), ← dirDerivVec_def (mhdMagnetic (U t x))] at hBeq
  simpa only [add_assoc, add_sub_assoc] using hBeq

/-! ### Kinetic, magnetic, and internal energy balance and Laplacian identity -/

/-- Nonconservative kinetic energy equation
`ρ (∂_t ℰ_u + u ⋅ ∇ℰ_u) + ‖u‖² ε Δρ + ⟪u, ∇p⟫ - ⟪u, ∇ ⋅ β⟫ - ε ⟪u, Δm⟫ = 0` obtained by taking
the inner product of the nonconservative momentum equation with `u`. -/
theorem noncon_kinetic_energy_of_isMonolithicMhdOn {d : ℕ} {p : MhdState d → ℝ} {ε : ℝ}
    {U : ℝ → Vec d → MhdState d} {D : Set (ℝ × Vec d)} {t : ℝ} {x : Vec d}
    (hMHD : IsMonolithicMhdOn p ε U D) (hD : (t, x) ∈ D)
    (hρ_ne : mhdDensity (U t x) ≠ 0)
    (hρt : DifferentiableAt ℝ (fun s ↦ mhdDensity (U s x)) t)
    (hmt : DifferentiableAt ℝ (fun s ↦ mhdMomentum (U s x)) t)
    (hρx : DifferentiableAt ℝ (fun y ↦ mhdDensity (U t y)) x)
    (hmx : DifferentiableAt ℝ (fun y ↦ mhdMomentum (U t y)) x)
    (hpx : DifferentiableAt ℝ (fun y ↦ p (U t y)) x) :
    mhdDensity (U t x) * (deriv (fun s ↦ mhdSpecificKineticEnergy (U s x)) t +
          dirDerivScalar (mhdVelocity (U t x)) (fun y ↦ mhdSpecificKineticEnergy (U t y)) x) +
        ‖mhdVelocity (U t x)‖ ^ 2 * (ε * Δ (fun y ↦ mhdDensity (U t y)) x) +
        ⟪mhdVelocity (U t x), spaceGrad (fun y ↦ p (U t y)) x⟫_ℝ -
        ⟪mhdVelocity (U t x), tensorDiv (fun y ↦ maxwellStress (mhdMagnetic (U t y))) x⟫_ℝ -
        ε * ⟪mhdVelocity (U t x), Δ (fun y ↦ mhdMomentum (U t y)) x⟫_ℝ = 0 := by
  have hmom := noncon_m_of_isMonolithicMhdOn hMHD hD hρ_ne hρt hmt hρx hmx hpx
  have hut : DifferentiableAt ℝ (fun s ↦ mhdVelocity (U s x)) t :=
    mhdVelocity_diff_time hρ_ne hρt hmt
  have hux : DifferentiableAt ℝ (fun y ↦ mhdVelocity (U t y)) x :=
    mhdVelocity_diff_space hρ_ne hρx hmx
  have hd_t : deriv (fun s ↦ mhdSpecificKineticEnergy (U s x)) t =
      ⟪mhdVelocity (U t x), deriv (fun s ↦ mhdVelocity (U s x)) t⟫_ℝ := by
    rw [show (fun s ↦ mhdSpecificKineticEnergy (U s x)) =
        fun s ↦ (1 / 2 : ℝ) * ‖mhdVelocity (U s x)‖ ^ 2 from
      funext fun s ↦ mhdSpecificKineticEnergy_def (U s x)]
    exact half_norm_sq_deriv hut
  have hd_x : dirDerivScalar (mhdVelocity (U t x)) (fun y ↦ mhdSpecificKineticEnergy (U t y)) x =
      ⟪mhdVelocity (U t x),
        dirDerivVec (mhdVelocity (U t x)) (fun y ↦ mhdVelocity (U t y)) x⟫_ℝ := by
    rw [dirDerivScalar_def, dirDerivVec_def,
      show (fun y ↦ mhdSpecificKineticEnergy (U t y)) =
        fun y ↦ (1 / 2 : ℝ) * ‖mhdVelocity (U t y)‖ ^ 2 from
      funext fun y ↦ mhdSpecificKineticEnergy_def (U t y)]
    exact half_norm_sq_fderiv_apply hux
  have hinner := congrArg (fun v ↦ ⟪mhdVelocity (U t x), v⟫_ℝ) hmom
  simp only [inner_sub_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    at hinner
  rw [hd_t, hd_x]
  linarith [hinner]

/-- Nonconservative magnetic energy equation
`ρ (∂_t ℰ_B + u ⋅ ∇ℰ_B) + ℰ_B ε Δρ + ℰ_B ρ (∇ ⋅ u) - ⟪B, (B ⋅ ∇) u⟫ - ε ⟪B, ΔB⟫ = 0`
obtained by taking the inner product of the nonconservative magnetic equation with `B`. -/
theorem noncon_magnetic_energy_of_isMonolithicMhdOn {d : ℕ} {p : MhdState d → ℝ} {ε : ℝ}
    {U : ℝ → Vec d → MhdState d} {D : Set (ℝ × Vec d)} {t : ℝ} {x : Vec d}
    (hMHD : IsMonolithicMhdOn p ε U D) (hD : (t, x) ∈ D)
    (hρ_ne : mhdDensity (U t x) ≠ 0)
    (hρt : DifferentiableAt ℝ (fun s ↦ mhdDensity (U s x)) t)
    (hBt : DifferentiableAt ℝ (fun s ↦ mhdMagnetic (U s x)) t)
    (hρx : DifferentiableAt ℝ (fun y ↦ mhdDensity (U t y)) x)
    (hmx : DifferentiableAt ℝ (fun y ↦ mhdMomentum (U t y)) x)
    (hBx : DifferentiableAt ℝ (fun y ↦ mhdMagnetic (U t y)) x) :
    mhdDensity (U t x) * (deriv (fun s ↦ mhdSpecificMagneticEnergy (U s x)) t +
          dirDerivScalar (mhdVelocity (U t x)) (fun y ↦ mhdSpecificMagneticEnergy (U t y)) x) +
        mhdSpecificMagneticEnergy (U t x) * (ε * Δ (fun y ↦ mhdDensity (U t y)) x) +
        mhdSpecificMagneticEnergy (U t x) * mhdDensity (U t x) *
          spaceDiv (fun y ↦ mhdVelocity (U t y)) x -
        ⟪mhdMagnetic (U t x),
          dirDerivVec (mhdMagnetic (U t x)) (fun y ↦ mhdVelocity (U t y)) x⟫_ℝ -
        ε * ⟪mhdMagnetic (U t x), Δ (fun y ↦ mhdMagnetic (U t y)) x⟫_ℝ = 0 := by
  have hrho := noncon_rho_of_isMonolithicMhdOn hMHD hD hρ_ne hρx hmx
  have hB := noncon_B_of_isMonolithicMhdOn hMHD hD hρ_ne hρx hmx hBx
  have hℰBt : DifferentiableAt ℝ (fun s ↦ mhdSpecificMagneticEnergy (U s x)) t :=
    mhdSpecificMagneticEnergy_diff_time hρ_ne hρt hBt
  have hℰBx : DifferentiableAt ℝ (fun y ↦ mhdSpecificMagneticEnergy (U t y)) x :=
    mhdSpecificMagneticEnergy_diff_space hρ_ne hρx hBx
  have hd_t : ⟪mhdMagnetic (U t x), deriv (fun s ↦ mhdMagnetic (U s x)) t⟫_ℝ =
      deriv (fun s ↦ mhdDensity (U s x)) t * mhdSpecificMagneticEnergy (U t x) +
        mhdDensity (U t x) * deriv (fun s ↦ mhdSpecificMagneticEnergy (U s x)) t := by
    have heq := half_norm_sq_magnetic_eventually_eq_mul (fun s ↦ U s x) hρ_ne hρt.continuousAt
    rw [← half_norm_sq_deriv hBt, heq.deriv_eq, deriv_fun_mul hρt hℰBt]
  have hd_x : ⟪mhdMagnetic (U t x),
        dirDerivVec (mhdVelocity (U t x)) (fun y ↦ mhdMagnetic (U t y)) x⟫_ℝ =
      dirDerivScalar (mhdVelocity (U t x)) (fun y ↦ mhdDensity (U t y)) x *
          mhdSpecificMagneticEnergy (U t x) +
        mhdDensity (U t x) *
          dirDerivScalar (mhdVelocity (U t x)) (fun y ↦ mhdSpecificMagneticEnergy (U t y)) x := by
    have heq := half_norm_sq_magnetic_eventually_eq_mul (U t) hρ_ne hρx.continuousAt
    rw [dirDerivVec_def, ← half_norm_sq_fderiv_apply hBx, heq.fderiv_eq,
      fderiv_fun_mul hρx hℰBx, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      dirDerivScalar_def, dirDerivScalar_def]
    ring
  have hinner := congrArg (fun v ↦ ⟪mhdMagnetic (U t x), v⟫_ℝ) hB
  simp only [inner_sub_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    at hinner
  have hBnorm : ‖mhdMagnetic (U t x)‖ ^ 2 =
      2 * (mhdSpecificMagneticEnergy (U t x) * mhdDensity (U t x)) := by
    rw [mhdSpecificMagneticEnergy_mul_density hρ_ne]; ring
  rw [hd_t, hd_x, hBnorm] at hinner
  have hmul := congrArg (mhdSpecificMagneticEnergy (U t x) * ·) hrho
  linarith [hinner, hmul]

/-- Poynting–Maxwell cancellation identity for arbitrary differentiable velocity and magnetic fields
`u, B : Vec d → Vec d`:
`∇ ⋅ ((1 / 2) ‖B‖² u - ⟪B, u⟫ B) + ⟪u, ∇ ⋅ β⟫ - (1 / 2) ‖B‖² (∇ ⋅ u) + ⟪B, (B ⋅ ∇) u⟫ = 0`. -/
private lemma poynting_maxwell_cancellation_fields {d : ℕ} (u B : Vec d → Vec d) (x : Vec d)
    (hu : DifferentiableAt ℝ u x) (hB : DifferentiableAt ℝ B x) :
    spaceDiv (fun y ↦ ((1 / 2 : ℝ) * ‖B y‖ ^ 2) • u y - ⟪B y, u y⟫_ℝ • B y) x +
        ⟪u x, tensorDiv (fun y ↦ maxwellStress (B y)) x⟫_ℝ -
        ((1 / 2 : ℝ) * ‖B x‖ ^ 2) * spaceDiv u x +
        ⟪B x, dirDerivVec (B x) u x⟫_ℝ = 0 := by
  have hB2 : DifferentiableAt ℝ (fun y ↦ (1 / 2 : ℝ) * ‖B y‖ ^ 2) x := half_norm_sq_diff hB
  have hBu : DifferentiableAt ℝ (fun y ↦ ⟪B y, u y⟫_ℝ) x := hB.inner ℝ hu
  have hdiv_poynting :
      spaceDiv (fun y ↦ ((1 / 2 : ℝ) * ‖B y‖ ^ 2) • u y - ⟪B y, u y⟫_ℝ • B y) x =
        ⟪B x, fderiv ℝ B x (u x)⟫_ℝ + ((1 / 2 : ℝ) * ‖B x‖ ^ 2) * spaceDiv u x -
          (⟪B x, fderiv ℝ u x (B x)⟫_ℝ + ⟪fderiv ℝ B x (B x), u x⟫_ℝ +
            ⟪B x, u x⟫_ℝ * spaceDiv B x) := by
    rw [spaceDiv_sub (v := fun y ↦ ((1 / 2 : ℝ) * ‖B y‖ ^ 2) • u y)
        (w := fun y ↦ ⟪B y, u y⟫_ℝ • B y) (hB2.smul hu) (hBu.smul hB),
      spaceDiv_smul_vec hB2 hu, spaceDiv_smul_vec hBu hB, half_norm_sq_fderiv_apply hB,
      fderiv_inner_apply ℝ hB hu]
  have hdiv_maxwell : tensorDiv (fun y ↦ maxwellStress (B y)) x =
      spaceGrad (fun y ↦ -(1 / 2 : ℝ) * ‖B y‖ ^ 2) x +
        spaceDiv B x • B x + fderiv ℝ B x (B x) := by
    have hsplit : (fun y ↦ maxwellStress (B y)) =
        fun y ↦ (-(1 / 2 : ℝ) * ‖B y‖ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) +
          outerProd (B y) (B y) :=
      funext fun y ↦ maxwellStress_def (B y)
    have hdiff1 : ∀ j i : Fin d, DifferentiableAt ℝ
        (fun y ↦ ((-(1 / 2 : ℝ) * ‖B y‖ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) j i) x :=
      fun j i ↦ by
        simp only [Matrix.smul_apply, smul_eq_mul, neg_mul]
        have hB2_neg : DifferentiableAt ℝ (fun y ↦ -((1 / 2 : ℝ) * ‖B y‖ ^ 2 *
            (1 : Matrix (Fin d) (Fin d) ℝ) j i)) x :=
          (hB2.mul (differentiableAt_const _)).neg
        exact hB2_neg
    have hdiff2 : ∀ j i : Fin d, DifferentiableAt ℝ
        (fun y ↦ outerProd (B y) (B y) j i) x := fun j i ↦ by
      simp only [outerProd_apply]
      exact (vec_coord_diff hB j).mul (vec_coord_diff hB i)
    rw [hsplit, tensorDiv_add hdiff1 hdiff2, tensorDiv_smul_one, tensorDiv_outerProd hB hB,
      add_assoc]
  have hgrad_neg : ⟪u x, spaceGrad (fun y ↦ -(1 / 2 : ℝ) * ‖B y‖ ^ 2) x⟫_ℝ =
      -⟪B x, fderiv ℝ B x (u x)⟫_ℝ := by
    rw [real_inner_comm, spaceGrad_inner_eq_fderiv,
      show (fun y ↦ -(1 / 2 : ℝ) * ‖B y‖ ^ 2) = fun y ↦ -((1 / 2 : ℝ) * ‖B y‖ ^ 2) from
        funext fun y ↦ by ring,
      fderiv_fun_neg, neg_apply, half_norm_sq_fderiv_apply hB]
  rw [hdiv_poynting, hdiv_maxwell, inner_add_right, inner_add_right, hgrad_neg,
    inner_smul_right, real_inner_comm (u x) (fderiv ℝ B x (B x)),
    real_inner_comm (u x) (B x), dirDerivVec_def]
  ring

/-- Poynting–Maxwell cancellation identity for an MHD state field `U : Vec d → MhdState d`:
`∇ ⋅ F_mag^E(U) + ⟪u, ∇ ⋅ β⟫ - (1 / 2) ‖B‖² (∇ ⋅ u) + ⟪B, (B ⋅ ∇) u⟫ = 0`. -/
theorem poynting_maxwell_cancellation {d : ℕ} (U : Vec d → MhdState d) (x : Vec d)
    (hu : DifferentiableAt ℝ (fun y ↦ mhdVelocity (U y)) x)
    (hB : DifferentiableAt ℝ (fun y ↦ mhdMagnetic (U y)) x) :
    spaceDiv (fun y ↦ mhdMagEnergyFlux (U y)) x +
        ⟪mhdVelocity (U x), tensorDiv (fun y ↦ maxwellStress (mhdMagnetic (U y))) x⟫_ℝ -
        ((1 / 2 : ℝ) * ‖mhdMagnetic (U x)‖ ^ 2) * spaceDiv (fun y ↦ mhdVelocity (U y)) x +
        ⟪mhdMagnetic (U x),
          dirDerivVec (mhdMagnetic (U x)) (fun y ↦ mhdVelocity (U y)) x⟫_ℝ = 0 := by
  have heq : (fun y ↦ mhdMagEnergyFlux (U y)) =
      fun y ↦ ((1 / 2 : ℝ) * ‖mhdMagnetic (U y)‖ ^ 2) • mhdVelocity (U y) -
        ⟪mhdMagnetic (U y), mhdVelocity (U y)⟫_ℝ • mhdMagnetic (U y) :=
    funext fun y ↦ mhdMagEnergyFlux_eq (U y)
  rw [heq]
  exact poynting_maxwell_cancellation_fields (fun y ↦ mhdVelocity (U y))
    (fun y ↦ mhdMagnetic (U y)) x hu hB

/-- Nonconservative internal energy balance equation
`ρ (∂_t e + u ⋅ ∇e) + (e - (1 / 2) ‖u‖²) ε Δρ + p (∇ ⋅ u) - ε ΔE + ε ⟪u, Δm⟫ + ε ⟪B, ΔB⟫ = 0`
for a solution of `IsMonolithicMhdOn` with nonzero density `ρ(t, x) ≠ 0`. -/
theorem internal_energy_balance_of_isMonolithicMhdOn {d : ℕ} {p : MhdState d → ℝ} {ε : ℝ}
    {U : ℝ → Vec d → MhdState d} {D : Set (ℝ × Vec d)} {t : ℝ} {x : Vec d}
    (hMHD : IsMonolithicMhdOn p ε U D) (hD : (t, x) ∈ D)
    (hρ_ne : mhdDensity (U t x) ≠ 0)
    (hρt : DifferentiableAt ℝ (fun s ↦ mhdDensity (U s x)) t)
    (hmt : DifferentiableAt ℝ (fun s ↦ mhdMomentum (U s x)) t)
    (hEt : DifferentiableAt ℝ (fun s ↦ mhdTotalEnergy (U s x)) t)
    (hBt : DifferentiableAt ℝ (fun s ↦ mhdMagnetic (U s x)) t)
    (hρx : DifferentiableAt ℝ (fun y ↦ mhdDensity (U t y)) x)
    (hmx : DifferentiableAt ℝ (fun y ↦ mhdMomentum (U t y)) x)
    (hEx : DifferentiableAt ℝ (fun y ↦ mhdTotalEnergy (U t y)) x)
    (hBx : DifferentiableAt ℝ (fun y ↦ mhdMagnetic (U t y)) x)
    (hpx : DifferentiableAt ℝ (fun y ↦ p (U t y)) x) :
    mhdDensity (U t x) * (deriv (fun s ↦ mhdSpecificInternalEnergy (U s x)) t +
          dirDerivScalar (mhdVelocity (U t x)) (fun y ↦ mhdSpecificInternalEnergy (U t y)) x) +
        (mhdSpecificInternalEnergy (U t x) - (1 / 2 : ℝ) * ‖mhdVelocity (U t x)‖ ^ 2) *
          (ε * Δ (fun y ↦ mhdDensity (U t y)) x) +
        p (U t x) * spaceDiv (fun y ↦ mhdVelocity (U t y)) x -
        ε * Δ (fun y ↦ mhdTotalEnergy (U t y)) x +
        ε * ⟪mhdVelocity (U t x), Δ (fun y ↦ mhdMomentum (U t y)) x⟫_ℝ +
        ε * ⟪mhdMagnetic (U t x), Δ (fun y ↦ mhdMagnetic (U t y)) x⟫_ℝ = 0 := by
  have hE := noncon_E_of_isMonolithicMhdOn hMHD hD hρ_ne hρt hEt hρx hmx hEx hpx
  have hK := noncon_kinetic_energy_of_isMonolithicMhdOn hMHD hD hρ_ne hρt hmt hρx hmx hpx
  have hB := noncon_magnetic_energy_of_isMonolithicMhdOn hMHD hD hρ_ne hρt hBt hρx hmx hBx
  have hux : DifferentiableAt ℝ (fun y ↦ mhdVelocity (U t y)) x :=
    mhdVelocity_diff_space hρ_ne hρx hmx
  have hPM := poynting_maxwell_cancellation (U t) x hux hBx
  have hℰt : DifferentiableAt ℝ (fun s ↦ mhdSpecificTotalEnergy (U s x)) t :=
    mhdSpecificTotalEnergy_diff_time hρ_ne hρt hEt
  have hℰut : DifferentiableAt ℝ (fun s ↦ mhdSpecificKineticEnergy (U s x)) t :=
    mhdSpecificKineticEnergy_diff_time hρ_ne hρt hmt
  have hℰBt : DifferentiableAt ℝ (fun s ↦ mhdSpecificMagneticEnergy (U s x)) t :=
    mhdSpecificMagneticEnergy_diff_time hρ_ne hρt hBt
  have hℰx : DifferentiableAt ℝ (fun y ↦ mhdSpecificTotalEnergy (U t y)) x :=
    mhdSpecificTotalEnergy_diff_space hρ_ne hρx hEx
  have hℰux : DifferentiableAt ℝ (fun y ↦ mhdSpecificKineticEnergy (U t y)) x :=
    mhdSpecificKineticEnergy_diff_space hρ_ne hρx hmx
  have hℰBx : DifferentiableAt ℝ (fun y ↦ mhdSpecificMagneticEnergy (U t y)) x :=
    mhdSpecificMagneticEnergy_diff_space hρ_ne hρx hBx
  have he_t : deriv (fun s ↦ mhdSpecificInternalEnergy (U s x)) t =
      deriv (fun s ↦ mhdSpecificTotalEnergy (U s x)) t -
        deriv (fun s ↦ mhdSpecificKineticEnergy (U s x)) t -
        deriv (fun s ↦ mhdSpecificMagneticEnergy (U s x)) t := by
    have heq : (fun s ↦ mhdSpecificInternalEnergy (U s x)) =
        fun s ↦ mhdSpecificTotalEnergy (U s x) - mhdSpecificKineticEnergy (U s x) -
          mhdSpecificMagneticEnergy (U s x) :=
      funext fun s ↦ mhdSpecificInternalEnergy_def (U s x)
    rw [heq, deriv_fun_sub (hℰt.fun_sub hℰut) hℰBt, deriv_fun_sub hℰt hℰut]
  have he_x : dirDerivScalar (mhdVelocity (U t x)) (fun y ↦ mhdSpecificInternalEnergy (U t y)) x =
      dirDerivScalar (mhdVelocity (U t x)) (fun y ↦ mhdSpecificTotalEnergy (U t y)) x -
        dirDerivScalar (mhdVelocity (U t x)) (fun y ↦ mhdSpecificKineticEnergy (U t y)) x -
        dirDerivScalar (mhdVelocity (U t x)) (fun y ↦ mhdSpecificMagneticEnergy (U t y)) x := by
    have heq : (fun y ↦ mhdSpecificInternalEnergy (U t y)) =
        fun y ↦ mhdSpecificTotalEnergy (U t y) - mhdSpecificKineticEnergy (U t y) -
          mhdSpecificMagneticEnergy (U t y) :=
      funext fun y ↦ mhdSpecificInternalEnergy_def (U t y)
    rw [dirDerivScalar_def, dirDerivScalar_def, dirDerivScalar_def, dirDerivScalar_def, heq,
      fderiv_fun_sub (hℰx.fun_sub hℰux) hℰBx, fderiv_fun_sub hℰx hℰux, sub_apply, sub_apply]
  have he_val : mhdSpecificInternalEnergy (U t x) =
      mhdSpecificTotalEnergy (U t x) - mhdSpecificKineticEnergy (U t x) -
        mhdSpecificMagneticEnergy (U t x) :=
    mhdSpecificInternalEnergy_def (U t x)
  have hku_val : mhdSpecificKineticEnergy (U t x) = (1 / 2 : ℝ) * ‖mhdVelocity (U t x)‖ ^ 2 :=
    mhdSpecificKineticEnergy_def (U t x)
  have hBnorm : mhdSpecificMagneticEnergy (U t x) * mhdDensity (U t x) =
      (1 / 2 : ℝ) * ‖mhdMagnetic (U t x)‖ ^ 2 :=
    mhdSpecificMagneticEnergy_mul_density hρ_ne
  have hdiv_pu : spaceDiv (fun y ↦ p (U t y) • mhdVelocity (U t y)) x =
      ⟪mhdVelocity (U t x), spaceGrad (fun y ↦ p (U t y)) x⟫_ℝ +
        p (U t x) * spaceDiv (fun y ↦ mhdVelocity (U t y)) x := by
    rw [spaceDiv_smul_vec hpx hux, ← spaceGrad_inner_eq_fderiv, real_inner_comm]
  rw [he_t, he_x, he_val, hku_val]
  rw [hdiv_pu] at hE
  rw [hBnorm] at hB
  linarith [hE, hK, hB, hPM]

private lemma frobeniusInner_vecJacobianMat_eq_sum_norm_sq {d : ℕ} (v : Vec d → Vec d)
    {x : Vec d} (hv : DifferentiableAt ℝ v x) :
    frobeniusInner (vecJacobianMat v x) (vecJacobianMat v x) =
      ∑ j : Fin d, ‖fderiv ℝ v x (EuclideanSpace.basisFun (Fin d) ℝ j)‖ ^ 2 := by
  rw [frobeniusInner_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hbasis : EuclideanSpace.basisFun (Fin d) ℝ j = basisVec j := by
    ext k; simp [basisVec_apply]
  rw [hbasis, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoord : fderiv ℝ (fun y ↦ v y i) x (basisVec j) = (fderiv ℝ v x (basisVec j)) i := by
    let P : Vec d →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i
    rw [show (fun y ↦ v y i) = fun y ↦ P (v y) from rfl,
      fderiv_fun_comp x P.differentiableAt hv, ContinuousLinearMap.comp_apply, P.fderiv]
    rfl
  rw [vecJacobianMat_apply, hcoord, RCLike.inner_apply, conj_trivial]

private lemma laplacian_half_norm_sq_eq {d : ℕ} (v : Vec d → Vec d) {x : Vec d}
    (hv : ContDiffAt ℝ 2 v x) :
    Δ (fun y ↦ (1 / 2 : ℝ) * ‖v y‖ ^ 2) x =
      frobeniusInner (vecJacobianMat v x) (vecJacobianMat v x) + ⟪v x, Δ v x⟫_ℝ := by
  have hv2 : ContDiffAt ℝ 2 (fun y ↦ ‖v y‖ ^ 2) x := hv.norm_sq ℝ
  have hsmul : Δ (fun y ↦ (1 / 2 : ℝ) * ‖v y‖ ^ 2) x =
      (1 / 2 : ℝ) * Δ (fun y ↦ ‖v y‖ ^ 2) x := by
    rw [show (fun y ↦ (1 / 2 : ℝ) * ‖v y‖ ^ 2) = (1 / 2 : ℝ) • fun y ↦ ‖v y‖ ^ 2 from rfl]
    exact laplacian_smul (1 / 2 : ℝ) hv2
  rw [hsmul, hv.laplacian_norm_sq (EuclideanSpace.basisFun (Fin d) ℝ),
    ← frobeniusInner_vecJacobianMat_eq_sum_norm_sq v (hv.differentiableAt (by norm_num))]
  ring

private lemma laplacian_fun_add {d : ℕ} {f₁ f₂ : Vec d → ℝ} {x : Vec d}
    (h₁ : ContDiffAt ℝ 2 f₁ x) (h₂ : ContDiffAt ℝ 2 f₂ x) :
    Δ (fun y ↦ f₁ y + f₂ y) x = Δ f₁ x + Δ f₂ x :=
  h₁.laplacian_add h₂

/-- Laplacian decomposition of the viscous internal-energy remainder for a `C²` MHD state field
`U : Vec d → MhdState d` with `ρ(x) ≠ 0`:
`-(1 / 2) ‖u‖² Δρ - ΔE + ⟪u, Δm⟫ + ⟪B, ΔB⟫ = -Δ(ρ e) - ρ (∇u : ∇u) - (∇B : ∇B)`. -/
theorem laplacian_internal_energy_decomp {d : ℕ} (U : Vec d → MhdState d) (x : Vec d)
    (hρ_ne : mhdDensity (U x) ≠ 0)
    (hρ : ContDiffAt ℝ 2 (fun y ↦ mhdDensity (U y)) x)
    (hm : ContDiffAt ℝ 2 (fun y ↦ mhdMomentum (U y)) x)
    (hE : ContDiffAt ℝ 2 (fun y ↦ mhdTotalEnergy (U y)) x)
    (hB : ContDiffAt ℝ 2 (fun y ↦ mhdMagnetic (U y)) x) :
    -(1 / 2 : ℝ) * ‖mhdVelocity (U x)‖ ^ 2 * Δ (fun y ↦ mhdDensity (U y)) x -
        Δ (fun y ↦ mhdTotalEnergy (U y)) x +
        ⟪mhdVelocity (U x), Δ (fun y ↦ mhdMomentum (U y)) x⟫_ℝ +
        ⟪mhdMagnetic (U x), Δ (fun y ↦ mhdMagnetic (U y)) x⟫_ℝ =
      -Δ (fun y ↦ mhdDensity (U y) * mhdSpecificInternalEnergy (U y)) x -
        mhdDensity (U x) * frobeniusInner (vecJacobianMat (fun y ↦ mhdVelocity (U y)) x)
          (vecJacobianMat (fun y ↦ mhdVelocity (U y)) x) -
        frobeniusInner (vecJacobianMat (fun y ↦ mhdMagnetic (U y)) x)
          (vecJacobianMat (fun y ↦ mhdMagnetic (U y)) x) := by
  have hρc : ContinuousAt (fun y ↦ mhdDensity (U y)) x := hρ.continuousAt
  have hu : ContDiffAt ℝ 2 (fun y ↦ mhdVelocity (U y)) x := by
    rw [show (fun y ↦ mhdVelocity (U y)) = fun y ↦ (mhdDensity (U y))⁻¹ • mhdMomentum (U y) from
      funext fun y ↦ mhdVelocity_def (U y)]
    exact (hρ.inv hρ_ne).smul hm
  have hu_diff : DifferentiableAt ℝ (fun y ↦ mhdVelocity (U y)) x :=
    hu.differentiableAt (by norm_num)
  have hu2 : ContDiffAt ℝ 2 (fun y ↦ ‖mhdVelocity (U y)‖ ^ 2) x := hu.norm_sq ℝ
  have hhalf_u2 : ContDiffAt ℝ 2 (fun y ↦ (1 / 2 : ℝ) * ‖mhdVelocity (U y)‖ ^ 2) x :=
    contDiffAt_const.mul hu2
  have hhalf_ρu2 : ContDiffAt ℝ 2
      (fun y ↦ mhdDensity (U y) * ((1 / 2 : ℝ) * ‖mhdVelocity (U y)‖ ^ 2)) x :=
    hρ.mul hhalf_u2
  have hhalf_B2 : ContDiffAt ℝ 2 (fun y ↦ (1 / 2 : ℝ) * ‖mhdMagnetic (U y)‖ ^ 2) x :=
    contDiffAt_const.mul (hB.norm_sq ℝ)
  have heq_ρe : (fun y ↦ mhdDensity (U y) * mhdSpecificInternalEnergy (U y)) =ᶠ[𝓝 x]
      fun y ↦ mhdTotalEnergy (U y) -
        mhdDensity (U y) * ((1 / 2 : ℝ) * ‖mhdVelocity (U y)‖ ^ 2) -
        (1 / 2 : ℝ) * ‖mhdMagnetic (U y)‖ ^ 2 := by
    filter_upwards [hρc.eventually_ne hρ_ne] with y hy
    rw [mhdDensity_mul_specificInternalEnergy hy]
    ring
  have hρe : ContDiffAt ℝ 2 (fun y ↦ mhdDensity (U y) * mhdSpecificInternalEnergy (U y)) x :=
    ((hE.sub hhalf_ρu2).sub hhalf_B2).congr_of_eventuallyEq heq_ρe
  have hΔE : Δ (fun y ↦ mhdTotalEnergy (U y)) x =
      Δ (fun y ↦ mhdDensity (U y) * mhdSpecificInternalEnergy (U y)) x +
        Δ (fun y ↦ mhdDensity (U y) * ((1 / 2 : ℝ) * ‖mhdVelocity (U y)‖ ^ 2)) x +
        Δ (fun y ↦ (1 / 2 : ℝ) * ‖mhdMagnetic (U y)‖ ^ 2) x := by
    have heq_E : (fun y ↦ mhdTotalEnergy (U y)) =ᶠ[𝓝 x]
        fun y ↦ mhdDensity (U y) * mhdSpecificInternalEnergy (U y) +
          mhdDensity (U y) * ((1 / 2 : ℝ) * ‖mhdVelocity (U y)‖ ^ 2) +
          (1 / 2 : ℝ) * ‖mhdMagnetic (U y)‖ ^ 2 :=
      heq_ρe.mono fun y hy ↦ by linarith
    rw [(laplacian_congr_nhds heq_E).eq_of_nhds,
      laplacian_fun_add (hρe.add hhalf_ρu2) hhalf_B2, laplacian_fun_add hρe hhalf_ρu2]
  have hΔρu2 : Δ (fun y ↦ mhdDensity (U y) * ((1 / 2 : ℝ) * ‖mhdVelocity (U y)‖ ^ 2)) x =
      mhdDensity (U x) * (frobeniusInner (vecJacobianMat (fun y ↦ mhdVelocity (U y)) x)
          (vecJacobianMat (fun y ↦ mhdVelocity (U y)) x) +
          ⟪mhdVelocity (U x), Δ (fun y ↦ mhdVelocity (U y)) x⟫_ℝ) +
        2 * ⟪mhdVelocity (U x),
          fderiv ℝ (fun y ↦ mhdVelocity (U y)) x (∇ (fun y ↦ mhdDensity (U y)) x)⟫_ℝ +
        (1 / 2 : ℝ) * ‖mhdVelocity (U x)‖ ^ 2 * Δ (fun y ↦ mhdDensity (U y)) x := by
    rw [show (fun y ↦ mhdDensity (U y) * ((1 / 2 : ℝ) * ‖mhdVelocity (U y)‖ ^ 2)) =
        fun y ↦ ((1 / 2 : ℝ) * ‖mhdVelocity (U y)‖ ^ 2) * mhdDensity (U y) from
      funext fun y ↦ mul_comm _ _,
      hhalf_u2.laplacian_fun_mul hρ, laplacian_half_norm_sq_eq _ hu, inner_gradient_left,
      half_norm_sq_fderiv_apply hu_diff]
    ring
  have hΔm : Δ (fun y ↦ mhdMomentum (U y)) x =
      mhdDensity (U x) • Δ (fun y ↦ mhdVelocity (U y)) x +
        (2 : ℝ) • fderiv ℝ (fun y ↦ mhdVelocity (U y)) x (∇ (fun y ↦ mhdDensity (U y)) x) +
        Δ (fun y ↦ mhdDensity (U y)) x • mhdVelocity (U x) := by
    have heq_m := mhdMomentum_eventually_eq_smul U hρ_ne hρc
    rw [(laplacian_congr_nhds heq_m).eq_of_nhds, hρ.laplacian_fun_smul hu]
  have hΔm_inner : ⟪mhdVelocity (U x), Δ (fun y ↦ mhdMomentum (U y)) x⟫_ℝ =
      mhdDensity (U x) * ⟪mhdVelocity (U x), Δ (fun y ↦ mhdVelocity (U y)) x⟫_ℝ +
        2 * ⟪mhdVelocity (U x),
          fderiv ℝ (fun y ↦ mhdVelocity (U y)) x (∇ (fun y ↦ mhdDensity (U y)) x)⟫_ℝ +
        ‖mhdVelocity (U x)‖ ^ 2 * Δ (fun y ↦ mhdDensity (U y)) x := by
    rw [hΔm, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hΔB2 : Δ (fun y ↦ (1 / 2 : ℝ) * ‖mhdMagnetic (U y)‖ ^ 2) x =
      frobeniusInner (vecJacobianMat (fun y ↦ mhdMagnetic (U y)) x)
          (vecJacobianMat (fun y ↦ mhdMagnetic (U y)) x) +
        ⟪mhdMagnetic (U x), Δ (fun y ↦ mhdMagnetic (U y)) x⟫_ℝ :=
    laplacian_half_norm_sq_eq _ hB
  rw [hΔE, hΔρu2, hΔB2, hΔm_inner]
  ring

/-- Expanded internal energy balance combining `internal_energy_balance_of_isMonolithicMhdOn`
with `laplacian_internal_energy_decomp` for a `C²` solution of `IsMonolithicMhdOn` with
nonzero density `ρ(t, x) ≠ 0`:
`ρ (∂_t e + u ⋅ ∇e) + e ε Δρ + p (∇ ⋅ u) - ε Δ(ρ e) - ε ρ (∇u : ∇u) - ε (∇B : ∇B) = 0`. -/
theorem internal_energy_balance_expanded_of_isMonolithicMhdOn {d : ℕ} {p : MhdState d → ℝ}
    {ε : ℝ} {U : ℝ → Vec d → MhdState d} {D : Set (ℝ × Vec d)} {t : ℝ} {x : Vec d}
    (hMHD : IsMonolithicMhdOn p ε U D) (hD : (t, x) ∈ D)
    (hρ_ne : mhdDensity (U t x) ≠ 0)
    (hρt : DifferentiableAt ℝ (fun s ↦ mhdDensity (U s x)) t)
    (hmt : DifferentiableAt ℝ (fun s ↦ mhdMomentum (U s x)) t)
    (hEt : DifferentiableAt ℝ (fun s ↦ mhdTotalEnergy (U s x)) t)
    (hBt : DifferentiableAt ℝ (fun s ↦ mhdMagnetic (U s x)) t)
    (hρx : ContDiffAt ℝ 2 (fun y ↦ mhdDensity (U t y)) x)
    (hmx : ContDiffAt ℝ 2 (fun y ↦ mhdMomentum (U t y)) x)
    (hEx : ContDiffAt ℝ 2 (fun y ↦ mhdTotalEnergy (U t y)) x)
    (hBx : ContDiffAt ℝ 2 (fun y ↦ mhdMagnetic (U t y)) x)
    (hpx : DifferentiableAt ℝ (fun y ↦ p (U t y)) x) :
    mhdDensity (U t x) * (deriv (fun s ↦ mhdSpecificInternalEnergy (U s x)) t +
          dirDerivScalar (mhdVelocity (U t x)) (fun y ↦ mhdSpecificInternalEnergy (U t y)) x) +
        mhdSpecificInternalEnergy (U t x) * (ε * Δ (fun y ↦ mhdDensity (U t y)) x) +
        p (U t x) * spaceDiv (fun y ↦ mhdVelocity (U t y)) x -
        ε * Δ (fun y ↦ mhdDensity (U t y) * mhdSpecificInternalEnergy (U t y)) x -
        ε * (mhdDensity (U t x) * frobeniusInner
          (vecJacobianMat (fun y ↦ mhdVelocity (U t y)) x)
          (vecJacobianMat (fun y ↦ mhdVelocity (U t y)) x)) -
        ε * frobeniusInner (vecJacobianMat (fun y ↦ mhdMagnetic (U t y)) x)
          (vecJacobianMat (fun y ↦ mhdMagnetic (U t y)) x) = 0 := by
  have hbal := internal_energy_balance_of_isMonolithicMhdOn hMHD hD hρ_ne hρt hmt hEt hBt
    (hρx.differentiableAt (by norm_num)) (hmx.differentiableAt (by norm_num))
    (hEx.differentiableAt (by norm_num)) (hBx.differentiableAt (by norm_num)) hpx
  have hdecomp := laplacian_internal_energy_decomp (U t) x hρ_ne hρx hmx hEx hBx
  have hmul := congrArg (ε * ·) hdecomp
  linarith [hbal, hmul]

end Papers.arxiv_2206_09568
