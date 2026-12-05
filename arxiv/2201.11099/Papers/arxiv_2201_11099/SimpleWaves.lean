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

public import Papers.arxiv_2201_11099.DerivativeDynamics
public import Papers.arxiv_2201_11099.RadonLinearization

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Simple Waves, Example 1, Bernoulli Equation, and Disproof/Repair of Proposition 2

Formalization of Section 6 (`Radial_EP_5.tex`, lines 947–1056) of Olga S. Rozanova,
*On the behavior of multidimensional axisymmetric solutions of the repulsive Euler-Poisson
equations* (`arXiv:2201.11099v2`): scalar simple-wave PDE reduction `\eqref{F(G)}`, Example
`\ref{Ex1}` (`1 / √2` amplitude correction), Bernoulli ODE `\eqref{g}`, phase-shift
simple-wave family, disproof `not_prop2_compact_small` of Proposition `\ref{prop2}`,
sharp repair `prop2_global_smooth_of_spatial_small`, and non-decay `prop2_s_nondecay_periodic`.
-/

namespace Papers.arxiv_2201_11099

public noncomputable section

open Filter Interval MeasureTheory Set Topology
open scoped ContDiff

/-! ### 1. Simple-Wave Scalar PDE Reduction (`\eqref{F(G)}`) -/

private lemma hasDerivWithinAt_time_scalar {I : Set ℝ} {G : ℝ → ℝ → ℝ}
    (hG : ContDiffOn ℝ 1 (Function.uncurry G) (I ×ˢ Ici 0)) {t r : ℝ} (ht : t ∈ I) (hr : 0 ≤ r) :
    HasDerivWithinAt (fun s ↦ G s r) (derivWithin (fun s ↦ G s r) I t) I t :=
  ((hG.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hs ↦ ⟨hs, hr⟩).differentiableOn
    one_ne_zero t ht).hasDerivWithinAt

private lemma hasDerivWithinAt_rad_scalar {I : Set ℝ} {G : ℝ → ℝ → ℝ}
    (hG : ContDiffOn ℝ 1 (Function.uncurry G) (I ×ˢ Ici 0)) {t r : ℝ} (ht : t ∈ I) (hr : 0 ≤ r) :
    HasDerivWithinAt (G t) (derivWithin (G t) (Ici 0) r) (Ici 0) r :=
  ((hG.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hρ ↦ ⟨ht, hρ⟩).differentiableOn
    one_ne_zero r hr).hasDerivWithinAt

private lemma hasDerivAt_newtonCoord_dim {d : ℕ} (hd : 1 ≤ d) {g : ℝ} (hg : g < 1 / (d : ℝ)) :
    HasDerivAt (newtonCoord d) (newtonCoord d g / (1 - (d : ℝ) * g)) g := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp : 0 < 1 - (d : ℝ) * g := by
    rw [lt_div_iff₀ (Nat.cast_pos.mpr (by omega)), mul_comm, ← sub_pos] at hg; exact hg
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - (d : ℝ) * x) (-(d : ℝ)) g :=
    ((hasDerivAt_const g (1 : ℝ)).sub ((hasDerivAt_id g).const_mul (d : ℝ))).congr_deriv (by ring)
  refine (((Real.hasDerivAt_rpow_const (p := -1 / (d : ℝ)) (Or.inl hp.ne')).comp g
    h1).congr_of_eventuallyEq (.of_forall fun x ↦ by dsimp; rw [newtonCoord_def])).congr_deriv ?_
  have hmul : (1 - (d : ℝ) * g) ^ (-1 / (d : ℝ) - 1) * (1 - (d : ℝ) * g) = newtonCoord d g := by
    rw [newtonCoord_def, ← Real.rpow_add_one hp.ne', sub_add_cancel]
  rw [← hmul]; field_simp [hd_ne, hp.ne']

private lemma newtonForceNeg_newtonCoord_eq {d : ℕ} (hd : 1 ≤ d) {g : ℝ}
    (hg : g < 1 / (d : ℝ)) : newtonForceNeg d (newtonCoord d g) = newtonCoord d g * g := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs_pos := newtonCoord_pos hd hg
  have hinv := invNewtonCoord_newtonCoord hd hg; rw [invNewtonCoord_def] at hinv
  have hs_neg : newtonCoord d g ^ (-(d : ℤ)) = 1 - (d : ℝ) * g := by
    field_simp [hd_ne] at hinv; linarith
  have hs_one : newtonCoord d g ^ (1 - (d : ℤ)) = newtonCoord d g * (1 - (d : ℝ) * g) := by
    rw [show (1 - (d : ℤ) : ℤ) = 1 + (-(d : ℤ)) by ring, zpow_add₀ hs_pos.ne', zpow_one, hs_neg]
  rw [newtonForceNeg_def, hs_one]; field_simp [hd_ne]; ring

/-- On any open set `U ⊆ {g | g < 1 / d}`, constant characteristic energy along `(g, Ψ g)`
implies the simple-wave ODE relation `Ψ(g) Ψ'(g) (1 - d g) = -(Ψ(g)^2 + g)`. -/
theorem scalar_simpleWave_ode_of_charEnergy {d : ℕ} (hd : 1 ≤ d) {U : Set ℝ} (hU : IsOpen U)
    (hU_sub : U ⊆ {g : ℝ | g < 1 / (d : ℝ)}) {Ψ : ℝ → ℝ} (hΨ : DifferentiableOn ℝ Ψ U)
    {E₀ : ℝ} (hE : ∀ g ∈ U, charEnergy d g (Ψ g) = E₀) :
    ∀ g ∈ U, Ψ g * deriv Ψ g * (1 - (d : ℝ) * g) = -(Ψ g ^ 2 + g) := by
  intro g hg; have hg_lt : g < 1 / (d : ℝ) := hU_sub hg; have hs_pos := newtonCoord_pos hd hg_lt
  have h1d_pos : 0 < 1 - (d : ℝ) * g := by
    rw [lt_div_iff₀ (Nat.cast_pos.mpr (by omega)), mul_comm, ← sub_pos] at hg_lt; exact hg_lt
  have hΨ_d := ((hΨ g hg).differentiableAt (hU.mem_nhds hg)).hasDerivAt
  have hs_d := hasDerivAt_newtonCoord_dim hd hg_lt
  have hE_d : HasDerivAt (fun x ↦ charEnergy d x (Ψ x))
      ((Ψ g * newtonCoord d g) * (deriv Ψ g * newtonCoord d g +
        Ψ g * (newtonCoord d g / (1 - (d : ℝ) * g))) +
        newtonForceNeg d (newtonCoord d g) * (newtonCoord d g / (1 - (d : ℝ) * g))) g :=
    (((((hΨ_d.mul hs_d).pow 2).const_mul (1 / 2 : ℝ)).add
      ((hasDerivAt_newtonPotential hd hs_pos).comp g hs_d)).congr_of_eventuallyEq
        (.of_forall fun x ↦ by simp [charEnergy_def])).congr_deriv (by dsimp [Pi.mul_apply]; ring)
  have hzero := hE_d.unique ((hasDerivAt_const g E₀).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hU.mem_nhds hg) fun x hx ↦ hE x hx))
  rw [newtonForceNeg_newtonCoord_eq hd hg_lt] at hzero
  have hmul : (newtonCoord d g ^ 2 / (1 - (d : ℝ) * g)) *
      (Ψ g * deriv Ψ g * (1 - (d : ℝ) * g) + (Ψ g ^ 2 + g)) = 0 := by
    rw [← hzero]; field_simp [h1d_pos.ne']; ring
  linarith [(mul_eq_zero.mp hmul).resolve_left (by positivity)]

/-- Open-range simple-wave scalar PDE reduction (`\eqref{F(G)}`). -/
theorem isPolarColdPlasmaSolOn_of_scalar_simpleWave_on {d : ℕ} {I U : Set ℝ}
    (hI_ud : UniqueDiffOn ℝ I) (hU : IsOpen U) {Ψ : ℝ → ℝ}
    {G : ℝ → ℝ → ℝ} (hG : ContDiffOn ℝ 1 (Function.uncurry G) (I ×ˢ Ici 0))
    (hG_mem : ∀ t ∈ I, ∀ r ≥ 0, G t r ∈ U) (hΨ : ContDiffOn ℝ 1 Ψ U)
    (hode : ∀ g ∈ U, Ψ g * deriv Ψ g * (1 - (d : ℝ) * g) = -(Ψ g ^ 2 + g))
    (hpde : ∀ t ∈ I, ∀ r ≥ 0,
      derivWithin (fun s ↦ G s r) I t +
        Ψ (G t r) * r * derivWithin (G t) (Ici 0) r = Ψ (G t r) * (1 - (d : ℝ) * G t r)) :
    let F := fun t r ↦ Ψ (G t r)
    IsPolarColdPlasmaSolOn d I F G ∧ IsSimpleWaveProfileOn I F G := by
  intro F
  have hΨ_d : ∀ {t r : ℝ}, t ∈ I → 0 ≤ r → HasDerivAt Ψ (deriv Ψ (G t r)) (G t r) :=
    fun {t r} ht hr ↦ ((hΨ.differentiableOn one_ne_zero (G t r)
      (hG_mem t ht r hr)).differentiableAt (hU.mem_nhds (hG_mem t ht r hr))).hasDerivAt
  have hFt : ∀ {t r : ℝ}, t ∈ I → 0 ≤ r →
      derivWithin (fun s ↦ F s r) I t = deriv Ψ (G t r) * derivWithin (fun s ↦ G s r) I t :=
    fun {t r} ht hr ↦ ((hΨ_d ht hr).comp_hasDerivWithinAt t
      (hasDerivWithinAt_time_scalar hG ht hr)).derivWithin (hI_ud t ht)
  have hFr : ∀ {t r : ℝ}, t ∈ I → 0 ≤ r →
      derivWithin (F t) (Ici 0) r = deriv Ψ (G t r) * derivWithin (G t) (Ici 0) r :=
    fun {t r} ht hr ↦ ((hΨ_d ht hr).comp_hasDerivWithinAt r
      (hasDerivWithinAt_rad_scalar hG ht hr)).derivWithin (uniqueDiffOn_Ici 0 r hr)
  refine ⟨(isPolarColdPlasmaSolOn_def d I F G).mpr
      ⟨hΨ.comp hG fun p hp ↦ hG_mem p.1 hp.1 p.2 hp.2, hG,
        fun t ht r hr ↦ by dsimp [F]; linarith [hpde t ht r hr], fun t ht r hr ↦ by
          rw [hFt ht hr, hFr ht hr]; dsimp [F]
          linear_combination deriv Ψ (G t r) * hpde t ht r hr + hode (G t r) (hG_mem t ht r hr)⟩,
    (isSimpleWaveProfileOn_def I F G).mpr fun t ht r hr ↦ by
      rw [simpleWaveDet_def, hFt ht hr, hFr ht hr]; ring⟩

/-- Simple-wave scalar PDE reduction (`\eqref{F(G)}`) on `{g | g < 1 / d}`. -/
theorem isPolarColdPlasmaSolOn_of_scalar_simpleWave {d : ℕ} {I : Set ℝ}
    (hI_ud : UniqueDiffOn ℝ I) {G : ℝ → ℝ → ℝ} {Ψ : ℝ → ℝ}
    (hG : ContDiffOn ℝ 1 (Function.uncurry G) (I ×ˢ Ici 0))
    (hG_lt : ∀ t ∈ I, ∀ r ≥ 0, G t r < 1 / (d : ℝ))
    (hΨ : ContDiffOn ℝ 1 Ψ {g : ℝ | g < 1 / (d : ℝ)})
    (hode : ∀ g < 1 / (d : ℝ), Ψ g * deriv Ψ g * (1 - (d : ℝ) * g) = -(Ψ g ^ 2 + g))
    (hpde : ∀ t ∈ I, ∀ r ≥ 0,
      derivWithin (fun s ↦ G s r) I t +
        Ψ (G t r) * r * derivWithin (G t) (Ici 0) r = Ψ (G t r) * (1 - (d : ℝ) * G t r)) :
    let F := fun t r ↦ Ψ (G t r)
    IsPolarColdPlasmaSolOn d I F G ∧ IsSimpleWaveProfileOn I F G :=
  isPolarColdPlasmaSolOn_of_scalar_simpleWave_on hI_ud isOpen_Iio hG hG_lt hΨ hode hpde

/-- Energy-level-set version of `\eqref{F(G)}`. -/
theorem isPolarColdPlasmaSolOn_of_scalar_simpleWave_charEnergy {d : ℕ} (hd : 1 ≤ d)
    {I U : Set ℝ} (hI_ud : UniqueDiffOn ℝ I) (hU : IsOpen U)
    (hU_sub : U ⊆ {g : ℝ | g < 1 / (d : ℝ)}) {G : ℝ → ℝ → ℝ} {Ψ : ℝ → ℝ}
    (hG : ContDiffOn ℝ 1 (Function.uncurry G) (I ×ˢ Ici 0))
    (hG_mem : ∀ t ∈ I, ∀ r ≥ 0, G t r ∈ U) (hΨ : ContDiffOn ℝ 1 Ψ U)
    {E₀ : ℝ} (hE : ∀ g ∈ U, charEnergy d g (Ψ g) = E₀)
    (hpde : ∀ t ∈ I, ∀ r ≥ 0,
      derivWithin (fun s ↦ G s r) I t +
        Ψ (G t r) * r * derivWithin (G t) (Ici 0) r = Ψ (G t r) * (1 - (d : ℝ) * G t r)) :
    let F := fun t r ↦ Ψ (G t r)
    IsPolarColdPlasmaSolOn d I F G ∧ IsSimpleWaveProfileOn I F G :=
  isPolarColdPlasmaSolOn_of_scalar_simpleWave_on hI_ud hU hG hG_mem hΨ
    (scalar_simpleWave_ode_of_charEnergy hd hU hU_sub (hΨ.differentiableOn one_ne_zero) hE) hpde

/-- Converse reduction from `IsPolarColdPlasmaSolOn` with `F = Ψ ∘ G` to `\eqref{F(G)}` and the
characteristic ODE relation on `Ψ`. -/
theorem scalar_simpleWave_pde_of_polarSol {d : ℕ} {I : Set ℝ} (hI_ud : UniqueDiffOn ℝ I)
    {F G : ℝ → ℝ → ℝ} {Ψ : ℝ → ℝ} (hpol : IsPolarColdPlasmaSolOn d I F G)
    (hFG : ∀ t ∈ I, ∀ r ≥ 0, F t r = Ψ (G t r)) :
    (∀ t ∈ I, ∀ r ≥ 0,
      derivWithin (fun s ↦ G s r) I t + Ψ (G t r) * r * derivWithin (G t) (Ici 0) r =
        Ψ (G t r) * (1 - (d : ℝ) * G t r)) ∧
    (∀ t ∈ I, ∀ r ≥ 0, DifferentiableAt ℝ Ψ (G t r) →
      Ψ (G t r) * deriv Ψ (G t r) * (1 - (d : ℝ) * G t r) = -(Ψ (G t r) ^ 2 + G t r)) := by
  rcases (isPolarColdPlasmaSolOn_def d I F G).mp hpol with ⟨_, hG1, hGeq, hFeq⟩
  refine ⟨fun t ht r hr ↦ by have h := hGeq t ht r hr; rw [hFG t ht r hr] at h; linarith,
    fun t ht r hr hΨd ↦ ?_⟩
  have hFt : derivWithin (fun s ↦ F s r) I t =
      deriv Ψ (G t r) * derivWithin (fun s ↦ G s r) I t :=
    ((hΨd.hasDerivAt.comp_hasDerivWithinAt t (hasDerivWithinAt_time_scalar hG1 ht hr)).congr
      (fun s hs ↦ hFG s hs r hr) (hFG t ht r hr)).derivWithin (hI_ud t ht)
  have hFr : derivWithin (F t) (Ici 0) r = deriv Ψ (G t r) * derivWithin (G t) (Ici 0) r :=
    ((hΨd.hasDerivAt.comp_hasDerivWithinAt r (hasDerivWithinAt_rad_scalar hG1 ht hr)).congr
      (fun ρ hρ ↦ hFG t ht ρ hρ) (hFG t ht r hr)).derivWithin (uniqueDiffOn_Ici 0 r hr)
  have hF := hFeq t ht r hr; have hG := hGeq t ht r hr; rw [hFt, hFr, hFG t ht r hr] at hF
  rw [hFG t ht r hr] at hG; linear_combination hF - deriv Ψ (G t r) * hG

/-! ### 2. Example `\ref{Ex1}` and its `1 / √2` Repair -/

/-- Radial field profile `G₀(r) = (1 / 4) exp (-a^2 r^2)` of Example `\ref{Ex1}`. -/
def example1G0 (a r : ℝ) : ℝ := (1 / 4 : ℝ) * Real.exp (-a ^ 2 * r ^ 2)
theorem example1G0_def :
    example1G0 = fun a r : ℝ ↦ (1 / 4 : ℝ) * Real.exp (-a ^ 2 * r ^ 2) := by funext a r; rfl
@[simp, grind =] theorem example1G0_apply (a r : ℝ) :
    example1G0 a r = (4⁻¹ : ℝ) * Real.exp (-a ^ 2 * r ^ 2) := by
  rw [example1G0_def]; dsimp; norm_num

/-- Exact radicand `(2 G₀(r) - 1) log |1 - 2 G₀(r)| - 2 (2 G₀(r) - 1) - 1` of Example
`\ref{Ex1}` (`C₂ = -2`). -/
def example1Radicand (a r : ℝ) : ℝ :=
  1 - Real.exp (-a ^ 2 * r ^ 2) +
    ((1 / 2 : ℝ) * Real.exp (-a ^ 2 * r ^ 2) - 1) *
      Real.log (1 - (1 / 2 : ℝ) * Real.exp (-a ^ 2 * r ^ 2))
theorem example1Radicand_def :
    example1Radicand = fun a r : ℝ ↦
      1 - Real.exp (-a ^ 2 * r ^ 2) + ((1 / 2 : ℝ) * Real.exp (-a ^ 2 * r ^ 2) - 1) *
        Real.log (1 - (1 / 2 : ℝ) * Real.exp (-a ^ 2 * r ^ 2)) := by funext a r; rfl
@[simp, grind =] theorem example1Radicand_apply (a r : ℝ) :
    example1Radicand a r =
      1 - Real.exp (-a ^ 2 * r ^ 2) + ((2⁻¹ : ℝ) * Real.exp (-a ^ 2 * r ^ 2) - 1) *
        Real.log (1 - (2⁻¹ : ℝ) * Real.exp (-a ^ 2 * r ^ 2)) := by
  rw [example1Radicand_def]; dsimp; norm_num

/-- Sharp repaired initial velocity `F₀(r) = sgn * √((1 / 2) * example1Radicand a r)`. -/
def example1F0 (sgn a r : ℝ) : ℝ := sgn * Real.sqrt ((1 / 2 : ℝ) * example1Radicand a r)
theorem example1F0_def : example1F0 =
    fun sgn a r : ℝ ↦ sgn * Real.sqrt ((1 / 2 : ℝ) * example1Radicand a r) := by funext _ _ _; rfl
@[simp, grind =] theorem example1F0_apply (sgn a r : ℝ) :
    example1F0 sgn a r = sgn * Real.sqrt ((2⁻¹ : ℝ) * example1Radicand a r) := by
  rw [example1F0_def]; dsimp; norm_num

/-- Literal unadjusted velocity expression `sgn * (1 / 2) * √(example1Radicand a r)` printed in
Example `\ref{Ex1}` (lines 978–980). -/
def example1F0Literal (sgn a r : ℝ) : ℝ := sgn * (1 / 2 : ℝ) * Real.sqrt (example1Radicand a r)
theorem example1F0Literal_def : example1F0Literal =
    fun sgn a r : ℝ ↦ sgn * (1 / 2 : ℝ) * Real.sqrt (example1Radicand a r) := by funext _ _ _; rfl
@[simp, grind =] theorem example1F0Literal_apply (sgn a r : ℝ) :
    example1F0Literal sgn a r = sgn * (2⁻¹ : ℝ) * Real.sqrt (example1Radicand a r) := by
  rw [example1F0Literal_def]; dsimp; norm_num

private lemma exp_neg_sq_le_one (a r : ℝ) : Real.exp (-a ^ 2 * r ^ 2) ≤ 1 :=
  Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (a * r)])

private lemma hasDerivAt_example1G0 (a r : ℝ) :
    HasDerivAt (example1G0 a) (-(1 / 2 : ℝ) * a ^ 2 * r * Real.exp (-a ^ 2 * r ^ 2)) r := by
  rw [example1G0_def]
  exact (((((hasDerivAt_id r).pow 2).const_mul (-a ^ 2)).exp).const_mul (1 / 4 : ℝ)).congr_deriv
    (by dsimp; ring)

/-- Uniform strict positivity `log 2 / 2 ≤ example1Radicand a r` and
`0 < example1Radicand a r`. -/
theorem example1Radicand_pos (a r : ℝ) :
    Real.log 2 / 2 ≤ example1Radicand a r ∧ 0 < example1Radicand a r := by
  let f : ℝ → ℝ := fun u ↦ 1 - 2 * u + (u - 1) * Real.log (1 - u)
  have hf_d : ∀ u < (1 : ℝ), HasDerivAt f (Real.log (1 - u) - 1) u := fun u hu ↦ by
    have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu.ne'
    refine (((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id u).const_mul 2)).add
      (((hasDerivAt_id u).sub_const 1).mul
        (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).log h1u))).congr_deriv ?_
    dsimp; field_simp [h1u]; ring
  have hf_anti : AntitoneOn f (Icc 0 (1 / 2)) := antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2))
    ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).add
      ((continuousOn_id.sub continuousOn_const).mul (ContinuousOn.log
        (continuousOn_const.sub continuousOn_id) fun u hu ↦ by linarith [hu.2])))
    (fun u hu ↦
      (hf_d u (by linarith [(interior_subset hu).2])).differentiableAt.differentiableWithinAt)
    fun u hu ↦ by
      have hcc := interior_subset hu; rw [(hf_d u (by linarith [hcc.2])).deriv]
      linarith [Real.log_nonpos (by linarith [hcc.2] : 0 ≤ 1 - u) (by linarith [hcc.1])]
  let u : ℝ := (1 / 2 : ℝ) * Real.exp (-a ^ 2 * r ^ 2)
  have hu12 : u ≤ 1 / 2 := by dsimp [u]; linarith [exp_neg_sq_le_one a r]
  have hge := hf_anti ⟨mul_nonneg (by norm_num) (Real.exp_pos _).le, hu12⟩
    ⟨by norm_num, le_rfl⟩ hu12
  rw [show f (1 / 2) = Real.log 2 / 2 by
      dsimp [f]; rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]; ring,
    show f u = example1Radicand a r by rw [example1Radicand_apply]; dsimp [f, u]; ring_nf] at hge
  exact ⟨hge, lt_of_lt_of_le (half_pos (Real.log_pos one_lt_two)) hge⟩

private lemma contDiff_example1G0 (a : ℝ) : ContDiff ℝ 2 (example1G0 a) := by
  rw [example1G0_def]; exact contDiff_const.mul ((contDiff_const.mul (contDiff_id.pow 2)).exp)

private lemma contDiff_example1F0 (sgn a : ℝ) : ContDiff ℝ 2 (example1F0 sgn a) := by
  have hrad_c2 : ContDiff ℝ 2 (example1Radicand a) := by
    rw [example1Radicand_def]
    exact (contDiff_const.sub ((contDiff_const.mul (contDiff_id.pow 2)).exp)).add
      ((((contDiff_const.mul ((contDiff_const.mul (contDiff_id.pow 2)).exp)).sub
        contDiff_const)).mul ((contDiff_const.sub (contDiff_const.mul
          ((contDiff_const.mul (contDiff_id.pow 2)).exp))).log fun r ↦ by
            dsimp; linarith [exp_neg_sq_le_one a r]))
  rw [example1F0_def]; exact contDiff_const.mul ((contDiff_const.mul hrad_c2).sqrt fun r ↦
    (mul_pos (by norm_num) (example1Radicand_pos a r).2).ne')

/-- Exact properties of the sharp Example `\ref{Ex1}` initial data
`(example1F0 sgn a, example1G0 a)`. -/
theorem example1_sharp_properties {a sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) :
    IsInitialData 2 (example1F0 sgn a) (example1G0 a) ∧
    IsSimpleWaveInitData 2 (example1F0 sgn a) (example1G0 a) ∧
    (∀ r, phaseConst2 (example1G0 a r) (example1F0 sgn a r) = -2) ∧
    (a ≠ 0 → Tendsto (example1F0 sgn a) atTop (𝓝 (sgn / Real.sqrt 2))) := by
  have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have h12G (r : ℝ) : 0 < 1 - 2 * example1G0 a r := by
    rw [example1G0_apply]; linarith [exp_neg_sq_le_one a r]
  have hC2 (r : ℝ) : phaseConst2 (example1G0 a r) (example1F0 sgn a r) = -2 := by
    have hFsq : example1F0 sgn a r ^ 2 = (1 / 2 : ℝ) * example1Radicand a r := by
      rw [example1F0_apply, mul_pow, hsgn_sq, one_mul,
        Real.sq_sqrt (mul_pos (by norm_num) (example1Radicand_pos a r).2).le]; ring
    have h12r : 2 * ((4⁻¹ : ℝ) * Real.exp (-a ^ 2 * r ^ 2)) - 1 ≠ 0 := by
      have h12 := h12G r; rw [example1G0_apply] at h12; linarith
    rw [phaseConst2_def, abs_of_pos (h12G r), hFsq, example1G0_apply, example1Radicand_apply,
      show 1 - 2 * ((4⁻¹ : ℝ) * Real.exp (-a ^ 2 * r ^ 2)) =
        1 - (2⁻¹ : ℝ) * Real.exp (-a ^ 2 * r ^ 2) by ring,
      show 1 + 2 * (1 / 2 * (1 - Real.exp (-a ^ 2 * r ^ 2) +
          (2⁻¹ * Real.exp (-a ^ 2 * r ^ 2) - 1) *
            Real.log (1 - 2⁻¹ * Real.exp (-a ^ 2 * r ^ 2)))) =
        (2 * (4⁻¹ * Real.exp (-a ^ 2 * r ^ 2)) - 1) *
          (-2 + Real.log (1 - 2⁻¹ * Real.exp (-a ^ 2 * r ^ 2))) by ring,
      mul_div_cancel_left₀ _ h12r]; ring
  have hG_c2 := contDiff_example1G0 a; have hF_c2 := contDiff_example1F0 sgn a
  have hn_pos (r : ℝ) (hr : 0 ≤ r) : 0 < radialDensityProfile 2 (example1G0 a) r := by
    rw [radialDensityProfile_def, radialDivProfile_def,
      (hasDerivAt_example1G0 a r).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 r hr),
      example1G0_apply]
    nlinarith [(Real.exp_pos (-a ^ 2 * r ^ 2)).le, exp_neg_sq_le_one a r,
      mul_nonneg (Real.exp_pos (-a ^ 2 * r ^ 2)).le (sq_nonneg (a * r))]
  have hsw : IsSimpleWaveInitData 2 (example1F0 sgn a) (example1G0 a) := by
    rw [isSimpleWaveInitData_def]; intro r hr
    have hΦ_d : HasDerivAt (fun ρ ↦ (1 + 2 * example1F0 sgn a ρ ^ 2) /
        (2 * example1G0 a ρ - 1) - Real.log |1 - 2 * example1G0 a ρ|) 0 r :=
      (hasDerivAt_const r (-2 : ℝ)).congr_of_eventuallyEq
        (.of_forall fun ρ ↦ by dsimp only; rw [← phaseConst2_def, hC2 ρ])
    have hd_at {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : HasDerivAt f (derivWithin f (Ici 0) r) r := by
      have hd := (hf.differentiable (by simp) r).hasDerivAt
      rwa [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 r hr)]
    have hF_d := hd_at hF_c2; have hG_d := hd_at hG_c2
    have hu_ne : 2 * example1G0 a r - 1 ≠ 0 := by linarith [h12G r]
    have hlog_d : HasDerivAt (fun ρ ↦ Real.log |1 - 2 * example1G0 a ρ|)
        (-2 * derivWithin (example1G0 a) (Ici 0) r / (1 - 2 * example1G0 a r)) r :=
      ((((hasDerivAt_const r (1 : ℝ)).sub (hG_d.const_mul 2)).log
        (h12G r).ne').congr_of_eventuallyEq
        (.of_forall fun ρ ↦ by dsimp; exact Real.log_abs _)).congr_deriv (by dsimp; ring)
    have hnum_d : HasDerivAt (fun ρ ↦ 1 + 2 * example1F0 sgn a ρ ^ 2)
        (4 * example1F0 sgn a r * derivWithin (example1F0 sgn a) (Ici 0) r) r :=
      (((hF_d.pow 2).const_mul 2).const_add 1).congr_deriv (by ring)
    have heq := ((hnum_d.fun_div ((hG_d.const_mul 2).sub_const 1) hu_ne).fun_sub hlog_d).unique hΦ_d
    rw [show 1 - 2 * example1G0 a r = -(2 * example1G0 a r - 1) by ring] at heq
    field_simp [hu_ne] at heq; rw [simpleWaveInitDet_def]; norm_cast; linarith
  have htend : a ≠ 0 → Tendsto (example1F0 sgn a) atTop (𝓝 (sgn / Real.sqrt 2)) := fun ha ↦ by
    have hexp : Tendsto (fun r : ℝ ↦ Real.exp (-a ^ 2 * r ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop
        (by decide : 2 ≠ 0)).const_mul_atTop (sq_pos_of_ne_zero ha))).congr fun r ↦ by dsimp; ring)
    have hrad : Tendsto (example1Radicand a) atTop (𝓝 1) := by
      rw [example1Radicand_def]
      have hlog : Tendsto (fun r : ℝ ↦ Real.log (1 - (1 / 2 : ℝ) * Real.exp (-a ^ 2 * r ^ 2)))
          atTop (𝓝 (Real.log (1 - (1 / 2 : ℝ) * 0))) := (Real.continuousAt_log
          (by norm_num)).tendsto.comp (tendsto_const_nhds.sub (tendsto_const_nhds.mul hexp))
      simpa using (tendsto_const_nhds.sub hexp).add
        (((tendsto_const_nhds.mul hexp).sub tendsto_const_nhds).mul hlog)
    have hlim : Tendsto (example1F0 sgn a) atTop (𝓝 (sgn * Real.sqrt ((1 / 2 : ℝ) * 1))) := by
      rw [example1F0_def]
      exact ((Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.mul hrad)).const_mul sgn
    rwa [mul_one, Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div] at hlim
  exact ⟨(isInitialData_def 2 (example1F0 sgn a) (example1G0 a)).mpr
    ⟨hF_c2.contDiffOn, hG_c2.contDiffOn, hn_pos⟩, hsw, hC2, htend⟩

/-- **Discrepancy for Example `\ref{Ex1}`**: the literal expression
`example1F0Literal 1 1` fails `\eqref{fiRad2}` with `C₂ = -2` and is not simple-wave data. -/
theorem not_example1_literal_simpleWave :
    phaseConst2 (example1G0 1 1) (example1F0Literal 1 1 1) ≠ -2 ∧
    2 * example1F0Literal 1 1 1 ^ 2 ≠
      (2 * example1G0 1 1 - 1) * Real.log |1 - 2 * example1G0 1 1| +
        (-2 : ℝ) * (2 * example1G0 1 1 - 1) - 1 ∧
    simpleWaveInitDet 2 (example1F0Literal 1 1) (example1G0 1) 1 ≠ 0 ∧
    ¬ IsSimpleWaveInitData 2 (example1F0Literal 1 1) (example1G0 1) := by
  have hlit_sq : 2 * example1F0Literal 1 1 1 ^ 2 = (1 / 2 : ℝ) * example1Radicand 1 1 := by
    rw [example1F0Literal_apply, one_mul, mul_pow,
      Real.sq_sqrt (example1Radicand_pos 1 1).2.le]; ring
  have hG_lt : 2 * example1G0 1 1 < 1 := by
    rw [example1G0_apply]; norm_num; linarith [Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)]
  have hrhs : (2 * example1G0 1 1 - 1) * Real.log |1 - 2 * example1G0 1 1| +
      (-2 : ℝ) * (2 * example1G0 1 1 - 1) - 1 = example1Radicand 1 1 := by
    rw [abs_of_pos (sub_pos.mpr hG_lt), example1G0_apply, example1Radicand_apply]; ring_nf
  have hneq2 : 2 * example1F0Literal 1 1 1 ^ 2 ≠
      (2 * example1G0 1 1 - 1) * Real.log |1 - 2 * example1G0 1 1| +
        (-2 : ℝ) * (2 * example1G0 1 1 - 1) - 1 := by
    rw [hlit_sq, hrhs]; linarith [(example1Radicand_pos 1 1).2]
  have hneq1 : phaseConst2 (example1G0 1 1) (example1F0Literal 1 1 1) ≠ -2 := fun h ↦ hneq2 (by
    have h1 := congrArg (· * (2 * example1G0 1 1 - 1)) h
    rw [phaseConst2_def, sub_mul, div_mul_cancel₀ _ (by linarith)] at h1; linarith)
  have hsw_sharp := (isSimpleWaveInitData_def 2 (example1F0 1 1) (example1G0 1)).mp
    (example1_sharp_properties (a := 1) (sgn := 1) (Or.inl rfl)).2.1 1 zero_le_one
  have hscale : example1F0Literal 1 1 = fun r ↦ (1 / Real.sqrt 2) * example1F0 1 1 r := by
    ext r; rw [example1F0Literal_apply, example1F0_apply, one_mul, one_mul,
      Real.sqrt_mul (by norm_num), Real.sqrt_inv]; field_simp; rw [Real.sq_sqrt (by norm_num)]; ring
  have hF_d := ((contDiff_example1F0 1 1).differentiable (by simp) 1).hasDerivAt
  have hFlit_deriv : derivWithin (example1F0Literal 1 1) (Ici 0) 1 =
      (1 / Real.sqrt 2) * derivWithin (example1F0 1 1) (Ici 0) 1 := by
    rw [hscale, ((hF_d.const_mul (1 / Real.sqrt 2)).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Ici 0 1 zero_le_one), hF_d.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ici 0 1 zero_le_one)]
  have hG_deriv : derivWithin (example1G0 1) (Ici 0) 1 = -(1 / 2 : ℝ) * Real.exp (-1) := by
    simpa using (hasDerivAt_example1G0 1 1).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ici 0 1 zero_le_one)
  have hdet_ne : simpleWaveInitDet 2 (example1F0Literal 1 1) (example1G0 1) 1 ≠ 0 := by
    have hs2 : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt]; norm_num
    have h1 : simpleWaveInitDet 2 (example1F0Literal 1 1) (example1G0 1) 1 =
        (1 / 2 : ℝ) * simpleWaveInitDet 2 (example1F0 1 1) (example1G0 1) 1 +
          (1 / 2 : ℝ) * example1G0 1 1 * derivWithin (example1G0 1) (Ici 0) 1 := by
      rw [simpleWaveInitDet_def, simpleWaveInitDet_def, hFlit_deriv, congrFun hscale 1]
      norm_cast; linear_combination (example1F0 1 1 1 * (1 - 2 * example1G0 1 1) *
        derivWithin (example1F0 1 1) (Ici 0) 1 +
        example1F0 1 1 1 ^ 2 * derivWithin (example1G0 1) (Ici 0) 1) * hs2
    rw [hsw_sharp, mul_zero, zero_add, hG_deriv, example1G0_apply] at h1; rw [h1]; norm_num
  exact ⟨hneq1, hneq2, hdet_ne,
    fun h ↦ hdet_ne ((isSimpleWaveInitData_def _ _ _).mp h 1 zero_le_one)⟩

/-! ### 3. Bernoulli Equation `\eqref{g}` Along Characteristics -/

/-- Bernoulli ODE `\eqref{g}` for `s(t) = G_r(t, r(t))` along any characteristic starting from
`r₀ > 0` with `G 0 r₀ < 1 / d`, when `F = Ψ ∘ G` for differentiable `Ψ`. -/
theorem bernoulli_gradG_along_char {d : ℕ} (hd : 2 ≤ d) {I : Set ℝ} (hI0 : (0 : ℝ) ∈ I)
    (hI_sub : I ⊆ Ici 0) (hI_conv : Convex ℝ I) (hI_ud : UniqueDiffOn ℝ I)
    {F G : ℝ → ℝ → ℝ} (hpol : IsPolarColdPlasmaSolOn d I F G) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hG₀ : G 0 r₀ < 1 / (d : ℝ)) {Ψ : ℝ → ℝ} (hΨ : Differentiable ℝ Ψ)
    (hFG : ∀ t ∈ I, ∀ ρ ≥ 0, F t ρ = Ψ (G t ρ)) {t : ℝ} (ht : t ∈ I) :
    let r := charRadiusCurve d G F r₀
    let s := fun τ ↦ derivWithin (G τ) (Ici 0) (r τ)
    let K₁ := fun τ ↦ deriv Ψ (G τ (r τ)) * (1 - (d : ℝ) * G τ (r τ)) -
      (1 + (d : ℝ)) * Ψ (G τ (r τ))
    let K₂ := fun τ ↦ r τ * deriv Ψ (G τ (r τ))
    HasDerivWithinAt s (-K₂ t * s t ^ 2 + K₁ t * s t) I t := by
  intro r s K₁ K₂
  have huv := polarSol_uv_hasDerivWithinAt hd hI0 hI_sub hI_conv hI_ud hpol hr₀.le hG₀ ht
  have hchar := polarSol_eq_charTraj_along_char hd hI0 hI_sub hI_conv hI_ud hpol hr₀.le hG₀ ht
  have hr_pos (τ : ℝ) : 0 < r τ := charRadiusCurve_pos d G F hr₀ τ
  have hr_d : HasDerivWithinAt r (F t (r t) * r t) I t :=
    hchar.2 ▸ (hasDerivAt_charRadiusCurve hd G F hG₀ t).hasDerivWithinAt (s := I)
  have hGt_c1 : ContDiffOn ℝ 1 (G t) (Ici 0) :=
    ((isPolarColdPlasmaSolOn_def d I F G).mp hpol).2.1.comp
      (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hρ ↦ ⟨ht, hρ⟩
  have hFr_eq : derivWithin (F t) (Ici 0) (r t) = deriv Ψ (G t (r t)) * s t :=
    (((hΨ (G t (r t))).hasDerivAt.comp_hasDerivWithinAt (r t)
      (hGt_c1.differentiableOn one_ne_zero (r t) (hr_pos t).le).hasDerivWithinAt).congr
      (fun ρ hρ ↦ hFG t ht ρ hρ) (hFG t ht (r t) (hr_pos t).le)).derivWithin
      (uniqueDiffOn_Ici 0 (r t) (hr_pos t).le)
  refine ((huv.2.div hr_d (hr_pos t).ne').congr
    (fun τ _ ↦ (mul_div_cancel_left₀ (s τ) (hr_pos τ).ne').symm)
    (mul_div_cancel_left₀ (s t) (hr_pos t).ne').symm).congr_deriv ?_
  dsimp only; rw [hFr_eq, hFG t ht (r t) (hr_pos t).le]; dsimp [s, K₁, K₂]
  field_simp [(hr_pos t).ne']; ring

/-! ### 4. Exact Phase-Shift Simple-Wave Family -/

private lemma contDiff_charTraj_fixed {d : ℕ} (hd : 2 ≤ d) {G_b F_b : ℝ}
    (hGb : G_b < 1 / (d : ℝ)) : ContDiff ℝ 2 (charTraj d G_b F_b) :=
  (contDiffOn_univ.mp ((contDiffOn_charTraj hd).comp
    ((contDiff_const (c := (G_b, F_b))).prodMk contDiff_id).contDiffOn
    (s := univ) fun _ _ ↦ ⟨hGb, mem_univ _⟩)).of_le (by simp)

private lemma charTraj_phaseShift_derivWithin {d : ℕ} (hd : 2 ≤ d) {G_b F_b : ℝ}
    (hGb : G_b < 1 / (d : ℝ)) {τ : ℝ → ℝ} (hτ : ContDiffOn ℝ 1 τ (Ici 0)) {r : ℝ} (hr : 0 ≤ r) :
    derivWithin (fun ρ ↦ (charTraj d G_b F_b (τ ρ)).1) (Ici 0) r =
      ((charTraj d G_b F_b (τ r)).2 - (d : ℝ) * (charTraj d G_b F_b (τ r)).2 *
        (charTraj d G_b F_b (τ r)).1) * derivWithin τ (Ici 0) r ∧
    derivWithin (fun ρ ↦ (charTraj d G_b F_b (τ ρ)).2) (Ici 0) r =
      (-(charTraj d G_b F_b (τ r)).2 ^ 2 - (charTraj d G_b F_b (τ r)).1) *
        derivWithin τ (Ici 0) r := by
  have hsol := (isCharSol_iff d _ _).mp (isCharSol_charTraj hd (F₀ := F_b) hGb) (τ r)
  have hτd := (hτ.differentiableOn one_ne_zero r hr).hasDerivWithinAt
  exact ⟨(hsol.1.comp_hasDerivWithinAt r hτd).derivWithin (uniqueDiffOn_Ici 0 r hr),
    (hsol.2.comp_hasDerivWithinAt r hτd).derivWithin (uniqueDiffOn_Ici 0 r hr)⟩

/-- Exact derivative formulas, simple-wave determinant identity, and admissibility
(`IsInitialData`) for phase-shifted data `(G₀, F₀)(r) = charTraj d G_b F_b (τ r)`. -/
theorem isInitialData_of_charTraj_phaseShift {d : ℕ} (hd : 2 ≤ d) {G_b F_b : ℝ}
    (hGb : G_b < 1 / (d : ℝ)) {τ : ℝ → ℝ} (hτ : ContDiffOn ℝ 2 τ (Ici 0)) :
    let G₀ := fun r ↦ (charTraj d G_b F_b (τ r)).1
    let F₀ := fun r ↦ (charTraj d G_b F_b (τ r)).2
    (∀ r ≥ 0, radialDensityProfile d G₀ r =
      (1 - (d : ℝ) * G₀ r) * (1 - r * derivWithin τ (Ici 0) r * F₀ r)) ∧
    (∀ r ≥ 0, simpleWaveInitDet d F₀ G₀ r = 0) ∧
    IsSimpleWaveInitData d F₀ G₀ ∧
    ((∀ r ≥ 0, r * derivWithin τ (Ici 0) r * F₀ r < 1) → IsInitialData d F₀ G₀) := by
  intro G₀ F₀
  have hderiv (r : ℝ) (hr : 0 ≤ r) :=
    charTraj_phaseShift_derivWithin hd (F_b := F_b) hGb (hτ.of_le one_le_two) hr
  have hn_eq (r : ℝ) (hr : 0 ≤ r) : radialDensityProfile d G₀ r =
      (1 - (d : ℝ) * G₀ r) * (1 - r * derivWithin τ (Ici 0) r * F₀ r) := by
    rw [radialDensityProfile_def, radialDivProfile_def, (hderiv r hr).1]; ring
  have hsw (r : ℝ) (hr : 0 ≤ r) : simpleWaveInitDet d F₀ G₀ r = 0 := by
    rw [simpleWaveInitDet_def, (hderiv r hr).2, (hderiv r hr).1]; ring
  refine ⟨hn_eq, hsw, (isSimpleWaveInitData_def d F₀ G₀).mpr hsw, fun hlt ↦ ?_⟩
  have htr_c2 := contDiff_charTraj_fixed hd (F_b := F_b) hGb
  refine (isInitialData_def d F₀ G₀).mpr ⟨(contDiff_snd.comp htr_c2).comp_contDiffOn hτ,
    (contDiff_fst.comp htr_c2).comp_contDiffOn hτ, fun r hr ↦ ?_⟩
  rw [hn_eq r hr]; have hG_lt := charTraj_fst_lt hd (F₀ := F_b) hGb (τ r)
  rw [lt_div_iff₀ (Nat.cast_pos.mpr (by omega))] at hG_lt
  exact mul_pos (by linarith) (sub_pos.mpr (hlt r hr))

/-- Exact closed form of `charVarQ`, `charVarP1`, and `charVarP2` along a phase-shifted family. -/
theorem charVar_of_charTraj_phaseShift {d : ℕ} (hd : 2 ≤ d) {G_b F_b : ℝ}
    (hGb : G_b < 1 / (d : ℝ)) {τ : ℝ → ℝ} (hτ : ContDiffOn ℝ 1 τ (Ici 0))
    {r₀ : ℝ} (hr₀ : 0 < r₀) (t : ℝ) :
    let G₀ := fun r ↦ (charTraj d G_b F_b (τ r)).1
    let F₀ := fun r ↦ (charTraj d G_b F_b (τ r)).2
    let γ := charTraj d G_b F_b
    let c := r₀ * derivWithin τ (Ici 0) r₀
    charVarQ d G₀ F₀ r₀ t = 1 + c * ((γ (t + τ r₀)).2 - (γ (τ r₀)).2) ∧
    charVarP1 d G₀ F₀ r₀ t = c * (-(γ (t + τ r₀)).2 ^ 2 - (γ (t + τ r₀)).1) ∧
    charVarP2 d G₀ F₀ r₀ t = c * ((γ (t + τ r₀)).2 * (1 - (d : ℝ) * (γ (t + τ r₀)).1)) := by
  intro G₀ F₀ γ c
  have htr_c1 : ContDiff ℝ 1 γ := (contDiff_charTraj_fixed hd hGb).of_le one_le_two
  have hG₀_c1 : ContDiffOn ℝ 1 G₀ (Ici 0) := (contDiff_fst.comp htr_c1).comp_contDiffOn hτ
  have hF₀_c1 : ContDiffOn ℝ 1 F₀ (Ici 0) := (contDiff_snd.comp htr_c1).comp_contDiffOn hτ
  have hmatr := hasDerivAt_charVar_matr hd hG₀_c1 hF₀_c1 hr₀ (charTraj_fst_lt hd hGb (τ r₀))
  have hsol_tr := isCharSol_charTraj hd (F₀ := F_b) hGb
  have hsh (s : ℝ) : charTraj d (G₀ r₀) (F₀ r₀) s = γ (s + τ r₀) := by
    dsimp [G₀, F₀, γ]; rw [← charTraj_add hd hGb (τ r₀) s, add_comm]
  have hmatr_sol : IsRadonCharSol d (fun s ↦ (γ (s + τ r₀)).1) (fun s ↦ (γ (s + τ r₀)).2)
      (charVarQ d G₀ F₀ r₀) (charVarP1 d G₀ F₀ r₀) (charVarP2 d G₀ F₀ r₀) :=
    (isRadonCharSol_iff _ _ _ _ _ _).mpr fun s ↦ by
      have hs := hmatr s; dsimp only at hs
      rw [congrArg Prod.fst (hsh s), congrArg Prod.snd (hsh s)] at hs; exact hs.2.2.2
  let q_c := fun s ↦ 1 + c * ((γ (s + τ r₀)).2 - (γ (τ r₀)).2)
  let p₁_c := fun s ↦ c * (-(γ (s + τ r₀)).2 ^ 2 - (γ (s + τ r₀)).1)
  let p₂_c := fun s ↦ c * ((γ (s + τ r₀)).2 * (1 - (d : ℝ) * (γ (s + τ r₀)).1))
  have hcand_sol : IsRadonCharSol d (fun s ↦ (γ (s + τ r₀)).1) (fun s ↦ (γ (s + τ r₀)).2)
      q_c p₁_c p₂_c := (isRadonCharSol_iff _ _ _ _ _ _).mpr fun s ↦ by
    have hcomp := (isCharSol_iff d _ _).mp (hsol_tr.comp_add (τ r₀)) s
    refine ⟨(((hasDerivAt_const s 1).add ((hcomp.2.sub_const _).const_mul c))).congr_deriv
        (by dsimp [p₁_c]; ring),
      (((((hcomp.2.pow 2).neg).sub hcomp.1).const_mul c)).congr_deriv (by dsimp [p₁_c, p₂_c]; ring),
      ((hcomp.2.mul ((hasDerivAt_const s 1).sub (hcomp.1.const_mul (d : ℝ)))).const_mul
        c).congr_deriv (by dsimp [p₁_c, p₂_c]; ring)⟩
  obtain ⟨hG₀_d, hF₀_d⟩ := charTraj_phaseShift_derivWithin hd hGb hτ hr₀.le
  exact isRadonCharSolOn_eqOn_of_eq_at convex_univ
    (hsol_tr.comp_add (τ r₀)).continuous_G.continuousOn
    (hsol_tr.comp_add (τ r₀)).continuous_F.continuousOn
    (hmatr_sol.isRadonCharSolOn univ) (hcand_sol.isRadonCharSolOn univ) (mem_univ 0)
    (by simp [q_c, (hmatr 0).1])
    (by dsimp [p₁_c]; rw [zero_add, (hmatr 0).2.1, hF₀_d]; dsimp [c, G₀, F₀, γ]; ring)
    (by dsimp [p₂_c]; rw [zero_add, (hmatr 0).2.2.1, hG₀_d]; dsimp [c, G₀, F₀, γ]; ring)
    t (mem_univ t)

/-- Closed form of `charVarQ` along a phase-shifted characteristic family. -/
theorem charVarQ_of_charTraj_phaseShift {d : ℕ} (hd : 2 ≤ d) {G_b F_b : ℝ}
    (hGb : G_b < 1 / (d : ℝ)) {τ : ℝ → ℝ} (hτ : ContDiffOn ℝ 1 τ (Ici 0))
    {r₀ : ℝ} (hr₀ : 0 < r₀) (t : ℝ) :
    let G₀ := fun r ↦ (charTraj d G_b F_b (τ r)).1
    let F₀ := fun r ↦ (charTraj d G_b F_b (τ r)).2
    charVarQ d G₀ F₀ r₀ t = 1 + r₀ * derivWithin τ (Ici 0) r₀ *
      ((charTraj d G_b F_b (t + τ r₀)).2 - (charTraj d G_b F_b (τ r₀)).2) :=
  (charVar_of_charTraj_phaseShift hd hGb hτ hr₀ t).1

private lemma charTraj_bdd {d : ℕ} (hd : 2 ≤ d) {G_b F_b : ℝ} (hGb : G_b < 1 / (d : ℝ)) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 ≤ M ∧ ∀ s : ℝ,
      (charTraj d G_b F_b s).1 ≤ 1 / (d : ℝ) - δ ∧ |(charTraj d G_b F_b s).2| ≤ M := by
  let γ := charTraj d G_b F_b; let T := charTrajectoryPeriod d G_b F_b
  have hT_pos : 0 < T := charTrajectoryPeriod_pos hd hGb
  have hsol_tr := isCharSol_charTraj hd (F₀ := F_b) hGb
  obtain ⟨uG, _, huG_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT_pos.le⟩
    hsol_tr.continuous_G.continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hsol_tr.continuous_F.abs.continuousOn : ContinuousOn (fun s ↦ |(γ s).2|) (Icc 0 T))
  refine ⟨1 / (d : ℝ) - (γ uG).1, max M 0, sub_pos.mpr (charTraj_fst_lt hd hGb uG),
    le_max_right M 0, fun s ↦ ?_⟩
  let k : ℤ := ⌊s / T⌋; let u := s - k * T
  have hu : u ∈ Icc 0 T := ⟨sub_nonneg.mpr ((le_div_iff₀ hT_pos).mp (Int.floor_le _)),
    by linarith [(div_lt_iff₀ hT_pos).mp (Int.lt_floor_add_one (s / T))]⟩
  have hu_eq : γ s = γ u := by
    have hp := ((periodic_charTraj hd (F₀ := F_b) hGb).int_mul k) u
    dsimp [u] at hp ⊢; change γ (s - ↑k * T + ↑k * T) = γ (s - ↑k * T) at hp
    simpa only [sub_add_cancel] using hp
  refine ⟨by change (γ s).1 ≤ 1 / (d : ℝ) - (1 / (d : ℝ) - (γ uG).1)
             rw [hu_eq, sub_sub_cancel]; exact huG_max hu, ?_⟩
  change |(γ s).2| ≤ max M 0; rw [hu_eq]
  have hMu := hM u hu; change ‖|(γ u).2|‖ ≤ M at hMu
  rw [Real.norm_of_nonneg (abs_nonneg _)] at hMu; exact hMu.trans (le_max_left M 0)

private lemma polarSol_phaseShift_radon_eq {d : ℕ} (hd : 2 ≤ d) {G_b F_b : ℝ}
    (hGb : G_b < 1 / (d : ℝ)) {τ : ℝ → ℝ} (hτ : ContDiffOn ℝ 1 τ (Ici 0))
    {F G : ℝ → ℝ → ℝ} (hpol : IsPolarColdPlasmaSolOn d (Ici 0) F G)
    (h0 : ∀ r ≥ 0, F 0 r = (charTraj d G_b F_b (τ r)).2 ∧
      G 0 r = (charTraj d G_b F_b (τ r)).1) {r₀ : ℝ} (hr₀ : 0 < r₀) {t : ℝ} (ht : 0 ≤ t) :
    let γ := charTraj d G_b F_b
    let r := charRadiusCurve d (fun _ ρ ↦ (γ (τ ρ)).1) (fun _ ρ ↦ (γ (τ ρ)).2) r₀
    let qv := 1 + r₀ * derivWithin τ (Ici 0) r₀ * ((γ (t + τ r₀)).2 - (γ (τ r₀)).2)
    qv * (r t * derivWithin (F t) (Ici 0) (r t)) =
      r₀ * derivWithin τ (Ici 0) r₀ * (-(γ (t + τ r₀)).2 ^ 2 - (γ (t + τ r₀)).1) ∧
    qv * (r t * derivWithin (G t) (Ici 0) (r t)) =
      r₀ * derivWithin τ (Ici 0) r₀ * ((γ (t + τ r₀)).2 * (1 - (d : ℝ) * (γ (t + τ r₀)).1)) ∧
    0 < qv := by
  intro γ r qv
  have hjac := (polarSol_radon_jacobian_eq hd (I := Ici 0) le_rfl Subset.rfl (convex_Ici 0)
    (uniqueDiffOn_Ici 0) hpol hr₀ (by rw [(h0 r₀ hr₀.le).2]; exact charTraj_fst_lt hd hGb _)).2
    t ht
  have hr_eq : charRadiusCurve d G F r₀ t = r t := by
    dsimp [r]; rw [charRadiusCurve_def, charRadiusCurve_def, (h0 r₀ hr₀.le).1, (h0 r₀ hr₀.le).2]
  have hev : (fun ρ ↦ charTraj d (G 0 ρ) (F 0 ρ) t) =ᶠ[𝓝 r₀]
      fun ρ ↦ charTraj d (γ (τ ρ)).1 (γ (τ ρ)).2 t := by
    filter_upwards [Ioi_mem_nhds hr₀] with x hx; rw [(h0 x hx.le).2, (h0 x hx.le).1]
  have hp1 : charVarP1 d (G 0) (F 0) r₀ t =
      charVarP1 d (fun ρ ↦ (γ (τ ρ)).1) (fun ρ ↦ (γ (τ ρ)).2) r₀ t := by
    rw [charVarP1_def, charVarP1_def]; congr 1
    exact Filter.EventuallyEq.deriv_eq (hev.mono fun _ h ↦ congrArg Prod.snd h)
  have hp2 : charVarP2 d (G 0) (F 0) r₀ t =
      charVarP2 d (fun ρ ↦ (γ (τ ρ)).1) (fun ρ ↦ (γ (τ ρ)).2) r₀ t := by
    rw [charVarP2_def, charVarP2_def]; congr 1
    exact Filter.EventuallyEq.deriv_eq (hev.mono fun _ h ↦ congrArg Prod.fst h)
  rw [hr_eq, charVarQ_congr hr₀ (fun x hx ↦ (h0 x hx).2) (fun x hx ↦ (h0 x hx).1) t, hp1, hp2]
    at hjac
  have hvar := charVar_of_charTraj_phaseShift hd (F_b := F_b) hGb hτ hr₀ t
  rw [hvar.1, hvar.2.1, hvar.2.2] at hjac; exact ⟨hjac.1, hjac.2.1, hjac.2.2.1⟩

/-- Global smooth simple-wave solution reconstruction from a phase shift `τ` whenever `n₀ > 0`
and `q(t, r₀) > 0` for all `t ≥ 0, r₀ > 0`. -/
theorem simpleWave_global_of_phaseShift {d : ℕ} (hd : 2 ≤ d) {G_b F_b : ℝ}
    (hGb : G_b < 1 / (d : ℝ)) {τ : ℝ → ℝ} (hτ : ContDiffOn ℝ 2 τ (Ici 0))
    (hn₀ : ∀ r ≥ 0, r * derivWithin τ (Ici 0) r * (charTraj d G_b F_b (τ r)).2 < 1)
    (hq_pos : ∀ r₀ > 0, ∀ t ≥ 0, 0 < 1 + r₀ * derivWithin τ (Ici 0) r₀ *
      ((charTraj d G_b F_b (t + τ r₀)).2 - (charTraj d G_b F_b (τ r₀)).2)) :
    let G₀ := fun r ↦ (charTraj d G_b F_b (τ r)).1
    let F₀ := fun r ↦ (charTraj d G_b F_b (τ r)).2
    ∃ F G : ℝ → ℝ → ℝ,
      IsPolarColdPlasmaSolOn d (Ici 0) F G ∧
      IsColdPlasmaSolOn d (Ici 0) (fun t ↦ radialField (F t)) (fun t ↦ radialField (G t)) ∧
      IsSimpleWaveSolOn d (Ici 0) (fun t ↦ radialField (F t)) (fun t ↦ radialField (G t)) ∧
      (∀ r ≥ 0, F 0 r = F₀ r ∧ G 0 r = G₀ r) ∧
      (∀ t ≥ 0, ∀ r ≥ 0, 0 < radialDensityProfile d (G t) r) ∧
      (∀ t ≥ 0, ∀ r₀ ≥ 0,
        F t (charRadiusCurve d (fun _ ↦ G₀) (fun _ ↦ F₀) r₀ t) =
          (charTraj d G_b F_b (t + τ r₀)).2 ∧
        G t (charRadiusCurve d (fun _ ↦ G₀) (fun _ ↦ F₀) r₀ t) =
          (charTraj d G_b F_b (t + τ r₀)).1) ∧
      (∀ t ≥ 0, ∀ r ≥ 0, ∃ r₀ ≥ 0, charRadiusCurve d (fun _ ↦ G₀) (fun _ ↦ F₀) r₀ t = r) := by
  intro G₀ F₀; let γ := charTraj d G_b F_b
  obtain ⟨δ, M, hδ, _, hbd⟩ := charTraj_bdd hd (F_b := F_b) hGb
  obtain ⟨F, G, hpol, hcp, h0, hn_pos, hchar, hsurj⟩ := reconstruct_polarSol_of_q_pos hd
    (t_star := ⊤) (by simp) ((isInitialData_of_charTraj_phaseShift hd hGb hτ).2.2.2 hn₀)
    ⟨δ, M, hδ, fun r _ ↦ hbd (τ r)⟩ fun r₀ hr₀ t ht ↦ by
      rw [timeInterval_top] at ht
      rw [charVarQ_of_charTraj_phaseShift hd hGb (hτ.of_le one_le_two) hr₀ t]
      exact hq_pos r₀ hr₀ t ht
  rw [timeInterval_top] at hpol hcp hn_pos hchar hsurj
  have hchar' (t : ℝ) (ht : 0 ≤ t) (r₀ : ℝ) (hr₀ : 0 ≤ r₀) :
      F t (charRadiusCurve d (fun _ ↦ G₀) (fun _ ↦ F₀) r₀ t) = (γ (t + τ r₀)).2 ∧
      G t (charRadiusCurve d (fun _ ↦ G₀) (fun _ ↦ F₀) r₀ t) = (γ (t + τ r₀)).1 := by
    have h := hchar t ht r₀ hr₀; dsimp [G₀, F₀, γ] at *
    rwa [← charTraj_add hd hGb (τ r₀) t, add_comm] at h
  have hpol_m := (isPolarColdPlasmaSolOn_def d (Ici 0) F G).mp hpol
  have hprof : IsSimpleWaveProfileOn (Ici 0) F G := by
    rw [isSimpleWaveProfileOn_def]; intro t ht r hr; rw [simpleWaveDet_eq_of_polarSol hpol ht hr]
    have hFt_c1 : ContDiffOn ℝ 1 (F t) (Ici 0) :=
      hpol_m.1.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hρ ↦ ⟨ht, hρ⟩
    have hGt_c1 : ContDiffOn ℝ 1 (G t) (Ici 0) :=
      hpol_m.2.1.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hρ ↦ ⟨ht, hρ⟩
    have hcont_det : ContinuousOn (simpleWaveInitDet d (F t) (G t)) (Ici 0) := by
      rw [funext (simpleWaveInitDet_def d (F t) (G t))]
      exact ((hFt_c1.continuousOn.mul (continuousOn_const.sub (continuousOn_const.mul
        hGt_c1.continuousOn))).mul (hFt_c1.continuousOn_derivWithin (uniqueDiffOn_Ici 0)
        le_rfl)).add (((hFt_c1.continuousOn.pow 2).add hGt_c1.continuousOn).mul
          (hGt_c1.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl))
    have hpos_det (ρ : ℝ) (hρ : 0 < ρ) : simpleWaveInitDet d (F t) (G t) ρ = 0 := by
      obtain ⟨r₀, hr₀_nn, hr₀_eq⟩ := hsurj t ht ρ hρ.le
      have hr₀_pos : 0 < r₀ := lt_of_le_of_ne hr₀_nn fun h0_eq ↦ by
        rw [← h0_eq, charRadiusCurve_origin] at hr₀_eq; linarith
      have hjac := polarSol_phaseShift_radon_eq hd hGb (hτ.of_le one_le_two) hpol h0 hr₀_pos ht
      dsimp only at hjac; rw [hr₀_eq] at hjac
      have hFG_val := hchar' t ht r₀ hr₀_nn; rw [hr₀_eq] at hFG_val
      let qv := 1 + r₀ * derivWithin τ (Ici 0) r₀ * ((γ (t + τ r₀)).2 - (γ (τ r₀)).2)
      have hmul : qv * ρ * simpleWaveInitDet d (F t) (G t) ρ = 0 := by
        rw [simpleWaveInitDet_def]
        calc _ = F t ρ * (1 - (d : ℝ) * G t ρ) * (qv * (ρ * derivWithin (F t) (Ici 0) ρ)) +
              (F t ρ ^ 2 + G t ρ) * (qv * (ρ * derivWithin (G t) (Ici 0) ρ)) := by ring
          _ = 0 := by rw [hjac.1, hjac.2.1, hFG_val.1, hFG_val.2]; ring
      exact (mul_eq_zero.mp hmul).resolve_left (mul_pos hjac.2.2 hρ).ne'
    rcases hr.eq_or_lt with rfl | hr_pos
    · have _ : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
      exact tendsto_nhds_unique (((hcont_det 0 self_mem_Ici).mono Ioi_subset_Ici_self).congr'
        (eventually_nhdsWithin_of_forall hpos_det)) tendsto_const_nhds
    · exact hpos_det r hr_pos
  exact ⟨F, G, hpol, hcp, (isSimpleWaveSolOn_def d (Ici 0) _ _).mpr
    ⟨hcp, F, G, hpol_m.1, hpol_m.2.1, fun _ _ _ ↦ ⟨rfl, rfl⟩, hprof⟩, h0, hn_pos, hchar', hsurj⟩

/-! ### 5. Disproof of Proposition `\ref{prop2}` Under Compact `C^1`-Smallness -/

private lemma deriv_eq_zero_of_eqOn_const {f : ℝ → ℝ} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hf : Differentiable ℝ f) {c x : ℝ} (hx : x ∈ s) (hc : ∀ y ∈ s, f y = c) : deriv f x = 0 :=
  ((hf x).hasDerivAt.hasDerivWithinAt.derivWithin (hs x hx)).symm.trans
    (((hasDerivWithinAt_const x s c).congr (fun y hy ↦ hc y hy) (hc x hx)).derivWithin (hs x hx))

private lemma smoothTransition_deriv_eq_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    deriv Real.smoothTransition x = 0 :=
  deriv_eq_zero_of_eqOn_const (uniqueDiffOn_Iic 0)
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero) hx
    fun _ hy ↦ Real.smoothTransition.zero_of_nonpos hy

private lemma smoothTransition_deriv_eq_zero_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    deriv Real.smoothTransition x = 0 :=
  deriv_eq_zero_of_eqOn_const (uniqueDiffOn_Ici 1)
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero) hx
    fun _ hy ↦ Real.smoothTransition.one_of_one_le hy

private lemma smoothTransition_deriv_bounds :
    ∃ Cφ : ℝ, 1 ≤ Cφ ∧ (∀ x : ℝ, 0 ≤ deriv Real.smoothTransition x ∧
        deriv Real.smoothTransition x ≤ Cφ) ∧
      ∃ x₀ ∈ Ioo (0 : ℝ) 1, deriv Real.smoothTransition x₀ = 1 := by
  have hφ_d := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
  obtain ⟨x₀, hx₀, hx₀_d⟩ := exists_deriv_eq_slope Real.smoothTransition zero_lt_one
    Real.smoothTransition.continuous.continuousOn fun x _ ↦ (hφ_d x).differentiableWithinAt
  rw [Real.smoothTransition.one, Real.smoothTransition.zero] at hx₀_d; norm_num at hx₀_d
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by simp)).continuousOn
  refine ⟨max C₀ 1, le_max_right _ _, fun x ↦ ⟨Real.smoothTransition.monotone.deriv_nonneg, ?_⟩,
    x₀, hx₀, hx₀_d⟩
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [smoothTransition_deriv_eq_zero_of_nonpos hx0]; exact le_max_of_le_right zero_le_one
  · rcases le_or_gt 1 x with hx1 | hx1
    · rw [smoothTransition_deriv_eq_zero_of_one_le hx1]; exact le_max_of_le_right zero_le_one
    · exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hC₀ x ⟨hx0.le, hx1.le⟩).trans
        (le_max_left _ _))

private lemma asymmetricBump_spec {R_big Cφ x₀ : ℝ} (hRb : 0 < R_big)
    (hbd : ∀ x : ℝ, 0 ≤ deriv Real.smoothTransition x ∧ deriv Real.smoothTransition x ≤ Cφ)
    (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (hx₀_d : deriv Real.smoothTransition x₀ = 1) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ 2 χ ∧ (∀ r, 0 ≤ χ r ∧ χ r ≤ 1) ∧
      (∀ r ≤ R_big, χ r = 0 ∧ deriv χ r = 0) ∧
      (∀ r ≥ 2 * R_big + 2, χ r = 0 ∧ deriv χ r = 0) ∧
      (∀ r ∈ Icc R_big (R_big + 1), 0 ≤ deriv χ r) ∧
      (∀ r ∈ Icc (R_big + 1) (2 * R_big + 2), |r * deriv χ r| ≤ 2 * Cφ) ∧
      (∀ r, |deriv χ r| ≤ 2 * Cφ) ∧ deriv χ (R_big + x₀) = 1 := by
  let φ := Real.smoothTransition
  have hφ01 (x : ℝ) : 0 ≤ φ x ∧ φ x ≤ 1 :=
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  have hφ0 (x : ℝ) (hx : x ≤ 0) : φ x = 0 ∧ deriv φ x = 0 :=
    ⟨Real.smoothTransition.zero_of_nonpos hx, smoothTransition_deriv_eq_zero_of_nonpos hx⟩
  have hφ1 (x : ℝ) (hx : 1 ≤ x) : φ x = 1 ∧ deriv φ x = 0 :=
    ⟨Real.smoothTransition.one_of_one_le hx, smoothTransition_deriv_eq_zero_of_one_le hx⟩
  let χ : ℝ → ℝ := fun r ↦ φ (r - R_big) * (1 - φ ((r - (R_big + 1)) / (R_big + 1)))
  have hφ_c2 : ContDiff ℝ 2 φ := Real.smoothTransition.contDiff
  have hderiv : ∀ r, deriv χ r =
      deriv φ (r - R_big) * (1 - φ ((r - (R_big + 1)) / (R_big + 1))) -
      φ (r - R_big) * (deriv φ ((r - (R_big + 1)) / (R_big + 1)) / (R_big + 1)) := fun r ↦ by
    have hd (y : ℝ) : HasDerivAt φ (deriv φ y) y :=
      ((hφ_c2.of_le one_le_two).differentiable one_ne_zero y).hasDerivAt
    exact ((((hd (r - R_big)).comp r ((hasDerivAt_id' r).sub_const R_big)).mul
      ((hasDerivAt_const r (1 : ℝ)).sub ((hd _).comp r (((hasDerivAt_id' r).sub_const
        (R_big + 1)).div_const (R_big + 1))))).congr_deriv (by
          simp only [Pi.sub_apply, Function.comp_apply]; ring)).deriv
  have hdiv0 (r : ℝ) (hr : r ≤ R_big + 1) : (r - (R_big + 1)) / (R_big + 1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hdiv1 (r : ℝ) (hr : 2 * R_big + 2 ≤ r) : 1 ≤ (r - (R_big + 1)) / (R_big + 1) :=
    (one_le_div (by linarith)).mpr (by linarith)
  refine ⟨χ, (hφ_c2.comp (contDiff_id.sub contDiff_const)).mul
      (contDiff_const.sub (hφ_c2.comp ((contDiff_id.sub contDiff_const).div_const _))),
    fun r ↦ ⟨mul_nonneg (hφ01 _).1 (sub_nonneg.mpr (hφ01 _).2),
      (mul_le_of_le_one_left (sub_nonneg.mpr (hφ01 _).2) (hφ01 _).2).trans
        (sub_le_self 1 (hφ01 _).1)⟩,
    fun r hr ↦ by obtain ⟨h0, h0'⟩ := hφ0 (r - R_big) (by linarith)
                  exact ⟨by dsimp [χ]; rw [h0, zero_mul], by rw [hderiv, h0, h0']; ring⟩,
    fun r hr ↦ by obtain ⟨h1, h1'⟩ := hφ1 _ (hdiv1 r hr)
                  exact ⟨by dsimp [χ]; rw [h1]; ring, by rw [hderiv, h1, h1']; ring⟩,
    fun r hr ↦ by obtain ⟨h0, h0'⟩ := hφ0 _ (hdiv0 r hr.2)
                  rw [hderiv, h0, h0']; ring_nf; exact (hbd _).1,
    fun r hr ↦ by
      obtain ⟨h1, h1'⟩ := hφ1 (r - R_big) (by linarith [hr.1]); rw [hderiv, h1, h1']
      have h2 := hbd ((r - (R_big + 1)) / (R_big + 1))
      rw [zero_mul, zero_sub, one_mul, abs_mul, abs_neg, abs_div, abs_of_nonneg
        (by linarith [hr.1]), abs_of_nonneg h2.1, abs_of_pos (by linarith : 0 < R_big + 1)]
      exact (mul_le_mul hr.2 (div_le_div_of_nonneg_right h2.2 (by linarith))
        (div_nonneg h2.1 (by linarith)) (by linarith)).trans_eq
        (by field_simp [(by linarith : R_big + 1 ≠ 0)]),
    fun r ↦ by
      rw [hderiv]; have h1 := hbd (r - R_big); have h2 := hbd ((r - (R_big + 1)) / (R_big + 1))
      refine (abs_sub _ _).trans ((add_le_add ?_ ?_).trans_eq (by ring))
      · rw [abs_mul, abs_of_nonneg h1.1, abs_of_nonneg (sub_nonneg.mpr (hφ01 _).2)]
        exact (mul_le_of_le_one_right h1.1 (sub_le_self _ (hφ01 _).1)).trans h1.2
      · rw [abs_mul, abs_div, abs_of_nonneg (hφ01 _).1, abs_of_nonneg h2.1,
          abs_of_pos (by linarith : 0 < R_big + 1)]
        exact (mul_le_mul (hφ01 _).2 ((div_le_self h2.1 (by linarith)).trans h2.2)
          (div_nonneg h2.1 (by linarith)) zero_le_one).trans (by linarith),
    by obtain ⟨h0, h0'⟩ := hφ0 _ (hdiv0 (R_big + x₀) (by linarith [hx₀.2]))
       rw [hderiv, add_sub_cancel_left, hx₀_d, h0, h0']; ring⟩

private lemma radialField_eq_at_zero {d : ℕ} (hd : 2 ≤ d) {F G : ℝ → ℝ → ℝ}
    {F₀ G₀ : ℝ → ℝ} (hF_c1 : ContDiffOn ℝ 1 (Function.uncurry F) (Ici 0 ×ˢ Ici 0))
    (hG_c1 : ContDiffOn ℝ 1 (Function.uncurry G) (Ici 0 ×ˢ Ici 0))
    (hF₀ : ContinuousOn F₀ (Ici 0)) (hG₀ : ContinuousOn G₀ (Ici 0))
    (h0_sp : ∀ x : EuclideanSpace ℝ (Fin d),
      radialField (F 0) x = radialField F₀ x ∧ radialField (G 0) x = radialField G₀ x) :
    ∀ r ≥ 0, F 0 r = F₀ r ∧ G 0 r = G₀ r := by
  have hpos : ∀ r > 0, F 0 r = F₀ r ∧ G 0 r = G₀ r := fun r hr ↦ by
    let x : EuclideanSpace ℝ (Fin d) := r • EuclideanSpace.single ⟨0, by omega⟩ 1
    have hc : ∀ {f g : ℝ → ℝ}, radialField f x = radialField g x → f r = g r := fun h ↦ by
      have h' := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp ⟨0, by omega⟩) h
      simp only [radialField_def, show ‖x‖ = r by simp [x, norm_smul, abs_of_pos hr], x,
        PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one] at h'
      exact mul_right_cancel₀ hr.ne' h'
    exact ⟨hc (h0_sp x).1, hc (h0_sp x).2⟩
  have ht0 : ∀ {f : ℝ → ℝ → ℝ} {f₀ : ℝ → ℝ},
      ContDiffOn ℝ 1 (Function.uncurry f) (Ici 0 ×ˢ Ici 0) → ContinuousOn f₀ (Ici 0) →
      (∀ y > 0, f 0 y = f₀ y) → f 0 0 = f₀ 0 := fun hf hf₀ heq ↦ by
    have _ : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have hc := (hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hr ↦
      ⟨le_rfl, hr⟩).continuousOn
    exact tendsto_nhds_unique ((hc 0 le_rfl).mono Ioi_subset_Ici_self)
      (((hf₀ 0 le_rfl).mono Ioi_subset_Ici_self).congr'
        (eventually_nhdsWithin_of_forall fun y hy ↦ (heq y hy).symm))
  intro r hr; rcases hr.eq_or_lt with rfl | hr_pos
  · exact ⟨ht0 hF_c1 hF₀ fun y hy ↦ (hpos y hy).1, ht0 hG_c1 hG₀ fun y hy ↦ (hpos y hy).2⟩
  · exact hpos r hr_pos

/-- **Disproof of Proposition `\ref{prop2}`** (`Radial_EP_5.tex`, lines 1006–1014):
for any `d ≥ 2`, `β ≠ 0`, `R ≥ 0`, and `ε > 0`, there exist `C^2` simple-wave data `(F₀, G₀)`
agreeing with `(β, 0)` on `[0, R]` and `[R₁, ∞)` and globally `ε`-close in `C^1`, with no
global `C^1` polar or radial cold-plasma solution on `[0, ∞)`. -/
theorem not_prop2_compact_small {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : β ≠ 0) :
    ∀ R ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∃ F₀ G₀ : ℝ → ℝ,
      IsInitialData d F₀ G₀ ∧ IsSimpleWaveInitData d F₀ G₀ ∧
      (∀ r ∈ Icc 0 R, F₀ r = β ∧ G₀ r = 0) ∧
      (∃ R₁ > R, ∀ r ≥ R₁, F₀ r = β ∧ G₀ r = 0) ∧
      (∀ r ≥ 0, |F₀ r - β| < ε ∧ |G₀ r| < ε ∧
        |derivWithin F₀ (Ici 0) r| < ε ∧ |derivWithin G₀ (Ici 0) r| < ε) ∧
      (¬ ∃ F G : ℝ → ℝ → ℝ, IsPolarColdPlasmaSolOn d (Ici 0) F G ∧
        ∀ r ≥ 0, F 0 r = F₀ r ∧ G 0 r = G₀ r) ∧
      (¬ ∃ F G : ℝ → ℝ → ℝ,
        ContDiffOn ℝ 1 (Function.uncurry F) (Ici 0 ×ˢ Ici 0) ∧
        ContDiffOn ℝ 1 (Function.uncurry G) (Ici 0 ×ˢ Ici 0) ∧
        IsColdPlasmaSolOn d (Ici 0) (fun t ↦ radialField (F t)) (fun t ↦ radialField (G t)) ∧
        ∀ x : EuclideanSpace ℝ (Fin d),
          radialField (F 0) x = radialField F₀ x ∧ radialField (G 0) x = radialField G₀ x) := by
  intro R hR ε hε; have h0_lt : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  let γ := charTraj d 0 β; let T := charTrajectoryPeriod d 0 β
  have hT_pos : 0 < T := charTrajectoryPeriod_pos hd h0_lt
  have hper := periodic_charTraj hd (F₀ := β) h0_lt
  have hsol_tr := isCharSol_charTraj hd (F₀ := β) h0_lt
  have hγ0 : γ 0 = (0, β) := charTraj_zero d 0 β
  have hd_F0 : HasDerivAt (fun t ↦ (γ t).2) (-β ^ 2) 0 := by
    simpa [γ, hγ0] using ((isCharSol_iff d _ _).mp hsol_tr 0).2
  obtain ⟨r_η, hr_η, hr_neg⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hasDerivAt_iff_tendsto_slope.mp hd_F0).eventually
      (Iio_mem_nhds (by nlinarith [sq_pos_of_ne_zero hβ] : -β ^ 2 < 0)))
  let η : ℝ := min (r_η / 2) (T / 2)
  have hη_pos : 0 < η := lt_min (half_pos hr_η) (half_pos hT_pos)
  have hη_lt_r : η < r_η := (min_le_left _ _).trans_lt (half_lt_self hr_η)
  have hslp_pos : slope (fun t ↦ (γ t).2) 0 η < 0 := hr_neg ⟨Metric.mem_ball.mpr
    (by rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]; exact hη_lt_r), hη_pos.ne'⟩
  have hslp_neg : slope (fun t ↦ (γ t).2) 0 (-η) < 0 := hr_neg ⟨Metric.mem_ball.mpr
    (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hη_pos]; exact hη_lt_r),
    neg_ne_zero.mpr hη_pos.ne'⟩
  rw [slope_def_field, sub_zero, congrArg Prod.snd hγ0] at hslp_pos hslp_neg
  have hγ_eta_lt : (γ η).2 < β := by linarith [(div_lt_iff₀ hη_pos).mp hslp_pos]
  have hγ_neg_gt : β < (γ (-η)).2 := by
    linarith [(div_lt_iff_of_neg (neg_lt_zero.mpr hη_pos)).mp hslp_neg]
  let t₁ : ℝ := if 0 < β then T - η else η; let sgn : ℝ := if 0 < β then -1 else 1
  have ht₁_pos : 0 < t₁ := by
    have := (min_le_right (r_η / 2) (T / 2)).trans_lt (half_lt_self hT_pos)
    dsimp [t₁]; split_ifs <;> linarith
  have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hγ_t₁ : sgn * ((γ t₁).2 - β) < 0 := by
    dsimp [sgn, t₁]; split_ifs
    · have hp := congrArg Prod.snd (hper (-η))
      rw [show -η + T = T - η by ring] at hp; dsimp [γ] at *; linarith
    · linarith
  let κ : ℝ := -(sgn * ((γ t₁).2 - β)) / 2; have hκ_pos : 0 < κ := by dsimp [κ]; linarith
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.continuousAt_iff.mp
    (hsol_tr.continuous_G.continuousAt (x := 0)) (min ε 1) (lt_min hε zero_lt_one)
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.continuousAt_iff.mp
    (hsol_tr.continuous_F.continuousAt (x := 0)) (min (ε / 2) (|β| / 2))
    (lt_min (half_pos hε) (half_pos (abs_pos.mpr hβ)))
  have hcont_diff : ContinuousAt (fun u ↦ sgn * ((γ (t₁ + u)).2 - (γ u).2)) 0 :=
    (continuous_const.mul ((hsol_tr.continuous_F.comp (continuous_const.add continuous_id)).sub
      hsol_tr.continuous_F)).continuousAt
  obtain ⟨δ₃, hδ₃, hδ₃_spec⟩ := Metric.continuousAt_iff.mp hcont_diff κ hκ_pos
  obtain ⟨Cφ, hCφ1, hφ_bd, x₀, hx₀, hx₀_d⟩ := smoothTransition_deriv_bounds
  let M_vec : ℝ := max ((|β| + |β| / 2) * (1 + (d : ℝ))) ((|β| + |β| / 2) ^ 2 + 1) + 1
  have hM_pos : 0 < M_vec := by positivity
  let δ_c : ℝ := min δ₁ (min δ₂ δ₃); have hδc_pos : 0 < δ_c := lt_min hδ₁ (lt_min hδ₂ hδ₃)
  let δ : ℝ := min (δ_c / 2) (min (1 / (4 * Cφ * (|β| + |β| / 2 + 1))) (ε / (4 * Cφ * M_vec)))
  have hδ_pos : 0 < δ := lt_min (half_pos hδc_pos) (lt_min (by positivity) (by positivity))
  have hδ_lt : δ < δ_c := (min_le_left _ _).trans_lt (half_lt_self hδc_pos)
  let R_big : ℝ := max (R + 1) (2 / (δ * κ))
  have hRb_gt : R < R_big := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  obtain ⟨χ, hχ_c2, hχ_bd, hχ_left, hχ_right, hχ_mono, hχ_mid, hχ'_bd, hχ_x₀⟩ :=
    asymmetricBump_spec (hR.trans_lt hRb_gt) hφ_bd hx₀ hx₀_d
  let τ : ℝ → ℝ := fun r ↦ sgn * δ * χ r; have hτ_c2 : ContDiff ℝ 2 τ := contDiff_const.mul hχ_c2
  have hτ_deriv (r : ℝ) (hr : 0 ≤ r) : derivWithin τ (Ici 0) r = sgn * δ * deriv χ r :=
    ((((hχ_c2.of_le one_le_two).differentiable one_ne_zero r).hasDerivAt.const_mul
      (sgn * δ)).hasDerivWithinAt).derivWithin (uniqueDiffOn_Ici 0 r hr)
  have hτ_bd (r : ℝ) : |τ r| ≤ δ := by
    dsimp [τ]; rw [abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_pos hδ_pos,
      abs_of_nonneg (hχ_bd r).1]; exact mul_le_of_le_one_right hδ_pos.le (hχ_bd r).2
  have hτ_small (u : ℝ) (hu : |u| ≤ δ) : |(γ u).1| < min ε 1 ∧
      |(γ u).2 - β| < min (ε / 2) (|β| / 2) ∧ sgn * (γ u).2 < 0 ∧
      |(γ u).2| ≤ |β| + |β| / 2 := by
    have hg1 := hδ₁_spec (by
      rw [Real.dist_eq, sub_zero]; exact hu.trans_lt (hδ_lt.trans_le (min_le_left _ _)))
    have hg2 := hδ₂_spec (by
      rw [Real.dist_eq, sub_zero]
      exact hu.trans_lt (hδ_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
    rw [Real.dist_eq, congrArg Prod.fst hγ0, sub_zero] at hg1
    rw [Real.dist_eq, congrArg Prod.snd hγ0] at hg2
    have hF_abs : |(γ u).2| ≤ |β| + |β| / 2 := by
      have := hg2.trans_le (min_le_right _ _); linarith [abs_sub_abs_le_abs_sub (γ u).2 β]
    have hsgnF : sgn * (γ u).2 < 0 := by
      have h2 := abs_lt.mp (hg2.trans_le (min_le_right _ _)); dsimp [sgn]; split_ifs with hbp
      · rw [abs_of_pos hbp] at h2; linarith
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hbp) hβ)] at h2; linarith
    exact ⟨hg1, hg2, hsgnF, hF_abs⟩
  let G₀ : ℝ → ℝ := fun r ↦ (γ (τ r)).1; let F₀ : ℝ → ℝ := fun r ↦ (γ (τ r)).2
  have hδ_1 : 4 * Cφ * (|β| + |β| / 2 + 1) * δ ≤ 1 :=
    (le_div_iff₀' (by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hn_lt1 (r : ℝ) (hr : 0 ≤ r) : r * derivWithin τ (Ici 0) r * F₀ r < 1 := by
    rw [hτ_deriv r hr]; have hs := hτ_small (τ r) (hτ_bd r)
    rcases le_or_gt r R_big with hr1 | hr1; · rw [(hχ_left r hr1).2]; simp
    rcases le_or_gt r (R_big + 1) with hr2 | hr2
    · rw [show r * (sgn * δ * deriv χ r) * F₀ r =
          (r * δ * deriv χ r) * (sgn * (γ (τ r)).2) by ring]
      exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg hr hδ_pos.le)
        (hχ_mono r ⟨hr1.le, hr2⟩)) hs.2.2.1.le).trans_lt zero_lt_one
    rcases le_or_gt (2 * R_big + 2) r with hr3 | hr3; · rw [(hχ_right r hr3).2]; simp
    have hsdf : |sgn * δ * F₀ r| = δ * |F₀ r| := by
      rw [abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_pos hδ_pos]
    have hmul : |r * (sgn * δ * deriv χ r) * F₀ r| ≤ (2 * Cφ) * (δ * (|β| + |β| / 2 + 1)) := by
      rw [show r * (sgn * δ * deriv χ r) * F₀ r = (r * deriv χ r) * (sgn * δ * F₀ r) by ring,
        abs_mul, hsdf]
      exact mul_le_mul (hχ_mid r ⟨hr2.le, hr3.le⟩) (mul_le_mul_of_nonneg_left
        (le_add_of_le_of_nonneg hs.2.2.2 zero_le_one) hδ_pos.le) (by positivity) (by positivity)
    exact (le_abs_self _).trans_lt (hmul.trans_lt (by linarith [hδ_1, show
      (2 * Cφ) * (δ * (|β| + |β| / 2 + 1)) = 4 * Cφ * (|β| + |β| / 2 + 1) * δ / 2 by ring]))
  have hphase := isInitialData_of_charTraj_phaseShift hd (F_b := β) h0_lt hτ_c2.contDiffOn
  have hno_pol : ¬ ∃ F G : ℝ → ℝ → ℝ, IsPolarColdPlasmaSolOn d (Ici 0) F G ∧
      ∀ r ≥ 0, F 0 r = F₀ r ∧ G 0 r = G₀ r := by
    rintro ⟨F, G, hpol, h0⟩; let r₀ : ℝ := R_big + x₀
    have hr₀_pos : 0 < r₀ := by linarith [hR.trans_lt hRb_gt, hx₀.1]
    have hq_pos : 0 < 1 + r₀ * derivWithin τ (Ici 0) r₀ *
        ((γ (t₁ + τ r₀)).2 - (γ (τ r₀)).2) :=
      (polarSol_phaseShift_radon_eq hd (F_b := β) h0_lt
        (hτ_c2.contDiffOn.of_le one_le_two) hpol h0 hr₀_pos ht₁_pos.le).2.2
    have hκ_step : sgn * ((γ (t₁ + τ r₀)).2 - (γ (τ r₀)).2) < -κ := by
      have h3 := hδ₃_spec (by
        rw [Real.dist_eq, sub_zero]
        exact (hτ_bd r₀).trans_lt (hδ_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
      rw [Real.dist_eq, add_zero, show sgn * ((γ t₁).2 - (γ 0).2) = -2 * κ by
        dsimp [κ]; rw [congrArg Prod.snd hγ0]; ring] at h3
      linarith [(abs_lt.mp h3).2]
    have h2 : 2 ≤ r₀ * (δ * κ) := ((div_le_iff₀ (mul_pos hδ_pos hκ_pos)).mp
      (le_max_right _ _)).trans (mul_le_mul_of_nonneg_right (by dsimp [r₀]; linarith [hx₀.1])
      (mul_pos hδ_pos hκ_pos).le)
    have hmul_lt := mul_lt_mul_of_pos_left hκ_step (mul_pos hr₀_pos hδ_pos)
    rw [hτ_deriv r₀ hr₀_pos.le, hχ_x₀, mul_one, show r₀ * (sgn * δ) * ((γ (t₁ + τ r₀)).2 -
      (γ (τ r₀)).2) = r₀ * δ * (sgn * ((γ (t₁ + τ r₀)).2 - (γ (τ r₀)).2)) by ring] at hq_pos
    linarith [hmul_lt, h2, show r₀ * δ * (-κ) = -(r₀ * (δ * κ)) by ring]
  refine ⟨F₀, G₀, hphase.2.2.2 hn_lt1, hphase.2.2.1, fun r hr ↦ ?_,
    ⟨2 * R_big + 2, by linarith, fun r hr ↦ ?_⟩, ?_, hno_pol, ?_⟩
  · dsimp [F₀, G₀, τ]; rw [(hχ_left r (by linarith [hr.2, hRb_gt])).1, mul_zero]; simp [hγ0]
  · dsimp [F₀, G₀, τ]; rw [(hχ_right r hr).1, mul_zero]; simp [hγ0]
  · intro r hr; have hs := hτ_small (τ r) (hτ_bd r)
    obtain ⟨hG₀_d, hF₀_d⟩ := charTraj_phaseShift_derivWithin hd h0_lt
      (hτ_c2.contDiffOn.of_le one_le_two) hr
    have hτ'_bd : |derivWithin τ (Ici 0) r| ≤ 2 * Cφ * δ := by
      rw [hτ_deriv r hr, abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_pos hδ_pos]
      exact (mul_le_mul_of_nonneg_left (hχ'_bd r) hδ_pos.le).trans_eq (by ring)
    have hg1 : |G₀ r| ≤ 1 := hs.1.le.trans (min_le_right _ _)
    have hG_vec : |F₀ r - (d : ℝ) * F₀ r * G₀ r| ≤ M_vec := by
      have h1 : |F₀ r - (d : ℝ) * F₀ r * G₀ r| ≤ |F₀ r| + (d : ℝ) * |F₀ r| * |G₀ r| := by
        simpa [abs_mul, Nat.abs_cast] using abs_sub (F₀ r) ((d : ℝ) * F₀ r * G₀ r)
      have h2 : (d : ℝ) * |F₀ r| * |G₀ r| ≤ (d : ℝ) * (|β| + |β| / 2) * 1 := by
        gcongr; exact hs.2.2.2
      have hM1 := (le_max_left _ _).trans (le_add_of_le_of_nonneg le_rfl zero_le_one : _ ≤ M_vec)
      exact h1.trans (by linarith)
    have hF_vec : |-F₀ r ^ 2 - G₀ r| ≤ M_vec := by
      have h1 : |-F₀ r ^ 2 - G₀ r| ≤ F₀ r ^ 2 + |G₀ r| :=
        (abs_sub (-F₀ r ^ 2) (G₀ r)).trans_eq (by rw [abs_neg, abs_of_nonneg (sq_nonneg _)])
      have h2 : F₀ r ^ 2 ≤ (|β| + |β| / 2) ^ 2 := by
        rw [← sq_abs (F₀ r)]; nlinarith [abs_nonneg (F₀ r), hs.2.2.2]
      have hM2 := (le_max_right _ _).trans (le_add_of_le_of_nonneg le_rfl zero_le_one : _ ≤ M_vec)
      exact h1.trans (by linarith)
    have hδ_2 : 4 * Cφ * M_vec * δ ≤ ε :=
      (le_div_iff₀' (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
    have hδ_eps : M_vec * (2 * Cφ * δ) < ε := by
      linarith [hδ_2, show M_vec * (2 * Cφ * δ) = 4 * Cφ * M_vec * δ / 2 by ring]
    refine ⟨(hs.2.1.trans_le (min_le_left _ _)).trans (half_lt_self hε),
      hs.1.trans_le (min_le_left _ _), ?_, ?_⟩
    · rw [hF₀_d, abs_mul]; exact (mul_le_mul hF_vec hτ'_bd (abs_nonneg _) hM_pos.le).trans_lt hδ_eps
    · rw [hG₀_d, abs_mul]; exact (mul_le_mul hG_vec hτ'_bd (abs_nonneg _) hM_pos.le).trans_lt hδ_eps
  · rintro ⟨F, G, hF_c1, hG_c1, hcp, h0_sp⟩
    exact hno_pol ⟨F, G, (isColdPlasmaSolOn_radialField_iff (by omega)
      (uniqueDiffOn_Ici 0) hF_c1 hG_c1).mp hcp, radialField_eq_at_zero hd hF_c1 hG_c1
        (hsol_tr.continuous_F.comp hτ_c2.continuous).continuousOn
        (hsol_tr.continuous_G.comp hτ_c2.continuous).continuousOn h0_sp⟩

/-! ### 6. Sharp Repair of Proposition `\ref{prop2}` and Non-Decay of `s(t)` -/

/-- **Sharp repair of Proposition `\ref{prop2}` (Remark line 1038)**: uniform spatial-derivative
smallness `|r τ'(r)| ≤ δ` on `[0, ∞)` ensures global smooth simple-wave solutions. -/
theorem prop2_global_smooth_of_spatial_small {d : ℕ} (hd : 2 ≤ d) {G_b F_b : ℝ}
    (hGb : G_b < 1 / (d : ℝ)) :
    ∃ δ > (0 : ℝ), ∀ τ : ℝ → ℝ, ContDiffOn ℝ 2 τ (Ici 0) →
      (∀ r ≥ 0, |r * derivWithin τ (Ici 0) r| ≤ δ) →
      let G₀ := fun r ↦ (charTraj d G_b F_b (τ r)).1
      let F₀ := fun r ↦ (charTraj d G_b F_b (τ r)).2
      IsInitialData d F₀ G₀ ∧ IsSimpleWaveInitData d F₀ G₀ ∧
      ∃ F G : ℝ → ℝ → ℝ,
        IsPolarColdPlasmaSolOn d (Ici 0) F G ∧
        IsColdPlasmaSolOn d (Ici 0) (fun t ↦ radialField (F t)) (fun t ↦ radialField (G t)) ∧
        IsSimpleWaveSolOn d (Ici 0) (fun t ↦ radialField (F t)) (fun t ↦ radialField (G t)) ∧
        (∀ r ≥ 0, F 0 r = F₀ r ∧ G 0 r = G₀ r) ∧
        (∀ t ≥ 0, ∀ r ≥ 0, 0 < radialDensityProfile d (G t) r) := by
  obtain ⟨_, M, _, _, hbd⟩ := charTraj_bdd hd (F_b := F_b) hGb; let δ := 1 / (4 * (M + 1))
  refine ⟨δ, by positivity, fun τ hτ hτ_bd ↦ ?_⟩; intro G₀ F₀
  have hδM : δ * M ≤ 1 / 4 := by
    dsimp [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  have hn₀ (r : ℝ) (hr : 0 ≤ r) : r * derivWithin τ (Ici 0) r * (charTraj d G_b F_b (τ r)).2 < 1 :=
    (le_abs_self _).trans_lt (by
      have h1 := mul_le_mul (hτ_bd r hr) (hbd (τ r)).2 (abs_nonneg _) (by positivity)
      rw [← abs_mul] at h1; linarith)
  have hq (r₀ : ℝ) (hr₀ : 0 < r₀) (t : ℝ) (_ : 0 ≤ t) : 0 < 1 + r₀ * derivWithin τ (Ici 0) r₀ *
      ((charTraj d G_b F_b (t + τ r₀)).2 - (charTraj d G_b F_b (τ r₀)).2) := by
    have hdiff : |(charTraj d G_b F_b (t + τ r₀)).2 - (charTraj d G_b F_b (τ r₀)).2| ≤ 2 * M :=
      (abs_sub _ _).trans (by linarith [(hbd (t + τ r₀)).2, (hbd (τ r₀)).2])
    have h1 := mul_le_mul (hτ_bd r₀ hr₀.le) hdiff (abs_nonneg _) (by positivity)
    rw [← abs_mul] at h1; linarith [(abs_le.mp (h1.trans (by linarith : δ * (2 * M) ≤ 1 / 2))).1]
  obtain ⟨F, G, hpol, hcp, hsw, h0, hn, _, _⟩ := simpleWave_global_of_phaseShift hd hGb hτ hn₀ hq
  exact ⟨(isInitialData_of_charTraj_phaseShift hd hGb hτ).2.2.2 hn₀,
    (isInitialData_of_charTraj_phaseShift hd hGb hτ).2.2.1, F, G, hpol, hcp, hsw, h0, hn⟩

/-- Specialization of `prop2_global_smooth_of_spatial_small` to `(G_b, F_b) = (0, β)`. -/
theorem prop2_affine_vel_global_smooth {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (_hβ : β ≠ 0) :
    ∃ δ > (0 : ℝ), ∀ τ : ℝ → ℝ, ContDiffOn ℝ 2 τ (Ici 0) →
      (∀ r ≥ 0, |r * derivWithin τ (Ici 0) r| ≤ δ) →
      let G₀ := fun r ↦ (charTraj d 0 β (τ r)).1
      let F₀ := fun r ↦ (charTraj d 0 β (τ r)).2
      IsInitialData d F₀ G₀ ∧ IsSimpleWaveInitData d F₀ G₀ ∧
      ∃ F G, IsPolarColdPlasmaSolOn d (Ici 0) F G ∧
        IsColdPlasmaSolOn d (Ici 0) (fun t ↦ radialField (F t))
          (fun t ↦ radialField (G t)) ∧
        IsSimpleWaveSolOn d (Ici 0) (fun t ↦ radialField (F t))
          (fun t ↦ radialField (G t)) ∧
        (∀ r ≥ 0, F 0 r = F₀ r ∧ G 0 r = G₀ r) ∧
        (∀ t ≥ 0, ∀ r ≥ 0, 0 < radialDensityProfile d (G t) r) :=
  prop2_global_smooth_of_spatial_small hd (by positivity : (0 : ℝ) < 1 / (d : ℝ))

/-- **Non-decay of `s(t) = G_r(t, r(t))`** (`Radial_EP_5.tex`, line 1036): along any global
phase-shift simple wave with `(G_b, F_b) ≠ (0, 0)` and `τ'(r₀) ≠ 0`, `s(t)` is `T`-periodic
and does not converge to `0` as `t → ∞`. -/
theorem prop2_s_nondecay_periodic {d : ℕ} (hd : 2 ≤ d) {G_b F_b : ℝ}
    (hGb : G_b < 1 / (d : ℝ)) (hne : (G_b, F_b) ≠ (0, 0)) {τ : ℝ → ℝ}
    (hτ : ContDiffOn ℝ 1 τ (Ici 0)) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hτ' : derivWithin τ (Ici 0) r₀ ≠ 0) {F G : ℝ → ℝ → ℝ}
    (hpol : IsPolarColdPlasmaSolOn d (Ici 0) F G)
    (h0 : ∀ r ≥ 0, F 0 r = (charTraj d G_b F_b (τ r)).2 ∧
      G 0 r = (charTraj d G_b F_b (τ r)).1) :
    let G₀ := fun r ↦ (charTraj d G_b F_b (τ r)).1
    let F₀ := fun r ↦ (charTraj d G_b F_b (τ r)).2
    let r := charRadiusCurve d (fun _ ↦ G₀) (fun _ ↦ F₀) r₀
    let s := fun t ↦ derivWithin (G t) (Ici 0) (r t)
    let T := charTrajectoryPeriod d G_b F_b
    (∀ t ≥ 0, ∀ k : ℕ, s (t + (k : ℝ) * T) = s t) ∧
    ((charTraj d G_b F_b (τ r₀)).2 ≠ 0 → ∀ k : ℕ, s ((k : ℝ) * T) ≠ 0) ∧
    ¬ Tendsto s atTop (𝓝 0) := by
  intro G₀ F₀ r s T; let γ := charTraj d G_b F_b
  have hT_pos : 0 < T := charTrajectoryPeriod_pos hd hGb
  have hper := periodic_charTraj hd (F₀ := F_b) hGb
  have hsol_tr := isCharSol_charTraj hd (F₀ := F_b) hGb
  have hper_snd : Function.Periodic (fun u ↦ (γ u).2) T := fun u ↦ congrArg Prod.snd (hper u)
  have hper_F : Function.Periodic (fun u ↦ (γ (u + τ r₀)).2) T := fun u ↦ by
    dsimp; rw [show u + T + τ r₀ = (u + τ r₀) + T by ring]; exact hper_snd _
  have hr_per (t : ℝ) (k : ℕ) : r (t + (k : ℝ) * T) = r t := by
    dsimp [r]; rw [charRadiusCurve_def, charRadiusCurve_def]; congr 2
    have hsh (x : ℝ) : (charTraj d (G₀ r₀) (F₀ r₀) x).2 = (γ (x + τ r₀)).2 := by
      dsimp [G₀, F₀, γ]; rw [← charTraj_add hd hGb (τ r₀) x, add_comm]
    simp_rw [hsh]
    have h_int (a b : ℝ) : IntervalIntegrable (fun u ↦ (γ (u + τ r₀)).2) volume a b :=
      (hsol_tr.continuous_F.comp (continuous_id.add continuous_const)).intervalIntegrable a b
    have h0_T : (∫ x in t..t + T, (γ (x + τ r₀)).2) = 0 := by
      have hc := intervalIntegral.integral_comp_add_right (fun u ↦ (γ u).2) (τ r₀) (a := 0) (b := T)
      rw [zero_add, add_comm T (τ r₀), hper_snd.intervalIntegral_add_eq (τ r₀) 0, zero_add] at hc
      rw [hper_F.intervalIntegral_add_eq t 0, zero_add, hc]
      exact integral_charTraj_snd_eq_zero hd hGb
    have hper_int := hper_F.intervalIntegral_add_zsmul_eq (k : ℤ) t h_int
    rw [h0_T, smul_zero] at hper_int
    simpa [zsmul_eq_mul] using (intervalIntegral.integral_add_adjacent_intervals (h_int 0 t)
      (h_int t (t + (k : ℤ) • T))).symm.trans (by rw [hper_int, add_zero])
  have hs_formula (t : ℝ) (ht : 0 ≤ t) : s t =
      (r₀ * derivWithin τ (Ici 0) r₀ * ((γ (t + τ r₀)).2 * (1 - (d : ℝ) * (γ (t + τ r₀)).1))) /
        ((1 + r₀ * derivWithin τ (Ici 0) r₀ * ((γ (t + τ r₀)).2 - (γ (τ r₀)).2)) * r t) := by
    have h := polarSol_phaseShift_radon_eq hd (F_b := F_b) hGb hτ hpol h0 hr₀ ht; dsimp only at h
    exact eq_div_of_mul_eq (mul_pos h.2.2 (charRadiusCurve_pos d _ _ hr₀ t)).ne'
      (by dsimp [s, r, G₀, F₀, γ]; linarith [h.2.1])
  have hs_per (t : ℝ) (ht : 0 ≤ t) (k : ℕ) : s (t + (k : ℝ) * T) = s t := by
    rw [hs_formula (t + (k : ℝ) * T) (by positivity), hs_formula t ht, hr_per t k]
    have hper1 : γ (t + (k : ℝ) * T + τ r₀) = γ (t + τ r₀) := by
      rw [show t + (k : ℝ) * T + τ r₀ = (t + τ r₀) + (k : ℝ) * T by ring]
      exact (hper.nat_mul k) (t + τ r₀)
    rw [hper1]
  have hs_ne (t : ℝ) (ht : 0 ≤ t) (hFt : (γ (t + τ r₀)).2 ≠ 0) : s t ≠ 0 := by
    rw [hs_formula t ht]
    have hq_pos := (polarSol_phaseShift_radon_eq hd (F_b := F_b) hGb hτ hpol h0 hr₀ ht).2.2
    have h1d := charTraj_fst_lt hd (F₀ := F_b) hGb (t + τ r₀)
    rw [lt_div_iff₀ (Nat.cast_pos.mpr (by omega)), mul_comm, ← sub_pos] at h1d
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hr₀.ne' hτ') (mul_ne_zero hFt h1d.ne'))
      (mul_pos hq_pos (charRadiusCurve_pos d _ _ hr₀ t)).ne'
  refine ⟨hs_per, fun hF0 k ↦ ?_, fun hlim ↦ ?_⟩
  · rw [show s ((k : ℝ) * T) = s 0 by simpa using hs_per 0 le_rfl k]
    exact hs_ne 0 le_rfl (by simpa using hF0)
  have hex_t : ∃ t₀ ≥ (0 : ℝ), (γ (t₀ + τ r₀)).2 ≠ 0 := by
    by_contra! hall
    have hF_d := (hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds zero_lt_one) fun x hx ↦ hall x hx.le)
    have hG1 : (γ (1 + τ r₀)).1 = 0 := by
      have := ((isCharSol_iff d _ _).mp (hsol_tr.comp_add (τ r₀)) 1).2.unique hF_d
      rw [hall 1 zero_le_one] at this; linarith
    have hγ1 : γ (1 + τ r₀) = (0, 0) := Prod.ext hG1 (hall 1 zero_le_one)
    have hadd := charTraj_add hd (F₀ := F_b) hGb (1 + τ r₀) (-(1 + τ r₀))
    dsimp [γ] at hγ1 hadd; rw [add_neg_cancel, hγ1] at hadd
    exact hne ((charTraj_zero d G_b F_b).symm.trans (by simpa [γ, charTraj_zero_origin] using hadd))
  obtain ⟨t₀, ht₀, hFt₀⟩ := hex_t
  have hs_lim : Tendsto (fun k : ℕ ↦ s (t₀ + (k : ℝ) * T)) atTop (𝓝 0) := hlim.comp
    (tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hT_pos))
  rw [show (fun k : ℕ ↦ s (t₀ + (k : ℝ) * T)) = fun _ ↦ s t₀ from
    funext fun k ↦ hs_per t₀ ht₀ k] at hs_lim
  exact hs_ne t₀ ht₀ hFt₀ (tendsto_nhds_unique hs_lim tendsto_const_nhds).symm

end

end Papers.arxiv_2201_11099
