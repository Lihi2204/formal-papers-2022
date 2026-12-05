module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberta Filippucci, Marius Ghergu, "Higher
   order evolution inequalities with nonlinear convolution terms", arXiv:2203.10911v1,
   https://arxiv.org/abs/2203.10911v1, DOI: https://doi.org/10.1016/j.na.2022.112881. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Harmonic.Polyharmonic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Foundations for Higher-Order Evolution Inequalities with Nonlinear Convolution Terms

This module establishes the core mathematical definitions, APIs, classical-to-weak bridge, and
benchmark witnesses for R. Filippucci and M. Ghergu, *Higher order evolution inequalities with
nonlinear convolution terms* (`arXiv:2203.10911`,
`Hyperbolic_inequalities.tex`), on genuine Euclidean space-time
carriers `EuclideanSpace ℝ (Fin N) × ℝ` and Mathlib test functions.

## Main declarations

- **Radial decreasing potentials** (Condition `(A)`):
  `Papers.«arxiv-2203.10911».IsRadialDecreasingPotential`,
  `Papers.«arxiv-2203.10911».isRadialDecreasingPotential_def`,
  `Papers.«arxiv-2203.10911».isRadialDecreasingPotential_iff`,
  `Papers.«arxiv-2203.10911».IsRadialDecreasingPotential.continuousOn`,
  `Papers.«arxiv-2203.10911».IsRadialDecreasingPotential.pos`,
  `Papers.«arxiv-2203.10911».IsRadialDecreasingPotential.nonneg`,
  `Papers.«arxiv-2203.10911».IsRadialDecreasingPotential.locallyIntegrable`,
  `Papers.«arxiv-2203.10911».IsRadialDecreasingPotential.exists_sInf_eq`,
  `Papers.«arxiv-2203.10911».IsRadialDecreasingPotential.le_of_mem_Ioo`,
  `Papers.«arxiv-2203.10911».IsRadialDecreasingPotential.exists_le_of_mem_Ioo`,
  `Papers.«arxiv-2203.10911».IsRadialDecreasingPotential.antitoneOn_Ioi`,
  `Papers.«arxiv-2203.10911».IsRadialDecreasingPotential.exists_bddAbove_Ici_one`,
  `Papers.«arxiv-2203.10911».IsRadialDecreasingPotential.integrableOn_ball_one`,
  `Papers.«arxiv-2203.10911».isRadialDecreasingPotential_const_one`,
  `Papers.«arxiv-2203.10911».isRadialDecreasingPotential_rpow_neg`.
- **Radial nonlinear convolution operator and local `L^p` lower bound**:
  `Papers.«arxiv-2203.10911».radialConv`, `Papers.«arxiv-2203.10911».radialConv_def`,
  `Papers.«arxiv-2203.10911».radialConv_nonneg`,
  `Papers.«arxiv-2203.10911».radialConv_zero_fun`,
  `Papers.«arxiv-2203.10911».radialConv_ge_mul_setIntegral_ball`.
- **Weak solutions of higher-order scalar evolution inequalities**:
  `Papers.«arxiv-2203.10911».IsWeakEvolutionSol`,
  `Papers.«arxiv-2203.10911».isWeakEvolutionSol_def`,
  `Papers.«arxiv-2203.10911».isWeakEvolutionSol_iff`,
  `Papers.«arxiv-2203.10911».IsWeakEvolutionSol.one_le_dim`,
  `Papers.«arxiv-2203.10911».IsWeakEvolutionSol.one_le_spaceOrder`,
  `Papers.«arxiv-2203.10911».IsWeakEvolutionSol.one_le_timeOrder`,
  `Papers.«arxiv-2203.10911».IsWeakEvolutionSol.pos_p`,
  `Papers.«arxiv-2203.10911».IsWeakEvolutionSol.pos_q`,
  `Papers.«arxiv-2203.10911».IsWeakEvolutionSol.locallyIntegrable_init`,
  `Papers.«arxiv-2203.10911».IsWeakEvolutionSol.locallyIntegrableOn`,
  `Papers.«arxiv-2203.10911».IsWeakEvolutionSol.locallyIntegrableOn_rpow`,
  `Papers.«arxiv-2203.10911».IsWeakEvolutionSol.ae_integrable_radialConv`,
  `Papers.«arxiv-2203.10911».IsWeakEvolutionSol.locallyIntegrableOn_nonlin`,
  `Papers.«arxiv-2203.10911».IsWeakEvolutionSol.integral_ineq`,
  `Papers.«arxiv-2203.10911».IsWeakEvolutionSol.integral_ineq_of_iteratedDeriv_zero`,
  `Papers.«arxiv-2203.10911».IsWeakEvolutionSol.zero_init_of_ae_nonneg`,
  `Papers.«arxiv-2203.10911».isWeakEvolutionSol_zero`,
  `Papers.«arxiv-2203.10911».isWeakEvolutionSol_of_classical`,
  `Papers.«arxiv-2203.10911».exists_isWeakEvolutionSol_pos`,
  `Papers.«arxiv-2203.10911».not_isWeakEvolutionSol_const_one`,
  `Papers.«arxiv-2203.10911».exists_not_isWeakEvolutionSol_smooth_compactSupport`.

## Source correspondence

Anchored to `Hyperbolic_inequalities.tex`:

- Condition `(A)` and kernel examples (Section 1, lines 102–117):
  `IsRadialDecreasingPotential`, `isRadialDecreasingPotential_const_one`,
  `isRadialDecreasingPotential_rpow_neg`, `IsRadialDecreasingPotential.exists_bddAbove_Ici_one`
  (cf. line 388).
- `\eqref{convl}` and `\eqref{uLp}` (Section 1, lines 127–131, 151–155): `radialConv`,
  `radialConv_nonneg`, `radialConv_ge_mul_setIntegral_ball`.
- `\eqref{main}` and `\eqref{weak_form}` (Section 1, lines 96–144, 150–151):
  `IsWeakEvolutionSol`, `isWeakEvolutionSol_of_classical`, `exists_isWeakEvolutionSol_pos`,
  `not_isWeakEvolutionSol_const_one`, `exists_not_isWeakEvolutionSol_smooth_compactSupport`.
- `\eqref{weak_0}` (Section 2, lines 461–466):
  `IsWeakEvolutionSol.integral_ineq_of_iteratedDeriv_zero`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2203_10911

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Gradient Topology

/-! ### 1. Radial Decreasing Potentials (Condition (A)) -/

section Potential

/-- A radial kernel `K : ℝ → ℝ` on `EuclideanSpace ℝ (Fin N)` satisfies Condition `(A)` if it is
continuous and strictly positive on `(0, ∞)`, radially locally integrable on `ℝ^N`, and satisfies
`inf_{r ∈ (0, R)} K(r) = K(R)` for all sufficiently large `R > R₀ > 1`. -/
def IsRadialDecreasingPotential (N : ℕ) (K : ℝ → ℝ) : Prop :=
  ContinuousOn K (Ioi 0) ∧ (∀ r > 0, 0 < K r) ∧
    LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin N) ↦ K ‖x‖) volume ∧
    ∃ R₀ > (1 : ℝ), ∀ R > R₀, sInf (K '' Ioo 0 R) = K R

/-- Definitional equality for `Papers.«arxiv-2203.10911».IsRadialDecreasingPotential`. -/
theorem isRadialDecreasingPotential_def (N : ℕ) (K : ℝ → ℝ) :
    IsRadialDecreasingPotential N K =
      (ContinuousOn K (Ioi 0) ∧ (∀ r > 0, 0 < K r) ∧
        LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin N) ↦ K ‖x‖) volume ∧
        ∃ R₀ > (1 : ℝ), ∀ R > R₀, sInf (K '' Ioo 0 R) = K R) := rfl

/-- Characterization of `Papers.«arxiv-2203.10911».IsRadialDecreasingPotential`. -/
@[simp, grind =]
theorem isRadialDecreasingPotential_iff (N : ℕ) (K : ℝ → ℝ) :
    IsRadialDecreasingPotential N K ↔
      ContinuousOn K (Ioi 0) ∧ (∀ r > 0, 0 < K r) ∧
        LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin N) ↦ K ‖x‖) volume ∧
        ∃ R₀ > (1 : ℝ), ∀ R > R₀, sInf (K '' Ioo 0 R) = K R := Iff.rfl

/-- Continuity on `(0, ∞)` for a radial decreasing potential. -/
theorem IsRadialDecreasingPotential.continuousOn {N : ℕ} {K : ℝ → ℝ}
    (hK : IsRadialDecreasingPotential N K) : ContinuousOn K (Ioi 0) := hK.1

/-- Strict positivity on `(0, ∞)` for a radial decreasing potential. -/
theorem IsRadialDecreasingPotential.pos {N : ℕ} {K : ℝ → ℝ}
    (hK : IsRadialDecreasingPotential N K) : ∀ r > 0, 0 < K r := hK.2.1

/-- Nonnegativity on `(0, ∞)` for a radial decreasing potential. -/
theorem IsRadialDecreasingPotential.nonneg {N : ℕ} {K : ℝ → ℝ}
    (hK : IsRadialDecreasingPotential N K) : ∀ r > 0, 0 ≤ K r := fun r hr ↦ (hK.pos r hr).le

/-- Radial local integrability on `ℝ^N` for a radial decreasing potential. -/
theorem IsRadialDecreasingPotential.locallyIntegrable {N : ℕ} {K : ℝ → ℝ}
    (hK : IsRadialDecreasingPotential N K) :
    LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin N) ↦ K ‖x‖) volume := hK.2.2.1

/-- Infimum condition `(A)` for a radial decreasing potential. -/
theorem IsRadialDecreasingPotential.exists_sInf_eq {N : ℕ} {K : ℝ → ℝ}
    (hK : IsRadialDecreasingPotential N K) :
    ∃ R₀ > (1 : ℝ), ∀ R > R₀, sInf (K '' Ioo 0 R) = K R := hK.2.2.2

/-- Monotonicity inequality on `(0, R)` from Condition `(A)`: `K R ≤ K r` for `R > R₀` and
`r ∈ (0, R)`. -/
theorem IsRadialDecreasingPotential.le_of_mem_Ioo {N : ℕ} {K : ℝ → ℝ}
    (hK : IsRadialDecreasingPotential N K) {R₀ : ℝ}
    (hR₀ : ∀ R > R₀, sInf (K '' Ioo 0 R) = K R) :
    ∀ R > R₀, ∀ r ∈ Ioo 0 R, K R ≤ K r := by
  intro R hR r hr
  have hbdd : BddBelow (K '' Ioo 0 R) := ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact (hK.pos s hs.1).le⟩
  rw [← hR₀ R hR]
  exact csInf_le hbdd ⟨r, hr, rfl⟩

/-- Existential form of `IsRadialDecreasingPotential.le_of_mem_Ioo` yielding `R₀ > 1`. -/
theorem IsRadialDecreasingPotential.exists_le_of_mem_Ioo {N : ℕ} {K : ℝ → ℝ}
    (hK : IsRadialDecreasingPotential N K) :
    ∃ R₀ > (1 : ℝ), ∀ R > R₀, ∀ r ∈ Ioo 0 R, K R ≤ K r := by
  obtain ⟨R₀, hR₀1, hR₀⟩ := hK.exists_sInf_eq
  exact ⟨R₀, hR₀1, hK.le_of_mem_Ioo hR₀⟩

/-- A radial decreasing potential is antitone on `(R₀, ∞)`. -/
theorem IsRadialDecreasingPotential.antitoneOn_Ioi {N : ℕ} {K : ℝ → ℝ}
    (hK : IsRadialDecreasingPotential N K) {R₀ : ℝ} (hR₀0 : 0 ≤ R₀)
    (hR₀ : ∀ R > R₀, sInf (K '' Ioo 0 R) = K R) : AntitoneOn K (Ioi R₀) := by
  intro r hr R hR hrR
  rcases eq_or_lt_of_le hrR with rfl | hlt
  · exact le_rfl
  · exact hK.le_of_mem_Ioo hR₀ R hR r ⟨hR₀0.trans_lt hr, hlt⟩

/-- Any radial decreasing potential is bounded above on `[1, ∞)` by a positive constant. -/
theorem IsRadialDecreasingPotential.exists_bddAbove_Ici_one {N : ℕ} {K : ℝ → ℝ}
    (hK : IsRadialDecreasingPotential N K) : ∃ M > (0 : ℝ), ∀ r ≥ 1, K r ≤ M := by
  obtain ⟨R₀, hR₀1, hR₀⟩ := hK.exists_sInf_eq
  let R₂ : ℝ := R₀ + 1
  have hsub : Icc (1 : ℝ) R₂ ⊆ Ioi (0 : ℝ) := fun _ hr ↦ zero_lt_one.trans_le hr.1
  obtain ⟨r₀, hr₀, hmax⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := R₂)).exists_isMaxOn
    ⟨1, le_rfl, by linarith⟩ (hK.continuousOn.mono hsub)
  refine ⟨K r₀, hK.pos r₀ (hsub hr₀), fun r hr ↦ ?_⟩
  rcases le_or_gt r R₂ with hrR₂ | hR₂r
  · exact hmax ⟨hr, hrR₂⟩
  · exact (hK.le_of_mem_Ioo hR₀ r (by linarith) R₂ ⟨by linarith, hR₂r⟩).trans
      (hmax ⟨by linarith, le_rfl⟩)

/-- A radial decreasing potential `x ↦ K ‖x‖` is integrable on the unit ball `ball 0 1`. -/
theorem IsRadialDecreasingPotential.integrableOn_ball_one {N : ℕ} {K : ℝ → ℝ}
    (hK : IsRadialDecreasingPotential N K) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin N) ↦ K ‖x‖) (ball 0 1) volume :=
  (hK.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall 0 1)).mono_set
    ball_subset_closedBall

/-- The constant potential `K ≡ 1` satisfies `IsRadialDecreasingPotential` for every dimension
`N`. -/
theorem isRadialDecreasingPotential_const_one {N : ℕ} :
    IsRadialDecreasingPotential N (fun _ ↦ 1) := by
  refine ⟨continuousOn_const, fun _ _ ↦ zero_lt_one,
    (locallyIntegrable_const (1 : ℝ) :
      LocallyIntegrable (fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : ℝ)) volume),
    2, by norm_num, fun R hR ↦ ?_⟩
  have himg : (fun _ : ℝ ↦ (1 : ℝ)) '' Ioo (0 : ℝ) R = {1} := by
    ext y; simp only [mem_image, mem_Ioo, mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨1, ⟨zero_lt_one, by linarith⟩, h.symm⟩⟩
  rw [himg, csInf_singleton]

/-- The Riesz-type power potential `K(r) = r ^ (-α)` satisfies `IsRadialDecreasingPotential`
whenever `0 < α < N`. -/
theorem isRadialDecreasingPotential_rpow_neg {N : ℕ} {α : ℝ} (hα0 : 0 < α)
    (hαN : α < (N : ℝ)) : IsRadialDecreasingPotential N (fun r ↦ r ^ (-α)) := by
  refine ⟨continuousOn_id.rpow_const fun r hr ↦ Or.inl (ne_of_gt hr),
    fun r hr ↦ Real.rpow_pos_of_pos hr (-α), ?_, 2, by norm_num, fun R hR ↦ ?_⟩
  · have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) < -α := by
      rw [finrank_euclideanSpace_fin]; linarith
    simpa [norm_neg] using
      (TauCeti.locallyIntegrable_norm_sub_rpow (E := EuclideanSpace ℝ (Fin N))
        (mu := volume) hs 0)
  · refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt
        ⟨(1 : ℝ) ^ (-α), 1, ⟨zero_lt_one, by linarith⟩, rfl⟩ ?_ ?_
    · rintro _ ⟨r, hr, rfl⟩; exact Real.rpow_le_rpow_of_nonpos hr.1 hr.2.le (by linarith)
    · intro w hw
      have hcont : ContinuousAt (fun r : ℝ ↦ r ^ (-α)) R :=
        Real.continuousAt_rpow_const R (-α) (Or.inl (by linarith))
      have hlt : ∀ᶠ r in 𝓝[<] R, r ^ (-α) < w :=
        (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hw)
      have hmem : ∀ᶠ r in 𝓝[<] R, r ∈ Ioo (0 : ℝ) R := by
        filter_upwards [Ioo_mem_nhdsLT (by linarith : (0 : ℝ) < R)] with r hr using hr
      obtain ⟨r, hr_lt, hr_mem⟩ := (hlt.and hmem).exists
      exact ⟨r ^ (-α), ⟨r, hr_mem, rfl⟩, hr_lt⟩

end Potential

/-! ### 2. Radial Nonlinear Convolution -/

section Convolution

/-- Spatial radial convolution `(K * |u|^p)(x, t) = ∫ y, K ‖x - y‖ * |u (y, t)| ^ p`. -/
def radialConv {N : ℕ} (K : ℝ → ℝ) (p : ℝ) (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin N), K ‖x - y‖ * |u (y, t)| ^ p

/-- Definitional formula for `Papers.«arxiv-2203.10911».radialConv`. -/
theorem radialConv_def {N : ℕ} (K : ℝ → ℝ) (p : ℝ) (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    radialConv K p u x t = ∫ y : EuclideanSpace ℝ (Fin N), K ‖x - y‖ * |u (y, t)| ^ p := rfl

/-- Nonnegativity of `radialConv K p u x t` for `1 ≤ N` assuming only `0 ≤ K r` for `r > 0`, using
`{x}` having measure zero so `K 0` is never constrained. -/
theorem radialConv_nonneg {N : ℕ} (hN : 1 ≤ N) {K : ℝ → ℝ} (hK : ∀ r > 0, 0 ≤ K r) (p : ℝ)
    (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    0 ≤ radialConv K p u x t := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    ⟨⟨0, EuclideanSpace.single ⟨0, hN⟩ 1, fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v ⟨0, hN⟩) h
      simp at h0⟩⟩
  refine integral_nonneg_of_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with y hy
  have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy))
  exact mul_nonneg (hK ‖x - y‖ hnorm) (Real.rpow_nonneg (abs_nonneg _) p)

/-- The radial convolution of the zero function vanishes for `0 < p`. -/
theorem radialConv_zero_fun {N : ℕ} (K : ℝ → ℝ) {p : ℝ} (hp : 0 < p)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) : radialConv K p 0 x t = 0 := by
  simp [radialConv_def, Real.zero_rpow hp.ne']

/-- Lower bound on `ball 0 R` for the radial convolution: whenever `1 ≤ N`, `K` satisfies
Condition `(A)` with threshold `R₀ < R`, `x ∈ ball 0 R`, and `y ↦ K ‖x - y‖ * |u (y, t)| ^ p`
is integrable, `y ↦ |u (y, t)| ^ p` is integrable on `ball 0 R` and
`K (2 * R) * ∫ y in ball 0 R, |u (y, t)| ^ p ≤ radialConv K p u x t`. -/
theorem radialConv_ge_mul_setIntegral_ball {N : ℕ} (hN : 1 ≤ N) {p : ℝ} {K : ℝ → ℝ}
    (hK : IsRadialDecreasingPotential N K) {R₀ R : ℝ} (hR₀0 : 0 ≤ R₀)
    (hR₀ : ∀ R' > R₀, sInf (K '' Ioo 0 R') = K R') (hRR₀ : R₀ < R)
    {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) R) {t : ℝ}
    (hint : Integrable (fun y ↦ K ‖x - y‖ * |u (y, t)| ^ p) volume) :
    IntegrableOn (fun y ↦ |u (y, t)| ^ p) (ball (0 : EuclideanSpace ℝ (Fin N)) R) volume ∧
      K (2 * R) * ∫ y in ball (0 : EuclideanSpace ℝ (Fin N)) R, |u (y, t)| ^ p ≤
        radialConv K p u x t := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    ⟨⟨0, EuclideanSpace.single ⟨0, hN⟩ 1, fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v ⟨0, hN⟩) h
      simp at h0⟩⟩
  have hR : 0 < R := hR₀0.trans_lt hRR₀
  have h2R : R₀ < 2 * R := by linarith
  have hK2R : 0 < K (2 * R) := hK.pos (2 * R) (by linarith)
  have h_inv_cont : ContinuousOn (fun y : EuclideanSpace ℝ (Fin N) ↦ (K ‖x - y‖)⁻¹) ({x}ᶜ) :=
    ContinuousOn.inv₀
      (hK.continuousOn.comp (continuous_const.sub continuous_id).norm.continuousOn
        fun y hy ↦ norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy)))
      fun y hy ↦ (hK.pos _ (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy)))).ne'
  have h_inv_aesm :
      AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin N) ↦ (K ‖x - y‖)⁻¹) volume := by
    have hrest : volume.restrict ({x}ᶜ : Set (EuclideanSpace ℝ (Fin N))) = volume :=
      Measure.restrict_eq_self_of_ae_mem (compl_mem_ae_iff.mpr (measure_singleton x))
    have hs := h_inv_cont.aestronglyMeasurable (measurableSet_singleton x).compl (μ := volume)
    rwa [hrest] at hs
  have hpow_aesm : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin N) ↦ |u (y, t)| ^ p)
      volume := by
    refine (h_inv_aesm.mul hint.aestronglyMeasurable).congr ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with y hy
    have hKpos := hK.pos ‖x - y‖ (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy)))
    simp [inv_mul_cancel_left₀ hKpos.ne']
  have hle_on : ∀ᵐ y ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) R)),
      K (2 * R) * |u (y, t)| ^ p ≤ K ‖x - y‖ * |u (y, t)| ^ p := by
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with y hy hy_mem
    have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy))
    have hnorm_lt : ‖x - y‖ < 2 * R := by
      have hx' : ‖x‖ < R := mem_ball_zero_iff.mp hx
      have hy' : ‖y‖ < R := mem_ball_zero_iff.mp hy_mem
      calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
        _ < R + R := add_lt_add hx' hy'
        _ = 2 * R := by ring
    exact mul_le_mul_of_nonneg_right
      (hK.le_of_mem_Ioo hR₀ (2 * R) h2R ‖x - y‖ ⟨hnorm_pos, hnorm_lt⟩)
      (Real.rpow_nonneg (abs_nonneg _) _)
  have hint_ball :
      IntegrableOn (fun y ↦ |u (y, t)| ^ p) (ball (0 : EuclideanSpace ℝ (Fin N)) R) volume := by
    refine (hint.integrableOn.const_mul (K (2 * R))⁻¹).mono' hpow_aesm.restrict ?_
    filter_upwards [hle_on] with y hy
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact (le_inv_mul_iff₀ hK2R).mpr (by linarith)
  refine ⟨hint_ball, ?_⟩
  rw [radialConv_def]
  calc K (2 * R) * ∫ y in ball (0 : EuclideanSpace ℝ (Fin N)) R, |u (y, t)| ^ p
      = ∫ y in ball (0 : EuclideanSpace ℝ (Fin N)) R, K (2 * R) * |u (y, t)| ^ p := by
        rw [integral_const_mul]
    _ ≤ ∫ y in ball (0 : EuclideanSpace ℝ (Fin N)) R, K ‖x - y‖ * |u (y, t)| ^ p :=
        integral_mono_ae (hint_ball.const_mul (K (2 * R))) hint.integrableOn hle_on
    _ ≤ ∫ y : EuclideanSpace ℝ (Fin N), K ‖x - y‖ * |u (y, t)| ^ p := by
        refine setIntegral_le_integral hint ?_
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with y hy
        exact mul_nonneg (hK.pos ‖x - y‖ (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy)))).le
          (Real.rpow_nonneg (abs_nonneg _) _)

end Convolution

/-! ### 3. Weak Evolution Inequality Solutions -/

section WeakSol

/-- Weak solution of the higher-order nonlocal evolution inequality
`∂_t^k u + (-Δ)^m u ≥ (K * |u|^p) |u|^q` on `ℝ^N × (0, ∞)` with initial data
`uInit i = ∂_t^i u(·, 0)` for `0 ≤ i < k`. -/
def IsWeakEvolutionSol {N : ℕ} (m k : ℕ) (p q : ℝ) (K : ℝ → ℝ)
    (uInit : Fin k → EuclideanSpace ℝ (Fin N) → ℝ) (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop :=
  (1 ≤ N ∧ 1 ≤ m ∧ 1 ≤ k ∧ 0 < p ∧ 0 < q) ∧
    (∀ i : Fin k, LocallyIntegrable (uInit i) volume) ∧
    LocallyIntegrableOn u (univ ×ˢ Ici (0 : ℝ)) (volume.prod volume) ∧
    LocallyIntegrableOn (fun pt ↦ |u pt| ^ p) (univ ×ˢ Ioi (0 : ℝ)) (volume.prod volume) ∧
    (∀ᵐ pt ∂((volume.prod volume).restrict (univ ×ˢ Ioi (0 : ℝ))),
      Integrable (fun y ↦ K ‖pt.1 - y‖ * |u (y, pt.2)| ^ p) volume) ∧
    LocallyIntegrableOn (fun pt ↦ radialConv K p u pt.1 pt.2 * |u pt| ^ q)
      (univ ×ˢ Ici (0 : ℝ)) (volume.prod volume) ∧
    (∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N) × ℝ)), ℝ), (∀ pt, 0 ≤ φ pt) →
      ∫ pt in (univ ×ˢ Ioi (0 : ℝ)), radialConv K p u pt.1 pt.2 * |u pt| ^ q * φ pt ≤
        (∑ i ∈ Finset.Icc 1 k, if h : k - i < k then
          (-1 : ℝ) ^ i * ∫ x, uInit ⟨k - i, h⟩ x * iteratedDeriv (i - 1) (fun s ↦ φ (x, s)) 0
        else 0) +
        ∫ pt in (univ ×ˢ Ioi (0 : ℝ)),
          u pt * ((-1 : ℝ) ^ k * iteratedDeriv k (fun s ↦ φ (pt.1, s)) pt.2 +
            (-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ φ (y, pt.2)) pt.1))

/-- Definitional equality for `Papers.«arxiv-2203.10911».IsWeakEvolutionSol`. -/
theorem isWeakEvolutionSol_def {N : ℕ} (m k : ℕ) (p q : ℝ) (K : ℝ → ℝ)
    (uInit : Fin k → EuclideanSpace ℝ (Fin N) → ℝ) (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) :
    IsWeakEvolutionSol m k p q K uInit u =
      ((1 ≤ N ∧ 1 ≤ m ∧ 1 ≤ k ∧ 0 < p ∧ 0 < q) ∧
        (∀ i : Fin k, LocallyIntegrable (uInit i) volume) ∧
        LocallyIntegrableOn u (univ ×ˢ Ici (0 : ℝ)) (volume.prod volume) ∧
        LocallyIntegrableOn (fun pt ↦ |u pt| ^ p) (univ ×ˢ Ioi (0 : ℝ)) (volume.prod volume) ∧
        (∀ᵐ pt ∂((volume.prod volume).restrict (univ ×ˢ Ioi (0 : ℝ))),
          Integrable (fun y ↦ K ‖pt.1 - y‖ * |u (y, pt.2)| ^ p) volume) ∧
        LocallyIntegrableOn (fun pt ↦ radialConv K p u pt.1 pt.2 * |u pt| ^ q)
          (univ ×ˢ Ici (0 : ℝ)) (volume.prod volume) ∧
        (∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N) × ℝ)), ℝ), (∀ pt, 0 ≤ φ pt) →
          ∫ pt in (univ ×ˢ Ioi (0 : ℝ)), radialConv K p u pt.1 pt.2 * |u pt| ^ q * φ pt ≤
            (∑ i ∈ Finset.Icc 1 k, if h : k - i < k then
              (-1 : ℝ) ^ i *
                ∫ x, uInit ⟨k - i, h⟩ x * iteratedDeriv (i - 1) (fun s ↦ φ (x, s)) 0
            else 0) +
            ∫ pt in (univ ×ˢ Ioi (0 : ℝ)),
              u pt * ((-1 : ℝ) ^ k * iteratedDeriv k (fun s ↦ φ (pt.1, s)) pt.2 +
                (-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ φ (y, pt.2)) pt.1))) := rfl

/-- Characterization of `Papers.«arxiv-2203.10911».IsWeakEvolutionSol`. -/
@[simp, grind =]
theorem isWeakEvolutionSol_iff {N : ℕ} (m k : ℕ) (p q : ℝ) (K : ℝ → ℝ)
    (uInit : Fin k → EuclideanSpace ℝ (Fin N) → ℝ) (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) :
    IsWeakEvolutionSol m k p q K uInit u ↔
      (1 ≤ N ∧ 1 ≤ m ∧ 1 ≤ k ∧ 0 < p ∧ 0 < q) ∧
        (∀ i : Fin k, LocallyIntegrable (uInit i) volume) ∧
        LocallyIntegrableOn u (univ ×ˢ Ici (0 : ℝ)) (volume.prod volume) ∧
        LocallyIntegrableOn (fun pt ↦ |u pt| ^ p) (univ ×ˢ Ioi (0 : ℝ)) (volume.prod volume) ∧
        (∀ᵐ pt ∂((volume.prod volume).restrict (univ ×ˢ Ioi (0 : ℝ))),
          Integrable (fun y ↦ K ‖pt.1 - y‖ * |u (y, pt.2)| ^ p) volume) ∧
        LocallyIntegrableOn (fun pt ↦ radialConv K p u pt.1 pt.2 * |u pt| ^ q)
          (univ ×ˢ Ici (0 : ℝ)) (volume.prod volume) ∧
        (∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N) × ℝ)), ℝ), (∀ pt, 0 ≤ φ pt) →
          ∫ pt in (univ ×ˢ Ioi (0 : ℝ)), radialConv K p u pt.1 pt.2 * |u pt| ^ q * φ pt ≤
            (∑ i ∈ Finset.Icc 1 k, if h : k - i < k then
              (-1 : ℝ) ^ i *
                ∫ x, uInit ⟨k - i, h⟩ x * iteratedDeriv (i - 1) (fun s ↦ φ (x, s)) 0
            else 0) +
            ∫ pt in (univ ×ˢ Ioi (0 : ℝ)),
              u pt * ((-1 : ℝ) ^ k * iteratedDeriv k (fun s ↦ φ (pt.1, s)) pt.2 +
                (-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ φ (y, pt.2)) pt.1)) := Iff.rfl

section WeakSolProjections

variable {N m k : ℕ} {p q : ℝ} {K : ℝ → ℝ}
  {uInit : Fin k → EuclideanSpace ℝ (Fin N) → ℝ} {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- Spatial dimension bound `1 ≤ N` for a weak evolution solution. -/
theorem IsWeakEvolutionSol.one_le_dim (h : IsWeakEvolutionSol m k p q K uInit u) : 1 ≤ N := h.1.1

/-- Spatial differential order bound `1 ≤ m` for a weak evolution solution. -/
theorem IsWeakEvolutionSol.one_le_spaceOrder (h : IsWeakEvolutionSol m k p q K uInit u) :
    1 ≤ m := h.1.2.1

/-- Temporal differential order bound `1 ≤ k` for a weak evolution solution. -/
theorem IsWeakEvolutionSol.one_le_timeOrder (h : IsWeakEvolutionSol m k p q K uInit u) :
    1 ≤ k := h.1.2.2.1

/-- Positivity of the convolution exponent `p` for a weak evolution solution. -/
theorem IsWeakEvolutionSol.pos_p (h : IsWeakEvolutionSol m k p q K uInit u) : 0 < p := h.1.2.2.2.1

/-- Positivity of the local exponent `q` for a weak evolution solution. -/
theorem IsWeakEvolutionSol.pos_q (h : IsWeakEvolutionSol m k p q K uInit u) : 0 < q := h.1.2.2.2.2

/-- Local integrability of initial data for a weak evolution solution. -/
theorem IsWeakEvolutionSol.locallyIntegrable_init (h : IsWeakEvolutionSol m k p q K uInit u)
    (i : Fin k) : LocallyIntegrable (uInit i) volume := h.2.1 i

/-- Local integrability of `u` on `ℝ^N × [0, ∞)` for a weak evolution solution. -/
theorem IsWeakEvolutionSol.locallyIntegrableOn (h : IsWeakEvolutionSol m k p q K uInit u) :
    LocallyIntegrableOn u (univ ×ˢ Ici (0 : ℝ)) (volume.prod volume) := h.2.2.1

/-- Local `L^p` integrability of `u` on `ℝ^N × (0, ∞)` for a weak evolution solution. -/
theorem IsWeakEvolutionSol.locallyIntegrableOn_rpow (h : IsWeakEvolutionSol m k p q K uInit u) :
    LocallyIntegrableOn (fun pt ↦ |u pt| ^ p) (univ ×ˢ Ioi (0 : ℝ)) (volume.prod volume) :=
  h.2.2.2.1

/-- Almost-everywhere integrability of the convolution integral on `ℝ^N × (0, ∞)`. -/
theorem IsWeakEvolutionSol.ae_integrable_radialConv (h : IsWeakEvolutionSol m k p q K uInit u) :
    ∀ᵐ pt ∂((volume.prod volume).restrict (univ ×ˢ Ioi (0 : ℝ))),
      Integrable (fun y ↦ K ‖pt.1 - y‖ * |u (y, pt.2)| ^ p) volume := h.2.2.2.2.1

/-- Local integrability of `(K * |u|^p) |u|^q` on `ℝ^N × [0, ∞)`. -/
theorem IsWeakEvolutionSol.locallyIntegrableOn_nonlin (h : IsWeakEvolutionSol m k p q K uInit u) :
    LocallyIntegrableOn (fun pt ↦ radialConv K p u pt.1 pt.2 * |u pt| ^ q)
      (univ ×ˢ Ici (0 : ℝ)) (volume.prod volume) := h.2.2.2.2.2.1

/-- Weak integral inequality for a weak evolution solution against nonnegative test functions. -/
theorem IsWeakEvolutionSol.integral_ineq (h : IsWeakEvolutionSol m k p q K uInit u)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N) × ℝ)), ℝ)) (hφ : ∀ pt, 0 ≤ φ pt) :
    ∫ pt in (univ ×ˢ Ioi (0 : ℝ)), radialConv K p u pt.1 pt.2 * |u pt| ^ q * φ pt ≤
      (∑ i ∈ Finset.Icc 1 k, if hlt : k - i < k then
        (-1 : ℝ) ^ i * ∫ x, uInit ⟨k - i, hlt⟩ x * iteratedDeriv (i - 1) (fun s ↦ φ (x, s)) 0
      else 0) +
      ∫ pt in (univ ×ˢ Ioi (0 : ℝ)),
        u pt * ((-1 : ℝ) ^ k * iteratedDeriv k (fun s ↦ φ (pt.1, s)) pt.2 +
          (-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ φ (y, pt.2)) pt.1) :=
  h.2.2.2.2.2.2 φ hφ

end WeakSolProjections

private lemma sum_Icc_init_eq_single_of_deriv_zero {N k : ℕ} (hk : 1 ≤ k)
    (uInit : Fin k → EuclideanSpace ℝ (Fin N) → ℝ) (φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (hφ0 : ∀ x, ∀ j, 1 ≤ j → j < k → iteratedDeriv j (fun s ↦ φ (x, s)) 0 = 0) :
    (∑ i ∈ Finset.Icc 1 k, if hlt : k - i < k then
      (-1 : ℝ) ^ i * ∫ x, uInit ⟨k - i, hlt⟩ x * iteratedDeriv (i - 1) (fun s ↦ φ (x, s)) 0
    else 0) = -∫ x, uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x * φ (x, 0) := by
  have hsub : ∀ i ∈ Finset.Icc 1 k,
      (if hlt : k - i < k then
        (-1 : ℝ) ^ i * ∫ x, uInit ⟨k - i, hlt⟩ x * iteratedDeriv (i - 1) (fun s ↦ φ (x, s)) 0
      else 0) =
      if i = 1 then -∫ x, uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x * φ (x, 0) else 0 := by
    intro i hi
    have hi' := Finset.mem_Icc.mp hi
    have hlt : k - i < k := by omega
    simp only [hlt, ↓reduceDIte]
    split_ifs with hi1
    · subst hi1; simp
    · simp [fun x ↦ hφ0 x (i - 1) (by omega) (by omega)]
  rw [Finset.sum_congr rfl hsub, Finset.sum_ite_eq']
  simp [hk]

/-- Simplified weak inequality when all time derivatives of `φ` of orders `1 ≤ j < k` vanish at
`t = 0`: only the `(k - 1)`-th initial datum enters on the left-hand side. -/
theorem IsWeakEvolutionSol.integral_ineq_of_iteratedDeriv_zero {N m k : ℕ} {p q : ℝ} {K : ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin N) → ℝ} {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (h : IsWeakEvolutionSol m k p q K uInit u)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N) × ℝ)), ℝ)) (hφ : ∀ pt, 0 ≤ φ pt)
    (hφ0 : ∀ x, ∀ j, 1 ≤ j → j < k → iteratedDeriv j (fun s ↦ φ (x, s)) 0 = 0) :
    (∫ x, uInit ⟨k - 1, Nat.sub_lt h.one_le_timeOrder zero_lt_one⟩ x * φ (x, 0)) +
      ∫ pt in (univ ×ˢ Ioi (0 : ℝ)), radialConv K p u pt.1 pt.2 * |u pt| ^ q * φ pt ≤
        ∫ pt in (univ ×ˢ Ioi (0 : ℝ)),
          u pt * ((-1 : ℝ) ^ k * iteratedDeriv k (fun s ↦ φ (pt.1, s)) pt.2 +
            (-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ φ (y, pt.2)) pt.1) := by
  have hineq := h.integral_ineq φ hφ
  rw [sum_Icc_init_eq_single_of_deriv_zero h.one_le_timeOrder uInit φ hφ0] at hineq
  linarith

/-- The zero function `u = 0` with zero initial data is a weak evolution solution whenever
`1 ≤ N, m, k` and `0 < p, q`. -/
theorem isWeakEvolutionSol_zero {N m k : ℕ} {p q : ℝ}
    (hN : 1 ≤ N) (hm : 1 ≤ m) (hk : 1 ≤ k) (hp : 0 < p) (hq : 0 < q) (K : ℝ → ℝ) :
    IsWeakEvolutionSol (N := N) m k p q K 0 0 := by
  refine ⟨⟨hN, hm, hk, hp, hq⟩, fun _ ↦ locallyIntegrable_zero, locallyIntegrableOn_zero, ?_, ?_,
    ?_, fun φ _ ↦ ?_⟩
  · simp only [Pi.zero_apply, abs_zero, Real.zero_rpow hp.ne']; exact locallyIntegrableOn_zero
  · exact Filter.Eventually.of_forall fun _ ↦ by
      simp [Real.zero_rpow hp.ne']
  · simp only [Pi.zero_apply, abs_zero, Real.zero_rpow hq.ne', mul_zero]
    exact locallyIntegrableOn_zero
  · simp [Real.zero_rpow hq.ne']

/-! #### Classical-to-Weak Solution Bridge -/

private lemma contDiff_iteratedDeriv_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k f) := by
  rw [iteratedDeriv_eq_iterate]
  induction k with
  | zero => exact hf
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.deriv'

private noncomputable def timeDerivStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E × ℝ → ℝ) : E × ℝ → ℝ := fun pt ↦ fderiv ℝ g pt (0, 1)

private lemma contDiff_iterate_timeDerivStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (k : ℕ) : ContDiff ℝ ∞ (timeDerivStep^[k] g) := by
  induction k with
  | zero => exact hg
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

private lemma iteratedDeriv_prod_right_eq_iterate {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (k : ℕ) (x : E) (t : ℝ) :
    iteratedDeriv k (fun s ↦ g (x, s)) t = (timeDerivStep^[k] g) (x, t) := by
  induction k generalizing x t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    rw [show iteratedDeriv k (fun s ↦ g (x, s)) = fun s ↦ (timeDerivStep^[k] g) (x, s) from
      funext fun s ↦ ih x s]
    have hk_cd := contDiff_iterate_timeDerivStep hg k
    have h1 : HasFDerivAt (timeDerivStep^[k] g) (fderiv ℝ (timeDerivStep^[k] g) (x, t)) (x, t) :=
      (hk_cd.differentiable (by simp) (x, t)).hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, (1 : ℝ)) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    simpa [timeDerivStep, Function.comp_def] using (h1.comp_hasDerivAt t h2).deriv

private lemma contDiff_iteratedDeriv_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (k : ℕ) :
    ContDiff ℝ ∞ (fun pt : E × ℝ ↦ iteratedDeriv k (fun s ↦ g (pt.1, s)) pt.2) := by
  rw [show (fun pt : E × ℝ ↦ iteratedDeriv k (fun s ↦ g (pt.1, s)) pt.2) =
      timeDerivStep^[k] g from funext fun pt ↦ iteratedDeriv_prod_right_eq_iterate hg k pt.1 pt.2]
  exact contDiff_iterate_timeDerivStep hg k

private lemma laplacian_prod_left_eq_sum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {g : E × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (x : E) (t : ℝ) :
    Δ (fun y ↦ g (y, t)) x =
      ∑ i, fderiv ℝ (fun p : E × ℝ ↦ fderiv ℝ g p (stdOrthonormalBasis ℝ E i, 0)) (x, t)
        (stdOrthonormalBasis ℝ E i, 0) := by
  set b := stdOrthonormalBasis ℝ E
  have hgt : ContDiff ℝ ∞ (fun y ↦ g (y, t)) := hg.comp (contDiff_id.prodMk contDiff_const)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
    ((hgt.fderiv_right (by simp)).differentiable one_ne_zero x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : ∀ y : E, fderiv ℝ (fun z ↦ g (z, t)) y (b i) = fderiv ℝ g (y, t) (b i, 0) := fun y ↦ by
    have hc : HasFDerivAt (fun z ↦ g (z, t))
        ((fderiv ℝ g (y, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) y :=
      (hg.differentiable (by simp) (y, t)).hasFDerivAt.comp y
        (hasFDerivAt_id y |>.prodMk (hasFDerivAt_const t y))
    simp [hc.fderiv]
  simp_rw [h1]
  let h₁ : E × ℝ → ℝ := fun p ↦ fderiv ℝ g p (b i, 0)
  have hh₁ : ContDiff ℝ ∞ h₁ := (hg.fderiv_right (by simp)).clm_apply contDiff_const
  have hh₁' : HasFDerivAt h₁ (fderiv ℝ h₁ (x, t)) (x, t) :=
    (hh₁.differentiable (by simp) (x, t)).hasFDerivAt
  have hmk : HasFDerivAt (fun z : E ↦ (z, t)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have hh₁c := hh₁'.comp x hmk
  simpa [h₁, Function.comp_def] using congrFun (congrArg DFunLike.coe hh₁c.fderiv) (b i)

private lemma contDiff_laplacian_fst {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {g : E × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun pt : E × ℝ ↦ Δ (fun y ↦ g (y, pt.2)) pt.1) := by
  rw [show (fun pt : E × ℝ ↦ Δ (fun y ↦ g (y, pt.2)) pt.1) =
      fun pt ↦ ∑ i, fderiv ℝ (fun p : E × ℝ ↦ fderiv ℝ g p (stdOrthonormalBasis ℝ E i, 0)) pt
        (stdOrthonormalBasis ℝ E i, 0) from funext fun pt ↦ laplacian_prod_left_eq_sum hg pt.1 pt.2]
  refine ContDiff.sum fun i _ ↦ ?_
  exact (((hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).fderiv_right
    (m := ∞) (by simp)).clm_apply contDiff_const

private lemma contDiff_iteratedLaplacian_fst {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {g : E × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (m : ℕ) : ContDiff ℝ ∞ (fun pt : E × ℝ ↦ iteratedLaplacian m (fun y ↦ g (y, pt.2)) pt.1) := by
  induction m with
  | zero => simpa [iteratedLaplacian_zero] using hg
  | succ m ih =>
    let G : E × ℝ → ℝ := fun q ↦ iteratedLaplacian m (fun z ↦ g (z, q.2)) q.1
    rw [show (fun pt : E × ℝ ↦ iteratedLaplacian (m + 1) (fun y ↦ g (y, pt.2)) pt.1) =
      fun pt ↦ Δ (fun y ↦ G (y, pt.2)) pt.1 from
        funext fun pt ↦ congrFun (iteratedLaplacian_succ m (fun z ↦ g (z, pt.2))) pt.1]
    exact contDiff_laplacian_fst ih

private lemma hasCompactSupport_slice_right {E : Type*} [TopologicalSpace E]
    {φ : E × ℝ → ℝ} (hφ : HasCompactSupport φ) (x : E) :
    HasCompactSupport (fun s ↦ φ (x, s)) :=
  HasCompactSupport.of_support_subset_isCompact (hφ.image continuous_snd)
    fun _ hs ↦ mem_image_of_mem _ (subset_tsupport φ hs)

private lemma hasCompactSupport_slice_left {E : Type*} [TopologicalSpace E] [T2Space E]
    {φ : E × ℝ → ℝ} (hφ : HasCompactSupport φ) (t : ℝ) :
    HasCompactSupport (fun y ↦ φ (y, t)) :=
  HasCompactSupport.of_support_subset_isCompact (hφ.image continuous_fst)
    fun _ hs ↦ mem_image_of_mem _ (subset_tsupport φ hs)

private lemma support_iteratedDeriv_snd_subset_tsupport {E : Type*} [NormedAddCommGroup E]
    {φ : E × ℝ → ℝ} (k : ℕ) :
    Function.support (fun pt : E × ℝ ↦ iteratedDeriv k (fun s ↦ φ (pt.1, s)) pt.2) ⊆
      tsupport φ := by
  intro pt hpt; by_contra hnot
  have hslice : (fun s ↦ φ (pt.1, s)) =ᶠ[𝓝 pt.2] 0 :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually
      (notMem_tsupport_iff_eventuallyEq.mp hnot)
  exact hpt (by simpa using hslice.iteratedDeriv_eq k)

private lemma support_iteratedLaplacian_fst_subset_tsupport {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : E × ℝ → ℝ} (m : ℕ) :
    Function.support (fun pt : E × ℝ ↦ iteratedLaplacian m (fun y ↦ φ (y, pt.2)) pt.1) ⊆
      tsupport φ := by
  intro pt hpt; by_contra hnot
  have hslice : (fun y ↦ φ (y, pt.2)) =ᶠ[𝓝 pt.1] 0 :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually
      (notMem_tsupport_iff_eventuallyEq.mp hnot)
  exact hpt (by simpa [iteratedLaplacian_zero_fun] using
    (iteratedLaplacian_congr_nhds m hslice).self_of_nhds)

private lemma integral_Ioi_iteratedDeriv_mul_eq {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (k : ℕ) :
    ∫ t in Ioi (0 : ℝ), iteratedDeriv k f t * g t =
      (∑ i ∈ Finset.Icc 1 k,
        (-1 : ℝ) ^ i * iteratedDeriv (k - i) f 0 * iteratedDeriv (i - 1) g 0) +
      (-1 : ℝ) ^ k * ∫ t in Ioi (0 : ℝ), f t * iteratedDeriv k g t := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have hf' : ContDiff ℝ ∞ (deriv f) := hf.deriv'
    simp_rw [fun t ↦ congrFun (iteratedDeriv_succ' (n := k) (f := f)) t]
    rw [ih hf']
    have hg_cs : HasCompactSupport (iteratedDeriv k g) := hgc.mono' fun t ht ↦ by
      by_contra hnot
      exact ht (by simpa using (notMem_tsupport_iff_eventuallyEq.mp hnot).iteratedDeriv_eq k)
    have hg_cd := contDiff_iteratedDeriv_infty hg k
    have hg1_cd := contDiff_iteratedDeriv_infty hg (k + 1)
    have hibp : ∫ t in Ioi (0 : ℝ), f t * iteratedDeriv (k + 1) g t =
        0 - f 0 * iteratedDeriv k g 0 - ∫ t in Ioi (0 : ℝ), deriv f t * iteratedDeriv k g t := by
      refine integral_Ioi_mul_deriv_eq_deriv_mul
        (fun x _ ↦ (hf.differentiable (by simp) x).hasDerivAt)
        (fun x _ ↦ by
          rw [congrFun (iteratedDeriv_succ (n := k) (f := g)) x]
          exact (hg_cd.differentiable (by simp) x).hasDerivAt)
        ((hf.continuous.mul hg1_cd.continuous).integrable_of_hasCompactSupport
          (hg_cs.mono' fun x hx ↦ by
            by_contra hnot
            rw [Function.mem_support, congrFun (iteratedDeriv_succ (n := k) (f := g)) x] at hx
            exact hx (by simpa using
              (notMem_tsupport_iff_eventuallyEq.mp hnot).deriv_eq)).mul_left).integrableOn
        ((hf'.continuous.mul hg_cd.continuous).integrable_of_hasCompactSupport
          hg_cs.mul_left).integrableOn
        ((hf.continuous.mul hg_cd.continuous).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      have h0 : ∀ᶠ t in atTop, iteratedDeriv k g t = 0 := by
        rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact] at hg_cs
        exact hg_cs.filter_mono atTop_le_cocompact
      exact tendsto_const_nhds.congr' (h0.mono fun t ht ↦ by simp [ht])
    have hibp' : ∫ t in Ioi (0 : ℝ), deriv f t * iteratedDeriv k g t =
        -(f 0 * iteratedDeriv k g 0) - ∫ t in Ioi (0 : ℝ), f t * iteratedDeriv (k + 1) g t := by
      linarith
    rw [hibp']
    have hsum_shift :
        (∑ i ∈ Finset.Icc 1 k,
          (-1 : ℝ) ^ i * iteratedDeriv (k - i) (deriv f) 0 * iteratedDeriv (i - 1) g 0) =
        ∑ i ∈ Finset.Icc 1 k,
          (-1 : ℝ) ^ i * iteratedDeriv (k + 1 - i) f 0 * iteratedDeriv (i - 1) g 0 :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hi' := Finset.mem_Icc.mp hi
        rw [← congrFun (iteratedDeriv_succ' (n := k - i) (f := f)) 0,
          show k - i + 1 = k + 1 - i by omega]
    rw [hsum_shift]
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    simp only [Nat.sub_self, iteratedDeriv_zero, Nat.add_sub_cancel, pow_succ]
    ring

private lemma integral_iteratedLaplacian_mul_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (ψ : 𝓓((⊤ : Opens E), ℝ)) (m : ℕ) :
    ∫ x : E, iteratedLaplacian m f x * ψ x =
      ∫ x : E, f x * iteratedLaplacian m (ψ : E → ℝ) x := by
  induction m generalizing ψ with
  | zero => simp
  | succ m ih =>
    have hle : (2 : WithTop ℕ∞) + ((2 * m : ℕ) : WithTop ℕ∞) ≤ ∞ := by
      rw [show (2 : WithTop ℕ∞) + ((2 * m : ℕ) : WithTop ℕ∞) =
          (((2 + 2 * m : ℕ) : ℕ∞) : WithTop ℕ∞) by push_cast; rfl]
      exact WithTop.coe_le_coe.mpr le_top
    have hm : ContDiffOn ℝ 2 (iteratedLaplacian m f) (⊤ : Opens E) :=
      (hf.iteratedLaplacian hle).contDiffOn
    have hgreen := hm.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) ψ
    simp only [smul_eq_mul] at hgreen
    let ψΔ : 𝓓((⊤ : Opens E), ℝ) :=
      ⟨Δ (ψ : E → ℝ), ψ.contDiff.laplacian (by simp), ψ.hasCompactSupport.laplacian,
        subset_univ _⟩
    have hswap1 : ∫ x : E, iteratedLaplacian (m + 1) f x * ψ x =
        ∫ x : E, ψ x * Δ (iteratedLaplacian m f) x :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        dsimp only; rw [iteratedLaplacian_succ, mul_comm])
    have hswap2 : ∫ x : E, Δ (ψ : E → ℝ) x * iteratedLaplacian m f x =
        ∫ x : E, iteratedLaplacian m f x * ψΔ x :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [ψΔ, mul_comm])
    have hswap3 : ∫ x : E, f x * iteratedLaplacian m (ψΔ : E → ℝ) x =
        ∫ x : E, f x * iteratedLaplacian (m + 1) (ψ : E → ℝ) x :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [ψΔ, iteratedLaplacian_succ'])
    rw [hswap1, ← hgreen, hswap2, ih ψΔ, hswap3]

private lemma integrableOn_mul_testFunction_of_locallyIntegrableOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {f : E → ℝ} {s : Set E} (hs : IsClosed s)
    (hf : LocallyIntegrableOn f s μ) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    IntegrableOn (fun x ↦ f x * φ x) s μ := by
  classical
  let K := tsupport φ ∩ s
  have hK : IsCompact K := φ.hasCompactSupport.inter_right hs
  have hKint : IntegrableOn f K μ := hf.integrableOn_compact_subset inter_subset_right hK
  obtain ⟨C, hC⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hKmul : Integrable (K.indicator fun x ↦ f x * φ x) μ :=
    (integrable_indicator_iff hK.measurableSet).mpr
      ((Integrable.bdd_mul (f := fun x ↦ φ x) (g := f) hKint
        φ.continuous.aestronglyMeasurable.restrict
        (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)).congr
        (Filter.Eventually.of_forall fun x ↦ mul_comm _ _))
  refine (integrable_indicator_iff hs.measurableSet).mp
    (hKmul.congr (Filter.Eventually.of_forall fun x ↦ ?_))
  by_cases hxK : x ∈ K
  · simp [hxK, hxK.2]
  · simp only [indicator_of_notMem hxK]
    by_cases hxs : x ∈ s
    · simp [hxs, image_eq_zero_of_notMem_tsupport (fun h ↦ hxK ⟨h, hxs⟩)]
    · simp [hxs]

private lemma integral_prod_Ioi_iteratedDeriv_mul_eq {N : ℕ} (k : ℕ)
    {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N) × ℝ)), ℝ)) :
    ∫ pt in (univ ×ˢ Ioi (0 : ℝ)), iteratedDeriv k (fun s ↦ u (pt.1, s)) pt.2 * φ pt =
      (∑ i ∈ Finset.Icc 1 k, if hlt : k - i < k then
        (-1 : ℝ) ^ i * ∫ x, (fun (i : Fin k) x ↦ iteratedDeriv i (fun s ↦ u (x, s)) 0)
          ⟨k - i, hlt⟩ x * iteratedDeriv (i - 1) (fun s ↦ φ (x, s)) 0 else 0) +
      ∫ pt in (univ ×ˢ Ioi (0 : ℝ)),
        u pt * ((-1 : ℝ) ^ k * iteratedDeriv k (fun s ↦ φ (pt.1, s)) pt.2) := by
  have hdt_u_cd := contDiff_iteratedDeriv_snd hu k
  have hdt_u_int : IntegrableOn (fun pt ↦ iteratedDeriv k (fun s ↦ u (pt.1, s)) pt.2 * φ pt)
      (univ ×ˢ Ioi (0 : ℝ)) volume :=
    ((hdt_u_cd.continuous.mul φ.continuous).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_left).integrableOn
  have hdt_φ_cd := contDiff_iteratedDeriv_snd φ.contDiff k
  have hdt_φ_cs : HasCompactSupport (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦
      iteratedDeriv k (fun s ↦ φ (pt.1, s)) pt.2) :=
    φ.hasCompactSupport.mono' (support_iteratedDeriv_snd_subset_tsupport k)
  have hdt_φ_int : IntegrableOn
      (fun pt ↦ u pt * ((-1 : ℝ) ^ k * iteratedDeriv k (fun s ↦ φ (pt.1, s)) pt.2))
      (univ ×ˢ Ioi (0 : ℝ)) volume :=
    ((hu.continuous.mul (continuous_const.mul hdt_φ_cd.continuous)).integrable_of_hasCompactSupport
      hdt_φ_cs.mul_left.mul_left).integrableOn
  simp_rw [Measure.volume_eq_prod] at hdt_u_int hdt_φ_int ⊢
  rw [setIntegral_prod _ hdt_u_int, setIntegral_univ]
  have hslice : ∀ x : EuclideanSpace ℝ (Fin N),
      ∫ t in Ioi (0 : ℝ), iteratedDeriv k (fun s ↦ u (x, s)) t * φ (x, t) =
      (∑ i ∈ Finset.Icc 1 k, if hlt : k - i < k then
        (-1 : ℝ) ^ i * (iteratedDeriv (k - i) (fun s ↦ u (x, s)) 0 *
          iteratedDeriv (i - 1) (fun s ↦ φ (x, s)) 0) else 0) +
      (-1 : ℝ) ^ k * ∫ t in Ioi (0 : ℝ), u (x, t) * iteratedDeriv k (fun s ↦ φ (x, s)) t := by
    intro x
    have hux : ContDiff ℝ ∞ (fun s ↦ u (x, s)) := hu.comp (contDiff_const.prodMk contDiff_id)
    have hφx : ContDiff ℝ ∞ (fun s ↦ φ (x, s)) :=
      φ.contDiff.comp (contDiff_const.prodMk contDiff_id)
    rw [integral_Ioi_iteratedDeriv_mul_eq hux hφx
      (hasCompactSupport_slice_right φ.hasCompactSupport x) k]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_Icc.mp hi
    split_ifs with hlt
    · ring
    · omega
  simp_rw [hslice]
  have hterm_int : ∀ i ∈ Finset.Icc 1 k, Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      if _hlt : k - i < k then (-1 : ℝ) ^ i * (iteratedDeriv (k - i) (fun s ↦ u (x, s)) 0 *
        iteratedDeriv (i - 1) (fun s ↦ φ (x, s)) 0) else 0) volume := by
    intro i hi
    have hi' := Finset.mem_Icc.mp hi
    split_ifs with hlt
    · have h0_cd : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin N) ↦ (x, (0 : ℝ))) :=
        contDiff_id.prodMk contDiff_const
      have hu_cd := (contDiff_iteratedDeriv_snd hu (k - i)).comp h0_cd
      have hφ_cd := (contDiff_iteratedDeriv_snd φ.contDiff (i - 1)).comp h0_cd
      have hφ_cs : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin N) ↦
          iteratedDeriv (i - 1) (fun s ↦ φ (x, s)) 0) :=
        HasCompactSupport.of_support_subset_isCompact (φ.hasCompactSupport.image continuous_fst)
          fun x hx ↦ ⟨(x, 0), support_iteratedDeriv_snd_subset_tsupport (i - 1) hx, rfl⟩
      exact (continuous_const.mul
        (hu_cd.continuous.mul hφ_cd.continuous)).integrable_of_hasCompactSupport
          hφ_cs.mul_left.mul_left
    · omega
  have hrem_int : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      (-1 : ℝ) ^ k * ∫ t in Ioi (0 : ℝ), u (x, t) * iteratedDeriv k (fun s ↦ φ (x, s)) t)
      volume := by
    have hprod_int : IntegrableOn (fun pt ↦ u pt * iteratedDeriv k (fun s ↦ φ (pt.1, s)) pt.2)
        (univ ×ˢ Ioi (0 : ℝ)) (volume.prod volume) :=
      ((hu.continuous.mul hdt_φ_cd.continuous).integrable_of_hasCompactSupport
        hdt_φ_cs.mul_left).integrableOn
    rw [IntegrableOn, ← Measure.prod_restrict] at hprod_int
    simpa [Measure.restrict_univ] using hprod_int.integral_prod_left.const_mul ((-1 : ℝ) ^ k)
  rw [integral_add (integrable_finsetSum _ hterm_int) hrem_int, integral_finsetSum _ hterm_int]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_Icc.mp hi
    split_ifs with hlt
    · simp only [integral_const_mul]
    · omega
  · have hswap : (-1 : ℝ) ^ k * ∫ x, ∫ t in Ioi (0 : ℝ),
        u (x, t) * iteratedDeriv k (fun s ↦ φ (x, s)) t =
        ∫ x, ∫ t in Ioi (0 : ℝ),
          u (x, t) * ((-1 : ℝ) ^ k * iteratedDeriv k (fun s ↦ φ (x, s)) t) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by dsimp only; ring)
    rw [integral_const_mul, hswap, ← setIntegral_univ (f := fun x ↦ ∫ t in Ioi (0 : ℝ),
      u (x, t) * ((-1 : ℝ) ^ k * iteratedDeriv k (fun s ↦ φ (x, s)) t)),
      ← setIntegral_prod _ hdt_φ_int]

private lemma integral_prod_Ioi_iteratedLaplacian_mul_eq {N : ℕ} (m : ℕ)
    {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N) × ℝ)), ℝ)) :
    ∫ pt in (univ ×ˢ Ioi (0 : ℝ)),
        (-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ u (y, pt.2)) pt.1 * φ pt =
      ∫ pt in (univ ×ˢ Ioi (0 : ℝ)),
        u pt * ((-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ φ (y, pt.2)) pt.1) := by
  have hlap_u_cd := contDiff_iteratedLaplacian_fst hu m
  have hlap_u_int : IntegrableOn
      (fun pt ↦ (-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ u (y, pt.2)) pt.1 * φ pt)
      (univ ×ˢ Ioi (0 : ℝ)) (volume.prod volume) :=
    (((continuous_const.mul hlap_u_cd.continuous).mul φ.continuous).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_left).integrableOn
  have hlap_φ_cd := contDiff_iteratedLaplacian_fst φ.contDiff m
  have hlap_φ_cs : HasCompactSupport (fun pt : EuclideanSpace ℝ (Fin N) × ℝ ↦
      iteratedLaplacian m (fun y ↦ φ (y, pt.2)) pt.1) :=
    φ.hasCompactSupport.mono' (support_iteratedLaplacian_fst_subset_tsupport m)
  have hlap_φ_int : IntegrableOn
      (fun pt ↦ u pt * ((-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ φ (y, pt.2)) pt.1))
      (univ ×ˢ Ioi (0 : ℝ)) (volume.prod volume) :=
    ((hu.continuous.mul (continuous_const.mul hlap_φ_cd.continuous)).integrable_of_hasCompactSupport
      hlap_φ_cs.mul_left.mul_left).integrableOn
  simp_rw [Measure.volume_eq_prod]
  rw [← setIntegral_prod_swap,
    setIntegral_prod (fun pt : ℝ × EuclideanSpace ℝ (Fin N) ↦
      (-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ u (y, pt.swap.2)) pt.swap.1 * φ pt.swap)
      hlap_u_int.swap,
    ← setIntegral_prod_swap (f := fun pt ↦
      u pt * ((-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ φ (y, pt.2)) pt.1)),
    setIntegral_prod (fun pt : ℝ × EuclideanSpace ℝ (Fin N) ↦
      u pt.swap * ((-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ φ (y, pt.swap.2)) pt.swap.1))
      hlap_φ_int.swap]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [Prod.swap_prod_mk, setIntegral_univ]
  let ψt : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ) :=
    ⟨fun y ↦ φ (y, t), φ.contDiff.comp (contDiff_id.prodMk contDiff_const),
      hasCompactSupport_slice_left φ.hasCompactSupport t, subset_univ _⟩
  have hut : ContDiff ℝ ∞ (fun y ↦ u (y, t)) :=
    hu.comp (contDiff_id.prodMk (contDiff_const (c := t)))
  have hgreen := integral_iteratedLaplacian_mul_eq hut ψt m
  have hl : ∫ x, (-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ u (y, t)) x * φ (x, t) =
      (-1 : ℝ) ^ m * ∫ x, iteratedLaplacian m (fun y ↦ u (y, t)) x * ψt x := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp only [ψt, TestFunction.coe_mk]; ring)
  have hr : ∫ x, u (x, t) * ((-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ φ (y, t)) x) =
      (-1 : ℝ) ^ m * ∫ x, (fun y ↦ u (y, t)) x * iteratedLaplacian m (ψt : _ → ℝ) x := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp only [ψt, TestFunction.coe_mk]; ring)
  rw [hl, hr, hgreen]

/-- Any smooth classical solution `u ∈ C^∞(ℝ^N × ℝ)` satisfying
`∂_t^k u + (-Δ)^m u ≥ (K * |u|^p) |u|^q` on `ℝ^N × (0, ∞)`, almost-everywhere finiteness of
`K * |u|^p`, and local integrability of `(K * |u|^p) |u|^q` on `ℝ^N × [0, ∞)` is a weak
evolution solution with initial data `uInit i x = ∂_t^i u(x, 0)`. -/
theorem isWeakEvolutionSol_of_classical {N m k : ℕ} {p q : ℝ} {K : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hN : 1 ≤ N) (hm : 1 ≤ m) (hk : 1 ≤ k) (hp : 0 < p) (hq : 0 < q) (hu : ContDiff ℝ ∞ u)
    (hconv_ae : ∀ᵐ pt ∂((volume.prod volume).restrict (univ ×ˢ Ioi (0 : ℝ))),
      Integrable (fun y ↦ K ‖pt.1 - y‖ * |u (y, pt.2)| ^ p) volume)
    (hconv_loc : LocallyIntegrableOn (fun pt ↦ radialConv K p u pt.1 pt.2 * |u pt| ^ q)
      (univ ×ˢ Ici (0 : ℝ)) (volume.prod volume))
    (hineq : ∀ pt ∈ (univ ×ˢ Ioi (0 : ℝ)),
      radialConv K p u pt.1 pt.2 * |u pt| ^ q ≤
        iteratedDeriv k (fun s ↦ u (pt.1, s)) pt.2 +
          (-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ u (y, pt.2)) pt.1) :
    IsWeakEvolutionSol m k p q K (fun i x ↦ iteratedDeriv i (fun s ↦ u (x, s)) 0) u := by
  refine ⟨⟨hN, hm, hk, hp, hq⟩, ?_, ?_, ?_, hconv_ae, hconv_loc, fun φ hφ ↦ ?_⟩
  · intro i
    exact ((contDiff_iteratedDeriv_snd hu i).comp
      (contDiff_id.prodMk contDiff_const)).continuous.locallyIntegrable
  · exact hu.continuous.locallyIntegrable.locallyIntegrableOn _
  · exact ((continuous_abs.comp hu.continuous).rpow_const fun _ ↦
      Or.inr hp.le).locallyIntegrable.locallyIntegrableOn _
  · have h_lhs_int : IntegrableOn (fun pt ↦ radialConv K p u pt.1 pt.2 * |u pt| ^ q * φ pt)
        (univ ×ˢ Ioi (0 : ℝ)) (volume.prod volume) :=
      (integrableOn_mul_testFunction_of_locallyIntegrableOn (isClosed_univ.prod isClosed_Ici)
        hconv_loc φ).mono_set (prod_mono Subset.rfl Ioi_subset_Ici_self)
    have hdt_u_int : IntegrableOn (fun pt ↦ iteratedDeriv k (fun s ↦ u (pt.1, s)) pt.2 * φ pt)
        (univ ×ˢ Ioi (0 : ℝ)) (volume.prod volume) :=
      (((contDiff_iteratedDeriv_snd hu k).continuous.mul
        φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left).integrableOn
    have hlap_u_int : IntegrableOn
        (fun pt ↦ (-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ u (y, pt.2)) pt.1 * φ pt)
        (univ ×ˢ Ioi (0 : ℝ)) (volume.prod volume) :=
      (((continuous_const.mul (contDiff_iteratedLaplacian_fst hu m).continuous).mul
        φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left).integrableOn
    have h_rhs_int : IntegrableOn
        (fun pt ↦ (iteratedDeriv k (fun s ↦ u (pt.1, s)) pt.2 +
          (-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ u (y, pt.2)) pt.1) * φ pt)
        (univ ×ˢ Ioi (0 : ℝ)) (volume.prod volume) :=
      (hdt_u_int.add hlap_u_int).congr_fun (fun _ _ ↦ by simp only [Pi.add_apply]; ring)
        (MeasurableSet.univ.prod measurableSet_Ioi)
    have hmono := setIntegral_mono_on h_lhs_int h_rhs_int
      (MeasurableSet.univ.prod measurableSet_Ioi)
      fun pt hpt ↦ mul_le_mul_of_nonneg_right (hineq pt hpt) (hφ pt)
    have hsplit_lhs :
        ∫ pt in (univ ×ˢ Ioi (0 : ℝ)),
          (iteratedDeriv k (fun s ↦ u (pt.1, s)) pt.2 +
            (-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ u (y, pt.2)) pt.1) * φ pt =
        (∫ pt in (univ ×ˢ Ioi (0 : ℝ)), iteratedDeriv k (fun s ↦ u (pt.1, s)) pt.2 * φ pt) +
          ∫ pt in (univ ×ˢ Ioi (0 : ℝ)),
            (-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ u (y, pt.2)) pt.1 * φ pt := by
      simp_rw [add_mul]; exact integral_add hdt_u_int hlap_u_int
    have hdt_φ_int : IntegrableOn
        (fun pt ↦ u pt * ((-1 : ℝ) ^ k * iteratedDeriv k (fun s ↦ φ (pt.1, s)) pt.2))
        (univ ×ˢ Ioi (0 : ℝ)) volume :=
      ((hu.continuous.mul (continuous_const.mul
        (contDiff_iteratedDeriv_snd φ.contDiff k).continuous)).integrable_of_hasCompactSupport
          (φ.hasCompactSupport.mono'
            (support_iteratedDeriv_snd_subset_tsupport k)).mul_left.mul_left).integrableOn
    have hlap_φ_int : IntegrableOn
        (fun pt ↦ u pt * ((-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ φ (y, pt.2)) pt.1))
        (univ ×ˢ Ioi (0 : ℝ)) volume :=
      ((hu.continuous.mul (continuous_const.mul
        (contDiff_iteratedLaplacian_fst φ.contDiff m).continuous)).integrable_of_hasCompactSupport
          (φ.hasCompactSupport.mono'
            (support_iteratedLaplacian_fst_subset_tsupport m)).mul_left.mul_left).integrableOn
    have hsplit_rhs :
        (∫ pt in (univ ×ˢ Ioi (0 : ℝ)),
          u pt * ((-1 : ℝ) ^ k * iteratedDeriv k (fun s ↦ φ (pt.1, s)) pt.2)) +
        ∫ pt in (univ ×ˢ Ioi (0 : ℝ)),
          u pt * ((-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ φ (y, pt.2)) pt.1) =
        ∫ pt in (univ ×ˢ Ioi (0 : ℝ)),
          u pt * ((-1 : ℝ) ^ k * iteratedDeriv k (fun s ↦ φ (pt.1, s)) pt.2 +
            (-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ φ (y, pt.2)) pt.1) := by
      rw [← integral_add hdt_φ_int hlap_φ_int]
      exact integral_congr_ae (Filter.Eventually.of_forall fun pt ↦ by dsimp only; ring)
    have htime := integral_prod_Ioi_iteratedDeriv_mul_eq k hu φ
    have hspace := integral_prod_Ioi_iteratedLaplacian_mul_eq m hu φ
    dsimp only at htime ⊢
    simp_rw [Measure.volume_eq_prod] at hmono hsplit_lhs htime hspace hsplit_rhs ⊢
    linarith

private lemma iteratedLaplacian_mul_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (m : ℕ) {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (c : ℝ) (x : E) :
    iteratedLaplacian m (fun y ↦ f y * c) x = c * iteratedLaplacian m f x := by
  have heq : (fun y ↦ f y * c) = c • f := by ext y; simp [smul_eq_mul, mul_comm]
  rw [heq]
  induction m generalizing x with
  | zero => simp [iteratedLaplacian_zero, smul_eq_mul]
  | succ m ih =>
    have hsmul : iteratedLaplacian m (c • f) = fun y ↦ c * iteratedLaplacian m f y :=
      funext ih
    rw [iteratedLaplacian_succ, hsmul, iteratedLaplacian_succ]
    have hle : (2 : WithTop ℕ∞) + ((2 * m : ℕ) : WithTop ℕ∞) ≤ ∞ := by
      rw [show (2 : WithTop ℕ∞) + ((2 * m : ℕ) : WithTop ℕ∞) =
          (((2 + 2 * m : ℕ) : ℕ∞) : WithTop ℕ∞) by push_cast; rfl]
      exact WithTop.coe_le_coe.mpr le_top
    have hcd : ContDiffAt ℝ 2 (iteratedLaplacian m f) x := (hf.iteratedLaplacian hle).contDiffAt
    change Δ (c • iteratedLaplacian m f) x = c * Δ (iteratedLaplacian m f) x
    simpa [smul_eq_mul] using laplacian_smul c hcd

/-- At temporal order `k = 1`, any weak evolution solution `u` that is nonnegative a.e. on
`ℝ^N × (0, ∞)` is also a weak evolution solution with zero initial datum `uInit = 0`, obtained
by testing against `φ(x, t) * Real.smoothTransition (j * t)` and passing `j → ∞` via
dominated convergence. -/
theorem IsWeakEvolutionSol.zero_init_of_ae_nonneg {N m : ℕ} {p q : ℝ} {K : ℝ → ℝ}
    {uInit : Fin 1 → EuclideanSpace ℝ (Fin N) → ℝ} {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (h : IsWeakEvolutionSol m 1 p q K uInit u)
    (hu_nn : 0 ≤ᵐ[volume.restrict (univ ×ˢ Ioi (0 : ℝ))] u) :
    IsWeakEvolutionSol m 1 p q K 0 u := by
  refine ⟨h.1, fun _ ↦ locallyIntegrable_zero, h.locallyIntegrableOn,
    h.locallyIntegrableOn_rpow, h.ae_integrable_radialConv, h.locallyIntegrableOn_nonlin,
    fun φ hφ ↦ ?_⟩
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, zero_lt_one, ↓reduceDIte,
    pow_one, neg_one_mul, Pi.zero_apply, zero_mul, integral_zero, neg_zero, zero_add]
  let χ : ℕ → ℝ → ℝ := fun j t ↦ Real.smoothTransition ((j : ℝ) * t)
  have hχ_cd : ∀ j, ContDiff ℝ ∞ (χ j) := fun j ↦
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hχ_nn : ∀ j t, 0 ≤ χ j t := fun j t ↦ Real.smoothTransition.nonneg _
  have hχ_le : ∀ j t, χ j t ≤ 1 := fun j t ↦ Real.smoothTransition.le_one _
  let ψ : ℕ → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N) × ℝ)), ℝ) := fun j ↦
    { toFun := fun pt ↦ φ pt * χ j pt.2
      contDiff' := φ.contDiff.mul ((hχ_cd j).comp contDiff_snd)
      hasCompactSupport' := φ.hasCompactSupport.mul_right
      tsupport_subset' := subset_univ _ }
  have hψ_nn : ∀ j pt, 0 ≤ ψ j pt := fun j pt ↦ mul_nonneg (hφ pt) (hχ_nn j pt.2)
  let F₀ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ :=
    fun pt ↦ radialConv K p u pt.1 pt.2 * |u pt| ^ q * φ pt
  let G₀ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ :=
    fun pt ↦ u pt * (-iteratedDeriv 1 (fun s ↦ φ (pt.1, s)) pt.2 +
      (-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ φ (y, pt.2)) pt.1)
  let φop : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N) × ℝ)), ℝ) :=
    { toFun := fun pt ↦ -iteratedDeriv 1 (fun s ↦ φ (pt.1, s)) pt.2 +
        (-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ φ (y, pt.2)) pt.1
      contDiff' := (contDiff_iteratedDeriv_snd φ.contDiff 1).neg.add
        (contDiff_const.mul (contDiff_iteratedLaplacian_fst φ.contDiff m))
      hasCompactSupport' :=
        ((φ.hasCompactSupport.mono' (support_iteratedDeriv_snd_subset_tsupport 1)).neg).add
          ((φ.hasCompactSupport.mono' (support_iteratedLaplacian_fst_subset_tsupport m)).mul_left)
      tsupport_subset' := subset_univ _ }
  have hF₀_int : IntegrableOn F₀ (univ ×ˢ Ioi (0 : ℝ)) volume := by
    rw [Measure.volume_eq_prod]
    exact (integrableOn_mul_testFunction_of_locallyIntegrableOn (isClosed_univ.prod isClosed_Ici)
      h.locallyIntegrableOn_nonlin φ).mono_set (prod_mono Subset.rfl Ioi_subset_Ici_self)
  have hG₀_int : IntegrableOn G₀ (univ ×ˢ Ioi (0 : ℝ)) volume := by
    rw [Measure.volume_eq_prod]
    exact (integrableOn_mul_testFunction_of_locallyIntegrableOn (isClosed_univ.prod isClosed_Ici)
      h.locallyIntegrableOn φop).mono_set (prod_mono Subset.rfl Ioi_subset_Ici_self)
  have hineq_j : ∀ j : ℕ,
      ∫ pt in (univ ×ˢ Ioi (0 : ℝ)), χ j pt.2 * F₀ pt ≤
        ∫ pt in (univ ×ˢ Ioi (0 : ℝ)), χ j pt.2 * G₀ pt := fun j ↦ by
    have hineq := h.integral_ineq (ψ j) (hψ_nn j)
    have hinit_zero :
        (∑ i ∈ Finset.Icc 1 1, if hlt : 1 - i < 1 then
          (-1 : ℝ) ^ i * ∫ x, uInit ⟨1 - i, hlt⟩ x *
            iteratedDeriv (i - 1) (fun s ↦ (ψ j) (x, s)) 0
        else 0) = 0 := by
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, zero_lt_one, ↓reduceDIte,
        iteratedDeriv_zero]
      have hψ0 : ∀ x, (ψ j) (x, 0) = 0 := fun x ↦ by
        simp [ψ, χ, Real.smoothTransition.zero_of_nonpos le_rfl]
      simp [hψ0]
    rw [hinit_zero, zero_add] at hineq
    let ψop : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N) × ℝ)), ℝ) :=
      { toFun := fun pt ↦ (-1 : ℝ) ^ 1 * iteratedDeriv 1 (fun s ↦ (ψ j) (pt.1, s)) pt.2 +
          (-1 : ℝ) ^ m * iteratedLaplacian m (fun y ↦ (ψ j) (y, pt.2)) pt.1
        contDiff' := (contDiff_const.mul (contDiff_iteratedDeriv_snd (ψ j).contDiff 1)).add
          (contDiff_const.mul (contDiff_iteratedLaplacian_fst (ψ j).contDiff m))
        hasCompactSupport' :=
          (((ψ j).hasCompactSupport.mono'
            (support_iteratedDeriv_snd_subset_tsupport 1)).mul_left).add
            (((ψ j).hasCompactSupport.mono'
              (support_iteratedLaplacian_fst_subset_tsupport m)).mul_left)
        tsupport_subset' := subset_univ _ }
    have hGj_int : IntegrableOn (fun pt ↦ u pt * ψop pt)
        (univ ×ˢ Ioi (0 : ℝ)) volume := by
      rw [Measure.volume_eq_prod]
      exact (integrableOn_mul_testFunction_of_locallyIntegrableOn (isClosed_univ.prod isClosed_Ici)
        h.locallyIntegrableOn ψop).mono_set (prod_mono Subset.rfl Ioi_subset_Ici_self)
    have hχG₀_int : IntegrableOn (fun pt ↦ χ j pt.2 * G₀ pt)
        (univ ×ˢ Ioi (0 : ℝ)) volume := by
      refine Integrable.mono hG₀_int
        ((((hχ_cd j).continuous.comp continuous_snd).aestronglyMeasurable).mul
          hG₀_int.aestronglyMeasurable) ?_
      filter_upwards with pt
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [hχ_nn j pt.2], hχ_le j pt.2⟩)
    have hrhs_mono : ∫ pt in (univ ×ˢ Ioi (0 : ℝ)), u pt * ψop pt ≤
        ∫ pt in (univ ×ˢ Ioi (0 : ℝ)), χ j pt.2 * G₀ pt := by
      refine integral_mono_ae hGj_int hχG₀_int ?_
      filter_upwards [hu_nn] with pt hpt_nn
      have hφ_slice : ContDiff ℝ ∞ (fun s ↦ φ (pt.1, s)) :=
        φ.contDiff.comp (contDiff_const.prodMk contDiff_id)
      have hφ_xslice : ContDiff ℝ ∞ (fun y ↦ φ (y, pt.2)) :=
        φ.contDiff.comp (contDiff_id.prodMk contDiff_const)
      have hd_φ : HasDerivAt (fun s ↦ φ (pt.1, s))
          (deriv (fun s ↦ φ (pt.1, s)) pt.2) pt.2 :=
        (hφ_slice.differentiable (by simp) pt.2).hasDerivAt
      have hd_χ : HasDerivAt (χ j) ((j : ℝ) * deriv Real.smoothTransition ((j : ℝ) * pt.2))
          pt.2 := by
        have hst : HasDerivAt Real.smoothTransition
            (deriv Real.smoothTransition ((j : ℝ) * pt.2)) ((j : ℝ) * pt.2) :=
          ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
        have hmul : HasDerivAt (fun s : ℝ ↦ (j : ℝ) * s) (j : ℝ) pt.2 := by
          simpa using (hasDerivAt_id' pt.2).const_mul (j : ℝ)
        simpa [χ, Function.comp_def, mul_comm] using hst.comp pt.2 hmul
      have hdt_eq : iteratedDeriv 1 (fun s ↦ (ψ j) (pt.1, s)) pt.2 =
          deriv (fun s ↦ φ (pt.1, s)) pt.2 * χ j pt.2 +
            φ pt * ((j : ℝ) * deriv Real.smoothTransition ((j : ℝ) * pt.2)) := by
        rw [iteratedDeriv_one]
        exact (hd_φ.mul hd_χ).deriv
      have hlap_eq : iteratedLaplacian m (fun y ↦ (ψ j) (y, pt.2)) pt.1 =
          χ j pt.2 * iteratedLaplacian m (fun y ↦ φ (y, pt.2)) pt.1 := by
        simpa [ψ] using iteratedLaplacian_mul_const m hφ_xslice (χ j pt.2) pt.1
      have hderiv_nn : 0 ≤ (j : ℝ) * deriv Real.smoothTransition ((j : ℝ) * pt.2) :=
        mul_nonneg (Nat.cast_nonneg j) (Real.smoothTransition.monotone.deriv_nonneg)
      have hdrop : 0 ≤ u pt * (φ pt * ((j : ℝ) * deriv Real.smoothTransition ((j : ℝ) * pt.2))) :=
        mul_nonneg hpt_nn (mul_nonneg (hφ pt) hderiv_nn)
      have h_id : u pt * ψop pt = χ j pt.2 * G₀ pt -
          u pt * (φ pt * ((j : ℝ) * deriv Real.smoothTransition ((j : ℝ) * pt.2))) := by
        simp only [ψop, TestFunction.coe_mk, G₀]
        rw [hdt_eq, hlap_eq, iteratedDeriv_one]
        ring
      linarith
    have hlhs_eq : ∫ pt in (univ ×ˢ Ioi (0 : ℝ)), radialConv K p u pt.1 pt.2 * |u pt| ^ q *
          (ψ j) pt =
        ∫ pt in (univ ×ˢ Ioi (0 : ℝ)), χ j pt.2 * F₀ pt :=
      setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Ioi) fun pt _ ↦ by
        simp only [ψ, TestFunction.coe_mk, F₀]; ring
    rw [hlhs_eq] at hineq
    exact hineq.trans hrhs_mono
  have htend_lhs : Tendsto (fun j : ℕ ↦ ∫ pt in (univ ×ˢ Ioi (0 : ℝ)), χ j pt.2 * F₀ pt)
      atTop (𝓝 (∫ pt in (univ ×ˢ Ioi (0 : ℝ)), F₀ pt)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun pt ↦ ‖F₀ pt‖) ?_ ?_
      hF₀_int.norm ?_
    · exact Eventually.of_forall fun j ↦
        ((hχ_cd j).continuous.comp continuous_snd).aestronglyMeasurable.mul
          hF₀_int.aestronglyMeasurable
    · refine Eventually.of_forall fun j ↦ Eventually.of_forall fun pt ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [hχ_nn j pt.2], hχ_le j pt.2⟩)
    · rw [ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioi)]
      refine Eventually.of_forall fun pt hpt ↦ ?_
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt pt.2⁻¹
      have h_ev : ∀ᶠ j in atTop, χ j pt.2 * F₀ pt = F₀ pt :=
        eventually_atTop.mpr ⟨N₀, fun j hj ↦ by
          have hjt : 1 ≤ (j : ℝ) * pt.2 := by
            have hjr : pt.2⁻¹ ≤ (j : ℝ) := hN₀.le.trans (Nat.cast_le.mpr hj)
            calc (1 : ℝ) = pt.2⁻¹ * pt.2 := (inv_mul_cancel₀ hpt.2.ne').symm
              _ ≤ (j : ℝ) * pt.2 := mul_le_mul_of_nonneg_right hjr hpt.2.le
          simp [χ, Real.smoothTransition.one_of_one_le hjt]⟩
      exact tendsto_const_nhds.congr' (h_ev.mono fun _ h ↦ h.symm)
  have htend_rhs : Tendsto (fun j : ℕ ↦ ∫ pt in (univ ×ˢ Ioi (0 : ℝ)), χ j pt.2 * G₀ pt)
      atTop (𝓝 (∫ pt in (univ ×ˢ Ioi (0 : ℝ)), G₀ pt)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun pt ↦ ‖G₀ pt‖) ?_ ?_
      hG₀_int.norm ?_
    · exact Eventually.of_forall fun j ↦
        ((hχ_cd j).continuous.comp continuous_snd).aestronglyMeasurable.mul
          hG₀_int.aestronglyMeasurable
    · refine Eventually.of_forall fun j ↦ Eventually.of_forall fun pt ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [hχ_nn j pt.2], hχ_le j pt.2⟩)
    · rw [ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioi)]
      refine Eventually.of_forall fun pt hpt ↦ ?_
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt pt.2⁻¹
      have h_ev : ∀ᶠ j in atTop, χ j pt.2 * G₀ pt = G₀ pt :=
        eventually_atTop.mpr ⟨N₀, fun j hj ↦ by
          have hjt : 1 ≤ (j : ℝ) * pt.2 := by
            have hjr : pt.2⁻¹ ≤ (j : ℝ) := hN₀.le.trans (Nat.cast_le.mpr hj)
            calc (1 : ℝ) = pt.2⁻¹ * pt.2 := (inv_mul_cancel₀ hpt.2.ne').symm
              _ ≤ (j : ℝ) * pt.2 := mul_le_mul_of_nonneg_right hjr hpt.2.le
          simp [χ, Real.smoothTransition.one_of_one_le hjt]⟩
      exact tendsto_const_nhds.congr' (h_ev.mono fun _ h ↦ h.symm)
  exact le_of_tendsto_of_tendsto' htend_lhs htend_rhs hineq_j

/-! #### Non-Vacuity and Negative Non-Solution Witnesses -/

private lemma deriv_inv_sq_eq {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (fun s : ℝ ↦ s⁻¹)) r = 2 * r⁻¹ ^ 3 := by
  have h1 : deriv (fun s : ℝ ↦ s⁻¹) =ᶠ[𝓝 r] fun s ↦ -(s ^ 2)⁻¹ :=
    Filter.Eventually.of_forall fun s ↦ congrFun deriv_inv' s
  rw [h1.deriv_eq]
  have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  convert ((hd.inv (pow_ne_zero 2 hr)).neg).deriv using 1
  field_simp

private lemma laplacian_inv_one_add_norm_sq_le (x : EuclideanSpace ℝ (Fin 1)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 1) ↦ ((1 : ℝ) + ‖y‖ ^ 2)⁻¹) x ≤
      8 * ((1 : ℝ) + ‖x‖ ^ 2)⁻¹ := by
  let q : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ 1 + ‖y‖ ^ 2
  have hq : ContDiff ℝ 2 q := contDiff_const.add (contDiff_norm_sq ℝ)
  have hqx_pos : 0 < q x := by dsimp [q]; positivity
  have hcomp := (contDiffAt_inv ℝ hqx_pos.ne').laplacian_comp (hq.contDiffAt (x := x))
  have hΔq : Δ q x = 2 := by
    have h1 : ContDiffAt ℝ 2 (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) x := contDiffAt_const
    have h2 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2) x :=
      (contDiff_norm_sq ℝ).contDiffAt
    have hadd : q = (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) + fun y ↦ ‖y‖ ^ 2 := rfl
    rw [hadd, h1.laplacian_add h2]
    simp [laplacian_const, TauCeti.laplacian_norm_sq]
  have hgradq : ‖∇ q x‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
    have hfd : HasFDerivAt q (0 + (2 : ℝ) • innerSL ℝ x) x := by
      have h0 := (hasFDerivAt_const (1 : ℝ) x).add (hasStrictFDerivAt_norm_sq x).hasFDerivAt
      rwa [show (2 : ℕ) • innerSL ℝ x = (2 : ℝ) • innerSL ℝ x from by
        ext v; simp [nsmul_eq_mul]] at h0
    have hf : fderiv ℝ q x = (2 : ℝ) • innerSL ℝ x := by simpa using hfd.fderiv
    have hg : ∇ q x = (2 : ℝ) • x := by
      refine ext_inner_right ℝ fun v ↦ ?_
      rw [inner_gradient_left, hf, smul_apply, innerSL_apply_apply,
        real_inner_smul_left, real_inner_comm, smul_eq_mul]
    rw [hg, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
    ring
  have hd1 : deriv (fun r : ℝ ↦ r⁻¹) (q x) = -(q x)⁻¹ ^ 2 := by simp [deriv_inv', inv_pow]
  have hd2 : deriv (deriv (fun r : ℝ ↦ r⁻¹)) (q x) = 2 * (q x)⁻¹ ^ 3 :=
    deriv_inv_sq_eq hqx_pos.ne'
  rw [show ((fun r : ℝ ↦ r⁻¹) ∘ q) = fun y ↦ ((1 : ℝ) + ‖y‖ ^ 2)⁻¹ from rfl] at hcomp
  rw [hcomp, hΔq, hgradq, hd1, hd2]
  have hx_le : ‖x‖ ^ 2 ≤ q x := by dsimp [q]; linarith
  have hinv_le : (q x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by dsimp [q]; linarith [sq_nonneg ‖x‖])
  have hinv_nn : 0 ≤ (q x)⁻¹ := inv_nonneg.mpr hqx_pos.le
  calc 2 * (q x)⁻¹ ^ 3 * (4 * ‖x‖ ^ 2) + -(q x)⁻¹ ^ 2 * 2
      ≤ 2 * (q x)⁻¹ ^ 3 * (4 * q x) + 0 := by gcongr; nlinarith
    _ = 8 * (q x)⁻¹ * (q x)⁻¹ := by have hne := hqx_pos.ne'; field_simp; ring
    _ ≤ 8 * (q x)⁻¹ * 1 := by gcongr
    _ = 8 * ((1 : ℝ) + ‖x‖ ^ 2)⁻¹ := by ring

/-- Positive non-vacuity witness: `u(x, t) = exp(-M t) (1 + ‖x‖^2)⁻¹` (with `M = C₀ + 4`) is a
strictly positive `C^∞` weak solution of `∂_t^2 u - Δ u ≥ (1 * |u|) |u|` on `ℝ × (0, ∞)`. -/
theorem exists_isWeakEvolutionSol_pos :
    ∃ (uInit : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ) (u : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ),
      IsWeakEvolutionSol 1 2 1 1 (fun _ ↦ 1) uInit u ∧ (∀ pt, 0 < u pt) ∧ u ≠ 0 := by
  have hint_base : Integrable (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 + ‖y‖ ^ 2)⁻¹) volume := by
    have h := integrable_rpow_neg_one_add_norm_sq
      (E := EuclideanSpace ℝ (Fin 1)) (μ := volume) (r := (2 : ℝ)) (by simp)
    refine h.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
  let C₀ : ℝ := ∫ y : EuclideanSpace ℝ (Fin 1), (1 + ‖y‖ ^ 2)⁻¹
  have hC₀ : 0 ≤ C₀ := integral_nonneg fun y ↦ by positivity
  let M : ℝ := C₀ + 4
  have hM_sq : C₀ + 8 ≤ M ^ 2 := by dsimp [M]; nlinarith
  let u : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ :=
    fun pt ↦ Real.exp (-M * pt.2) * (1 + ‖pt.1‖ ^ 2)⁻¹
  have hu_pos : ∀ pt, 0 < u pt := fun pt ↦ mul_pos (Real.exp_pos _) (by positivity)
  have hu_cd : ContDiff ℝ ∞ u :=
    ((contDiff_const.mul contDiff_snd).exp).mul
      ((contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_fst)).inv
        fun pt : EuclideanSpace ℝ (Fin 1) × ℝ ↦ ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖pt.1‖ ^ 2))
  have hconv_ae : ∀ᵐ pt : EuclideanSpace ℝ (Fin 1) × ℝ
      ∂((volume.prod volume).restrict (univ ×ˢ Ioi (0 : ℝ))),
      Integrable (fun y ↦ (1 : ℝ) * |u (y, pt.2)| ^ (1 : ℝ)) volume :=
    Filter.Eventually.of_forall fun pt ↦ by
      have heq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ) * |u (y, pt.2)| ^ (1 : ℝ)) =
          fun y ↦ Real.exp (-M * pt.2) * (1 + ‖y‖ ^ 2)⁻¹ := by
        ext y; rw [one_mul, Real.rpow_one, abs_of_pos (hu_pos (y, pt.2))]
      rw [heq]; exact hint_base.const_mul _
  have hconv_val : ∀ x t, radialConv (fun _ ↦ 1) 1 u x t = Real.exp (-M * t) * C₀ := by
    intro x t; rw [radialConv_def]
    have heq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ) * |u (y, t)| ^ (1 : ℝ)) =
        fun y ↦ Real.exp (-M * t) * (1 + ‖y‖ ^ 2)⁻¹ := by
      ext y; rw [one_mul, Real.rpow_one, abs_of_pos (hu_pos (y, t))]
    rw [heq, integral_const_mul]
  have hconv_loc : LocallyIntegrableOn
      (fun pt ↦ radialConv (fun _ ↦ 1) 1 u pt.1 pt.2 * |u pt| ^ (1 : ℝ))
      (univ ×ˢ Ici (0 : ℝ)) (volume.prod volume) := by
    rw [show (fun pt ↦ radialConv (fun _ ↦ 1) 1 u pt.1 pt.2 * |u pt| ^ (1 : ℝ)) =
        fun pt ↦ (Real.exp (-M * pt.2) * C₀) * u pt from
      funext fun pt ↦ by rw [hconv_val, Real.rpow_one, abs_of_pos (hu_pos pt)]]
    exact (((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul
      continuous_const).mul hu_cd.continuous).locallyIntegrable.locallyIntegrableOn _
  have hineq : ∀ pt ∈ (univ ×ˢ Ioi (0 : ℝ)),
      radialConv (fun _ ↦ 1) 1 u pt.1 pt.2 * |u pt| ^ (1 : ℝ) ≤
        iteratedDeriv 2 (fun s ↦ u (pt.1, s)) pt.2 +
          (-1 : ℝ) ^ 1 * iteratedLaplacian 1 (fun y ↦ u (y, pt.2)) pt.1 := by
    rintro ⟨x, t⟩ ⟨_, ht⟩
    have hdt1 : ∀ s, deriv (fun r ↦ Real.exp (-M * r) * (1 + ‖x‖ ^ 2)⁻¹) s =
        (-M) * Real.exp (-M * s) * (1 + ‖x‖ ^ 2)⁻¹ := fun s ↦ by
      rw [(((hasDerivAt_id' s).const_mul (-M)).exp.mul_const (1 + ‖x‖ ^ 2)⁻¹).deriv]; ring
    have hdt2 : iteratedDeriv 2 (fun s ↦ u (x, s)) t =
        M ^ 2 * Real.exp (-M * t) * (1 + ‖x‖ ^ 2)⁻¹ := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (fun s ↦ u (x, s)) =
        fun s ↦ (-M) * Real.exp (-M * s) * (1 + ‖x‖ ^ 2)⁻¹ from funext hdt1]
      rw [((((hasDerivAt_id' t).const_mul (-M)).exp.const_mul (-M)).mul_const
        (1 + ‖x‖ ^ 2)⁻¹).deriv]
      ring
    have hlap : (-1 : ℝ) ^ 1 * iteratedLaplacian 1 (fun y ↦ u (y, t)) x ≥
        -8 * Real.exp (-M * t) * (1 + ‖x‖ ^ 2)⁻¹ := by
      rw [iteratedLaplacian_one, pow_one, neg_one_mul]
      have hcdy : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 + ‖y‖ ^ 2)⁻¹) x :=
        ((contDiff_const.add (contDiff_norm_sq ℝ)).inv fun _ ↦ by positivity).contDiffAt
      rw [show (fun y : EuclideanSpace ℝ (Fin 1) ↦ u (y, t)) =
        Real.exp (-M * t) • fun y ↦ (1 + ‖y‖ ^ 2)⁻¹ from rfl,
        laplacian_smul (Real.exp (-M * t)) hcdy, smul_eq_mul]
      have hle := mul_le_mul_of_nonneg_left (laplacian_inv_one_add_norm_sq_le x)
        (Real.exp_pos (-M * t)).le
      rw [← mul_assoc, mul_comm (Real.exp (-M * t)) 8, mul_assoc] at hle
      linarith
    have hexp_le : Real.exp (-M * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by dsimp [M]; linarith) ht.le)
    rw [hconv_val, Real.rpow_one, abs_of_pos (hu_pos (x, t)), hdt2]
    have h1 : Real.exp (-M * t) * C₀ * u (x, t) ≤
        C₀ * (Real.exp (-M * t) * (1 + ‖x‖ ^ 2)⁻¹) := by
      dsimp [u]
      calc Real.exp (-M * t) * C₀ * (Real.exp (-M * t) * (1 + ‖x‖ ^ 2)⁻¹)
          = Real.exp (-M * t) * (C₀ * (Real.exp (-M * t) * (1 + ‖x‖ ^ 2)⁻¹)) := by ring
        _ ≤ 1 * (C₀ * (Real.exp (-M * t) * (1 + ‖x‖ ^ 2)⁻¹)) :=
            mul_le_mul_of_nonneg_right hexp_le (by positivity)
        _ = _ := one_mul _
    have h2 : C₀ * (Real.exp (-M * t) * (1 + ‖x‖ ^ 2)⁻¹) ≤
        (M ^ 2 - 8) * (Real.exp (-M * t) * (1 + ‖x‖ ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  exact ⟨_, u, isWeakEvolutionSol_of_classical le_rfl le_rfl (by norm_num) zero_lt_one zero_lt_one
    hu_cd hconv_ae hconv_loc hineq, hu_pos, fun h ↦ absurd (congrFun h (0, 0)) (hu_pos (0, 0)).ne'⟩

/-- Negative witness: the constant function `u ≡ 1` fails `IsWeakEvolutionSol` for `K ≡ 1`
because the spatial convolution integral `∫ y, 1` diverges on `ℝ^1`. -/
theorem not_isWeakEvolutionSol_const_one :
    ¬ IsWeakEvolutionSol (N := 1) 1 1 1 1 (fun _ ↦ 1) 0 (fun _ ↦ 1) := by
  intro h
  have hae := h.ae_integrable_radialConv
  have hne : (((volume : Measure (EuclideanSpace ℝ (Fin 1))).prod volume).restrict
      (univ ×ˢ Ioi (0 : ℝ))) ≠ 0 := by
    rw [ne_eq, Measure.restrict_eq_zero, ← Measure.volume_eq_prod (EuclideanSpace ℝ (Fin 1)) ℝ]
    exact (isOpen_univ.prod isOpen_Ioi).measure_ne_zero
      (volume : Measure (EuclideanSpace ℝ (Fin 1) × ℝ)) ⟨(0, 1), mem_univ _, zero_lt_one⟩
  have : NeZero ((volume.prod volume).restrict (univ ×ˢ Ioi (0 : ℝ))) := ⟨hne⟩
  obtain ⟨_, hpt⟩ := hae.exists
  have hfin : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
    (integrable_const_iff_isFiniteMeasure (c := (1 : ℝ)) one_ne_zero).mp (by simpa using hpt)
  exact absurd (measure_univ_of_isAddLeftInvariant (volume : Measure (EuclideanSpace ℝ (Fin 1))))
    hfin.measure_univ_lt_top.ne

/-- Negative witness with all regularity and integrability hypotheses satisfied: a smooth,
compactly supported, nonnegative, nonzero function `u` supported in `ℝ × (0, ∞)` with `uInit = 0`
cannot be a weak solution of `∂_t u - Δ u ≥ (1 * |u|) |u|`. -/
theorem exists_not_isWeakEvolutionSol_smooth_compactSupport :
    ∃ u : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ,
      ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ (∀ pt, 0 ≤ u pt) ∧ (∀ x, u (x, 0) = 0) ∧
        ¬ IsWeakEvolutionSol (N := 1) 1 1 1 1 (fun _ ↦ 1) 0 u := by
  let U : Set (EuclideanSpace ℝ (Fin 1) × ℝ) := univ ×ˢ Ioi (0 : ℝ)
  have hU : IsOpen U := isOpen_univ.prod isOpen_Ioi
  let pt₀ : EuclideanSpace ℝ (Fin 1) × ℝ := (0, 1)
  have hpt₀ : pt₀ ∈ U := ⟨mem_univ _, zero_lt_one⟩
  obtain ⟨u, husupp, huc, hud, hurange, hu1⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hU.mem_nhds hpt₀)
  have hud' : ContDiff ℝ ∞ u := hud.of_le (by simp)
  have hu_nn : ∀ pt, 0 ≤ u pt := fun pt ↦ (hurange (mem_range_self pt)).1
  have hu_t0 : ∀ x, u (x, 0) = 0 := fun x ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ absurd (husupp h).2 (lt_irrefl 0)
  refine ⟨u, hud', huc, hu_nn, hu_t0, fun hsol ↦ ?_⟩
  obtain ⟨ψ, hψ_cd, hψ_range, hψ_one, hψ_cs, _⟩ := huc.exists_contDiff_cutoff hU husupp
  let φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 1) × ℝ)), ℝ) := ⟨ψ, hψ_cd, hψ_cs, subset_univ _⟩
  have hφ_nn : ∀ pt, 0 ≤ φ pt := fun pt ↦ (hψ_range (mem_range_self pt)).1
  have hineq := hsol.integral_ineq φ hφ_nn
  have hinit_zero :
      (∑ i ∈ Finset.Icc 1 1, if hlt : 1 - i < 1 then
        (-1 : ℝ) ^ i * ∫ x, (0 : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ) ⟨1 - i, hlt⟩ x *
          iteratedDeriv (i - 1) (fun s ↦ φ (x, s)) 0 else 0) = 0 := by simp
  have hrhs_zero : ∫ pt in U,
      u pt * ((-1 : ℝ) ^ 1 * iteratedDeriv 1 (fun s ↦ φ (pt.1, s)) pt.2 +
        (-1 : ℝ) ^ 1 * iteratedLaplacian 1 (fun y ↦ φ (y, pt.2)) pt.1) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun pt _ ↦ ?_
    by_cases hpt : pt ∈ tsupport u
    · have hnhds : (φ : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ) =ᶠ[𝓝 pt] fun _ ↦ 1 :=
        eventually_of_mem (mem_interior_iff_mem_nhds.mp (hψ_one hpt)) fun _ hy ↦ hy
      have hst : (fun s ↦ φ (pt.1, s)) =ᶠ[𝓝 pt.2] fun _ ↦ 1 :=
        (continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually hnhds
      have hsx : (fun y ↦ φ (y, pt.2)) =ᶠ[𝓝 pt.1] fun _ ↦ 1 :=
        (continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually hnhds
      simp [iteratedDeriv_one, hst.deriv_eq, iteratedLaplacian_one,
        (laplacian_congr_nhds hsx).self_of_nhds, laplacian_const]
    · simp [image_eq_zero_of_notMem_tsupport hpt]
  have hconv_eq : ∀ pt : EuclideanSpace ℝ (Fin 1) × ℝ,
      radialConv (fun _ ↦ 1) 1 u pt.1 pt.2 = ∫ y, u (y, pt.2) := fun pt ↦ by
    rw [radialConv_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
      dsimp only; rw [one_mul, Real.rpow_one, abs_of_nonneg (hu_nn _)])
  have hconv_cont : Continuous (fun pt : EuclideanSpace ℝ (Fin 1) × ℝ ↦
      radialConv (fun _ ↦ 1) 1 u pt.1 pt.2) := by
    simp_rw [hconv_eq]
    let V := Prod.fst '' tsupport u
    have hV : IsCompact V := huc.image continuous_fst
    have h_eq : ∀ t : ℝ, (∫ y : EuclideanSpace ℝ (Fin 1), u (y, t)) = ∫ y in V, u (y, t) :=
      fun t ↦ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := V) fun y hy ↦
        image_eq_zero_of_notMem_tsupport fun h ↦ hy ⟨(y, t), h, rfl⟩).symm
    simp_rw [h_eq]
    exact (continuous_parametric_integral_of_continuous (f := fun t y ↦ u (y, t))
      (hud'.continuous.comp continuous_swap) hV).comp continuous_snd
  have hlhs_cont : Continuous
      (fun pt ↦ radialConv (fun _ ↦ 1) 1 u pt.1 pt.2 * |u pt| ^ (1 : ℝ) * φ pt) :=
    (hconv_cont.mul ((continuous_abs.comp hud'.continuous).rpow_const fun _ ↦
      Or.inr zero_le_one)).mul φ.continuous
  have hlhs_int : IntegrableOn
      (fun pt ↦ radialConv (fun _ ↦ 1) 1 u pt.1 pt.2 * |u pt| ^ (1 : ℝ) * φ pt) U
      (volume.prod volume) :=
    (hlhs_cont.integrable_of_hasCompactSupport hψ_cs.mul_left).integrableOn
  have hconv_pt₀ : 0 < radialConv (fun _ ↦ 1) 1 u pt₀.1 pt₀.2 := by
    rw [hconv_eq]
    refine integral_pos_of_integrable_nonneg_ne_zero (x := pt₀.1)
      (hud'.continuous.comp (continuous_id.prodMk continuous_const))
      ((hud'.continuous.comp
        (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
          (hasCompactSupport_slice_left huc pt₀.2))
      (fun y ↦ hu_nn (y, pt₀.2)) (by rw [hu1]; exact one_ne_zero)
  have hlhs_pos : 0 < ∫ pt in U,
      radialConv (fun _ ↦ 1) 1 u pt.1 pt.2 * |u pt| ^ (1 : ℝ) * φ pt := by
    have hnn_on : ∀ pt ∈ U, 0 ≤ radialConv (fun _ ↦ 1) 1 u pt.1 pt.2 * |u pt| ^ (1 : ℝ) * φ pt :=
      fun pt _ ↦ mul_nonneg (mul_nonneg (radialConv_nonneg le_rfl (fun _ _ ↦ zero_le_one) 1 u _ _)
        (Real.rpow_nonneg (abs_nonneg _) 1)) (hφ_nn pt)
    have hφ_pt₀ : φ pt₀ = 1 := interior_subset (hψ_one (subset_tsupport u (by simp [hu1])))
    have hval_pos : radialConv (fun _ ↦ 1) 1 u pt₀.1 pt₀.2 * |u pt₀| ^ (1 : ℝ) * φ pt₀ ≠ 0 := by
      rw [Real.rpow_one, abs_of_nonneg (hu_nn pt₀), hu1, hφ_pt₀, mul_one, mul_one]
      exact hconv_pt₀.ne'
    rw [Measure.volume_eq_prod,
      setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem hU.measurableSet hnn_on)
        hlhs_int]
    exact ((hlhs_cont.isOpen_support).inter hU).measure_pos (volume.prod volume)
      ⟨pt₀, hval_pos, hpt₀⟩
  rw [hinit_zero, zero_add, hrhs_zero] at hineq
  exact absurd (hlhs_pos.trans_le hineq) (lt_irrefl 0)

end WeakSol

end Papers.arxiv_2203_10911

end
