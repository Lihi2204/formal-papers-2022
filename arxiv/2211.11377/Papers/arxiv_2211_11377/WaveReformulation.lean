/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning-An Lai, Nico Michele Schiavone,
   "Lifespan estimates for the compressible Euler equations with damping via Orlicz spaces
   techniques", arXiv:2211.11377v1, https://arxiv.org/abs/2211.11377, DOI:
   https://doi.org/10.1007/s00028-023-00918-7. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Papers.arxiv_2211_11377.EulerSystem
public import Papers.arxiv_2211_11377.OrliczProfile

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Damped Wave Equation Reformulation for Density Perturbations (`arXiv:2211.11377v1`)

Energy and weak formulations of the nonlinear damped wave equation satisfied by the density
perturbation $\rho - 1$ for classical $C^1([0, T) \times \mathbb{R}^n)$ solutions of the
damped compressible Euler system, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_11377.eulerDampingCoeff`,
  `Papers.arxiv_2211_11377.eulerDampingCoeff_def`,
  `Papers.arxiv_2211_11377.eulerDampingCoeff_zero`,
  `Papers.arxiv_2211_11377.eulerDampingCoeff_nonneg`,
  `Papers.arxiv_2211_11377.hasDerivAt_eulerDampingCoeff`,
  `Papers.arxiv_2211_11377.deriv_eulerDampingCoeff`: time-dependent damping coefficient
  $d(s) := \mu / (1 + s)^\lambda$ and its time derivative.
- `Papers.arxiv_2211_11377.dampedEuler_momentum_energy_identity`: integrated momentum balance
  against $\nabla\Phi$ (`\eqref{eq:energy2}`).
- `Papers.arxiv_2211_11377.dampedEuler_mass_timeDeriv_identity`: space-time integration by parts
  of the mass equation against $\Phi_s$ (`\eqref{eq:energy1}`).
- `Papers.arxiv_2211_11377.dampedEuler_mass_space_identity`: spatial integration by parts of the
  mass equation at fixed $t \in (0, T)$ (`\eqref{eq:rho-u-nablaphi}`).
- `Papers.arxiv_2211_11377.dampedEuler_mass_damping_identity`: space-time integration by parts
  of the mass equation against $d(s)\Phi$ (`\eqref{eq:damping_part}`).
- `Papers.arxiv_2211_11377.dampedEuler_wave_energy_formulation`,
  `Papers.arxiv_2211_11377.dampedEuler_wave_energy_formulation_laplacian`: energy solution
  formulation of the nonlinear damped wave equation for $\rho - 1$ (`\eqref{eq:wave-energy}`).
- `Papers.arxiv_2211_11377.dampedEuler_wave_weak_formulation`: weak solution formulation of the
  nonlinear damped wave equation on $(0, T) \times \mathbb{R}^n$ (`\eqref{eq:wave-weak}`).

## Source correspondence

Subsection 3.1 ("The damped wave equation") of N.-A. Lai and N. M. Schiavone, *Lifespan estimates
for the compressible Euler equations with damping via Orlicz spaces techniques*
(`arXiv:2211.11377v1`, `20221121_LaiSchiavone.tex`,
lines 1446–1566):
- `d(s) := \mu / (1 + s)^\lambda` (`1477–1480`): `eulerDampingCoeff`,
  `eulerDampingCoeff_nonneg`, `hasDerivAt_eulerDampingCoeff`, `deriv_eulerDampingCoeff`.
- `\label{eq:energy2}` (`1454–1476`): `dampedEuler_momentum_energy_identity`.
- `\label{eq:energy1}` (`1483–1488`): `dampedEuler_mass_timeDeriv_identity`.
- `\label{eq:rho-u-nablaphi}` (`1490–1492`): `dampedEuler_mass_space_identity`.
- `\label{eq:damping_part}` (`1494–1504`): `dampedEuler_mass_damping_identity`.
- `\label{eq:wave-energy}` (`1506–1529`, `1540`, `1884`):
  `dampedEuler_wave_energy_formulation`, `dampedEuler_wave_energy_formulation_laplacian`.
- `\label{eq:wave-weak}` (`1541–1565`): `dampedEuler_wave_weak_formulation`.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open Filter Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff Interval RealInnerProductSpace

namespace Papers.arxiv_2211_11377

/-! ### 1. Time-Dependent Damping Coefficient -/

section DampingCoeff

/-- Time-dependent frictional damping coefficient $d(s) := \mu / (1 + s)^\lambda$. -/
def eulerDampingCoeff (μ lam s : ℝ) : ℝ := μ / (1 + s) ^ lam

theorem eulerDampingCoeff_def (μ lam s : ℝ) :
    eulerDampingCoeff μ lam s = μ / (1 + s) ^ lam := rfl

@[simp, grind =]
theorem eulerDampingCoeff_zero (μ lam : ℝ) : eulerDampingCoeff μ lam 0 = μ := by
  simp [eulerDampingCoeff_def]

/-- Nonnegativity of `eulerDampingCoeff μ lam s` for $\mu \ge 0$ and $s \ge -1$. -/
theorem eulerDampingCoeff_nonneg {μ lam s : ℝ} (hμ : 0 ≤ μ) (hs : -1 ≤ s) :
    0 ≤ eulerDampingCoeff μ lam s :=
  div_nonneg hμ (Real.rpow_nonneg (by linarith) lam)

/-- Time derivative of `eulerDampingCoeff μ lam` for $s > -1$:
`HasDerivAt (eulerDampingCoeff μ lam) (-μ * lam * (1 + s) ^ (-lam - 1)) s`. -/
theorem hasDerivAt_eulerDampingCoeff (μ lam : ℝ) {s : ℝ} (hs : -1 < s) :
    HasDerivAt (eulerDampingCoeff μ lam) (-μ * lam * (1 + s) ^ (-lam - 1)) s := by
  have h1s : 0 < 1 + s := by linarith
  have hlin : HasDerivAt (fun τ : ℝ ↦ 1 + τ) 1 s := (hasDerivAt_id s).const_add 1
  have hrpow : HasDerivAt (fun τ : ℝ ↦ μ * (1 + τ) ^ (-lam))
      (μ * (-lam * (1 + s) ^ (-lam - 1))) s := by
    simpa [mul_one] using
      (((Real.hasDerivAt_rpow_const (p := -lam) (Or.inl h1s.ne')).comp s hlin).const_mul μ)
  refine (hrpow.congr_of_eventuallyEq ?_).congr_deriv (by ring)
  filter_upwards [Ioi_mem_nhds hs] with τ (hτ : -1 < τ)
  rw [eulerDampingCoeff_def, Real.rpow_neg (by linarith : 0 ≤ 1 + τ), div_eq_mul_inv]

/-- Explicit derivative formula
`deriv (eulerDampingCoeff μ lam) s = -μ * lam * (1 + s) ^ (-lam - 1)` for $s > -1$. -/
theorem deriv_eulerDampingCoeff (μ lam : ℝ) {s : ℝ} (hs : -1 < s) :
    deriv (eulerDampingCoeff μ lam) s = -μ * lam * (1 + s) ^ (-lam - 1) :=
  (hasDerivAt_eulerDampingCoeff μ lam hs).deriv

private lemma continuousOn_eulerDampingCoeff_fst {E : Type*} [TopologicalSpace E]
    (μ lam t : ℝ) :
    ContinuousOn (fun p : ℝ × E ↦ eulerDampingCoeff μ lam p.1) (Icc 0 t ×ˢ univ) := by
  have hc : ContinuousOn (eulerDampingCoeff μ lam) (Ici 0) :=
    continuousOn_const.div (ContinuousOn.rpow_const
      (continuous_const.add continuous_id).continuousOn fun s hs ↦
        Or.inl (by linarith [Set.mem_Ici.mp hs]))
      fun s hs ↦ (Real.rpow_pos_of_pos (by linarith [Set.mem_Ici.mp hs]) lam).ne'
  exact hc.comp continuousOn_fst fun p (hp : p ∈ Icc 0 t ×ˢ univ) ↦ hp.1.1

private lemma continuousOn_deriv_eulerDampingCoeff_fst {E : Type*} [TopologicalSpace E]
    (μ lam t : ℝ) :
    ContinuousOn (fun p : ℝ × E ↦ deriv (eulerDampingCoeff μ lam) p.1) (Icc 0 t ×ˢ univ) := by
  have hc : ContinuousOn (fun s : ℝ ↦ -μ * lam * (1 + s) ^ (-lam - 1)) (Ici 0) :=
    continuousOn_const.mul (ContinuousOn.rpow_const
      (continuous_const.add continuous_id).continuousOn fun s hs ↦
        Or.inl (by linarith [Set.mem_Ici.mp hs]))
  exact (hc.comp continuousOn_fst fun p (hp : p ∈ Icc 0 t ×ˢ univ) ↦ hp.1.1).congr
    fun p (hp : p ∈ Icc 0 t ×ˢ univ) ↦
      deriv_eulerDampingCoeff μ lam (by linarith [hp.1.1])

end DampingCoeff

/-! ### 2. Private Calculus, Parametric Integration, and IBP Helpers -/

section PrivateHelpers

private lemma uniqueDiffOn_Ico_prod_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} : UniqueDiffOn ℝ (Ico 0 T ×ˢ (univ : Set E)) :=
  (uniqueDiffOn_Ico 0 T).prod uniqueDiffOn_univ

private lemma contDiffOn_Ico_slice_space {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} {f : ℝ → E → F}
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ico 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ContDiff ℝ 1 (f t) :=
  contDiffOn_univ.mp <| hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    fun x _ ↦ ⟨ht, mem_univ x⟩

private lemma contDiffOn_Ico_hasFDerivAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} {f : ℝ → E → F}
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ico 0 T ×ˢ univ)) :
    (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s ↦ f s x)
      (fderivWithin ℝ (Function.uncurry f) (Ico 0 T ×ˢ univ) (t, x) (1, 0)) t) ∧
    (∀ t ∈ Ico 0 T, ∀ x, HasFDerivAt (f t) ((fderivWithin ℝ (Function.uncurry f)
      (Ico 0 T ×ˢ univ) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x) := by
  have hdiff := hf.differentiableOn one_ne_zero; refine ⟨fun t ht x ↦ ?_, fun t ht x ↦ ?_⟩
  · have hmem : (t, x) ∈ Ioo 0 T ×ˢ (univ : Set E) := ⟨ht, mem_univ x⟩
    have hsub : Ioo 0 T ×ˢ (univ : Set E) ⊆ Ico 0 T ×ˢ (univ : Set E) :=
      prod_mono Ioo_subset_Ico_self Subset.rfl
    have hda := ((hdiff (t, x) (hsub hmem)).mono hsub).differentiableAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds hmem)
    have heq : fderivWithin ℝ (Function.uncurry f) (Ico 0 T ×ˢ univ) (t, x) =
        fderiv ℝ (Function.uncurry f) (t, x) := hda.hasFDerivAt.hasFDerivWithinAt.fderivWithin
      (uniqueDiffOn_Ico_prod_univ (T := T) (t, x) (hsub hmem))
    exact ((hda.hasFDerivAt.comp t (hasFDerivAt_prodMk_left t x)).hasDerivAt).congr_deriv
      (show (fderiv ℝ (Function.uncurry f) (t, x) ∘L ContinuousLinearMap.inl ℝ ℝ E) 1 =
          fderivWithin ℝ (Function.uncurry f) (Ico 0 T ×ˢ univ) (t, x) (1, 0) by
        simp [ContinuousLinearMap.comp_apply, heq])
  · exact ((hdiff (t, x) ⟨ht, mem_univ x⟩).hasFDerivWithinAt.comp x
      (hasFDerivAt_prodMk_right t x).hasFDerivWithinAt fun y _ ↦ ⟨ht, mem_univ y⟩).hasFDerivAt
      univ_mem

private lemma contDiffOn_Ico_continuousOn_fderiv_slice {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} {f : ℝ → E → ℝ}
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ico 0 T ×ˢ univ)) (v : E) :
    ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (f p.1) p.2 v) (Ico 0 T ×ˢ univ) := by
  have hcont : ContinuousOn (fun p : ℝ × E ↦
      fderivWithin ℝ (Function.uncurry f) (Ico 0 T ×ˢ univ) p (0, v)) (Ico 0 T ×ˢ univ) :=
    (hf.continuousOn_fderivWithin uniqueDiffOn_Ico_prod_univ le_rfl).clm_apply continuousOn_const
  refine hcont.congr fun p hp ↦ ?_
  rw [((contDiffOn_Ico_hasFDerivAt hf).2 p.1 hp.1 p.2).fderiv]; rfl

private lemma contDiffOn_Ico_eucl_coord {n : ℕ} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (huc : ContDiffOn ℝ 1 (Function.uncurry u) (Ico 0 T ×ˢ univ)) (i : Fin n) :
    ContDiffOn ℝ 1 (Function.uncurry fun s y ↦ u s y i) (Ico 0 T ×ˢ univ) := by
  let P : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin n ↦ ℝ) i
  change ContDiffOn ℝ 1 (P ∘ Function.uncurry u) (Ico 0 T ×ˢ univ)
  exact P.contDiff.comp_contDiffOn huc

private lemma contDiffOn_Ico_mom_flux {n : ℕ} {T : ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hρc : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ico 0 T ×ˢ univ))
    (huc : ContDiffOn ℝ 1 (Function.uncurry u) (Ico 0 T ×ˢ univ)) :
    (∀ i, ContDiffOn ℝ 1 (Function.uncurry fun s y ↦ ρ s y * u s y i) (Ico 0 T ×ˢ univ)) ∧
    (∀ i j, ContDiffOn ℝ 1 (Function.uncurry fun s y ↦ ρ s y * u s y i * u s y j)
      (Ico 0 T ×ˢ univ)) := by
  have hui := contDiffOn_Ico_eucl_coord huc
  exact ⟨fun i ↦ hρc.mul (hui i), fun i j ↦ (hρc.mul (hui i)).mul (hui j)⟩

private lemma contDiffOn_Ico_rpow_div {n : ℕ} {γ T : ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hρc : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ico 0 T ×ˢ univ))
    (hρpos : ∀ t ∈ Ico 0 T, ∀ x, 0 < ρ t x) :
    ContDiffOn ℝ 1 (Function.uncurry fun s y ↦ ((ρ s y) ^ γ - 1) / γ) (Ico 0 T ×ˢ univ) :=
  ((hρc.rpow_const_of_ne fun p hp ↦ (hρpos p.1 hp.1 p.2).ne').sub contDiffOn_const).div_const γ

private lemma contDiffOn_Ico_eulerPressureRem {n : ℕ} {γ T : ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hρc : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ico 0 T ×ˢ univ))
    (hρpos : ∀ t ∈ Ico 0 T, ∀ x, 0 < ρ t x) :
    ContDiffOn ℝ 1 (Function.uncurry fun s y ↦ eulerPressureRem γ (ρ s y - 1))
      (Ico 0 T ×ˢ univ) := by
  have heq : Function.uncurry (fun s y ↦ eulerPressureRem γ (ρ s y - 1)) =
      fun p ↦ ((ρ p.1 p.2) ^ γ - 1) / γ - (ρ p.1 p.2 - 1) := by
    ext ⟨s, y⟩; simp only [Function.uncurry_apply_pair, eulerPressureRem_def]; ring_nf
  rw [heq]; exact (contDiffOn_Ico_rpow_div hρc hρpos).sub (hρc.sub contDiffOn_const)

private lemma hasDerivAt_rho_sub_one_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T t : ℝ} (ht : t ∈ Ioo 0 T) {ρ : ℝ → E → ℝ}
    (hρc : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ico 0 T ×ˢ univ)) (x : E) :
    HasDerivAt (fun s ↦ ρ s x - 1)
      (fderivWithin ℝ (Function.uncurry ρ) (Ico 0 T ×ˢ univ) (t, x) (1, 0)) t ∧
    deriv (fun s ↦ ρ s x - 1) t = deriv (fun s ↦ ρ s x) t := by
  have hd := (contDiffOn_Ico_hasFDerivAt hρc).1 t ht x
  exact ⟨hd.sub_const 1, by rw [(hd.sub_const 1).deriv, hd.deriv]⟩

private lemma phi_slice_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ → E → ℝ} (hΦ : ContDiff ℝ 2 (Function.uncurry Φ)) (s : ℝ) :
    ContDiff ℝ 2 (Φ s) :=
  hΦ.comp (contDiff_const.prodMk contDiff_id)

private lemma phi_fderiv_slice_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ → E → ℝ} (hΦ : ContDiff ℝ 2 (Function.uncurry Φ)) (s : ℝ) (x v : E) :
    fderiv ℝ (Φ s) x v = fderiv ℝ (Function.uncurry Φ) (s, x) (0, v) := by
  have hd := (hΦ.differentiable (by norm_num) (s, x)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right s x)
  rw [show Φ s = Function.uncurry Φ ∘ Prod.mk s from rfl, hd.fderiv]; rfl

private lemma phi_hasDerivAt_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ → E → ℝ} (hΦ : ContDiff ℝ 2 (Function.uncurry Φ)) (s : ℝ) (x : E) :
    HasDerivAt (fun τ ↦ Φ τ x) (fderiv ℝ (Function.uncurry Φ) (s, x) (1, 0)) s ∧
    deriv (fun τ ↦ Φ τ x) s = fderiv ℝ (Function.uncurry Φ) (s, x) (1, 0) := by
  have hd := ((hΦ.differentiable (by norm_num) (s, x)).hasFDerivAt.comp s
    (hasFDerivAt_prodMk_left s x)).hasDerivAt
  exact ⟨hd, hd.deriv⟩

private lemma phi_timeDeriv_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ → E → ℝ} (hΦ : ContDiff ℝ 2 (Function.uncurry Φ)) :
    ContDiff ℝ 1 (Function.uncurry fun s x ↦ deriv (fun τ ↦ Φ τ x) s) := by
  have heq : Function.uncurry (fun s x ↦ deriv (fun τ ↦ Φ τ x) s) =
      fun p : ℝ × E ↦ fderiv ℝ (Function.uncurry Φ) p (1, 0) := by
    ext ⟨s, x⟩; exact (phi_hasDerivAt_time hΦ s x).2
  rw [heq]; exact (hΦ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private lemma phi_fderiv_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ → E → ℝ} (hΦ : ContDiff ℝ 2 (Function.uncurry Φ)) (v : E) :
    Continuous (fun p : ℝ × E ↦ fderiv ℝ (Φ p.1) p.2 v) := by
  have heq : (fun p : ℝ × E ↦ fderiv ℝ (Φ p.1) p.2 v) =
      fun p ↦ fderiv ℝ (Function.uncurry Φ) p (0, v) := by
    ext ⟨s, x⟩; exact phi_fderiv_slice_eq hΦ s x v
  rw [heq]; exact ((hΦ.fderiv_right (m := 1) (by norm_num)).continuous).clm_apply continuous_const

private lemma phi_timeDeriv_fderiv_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ → E → ℝ} (hΦ : ContDiff ℝ 2 (Function.uncurry Φ)) (v : E) :
    Continuous (fun p : ℝ × E ↦ fderiv ℝ (fun y ↦ deriv (fun τ ↦ Φ τ y) p.1) p.2 v) := by
  have heq : (fun p : ℝ × E ↦ fderiv ℝ (fun y ↦ deriv (fun τ ↦ Φ τ y) p.1) p.2 v) =
      fun p ↦ fderiv ℝ (Function.uncurry fun s y ↦ deriv (fun τ ↦ Φ τ y) s) p (0, v) := by
    ext ⟨s, x⟩
    have hd := ((phi_timeDeriv_contDiff hΦ).differentiable one_ne_zero (s, x)).hasFDerivAt.comp
      x (hasFDerivAt_prodMk_right s x)
    rw [show (fun y ↦ deriv (fun τ ↦ Φ τ y) s) =
      (Function.uncurry fun s y ↦ deriv (fun τ ↦ Φ τ y) s) ∘ Prod.mk s from rfl, hd.fderiv]
    rfl
  rw [heq]; exact ((phi_timeDeriv_contDiff hΦ).continuous_fderiv one_ne_zero).clm_apply
    continuous_const

private lemma phi_hasDerivAt_fderiv_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ → E → ℝ} (hΦ : ContDiff ℝ 2 (Function.uncurry Φ)) (s : ℝ) (x v : E) :
    HasDerivAt (fun τ ↦ fderiv ℝ (Φ τ) x v)
      (fderiv ℝ (fun y ↦ deriv (fun τ ↦ Φ τ y) s) x v) s := by
  set D := fderiv ℝ (Function.uncurry Φ)
  have hD : ContDiff ℝ 1 D := hΦ.fderiv_right (m := 1) (by norm_num)
  have h1 : HasDerivAt (fun τ ↦ D (τ, x) (0, v)) ((fderiv ℝ D (s, x) (1, 0)) (0, v)) s := by
    have hcomp := (((hD.differentiable one_ne_zero (s, x)).hasFDerivAt.comp s
      (hasFDerivAt_prodMk_left s x)).hasDerivAt)
    exact (ContinuousLinearMap.apply ℝ ℝ (0, v)).hasFDerivAt.comp_hasDerivAt s hcomp
  have h2 : HasFDerivAt (fun y ↦ D (s, y) (1, 0))
      ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).comp
        ((fderiv ℝ D (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E))) x := by
    change HasFDerivAt ((ContinuousLinearMap.apply ℝ ℝ (1, 0)) ∘ D ∘ Prod.mk s) _ x
    exact (ContinuousLinearMap.apply ℝ ℝ (1, 0)).hasFDerivAt.comp x
      ((hD.differentiable one_ne_zero (s, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right s x))
  have hsym : (fderiv ℝ D (s, x) (1, 0)) (0, v) = (fderiv ℝ D (s, x) (0, v)) (1, 0) :=
    (hΦ.contDiffAt.isSymmSndFDerivAt (by simp)) (1, 0) (0, v)
  have hfeq : (fun τ ↦ fderiv ℝ (Φ τ) x v) = fun τ ↦ D (τ, x) (0, v) :=
    funext fun τ ↦ phi_fderiv_slice_eq hΦ τ x v
  have hyeq : (fun y ↦ deriv (fun τ ↦ Φ τ y) s) = fun y ↦ D (s, y) (1, 0) :=
    funext fun y ↦ (phi_hasDerivAt_time hΦ s y).2
  rw [hfeq, hyeq, h2.fderiv]; simpa [hsym] using h1

private lemma phi_hasDerivAt_second_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ → E → ℝ} (hΦ : ContDiff ℝ 2 (Function.uncurry Φ)) (s : ℝ) (x : E) :
    HasDerivAt (fun τ ↦ deriv (fun σ ↦ Φ σ x) τ)
      (deriv (fun τ ↦ deriv (fun σ ↦ Φ σ x) τ) s) s ∧
    Continuous (fun p : ℝ × E ↦ deriv (fun τ ↦ deriv (fun σ ↦ Φ σ p.2) τ) p.1) := by
  let g : ℝ × E → ℝ := Function.uncurry fun τ z ↦ deriv (fun σ ↦ Φ σ z) τ
  have hg : ContDiff ℝ 1 g := phi_timeDeriv_contDiff hΦ
  have hd : ∀ (t : ℝ) (y : E), HasDerivAt (fun τ ↦ deriv (fun σ ↦ Φ σ y) τ)
      (fderiv ℝ g (t, y) (1, 0)) t := fun t y ↦ by
    change HasDerivAt (g ∘ fun τ ↦ (τ, y)) (fderiv ℝ g (t, y) (1, 0)) t
    exact ((hg.differentiable one_ne_zero (t, y)).hasFDerivAt.comp t
      (hasFDerivAt_prodMk_left t y)).hasDerivAt
  refine ⟨(hd s x).congr_deriv (hd s x).deriv.symm, ?_⟩
  have heq : (fun p : ℝ × E ↦ deriv (fun τ ↦ deriv (fun σ ↦ Φ σ p.2) τ) p.1) =
      fun p : ℝ × E ↦ fderiv ℝ g p (1, 0) := by
    ext ⟨t, y⟩; exact (hd t y).deriv
  rw [heq]; exact (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma fderiv_fderiv_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ) (x v w : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ ψ y v) x w = fderiv ℝ (fun y ↦ fderiv ℝ ψ y w) x v := by
  have hd : ∀ u, HasFDerivAt (fun y ↦ fderiv ℝ ψ y u)
      ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ ψ) x)) x := fun u ↦ by
    change HasFDerivAt ((ContinuousLinearMap.apply ℝ ℝ u) ∘ fderiv ℝ ψ) _ x
    exact (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x
      ((hψ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
  rw [(hd v).fderiv, (hd w).fderiv]
  exact (hψ.contDiffAt.isSymmSndFDerivAt (by simp)) w v

private lemma laplacian_eq_sum_fderiv_single {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 2 g) (x : EuclideanSpace ℝ (Fin n)) :
    Δ g x = ∑ i : Fin n,
      fderiv ℝ (fun y ↦ fderiv ℝ g y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single i 1) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbi : b i = EuclideanSpace.single i 1 :=
    EuclideanSpace.basisFun_apply (ι := Fin n) (𝕜 := ℝ) i
  rw [hbi, iteratedFDeriv_two_apply]
  have hd : HasFDerivAt (fun y ↦ fderiv ℝ g y (EuclideanSpace.single i 1))
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).comp
        (fderiv ℝ (fderiv ℝ g) x)) x := by
    change HasFDerivAt
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)) ∘ fderiv ℝ g) _ x
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).hasFDerivAt.comp x
      ((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
  rw [hd.fderiv]; rfl

private lemma phi_second_space_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ → E → ℝ} (hΦ : ContDiff ℝ 2 (Function.uncurry Φ)) (v w : E) :
    Continuous (fun p : ℝ × E ↦ fderiv ℝ (fun y ↦ fderiv ℝ (Φ p.1) y v) p.2 w) := by
  set D := fderiv ℝ (Function.uncurry Φ)
  have hD : ContDiff ℝ 1 D := hΦ.fderiv_right (m := 1) (by norm_num)
  have heq : (fun p : ℝ × E ↦ fderiv ℝ (fun y ↦ fderiv ℝ (Φ p.1) y v) p.2 w) =
      fun p : ℝ × E ↦ (fderiv ℝ D p (0, w)) (0, v) := by
    ext ⟨s, x⟩
    have hfun : (fun y ↦ fderiv ℝ (Φ s) y v) = fun y ↦ D (s, y) (0, v) :=
      funext fun y ↦ phi_fderiv_slice_eq hΦ s y v
    have hd : HasFDerivAt (fun y ↦ D (s, y) (0, v)) ((ContinuousLinearMap.apply ℝ ℝ (0, v)).comp
        ((fderiv ℝ D (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E))) x := by
      change HasFDerivAt ((ContinuousLinearMap.apply ℝ ℝ (0, v)) ∘ D ∘ Prod.mk s) _ x
      exact (ContinuousLinearMap.apply ℝ ℝ (0, v)).hasFDerivAt.comp x
        ((hD.differentiable one_ne_zero (s, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right s x))
    rw [hfun, hd.fderiv]; rfl
  rw [heq]; exact ((hD.continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply
    continuous_const

private lemma phi_laplacian_continuous {n : ℕ} {Φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ : ContDiff ℝ 2 (Function.uncurry Φ)) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ Δ (Φ p.1) p.2) := by
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ Δ (Φ p.1) p.2) =
      fun p ↦ ∑ i : Fin n, fderiv ℝ (fun y ↦ fderiv ℝ (Φ p.1) y (EuclideanSpace.single i 1))
        p.2 (EuclideanSpace.single i 1) := by
    ext ⟨s, x⟩; exact laplacian_eq_sum_fderiv_single (phi_slice_contDiff hΦ s) x
  rw [heq]; exact continuous_finsetSum _ fun i _ ↦ phi_second_space_continuous hΦ _ _

private lemma outside_closedBall_lt {n : ℕ} {R_sp : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) R_sp) : R_sp < ‖x‖ := by
  simpa [mem_closedBall, dist_zero_right] using hx

private lemma integrable_of_vanish_outside_closedBall {n : ℕ} (R_sp : ℝ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g)
    (hsupp : ∀ x, R_sp < ‖x‖ → g x = 0) : Integrable g volume :=
  hg.integrable_of_hasCompactSupport <| HasCompactSupport.intro
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R_sp) fun x hx ↦
    hsupp x (outside_closedBall_lt hx)

private lemma fderiv_eq_zero_of_vanish_outside {n : ℕ} (R_sp : ℝ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hsupp : ∀ x, R_sp < ‖x‖ → g x = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : R_sp < ‖x‖) : fderiv ℝ g x = 0 := by
  have hev : g =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
    eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hx) hsupp
  rw [hev.fderiv_eq, fderiv_const_apply]

private lemma laplacian_eq_zero_of_vanish_outside {n : ℕ} (R_sp : ℝ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g)
    (hsupp : ∀ x, R_sp < ‖x‖ → g x = 0) {x : EuclideanSpace ℝ (Fin n)} (hx : R_sp < ‖x‖) :
    Δ g x = 0 := by
  rw [laplacian_eq_sum_fderiv_single hg x]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [fderiv_eq_zero_of_vanish_outside R_sp
      (fun y hy ↦ by rw [fderiv_eq_zero_of_vanish_outside R_sp hsupp hy]; simp) hx]; simp

private lemma time_deriv_vanish_on_Icc {n : ℕ} {t R_Φ : ℝ} (ht : 0 < t)
    {Φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hΦ : ContDiff ℝ 2 (Function.uncurry Φ))
    (hsupp : ∀ s ∈ Icc 0 t, ∀ x, R_Φ < ‖x‖ → Φ s x = 0) :
    (∀ s ∈ Icc 0 t, ∀ x, R_Φ < ‖x‖ → deriv (fun τ ↦ Φ τ x) s = 0) ∧
    (∀ s ∈ Icc 0 t, ∀ x, R_Φ < ‖x‖ →
      deriv (fun τ ↦ deriv (fun σ ↦ Φ σ x) τ) s = 0) ∧
    (∀ s ∈ Icc 0 t, ∀ x, R_Φ < ‖x‖ →
      fderiv ℝ (fun y ↦ deriv (fun τ ↦ Φ τ y) s) x = 0) := by
  have h1 : ∀ s ∈ Icc 0 t, ∀ x, R_Φ < ‖x‖ → deriv (fun τ ↦ Φ τ x) s = 0 := by
    intro s hs x hx
    have hcont : Continuous (fun τ ↦ deriv (fun σ ↦ Φ σ x) τ) :=
      (phi_timeDeriv_contDiff hΦ).continuous.comp (continuous_id.prodMk continuous_const)
    have hzero : ∀ τ ∈ Ioo 0 t, deriv (fun σ ↦ Φ σ x) τ = 0 := fun τ hτ ↦
      (EventuallyEq.deriv_eq (eventually_of_mem (isOpen_Ioo.mem_nhds hτ)
        fun r hr ↦ hsupp r (Ioo_subset_Icc_self hr) x hx)).trans (deriv_const τ 0)
    have hcl : Icc 0 t ⊆ {τ | deriv (fun σ ↦ Φ σ x) τ = 0} :=
      (closure_Ioo ht.ne).symm ▸ (isClosed_singleton.preimage hcont).closure_subset_iff.mpr hzero
    exact hcl hs
  have h2 : ∀ s ∈ Icc 0 t, ∀ x, R_Φ < ‖x‖ →
      deriv (fun τ ↦ deriv (fun σ ↦ Φ σ x) τ) s = 0 := by
    intro s hs x hx
    have hcont : Continuous (fun τ ↦ deriv (fun σ ↦ deriv (fun r ↦ Φ r x) σ) τ) :=
      (phi_hasDerivAt_second_time hΦ 0 x).2.comp (continuous_id.prodMk continuous_const)
    have hzero : ∀ τ ∈ Ioo 0 t, deriv (fun σ ↦ deriv (fun r ↦ Φ r x) σ) τ = 0 := fun τ hτ ↦
      (EventuallyEq.deriv_eq (eventually_of_mem (isOpen_Ioo.mem_nhds hτ)
        fun r hr ↦ h1 r (Ioo_subset_Icc_self hr) x hx)).trans (deriv_const τ 0)
    have hcl : Icc 0 t ⊆ {τ | deriv (fun σ ↦ deriv (fun r ↦ Φ r x) σ) τ = 0} :=
      (closure_Ioo ht.ne).symm ▸ (isClosed_singleton.preimage hcont).closure_subset_iff.mpr hzero
    exact hcl hs
  exact ⟨h1, h2, fun s hs x hx ↦ fderiv_eq_zero_of_vanish_outside R_Φ (h1 s hs) hx⟩

private lemma vanish_on_Ioo_of_ge {n : ℕ} {T₁ T : ℝ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hΦ : ContDiff ℝ 2 (Function.uncurry Φ))
    (hsupp : ∀ s ∈ Ico 0 T, ∀ x, T₁ ≤ s → Φ s x = 0) (hT₁ : 0 ≤ T₁) :
    ∀ s ∈ Ioo T₁ T, ∀ x : EuclideanSpace ℝ (Fin n),
      Φ s x = 0 ∧ deriv (fun τ ↦ Φ τ x) s = 0 ∧
      deriv (fun τ ↦ deriv (fun σ ↦ Φ σ x) τ) s = 0 ∧
      fderiv ℝ (Φ s) x = 0 ∧ Δ (Φ s) x = 0 ∧
      ∀ v : EuclideanSpace ℝ (Fin n), fderiv ℝ (fun y ↦ fderiv ℝ (Φ s) y v) x = 0 := by
  intro s hs x
  have hsub : Ioo T₁ T ⊆ Ico 0 T := fun r hr ↦ ⟨hT₁.trans hr.1.le, hr.2⟩
  have hnhds : Ioo T₁ T ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
  have hΦs : Φ s = fun _ ↦ (0 : ℝ) := funext fun y ↦ hsupp s (hsub hs) y hs.1.le
  have hdt : ∀ r ∈ Ioo T₁ T, deriv (fun τ ↦ Φ τ x) r = 0 := fun r hr ↦
    (EventuallyEq.deriv_eq (eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun τ hτ ↦
      hsupp τ (hsub hτ) x hτ.1.le)).trans (deriv_const r 0)
  have hdtt : deriv (fun τ ↦ deriv (fun σ ↦ Φ σ x) τ) s = 0 :=
    (EventuallyEq.deriv_eq (eventually_of_mem hnhds hdt)).trans (deriv_const s 0)
  refine ⟨hsupp s (hsub hs) x hs.1.le, hdt s hs, hdtt, by simp [hΦs], ?_, fun v ↦ ?_⟩
  · rw [laplacian_eq_sum_fderiv_single (phi_slice_contDiff hΦ s) x]; simp [hΦs]
  · simp [hΦs]

private lemma sum_integral_mul_fderiv_eq_neg {n : ℕ} (R_sp : ℝ)
    {f g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ i, ContDiff ℝ 1 (f i)) (hg : ∀ i, ContDiff ℝ 1 (g i))
    (hvan : ∀ i, (∀ x, R_sp < ‖x‖ → f i x = 0) ∨ (∀ x, R_sp < ‖x‖ → g i x = 0)) :
    (∫ x, ∑ i : Fin n, f i x * fderiv ℝ (g i) x (EuclideanSpace.single i 1) =
      -∫ x, ∑ i : Fin n, fderiv ℝ (f i) x (EuclideanSpace.single i 1) * g i x) ∧
    Integrable (fun x ↦ ∑ i : Fin n, f i x * fderiv ℝ (g i) x (EuclideanSpace.single i 1))
      volume ∧
    Integrable (fun x ↦ ∑ i : Fin n, fderiv ℝ (f i) x (EuclideanSpace.single i 1) * g i x)
      volume := by
  have hi1 : ∀ i, Integrable (fun x ↦
      f i x * fderiv ℝ (g i) x (EuclideanSpace.single i 1)) volume := fun i ↦
    integrable_of_vanish_outside_closedBall R_sp
      ((hf i).continuous.mul (((hg i).continuous_fderiv one_ne_zero).clm_apply continuous_const))
      fun x hx ↦ (hvan i).elim (fun h ↦ by simp [h x hx])
        (fun h ↦ by rw [fderiv_eq_zero_of_vanish_outside R_sp h hx]; simp)
  have hi2 : ∀ i, Integrable (fun x ↦
      fderiv ℝ (f i) x (EuclideanSpace.single i 1) * g i x) volume := fun i ↦
    integrable_of_vanish_outside_closedBall R_sp
      ((((hf i).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul (hg i).continuous)
      fun x hx ↦ (hvan i).elim
        (fun h ↦ by rw [fderiv_eq_zero_of_vanish_outside R_sp h hx]; simp)
        (fun h ↦ by simp [h x hx])
  have hi3 : ∀ i, Integrable (fun x ↦ f i x * g i x) volume := fun i ↦
    integrable_of_vanish_outside_closedBall R_sp ((hf i).continuous.mul (hg i).continuous)
      fun x hx ↦ (hvan i).elim (fun h ↦ by simp [h x hx]) (fun h ↦ by simp [h x hx])
  refine ⟨?_, integrable_finsetSum _ fun i _ ↦ hi1 i, integrable_finsetSum _ fun i _ ↦ hi2 i⟩
  rw [integral_finsetSum _ fun i _ ↦ hi1 i, integral_finsetSum _ fun i _ ↦ hi2 i,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (hi2 i) (hi1 i) (hi3 i)
    (fun x _ ↦ (hf i).differentiable one_ne_zero x) (fun x _ ↦ (hg i).differentiable one_ne_zero x)

private lemma integral_grad_mul_grad_eq_neg_mul_laplacian {n : ℕ} (R_sp : ℝ)
    {g ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 1 g) (hψ : ContDiff ℝ 2 ψ)
    (hsupp : ∀ x, R_sp < ‖x‖ → ψ x = 0) :
    (∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n,
        fderiv ℝ g x (EuclideanSpace.single i 1) * fderiv ℝ ψ x (EuclideanSpace.single i 1)) =
      -∫ x : EuclideanSpace ℝ (Fin n), g x * Δ ψ x := by
  have hψ1 : ∀ i : Fin n, ContDiff ℝ 1 (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single i 1)) :=
    fun i ↦ (hψ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hibp := (sum_integral_mul_fderiv_eq_neg R_sp hψ1 (fun _ ↦ hg) fun i ↦ Or.inl fun x hx ↦ by
    rw [fderiv_eq_zero_of_vanish_outside R_sp hsupp hx]; simp).1
  simp_rw [mul_comm (fderiv ℝ g _ _) (fderiv ℝ ψ _ _)]
  rw [hibp]; congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [← Finset.sum_mul, mul_comm, laplacian_eq_sum_fderiv_single hψ x]

private lemma integral_div_tensor_mul_grad_eq_neg_trace_hessian {n : ℕ} (R_sp : ℝ)
    {F : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ∀ i j, ContDiff ℝ 1 (F i j)) (hψ : ContDiff ℝ 2 ψ)
    (hsupp : ∀ x, R_sp < ‖x‖ → ψ x = 0) :
    (∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n, (∑ j : Fin n,
        fderiv ℝ (F i j) x (EuclideanSpace.single j 1)) *
        fderiv ℝ ψ x (EuclideanSpace.single i 1)) =
      -∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n, ∑ j : Fin n, F i j x *
        fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single j 1)) x
          (EuclideanSpace.single i 1) := by
  have hψ1 : ∀ i : Fin n, ContDiff ℝ 1 (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single i 1)) :=
    fun i ↦ (hψ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hi_int : ∀ i : Fin n, Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (∑ j : Fin n, fderiv ℝ (F i j) x (EuclideanSpace.single j 1)) *
        fderiv ℝ ψ x (EuclideanSpace.single i 1)) volume := fun i ↦
    integrable_of_vanish_outside_closedBall R_sp
      ((continuous_finsetSum _ fun j _ ↦ ((hF i j).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).mul ((hψ1 i).continuous))
      fun x hx ↦ by rw [fderiv_eq_zero_of_vanish_outside R_sp hsupp hx]; simp
  have hj_int : ∀ i : Fin n, Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n,
      F i j x * fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single i 1)) volume := fun i ↦
    integrable_of_vanish_outside_closedBall R_sp
      (continuous_finsetSum _ fun j _ ↦ (hF i j).continuous.mul
        (((hψ1 j).continuous_fderiv one_ne_zero).clm_apply continuous_const))
      fun x hx ↦ Finset.sum_eq_zero fun j _ ↦ by
        rw [fderiv_eq_zero_of_vanish_outside R_sp
          (fun y hy ↦ by rw [fderiv_eq_zero_of_vanish_outside R_sp hsupp hy]; simp) hx]; simp
  rw [integral_finsetSum _ fun i _ ↦ hi_int i, integral_finsetSum _ fun i _ ↦ hj_int i,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hibp := (sum_integral_mul_fderiv_eq_neg R_sp (hF i) (fun _ ↦ hψ1 i)
    fun j ↦ Or.inr fun x hx ↦ by rw [fderiv_eq_zero_of_vanish_outside R_sp hsupp hx]; simp).1
  simp_rw [Finset.sum_mul]
  rw [neg_eq_iff_eq_neg.mp hibp.symm]
  congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [fderiv_fderiv_comm hψ x, mul_comm]

private lemma initial_momentum_ibp {n : ℕ} {γ A μ lam ε T R_Φ : ℝ}
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsol : IsDampedEulerSolution γ A 1 μ lam ε T ρ₀ u₀ ρ u)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hsupp : ∀ x, R_Φ < ‖x‖ → ψ x = 0) :
    ε * (∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n,
        (1 + ε * ρ₀ x) * u₀ x i * fderiv ℝ ψ x (EuclideanSpace.single i 1)) =
      -(ε * (∫ x : EuclideanSpace ℝ (Fin n),
        (∑ i : Fin n, fderiv ℝ (fun y ↦ (1 + ε * ρ₀ y) * u₀ y i) x
          (EuclideanSpace.single i 1)) * ψ x)) := by
  by_cases hε : ε = 0
  · simp [hε]
  obtain ⟨hT, hρc, huc, _, _, _, _, hinit⟩ := isDampedEulerSolution_iff.mp hsol
  have h0 : (0 : ℝ) ∈ Ico 0 T := left_mem_Ico.mpr hT
  have hfi : ∀ i : Fin n, ContDiff ℝ 1 (fun y ↦ (1 + ε * ρ₀ y) * u₀ y i) := fun i ↦ by
    have heq : (fun y ↦ (1 + ε * ρ₀ y) * u₀ y i) = fun y ↦ ε⁻¹ * (ρ 0 y * u 0 y i) := by
      ext y; obtain ⟨hu0, hρ0⟩ := hinit y
      rw [hρ0, hu0]; simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [hε]
    rw [heq]; exact contDiff_const.mul ((contDiffOn_Ico_slice_space hρc h0).mul
      (contDiffOn_Ico_slice_space (contDiffOn_Ico_eucl_coord huc i) h0))
  have hibp := (sum_integral_mul_fderiv_eq_neg R_Φ hfi (fun _ ↦ hψ)
    fun _ ↦ Or.inr hsupp).1
  rw [hibp, mul_neg]
  congr 1; congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [Finset.sum_mul]

private lemma integrable_slice_of_vanish {n : ℕ} {a b R_sp : ℝ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ))
    (hvan : ∀ s ∈ Icc a b, ∀ x, R_sp < ‖x‖ → F s x = 0) {s : ℝ} (hs : s ∈ Icc a b) :
    Integrable (F s) volume :=
  integrable_of_vanish_outside_closedBall R_sp
    (continuousOn_univ.mp <| (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x _ ↦ ⟨hs, mem_univ x⟩).congr fun _ _ ↦ rfl)
    (hvan s hs)

private lemma continuousOn_spatial_integral_of_vanish {n : ℕ} {a b R_sp : ℝ}
    (hab : a ≤ b) {F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ))
    (hvan : ∀ s ∈ Icc a b, ∀ x, R_sp < ‖x‖ → F s x = 0) :
    ContinuousOn (fun s ↦ ∫ x : EuclideanSpace ℝ (Fin n), F s x) (Icc a b) ∧
    IntervalIntegrable (fun s ↦ ∫ x : EuclideanSpace ℝ (Fin n), F s x) volume a b := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : E)
    R_sp)).exists_bound_of_continuousOn (hF_cont.mono (prod_mono Subset.rfl (subset_univ _)))
  have hcont : ContinuousOn (fun s ↦ ∫ x : E, F s x) (Icc a b) :=
    continuousOn_of_dominated
      (fun s hs ↦ (integrable_slice_of_vanish hF_cont hvan hs).aestronglyMeasurable)
      (bound := (closedBall (0 : E) R_sp).indicator (fun _ ↦ max B 0))
      (fun s hs ↦ Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ closedBall (0 : E) R_sp
        · rw [indicator_of_mem hx]; exact (hB (s, x) ⟨hs, hx⟩).trans (le_max_left _ _)
        · rw [indicator_of_notMem hx, hvan s hs x (outside_closedBall_lt hx), norm_zero])
      ((integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        measurableSet_closedBall)
      (Eventually.of_forall fun x ↦ hF_cont.comp (continuous_id.prodMk
        continuous_const).continuousOn fun s hs ↦ ⟨hs, mem_univ x⟩)
  exact ⟨hcont, hcont.intervalIntegrable_of_Icc hab⟩

private lemma spaceTime_integral_add {n : ℕ} {a b R_sp : ℝ} (hab : a ≤ b)
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hFc : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ))
    (hGc : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ univ))
    (hFv : ∀ s ∈ Icc a b, ∀ x, R_sp < ‖x‖ → F s x = 0)
    (hGv : ∀ s ∈ Icc a b, ∀ x, R_sp < ‖x‖ → G s x = 0) :
    (∫ s in a..b, ∫ x, F s x + G s x) =
      (∫ s in a..b, ∫ x, F s x) + (∫ s in a..b, ∫ x, G s x) := by
  rw [intervalIntegral.integral_congr fun s hs ↦ integral_add
    (integrable_slice_of_vanish hFc hFv (uIcc_of_le hab ▸ hs))
    (integrable_slice_of_vanish hGc hGv (uIcc_of_le hab ▸ hs))]
  exact intervalIntegral.integral_add
    (continuousOn_spatial_integral_of_vanish hab hFc hFv).2
    (continuousOn_spatial_integral_of_vanish hab hGc hGv).2

private lemma spaceTime_integral_sub {n : ℕ} {a b R_sp : ℝ} (hab : a ≤ b)
    {F G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hFc : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ))
    (hGc : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ univ))
    (hFv : ∀ s ∈ Icc a b, ∀ x, R_sp < ‖x‖ → F s x = 0)
    (hGv : ∀ s ∈ Icc a b, ∀ x, R_sp < ‖x‖ → G s x = 0) :
    (∫ s in a..b, ∫ x, F s x - G s x) =
      (∫ s in a..b, ∫ x, F s x) - (∫ s in a..b, ∫ x, G s x) := by
  rw [intervalIntegral.integral_congr fun s hs ↦ integral_sub
    (integrable_slice_of_vanish hFc hFv (uIcc_of_le hab ▸ hs))
    (integrable_slice_of_vanish hGc hGv (uIcc_of_le hab ▸ hs))]
  exact intervalIntegral.integral_sub
    (continuousOn_spatial_integral_of_vanish hab hFc hFv).2
    (continuousOn_spatial_integral_of_vanish hab hGc hGv).2

private lemma integral_eq_sub_of_spatial_hasDerivAt {n : ℕ} {a b R_sp : ℝ}
    (hab : a ≤ b) {F F' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ))
    (hF'_cont : ContinuousOn (Function.uncurry F') (Icc a b ×ˢ univ))
    (hvan_F : ∀ s ∈ Icc a b, ∀ x, R_sp < ‖x‖ → F s x = 0)
    (hvan_F' : ∀ s ∈ Icc a b, ∀ x, R_sp < ‖x‖ → F' s x = 0)
    (hderiv : ∀ s ∈ Ioo a b, ∀ x, HasDerivAt (fun τ ↦ F τ x) (F' s x) s) :
    ∫ s in a..b, ∫ x : EuclideanSpace ℝ (Fin n), F' s x =
      (∫ x : EuclideanSpace ℝ (Fin n), F b x) - (∫ x : EuclideanSpace ℝ (Fin n), F a x) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨hFc, _⟩ := continuousOn_spatial_integral_of_vanish hab hF_cont hvan_F
  obtain ⟨_, hF'int⟩ := continuousOn_spatial_integral_of_vanish hab hF'_cont hvan_F'
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : E)
    R_sp)).exists_bound_of_continuousOn (hF'_cont.mono (prod_mono Subset.rfl (subset_univ _)))
  have hder : ∀ s₀ ∈ Ioo a b, HasDerivAt (fun τ ↦ ∫ x : E, F τ x)
      (∫ x : E, F' s₀ x) s₀ := fun s₀ hs₀ ↦ by
    let r : ℝ := min (s₀ - a) (b - s₀) / 2
    have hr : 0 < r := half_pos (lt_min (sub_pos.mpr hs₀.1) (sub_pos.mpr hs₀.2))
    have hsub : ball s₀ r ⊆ Ioo a b := fun t ht ↦ by
      rw [mem_ball, Real.dist_eq, abs_lt] at ht; dsimp only [r] at ht
      exact ⟨by linarith [min_le_left (s₀ - a) (b - s₀)],
        by linarith [min_le_right (s₀ - a) (b - s₀)]⟩
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := F) (F' := F') (x₀ := s₀) (s := ball s₀ r)
      (bound := (closedBall (0 : E) R_sp).indicator (fun _ ↦ max B 0)) (ball_mem_nhds s₀ hr)
      (eventually_of_mem (ball_mem_nhds s₀ hr) fun t ht ↦
        (integrable_slice_of_vanish hF_cont hvan_F
          (Ioo_subset_Icc_self (hsub ht))).aestronglyMeasurable)
      (integrable_slice_of_vanish hF_cont hvan_F (Ioo_subset_Icc_self hs₀))
      (integrable_slice_of_vanish hF'_cont hvan_F' (Ioo_subset_Icc_self hs₀)).aestronglyMeasurable
      (Eventually.of_forall fun x t ht ↦ by
        by_cases hx : x ∈ closedBall (0 : E) R_sp
        · rw [indicator_of_mem hx]
          exact (hB (t, x) ⟨Ioo_subset_Icc_self (hsub ht), hx⟩).trans (le_max_left _ _)
        · rw [indicator_of_notMem hx,
            hvan_F' t (Ioo_subset_Icc_self (hsub ht)) x (outside_closedBall_lt hx), norm_zero])
      ((integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        measurableSet_closedBall)
      (Eventually.of_forall fun x t ht ↦ hderiv t (hsub ht) x)).2
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hFc hder hF'int

private lemma intervalIntegral_eq_of_vanish_Ioo {t₀ T₁ T : ℝ} (ht₀ : 0 ≤ t₀) (hT₁t₀ : T₁ < t₀)
    (ht₀T : t₀ < T) {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Icc 0 t₀))
    (hvan : ∀ s ∈ Ioo T₁ T, F s = 0) :
    ∫ s in (0 : ℝ)..T, F s = ∫ s in (0 : ℝ)..t₀, F s := by
  have hint1 : IntervalIntegrable F volume 0 t₀ := hF_cont.intervalIntegrable_of_Icc ht₀
  have hmem : ∀ᵐ s ∂volume, s ∈ Ι t₀ T → F s = 0 := by
    filter_upwards [(volume : Measure ℝ).ae_ne T] with s hs hI
    rw [uIoc_of_le ht₀T.le] at hI
    exact hvan s ⟨hT₁t₀.trans hI.1, lt_of_le_of_ne hI.2 hs⟩
  have hae : (fun _ : ℝ ↦ (0 : ℝ)) =ᵐ[volume.restrict (Ι t₀ T)] F :=
    (ae_restrict_iff' measurableSet_uIoc).mpr (hmem.mono fun _ hs hI ↦ (hs hI).symm)
  have hint2 : IntervalIntegrable F volume t₀ T :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr_ae hae
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    intervalIntegral.integral_zero_ae hmem, add_zero]

end PrivateHelpers

/-! ### 3. Energy and Weak Formulations of the Damped Wave Equation -/

section WaveReformulations

/-- **Integrated momentum energy balance (`\eqref{eq:energy2}`)**: multiplying the momentum
equation `\eqref{eq:main-2}` by $\nabla\Phi$ and integrating by parts in time on $[0, t]$
($t \in [0, T)$) for a $C^2$ test function $\Phi$ with spatial compact support on $[0, t]$. -/
theorem dampedEuler_momentum_energy_identity {n : ℕ}
    {γ μ lam ε T t : ℝ} (hγ : 1 < γ)
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsol : IsDampedEulerSolution γ (1 / γ) 1 μ lam ε T ρ₀ u₀ ρ u)
    (ht : t ∈ Ico 0 T)
    {Φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ : ContDiff ℝ 2 (Function.uncurry Φ))
    (hsupp : ∃ R_Φ : ℝ, ∀ s ∈ Icc 0 t, ∀ x, R_Φ < ‖x‖ → Φ s x = 0) :
    (∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n, ρ t x * u t x i *
        fderiv ℝ (Φ t) x (EuclideanSpace.single i 1)) -
      (∫ s in (0 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin n),
        ((∑ i : Fin n, ρ s x * u s x i *
            fderiv ℝ (fun y ↦ deriv (fun τ ↦ Φ τ y) s) x (EuclideanSpace.single i 1)) -
          eulerDampingCoeff μ lam s *
            ∑ i : Fin n, ρ s x * u s x i * fderiv ℝ (Φ s) x (EuclideanSpace.single i 1))) =
    ε * (∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n,
        (1 + ε * ρ₀ x) * u₀ x i * fderiv ℝ (Φ 0) x (EuclideanSpace.single i 1)) -
      (∫ s in (0 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n,
        ((∑ j : Fin n, fderiv ℝ (fun y ↦ ρ s y * u s y i * u s y j) x
            (EuclideanSpace.single j 1)) +
          fderiv ℝ (fun y ↦ ((ρ s y) ^ γ - 1) / γ) x (EuclideanSpace.single i 1)) *
          fderiv ℝ (Φ s) x (EuclideanSpace.single i 1)) := by
  obtain ⟨_, hρc, huc, hρpos, _, _, hmom, hinit⟩ := isDampedEulerSolution_iff.mp hsol
  obtain ⟨R_Φ, hR⟩ := hsupp
  have hγ0 : γ ≠ 0 := (zero_lt_one.trans hγ).ne'
  have hinit_id : ∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n, ρ 0 x * u 0 x i *
      fderiv ℝ (Φ 0) x (EuclideanSpace.single i 1) =
      ε * (∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n, (1 + ε * ρ₀ x) * u₀ x i *
        fderiv ℝ (Φ 0) x (EuclideanSpace.single i 1)) := by
    by_cases hε : ε = 0
    · simp [hε, hinit]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨hu0, hρ0⟩ := hinit x; rw [hρ0, hu0]; simp [smul_eq_mul]; ring
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simp [hinit_id]
  have hIcc_sub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hsub_prod : Icc 0 t ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ico 0 T ×ˢ univ :=
    prod_mono hIcc_sub Subset.rfl
  obtain ⟨hmom_c, hfl_c⟩ := contDiffOn_Ico_mom_flux hρc huc
  have hp_c := contDiffOn_Ico_rpow_div (γ := γ) hρc hρpos
  let J : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s x ↦
    ∑ i : Fin n, ρ s x * u s x i * fderiv ℝ (Φ s) x (EuclideanSpace.single i 1)
  let A : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s x ↦
    (∑ i : Fin n, ρ s x * u s x i *
        fderiv ℝ (fun y ↦ deriv (fun τ ↦ Φ τ y) s) x (EuclideanSpace.single i 1)) -
      eulerDampingCoeff μ lam s *
        ∑ i : Fin n, ρ s x * u s x i * fderiv ℝ (Φ s) x (EuclideanSpace.single i 1)
  let B : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s x ↦ ∑ i : Fin n,
    ((∑ j : Fin n, fderiv ℝ (fun y ↦ ρ s y * u s y i * u s y j) x
        (EuclideanSpace.single j 1)) +
      fderiv ℝ (fun y ↦ ((ρ s y) ^ γ - 1) / γ) x (EuclideanSpace.single i 1)) *
      fderiv ℝ (Φ s) x (EuclideanSpace.single i 1)
  let J' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s x ↦ A s x - B s x
  have hJ_cont : ContinuousOn (Function.uncurry J) (Icc 0 t ×ˢ univ) :=
    continuousOn_finsetSum _ fun i _ ↦ (((hmom_c i).continuousOn.mono hsub_prod).mul
      (phi_fderiv_continuous hΦ _).continuousOn)
  have hA_cont : ContinuousOn (Function.uncurry A) (Icc 0 t ×ˢ univ) :=
    (continuousOn_finsetSum _ fun i _ ↦ (((hmom_c i).continuousOn.mono hsub_prod).mul
      (phi_timeDeriv_fderiv_continuous hΦ _).continuousOn)).sub
      ((continuousOn_eulerDampingCoeff_fst μ lam t).mul hJ_cont)
  have hB_cont : ContinuousOn (Function.uncurry B) (Icc 0 t ×ˢ univ) :=
    continuousOn_finsetSum _ fun i _ ↦ ((continuousOn_finsetSum _ fun j _ ↦
      (contDiffOn_Ico_continuousOn_fderiv_slice (hfl_c i j) _).mono hsub_prod).add
      ((contDiffOn_Ico_continuousOn_fderiv_slice hp_c _).mono hsub_prod)).mul
      (phi_fderiv_continuous hΦ _).continuousOn
  have hdt_van := time_deriv_vanish_on_Icc ht_pos hΦ hR
  have hΦx_van : ∀ s ∈ Icc 0 t, ∀ x, R_Φ < ‖x‖ → fderiv ℝ (Φ s) x = 0 := fun s hs x hx ↦
    fderiv_eq_zero_of_vanish_outside R_Φ (hR s hs) hx
  have hJ_van : ∀ s ∈ Icc 0 t, ∀ x, R_Φ < ‖x‖ → J s x = 0 := fun s hs x hx ↦
    Finset.sum_eq_zero fun i _ ↦ by simp [hΦx_van s hs x hx]
  have hA_van : ∀ s ∈ Icc 0 t, ∀ x, R_Φ < ‖x‖ → A s x = 0 := fun s hs x hx ↦ by
    simp only [A, hΦx_van s hs x hx, hdt_van.2.2 s hs x hx, zero_apply, mul_zero,
      Finset.sum_const_zero, sub_self]
  have hB_van : ∀ s ∈ Icc 0 t, ∀ x, R_Φ < ‖x‖ → B s x = 0 := fun s hs x hx ↦
    Finset.sum_eq_zero fun i _ ↦ by simp [hΦx_van s hs x hx]
  have hJ_der : ∀ s ∈ Ioo 0 t, ∀ x, HasDerivAt (fun τ ↦ J τ x) (J' s x) s := fun s hs x ↦ by
    have hs0T : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hsIco : s ∈ Ico 0 T := Ioo_subset_Ico_self hs0T
    have hterm : ∀ i : Fin n, HasDerivAt
        (fun τ ↦ ρ τ x * u τ x i * fderiv ℝ (Φ τ) x (EuclideanSpace.single i 1))
        ((-(∑ j : Fin n, fderiv ℝ (fun y ↦ ρ s y * u s y i * u s y j) x
            (EuclideanSpace.single j 1) +
          fderiv ℝ (fun y ↦ ((ρ s y) ^ γ - 1) / γ) x (EuclideanSpace.single i 1) +
          eulerDampingCoeff μ lam s * (ρ s x * u s x i))) *
            fderiv ℝ (Φ s) x (EuclideanSpace.single i 1) +
          (ρ s x * u s x i) * fderiv ℝ (fun y ↦ deriv (fun τ ↦ Φ τ y) s) x
            (EuclideanSpace.single i 1)) s := fun i ↦ by
      have hru : HasDerivAt (fun τ ↦ ρ τ x * u τ x i) (deriv (fun τ ↦ ρ τ x * u τ x i) s) s :=
        ((contDiffOn_Ico_hasFDerivAt (hmom_c i)).1 s hs0T x).differentiableAt.hasDerivAt
      have hp_eq : fderiv ℝ (fun y ↦ (1 / γ) * (ρ s y) ^ γ) x =
          fderiv ℝ (fun y ↦ ((ρ s y) ^ γ - 1) / γ) x := by
        have hfun : (fun y ↦ (1 / γ) * (ρ s y) ^ γ) =
            fun y ↦ ((ρ s y) ^ γ - 1) / γ + 1 / γ := by
          ext y; field_simp [hγ0]; ring
        have hd : DifferentiableAt ℝ (fun y ↦ ((ρ s y) ^ γ - 1) / γ) x :=
          (contDiffOn_Ico_slice_space hp_c hsIco).differentiable one_ne_zero x
        rw [hfun]; exact (hd.hasFDerivAt.add_const (1 / γ)).fderiv
      have hderiv_eq : deriv (fun τ ↦ ρ τ x * u τ x i) s =
          -(∑ j : Fin n, fderiv ℝ (fun y ↦ ρ s y * u s y i * u s y j) x
            (EuclideanSpace.single j 1) +
            fderiv ℝ (fun y ↦ ((ρ s y) ^ γ - 1) / γ) x (EuclideanSpace.single i 1) +
            eulerDampingCoeff μ lam s * (ρ s x * u s x i)) := by
        have hm := hmom s hs0T x i
        rw [hp_eq, ← eulerDampingCoeff_def] at hm; linarith
      rw [hderiv_eq] at hru
      exact hru.mul (phi_hasDerivAt_fderiv_time hΦ s x _)
    have hJeq : (fun τ ↦ J τ x) = ∑ i : Fin n,
        fun τ ↦ ρ τ x * u τ x i * fderiv ℝ (Φ τ) x (EuclideanSpace.single i 1) := by
      ext τ; simp [J]
    rw [hJeq]
    refine (HasDerivAt.sum fun i _ ↦ hterm i).congr_deriv ?_
    dsimp only [J', A, B]
    have hdamp : ∑ i : Fin n, eulerDampingCoeff μ lam s * (ρ s x * u s x i) *
        fderiv ℝ (Φ s) x (EuclideanSpace.single i 1) =
        eulerDampingCoeff μ lam s * ∑ i : Fin n, ρ s x * u s x i *
          fderiv ℝ (Φ s) x (EuclideanSpace.single i 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [neg_mul, add_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [hdamp]; ring
  have hJ'_cont : ContinuousOn (Function.uncurry J') (Icc 0 t ×ˢ univ) := by
    rw [show Function.uncurry J' = Function.uncurry A - Function.uncurry B from rfl]
    exact hA_cont.sub hB_cont
  have hftc := integral_eq_sub_of_spatial_hasDerivAt ht_pos.le hJ_cont hJ'_cont
    hJ_van (fun s hs x hx ↦ by simp [J', hA_van s hs x hx, hB_van s hs x hx]) hJ_der
  rw [show (∫ s in (0 : ℝ)..t, ∫ x, J' s x) =
      (∫ s in (0 : ℝ)..t, ∫ x, A s x) - (∫ s in (0 : ℝ)..t, ∫ x, B s x) from
    spaceTime_integral_sub ht_pos.le hA_cont hB_cont hA_van hB_van] at hftc
  have h0eq : ∫ x, J 0 x = ε * (∫ x, ∑ i : Fin n,
      (1 + ε * ρ₀ x) * u₀ x i * fderiv ℝ (Φ 0) x (EuclideanSpace.single i 1)) := hinit_id
  rw [h0eq] at hftc
  dsimp only [J, A, B] at hftc
  linarith

/-- **Spatial mass equation integration by parts (`\eqref{eq:rho-u-nablaphi}`)**: for
$t \in (0, T)$ and a $C^1$ spatially compactly supported test slice $\Phi(t, \cdot)$,
$\int_{\mathbb{R}^n} \rho u \cdot \nabla\Phi \, dx = \int_{\mathbb{R}^n} (\rho - 1)_t \Phi \, dx$.
-/
theorem dampedEuler_mass_space_identity {n : ℕ}
    {γ A rhoBar μ lam ε T t : ℝ}
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsol : IsDampedEulerSolution γ A rhoBar μ lam ε T ρ₀ u₀ ρ u)
    (ht : t ∈ Ioo 0 T)
    {Φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ : ContDiff ℝ 1 (Φ t))
    (hsupp : ∃ R_Φ : ℝ, ∀ x, R_Φ < ‖x‖ → Φ t x = 0) :
    (∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n,
        ρ t x * u t x i * fderiv ℝ (Φ t) x (EuclideanSpace.single i 1)) =
      ∫ x : EuclideanSpace ℝ (Fin n), deriv (fun s ↦ ρ s x - 1) t * Φ t x := by
  obtain ⟨_, hρc, huc, _, _, hmass, _, _⟩ := isDampedEulerSolution_iff.mp hsol
  obtain ⟨R_Φ, hR⟩ := hsupp
  have htIco : t ∈ Ico 0 T := Ioo_subset_Ico_self ht
  have hfi : ∀ i : Fin n, ContDiff ℝ 1 (fun y ↦ ρ t y * u t y i) := fun i ↦
    (contDiffOn_Ico_slice_space hρc htIco).mul
      (contDiffOn_Ico_slice_space (contDiffOn_Ico_eucl_coord huc i) htIco)
  have hibp := (sum_integral_mul_fderiv_eq_neg R_Φ hfi (fun _ ↦ hΦ) fun _ ↦ Or.inr hR).1
  rw [hibp, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  rw [← Finset.sum_mul, (hasDerivAt_rho_sub_one_eq ht hρc x).2]
  have hdiv : -(∑ i : Fin n, fderiv ℝ (fun y ↦ ρ t y * u t y i) x (EuclideanSpace.single i 1)) =
      deriv (fun s ↦ ρ s x) t := by linarith [hmass t ht x]
  rw [← neg_mul, hdiv]

/-- **Space-time mass equation against $\Phi_s$ (`\eqref{eq:energy1}`)**: integrating
`\eqref{eq:rho-u-nablaphi}` with $\Phi_s$ in place of $\Phi$ over $[0, t]$ ($t \in [0, T)$). -/
theorem dampedEuler_mass_timeDeriv_identity {n : ℕ}
    {γ A rhoBar μ lam ε T t : ℝ}
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsol : IsDampedEulerSolution γ A rhoBar μ lam ε T ρ₀ u₀ ρ u)
    (ht : t ∈ Ico 0 T)
    {Φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ : ContDiff ℝ 2 (Function.uncurry Φ))
    (hsupp : ∃ R_Φ : ℝ, ∀ s ∈ Icc 0 t, ∀ x, R_Φ < ‖x‖ → Φ s x = 0) :
    (∫ s in (0 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n,
        ρ s x * u s x i *
          fderiv ℝ (fun y ↦ deriv (fun τ ↦ Φ τ y) s) x (EuclideanSpace.single i 1)) =
      ∫ s in (0 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin n),
        deriv (fun τ ↦ ρ τ x - 1) s * deriv (fun τ ↦ Φ τ x) s := by
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simp
  obtain ⟨R_Φ, hR⟩ := hsupp
  have hdt_van := (time_deriv_vanish_on_Icc ht_pos hΦ hR).1
  refine intervalIntegral.integral_congr_Ioo_of_le ht_pos.le fun s hs ↦ ?_
  let Ψ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun τ y ↦ deriv (fun r ↦ Φ r y) τ
  have hΨ : ContDiff ℝ 1 (Ψ s) :=
    (phi_timeDeriv_contDiff hΦ).comp (contDiff_const.prodMk contDiff_id)
  exact dampedEuler_mass_space_identity hsol ⟨hs.1, hs.2.trans ht.2⟩ hΨ
    ⟨R_Φ, hdt_van s (Ioo_subset_Icc_self hs)⟩

/-- **Space-time mass equation against $d(s)\Phi$ (`\eqref{eq:damping_part}`)**: multiplying
`\eqref{eq:rho-u-nablaphi}` by $d(s)$ and integrating over $[0, t]$ ($t \in [0, T)$). -/
theorem dampedEuler_mass_damping_identity {n : ℕ}
    {γ A rhoBar μ lam ε T t : ℝ}
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsol : IsDampedEulerSolution γ A rhoBar μ lam ε T ρ₀ u₀ ρ u)
    (ht : t ∈ Ico 0 T)
    {Φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ : ContDiff ℝ 1 (Function.uncurry Φ))
    (hsupp : ∃ R_Φ : ℝ, ∀ s ∈ Icc 0 t, ∀ x, R_Φ < ‖x‖ → Φ s x = 0) :
    (∫ s in (0 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin n),
        eulerDampingCoeff μ lam s *
          ∑ i : Fin n, ρ s x * u s x i * fderiv ℝ (Φ s) x (EuclideanSpace.single i 1)) =
      ∫ s in (0 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin n),
        eulerDampingCoeff μ lam s * deriv (fun τ ↦ ρ τ x - 1) s * Φ s x := by
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simp
  obtain ⟨R_Φ, hR⟩ := hsupp
  refine intervalIntegral.integral_congr_Ioo_of_le ht_pos.le fun s hs ↦ ?_
  have hΦs : ContDiff ℝ 1 (Φ s) := hΦ.comp (contDiff_const.prodMk contDiff_id)
  have hsp := dampedEuler_mass_space_identity hsol ⟨hs.1, hs.2.trans ht.2⟩ hΦs
    ⟨R_Φ, hR s (Ioo_subset_Icc_self hs)⟩
  rw [integral_const_mul, hsp, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); ring

/-- **Energy solution formulation (`\eqref{eq:wave-energy}`)**: combining
`\eqref{eq:energy2}`, `\eqref{eq:energy1}`, `\eqref{eq:rho-u-nablaphi}`, and
`\eqref{eq:damping_part}` at $t \in (0, T)$, decomposing the pressure gradient via
$\frac{\rho^\gamma - 1}{\gamma} = (\rho - 1) + R(\rho - 1)$. -/
theorem dampedEuler_wave_energy_formulation {n : ℕ}
    {γ μ lam ε T t : ℝ} (hγ : 1 < γ)
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsol : IsDampedEulerSolution γ (1 / γ) 1 μ lam ε T ρ₀ u₀ ρ u)
    (ht : t ∈ Ioo 0 T)
    {Φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ : ContDiff ℝ 2 (Function.uncurry Φ))
    (hsupp : ∃ R_Φ : ℝ, ∀ s ∈ Icc 0 t, ∀ x, R_Φ < ‖x‖ → Φ s x = 0) :
    (∫ x : EuclideanSpace ℝ (Fin n), deriv (fun s ↦ ρ s x - 1) t * Φ t x) -
      (∫ s in (0 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin n),
        deriv (fun τ ↦ ρ τ x - 1) s * deriv (fun τ ↦ Φ τ x) s) +
      (∫ s in (0 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n,
        fderiv ℝ (fun y ↦ ρ s y - 1) x (EuclideanSpace.single i 1) *
          fderiv ℝ (Φ s) x (EuclideanSpace.single i 1)) +
      (∫ s in (0 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin n),
        eulerDampingCoeff μ lam s * deriv (fun τ ↦ ρ τ x - 1) s * Φ s x) =
    -(ε * ∫ x : EuclideanSpace ℝ (Fin n),
        (∑ i : Fin n, fderiv ℝ (fun y ↦ (1 + ε * ρ₀ y) * u₀ y i) x
          (EuclideanSpace.single i 1)) * Φ 0 x) -
      (∫ s in (0 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n,
        (∑ j : Fin n, fderiv ℝ (fun y ↦ ρ s y * u s y i * u s y j) x
          (EuclideanSpace.single j 1)) * fderiv ℝ (Φ s) x (EuclideanSpace.single i 1)) -
      (∫ s in (0 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n,
        fderiv ℝ (fun y ↦ eulerPressureRem γ (ρ s y - 1)) x (EuclideanSpace.single i 1) *
          fderiv ℝ (Φ s) x (EuclideanSpace.single i 1)) := by
  obtain ⟨_, hρc, huc, hρpos, _, _, _, _⟩ := isDampedEulerSolution_iff.mp hsol
  obtain ⟨R_Φ, hR⟩ := hsupp
  have htIco : t ∈ Ico 0 T := Ioo_subset_Ico_self ht
  have hIcc_sub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hsub_prod : Icc 0 t ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ico 0 T ×ˢ univ :=
    prod_mono hIcc_sub Subset.rfl
  have hm := dampedEuler_momentum_energy_identity hγ hsol htIco hΦ ⟨R_Φ, hR⟩
  have hdt_van := time_deriv_vanish_on_Icc ht.1 hΦ hR
  have hΦx_van : ∀ s ∈ Icc 0 t, ∀ x, R_Φ < ‖x‖ → fderiv ℝ (Φ s) x = 0 := fun s hs x hx ↦
    fderiv_eq_zero_of_vanish_outside R_Φ (hR s hs) hx
  obtain ⟨hmom_c, hfl_c⟩ := contDiffOn_Ico_mom_flux hρc huc
  have hρ1_c : ContDiffOn ℝ 1 (Function.uncurry fun s y ↦ ρ s y - 1) (Ico 0 T ×ˢ univ) :=
    hρc.sub contDiffOn_const
  have hR_c := contDiffOn_Ico_eulerPressureRem (γ := γ) hρc hρpos
  let L₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s x ↦
    ∑ i : Fin n, ρ s x * u s x i *
      fderiv ℝ (fun y ↦ deriv (fun τ ↦ Φ τ y) s) x (EuclideanSpace.single i 1)
  let L₂ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s x ↦
    eulerDampingCoeff μ lam s *
      ∑ i : Fin n, ρ s x * u s x i * fderiv ℝ (Φ s) x (EuclideanSpace.single i 1)
  have hL₁_c : ContinuousOn (Function.uncurry L₁) (Icc 0 t ×ˢ univ) :=
    continuousOn_finsetSum _ fun i _ ↦ (((hmom_c i).continuousOn.mono hsub_prod).mul
      (phi_timeDeriv_fderiv_continuous hΦ _).continuousOn)
  have hL₂_c : ContinuousOn (Function.uncurry L₂) (Icc 0 t ×ˢ univ) :=
    (continuousOn_eulerDampingCoeff_fst μ lam t).mul
      (continuousOn_finsetSum _ fun i _ ↦ (((hmom_c i).continuousOn.mono hsub_prod).mul
        (phi_fderiv_continuous hΦ _).continuousOn))
  have hL₁_van : ∀ s ∈ Icc 0 t, ∀ x, R_Φ < ‖x‖ → L₁ s x = 0 := fun s hs x hx ↦
    Finset.sum_eq_zero fun i _ ↦ by simp [hdt_van.2.2 s hs x hx]
  have hL₂_van : ∀ s ∈ Icc 0 t, ∀ x, R_Φ < ‖x‖ → L₂ s x = 0 := fun s hs x hx ↦ by
    simp [L₂, hΦx_van s hs x hx]
  have hL_split := spaceTime_integral_sub ht.1.le hL₁_c hL₂_c hL₁_van hL₂_van
  let R₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s x ↦ ∑ i : Fin n,
    (∑ j : Fin n, fderiv ℝ (fun y ↦ ρ s y * u s y i * u s y j) x (EuclideanSpace.single j 1)) *
      fderiv ℝ (Φ s) x (EuclideanSpace.single i 1)
  let R₂ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s x ↦ ∑ i : Fin n,
    fderiv ℝ (fun y ↦ ρ s y - 1) x (EuclideanSpace.single i 1) *
      fderiv ℝ (Φ s) x (EuclideanSpace.single i 1)
  let R₃ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s x ↦ ∑ i : Fin n,
    fderiv ℝ (fun y ↦ eulerPressureRem γ (ρ s y - 1)) x (EuclideanSpace.single i 1) *
      fderiv ℝ (Φ s) x (EuclideanSpace.single i 1)
  have hR₁_c : ContinuousOn (Function.uncurry R₁) (Icc 0 t ×ˢ univ) :=
    continuousOn_finsetSum _ fun i _ ↦ (continuousOn_finsetSum _ fun j _ ↦
      (contDiffOn_Ico_continuousOn_fderiv_slice (hfl_c i j) _).mono hsub_prod).mul
      (phi_fderiv_continuous hΦ _).continuousOn
  have hR₂_c : ContinuousOn (Function.uncurry R₂) (Icc 0 t ×ˢ univ) :=
    continuousOn_finsetSum _ fun i _ ↦
      ((contDiffOn_Ico_continuousOn_fderiv_slice hρ1_c _).mono hsub_prod).mul
      (phi_fderiv_continuous hΦ _).continuousOn
  have hR₃_c : ContinuousOn (Function.uncurry R₃) (Icc 0 t ×ˢ univ) :=
    continuousOn_finsetSum _ fun i _ ↦
      ((contDiffOn_Ico_continuousOn_fderiv_slice hR_c _).mono hsub_prod).mul
      (phi_fderiv_continuous hΦ _).continuousOn
  have hR₁_van : ∀ s ∈ Icc 0 t, ∀ x, R_Φ < ‖x‖ → R₁ s x = 0 := fun s hs x hx ↦
    Finset.sum_eq_zero fun i _ ↦ by simp [hΦx_van s hs x hx]
  have hR₂_van : ∀ s ∈ Icc 0 t, ∀ x, R_Φ < ‖x‖ → R₂ s x = 0 := fun s hs x hx ↦
    Finset.sum_eq_zero fun i _ ↦ by simp [hΦx_van s hs x hx]
  have hR₃_van : ∀ s ∈ Icc 0 t, ∀ x, R_Φ < ‖x‖ → R₃ s x = 0 := fun s hs x hx ↦
    Finset.sum_eq_zero fun i _ ↦ by simp [hΦx_van s hs x hx]
  have hR_eq : ∀ s ∈ Icc 0 t, ∀ x,
      (∑ i : Fin n, ((∑ j : Fin n, fderiv ℝ (fun y ↦ ρ s y * u s y i * u s y j) x
          (EuclideanSpace.single j 1)) +
        fderiv ℝ (fun y ↦ ((ρ s y) ^ γ - 1) / γ) x (EuclideanSpace.single i 1)) *
        fderiv ℝ (Φ s) x (EuclideanSpace.single i 1)) = R₁ s x + (R₂ s x + R₃ s x) := by
    intro s hs x
    have hfp : ∀ i, fderiv ℝ (fun y ↦ ((ρ s y) ^ γ - 1) / γ) x (EuclideanSpace.single i 1) =
        fderiv ℝ (fun y ↦ ρ s y - 1) x (EuclideanSpace.single i 1) +
        fderiv ℝ (fun y ↦ eulerPressureRem γ (ρ s y - 1)) x (EuclideanSpace.single i 1) := by
      intro i
      have hfun : (fun y ↦ ((ρ s y) ^ γ - 1) / γ) =
          (fun y ↦ ρ s y - 1) + (fun y ↦ eulerPressureRem γ (ρ s y - 1)) := by
        ext y; dsimp only [Pi.add_apply]; rw [eulerPressureRem_def]; ring_nf
      have hsIco := hIcc_sub hs
      have hd1 := (contDiffOn_Ico_slice_space hρ1_c hsIco).differentiable one_ne_zero x
      have hd2 := (contDiffOn_Ico_slice_space hR_c hsIco).differentiable one_ne_zero x
      rw [hfun, (hd1.hasFDerivAt.add hd2.hasFDerivAt).fderiv]; rfl
    dsimp only [R₁, R₂, R₃]
    simp_rw [hfp, add_mul, Finset.sum_add_distrib]
  have hR₂₃_c : ContinuousOn (Function.uncurry fun s x ↦ R₂ s x + R₃ s x) (Icc 0 t ×ˢ univ) := by
    rw [show (Function.uncurry fun s x ↦ R₂ s x + R₃ s x) =
      Function.uncurry R₂ + Function.uncurry R₃ from rfl]
    exact hR₂_c.add hR₃_c
  have hR₂₃_van : ∀ s ∈ Icc 0 t, ∀ x, R_Φ < ‖x‖ → R₂ s x + R₃ s x = 0 := fun s hs x hx ↦ by
    simp [hR₂_van s hs x hx, hR₃_van s hs x hx]
  have hR_split : (∫ s in (0 : ℝ)..t, ∫ x, ∑ i : Fin n,
      ((∑ j : Fin n, fderiv ℝ (fun y ↦ ρ s y * u s y i * u s y j) x
          (EuclideanSpace.single j 1)) +
        fderiv ℝ (fun y ↦ ((ρ s y) ^ γ - 1) / γ) x (EuclideanSpace.single i 1)) *
        fderiv ℝ (Φ s) x (EuclideanSpace.single i 1)) =
      (∫ s in (0 : ℝ)..t, ∫ x, R₁ s x) +
        ((∫ s in (0 : ℝ)..t, ∫ x, R₂ s x) + (∫ s in (0 : ℝ)..t, ∫ x, R₃ s x)) := by
    rw [intervalIntegral.integral_congr fun s hs ↦
      integral_congr_ae (ae_of_all _ fun x ↦ hR_eq s (uIcc_of_le ht.1.le ▸ hs) x)]
    exact (spaceTime_integral_add ht.1.le hR₁_c hR₂₃_c hR₁_van hR₂₃_van).trans
      (congrArg _ (spaceTime_integral_add ht.1.le hR₂_c hR₃_c hR₂_van hR₃_van))
  have hms := dampedEuler_mass_space_identity hsol ht
    ((phi_slice_contDiff hΦ t).of_le one_le_two) ⟨R_Φ, hR t (right_mem_Icc.mpr ht.1.le)⟩
  have hmt := dampedEuler_mass_timeDeriv_identity hsol htIco hΦ ⟨R_Φ, hR⟩
  have hmd := dampedEuler_mass_damping_identity hsol htIco (hΦ.of_le one_le_two) ⟨R_Φ, hR⟩
  have hibp0 := initial_momentum_ibp hsol ((phi_slice_contDiff hΦ 0).of_le one_le_two)
    (hR 0 (left_mem_Icc.mpr ht.1.le))
  have hL_eq : (∫ s in (0 : ℝ)..t, ∫ x,
      ((∑ i, ρ s x * u s x i *
          fderiv ℝ (fun y ↦ deriv (fun τ ↦ Φ τ y) s) x (EuclideanSpace.single i 1)) -
        eulerDampingCoeff μ lam s *
          ∑ i, ρ s x * u s x i * fderiv ℝ (Φ s) x (EuclideanSpace.single i 1))) =
      (∫ s in (0 : ℝ)..t, ∫ x, L₁ s x) - (∫ s in (0 : ℝ)..t, ∫ x, L₂ s x) := hL_split
  rw [hL_eq, hR_split, hms, hibp0] at hm
  have hmt' : (∫ s in (0 : ℝ)..t, ∫ x, L₁ s x) = _ := hmt
  have hmd' : (∫ s in (0 : ℝ)..t, ∫ x, L₂ s x) = _ := hmd
  rw [hmt', hmd'] at hm
  dsimp only [R₁, R₂, R₃] at hm
  linarith

/-- **Spatially integrated-by-parts energy formulation (`\eqref{eq:wave-energy}`)**: rewriting all
spatial gradient inner products against $\nabla\Phi$ in `dampedEuler_wave_energy_formulation`
using $\Delta\Phi$ and $\nabla^2\Phi$. -/
theorem dampedEuler_wave_energy_formulation_laplacian {n : ℕ}
    {γ μ lam ε T t : ℝ} (hγ : 1 < γ)
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsol : IsDampedEulerSolution γ (1 / γ) 1 μ lam ε T ρ₀ u₀ ρ u)
    (ht : t ∈ Ioo 0 T)
    {Φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ : ContDiff ℝ 2 (Function.uncurry Φ))
    (hsupp : ∃ R_Φ : ℝ, ∀ s ∈ Icc 0 t, ∀ x, R_Φ < ‖x‖ → Φ s x = 0) :
    (∫ x : EuclideanSpace ℝ (Fin n), deriv (fun s ↦ ρ s x - 1) t * Φ t x) -
      (∫ s in (0 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin n),
        deriv (fun τ ↦ ρ τ x - 1) s * deriv (fun τ ↦ Φ τ x) s) -
      (∫ s in (0 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin n), (ρ s x - 1) * Δ (Φ s) x) +
      (∫ s in (0 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin n),
        eulerDampingCoeff μ lam s * deriv (fun τ ↦ ρ τ x - 1) s * Φ s x) =
    -(ε * (∫ x : EuclideanSpace ℝ (Fin n),
        (∑ i : Fin n, fderiv ℝ (fun y ↦ (1 + ε * ρ₀ y) * u₀ y i) x
          (EuclideanSpace.single i 1)) * Φ 0 x)) +
      (∫ s in (0 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n, ∑ j : Fin n,
        ρ s x * u s x i * u s x j *
          fderiv ℝ (fun y ↦ fderiv ℝ (Φ s) y (EuclideanSpace.single j 1)) x
            (EuclideanSpace.single i 1)) +
      (∫ s in (0 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin n),
        eulerPressureRem γ (ρ s x - 1) * Δ (Φ s) x) := by
  obtain ⟨_, hρc, huc, hρpos, _, _, _, _⟩ := isDampedEulerSolution_iff.mp hsol
  obtain ⟨R_Φ, hR⟩ := hsupp
  have hwe := dampedEuler_wave_energy_formulation hγ hsol ht hΦ ⟨R_Φ, hR⟩
  have hIcc_sub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hρ1_c : ContDiffOn ℝ 1 (Function.uncurry fun s y ↦ ρ s y - 1) (Ico 0 T ×ˢ univ) :=
    hρc.sub contDiffOn_const
  have hR_c := contDiffOn_Ico_eulerPressureRem (γ := γ) hρc hρpos
  obtain ⟨_, hfl_c⟩ := contDiffOn_Ico_mom_flux hρc huc
  have h1 : (∫ s in (0 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n,
      fderiv ℝ (fun y ↦ ρ s y - 1) x (EuclideanSpace.single i 1) *
        fderiv ℝ (Φ s) x (EuclideanSpace.single i 1)) =
      -∫ s in (0 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin n), (ρ s x - 1) * Δ (Φ s) x := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hsIcc : s ∈ Icc 0 t := uIcc_of_le ht.1.le ▸ hs
    exact integral_grad_mul_grad_eq_neg_mul_laplacian R_Φ
      (contDiffOn_Ico_slice_space hρ1_c (hIcc_sub hsIcc)) (phi_slice_contDiff hΦ s) (hR s hsIcc)
  have h2 : (∫ s in (0 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n,
      (∑ j : Fin n, fderiv ℝ (fun y ↦ ρ s y * u s y i * u s y j) x
        (EuclideanSpace.single j 1)) * fderiv ℝ (Φ s) x (EuclideanSpace.single i 1)) =
      -∫ s in (0 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n, ∑ j : Fin n,
        ρ s x * u s x i * u s x j *
          fderiv ℝ (fun y ↦ fderiv ℝ (Φ s) y (EuclideanSpace.single j 1)) x
            (EuclideanSpace.single i 1) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hsIcc : s ∈ Icc 0 t := uIcc_of_le ht.1.le ▸ hs
    exact integral_div_tensor_mul_grad_eq_neg_trace_hessian R_Φ
      (fun i j ↦ contDiffOn_Ico_slice_space (hfl_c i j) (hIcc_sub hsIcc))
      (phi_slice_contDiff hΦ s) (hR s hsIcc)
  have h3 : (∫ s in (0 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n,
      fderiv ℝ (fun y ↦ eulerPressureRem γ (ρ s y - 1)) x (EuclideanSpace.single i 1) *
        fderiv ℝ (Φ s) x (EuclideanSpace.single i 1)) =
      -∫ s in (0 : ℝ)..t, ∫ x : EuclideanSpace ℝ (Fin n),
        eulerPressureRem γ (ρ s x - 1) * Δ (Φ s) x := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hsIcc : s ∈ Icc 0 t := uIcc_of_le ht.1.le ▸ hs
    exact integral_grad_mul_grad_eq_neg_mul_laplacian R_Φ
      (contDiffOn_Ico_slice_space hR_c (hIcc_sub hsIcc)) (phi_slice_contDiff hΦ s) (hR s hsIcc)
  rw [h1, h2, h3] at hwe; linarith

private lemma dampedEuler_initial_weak_comb {n : ℕ} {γ A μ lam ε T R_Φ : ℝ}
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsol : IsDampedEulerSolution γ A 1 μ lam ε T ρ₀ u₀ ρ u)
    {Φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ : ContDiff ℝ 2 (Function.uncurry Φ))
    (hsupp0 : ∀ x, R_Φ < ‖x‖ → Φ 0 x = 0)
    (hdt0 : ∀ x, R_Φ < ‖x‖ → deriv (fun τ ↦ Φ τ x) 0 = 0) :
    (∫ x : EuclideanSpace ℝ (Fin n), (ρ 0 x - 1) * (eulerDampingCoeff μ lam 0 * Φ 0 x)) -
      (∫ x : EuclideanSpace ℝ (Fin n), (ρ 0 x - 1) * deriv (fun τ ↦ Φ τ x) 0) +
      ε * (∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n,
        (1 + ε * ρ₀ x) * u₀ x i * fderiv ℝ (Φ 0) x (EuclideanSpace.single i 1)) =
    ε * (∫ x : EuclideanSpace ℝ (Fin n),
      (eulerDampingCoeff μ lam 0 * ρ₀ x * Φ 0 x +
        (∑ i : Fin n, (1 + ε * ρ₀ x) * u₀ x i *
          fderiv ℝ (Φ 0) x (EuclideanSpace.single i 1)) -
        ρ₀ x * deriv (fun τ ↦ Φ τ x) 0)) := by
  obtain ⟨hT, hρc, huc, _, _, _, _, hinit⟩ := isDampedEulerSolution_iff.mp hsol
  by_cases hε : ε = 0
  · have h0 : ∀ x, ρ 0 x - 1 = 0 := fun x ↦ by rw [(hinit x).2, hε, zero_mul, add_zero, sub_self]
    simp [h0, hε]
  have h0 : (0 : ℝ) ∈ Ico 0 T := left_mem_Ico.mpr hT
  have hρ₀_c : Continuous ρ₀ := by
    have heq : ρ₀ = fun x ↦ ε⁻¹ * (ρ 0 x - 1) := by
      ext x; rw [(hinit x).2]; field_simp [hε]; ring
    rw [heq]; exact continuous_const.mul ((contDiffOn_Ico_slice_space hρc h0).continuous.sub
      continuous_const)
  have hmom₀_c : Continuous fun x ↦ ∑ i : Fin n,
      (1 + ε * ρ₀ x) * u₀ x i * fderiv ℝ (Φ 0) x (EuclideanSpace.single i 1) := by
    have heq : (fun x ↦ ∑ i : Fin n,
        (1 + ε * ρ₀ x) * u₀ x i * fderiv ℝ (Φ 0) x (EuclideanSpace.single i 1)) =
        fun x ↦ ε⁻¹ * ∑ i : Fin n, ρ 0 x * u 0 x i *
          fderiv ℝ (Φ 0) x (EuclideanSpace.single i 1) := by
      ext x; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      obtain ⟨hu0, hρ0⟩ := hinit x; rw [hρ0, hu0]; simp [smul_eq_mul]; field_simp [hε]
    rw [heq]; exact continuous_const.mul (continuous_finsetSum _ fun i _ ↦
      (((contDiffOn_Ico_slice_space hρc h0).continuous.mul
        (contDiffOn_Ico_slice_space (contDiffOn_Ico_eucl_coord huc i) h0).continuous).mul
        (((phi_slice_contDiff hΦ 0).continuous_fderiv two_ne_zero).clm_apply continuous_const)))
  have hΦt_c : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ deriv (fun τ ↦ Φ τ x) 0 :=
    (phi_timeDeriv_contDiff hΦ).continuous.comp (continuous_const.prodMk continuous_id)
  have iA : Integrable (fun x ↦ eulerDampingCoeff μ lam 0 * ρ₀ x * Φ 0 x) volume :=
    integrable_of_vanish_outside_closedBall R_Φ
      ((continuous_const.mul hρ₀_c).mul (phi_slice_contDiff hΦ 0).continuous)
      fun x hx ↦ by simp [hsupp0 x hx]
  have iB : Integrable (fun x ↦ ∑ i : Fin n, (1 + ε * ρ₀ x) * u₀ x i *
      fderiv ℝ (Φ 0) x (EuclideanSpace.single i 1)) volume :=
    integrable_of_vanish_outside_closedBall R_Φ hmom₀_c fun x hx ↦
      Finset.sum_eq_zero fun i _ ↦ by
        simp [fderiv_eq_zero_of_vanish_outside R_Φ hsupp0 hx]
  have iC : Integrable (fun x ↦ ρ₀ x * deriv (fun τ ↦ Φ τ x) 0) volume :=
    integrable_of_vanish_outside_closedBall R_Φ (hρ₀_c.mul hΦt_c)
      fun x hx ↦ by simp [hdt0 x hx]
  have hK₂_eq : (∫ x, (ρ 0 x - 1) * (eulerDampingCoeff μ lam 0 * Φ 0 x)) =
      ε * ∫ x, eulerDampingCoeff μ lam 0 * ρ₀ x * Φ 0 x := by
    rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [(hinit x).2]; ring
  have hK₁_eq : (∫ x, (ρ 0 x - 1) * deriv (fun τ ↦ Φ τ x) 0) =
      ε * ∫ x, ρ₀ x * deriv (fun τ ↦ Φ τ x) 0 := by
    rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [(hinit x).2]; ring
  have hRHS : (∫ x, (eulerDampingCoeff μ lam 0 * ρ₀ x * Φ 0 x +
        (∑ i : Fin n, (1 + ε * ρ₀ x) * u₀ x i *
          fderiv ℝ (Φ 0) x (EuclideanSpace.single i 1)) -
        ρ₀ x * deriv (fun τ ↦ Φ τ x) 0)) =
      (∫ x, eulerDampingCoeff μ lam 0 * ρ₀ x * Φ 0 x) +
        (∫ x, ∑ i : Fin n, (1 + ε * ρ₀ x) * u₀ x i *
          fderiv ℝ (Φ 0) x (EuclideanSpace.single i 1)) -
        (∫ x, ρ₀ x * deriv (fun τ ↦ Φ τ x) 0) :=
    (integral_sub (iA.add iB) iC).trans (congrArg (· - _) (integral_add iA iB))
  rw [hK₂_eq, hK₁_eq, hRHS]; ring

private lemma dampedEuler_time_ibp_zero_top {n : ℕ} {t₀ : ℝ} (R_Φ : ℝ) (ht₀_pos : 0 < t₀)
    {ρ_sub divM g g' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hρ_c : ContinuousOn (Function.uncurry ρ_sub) (Icc 0 t₀ ×ˢ univ))
    (hdiv_c : ContinuousOn (Function.uncurry divM) (Icc 0 t₀ ×ˢ univ))
    (hg_c : ContinuousOn (Function.uncurry g) (Icc 0 t₀ ×ˢ univ))
    (hg'_c : ContinuousOn (Function.uncurry g') (Icc 0 t₀ ×ˢ univ))
    (hg_van : ∀ s ∈ Icc 0 t₀, ∀ x, R_Φ < ‖x‖ → g s x = 0)
    (hg'_van : ∀ s ∈ Icc 0 t₀, ∀ x, R_Φ < ‖x‖ → g' s x = 0)
    (hgt₀ : ∀ x, g t₀ x = 0)
    (hρ_d : ∀ s ∈ Ioo 0 t₀, ∀ x, HasDerivAt (fun τ ↦ ρ_sub τ x) (divM s x) s)
    (hg_d : ∀ s ∈ Ioo 0 t₀, ∀ x, HasDerivAt (fun τ ↦ g τ x) (g' s x) s) :
    (∫ s in (0 : ℝ)..t₀, ∫ x, divM s x * g s x) +
      (∫ s in (0 : ℝ)..t₀, ∫ x, ρ_sub s x * g' s x) =
    -∫ x, ρ_sub 0 x * g 0 x := by
  let K : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s x ↦ ρ_sub s x * g s x
  let W₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s x ↦ divM s x * g s x
  let W₂ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s x ↦ ρ_sub s x * g' s x
  let K' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s x ↦ W₁ s x + W₂ s x
  have hK_c : ContinuousOn (Function.uncurry K) (Icc 0 t₀ ×ˢ univ) := hρ_c.mul hg_c
  have hW₁_c : ContinuousOn (Function.uncurry W₁) (Icc 0 t₀ ×ˢ univ) := hdiv_c.mul hg_c
  have hW₂_c : ContinuousOn (Function.uncurry W₂) (Icc 0 t₀ ×ˢ univ) := hρ_c.mul hg'_c
  have hK'_c : ContinuousOn (Function.uncurry K') (Icc 0 t₀ ×ˢ univ) := by
    rw [show Function.uncurry K' = Function.uncurry W₁ + Function.uncurry W₂ from rfl]
    exact hW₁_c.add hW₂_c
  have hK_van : ∀ s ∈ Icc 0 t₀, ∀ x, R_Φ < ‖x‖ → K s x = 0 := fun s hs x hx ↦ by
    simp [K, hg_van s hs x hx]
  have hW₁_van : ∀ s ∈ Icc 0 t₀, ∀ x, R_Φ < ‖x‖ → W₁ s x = 0 := fun s hs x hx ↦ by
    simp [W₁, hg_van s hs x hx]
  have hW₂_van : ∀ s ∈ Icc 0 t₀, ∀ x, R_Φ < ‖x‖ → W₂ s x = 0 := fun s hs x hx ↦ by
    simp [W₂, hg'_van s hs x hx]
  have hibp := integral_eq_sub_of_spatial_hasDerivAt (R_sp := R_Φ) ht₀_pos.le hK_c hK'_c
    hK_van (fun s hs x hx ↦ by simp [K', hW₁_van s hs x hx, hW₂_van s hs x hx])
    (fun s hs x ↦ (hρ_d s hs x).mul (hg_d s hs x))
  have hKt₀ : ∫ x : EuclideanSpace ℝ (Fin n), K t₀ x = 0 := by simp [K, hgt₀]
  rw [show (∫ s in (0 : ℝ)..t₀, ∫ x, K' s x) =
      (∫ s in (0 : ℝ)..t₀, ∫ x, W₁ s x) + (∫ s in (0 : ℝ)..t₀, ∫ x, W₂ s x) from
    spaceTime_integral_add ht₀_pos.le hW₁_c hW₂_c hW₁_van hW₂_van, hKt₀, zero_sub] at hibp
  exact hibp

/-- **Weak damped wave formulation (`\eqref{eq:wave-weak}`)**: integrating by parts in space and
time in `\eqref{eq:wave-energy}` for a $C^2$ test function $\Phi$ compactly supported in
$[0, T) \times \mathbb{R}^n$. -/
theorem dampedEuler_wave_weak_formulation {n : ℕ}
    {γ μ lam ε T : ℝ} (hγ : 1 < γ)
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsol : IsDampedEulerSolution γ (1 / γ) 1 μ lam ε T ρ₀ u₀ ρ u)
    {Φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ : ContDiff ℝ 2 (Function.uncurry Φ))
    (hsupp : ∃ T₁ ∈ Ioo 0 T, ∃ R_Φ : ℝ, ∀ s ∈ Ico 0 T, ∀ x,
      (T₁ ≤ s ∨ R_Φ < ‖x‖) → Φ s x = 0) :
    (∫ t in (0 : ℝ)..T, ∫ x : EuclideanSpace ℝ (Fin n), (ρ t x - 1) *
        (deriv (fun τ ↦ deriv (fun σ ↦ Φ σ x) τ) t - Δ (Φ t) x -
          eulerDampingCoeff μ lam t * deriv (fun τ ↦ Φ τ x) t -
          deriv (eulerDampingCoeff μ lam) t * Φ t x)) =
    ε * (∫ x : EuclideanSpace ℝ (Fin n),
        (eulerDampingCoeff μ lam 0 * ρ₀ x * Φ 0 x +
          (∑ i : Fin n, (1 + ε * ρ₀ x) * u₀ x i *
            fderiv ℝ (Φ 0) x (EuclideanSpace.single i 1)) -
          ρ₀ x * deriv (fun τ ↦ Φ τ x) 0)) +
      (∫ t in (0 : ℝ)..T, ∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n, ∑ j : Fin n,
        ρ t x * u t x i * u t x j *
          fderiv ℝ (fun y ↦ fderiv ℝ (Φ t) y (EuclideanSpace.single j 1)) x
            (EuclideanSpace.single i 1)) +
      (∫ t in (0 : ℝ)..T, ∫ x : EuclideanSpace ℝ (Fin n),
        eulerPressureRem γ (ρ t x - 1) * Δ (Φ t) x) := by
  obtain ⟨_, hρc, huc, hρpos, _, hmass, _, _⟩ := isDampedEulerSolution_iff.mp hsol
  obtain ⟨T₁, hT₁, R_Φ, hR⟩ := hsupp
  let t₀ : ℝ := (T₁ + T) / 2
  have hT₁t₀ : T₁ < t₀ := by dsimp [t₀]; linarith [hT₁.2]
  have ht₀T : t₀ < T := by dsimp [t₀]; linarith [hT₁.2]
  have ht₀_pos : 0 < t₀ := hT₁.1.trans hT₁t₀
  have ht₀ : t₀ ∈ Ioo 0 T := ⟨ht₀_pos, ht₀T⟩
  have hIcc_sub : Icc 0 t₀ ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht₀T⟩
  have hsub_prod : Icc 0 t₀ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))) ⊆ Ico 0 T ×ˢ univ :=
    prod_mono hIcc_sub Subset.rfl
  have hsupp_t₀ : ∀ s ∈ Icc 0 t₀, ∀ x, R_Φ < ‖x‖ → Φ s x = 0 := fun s hs x hx ↦
    hR s (hIcc_sub hs) x (Or.inr hx)
  have hvan_tail := vanish_on_Ioo_of_ge hΦ (fun s hs x hTs ↦ hR s hs x (Or.inl hTs)) hT₁.1.le
  have ht₀_tail : t₀ ∈ Ioo T₁ T := ⟨hT₁t₀, ht₀T⟩
  have hdt_van := time_deriv_vanish_on_Icc ht₀_pos hΦ hsupp_t₀
  have hwe := dampedEuler_wave_energy_formulation_laplacian hγ hsol ht₀ hΦ ⟨R_Φ, hsupp_t₀⟩
  have htop0 : (∫ x : EuclideanSpace ℝ (Fin n), deriv (fun s ↦ ρ s x - 1) t₀ * Φ t₀ x) = 0 := by
    simp [fun x ↦ (hvan_tail t₀ ht₀_tail x).1]
  have hρ1_c : ContDiffOn ℝ 1 (Function.uncurry fun s y ↦ ρ s y - 1) (Ico 0 T ×ˢ univ) :=
    hρc.sub contDiffOn_const
  obtain ⟨hmom_c, hfl_c⟩ := contDiffOn_Ico_mom_flux hρc huc
  have hR_c := contDiffOn_Ico_eulerPressureRem (γ := γ) hρc hρpos
  let divM : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s x ↦
    -∑ i : Fin n, fderiv ℝ (fun y ↦ ρ s y * u s y i) x (EuclideanSpace.single i 1)
  have hdivM_cont : ContinuousOn (Function.uncurry divM) (Icc 0 t₀ ×ˢ univ) :=
    (continuousOn_finsetSum _ fun i _ ↦
      (contDiffOn_Ico_continuousOn_fderiv_slice (hmom_c i) _).mono hsub_prod).neg
  have hdivM_eq : ∀ s ∈ Ioo 0 t₀, ∀ x, divM s x = deriv (fun τ ↦ ρ τ x - 1) s := fun s hs x ↦ by
    dsimp only [divM]; rw [(hasDerivAt_rho_sub_one_eq ⟨hs.1, hs.2.trans ht₀T⟩ hρc x).2]
    linarith [hmass s ⟨hs.1, hs.2.trans ht₀T⟩ x]
  have hρ_der : ∀ s ∈ Ioo 0 t₀, ∀ x, HasDerivAt (fun τ ↦ ρ τ x - 1) (divM s x) s :=
    fun s hs x ↦ (hasDerivAt_rho_sub_one_eq ⟨hs.1, hs.2.trans ht₀T⟩ hρc x).1.congr_deriv <| by
      rw [← (hasDerivAt_rho_sub_one_eq ⟨hs.1, hs.2.trans ht₀T⟩ hρc x).1.deriv, ← hdivM_eq s hs x]
  have hΦt_c := (phi_timeDeriv_contDiff hΦ).continuous
  have hΦtt_c := (phi_hasDerivAt_second_time hΦ 0 0).2
  have hΔΦ_c := phi_laplacian_continuous hΦ
  have hd_c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      eulerDampingCoeff μ lam p.1) (Icc 0 t₀ ×ˢ univ) :=
    continuousOn_eulerDampingCoeff_fst μ lam t₀
  have hd'_c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      deriv (eulerDampingCoeff μ lam) p.1) (Icc 0 t₀ ×ˢ univ) :=
    continuousOn_deriv_eulerDampingCoeff_fst μ lam t₀
  have hdΦ_c : ContinuousOn (Function.uncurry fun s x ↦ eulerDampingCoeff μ lam s * Φ s x)
      (Icc 0 t₀ ×ˢ univ) := hd_c.mul hΦ.continuous.continuousOn
  have hdΦ'_c : ContinuousOn (Function.uncurry fun s x ↦
      deriv (eulerDampingCoeff μ lam) s * Φ s x +
        eulerDampingCoeff μ lam s * deriv (fun τ ↦ Φ τ x) s) (Icc 0 t₀ ×ˢ univ) :=
    (hd'_c.mul hΦ.continuous.continuousOn).add (hd_c.mul hΦt_c.continuousOn)
  have hibp1 := dampedEuler_time_ibp_zero_top R_Φ ht₀_pos (hρ1_c.continuousOn.mono hsub_prod)
    hdivM_cont hΦt_c.continuousOn
    (by
      have h : (Function.uncurry fun s x ↦ deriv (fun τ ↦ deriv (fun σ ↦ Φ σ x) τ) s) =
          fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ deriv (fun τ ↦ deriv (fun σ ↦ Φ σ p.2) τ) p.1 :=
        rfl
      rw [h]; exact hΦtt_c.continuousOn)
    hdt_van.1 hdt_van.2.1 (fun x ↦ (hvan_tail t₀ ht₀_tail x).2.1) hρ_der
    (fun s _ x ↦ (phi_hasDerivAt_second_time hΦ s x).1)
  have hibp2 := dampedEuler_time_ibp_zero_top R_Φ ht₀_pos (hρ1_c.continuousOn.mono hsub_prod)
    hdivM_cont hdΦ_c hdΦ'_c
    (fun s hs x hx ↦ by simp [hsupp_t₀ s hs x hx])
    (fun s hs x hx ↦ by simp [hsupp_t₀ s hs x hx, hdt_van.1 s hs x hx])
    (fun x ↦ by simp [(hvan_tail t₀ ht₀_tail x).1]) hρ_der fun s hs x ↦ by
      have hd_d := hasDerivAt_eulerDampingCoeff μ lam (by linarith [hs.1] : -1 < s)
      have hΦ_d := (phi_hasDerivAt_time hΦ s x).1.congr_deriv (phi_hasDerivAt_time hΦ s x).2.symm
      have hp := hd_d.mul hΦ_d; rw [← hd_d.deriv] at hp; exact hp
  let W₂ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s x ↦
    (ρ s x - 1) * deriv (fun τ ↦ deriv (fun σ ↦ Φ σ x) τ) s
  let W₄ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s x ↦
    (ρ s x - 1) * (deriv (eulerDampingCoeff μ lam) s * Φ s x +
      eulerDampingCoeff μ lam s * deriv (fun τ ↦ Φ τ x) s)
  let WΔ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s x ↦ (ρ s x - 1) * Δ (Φ s) x
  let L_weak : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦ (ρ t x - 1) *
    (deriv (fun τ ↦ deriv (fun σ ↦ Φ σ x) τ) t - Δ (Φ t) x -
      eulerDampingCoeff μ lam t * deriv (fun τ ↦ Φ τ x) t -
      deriv (eulerDampingCoeff μ lam) t * Φ t x)
  let R_hess : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦ ∑ i : Fin n, ∑ j : Fin n,
    ρ t x * u t x i * u t x j *
      fderiv ℝ (fun y ↦ fderiv ℝ (Φ t) y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single i 1)
  let R_pres : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦
    eulerPressureRem γ (ρ t x - 1) * Δ (Φ t) x
  have hW₂_c : ContinuousOn (Function.uncurry W₂) (Icc 0 t₀ ×ˢ univ) :=
    (hρ1_c.continuousOn.mono hsub_prod).mul hΦtt_c.continuousOn
  have hW₄_c : ContinuousOn (Function.uncurry W₄) (Icc 0 t₀ ×ˢ univ) :=
    (hρ1_c.continuousOn.mono hsub_prod).mul
      ((hd'_c.mul hΦ.continuous.continuousOn).add (hd_c.mul hΦt_c.continuousOn))
  have hWΔ_c : ContinuousOn (Function.uncurry WΔ) (Icc 0 t₀ ×ˢ univ) :=
    (hρ1_c.continuousOn.mono hsub_prod).mul hΔΦ_c.continuousOn
  have hL_c : ContinuousOn (Function.uncurry L_weak) (Icc 0 t₀ ×ˢ univ) :=
    (hρ1_c.continuousOn.mono hsub_prod).mul (((hΦtt_c.continuousOn.sub hΔΦ_c.continuousOn).sub
      (hd_c.mul hΦt_c.continuousOn)).sub (hd'_c.mul hΦ.continuous.continuousOn))
  have hRh_c : ContinuousOn (Function.uncurry R_hess) (Icc 0 t₀ ×ˢ univ) :=
    continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
      ((hfl_c i j).continuousOn.mono hsub_prod).mul
        (phi_second_space_continuous hΦ _ _).continuousOn
  have hRp_c : ContinuousOn (Function.uncurry R_pres) (Icc 0 t₀ ×ˢ univ) :=
    (hR_c.continuousOn.mono hsub_prod).mul hΔΦ_c.continuousOn
  have hW₂_van : ∀ s ∈ Icc 0 t₀, ∀ x, R_Φ < ‖x‖ → W₂ s x = 0 := fun s hs x hx ↦ by
    simp [W₂, hdt_van.2.1 s hs x hx]
  have hW₄_van : ∀ s ∈ Icc 0 t₀, ∀ x, R_Φ < ‖x‖ → W₄ s x = 0 := fun s hs x hx ↦ by
    simp [W₄, hsupp_t₀ s hs x hx, hdt_van.1 s hs x hx]
  have hWΔ_van : ∀ s ∈ Icc 0 t₀, ∀ x, R_Φ < ‖x‖ → WΔ s x = 0 := fun s hs x hx ↦ by
    simp [WΔ, laplacian_eq_zero_of_vanish_outside R_Φ (phi_slice_contDiff hΦ s) (hsupp_t₀ s hs) hx]
  have hL_van : ∀ s ∈ Icc 0 t₀, ∀ x, R_Φ < ‖x‖ → L_weak s x = 0 := fun s hs x hx ↦ by
    simp [L_weak, hsupp_t₀ s hs x hx, hdt_van.1 s hs x hx, hdt_van.2.1 s hs x hx,
      laplacian_eq_zero_of_vanish_outside R_Φ (phi_slice_contDiff hΦ s) (hsupp_t₀ s hs) hx]
  have hRh_van : ∀ s ∈ Icc 0 t₀, ∀ x, R_Φ < ‖x‖ → R_hess s x = 0 := fun s hs x hx ↦
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [fderiv_eq_zero_of_vanish_outside R_Φ
        (fun y hy ↦ by rw [fderiv_eq_zero_of_vanish_outside R_Φ (hsupp_t₀ s hs) hy]; simp) hx]
      simp
  have hRp_van : ∀ s ∈ Icc 0 t₀, ∀ x, R_Φ < ‖x‖ → R_pres s x = 0 := fun s hs x hx ↦ by
    simp [R_pres,
      laplacian_eq_zero_of_vanish_outside R_Φ (phi_slice_contDiff hΦ s) (hsupp_t₀ s hs) hx]
  have hW₂Δ_c : ContinuousOn (Function.uncurry fun s x ↦ W₂ s x - WΔ s x) (Icc 0 t₀ ×ˢ univ) := by
    rw [show (Function.uncurry fun s x ↦ W₂ s x - WΔ s x) =
      Function.uncurry W₂ - Function.uncurry WΔ from rfl]
    exact hW₂_c.sub hWΔ_c
  have hW₂Δ_van : ∀ s ∈ Icc 0 t₀, ∀ x, R_Φ < ‖x‖ → W₂ s x - WΔ s x = 0 := fun s hs x hx ↦ by
    simp [hW₂_van s hs x hx, hWΔ_van s hs x hx]
  have hLHS_t₀ : (∫ s in (0 : ℝ)..t₀, ∫ x, W₂ s x) -
      (∫ s in (0 : ℝ)..t₀, ∫ x, WΔ s x) -
      (∫ s in (0 : ℝ)..t₀, ∫ x, W₄ s x) = ∫ s in (0 : ℝ)..t₀, ∫ x, L_weak s x := by
    rw [← spaceTime_integral_sub ht₀_pos.le hW₂_c hWΔ_c hW₂_van hWΔ_van,
      ← spaceTime_integral_sub ht₀_pos.le hW₂Δ_c hW₄_c hW₂Δ_van hW₄_van]
    exact intervalIntegral.integral_congr fun s _ ↦
      integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only [W₂, WΔ, W₄, L_weak]; ring)
  have hW₁_eq : (∫ s in (0 : ℝ)..t₀, ∫ x, deriv (fun τ ↦ ρ τ x - 1) s *
      deriv (fun τ ↦ Φ τ x) s) = ∫ s in (0 : ℝ)..t₀, ∫ x, divM s x * deriv (fun τ ↦ Φ τ x) s :=
    intervalIntegral.integral_congr_Ioo_of_le ht₀_pos.le fun s hs ↦
      integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hdivM_eq s hs x])
  have hW₃_eq : (∫ s in (0 : ℝ)..t₀, ∫ x, eulerDampingCoeff μ lam s *
      deriv (fun τ ↦ ρ τ x - 1) s * Φ s x) =
      ∫ s in (0 : ℝ)..t₀, ∫ x, divM s x * (eulerDampingCoeff μ lam s * Φ s x) :=
    intervalIntegral.integral_congr_Ioo_of_le ht₀_pos.le fun s hs ↦
      integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [← hdivM_eq s hs x]; ring)
  have hibp0 := initial_momentum_ibp hsol ((phi_slice_contDiff hΦ 0).of_le one_le_two)
    (hsupp_t₀ 0 (left_mem_Icc.mpr ht₀_pos.le))
  have hinit_comb := dampedEuler_initial_weak_comb hsol hΦ
    (hsupp_t₀ 0 (left_mem_Icc.mpr ht₀_pos.le)) (hdt_van.1 0 (left_mem_Icc.mpr ht₀_pos.le))
  have hwt₀ : ∫ s in (0 : ℝ)..t₀, ∫ x, L_weak s x =
      ε * (∫ x, (eulerDampingCoeff μ lam 0 * ρ₀ x * Φ 0 x +
        (∑ i, (1 + ε * ρ₀ x) * u₀ x i * fderiv ℝ (Φ 0) x (EuclideanSpace.single i 1)) -
        ρ₀ x * deriv (fun τ ↦ Φ τ x) 0)) +
      (∫ s in (0 : ℝ)..t₀, ∫ x, R_hess s x) + (∫ s in (0 : ℝ)..t₀, ∫ x, R_pres s x) := by
    rw [htop0, zero_sub, hW₁_eq, hW₃_eq, ← hibp0] at hwe
    dsimp only [W₂, W₄, WΔ] at hLHS_t₀
    linarith [hibp1, hibp2, hLHS_t₀, hwe, hinit_comb]
  have hL_ext : ∫ t in (0 : ℝ)..T, ∫ x, L_weak t x = ∫ t in (0 : ℝ)..t₀, ∫ x, L_weak t x :=
    intervalIntegral_eq_of_vanish_Ioo ht₀_pos.le hT₁t₀ ht₀T
      (continuousOn_spatial_integral_of_vanish ht₀_pos.le hL_c hL_van).1 fun s hs ↦ by
      simp [L_weak, fun x ↦ (hvan_tail s hs x).1, fun x ↦ (hvan_tail s hs x).2.1,
        fun x ↦ (hvan_tail s hs x).2.2.1, fun x ↦ (hvan_tail s hs x).2.2.2.2.1]
  have hRh_ext : ∫ t in (0 : ℝ)..T, ∫ x, R_hess t x = ∫ t in (0 : ℝ)..t₀, ∫ x, R_hess t x :=
    intervalIntegral_eq_of_vanish_Ioo ht₀_pos.le hT₁t₀ ht₀T
      (continuousOn_spatial_integral_of_vanish ht₀_pos.le hRh_c hRh_van).1 fun s hs ↦ by
      simp [R_hess, fun x i ↦ (hvan_tail s hs x).2.2.2.2.2 (EuclideanSpace.single i 1)]
  have hRp_ext : ∫ t in (0 : ℝ)..T, ∫ x, R_pres t x = ∫ t in (0 : ℝ)..t₀, ∫ x, R_pres t x :=
    intervalIntegral_eq_of_vanish_Ioo ht₀_pos.le hT₁t₀ ht₀T
      (continuousOn_spatial_integral_of_vanish ht₀_pos.le hRp_c hRp_van).1 fun s hs ↦ by
      simp [R_pres, fun x ↦ (hvan_tail s hs x).2.2.2.2.1]
  rw [show (∫ t in (0 : ℝ)..T, _) = ∫ t in (0 : ℝ)..T, ∫ x, L_weak t x from rfl, hL_ext,
    show (∫ t in (0 : ℝ)..T, ∫ x, ∑ i, ∑ j, _) = ∫ t in (0 : ℝ)..T, ∫ x, R_hess t x from rfl,
    hRh_ext,
    show (∫ t in (0 : ℝ)..T, ∫ x, eulerPressureRem _ _ * _) =
      ∫ t in (0 : ℝ)..T, ∫ x, R_pres t x from rfl,
    hRp_ext]
  exact hwt₀

end WaveReformulations

end Papers.arxiv_2211_11377

end
