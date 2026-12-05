module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manuel Klar, Christian Vollmann, Volker Schulz, "nlfem: A flexible 2d FEM Code for Nonlocal
Convection--Diffusion and Mechanics", arXiv:2207.03921 (v1), https://arxiv.org/abs/2207.03921.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic

/-!
# Infinity-Ball Diffusion and Asymptotic Local Limit

This module formalizes the infinity-ball diffusion manufactured-solution benchmark and its
asymptotic local limit as `δ → 0⁺` from Section 3.3 (eq. (29)) of Manuel Klar, Christian
Vollmann, and Volker Schulz, *`nlfem`: A flexible 2d FEM Code for Nonlocal Convection--Diffusion
and Mechanics* (`arXiv:2207.03921v1`):

- Direct local Laplacian verification `-Δu(x) = 32 π² u(x) = inftyDiffRhs x` via second partial
  derivatives along coordinate slices for `u(x) = sin(4π x₀) sin(4π x₁)`.
- Exact evaluation of the 2D infinity-ball constant-kernel nonlocal diffusion operator for
  `u(x) = sin(4π x₀) sin(4π x₁)` on the infinity-norm box `inftyBox δ x`.
- Asymptotic convergence as `δ → 0⁺` to the local Laplacian `-Δu(x) = 32 π² u(x)`.
- Explicit witnesses at `x = (1 / 8, 1 / 8) ∈ (0, 1 / 2)²` for the unscaled asymptotic limit
  (`16 π² ≠ 32 π²`) and for the scaled operator at fixed positive horizon `δ = 1 / 4`
  (`96 ≠ 32 π²`).

## Main declarations

- `Papers.«arxiv-2207.03921».inftyScalingConst`, `Papers.«arxiv-2207.03921».inftyBox`,
  `Papers.«arxiv-2207.03921».inftyDiffManufacturedSol`,
  `Papers.«arxiv-2207.03921».inftyDiffRhs`.
- `Papers.«arxiv-2207.03921».neg_laplacian_inftyDiffManufacturedSol_eq_rhs`,
  `Papers.«arxiv-2207.03921».integral_inftyDiff_manufacturedSol`,
  `Papers.«arxiv-2207.03921».tendsto_inftyDiff_manufacturedSol_eq_half`,
  `Papers.«arxiv-2207.03921».inftyDiff_limit_ne_rhs_at_eighth`,
  `Papers.«arxiv-2207.03921».tendsto_two_mul_inftyDiff_manufacturedSol`,
  `Papers.«arxiv-2207.03921».two_mul_inftyDiff_manufacturedSol_ne_rhs_at_quarter`.

## Source correspondence

Formalizes Section 3.3 (`\label{op:infinity}`, eq. (29)) of Klar, Vollmann, and Schulz
(`arXiv:2207.03921v1`):
- `inftyScalingConst`, `inftyBox`, `inftyDiffManufacturedSol`, `inftyDiffRhs`,
  `neg_laplacian_inftyDiffManufacturedSol_eq_rhs`,
  `integral_inftyDiff_manufacturedSol`,
  `tendsto_inftyDiff_manufacturedSol_eq_half`,
  `inftyDiff_limit_ne_rhs_at_eighth`,
  `tendsto_two_mul_inftyDiff_manufacturedSol`,
  `two_mul_inftyDiff_manufacturedSol_ne_rhs_at_quarter`.

## Formalization notes

In `arXiv:2207.03921v1`, the general strong nonlocal operator in eq. (4) (`\label{def:strongL}`)
carries a leading factor of `2`, whereas the concrete example operators written in eqs. (25)
(`\label{op:truncatedFractional}`), (27) (`\label{op:peridynamics}`), and (29)
(`\label{op:infinity}`) omit that factor of `2` while keeping scaling constants calibrated to
eq. (4). Consequently, the unscaled expression in eq. (29) converges as `δ → 0⁺` to `1 / 2` times
the stated local right-hand side (`tendsto_inftyDiff_manufacturedSol_eq_half`, with explicit
interior witness `inftyDiff_limit_ne_rhs_at_eighth`), while restoring the factor of `2` from
eq. (4) recovers the stated local limit (`tendsto_two_mul_inftyDiff_manufacturedSol`).
-/

@[expose] public section

namespace Papers.arxiv_2207_03921

open Filter MeasureTheory Set
open scoped Topology

/-! ### 2D coordinate and translation helpers -/

private noncomputable def euclidFin2Prod : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))

private lemma euclidFin2Prod_apply (z : EuclideanSpace ℝ (Fin 2)) :
    euclidFin2Prod z = (z 0, z 1) := rfl

private lemma euclidFin2Prod_symm_apply (p : ℝ × ℝ) :
    euclidFin2Prod.symm p = WithLp.toLp 2 ![p.1, p.2] := by
  ext i
  fin_cases i <;> rfl

private lemma volume_preserving_euclidFin2Prod :
    MeasurePreserving euclidFin2Prod volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private lemma volume_preserving_sub_left (x : EuclideanSpace ℝ (Fin 2)) :
    MeasurePreserving (fun y : EuclideanSpace ℝ (Fin 2) ↦ x - y) volume volume := by
  have h1 : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin 2) ↦ x + y) volume volume :=
    MeasureTheory.measurePreserving_add_left volume x
  have h2 : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y) volume volume :=
    (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 2))).measurePreserving
  change MeasurePreserving (fun y ↦ x + -y) volume volume
  exact h1.comp h2

private lemma setIntegral_sub_left_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : EuclideanSpace ℝ (Fin 2)) (s : Set (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → E) :
    ∫ y in s, f (x - y) = ∫ z in (fun y ↦ x - y) ⁻¹' s, f z := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun y ↦ x - y
      invFun := fun z ↦ x - z
      left_inv := fun y ↦ sub_sub_cancel x y
      right_inv := fun z ↦ sub_sub_cancel x z
      measurable_toFun := measurable_const_sub x
      measurable_invFun := measurable_const_sub x }
  have hmp : MeasurePreserving e volume volume := volume_preserving_sub_left x
  have hpre : e ⁻¹' ((fun y ↦ x - y) ⁻¹' s) = s := by
    ext y
    simp [e]
  have hres := hmp.setIntegral_preimage_emb e.measurableEmbedding f ((fun y ↦ x - y) ⁻¹' s)
  rw [hpre] at hres
  exact hres

/-! ### Infinity-Ball Diffusion & Asymptotic Local Limit (Section 3.3, eq. (29)) -/

/-- Scaling constant `c_δ^∞ = 3 / (4 δ⁴)` for the 2D infinity-ball constant-kernel diffusion
operator. -/
noncomputable def inftyScalingConst (δ : ℝ) : ℝ :=
  3 / (4 * δ ^ 4)

lemma inftyScalingConst_def (δ : ℝ) :
    inftyScalingConst δ = 3 / (4 * δ ^ 4) := rfl

/-- Infinity-norm interaction ball `B_δ^∞(x) = {y ∈ ℝ² | |x₀ - y₀| ≤ δ ∧ |x₁ - y₁| ≤ δ}`. -/
def inftyBox (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | |x 0 - y 0| ≤ δ ∧ |x 1 - y 1| ≤ δ}

lemma inftyBox_def (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    inftyBox δ x = {y | |x 0 - y 0| ≤ δ ∧ |x 1 - y 1| ≤ δ} := rfl

@[simp, grind =]
lemma mem_inftyBox_iff (δ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    y ∈ inftyBox δ x ↔ |x 0 - y 0| ≤ δ ∧ |x 1 - y 1| ≤ δ := Iff.rfl

/-- Manufactured solution `u(x) = sin(4π x₀) sin(4π x₁)` for Section 3.3. -/
noncomputable def inftyDiffManufacturedSol (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (4 * Real.pi * x 0) * Real.sin (4 * Real.pi * x 1)

lemma inftyDiffManufacturedSol_def (x : EuclideanSpace ℝ (Fin 2)) :
    inftyDiffManufacturedSol x = Real.sin (4 * Real.pi * x 0) * Real.sin (4 * Real.pi * x 1) := rfl

/-- Local Laplacian right-hand side `f(x) = -Δu(x) = 32 π² u(x)` for Section 3.3. -/
noncomputable def inftyDiffRhs (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  32 * Real.pi ^ 2 * inftyDiffManufacturedSol x

lemma inftyDiffRhs_def (x : EuclideanSpace ℝ (Fin 2)) :
    inftyDiffRhs x = 32 * Real.pi ^ 2 * inftyDiffManufacturedSol x := rfl

private lemma hasDerivAt_sin_mul_const (a c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (a * s) * c) (a * Real.cos (a * t) * c) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ a * s) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin (a * s)) (Real.cos (a * t) * a) t :=
    (Real.hasDerivAt_sin (a * t)).comp t h1
  simpa [mul_comm, mul_left_comm, mul_assoc] using h2.mul_const c

private lemma hasDerivAt_cos_mul_const (a c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a * Real.cos (a * s) * c) (-(a ^ 2) * Real.sin (a * t) * c) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ a * s) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.cos (a * s)) (-Real.sin (a * t) * a) t :=
    (Real.hasDerivAt_cos (a * t)).comp t h1
  have h3 := (h2.const_mul a).mul_const c
  convert h3 using 1
  ring

private lemma second_deriv_sin_mul_const (a c t : ℝ) :
    deriv (deriv (fun s : ℝ ↦ Real.sin (a * s) * c)) t = -(a ^ 2) * (Real.sin (a * t) * c) := by
  have h1 : deriv (fun s : ℝ ↦ Real.sin (a * s) * c) = fun s : ℝ ↦ a * Real.cos (a * s) * c := by
    funext s
    exact (hasDerivAt_sin_mul_const a c s).deriv
  rw [h1, (hasDerivAt_cos_mul_const a c t).deriv]
  ring

/-- The negative local Laplacian of `inftyDiffManufacturedSol`, evaluated via second partial
derivatives along the two coordinate slices, equals `inftyDiffRhs`. -/
theorem neg_laplacian_inftyDiffManufacturedSol_eq_rhs (x : EuclideanSpace ℝ (Fin 2)) :
    -(deriv (deriv (fun s : ℝ ↦ inftyDiffManufacturedSol (WithLp.toLp 2 ![s, x 1]))) (x 0) +
      deriv (deriv (fun s : ℝ ↦ inftyDiffManufacturedSol (WithLp.toLp 2 ![x 0, s]))) (x 1)) =
      inftyDiffRhs x := by
  have h0 : (fun s : ℝ ↦ inftyDiffManufacturedSol (WithLp.toLp 2 ![s, x 1])) =
      fun s : ℝ ↦ Real.sin (4 * Real.pi * s) * Real.sin (4 * Real.pi * x 1) := by
    funext s
    simp [inftyDiffManufacturedSol_def]
  have h1 : (fun s : ℝ ↦ inftyDiffManufacturedSol (WithLp.toLp 2 ![x 0, s])) =
      fun s : ℝ ↦ Real.sin (4 * Real.pi * s) * Real.sin (4 * Real.pi * x 0) := by
    funext s
    simp [inftyDiffManufacturedSol_def, mul_comm]
  rw [h0, h1, second_deriv_sin_mul_const, second_deriv_sin_mul_const,
    inftyDiffRhs_def, inftyDiffManufacturedSol_def]
  ring

private lemma integral_sin_fourPi_box_slice (δ x₀ : ℝ) (hδ : 0 < δ) :
    ∫ z₀ in (-δ)..δ, Real.sin (4 * Real.pi * (x₀ - z₀)) =
      2 * δ * (Real.sin (4 * Real.pi * δ) / (4 * Real.pi * δ)) * Real.sin (4 * Real.pi * x₀) := by
  let a : ℝ := 4 * Real.pi
  have ha_pos : 0 < a := by positivity
  have ha : -a ≠ 0 := by linarith
  have heq : (fun z₀ : ℝ ↦ Real.sin (4 * Real.pi * (x₀ - z₀))) =
      fun z₀ ↦ Real.sin ((-a) * z₀ + a * x₀) := by
    funext z₀; simp [a]; ring_nf
  rw [heq]
  have hcomp := intervalIntegral.integral_comp_mul_add (f := fun u ↦ Real.sin u)
    (a := -δ) (b := δ) (c := -a) (d := a * x₀) ha
  simp only [smul_eq_mul, mul_neg] at hcomp
  rw [hcomp, integral_sin]
  have hdiff : Real.cos (-(-a * δ) + a * x₀) - Real.cos (-a * δ + a * x₀) =
      -2 * Real.sin (a * x₀) * Real.sin (a * δ) := by
    rw [show -(-a * δ) + a * x₀ = a * x₀ + a * δ by ring,
      show -a * δ + a * x₀ = a * x₀ - a * δ by ring, Real.cos_add, Real.cos_sub]
    ring
  rw [hdiff]
  have hδ_ne : δ ≠ 0 := hδ.ne'
  have ha_ne : a ≠ 0 := ha_pos.ne'
  have ha_eq : a = 4 * Real.pi := rfl
  calc
    (-a)⁻¹ * (-2 * Real.sin (a * x₀) * Real.sin (a * δ))
        = 2 * Real.sin (a * δ) / a * Real.sin (a * x₀) := by ring
    _ = 2 * δ * (Real.sin (4 * Real.pi * δ) / (4 * Real.pi * δ)) * Real.sin (4 * Real.pi * x₀) := by
        rw [ha_eq]
        field_simp [hδ_ne, Real.pi_ne_zero]

private lemma setIntegral_inftyBox_eq_iterated
    (δ : ℝ) (hδ : 0 < δ) (x : EuclideanSpace ℝ (Fin 2)) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf : Continuous f) :
    ∫ y in inftyBox δ x, f y =
      ∫ z₀ in (-δ)..δ, ∫ z₁ in (-δ)..δ, f (x - WithLp.toLp 2 ![z₀, z₁]) := by
  let S : Set (ℝ × ℝ) := Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ
  have hpre : (fun y ↦ x - y) ⁻¹' inftyBox δ x = euclidFin2Prod ⁻¹' S := by
    ext y
    simp only [Set.mem_preimage, mem_inftyBox_iff, euclidFin2Prod_apply, Set.mem_prod,
      Set.mem_Icc, S, abs_le]
    have h0 : (x - y) 0 = x 0 - y 0 := rfl
    have h1 : (x - y) 1 = x 1 - y 1 := rfl
    rw [h0, h1]
    constructor
    · rintro ⟨⟨a0, b0⟩, ⟨a1, b1⟩⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨a0, b0⟩, ⟨a1, b1⟩⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hsub_eq : ∫ y in inftyBox δ x, f y =
      ∫ z in (fun y ↦ x - y) ⁻¹' inftyBox δ x, f (x - z) := by
    have h1 := setIntegral_sub_left_eq_self x (inftyBox δ x) (fun z ↦ f (x - z))
    have h1' : ∫ y in inftyBox δ x, f y = ∫ y in inftyBox δ x, f (x - (x - y)) := by
      simp only [sub_sub_cancel]
    rw [h1', h1]
  rw [hsub_eq, hpre]
  have hprod : ∫ z in euclidFin2Prod ⁻¹' S, f (x - z) =
      ∫ q in S, f (x - euclidFin2Prod.symm q) := by
    have h1 := volume_preserving_euclidFin2Prod.setIntegral_preimage_emb
      euclidFin2Prod.measurableEmbedding (fun q ↦ f (x - euclidFin2Prod.symm q)) S
    simpa [euclidFin2Prod.symm_apply_apply] using h1
  rw [hprod]
  have hcont_symm : Continuous (fun q : ℝ × ℝ ↦ euclidFin2Prod.symm q) := by
    have heq : (fun q : ℝ × ℝ ↦ euclidFin2Prod.symm q) =
        fun q ↦ WithLp.toLp 2 ![q.1, q.2] := funext euclidFin2Prod_symm_apply
    rw [heq]
    have hpi : Continuous (fun q : ℝ × ℝ ↦ (![q.1, q.2] : Fin 2 → ℝ)) := by
      rw [continuous_pi_iff]
      intro i; fin_cases i <;> [exact continuous_fst; exact continuous_snd]
    exact Continuous.comp (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 ↦ ℝ)) hpi
  have hcont_q : Continuous (fun q : ℝ × ℝ ↦ f (x - euclidFin2Prod.symm q)) :=
    hf.comp (continuous_const.sub hcont_symm)
  have hint_S : IntegrableOn (fun q : ℝ × ℝ ↦ f (x - euclidFin2Prod.symm q))
      (Set.Icc (-δ) δ ×ˢ Set.Icc (-δ) δ) (volume.prod volume) := by
    simpa [Measure.volume_eq_prod] using
      hcont_q.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint_S]
  have hle : -δ ≤ δ := by linarith
  rw [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun z₀ _ ↦ ?_
  rw [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun z₁ _ ↦ ?_
  rw [euclidFin2Prod_symm_apply]

/-- Exact evaluation of the Section 3.3 infinity-ball operator (eq. (29)) without the leading
factor of `2` from eq. (4): for every `0 < δ`,
`c_δ^∞ ∫_{B_δ^∞(x)} (u(x) - u(y)) dy = (3 / δ²) (1 - (sin(4πδ)/(4πδ))²) u(x)`. -/
theorem integral_inftyDiff_manufacturedSol
    {δ : ℝ} (hδ : 0 < δ) (x : EuclideanSpace ℝ (Fin 2)) :
    inftyScalingConst δ *
        ∫ y in inftyBox δ x, (inftyDiffManufacturedSol x - inftyDiffManufacturedSol y) =
      (3 / δ ^ 2) * (1 - (Real.sin (4 * Real.pi * δ) / (4 * Real.pi * δ)) ^ 2) *
        inftyDiffManufacturedSol x := by
  have hu_cont : Continuous inftyDiffManufacturedSol := by
    have h0 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) :=
      PiLp.continuous_apply 2 _ 0
    have h1 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) :=
      PiLp.continuous_apply 2 _ 1
    exact (Real.continuous_sin.comp (continuous_const.mul h0)).mul
      (Real.continuous_sin.comp (continuous_const.mul h1))
  have hdiff_cont : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦
      inftyDiffManufacturedSol x - inftyDiffManufacturedSol y) :=
    continuous_const.sub hu_cont
  rw [setIntegral_inftyBox_eq_iterated δ hδ x _ hdiff_cont]
  have hinner : ∀ z₀ : ℝ,
      ∫ z₁ in (-δ)..δ,
          (inftyDiffManufacturedSol x -
            inftyDiffManufacturedSol (x - WithLp.toLp 2 ![z₀, z₁])) =
        2 * δ * inftyDiffManufacturedSol x -
          Real.sin (4 * Real.pi * (x 0 - z₀)) *
            (2 * δ * (Real.sin (4 * Real.pi * δ) / (4 * Real.pi * δ)) *
              Real.sin (4 * Real.pi * x 1)) := by
    intro z₀
    have hsub : (fun z₁ : ℝ ↦
        inftyDiffManufacturedSol x -
          inftyDiffManufacturedSol (x - WithLp.toLp 2 ![z₀, z₁])) =
        fun z₁ ↦ inftyDiffManufacturedSol x -
          Real.sin (4 * Real.pi * (x 0 - z₀)) * Real.sin (4 * Real.pi * (x 1 - z₁)) := by
      funext z₁
      simp [inftyDiffManufacturedSol_def]
    rw [hsub]
    have hc1 : IntervalIntegrable (fun _ : ℝ ↦ inftyDiffManufacturedSol x) volume (-δ) δ :=
      intervalIntegrable_const
    have hc2 : IntervalIntegrable
        (fun z₁ : ℝ ↦ Real.sin (4 * Real.pi * (x 0 - z₀)) * Real.sin (4 * Real.pi * (x 1 - z₁)))
        volume (-δ) δ :=
      (continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hc1 hc2, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_sin_fourPi_box_slice δ (x 1) hδ]
    simp only [smul_eq_mul]
    ring
  simp_rw [hinner]
  have ho1 : IntervalIntegrable (fun _ : ℝ ↦ 2 * δ * inftyDiffManufacturedSol x) volume (-δ) δ :=
    intervalIntegrable_const
  have ho2 : IntervalIntegrable
      (fun z₀ : ℝ ↦ Real.sin (4 * Real.pi * (x 0 - z₀)) *
        (2 * δ * (Real.sin (4 * Real.pi * δ) / (4 * Real.pi * δ)) *
          Real.sin (4 * Real.pi * x 1)))
      volume (-δ) δ :=
    ((Real.continuous_sin.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).mul
        continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub ho1 ho2, intervalIntegral.integral_const,
    intervalIntegral.integral_mul_const, integral_sin_fourPi_box_slice δ (x 0) hδ]
  simp only [smul_eq_mul, inftyScalingConst_def, inftyDiffManufacturedSol_def]
  have hδ4 : δ ^ 4 ≠ 0 := pow_ne_zero 4 hδ.ne'
  have hδ2 : δ ^ 2 ≠ 0 := pow_ne_zero 2 hδ.ne'
  field_simp [hδ4, hδ2]
  ring

private lemma tendsto_one_sub_sinc_sq_div_sq :
    Tendsto (fun t : ℝ ↦ (1 - (Real.sin t / t) ^ 2) / t ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 3 : ℝ)) := by
  have hsub : Tendsto (fun t : ℝ ↦ (t - Real.sin t) / t ^ 3) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 6 : ℝ)) := by
    have hf : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ ↦ u - Real.sin u) (1 - Real.cos t) t := fun t _ ↦
      (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
    have hg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun u : ℝ ↦ u ^ 3) (3 * t ^ 2) t :=
      fun t _ ↦ by simpa using (hasDerivAt_pow 3 t)
    have hg' : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (3 * t ^ 2 : ℝ) ≠ 0 := fun t ht ↦ by
      have : 0 < t := ht.1
      positivity
    have hf0 : Tendsto (fun u : ℝ ↦ u - Real.sin u) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun u : ℝ ↦ u - Real.sin u) := continuous_id.sub Real.continuous_sin
      have h0 : (0 : ℝ) - Real.sin 0 = 0 := by simp
      have ht : Tendsto (fun u : ℝ ↦ u - Real.sin u) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) - Real.sin 0)) :=
        hc.continuousWithinAt.tendsto
      rwa [h0] at ht
    have hg0 : Tendsto (fun u : ℝ ↦ u ^ 3) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun u : ℝ ↦ u ^ 3) := continuous_pow 3
      have h0 : (0 : ℝ) ^ 3 = 0 := by norm_num
      have ht : Tendsto (fun u : ℝ ↦ u ^ 3) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ 3)) :=
        hc.continuousWithinAt.tendsto
      rwa [h0] at ht
    have hdiv : Tendsto (fun t : ℝ ↦ (1 - Real.cos t) / (3 * t ^ 2))
        (𝓝[>] (0 : ℝ)) (𝓝 (1 / 6 : ℝ)) := by
      have h_id : ∀ t : ℝ, t ≠ 0 →
          (1 - Real.cos t) / (3 * t ^ 2) =
            (2 / 3 : ℝ) * (1 / 4 : ℝ) * (Real.sin (t / 2) / (t / 2)) ^ 2 := by
        intro t ht
        have hcos : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
          have := Real.cos_two_mul (t / 2)
          rw [show 2 * (t / 2) = t by ring, Real.cos_sq'] at this
          linarith
        rw [hcos]
        field_simp [ht]
        ring
      have hhalf : Tendsto (fun t : ℝ ↦ t / 2) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hc : Continuous (fun t : ℝ ↦ t / 2) := continuous_id.div_const 2
          have ht : Tendsto (fun t : ℝ ↦ t / 2) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) / 2)) :=
            hc.continuousWithinAt.tendsto
          rwa [zero_div] at ht
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact div_ne_zero (ne_of_gt ht) two_ne_zero
      have hsinc : Tendsto (fun t : ℝ ↦ Real.sin (t / 2) / (t / 2))
          (𝓝[>] (0 : ℝ)) (𝓝 1) :=
        Real.tendsto_sin_div_nhdsNE_zero.comp hhalf
      have hprod : Tendsto (fun t : ℝ ↦ (2 / 3 : ℝ) * (1 / 4 : ℝ) *
          (Real.sin (t / 2) / (t / 2)) ^ 2) (𝓝[>] (0 : ℝ))
          (𝓝 ((2 / 3 : ℝ) * (1 / 4 : ℝ) * 1 ^ 2)) :=
        tendsto_const_nhds.mul (hsinc.pow 2)
      rw [show (2 / 3 : ℝ) * (1 / 4 : ℝ) * 1 ^ 2 = (1 / 6 : ℝ) by norm_num] at hprod
      refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (h_id t (ne_of_gt ht)).symm
    exact HasDerivAt.lhopital_zero_right_on_Ioo zero_lt_one hf hg hg' hf0 hg0 hdiv
  have hsinc_one : Tendsto (fun t : ℝ ↦ 1 + Real.sin t / t) (𝓝[>] (0 : ℝ)) (𝓝 2) := by
    have hne : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) :=
      nhdsWithin_mono (0 : ℝ) (fun _ ht ↦ ne_of_gt ht)
    have h1 : Tendsto (fun t : ℝ ↦ Real.sin t / t) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
      Real.tendsto_sin_div_nhdsNE_zero.comp hne
    have hadd : Tendsto (fun t : ℝ ↦ (1 : ℝ) + Real.sin t / t) (𝓝[>] (0 : ℝ)) (𝓝 ((1 : ℝ) + 1)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).add h1
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hadd
  have hmul : Tendsto (fun t : ℝ ↦ ((t - Real.sin t) / t ^ 3) * (1 + Real.sin t / t))
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 6 : ℝ) * 2)) :=
    hsub.mul hsinc_one
  rw [show (1 / 6 : ℝ) * 2 = (1 / 3 : ℝ) by norm_num] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ne_of_gt ht
  field_simp [ht0]
  ring

/-- Asymptotic local limit of eq. (29) without the leading factor of `2` from eq. (4):
as `δ → 0⁺`, `c_δ^∞ ∫_{B_δ^∞(x)} (u(x) - u(y)) dy` converges to
`(1 / 2) * inftyDiffRhs x = 16 π² u(x)`. -/
theorem tendsto_inftyDiff_manufacturedSol_eq_half (x : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun δ : ℝ ↦ inftyScalingConst δ *
        ∫ y in inftyBox δ x, (inftyDiffManufacturedSol x - inftyDiffManufacturedSol y))
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 2 : ℝ) * inftyDiffRhs x)) := by
  have hscale : Tendsto (fun δ : ℝ ↦ 4 * Real.pi * δ) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun δ : ℝ ↦ 4 * Real.pi * δ) := continuous_const.mul continuous_id
      have h0 : 4 * Real.pi * (0 : ℝ) = 0 := mul_zero _
      have ht : Tendsto (fun δ : ℝ ↦ 4 * Real.pi * δ) (𝓝[>] (0 : ℝ)) (𝓝 (4 * Real.pi * 0)) :=
        hc.continuousWithinAt.tendsto
      rwa [h0] at ht
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact mul_pos (by positivity) hδ
  have hcomp : Tendsto (fun δ : ℝ ↦
      (1 - (Real.sin (4 * Real.pi * δ) / (4 * Real.pi * δ)) ^ 2) / (4 * Real.pi * δ) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / 3 : ℝ)) :=
    tendsto_one_sub_sinc_sq_div_sq.comp hscale
  have hmul : Tendsto (fun δ : ℝ ↦
      (48 * Real.pi ^ 2 * inftyDiffManufacturedSol x) *
        ((1 - (Real.sin (4 * Real.pi * δ) / (4 * Real.pi * δ)) ^ 2) / (4 * Real.pi * δ) ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 ((48 * Real.pi ^ 2 * inftyDiffManufacturedSol x) * (1 / 3 : ℝ))) :=
    tendsto_const_nhds.mul hcomp
  rw [show (48 * Real.pi ^ 2 * inftyDiffManufacturedSol x) * (1 / 3 : ℝ) =
      (1 / 2 : ℝ) * inftyDiffRhs x by simp [inftyDiffRhs_def]; ring] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  rw [integral_inftyDiff_manufacturedSol hδ x]
  have hδ2 : δ ^ 2 ≠ 0 := pow_ne_zero 2 hδ.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hδ2, hpi]
  ring

/-- Asymptotic local limit of the infinity-ball diffusion operator with the leading factor of `2`
from eq. (4): as `δ → 0⁺`, `2 c_δ^∞ ∫_{B_δ^∞(x)} (u(x) - u(y)) dy` converges to
`inftyDiffRhs x = 32 π² u(x)`. -/
theorem tendsto_two_mul_inftyDiff_manufacturedSol (x : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun δ : ℝ ↦ 2 * inftyScalingConst δ *
        ∫ y in inftyBox δ x, (inftyDiffManufacturedSol x - inftyDiffManufacturedSol y))
      (𝓝[>] (0 : ℝ)) (𝓝 (inftyDiffRhs x)) := by
  have hlim : Tendsto (fun δ : ℝ ↦ 2 * (inftyScalingConst δ *
      ∫ y in inftyBox δ x, (inftyDiffManufacturedSol x - inftyDiffManufacturedSol y)))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * ((1 / 2 : ℝ) * inftyDiffRhs x))) :=
    tendsto_const_nhds.mul (tendsto_inftyDiff_manufacturedSol_eq_half x)
  rw [show (2 : ℝ) * ((1 / 2 : ℝ) * inftyDiffRhs x) = inftyDiffRhs x by ring] at hlim
  refine hlim.congr fun δ ↦ ?_
  ring

/-- At the interior point `x = (1 / 8, 1 / 8) ∈ (0, 1 / 2)²`, the unscaled infinity-ball
diffusion operator applied to `inftyDiffManufacturedSol` converges as `δ → 0⁺` to a limit strictly
distinct from `inftyDiffRhs x`. -/
theorem inftyDiff_limit_ne_rhs_at_eighth :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 8 : ℝ), 1 / 8]
    (x 0 ∈ Set.Ioo 0 (1 / 2) ∧ x 1 ∈ Set.Ioo 0 (1 / 2)) ∧
      ∃ L : ℝ,
        Filter.Tendsto
          (fun δ ↦ inftyScalingConst δ *
            ∫ y in inftyBox δ x, (inftyDiffManufacturedSol x - inftyDiffManufacturedSol y))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds L) ∧
        L ≠ inftyDiffRhs x := by
  intro x
  have hx0 : x 0 = (1 / 8 : ℝ) := rfl
  have hx1 : x 1 = (1 / 8 : ℝ) := rfl
  have hux : inftyDiffManufacturedSol x = 1 := by
    rw [inftyDiffManufacturedSol_def, hx0, hx1]
    have harg : 4 * Real.pi * (1 / 8 : ℝ) = Real.pi / 2 := by ring
    rw [harg, Real.sin_pi_div_two, mul_one]
  refine ⟨⟨by rw [hx0]; norm_num, by rw [hx1]; norm_num⟩,
    (1 / 2 : ℝ) * inftyDiffRhs x, tendsto_inftyDiff_manufacturedSol_eq_half x, ?_⟩
  rw [inftyDiffRhs_def, hux]
  nlinarith [sq_pos_of_pos Real.pi_pos]

/-- For fixed `δ = 1 / 4` at `x = (1 / 8, 1 / 8)`, the scaled infinity-ball diffusion operator
equals `96`, whereas the local Laplacian right-hand side equals `32 π²` (`96 ≠ 32 π²`). -/
theorem two_mul_inftyDiff_manufacturedSol_ne_rhs_at_quarter :
    let δ : ℝ := 1 / 4
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 8, 1 / 8]
    2 * inftyScalingConst δ *
        ∫ y in inftyBox δ x, (inftyDiffManufacturedSol x - inftyDiffManufacturedSol y) = 96 ∧
      inftyDiffRhs x = 32 * Real.pi ^ 2 ∧
      2 * inftyScalingConst δ *
        ∫ y in inftyBox δ x, (inftyDiffManufacturedSol x - inftyDiffManufacturedSol y) ≠
        inftyDiffRhs x := by
  intro δ x
  have hδ : 0 < δ := by norm_num [δ]
  have hx0 : 4 * Real.pi * x 0 = Real.pi / 2 := by
    have h0 : x 0 = (1 / 8 : ℝ) := rfl
    rw [h0]
    ring
  have hx1 : 4 * Real.pi * x 1 = Real.pi / 2 := by
    have h1 : x 1 = (1 / 8 : ℝ) := rfl
    rw [h1]
    ring
  have hux : inftyDiffManufacturedSol x = 1 := by
    simp [inftyDiffManufacturedSol_def, hx0, hx1, Real.sin_pi_div_two]
  have hsin_pi : Real.sin (4 * Real.pi * δ) = 0 := by
    have harg : 4 * Real.pi * δ = Real.pi := by
      dsimp only [δ]
      ring
    rw [harg, Real.sin_pi]
  have hlhs : 2 * inftyScalingConst δ *
      ∫ y in inftyBox δ x, (inftyDiffManufacturedSol x - inftyDiffManufacturedSol y) = 96 := by
    rw [mul_assoc, integral_inftyDiff_manufacturedSol hδ x, hsin_pi, hux]
    norm_num [δ]
  have hrhs : inftyDiffRhs x = 32 * Real.pi ^ 2 := by
    simp [inftyDiffRhs_def, hux]
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  nlinarith [sq_pos_of_pos (by positivity : (0 : ℝ) < Real.pi)]

end Papers.arxiv_2207_03921
