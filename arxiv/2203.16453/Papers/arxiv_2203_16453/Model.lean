module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farzaneh Nasresfahani, M. R. Eslahchi,
   "Numerical convergence and stability analysis for a nonlinear mathematical model of prostate
   cancer", arXiv:2203.16453, https://arxiv.org/abs/2203.16453. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous Prostate Cancer Model, Front-Fixing Transform, and Exact Analytic Solution

Formalization of the continuous free-boundary prostate cancer model, front-fixing coordinate
transformation, fixed-domain PDE/elliptic/ODE formulation, perturbed continuous model, and a
smooth non-vacuous analytic solution family, proven under standard Lean axioms.

## Main declarations

- Biological rate functions: `androgenLevel`, `adProlifRate`, `adApoptosisRate`,
  `aiApoptosisRate`, `mutationRate`, with smoothness and interval-bound lemmas.
- Standing parameter constraint predicate: `ProstateBiologicalBounds`.
- Front-fixing coordinate maps and chain-rule identities: `frontFixRho`, `frontFixR`,
  `hasDerivAt_frontFix_time`, `hasDerivAt_frontFix_space`, `radialSphericalLaplacian_frontFix`,
  `neumann_bc_frontFix_iff`.
- Fixed-domain PDE/elliptic/ODE and perturbed problems: `tumorReaction`, `tumorVelocityRhs`,
  `SolvesFrontFixedTumorProblem`, `SolvesPerturbedTumorProblem`.
- Concrete parameter set and smooth exact solution family (`I = 1`, `p ≡ 1`):
  `concreteParams_prostateBiologicalBounds`, `exactGamma`, `exactR`, `exactP`, `exactV`,
  `exactSolution_solvesFrontFixed`, `contDiff_exactP_space_deriv2`.

## Source correspondence

- `elsarticle-template.tex:180-193` (`arXiv:2203.16453`): androgen level, proliferation, apoptosis,
  and mutation rate functions, and standing parameter constraints.
- `elsarticle-template.tex:155-162` (`\ref{frontfix}`): front-fixing transformation
  `ρ = 2r / R(t) - 1` mapping `[0, R(t)]` to `[-1, 1]`.
- `elsarticle-template.tex:166-179, 230` (`\ref{transformedp}`-`\ref{transformedR}`):
  transformed fixed-domain parabolic-elliptic-ODE problem.
- `elsarticle-template.tex:438-451` (`\ref{purturbedp}`-`\ref{perturbedR}`): perturbed
  continuous problem with source perturbations `ε₁, ε₂`.

## Formalization Notes

None. (At `elsarticle-template.tex:446`, the perturbed velocity boundary condition prints
`v(0,t)=0` as a coordinate slip from `u(0,t)=0` at line 113; under `ρ = 2r / R(t) - 1`,
`r = 0` corresponds to `ρ = -1`, so `SolvesPerturbedTumorProblem` uses `v (-1) t = 0` as in
line 174.)
-/

public section

noncomputable section

namespace Papers.arxiv_2203_16453

open scoped ContDiff

/-! ### Biological rate functions and standing parameter constraints -/

/-- Androgen concentration `a(t) = exp(-b * t) + a_s`. -/
def androgenLevel (b a_s t : ℝ) : ℝ := Real.exp (-b * t) + a_s

theorem androgenLevel_def :
    androgenLevel = fun b a_s t ↦ Real.exp (-b * t) + a_s := by rfl

@[simp]
theorem androgenLevel_apply (b a_s t : ℝ) :
    androgenLevel b a_s t = Real.exp (-b * t) + a_s := by rfl

/-- Smoothness (`C^ω`) of `androgenLevel b a_s` on `ℝ`. -/
theorem contDiff_androgenLevel (b a_s : ℝ) : ContDiff ℝ ⊤ (androgenLevel b a_s) := by
  rw [androgenLevel_def]
  exact ((contDiff_const (c := -b)).mul contDiff_id).exp.add contDiff_const

/-- Strict lower bound `a_s < androgenLevel b a_s t`. -/
theorem androgenLevel_gt (b a_s t : ℝ) : a_s < androgenLevel b a_s t := by
  rw [androgenLevel_apply]; linarith [Real.exp_pos (-b * t)]

/-- Upper bound `androgenLevel b a_s t ≤ 1 + a_s` for `0 ≤ b` and `0 ≤ t`. -/
theorem androgenLevel_le (b a_s t : ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    androgenLevel b a_s t ≤ 1 + a_s := by
  rw [androgenLevel_apply]
  have hle : -b * t ≤ 0 := by nlinarith
  linarith [Real.exp_le_one_iff.mpr hle]

/-- Positivity of `androgenLevel b a_s t` when `0 ≤ a_s`. -/
theorem androgenLevel_pos (b a_s t : ℝ) (ha : 0 ≤ a_s) : 0 < androgenLevel b a_s t := by
  linarith [androgenLevel_gt b a_s t]

private lemma contDiff_androgenRatio (b a_s K : ℝ) (has : 0 ≤ a_s) (hK : 0 < K) :
    ContDiff ℝ ⊤ (fun t ↦ androgenLevel b a_s t / (androgenLevel b a_s t + K)) :=
  (contDiff_androgenLevel b a_s).div ((contDiff_androgenLevel b a_s).add contDiff_const)
    fun t ↦ by linarith [androgenLevel_pos b a_s t has]

/-- AD cell proliferation rate `α_p(a) = θ₁ + (1 - θ₁) * (a / (a + K))`. -/
def adProlifRate (θ₁ K a : ℝ) : ℝ := θ₁ + (1 - θ₁) * (a / (a + K))

theorem adProlifRate_def :
    adProlifRate = fun θ₁ K a ↦ θ₁ + (1 - θ₁) * (a / (a + K)) := by rfl

@[simp]
theorem adProlifRate_apply (θ₁ K a : ℝ) :
    adProlifRate θ₁ K a = θ₁ + (1 - θ₁) * (a / (a + K)) := by rfl

/-- Smoothness (`C^ω`) of `t ↦ adProlifRate θ₁ K (androgenLevel b a_s t)` on `ℝ`. -/
theorem contDiff_adProlifRate_androgenLevel (b a_s θ₁ K : ℝ) (has : 0 ≤ a_s) (hK : 0 < K) :
    ContDiff ℝ ⊤ (fun t ↦ adProlifRate θ₁ K (androgenLevel b a_s t)) := by
  simpa [adProlifRate_apply] using
    contDiff_const.add (contDiff_const.mul (contDiff_androgenRatio b a_s K has hK))

/-- Interval bounds `θ₁ ≤ adProlifRate θ₁ K a < 1`. -/
theorem adProlifRate_bounds (θ₁ K a : ℝ) (hθ₁ : θ₁ < 1) (hK : 0 < K) (ha : 0 ≤ a) :
    θ₁ ≤ adProlifRate θ₁ K a ∧ adProlifRate θ₁ K a < 1 := by
  rw [adProlifRate_apply]
  have haK : 0 < a + K := by linarith
  have hfrac_nonneg : 0 ≤ a / (a + K) := div_nonneg ha haK.le
  have hfrac_lt : a / (a + K) < 1 := (div_lt_one haK).mpr (by linarith)
  exact ⟨by nlinarith, by nlinarith⟩

/-- Nonnegativity of `adProlifRate θ₁ K a`. -/
theorem adProlifRate_nonneg (θ₁ K a : ℝ)
    (hθ₀ : 0 ≤ θ₁) (hθ₁ : θ₁ ≤ 1) (hK : 0 < K) (ha : 0 ≤ a) :
    0 ≤ adProlifRate θ₁ K a := by
  rw [adProlifRate_apply]
  have haK : 0 < a + K := by linarith
  linarith [mul_nonneg (sub_nonneg.mpr hθ₁) (div_nonneg ha haK.le)]

/-- AD cell apoptosis rate `δ_p(a) = δ₁ * (w₁ + (1 - w₁) * (a / (a + K)))`. -/
def adApoptosisRate (δ₁ w₁ K a : ℝ) : ℝ := δ₁ * (w₁ + (1 - w₁) * (a / (a + K)))

theorem adApoptosisRate_def :
    adApoptosisRate = fun δ₁ w₁ K a ↦ δ₁ * (w₁ + (1 - w₁) * (a / (a + K))) := by rfl

@[simp]
theorem adApoptosisRate_apply (δ₁ w₁ K a : ℝ) :
    adApoptosisRate δ₁ w₁ K a = δ₁ * (w₁ + (1 - w₁) * (a / (a + K))) := by rfl

/-- Smoothness (`C^ω`) of `t ↦ adApoptosisRate δ₁ w₁ K (androgenLevel b a_s t)` on `ℝ`. -/
theorem contDiff_adApoptosisRate_androgenLevel (b a_s δ₁ w₁ K : ℝ)
    (has : 0 ≤ a_s) (hK : 0 < K) :
    ContDiff ℝ ⊤ (fun t ↦ adApoptosisRate δ₁ w₁ K (androgenLevel b a_s t)) := by
  simpa [adApoptosisRate_apply] using
    contDiff_const.mul
      (contDiff_const.add (contDiff_const.mul (contDiff_androgenRatio b a_s K has hK)))

/-- Interval bounds `δ₁ < adApoptosisRate δ₁ w₁ K a ≤ δ₁ * w₁`. -/
theorem adApoptosisRate_bounds (δ₁ w₁ K a : ℝ)
    (hδ₁ : 0 < δ₁) (hw₁ : 1 < w₁) (hK : 0 < K) (ha : 0 ≤ a) :
    δ₁ < adApoptosisRate δ₁ w₁ K a ∧ adApoptosisRate δ₁ w₁ K a ≤ δ₁ * w₁ := by
  rw [adApoptosisRate_apply]
  have haK : 0 < a + K := by linarith
  have hfrac_nonneg : 0 ≤ a / (a + K) := div_nonneg ha haK.le
  have hfrac_lt : a / (a + K) < 1 := (div_lt_one haK).mpr (by linarith)
  have hw_neg : 1 - w₁ < 0 := by linarith
  have hlow : 1 < w₁ + (1 - w₁) * (a / (a + K)) := by nlinarith
  have hupp : w₁ + (1 - w₁) * (a / (a + K)) ≤ w₁ := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- AI cell apoptosis rate `δ_q(a) = δ₂ * (w₂ + (1 - w₂) * (a / (a + K)))`. -/
def aiApoptosisRate (δ₂ w₂ K a : ℝ) : ℝ := δ₂ * (w₂ + (1 - w₂) * (a / (a + K)))

theorem aiApoptosisRate_def :
    aiApoptosisRate = fun δ₂ w₂ K a ↦ δ₂ * (w₂ + (1 - w₂) * (a / (a + K))) := by rfl

@[simp]
theorem aiApoptosisRate_apply (δ₂ w₂ K a : ℝ) :
    aiApoptosisRate δ₂ w₂ K a = δ₂ * (w₂ + (1 - w₂) * (a / (a + K))) := by rfl

/-- Smoothness (`C^ω`) of `t ↦ aiApoptosisRate δ₂ w₂ K (androgenLevel b a_s t)` on `ℝ`. -/
theorem contDiff_aiApoptosisRate_androgenLevel (b a_s δ₂ w₂ K : ℝ)
    (has : 0 ≤ a_s) (hK : 0 < K) :
    ContDiff ℝ ⊤ (fun t ↦ aiApoptosisRate δ₂ w₂ K (androgenLevel b a_s t)) := by
  simpa [aiApoptosisRate_apply] using
    contDiff_const.mul
      (contDiff_const.add (contDiff_const.mul (contDiff_androgenRatio b a_s K has hK)))

/-- Interval bounds `δ₂ * w₂ ≤ aiApoptosisRate δ₂ w₂ K a < δ₂`. -/
theorem aiApoptosisRate_bounds (δ₂ w₂ K a : ℝ)
    (hδ₂ : 0 < δ₂) (hw₂₁ : w₂ < 1) (hK : 0 < K) (ha : 0 ≤ a) :
    δ₂ * w₂ ≤ aiApoptosisRate δ₂ w₂ K a ∧ aiApoptosisRate δ₂ w₂ K a < δ₂ := by
  rw [aiApoptosisRate_apply]
  have haK : 0 < a + K := by linarith
  have hfrac_nonneg : 0 ≤ a / (a + K) := div_nonneg ha haK.le
  have hfrac_lt : a / (a + K) < 1 := (div_lt_one haK).mpr (by linarith)
  have hw_pos : 0 < 1 - w₂ := by linarith
  have hlow : w₂ ≤ w₂ + (1 - w₂) * (a / (a + K)) := by nlinarith
  have hupp : w₂ + (1 - w₂) * (a / (a + K)) < 1 := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- Positivity of `aiApoptosisRate δ₂ w₂ K a`. -/
theorem aiApoptosisRate_pos (δ₂ w₂ K a : ℝ)
    (hδ₂ : 0 < δ₂) (hw₂₀ : 0 < w₂) (hw₂₁ : w₂ < 1) (hK : 0 < K) (ha : 0 ≤ a) :
    0 < aiApoptosisRate δ₂ w₂ K a := by
  linarith [(aiApoptosisRate_bounds δ₂ w₂ K a hδ₂ hw₂₁ hK ha).1, mul_pos hδ₂ hw₂₀]

/-- Mutation rate from AD to AI cells: `β(a) = β₁ * (1 - a / (1 + a_s))`. -/
def mutationRate (β₁ a_s a : ℝ) : ℝ := β₁ * (1 - a / (1 + a_s))

theorem mutationRate_def :
    mutationRate = fun β₁ a_s a ↦ β₁ * (1 - a / (1 + a_s)) := by rfl

@[simp]
theorem mutationRate_apply (β₁ a_s a : ℝ) :
    mutationRate β₁ a_s a = β₁ * (1 - a / (1 + a_s)) := by rfl

/-- Smoothness (`C^ω`) of `mutationRate β₁ a_s` on `ℝ`. -/
theorem contDiff_mutationRate (β₁ a_s : ℝ) : ContDiff ℝ ⊤ (mutationRate β₁ a_s) := by
  simpa [mutationRate_def] using
    contDiff_const.mul (contDiff_const.sub (contDiff_id.div_const (1 + a_s)))

/-- Nonnegativity of `mutationRate β₁ a_s a` when `a ≤ 1 + a_s`. -/
theorem mutationRate_nonneg (β₁ a_s a : ℝ)
    (hβ₁ : 0 ≤ β₁) (has : 0 ≤ a_s) (ha : a ≤ 1 + a_s) :
    0 ≤ mutationRate β₁ a_s a := by
  rw [mutationRate_apply]
  exact mul_nonneg hβ₁ (sub_nonneg.mpr ((div_le_one (by linarith)).mpr ha))

/-- Standing biological parameter constraints for the prostate cancer model. -/
def ProstateBiologicalBounds (a_s θ₁ b K δ₁ δ₂ w₁ w₂ β₁ D_p I : ℝ) : Prop :=
  0 ≤ a_s ∧ a_s < 1 ∧ 0 ≤ θ₁ ∧ θ₁ < 1 ∧ 0 < b ∧ 0 < K ∧ 0 < δ₁ ∧ δ₁ < δ₂ ∧
    0 < w₂ ∧ w₂ < 1 ∧ 1 < w₁ ∧ 0 < β₁ ∧ 0 < D_p ∧ 0 ≤ I ∧ I ≤ 1

theorem prostateBiologicalBounds_def (a_s θ₁ b K δ₁ δ₂ w₁ w₂ β₁ D_p I : ℝ) :
    ProstateBiologicalBounds a_s θ₁ b K δ₁ δ₂ w₁ w₂ β₁ D_p I ↔
      0 ≤ a_s ∧ a_s < 1 ∧ 0 ≤ θ₁ ∧ θ₁ < 1 ∧ 0 < b ∧ 0 < K ∧ 0 < δ₁ ∧ δ₁ < δ₂ ∧
        0 < w₂ ∧ w₂ < 1 ∧ 1 < w₁ ∧ 0 < β₁ ∧ 0 < D_p ∧ 0 ≤ I ∧ I ≤ 1 := Iff.rfl

/-! ### Front-fixing coordinate transformation -/

/-- Front-fixing spatial coordinate `ρ = 2r / R(t) - 1`. -/
def frontFixRho (r R_t : ℝ) : ℝ := 2 * r / R_t - 1
theorem frontFixRho_def : frontFixRho = fun r R_t ↦ 2 * r / R_t - 1 := by rfl
@[simp] theorem frontFixRho_apply (r R_t : ℝ) : frontFixRho r R_t = 2 * r / R_t - 1 := by rfl

/-- Inverse front-fixing spatial coordinate `r = R(t) * (ρ + 1) / 2`. -/
def frontFixR (ρ R_t : ℝ) : ℝ := R_t * (ρ + 1) / 2
theorem frontFixR_def : frontFixR = fun ρ R_t ↦ R_t * (ρ + 1) / 2 := by rfl
@[simp] theorem frontFixR_apply (ρ R_t : ℝ) : frontFixR ρ R_t = R_t * (ρ + 1) / 2 := by rfl

/-- Left-inverse identity `frontFixRho (frontFixR ρ R_t) R_t = ρ` when `R_t ≠ 0`. -/
theorem frontFixRho_frontFixR (ρ R_t : ℝ) (hR : R_t ≠ 0) :
    frontFixRho (frontFixR ρ R_t) R_t = ρ := by
  rw [frontFixRho_apply, frontFixR_apply]; field_simp; ring

/-- Right-inverse identity `frontFixR (frontFixRho r R_t) R_t = r` when `R_t ≠ 0`. -/
theorem frontFixR_frontFixRho (r R_t : ℝ) (hR : R_t ≠ 0) :
    frontFixR (frontFixRho r R_t) R_t = r := by
  rw [frontFixR_apply, frontFixRho_apply]; field_simp; ring

/-- Domain correspondence `frontFixRho r R_t ∈ [-1, 1] ↔ r ∈ [0, R_t]` for `0 < R_t`. -/
theorem frontFixRho_mem_Icc_iff (r R_t : ℝ) (hR : 0 < R_t) :
    frontFixRho r R_t ∈ Set.Icc (-1) 1 ↔ r ∈ Set.Icc 0 R_t := by
  rw [Set.mem_Icc, Set.mem_Icc, frontFixRho_apply]
  constructor <;> intro ⟨h1, h2⟩
  · have hr0 : 0 ≤ 2 * r := ((div_nonneg_iff.mp (by linarith)).elim (·.1) (by linarith [·]))
    exact ⟨by linarith, by have := (div_le_iff₀ hR).mp (by linarith : 2 * r / R_t ≤ 2); linarith⟩
  · exact ⟨by have := div_nonneg (by linarith : 0 ≤ 2 * r) hR.le; linarith,
      by have := (div_le_iff₀ hR).mpr (by linarith : 2 * r ≤ 2 * R_t); linarith⟩

/-- Time chain rule under the front-fixing change of coordinates:
`d/dt [p(2r / R(t) - 1, t)] = ∂_t p - ((ρ + 1) * R'(t) / R(t)) * ∂_ρ p`. -/
theorem hasDerivAt_frontFix_time {p : ℝ × ℝ → ℝ} {dp : ℝ × ℝ →L[ℝ] ℝ}
    {R : ℝ → ℝ} {r t R' : ℝ}
    (hp : HasFDerivAt p dp (frontFixRho r (R t), t))
    (hR : HasDerivAt R R' t) (hR0 : R t ≠ 0) :
    HasDerivAt (fun s ↦ p (frontFixRho r (R s), s))
      (dp (0, 1) - ((frontFixRho r (R t) + 1) * R' / R t) * dp (1, 0)) t := by
  have hrho : HasDerivAt (fun s ↦ frontFixRho r (R s))
      (-((frontFixRho r (R t) + 1) * R' / R t)) t := by
    have hinv := ((hR.inv hR0).const_mul (2 * r)).sub_const 1
    have hEq : (fun s ↦ frontFixRho r (R s)) = (fun s ↦ (2 * r) * (R s)⁻¹ - 1) := by
      funext s; simp [frontFixRho_apply, div_eq_mul_inv]
    have hval : (2 * r) * (-R' / (R t) ^ 2) = -((frontFixRho r (R t) + 1) * R' / R t) := by
      rw [frontFixRho_apply]; field_simp; ring
    rw [hEq, ← hval]; exact hinv
  have hcomp : HasDerivAt (fun s ↦ p (frontFixRho r (R s), s))
      (dp (-((frontFixRho r (R t) + 1) * R' / R t), 1)) t :=
    hp.comp_hasDerivAt_of_eq t (hrho.prodMk (hasDerivAt_id t)) rfl
  have hlin : dp (-((frontFixRho r (R t) + 1) * R' / R t), 1) =
      dp (0, 1) - ((frontFixRho r (R t) + 1) * R' / R t) * dp (1, 0) := by
    let c := (frontFixRho r (R t) + 1) * R' / R t
    have hvec : (-c, (1 : ℝ)) = (-c) • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    change dp (-c, 1) = dp (0, 1) - c * dp (1, 0)
    rw [hvec, map_add, map_smul, smul_eq_mul]; ring
  rwa [hlin] at hcomp

/-- Spatial chain rule under the front-fixing change of coordinates:
`d/dr [p(2r / R_t - 1)] = (2 / R_t) * p'(2r / R_t - 1)`. -/
theorem hasDerivAt_frontFix_space {p : ℝ → ℝ} {p' r R_t : ℝ}
    (hp : HasDerivAt p p' (frontFixRho r R_t)) :
    HasDerivAt (fun x ↦ p (frontFixRho x R_t)) ((2 / R_t) * p') r := by
  have haff : HasDerivAt (fun x ↦ frontFixRho x R_t) (2 / R_t) r := by
    have h0 : HasDerivAt (fun x ↦ (2 / R_t) * x - 1) (2 / R_t) r := by
      simpa using ((hasDerivAt_id r).const_mul (2 / R_t)).sub_const 1
    have hEq : (fun x ↦ frontFixRho x R_t) = (fun x ↦ (2 / R_t) * x - 1) := by
      funext x; simp [frontFixRho_apply]; ring
    rwa [hEq]
  simpa [Function.comp_def, mul_comm] using hp.comp r haff

/-- Transformation of the radial spherical Laplacian under `ρ = 2r / R_t - 1`. -/
theorem radialSphericalLaplacian_frontFix {p : ℝ → ℝ} {r R_t : ℝ}
    (hR : 0 < R_t) (hr : r ≠ 0) (hp : ContDiff ℝ 2 p) :
    (deriv (fun s ↦ s ^ 2 * deriv (fun x ↦ p (frontFixRho x R_t)) s) r) / r ^ 2 =
      (4 / (R_t ^ 2 * (frontFixRho r R_t + 1) ^ 2)) *
        deriv (fun ρ' ↦ (ρ' + 1) ^ 2 * deriv p ρ') (frontFixRho r R_t) := by
  have hp_diff : Differentiable ℝ p := hp.differentiable (by simp)
  have hdp_diff : Differentiable ℝ (deriv p) := hp.differentiable_deriv_two
  let g : ℝ → ℝ := fun ρ' ↦ (ρ' + 1) ^ 2 * deriv p ρ'
  have hg_diff : DifferentiableAt ℝ g (frontFixRho r R_t) :=
    ((differentiableAt_id.add_const 1).pow 2).mul (hdp_diff (frontFixRho r R_t))
  have hR0 : R_t ≠ 0 := hR.ne'
  have hEq : (fun s ↦ s ^ 2 * deriv (fun x ↦ p (frontFixRho x R_t)) s) =
      (fun s ↦ (R_t / 2) * g (frontFixRho s R_t)) := by
    funext s
    rw [(hasDerivAt_frontFix_space (hp_diff (frontFixRho s R_t)).hasDerivAt).deriv]
    have hsr : s = R_t * (frontFixRho s R_t + 1) / 2 := (frontFixR_frontFixRho s R_t hR0).symm
    dsimp only [g]
    calc s ^ 2 * ((2 / R_t) * deriv p (frontFixRho s R_t))
        = (R_t * (frontFixRho s R_t + 1) / 2) ^ 2 *
            ((2 / R_t) * deriv p (frontFixRho s R_t)) := by nth_rw 1 [hsr]
      _ = (R_t / 2) * ((frontFixRho s R_t + 1) ^ 2 * deriv p (frontFixRho s R_t)) := by
            field_simp
  have hscaled := (hasDerivAt_frontFix_space hg_diff.hasDerivAt).const_mul (R_t / 2)
  have hval : (R_t / 2) * ((2 / R_t) * deriv g (frontFixRho r R_t)) =
      deriv g (frontFixRho r R_t) := by field_simp
  rw [hEq, hscaled.deriv, hval]
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hden : R_t ^ 2 * (frontFixRho r R_t + 1) ^ 2 = 4 * r ^ 2 := by
    rw [frontFixRho_apply]; field_simp; ring
  rw [hden]; dsimp only [g]; field_simp

/-- Equivalence of homogeneous Neumann boundary conditions under `ρ = 2r / R_t - 1`. -/
theorem neumann_bc_frontFix_iff (p : ℝ → ℝ) (R_t : ℝ) (hR : R_t ≠ 0) :
    deriv (fun x ↦ p (frontFixRho x R_t)) 0 = 0 ∧
      deriv (fun x ↦ p (frontFixRho x R_t)) R_t = 0 ↔
      deriv p (-1) = 0 ∧ deriv p 1 = 0 := by
  have hpt : ∀ r : ℝ,
      deriv (fun x ↦ p (frontFixRho x R_t)) r = 0 ↔ deriv p (frontFixRho r R_t) = 0 := by
    intro r
    by_cases hp : DifferentiableAt ℝ p (frontFixRho r R_t)
    · rw [(hasDerivAt_frontFix_space hp.hasDerivAt).deriv]; simp [div_ne_zero two_ne_zero hR]
    · have hnot : ¬ DifferentiableAt ℝ (fun x ↦ p (frontFixRho x R_t)) r := by
        intro hdiff
        have hinv : DifferentiableAt ℝ (fun ρ ↦ frontFixR ρ R_t) (frontFixRho r R_t) := by
          have hEq : (fun ρ ↦ frontFixR ρ R_t) = fun ρ ↦ (R_t / 2) * (ρ + 1) := by
            funext ρ; simp [frontFixR_apply]; ring
          rw [hEq]; exact (differentiableAt_id.add_const 1).const_mul (R_t / 2)
        rw [← frontFixR_frontFixRho r R_t hR] at hdiff
        have hcomp := hdiff.comp (frontFixRho r R_t) hinv
        have hp_eq : (fun x ↦ p (frontFixRho x R_t)) ∘ (fun ρ ↦ frontFixR ρ R_t) = p := by
          funext ρ; dsimp; rw [frontFixRho_frontFixR ρ R_t hR]
        rw [hp_eq] at hcomp; exact hp hcomp
      rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hp]
  have h0 : frontFixRho 0 R_t = -1 := by simp [frontFixRho_apply]
  have h1 : frontFixRho R_t R_t = 1 := by simp [frontFixRho_apply]; field_simp; ring
  have heq0 := hpt 0; have heq1 := hpt R_t
  rw [h0] at heq0; rw [h1] at heq1
  exact ⟨fun ⟨a, b⟩ ↦ ⟨heq0.mp a, heq1.mp b⟩, fun ⟨a, b⟩ ↦ ⟨heq0.mpr a, heq1.mpr b⟩⟩

/-! ### Fixed-domain and perturbed continuous PDE/elliptic/ODE models -/

/-- Reaction source term on the right-hand side of the fixed-domain parabolic PDE. -/
def tumorReaction (b a_s K δ₁ w₁ β₁ I t val : ℝ) : ℝ :=
  1 - val - adApoptosisRate δ₁ w₁ K (androgenLevel b a_s t) * (1 - val) -
    (1 - I) * mutationRate β₁ a_s (androgenLevel b a_s t) * val

theorem tumorReaction_def :
    tumorReaction = fun b a_s K δ₁ w₁ β₁ I t val ↦
      1 - val - adApoptosisRate δ₁ w₁ K (androgenLevel b a_s t) * (1 - val) -
        (1 - I) * mutationRate β₁ a_s (androgenLevel b a_s t) * val := by rfl

@[simp]
theorem tumorReaction_apply (b a_s K δ₁ w₁ β₁ I t val : ℝ) :
    tumorReaction b a_s K δ₁ w₁ β₁ I t val =
      1 - val - adApoptosisRate δ₁ w₁ K (androgenLevel b a_s t) * (1 - val) -
        (1 - I) * mutationRate β₁ a_s (androgenLevel b a_s t) * val := by rfl

/-- Velocity source factor on the right-hand side of the fixed-domain elliptic equation. -/
def tumorVelocityRhs (b a_s θ₁ K δ₁ δ₂ w₁ w₂ t val : ℝ) : ℝ :=
  adProlifRate θ₁ K (androgenLevel b a_s t) * val + 1 - val -
    adApoptosisRate δ₁ w₁ K (androgenLevel b a_s t) * val -
    aiApoptosisRate δ₂ w₂ K (androgenLevel b a_s t) * (1 - val)

theorem tumorVelocityRhs_def :
    tumorVelocityRhs = fun b a_s θ₁ K δ₁ δ₂ w₁ w₂ t val ↦
      adProlifRate θ₁ K (androgenLevel b a_s t) * val + 1 - val -
        adApoptosisRate δ₁ w₁ K (androgenLevel b a_s t) * val -
        aiApoptosisRate δ₂ w₂ K (androgenLevel b a_s t) * (1 - val) := by rfl

@[simp]
theorem tumorVelocityRhs_apply (b a_s θ₁ K δ₁ δ₂ w₁ w₂ t val : ℝ) :
    tumorVelocityRhs b a_s θ₁ K δ₁ δ₂ w₁ w₂ t val =
      adProlifRate θ₁ K (androgenLevel b a_s t) * val + 1 - val -
        adApoptosisRate δ₁ w₁ K (androgenLevel b a_s t) * val -
        aiApoptosisRate δ₂ w₂ K (androgenLevel b a_s t) * (1 - val) := by rfl

/-- Predicate stating that `(p, v, R)` solves the front-fixed tumor PDE/elliptic/ODE problem on
`[-1, 1] × [0, T]` with initial density `p₀`. -/
def SolvesFrontFixedTumorProblem (a_s θ₁ b K δ₁ δ₂ w₁ w₂ β₁ D_p I T : ℝ)
    (p₀ : ℝ → ℝ) (p v : ℝ → ℝ → ℝ) (R : ℝ → ℝ) : Prop :=
  0 < T ∧ (R 0 = 1 ∧ ∀ t ∈ Set.Icc 0 T, 0 < R t ∧ HasDerivAt R (v 1 t) t) ∧
    ((∀ ρ ∈ Set.Icc (-1) 1, p ρ 0 = p₀ ρ) ∧
      ∀ t ∈ Set.Icc 0 T, deriv (fun x ↦ p x t) (-1) = 0 ∧ deriv (fun x ↦ p x t) 1 = 0) ∧
    (∀ t ∈ Set.Icc 0 T, v (-1) t = 0) ∧
    (∀ ρ ∈ Set.Ioo (-1) 1, ∀ t ∈ Set.Icc 0 T,
      deriv (fun s ↦ p ρ s) t - ((ρ + 1) * v 1 t / R t) * deriv (fun x ↦ p x t) ρ -
        (4 * D_p / (R t ^ 2 * (ρ + 1) ^ 2)) *
          deriv (fun x ↦ (x + 1) ^ 2 * deriv (fun y ↦ p y t) x) ρ =
        tumorReaction b a_s K δ₁ w₁ β₁ I t (p ρ t)) ∧
    (∀ ρ ∈ Set.Ioo (-1) 1, ∀ t ∈ Set.Icc 0 T,
      deriv (fun x ↦ (x + 1) ^ 2 * v x t * p x t) ρ =
        (R t * (ρ + 1) ^ 2 / 2) * tumorVelocityRhs b a_s θ₁ K δ₁ δ₂ w₁ w₂ t (p ρ t))

theorem solvesFrontFixedTumorProblem_def (a_s θ₁ b K δ₁ δ₂ w₁ w₂ β₁ D_p I T : ℝ)
    (p₀ : ℝ → ℝ) (p v : ℝ → ℝ → ℝ) (R : ℝ → ℝ) :
    SolvesFrontFixedTumorProblem a_s θ₁ b K δ₁ δ₂ w₁ w₂ β₁ D_p I T p₀ p v R ↔
      0 < T ∧ (R 0 = 1 ∧ ∀ t ∈ Set.Icc 0 T, 0 < R t ∧ HasDerivAt R (v 1 t) t) ∧
        ((∀ ρ ∈ Set.Icc (-1) 1, p ρ 0 = p₀ ρ) ∧
          ∀ t ∈ Set.Icc 0 T, deriv (fun x ↦ p x t) (-1) = 0 ∧ deriv (fun x ↦ p x t) 1 = 0) ∧
        (∀ t ∈ Set.Icc 0 T, v (-1) t = 0) ∧
        (∀ ρ ∈ Set.Ioo (-1) 1, ∀ t ∈ Set.Icc 0 T,
          deriv (fun s ↦ p ρ s) t - ((ρ + 1) * v 1 t / R t) * deriv (fun x ↦ p x t) ρ -
            (4 * D_p / (R t ^ 2 * (ρ + 1) ^ 2)) *
              deriv (fun x ↦ (x + 1) ^ 2 * deriv (fun y ↦ p y t) x) ρ =
            tumorReaction b a_s K δ₁ w₁ β₁ I t (p ρ t)) ∧
        (∀ ρ ∈ Set.Ioo (-1) 1, ∀ t ∈ Set.Icc 0 T,
          deriv (fun x ↦ (x + 1) ^ 2 * v x t * p x t) ρ =
            (R t * (ρ + 1) ^ 2 / 2) * tumorVelocityRhs b a_s θ₁ K δ₁ δ₂ w₁ w₂ t (p ρ t)) :=
  Iff.rfl

/-- Predicate stating that `(p, v, R)` solves the perturbed front-fixed problem with right-hand
side perturbations `ε₁` (parabolic equation) and `ε₂` (elliptic equation). -/
def SolvesPerturbedTumorProblem (a_s θ₁ b K δ₁ δ₂ w₁ w₂ β₁ D_p I T : ℝ)
    (p₀ : ℝ → ℝ) (p v : ℝ → ℝ → ℝ) (R : ℝ → ℝ) (ε₁ ε₂ : ℝ → ℝ → ℝ) : Prop :=
  0 < T ∧ (R 0 = 1 ∧ ∀ t ∈ Set.Icc 0 T, 0 < R t ∧ HasDerivAt R (v 1 t) t) ∧
    ((∀ ρ ∈ Set.Icc (-1) 1, p ρ 0 = p₀ ρ) ∧
      ∀ t ∈ Set.Icc 0 T, deriv (fun x ↦ p x t) (-1) = 0 ∧ deriv (fun x ↦ p x t) 1 = 0) ∧
    (∀ t ∈ Set.Icc 0 T, v (-1) t = 0) ∧
    (∀ ρ ∈ Set.Ioo (-1) 1, ∀ t ∈ Set.Icc 0 T,
      deriv (fun s ↦ p ρ s) t - ((ρ + 1) * v 1 t / R t) * deriv (fun x ↦ p x t) ρ -
        (4 * D_p / (R t ^ 2 * (ρ + 1) ^ 2)) *
          deriv (fun x ↦ (x + 1) ^ 2 * deriv (fun y ↦ p y t) x) ρ =
        tumorReaction b a_s K δ₁ w₁ β₁ I t (p ρ t) + ε₁ ρ t) ∧
    (∀ ρ ∈ Set.Ioo (-1) 1, ∀ t ∈ Set.Icc 0 T,
      deriv (fun x ↦ (x + 1) ^ 2 * v x t * p x t) ρ =
        (R t * (ρ + 1) ^ 2 / 2) * tumorVelocityRhs b a_s θ₁ K δ₁ δ₂ w₁ w₂ t (p ρ t) + ε₂ ρ t)

theorem solvesPerturbedTumorProblem_def (a_s θ₁ b K δ₁ δ₂ w₁ w₂ β₁ D_p I T : ℝ)
    (p₀ : ℝ → ℝ) (p v : ℝ → ℝ → ℝ) (R : ℝ → ℝ) (ε₁ ε₂ : ℝ → ℝ → ℝ) :
    SolvesPerturbedTumorProblem a_s θ₁ b K δ₁ δ₂ w₁ w₂ β₁ D_p I T p₀ p v R ε₁ ε₂ ↔
      0 < T ∧ (R 0 = 1 ∧ ∀ t ∈ Set.Icc 0 T, 0 < R t ∧ HasDerivAt R (v 1 t) t) ∧
        ((∀ ρ ∈ Set.Icc (-1) 1, p ρ 0 = p₀ ρ) ∧
          ∀ t ∈ Set.Icc 0 T, deriv (fun x ↦ p x t) (-1) = 0 ∧ deriv (fun x ↦ p x t) 1 = 0) ∧
        (∀ t ∈ Set.Icc 0 T, v (-1) t = 0) ∧
        (∀ ρ ∈ Set.Ioo (-1) 1, ∀ t ∈ Set.Icc 0 T,
          deriv (fun s ↦ p ρ s) t - ((ρ + 1) * v 1 t / R t) * deriv (fun x ↦ p x t) ρ -
            (4 * D_p / (R t ^ 2 * (ρ + 1) ^ 2)) *
              deriv (fun x ↦ (x + 1) ^ 2 * deriv (fun y ↦ p y t) x) ρ =
            tumorReaction b a_s K δ₁ w₁ β₁ I t (p ρ t) + ε₁ ρ t) ∧
        (∀ ρ ∈ Set.Ioo (-1) 1, ∀ t ∈ Set.Icc 0 T,
          deriv (fun x ↦ (x + 1) ^ 2 * v x t * p x t) ρ =
            (R t * (ρ + 1) ^ 2 / 2) * tumorVelocityRhs b a_s θ₁ K δ₁ δ₂ w₁ w₂ t (p ρ t) +
              ε₂ ρ t) :=
  Iff.rfl

/-- Unperturbed solvability coincides with perturbed solvability at `ε₁ = 0`, `ε₂ = 0`. -/
theorem solvesFrontFixed_iff_solvesPerturbed_zero (a_s θ₁ b K δ₁ δ₂ w₁ w₂ β₁ D_p I T : ℝ)
    (p₀ : ℝ → ℝ) (p v : ℝ → ℝ → ℝ) (R : ℝ → ℝ) :
    SolvesFrontFixedTumorProblem a_s θ₁ b K δ₁ δ₂ w₁ w₂ β₁ D_p I T p₀ p v R ↔
      SolvesPerturbedTumorProblem a_s θ₁ b K δ₁ δ₂ w₁ w₂ β₁ D_p I T p₀ p v R
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  simp [solvesFrontFixedTumorProblem_def, solvesPerturbedTumorProblem_def]

/-! ### Smooth exact analytic solution family (`I = 1`, `p ≡ 1`) -/

/-- Concrete steady androgen parameter `a_s = 1 / 2`. -/
def concreteAs : ℝ := 1 / 2
theorem concreteAs_def : concreteAs = 1 / 2 := by rfl

/-- Concrete proliferation baseline `θ₁ = 1 / 2`. -/
def concreteTheta1 : ℝ := 1 / 2
theorem concreteTheta1_def : concreteTheta1 = 1 / 2 := by rfl

/-- Concrete androgen decay rate `b = 1 / 100`. -/
def concreteB : ℝ := 1 / 100
theorem concreteB_def : concreteB = 1 / 100 := by rfl

/-- Concrete Michaelis–Menten half-saturation constant `K = 1`. -/
def concreteK : ℝ := 1
theorem concreteK_def : concreteK = 1 := by rfl

/-- Concrete AD apoptosis scale `δ₁ = 1 / 10`. -/
def concreteDelta1 : ℝ := 1 / 10
theorem concreteDelta1_def : concreteDelta1 = 1 / 10 := by rfl

/-- Concrete AI apoptosis scale `δ₂ = 1 / 5`. -/
def concreteDelta2 : ℝ := 1 / 5
theorem concreteDelta2_def : concreteDelta2 = 1 / 5 := by rfl

/-- Concrete AD low-androgen apoptosis weight `w₁ = 2`. -/
def concreteW1 : ℝ := 2
theorem concreteW1_def : concreteW1 = 2 := by rfl

/-- Concrete AI low-androgen apoptosis weight `w₂ = 1 / 2`. -/
def concreteW2 : ℝ := 1 / 2
theorem concreteW2_def : concreteW2 = 1 / 2 := by rfl

/-- Concrete mutation rate coefficient `β₁ = 1 / 10`. -/
def concreteBeta1 : ℝ := 1 / 10
theorem concreteBeta1_def : concreteBeta1 = 1 / 10 := by rfl

/-- Concrete diffusion coefficient `D_p = 1`. -/
def concreteDp : ℝ := 1
theorem concreteDp_def : concreteDp = 1 := by rfl

/-- Concrete inhibitor intensity `I = 1`. -/
def concreteI : ℝ := 1
theorem concreteI_def : concreteI = 1 := by rfl

/-- Concrete final time `T = 1`. -/
def concreteT : ℝ := 1
theorem concreteT_def : concreteT = 1 := by rfl

/-- The concrete parameter tuple satisfies `ProstateBiologicalBounds`. -/
theorem concreteParams_prostateBiologicalBounds :
    ProstateBiologicalBounds concreteAs concreteTheta1 concreteB concreteK
      concreteDelta1 concreteDelta2 concreteW1 concreteW2 concreteBeta1
      concreteDp concreteI := by
  rw [prostateBiologicalBounds_def, concreteAs_def, concreteTheta1_def, concreteB_def,
    concreteK_def, concreteDelta1_def, concreteDelta2_def, concreteW1_def, concreteW2_def,
    concreteBeta1_def, concreteDp_def, concreteI_def]
  norm_num

/-- Strict positivity of `concreteAs`. -/
theorem concreteAs_pos : 0 < concreteAs := by rw [concreteAs_def]; norm_num

/-- Strict positivity of `concreteTheta1`. -/
theorem concreteTheta1_pos : 0 < concreteTheta1 := by rw [concreteTheta1_def]; norm_num

/-- Growth rate `γ(t) = (α_p(a(t)) - δ_p(a(t))) / 3` for the concrete parameter set. -/
def exactGamma (t : ℝ) : ℝ :=
  (adProlifRate (1 / 2) 1 (androgenLevel (1 / 100) (1 / 2) t) -
    adApoptosisRate (1 / 10) 2 1 (androgenLevel (1 / 100) (1 / 2) t)) / 3

theorem exactGamma_def :
    exactGamma = fun t ↦
      (adProlifRate (1 / 2) 1 (androgenLevel (1 / 100) (1 / 2) t) -
        adApoptosisRate (1 / 10) 2 1 (androgenLevel (1 / 100) (1 / 2) t)) / 3 := by rfl

@[simp]
theorem exactGamma_apply (t : ℝ) :
    exactGamma t =
      (adProlifRate (1 / 2) 1 (androgenLevel (1 / 100) (1 / 2) t) -
        adApoptosisRate (1 / 10) 2 1 (androgenLevel (1 / 100) (1 / 2) t)) / 3 := by rfl

private theorem exactGamma_eq_rational (t : ℝ) :
    exactGamma t = 3 / 10 - 1 / (5 * (androgenLevel (1 / 100) (1 / 2) t + 1)) := by
  rw [exactGamma_apply, adProlifRate_apply, adApoptosisRate_apply]
  have hden : androgenLevel (1 / 100) (1 / 2) t + 1 ≠ 0 := by
    linarith [androgenLevel_pos (1 / 100) (1 / 2) t (by norm_num)]
  field_simp; ring

/-- Smoothness (`C^ω`) of `exactGamma` on `ℝ`. -/
theorem contDiff_exactGamma : ContDiff ℝ ⊤ exactGamma := by
  have h1 := contDiff_adProlifRate_androgenLevel (1 / 100) (1 / 2) (1 / 2) 1 (by norm_num) one_pos
  have h2 := contDiff_adApoptosisRate_androgenLevel (1 / 100) (1 / 2) (1 / 10) 2 1
    (by norm_num) one_pos
  rw [exactGamma_def]; exact (h1.sub h2).div_const 3

/-- Exact tumor radius `R(t) = exp(∫ s in 0..t, γ(s))`. -/
def exactR (t : ℝ) : ℝ := Real.exp (∫ s in (0 : ℝ)..t, exactGamma s)
theorem exactR_def : exactR = fun t ↦ Real.exp (∫ s in (0 : ℝ)..t, exactGamma s) := by rfl
@[simp] theorem exactR_apply (t : ℝ) :
    exactR t = Real.exp (∫ s in (0 : ℝ)..t, exactGamma s) := by rfl

/-- Constant unit AD cell fraction `p(ρ, t) ≡ 1`. -/
def exactP (_ _ : ℝ) : ℝ := 1
theorem exactP_def : exactP = fun _ _ ↦ (1 : ℝ) := by rfl
@[simp] theorem exactP_apply (ρ t : ℝ) : exactP ρ t = 1 := by rfl

/-- Exact velocity field `v(ρ, t) = R(t) * (ρ + 1) * γ(t) / 2`. -/
def exactV (ρ t : ℝ) : ℝ := exactR t * (ρ + 1) * exactGamma t / 2
theorem exactV_def : exactV = fun ρ t ↦ exactR t * (ρ + 1) * exactGamma t / 2 := by rfl
@[simp] theorem exactV_apply (ρ t : ℝ) :
    exactV ρ t = exactR t * (ρ + 1) * exactGamma t / 2 := by rfl

/-- Uniform bounds `1 / 6 ≤ exactGamma t ≤ 1 / 3` on `[0, 1]`. -/
theorem exactGamma_bounds :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 / 6 ≤ exactGamma t ∧ exactGamma t ≤ 1 / 3 := by
  intro t _
  rw [exactGamma_eq_rational]
  have hden : (3 / 2 : ℝ) < androgenLevel (1 / 100) (1 / 2) t + 1 := by
    linarith [androgenLevel_gt (1 / 100) (1 / 2) t]
  have hinv_pos : 0 < 1 / (5 * (androgenLevel (1 / 100) (1 / 2) t + 1)) := by positivity
  have hinv_lt : 1 / (5 * (androgenLevel (1 / 100) (1 / 2) t + 1)) < 2 / 15 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  exact ⟨by linarith, by linarith⟩

/-- Derivative of `exactGamma` at any `t : ℝ`. -/
theorem hasDerivAt_exactGamma (t : ℝ) :
    HasDerivAt exactGamma
      (-(1 / 100) * Real.exp (-(1 / 100 : ℝ) * t) /
        (5 * (androgenLevel (1 / 100) (1 / 2) t + 1) ^ 2)) t := by
  have hexp : HasDerivAt (fun s ↦ Real.exp (-(1 / 100 : ℝ) * s))
      (Real.exp (-(1 / 100 : ℝ) * t) * (-(1 / 100 : ℝ))) t := by
    simpa using ((hasDerivAt_id t).const_mul (-(1 / 100 : ℝ))).exp
  have ha : HasDerivAt (fun s ↦ androgenLevel (1 / 100) (1 / 2) s + 1)
      (Real.exp (-(1 / 100 : ℝ) * t) * (-(1 / 100 : ℝ))) t := by
    have hEq : (fun s ↦ androgenLevel (1 / 100) (1 / 2) s + 1) =
        (fun s ↦ Real.exp (-(1 / 100 : ℝ) * s) + (1 / 2 + 1)) := by
      funext s; simp [androgenLevel_apply]; ring
    rw [hEq]; exact hexp.add_const (1 / 2 + 1)
  have h5den0 : 5 * (androgenLevel (1 / 100) (1 / 2) t + 1) ≠ 0 :=
    mul_ne_zero (by norm_num) (by linarith [androgenLevel_pos (1 / 100) (1 / 2) t (by norm_num)])
  have hsub := (hasDerivAt_const t (3 / 10 : ℝ)).sub
    ((hasDerivAt_const t (1 : ℝ)).div (ha.const_mul 5) h5den0)
  have hEq : exactGamma =
      fun s ↦ 3 / 10 - 1 / (5 * (androgenLevel (1 / 100) (1 / 2) s + 1)) :=
    funext exactGamma_eq_rational
  have hval : 0 - (0 * (5 * (androgenLevel (1 / 100) (1 / 2) t + 1)) -
      1 * (5 * (Real.exp (-(1 / 100 : ℝ) * t) * (-(1 / 100 : ℝ))))) /
      (5 * (androgenLevel (1 / 100) (1 / 2) t + 1)) ^ 2 =
      -(1 / 100) * Real.exp (-(1 / 100 : ℝ) * t) /
        (5 * (androgenLevel (1 / 100) (1 / 2) t + 1) ^ 2) := by field_simp; ring
  rw [hEq, ← hval]; exact hsub

/-- Bound `|deriv exactGamma t| ≤ 1 / 1125` on `[0, 1]`. -/
theorem abs_deriv_exactGamma_le :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, |deriv exactGamma t| ≤ 1 / 1125 := by
  intro t ht
  rw [(hasDerivAt_exactGamma t).deriv]
  have ha : (3 / 2 : ℝ) < androgenLevel (1 / 100) (1 / 2) t + 1 := by
    linarith [androgenLevel_gt (1 / 100) (1 / 2) t]
  have hden_lb : (45 / 4 : ℝ) ≤ 5 * (androgenLevel (1 / 100) (1 / 2) t + 1) ^ 2 := by nlinarith
  have hexp_pos : 0 < Real.exp (-(1 / 100 : ℝ) * t) := Real.exp_pos _
  have hexp_le : Real.exp (-(1 / 100 : ℝ) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have ht0 : 0 ≤ t := ht.1; nlinarith)
  have hden_pos : 0 < 5 * (androgenLevel (1 / 100) (1 / 2) t + 1) ^ 2 := by positivity
  rw [abs_div, abs_of_pos hden_pos, abs_mul, abs_neg, abs_of_pos (by norm_num),
    abs_of_pos hexp_pos, div_le_iff₀ hden_pos]
  nlinarith

/-- Derivative of `exactR` at any `t : ℝ`: `R'(t) = R(t) * γ(t)`. -/
theorem hasDerivAt_exactR (t : ℝ) : HasDerivAt exactR (exactR t * exactGamma t) t := by
  have hcont : Continuous exactGamma := contDiff_exactGamma.continuous
  have hint := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  simpa [exactR_def] using hint.exp

/-- Lower bound `1 ≤ exactR t` for `t ∈ [0, 1]`. -/
theorem exactR_ge_one : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 ≤ exactR t := by
  intro t ht
  rw [exactR_apply]
  refine Real.one_le_exp (intervalIntegral.integral_nonneg ht.1 fun s _ ↦ ?_)
  have ha := androgenLevel_gt (1 / 100) (1 / 2) s
  rw [exactGamma_eq_rational]
  have hinv : 1 / (5 * (androgenLevel (1 / 100) (1 / 2) s + 1)) < 2 / 15 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  linarith

/-- Second derivative formula `HasDerivAt (deriv exactR)` on `ℝ`. -/
theorem hasDerivAt_deriv_exactR (t : ℝ) :
    HasDerivAt (deriv exactR) (exactR t * (exactGamma t ^ 2 + deriv exactGamma t)) t := by
  have hEq : deriv exactR = fun s ↦ exactR s * exactGamma s := funext fun s ↦
    (hasDerivAt_exactR s).deriv
  have hprod := (hasDerivAt_exactR t).mul (hasDerivAt_exactGamma t)
  have hval : (exactR t * exactGamma t) * exactGamma t + exactR t *
      (-(1 / 100) * Real.exp (-(1 / 100 : ℝ) * t) /
        (5 * (androgenLevel (1 / 100) (1 / 2) t + 1) ^ 2)) =
      exactR t * (exactGamma t ^ 2 + deriv exactGamma t) := by
    rw [(hasDerivAt_exactGamma t).deriv]; ring
  rw [hEq, ← hval]; exact hprod

/-- Uniform lower bound `1 / 40 ≤ deriv (deriv exactR) t` on `[0, 1]`. -/
theorem exactR_second_deriv_ge :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 / 40 ≤ deriv (deriv exactR) t := by
  intro t ht
  rw [(hasDerivAt_deriv_exactR t).deriv]
  have hg : 1 / 6 ≤ exactGamma t := (exactGamma_bounds t ht).1
  have hdg : -(1 / 1125 : ℝ) ≤ deriv exactGamma t :=
    (abs_le.mp (abs_deriv_exactGamma_le t ht)).1
  have hR : 1 ≤ exactR t := exactR_ge_one t ht
  have hg2 : (1 / 36 : ℝ) ≤ exactGamma t ^ 2 := by nlinarith
  have hsum : (1 / 40 : ℝ) ≤ exactGamma t ^ 2 + deriv exactGamma t := by linarith
  nlinarith

/-- Smoothness (`C^n`) of `exactR` for every `n : ℕ`. -/
theorem contDiff_nat_exactR : ∀ n : ℕ, ContDiff ℝ n exactR
  | 0 => contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_exactR t).continuousAt)
  | n + 1 => by
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun t ↦ (hasDerivAt_exactR t).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
      have hEq : deriv exactR = fun s ↦ exactR s * exactGamma s := funext fun s ↦
        (hasDerivAt_exactR s).deriv
      rw [hEq]
      exact (contDiff_nat_exactR n).mul (contDiff_exactGamma.of_le le_top)

/-- `C^∞` smoothness of `exactR` on `ℝ`. -/
theorem contDiff_exactR_infty : ContDiff ℝ ∞ exactR := contDiff_infty.mpr contDiff_nat_exactR

/-- `C^2` smoothness of `exactR` on `ℝ`. -/
theorem contDiff_exactR_two : ContDiff ℝ 2 exactR := contDiff_nat_exactR 2

/-- `C^3` smoothness of `exactR` on `[0, 1]`. -/
theorem contDiffOn_exactR_three : ContDiffOn ℝ 3 exactR (Set.Icc 0 1) :=
  (contDiff_nat_exactR 3).contDiffOn

/-- Verification that `(exactP, exactV, exactR)` solves the front-fixed tumor model with the
concrete parameters (`I = 1`, `p₀ ≡ 1`, `T = 1`). -/
theorem exactSolution_solvesFrontFixed :
    SolvesFrontFixedTumorProblem (1 / 2) (1 / 2) (1 / 100) 1 (1 / 10) (1 / 5) 2 (1 / 2)
      (1 / 10) 1 1 1 (fun _ ↦ 1) exactP exactV exactR := by
  rw [solvesFrontFixedTumorProblem_def]
  refine ⟨by norm_num, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [exactR_apply]
  · intro t _
    refine ⟨by rw [exactR_apply]; exact Real.exp_pos _, ?_⟩
    have hV : exactV 1 t = exactR t * exactGamma t := by simp [exactV_apply]; ring
    rw [hV]; exact hasDerivAt_exactR t
  · intro ρ _; rfl
  · intro t _; simp [exactP_def, deriv_const]
  · intro t _; simp [exactV_apply]
  · intro ρ _ t _
    have hdt : deriv (fun s ↦ exactP ρ s) t = 0 := by simp [exactP_def]
    have hdr : deriv (fun x ↦ exactP x t) ρ = 0 := by simp [exactP_def]
    have hd2 : deriv (fun x ↦ (x + 1) ^ 2 * deriv (fun y ↦ exactP y t) x) ρ = 0 := by
      simp [exactP_def]
    rw [hdt, hdr, hd2]; simp [tumorReaction_apply, exactP_apply]
  · intro ρ _ t _
    have hEq : (fun x ↦ (x + 1) ^ 2 * exactV x t * exactP x t) =
        fun x ↦ (exactR t * exactGamma t / 2) * (x + 1) ^ 3 := by
      funext x; simp [exactV_apply, exactP_apply]; ring
    have hpow : HasDerivAt (fun x : ℝ ↦ (x + 1) ^ 3) (3 * (ρ + 1) ^ 2) ρ := by
      simpa using ((hasDerivAt_id ρ).add_const 1).fun_pow 3
    have hd : deriv (fun x ↦ (x + 1) ^ 2 * exactV x t * exactP x t) ρ =
        (exactR t * exactGamma t / 2) * (3 * (ρ + 1) ^ 2) := by
      rw [hEq]; exact (hpow.const_mul (exactR t * exactGamma t / 2)).deriv
    rw [hd, tumorVelocityRhs_apply, exactP_apply, exactGamma_apply]; ring

/-- Smoothness (`C^ω`) of the second spatial derivative of `exactP`. -/
theorem contDiff_exactP_space_deriv2 (t : ℝ) :
    ContDiff ℝ ⊤ (fun ρ : ℝ ↦ deriv (fun x ↦ deriv (fun y ↦ exactP y t) x) ρ) := by
  have hEq : (fun ρ : ℝ ↦ deriv (fun x ↦ deriv (fun y ↦ exactP y t) x) ρ) = fun _ ↦ 0 := by
    funext ρ; simp [exactP_def]
  rw [hEq]; exact contDiff_const

end Papers.arxiv_2203_16453
