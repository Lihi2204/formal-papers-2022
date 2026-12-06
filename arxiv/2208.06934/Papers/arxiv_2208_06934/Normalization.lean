module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Chuaqui, Rodrigo Hernández,
   "Families of Homomorphic Mappings in the Polydisk", arXiv:2208.06934,
   https://arxiv.org/abs/2208.06934. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Papers.arxiv_2208_06934.Preliminaries
public import Papers.arxiv_2208_06934.SchwarzianNorm
public import Papers.arxiv_2208_06934.MoebiusNormalization
public import Papers.arxiv_2208_06934.SturmBarrier

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2208_06934.ODEComparison
import Papers.arxiv_2208_06934.PolydiskFamilies
import Papers.arxiv_2208_06934.SchwarzianBounds
import Papers.arxiv_2208_06934.SchwarzianIntegrability

/-!
# Section 3 Part 1: PDE Growth Bounds, Compactness, Holomorphic Radius, and Covering

This module formalizes the first half of Section 3 (lines 538–671) of Martin Chuaqui and
Rodrigo Hernández, *Families of Homomorphic Mappings in the Polydisk* (`arXiv:2208.06934`),
proved in Lean under standard Lean axioms.

## Main declarations

* `lemma33A`, `lemma33B`, `lemma33Gamma`, `lemma33_pde_solution_bounds`,
  `lemma33_normalizedPDESol_bounds`: growth bounds for normalized solutions `u(0) = 1`, `∇u(0) = 0`
  of canonical completely integrable Schwarzian PDE systems with `‖P‖ ≤ α`.
* `corollary34_compactness`: Montel compactness of normalized solutions and coefficient tensors
  under a uniform Schwarzian bound `‖P‖ ≤ α`.
* `holomorphicRadius`, `holomorphicRadius_mem_Ioc`, `lemma35_normalizedPDESol_ne_zero`,
  `lemma35_normalizedMap_holomorphic_and_biholomorphic`: uniform positive radius `r₀(n, α)` on
  which `u ≠ 0` and every `g ∈ 𝓕_{α,0}` is holomorphic and locally biholomorphic.
* `coveringRadius`, `coveringRadius_pos`, `theorem36_finite_order_and_covering`: finiteness of
  the order `λ_α`, uniform Euclidean ball covering by `𝓕_{α,0}`, and uniform `s₀ / 2` covering
  by `𝓕_α`.

## Source correspondence

* Lemma 3.3: `lemma33A`, `lemma33B`, `lemma33Gamma`,
  `lemma33_pde_solution_bounds`, `lemma33_normalizedPDESol_bounds`.
* Corollary 3.4: `corollary34_compactness`.
* Lemma 3.5: `holomorphicRadius`, `lemma35_normalizedPDESol_ne_zero`,
  `lemma35_normalizedMap_holomorphic_and_biholomorphic`.
* Theorem 3.6: `coveringRadius`, `theorem36_finite_order_and_covering`.

## Formalization Notes

* Lemma 3.3, Corollary 3.4, Lemma 3.5, and Theorem 3.6 require `2 ≤ n` (for `n = 1`, Oda's
  Schwarzian `S^k_{ij} f` vanishes identically; see `README.md#formalization-notes`). Note
  that both `2γ = a + √(1 + b + a^2) - 1` (line 586, formalized here) and the printed formula
  `2γ = √(1 + b + a^2) - 1` (line 547, formalized in `PrintedGrowthBounds.lean`) hold for `2 ≤ n`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped Matrix intervalIntegral

namespace Papers.arxiv_2208_06934

/-! ### Private Helpers -/

/-- Continuous `ℝ`-linear map embedding `Fin n → ℂ` into `EuclideanSpace ℂ (Fin n)`. -/
private def toEuclidCLM (n : ℕ) : (Fin n → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin n) :=
  { toFun := fun x ↦ (WithLp.toLp 2 x : EuclideanSpace ℂ (Fin n))
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := (PiLp.lipschitzWith_toLp 2 (fun _ : Fin n ↦ ℂ)).continuous }

private lemma continuousOn_sum {ι α E : Type*} [TopologicalSpace α] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] (s : Finset ι) {f : ι → α → E} {t : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self _ _)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum {ι α E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → α → E} {l : Filter α} {b : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self _ _)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma cPartial_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    {g : ι → (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hg : ∀ a ∈ s, DifferentiableAt ℂ (g a) z) (i : Fin n) :
    cPartial i (fun w ↦ ∑ a ∈ s, g a w) z = ∑ a ∈ s, cPartial i (g a) z := by
  have hsum : HasFDerivAt (fun w ↦ ∑ a ∈ s, g a w) (∑ a ∈ s, fderiv ℂ (g a) z) z :=
    HasFDerivAt.fun_sum fun a ha ↦ (hg a ha).hasFDerivAt
  simp only [cPartial_def, hsum.fderiv, sum_apply]

/-- Radial point `(t : ℂ) • ζ` lies in `polydisk n` when `‖ζ‖ = 1` and `t ∈ Ioo (-1) 1`. -/
private lemma radial_mem_polydisk {n : ℕ} {ζ : Fin n → ℂ} (hζ : ‖ζ‖ = 1) {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) : (t : ℂ) • ζ ∈ polydisk n := by
  rw [polydisk_def, mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_eq_abs, hζ, mul_one]
  exact abs_lt.mpr ht

/-- For `t ∈ Ico 0 1` and `‖ζ‖ = 1`, `‖(t : ℂ) • ζ‖ = t`. -/
private lemma norm_radial_eq {n : ℕ} {ζ : Fin n → ℂ} (hζ : ‖ζ‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖(t : ℂ) • ζ‖ = t := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht, hζ, mul_one]

/-- Derivative of `s ↦ g ((s : ℂ) • ζ)` at `t ∈ Ioo (-1) 1` when `g` is holomorphic on
`polydisk n`. -/
private lemma hasDerivAt_comp_radial {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : (Fin n → ℂ) → E} (hg : DifferentiableOn ℂ g (polydisk n)) {ζ : Fin n → ℂ}
    (hζ : ‖ζ‖ = 1) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ g ((s : ℂ) • ζ)) (fderiv ℂ g ((t : ℂ) • ζ) ζ) t := by
  have hg_at : DifferentiableAt ℂ g ((t : ℂ) • ζ) :=
    hg.differentiableAt ((isOpen_polydisk n).mem_nhds (radial_mem_polydisk hζ ht))
  have hsc : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)
  have hline : HasDerivAt (fun s : ℝ ↦ (s : ℂ) • ζ) ζ t := by
    simpa using hsc.smul_const ζ
  simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars'] using
    (hg_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hline

/-- Extract `0 ≤ α` from `polydiskPDEBounded S α`. -/
private lemma alpha_nonneg_of_polydiskPDEBounded {n : ℕ} {S : SchwarzianPDE n} {α : ℝ}
    (hS : polydiskPDEBounded S α) : 0 ≤ α := by
  rw [polydiskPDEBounded_def] at hS
  exact (hasPDEBound_iff S α).mp hS.2 |>.1

/-- Boundedness of `S.P` entries on `polydiskR n ρ` for `polydiskPDEBounded S α`. -/
private lemma norm_pde_P_le_of_mem_polydiskR {n : ℕ} {S : SchwarzianPDE n} {α : ℝ}
    (hS : polydiskPDEBounded S α) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) {z : Fin n → ℂ}
    (hz : z ∈ polydiskR n ρ) (k i j : Fin n) :
    ‖S.P k i j z‖ ≤ Real.sqrt 2 * α / (1 - ρ ^ 2) := by
  have hα : 0 ≤ α := alpha_nonneg_of_polydiskPDEBounded hS
  have hz_norm : ‖z‖ < ρ := by simpa [polydiskR_def, mem_ball_zero_iff] using hz
  have hz_poly : z ∈ polydisk n := polydiskR_subset_polydisk hρ.2.le hz
  have hden_pos : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hS' := hS
  rw [polydiskPDEBounded_def] at hS'
  have hcan := hS'.1.1
  by_cases hki : k = i
  · subst hki
    have hle := one_sub_norm_sq_mul_norm_pde_P_le hcan hS'.2.1 hS'.2.2 hz_poly k j
    rw [hcan.2.1 z hz_poly k j k] at hle
    have hzj_le : ‖z j‖ ≤ ρ := (norm_le_pi_norm z j).trans hz_norm.le
    have h1j : 1 - ρ ^ 2 ≤ 1 - ‖z j‖ ^ 2 := by nlinarith [norm_nonneg (z j)]
    have hmul : (1 - ρ ^ 2) * ‖S.P k k j z‖ ≤ Real.sqrt 2 * α :=
      (mul_le_mul_of_nonneg_right h1j (norm_nonneg _)).trans hle
    exact (le_div_iff₀ hden_pos).mpr (by linarith [mul_comm (1 - ρ ^ 2) ‖S.P k k j z‖])
  · by_cases hkj : k = j
    · subst hkj
      have hle := one_sub_norm_sq_mul_norm_pde_P_le hcan hS'.2.1 hS'.2.2 hz_poly k i
      have hzi_le : ‖z i‖ ≤ ρ := (norm_le_pi_norm z i).trans hz_norm.le
      have h1i : 1 - ρ ^ 2 ≤ 1 - ‖z i‖ ^ 2 := by nlinarith [norm_nonneg (z i)]
      have hmul : (1 - ρ ^ 2) * ‖S.P k i k z‖ ≤ Real.sqrt 2 * α :=
        (mul_le_mul_of_nonneg_right h1i (norm_nonneg _)).trans hle
      exact (le_div_iff₀ hden_pos).mpr (by linarith [mul_comm (1 - ρ ^ 2) ‖S.P k i k z‖])
    · have hp0 : S.P k i j z = 0 :=
        pde_P_eq_zero_of_ne hcan hS'.1.2.1 hS'.2.1 hS'.2.2 hz_poly hki hkj
      rw [hp0, norm_zero]
      positivity

/-- Uniform bound on `S.P0` entries on `polydiskR n ρ` for `2 ≤ n` and `polydiskPDEBounded S α`. -/
private lemma norm_pde_P0_le_of_mem_polydiskR {n : ℕ} (hn : 2 ≤ n) {S : SchwarzianPDE n} {α : ℝ}
    (hS : polydiskPDEBounded S α) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) {z : Fin n → ℂ}
    (hz : z ∈ polydiskR n ρ) (i j : Fin n) :
    ‖S.P0 i j z‖ ≤ (4 * Real.sqrt 2 * α + 2 * (n : ℝ) * α ^ 2) / (1 - ρ ^ 2) ^ 2 := by
  have hα : 0 ≤ α := alpha_nonneg_of_polydiskPDEBounded hS
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1_ge : (1 : ℝ) ≤ (n : ℝ) - 1 := by linarith
  have hz_norm : ‖z‖ < ρ := by simpa [polydiskR_def, mem_ball_zero_iff] using hz
  have hz_poly : z ∈ polydisk n := polydiskR_subset_polydisk hρ.2.le hz
  have hden_pos : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hz_den_le : (1 - ρ ^ 2) ^ 2 ≤ (1 - ‖z‖ ^ 2) ^ 2 := by
    have h1 : 1 - ρ ^ 2 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    exact pow_le_pow_left₀ hden_pos.le h1 2
  by_cases hij : i = j
  · subst hij
    have hle := norm_pde_P0_diag_le hn hS hz_poly i
    have hden_le : (1 - ρ ^ 2) ^ 2 ≤ ((n : ℝ) - 1) * (1 - ‖z‖ ^ 2) ^ 2 := by
      calc (1 - ρ ^ 2) ^ 2 = 1 * (1 - ρ ^ 2) ^ 2 := (one_mul _).symm
        _ ≤ ((n : ℝ) - 1) * (1 - ‖z‖ ^ 2) ^ 2 :=
            mul_le_mul hn1_ge hz_den_le (sq_nonneg _) (by linarith)
    exact hle.trans (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hden_pos) hden_le)
  · have hle := norm_pde_P0_offDiag_le hS hz_poly hij
    have hnum_le : 2 * Real.sqrt 2 * α + 2 * α ^ 2 ≤
        4 * Real.sqrt 2 * α + 2 * (n : ℝ) * α ^ 2 := by
      have h1 : 2 * Real.sqrt 2 * α ≤ 4 * Real.sqrt 2 * α := by
        nlinarith [Real.sqrt_nonneg 2, hα]
      have h2 : 2 * α ^ 2 ≤ 2 * (n : ℝ) * α ^ 2 := by
        nlinarith [sq_nonneg α]
      linarith
    calc ‖S.P0 i j z‖
        ≤ (2 * Real.sqrt 2 * α + 2 * α ^ 2) / (1 - ‖z‖ ^ 2) ^ 2 := hle
      _ ≤ (4 * Real.sqrt 2 * α + 2 * (n : ℝ) * α ^ 2) / (1 - ‖z‖ ^ 2) ^ 2 :=
          div_le_div_of_nonneg_right hnum_le (sq_nonneg _)
      _ ≤ (4 * Real.sqrt 2 * α + 2 * (n : ℝ) * α ^ 2) / (1 - ρ ^ 2) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hden_pos) hz_den_le

/-! ### 1. PDE Growth Bounds (Lemma 3.3) -/

/-- Auxiliary parameter `a(n, α) = 0.8 n √n α` for the PDE growth comparison. -/
@[expose, nolint defsWithUnderscore]
def lemma33A (n : ℕ) (α : ℝ) : ℝ := 0.8 * (n : ℝ) * Real.sqrt n * α

/-- Explicit formula for `lemma33A`. -/
lemma lemma33A_def (n : ℕ) (α : ℝ) :
    lemma33A n α = 0.8 * (n : ℝ) * Real.sqrt n * α := by rfl

/-- Nonnegativity of `lemma33A n α` when `0 ≤ α`. -/
lemma lemma33A_nonneg {n : ℕ} {α : ℝ} (hα : 0 ≤ α) : 0 ≤ lemma33A n α := by
  rw [lemma33A_def]; positivity

/-- Auxiliary parameter `b(n, α) = 2 (3 + 2 α) √n a(n, α)` for the PDE growth comparison. -/
@[expose, nolint defsWithUnderscore]
def lemma33B (n : ℕ) (α : ℝ) : ℝ := 2 * (3 + 2 * α) * Real.sqrt n * lemma33A n α

/-- Explicit formula for `lemma33B`. -/
lemma lemma33B_def (n : ℕ) (α : ℝ) :
    lemma33B n α = 2 * (3 + 2 * α) * Real.sqrt n * lemma33A n α := by rfl

/-- Nonnegativity of `lemma33B n α` when `0 ≤ α`. -/
lemma lemma33B_nonneg {n : ℕ} {α : ℝ} (hα : 0 ≤ α) : 0 ≤ lemma33B n α := by
  rw [lemma33B_def]
  have ha : 0 ≤ lemma33A n α := lemma33A_nonneg hα
  positivity

/-- Growth exponent `γ(n, α) = (a + √(1 + b + a^2) - 1) / 2` for normalized PDE solutions. -/
@[expose, nolint defsWithUnderscore]
def lemma33Gamma (n : ℕ) (α : ℝ) : ℝ :=
  (lemma33A n α + Real.sqrt (1 + lemma33B n α + lemma33A n α ^ 2) - 1) / 2

/-- Explicit formula for `lemma33Gamma`. -/
lemma lemma33Gamma_def (n : ℕ) (α : ℝ) :
    lemma33Gamma n α =
      (lemma33A n α + Real.sqrt (1 + lemma33B n α + lemma33A n α ^ 2) - 1) / 2 := by rfl

/-- Nonnegativity of `lemma33Gamma n α` when `0 ≤ α`. -/
lemma lemma33Gamma_nonneg {n : ℕ} {α : ℝ} (hα : 0 ≤ α) : 0 ≤ lemma33Gamma n α := by
  rw [lemma33Gamma_def]
  have ha : 0 ≤ lemma33A n α := lemma33A_nonneg hα
  have hb : 0 ≤ lemma33B n α := lemma33B_nonneg hα
  have h1 : 1 ≤ Real.sqrt (1 + lemma33B n α + lemma33A n α ^ 2) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + lemma33B n α + lemma33A n α ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [sq_nonneg (lemma33A n α)])
  linarith

/-- **Pointwise growth and gradient bounds for normalized solutions of canonical Schwarzian PDEs**
when `2 ≤ n`: if `polydiskPDEBounded S α` and `u` solves `S` on `polydisk n` with `u 0 = 1` and
`cGrad u 0 = 0`, then for all `z ∈ polydisk n`,
`‖u z‖ ≤ 2 * ((1 + ‖z‖) / (1 - ‖z‖)) ^ γ` and
`euclidNorm (cGrad u z) ≤ 2 * (1 + 2 * γ) / (1 - ‖z‖^2) * ((1 + ‖z‖) / (1 - ‖z‖)) ^ γ`. -/
theorem lemma33_pde_solution_bounds {n : ℕ} (hn : 2 ≤ n) {S : SchwarzianPDE n} {α : ℝ}
    (hS : polydiskPDEBounded S α) {u : (Fin n → ℂ) → ℂ} (hu : S.IsSolution (polydisk n) u)
    (hu0 : u 0 = 1) (hgrad0 : cGrad u 0 = 0) {z : Fin n → ℂ} (hz : z ∈ polydisk n) :
    ‖u z‖ ≤ 2 * ((1 + ‖z‖) / (1 - ‖z‖)) ^ lemma33Gamma n α ∧
      euclidNorm (cGrad u z) ≤
        2 * (1 + 2 * lemma33Gamma n α) / (1 - ‖z‖ ^ 2) *
          ((1 + ‖z‖) / (1 - ‖z‖)) ^ lemma33Gamma n α := by
  have hα : 0 ≤ α := alpha_nonneg_of_polydiskPDEBounded hS
  have hγ_nn : 0 ≤ lemma33Gamma n α := lemma33Gamma_nonneg hα
  by_cases hz0 : z = 0
  · subst hz0
    simp only [norm_zero, add_zero, sub_zero, div_one, Real.one_rpow, mul_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, hu0, norm_one, hgrad0, euclidNorm_zero]
    exact ⟨by norm_num, by linarith⟩
  · have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hr_lt : ‖z‖ < 1 := by simpa [polydisk_def, mem_ball_zero_iff] using hz
    let r : ℝ := ‖z‖
    let ζ : Fin n → ℂ := ((r⁻¹ : ℝ) : ℂ) • z
    have hζ_norm : ‖ζ‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos),
        inv_mul_cancel₀ hr_pos.ne']
    have hrz_eq : (r : ℂ) • ζ = z := by
      dsimp only [ζ]
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr_pos.ne', Complex.ofReal_one,
        one_smul]
    let φ : ℝ → Fin n → ℂ := fun t ↦ cGrad u ((t : ℂ) • ζ)
    let phi' : ℝ → ℝ := fun t ↦ Real.sqrt n * euclidNorm (φ t)
    let phi : ℝ → ℝ := fun t ↦ 1 + ∫ τ in (0 : ℝ)..t, phi' τ
    have hdu_diff : ∀ j : Fin n, DifferentiableOn ℂ (cPartial j u) (polydisk n) :=
      fun j ↦ differentiableOn_cPartial (isOpen_polydisk n) hu.1 j
    have hφ_cont_ioo : ContinuousOn φ (Ioo (-1 : ℝ) 1) := by
      rw [continuousOn_pi]
      intro j
      have hc : ContinuousOn (fun t : ℝ ↦ cPartial j u ((t : ℂ) • ζ)) (Ioo (-1 : ℝ) 1) :=
        (hdu_diff j).continuousOn.comp
          ((Complex.continuous_ofReal.comp continuous_id).smul continuous_const).continuousOn
          (fun t ht ↦ radial_mem_polydisk hζ_norm ht)
      simpa only [φ, cGrad_apply] using hc
    have heuc_cont_ioo : ContinuousOn (fun t ↦ euclidNorm (φ t)) (Ioo (-1 : ℝ) 1) := by
      have heq : (fun t ↦ euclidNorm (φ t)) = fun t ↦ ‖toEuclidCLM n (φ t)‖ := by
        ext t; exact euclidNorm_eq_norm_toLp (φ t)
      rw [heq]
      exact ((toEuclidCLM n).continuous.comp_continuousOn hφ_cont_ioo).norm
    have hphi'_cont_ioo : ContinuousOn phi' (Ioo (-1 : ℝ) 1) :=
      continuousOn_const.mul heuc_cont_ioo
    have hico_sub : Ico (0 : ℝ) 1 ⊆ Ioo (-1 : ℝ) 1 := fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
    have hphi'_cont : ContinuousOn phi' (Ico 0 1) := hphi'_cont_ioo.mono hico_sub
    have hphi_deriv : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt phi (phi' t) (Ico 0 1) t := by
      intro t ht
      have ht_ioo : t ∈ Ioo (-1 : ℝ) 1 := hico_sub ht
      have hsub_uicc : uIcc 0 t ⊆ Ioo (-1 : ℝ) 1 := by
        rw [uIcc_of_le ht.1]
        exact fun s hs ↦ ⟨by linarith [hs.1], hs.2.trans_lt ht.2⟩
      have hint : IntervalIntegrable phi' volume 0 t :=
        (hphi'_cont_ioo.mono hsub_uicc).intervalIntegrable
      have hcont_at : ContinuousAt phi' t :=
        hphi'_cont_ioo.continuousAt (isOpen_Ioo.mem_nhds ht_ioo)
      have hsm : StronglyMeasurableAtFilter phi' (𝓝 t) := by
        rw [← nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds ht_ioo)]
        exact hphi'_cont_ioo.stronglyMeasurableAtFilter_nhdsWithin isOpen_Ioo.measurableSet t
      have hint_deriv := intervalIntegral.integral_hasDerivAt_right hint hsm hcont_at
      exact (hint_deriv.const_add 1).hasDerivWithinAt
    have hphi_nonneg : ∀ t ∈ Ico (0 : ℝ) 1, 0 ≤ phi t := fun t ht ↦ by
      have hint_nn : 0 ≤ ∫ τ in (0 : ℝ)..t, phi' τ :=
        intervalIntegral.integral_nonneg ht.1 fun τ _ ↦ mul_nonneg (Real.sqrt_nonneg _)
          (euclidNorm_nonneg _)
      dsimp only [phi]; linarith
    have hphi0 : phi 0 = 1 := by simp [phi]
    have hphi'0 : phi' 0 = 0 := by
      have h0 : φ 0 = 0 := by simp [φ, hgrad0]
      simp [phi', h0]
    have hu_le_phi : ∀ t ∈ Ico (0 : ℝ) 1, ‖u ((t : ℂ) • ζ)‖ ≤ phi t := by
      intro t ht
      let v : ℝ → ℂ := fun s ↦ u ((s : ℂ) • ζ)
      let v' : ℝ → ℂ := fun s ↦ ∑ i, ζ i * φ s i
      have hv_deriv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt v (v' s) s := by
        intro s hs
        rw [uIcc_of_le ht.1] at hs
        have hs_ioo : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2.trans_lt ht.2⟩
        refine (hasDerivAt_comp_radial hu.1 hζ_norm hs_ioo).congr_deriv ?_
        rw [fderiv_apply_eq_sum_cPartial]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [φ, smul_eq_mul]
      have hv'_cont : ContinuousOn v' (Icc 0 t) := by
        refine continuousOn_sum Finset.univ fun i _ ↦ continuousOn_const.mul ?_
        exact (continuous_apply i).continuousOn.comp
          (hφ_cont_ioo.mono fun s (hs : s ∈ Icc 0 t) ↦ ⟨by linarith [hs.1], hs.2.trans_lt ht.2⟩)
          (mapsTo_univ _ _)
      have hftc : v t - v 0 = ∫ τ in (0 : ℝ)..t, v' τ :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt hv_deriv
          ((hv'_cont.mono (by rw [uIcc_of_le ht.1])).intervalIntegrable)).symm
      have hv0 : v 0 = 1 := by simp [v, hu0]
      have hvt_eq : v t = 1 + ∫ τ in (0 : ℝ)..t, v' τ := by linear_combination hftc + hv0
      have hnorm_int : ‖∫ τ in (0 : ℝ)..t, v' τ‖ ≤ ∫ τ in (0 : ℝ)..t, ‖v' τ‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht.1
      have hnorm_pt : ∀ τ ∈ Icc (0 : ℝ) t, ‖v' τ‖ ≤ phi' τ := by
        intro τ _
        have h1 : ‖v' τ‖ ≤ euclidNorm ζ * euclidNorm (φ τ) :=
          norm_dotProduct_le_euclidNorm ζ (φ τ)
        have h2 : euclidNorm ζ ≤ Real.sqrt n := by
          simpa [hζ_norm] using euclidNorm_le_sqrt_mul_norm ζ
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (euclidNorm_nonneg _))
      have hint_le : ∫ τ in (0 : ℝ)..t, ‖v' τ‖ ≤ ∫ τ in (0 : ℝ)..t, phi' τ := by
        refine intervalIntegral.integral_mono_on ht.1
          ((hv'_cont.norm.mono (by rw [uIcc_of_le ht.1])).intervalIntegrable) ?_ hnorm_pt
        have hsub_t : Icc 0 t ⊆ Ico 0 1 := Icc_subset_Ico_right ht.2
        exact ((hphi'_cont.mono hsub_t).mono (by rw [uIcc_of_le ht.1])).intervalIntegrable
      calc ‖u ((t : ℂ) • ζ)‖ = ‖v t‖ := rfl
        _ = ‖1 + ∫ τ in (0 : ℝ)..t, v' τ‖ := by rw [hvt_eq]
        _ ≤ ‖(1 : ℂ)‖ + ‖∫ τ in (0 : ℝ)..t, v' τ‖ := norm_add_le _ _
        _ = 1 + ‖∫ τ in (0 : ℝ)..t, v' τ‖ := by rw [norm_one]
        _ ≤ 1 + ∫ τ in (0 : ℝ)..t, phi' τ := by linarith [hnorm_int, hint_le]
    let a : ℝ := lemma33A n α
    let b : ℝ := lemma33B n α
    have ha_nn : 0 ≤ a := lemma33A_nonneg hα
    have hb_nn : 0 ≤ b := lemma33B_nonneg hα
    have hphi'_ineq : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ < 1 →
        phi' t₂ - phi' t₁ ≤
          ∫ τ in t₁..t₂, (2 * a / (1 - τ ^ 2) * phi' τ + b / (1 - τ ^ 2) ^ 2 * phi τ) := by
      intro t₁ t₂ ht₁ h12 ht₂
      have hsub12 : Icc t₁ t₂ ⊆ Ioo (-1 : ℝ) 1 := fun τ hτ ↦
        ⟨by linarith [ht₁, hτ.1], hτ.2.trans_lt ht₂⟩
      let w : ℝ → EuclideanSpace ℂ (Fin n) := fun τ ↦ toEuclidCLM n (φ τ)
      let w' : ℝ → EuclideanSpace ℂ (Fin n) := fun τ ↦
        toEuclidCLM n
          ((pdeSliceMat S ζ ((τ : ℂ) • ζ))ᵀ *ᵥ φ τ +
            u ((τ : ℂ) • ζ) • pdeSliceVec S ζ ((τ : ℂ) • ζ))
      have hw_deriv : ∀ τ ∈ uIcc t₁ t₂, HasDerivAt w (w' τ) τ := by
        intro τ hτ
        rw [uIcc_of_le h12] at hτ
        have hτ_ioo := hsub12 hτ
        have hτ_poly : (τ : ℂ) • ζ ∈ polydisk n := radial_mem_polydisk hζ_norm hτ_ioo
        have hφ_deriv : HasDerivAt φ
            ((pdeSliceMat S ζ ((τ : ℂ) • ζ))ᵀ *ᵥ φ τ +
              u ((τ : ℂ) • ζ) • pdeSliceVec S ζ ((τ : ℂ) • ζ)) τ := by
          rw [hasDerivAt_pi]
          intro j
          have hj := hasDerivAt_comp_radial (hdu_diff j) hζ_norm hτ_ioo
          refine hj.congr_deriv ?_
          rw [fderiv_apply_eq_sum_cPartial (cPartial j u) ((τ : ℂ) • ζ) ζ]
          have hsum_pde : ∑ i, ζ i • cPartial i (cPartial j u) ((τ : ℂ) • ζ) =
              ∑ i, ζ i * (∑ k, S.P k i j ((τ : ℂ) • ζ) * φ τ k +
                S.P0 i j ((τ : ℂ) • ζ) * u ((τ : ℂ) • ζ)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [smul_eq_mul, ← cPartial2_def, hu.2 ((τ : ℂ) • ζ) hτ_poly i j]
            rfl
          rw [hsum_pde]
          simp only [mul_add, Finset.sum_add_distrib]
          rw [Pi.add_apply]
          congr 1
          · simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm, Matrix.mulVec, dotProduct]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Matrix.transpose_apply, pdeSliceMat_apply, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          · simp only [Pi.smul_apply, smul_eq_mul, pdeSliceVec_apply]
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        simpa [w, w', Function.comp_def] using
          (toEuclidCLM n).hasFDerivAt.comp_hasDerivAt τ hφ_deriv
      have hS' := hS
      rw [polydiskPDEBounded_def] at hS'
      have hw'_cont : ContinuousOn w' (Icc t₁ t₂) := by
        refine (toEuclidCLM n).continuous.continuousOn.comp ?_ (mapsTo_univ _ _)
        rw [continuousOn_pi]
        intro j
        have hmat_j : ContinuousOn
            (fun τ : ℝ ↦ ((pdeSliceMat S ζ ((τ : ℂ) • ζ))ᵀ *ᵥ φ τ) j) (Icc t₁ t₂) := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, pdeSliceMat_apply]
          refine continuousOn_sum Finset.univ fun k _ ↦ ?_
          have hrow : ContinuousOn (fun τ : ℝ ↦ ∑ i, ζ i * S.P k i j ((τ : ℂ) • ζ))
              (Icc t₁ t₂) := by
            refine continuousOn_sum Finset.univ fun i _ ↦ continuousOn_const.mul ?_
            exact (hS'.1.2.1.1 k i j).continuousOn.comp
              ((Complex.continuous_ofReal.comp continuous_id).smul continuous_const).continuousOn
              fun τ hτ ↦ radial_mem_polydisk hζ_norm (hsub12 hτ)
          have hφk : ContinuousOn (fun τ : ℝ ↦ φ τ k) (Icc t₁ t₂) :=
            (continuous_apply k).continuousOn.comp (hφ_cont_ioo.mono hsub12) (mapsTo_univ _ _)
          exact hrow.mul hφk
        have hvec_j : ContinuousOn
            (fun τ : ℝ ↦ u ((τ : ℂ) • ζ) * pdeSliceVec S ζ ((τ : ℂ) • ζ) j) (Icc t₁ t₂) := by
          have hu_c : ContinuousOn (fun τ : ℝ ↦ u ((τ : ℂ) • ζ)) (Icc t₁ t₂) :=
            hu.1.continuousOn.comp
              ((Complex.continuous_ofReal.comp continuous_id).smul continuous_const).continuousOn
              fun τ hτ ↦ radial_mem_polydisk hζ_norm (hsub12 hτ)
          have hvec : ContinuousOn (fun τ : ℝ ↦ pdeSliceVec S ζ ((τ : ℂ) • ζ) j) (Icc t₁ t₂) := by
            simp_rw [pdeSliceVec_apply]
            refine continuousOn_sum Finset.univ fun i _ ↦ continuousOn_const.mul ?_
            exact (hS'.1.2.1.2 i j).continuousOn.comp
              ((Complex.continuous_ofReal.comp continuous_id).smul continuous_const).continuousOn
              fun τ hτ ↦ radial_mem_polydisk hζ_norm (hsub12 hτ)
          exact hu_c.mul hvec
        simpa only [Pi.add_def, Pi.smul_apply, smul_eq_mul] using hmat_j.add hvec_j
      have hftc : w t₂ - w t₁ = ∫ τ in t₁..t₂, w' τ :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt hw_deriv
          ((hw'_cont.mono (by rw [uIcc_of_le h12])).intervalIntegrable)).symm
      have hnorm_sub : ‖w t₂‖ - ‖w t₁‖ ≤ ∫ τ in t₁..t₂, ‖w' τ‖ := by
        have htri : ‖w t₂‖ ≤ ‖w t₂ - w t₁‖ + ‖w t₁‖ := by
          simpa [sub_add_cancel] using norm_add_le (w t₂ - w t₁) (w t₁)
        have hnorm_int : ‖∫ τ in t₁..t₂, w' τ‖ ≤ ∫ τ in t₁..t₂, ‖w' τ‖ :=
          intervalIntegral.norm_integral_le_integral_norm h12
        rw [hftc] at htri
        linarith
      have hphi'_sub : phi' t₂ - phi' t₁ = Real.sqrt n * (‖w t₂‖ - ‖w t₁‖) := by
        have hw1 : ‖w t₁‖ = euclidNorm (φ t₁) := (euclidNorm_eq_norm_toLp (φ t₁)).symm
        have hw2 : ‖w t₂‖ = euclidNorm (φ t₂) := (euclidNorm_eq_norm_toLp (φ t₂)).symm
        dsimp only [phi']
        rw [hw1, hw2]; ring
      have hrhs_cont : ContinuousOn
          (fun τ ↦ 2 * a / (1 - τ ^ 2) * phi' τ + b / (1 - τ ^ 2) ^ 2 * phi τ) (Icc t₁ t₂) := by
        have h1_pos : ∀ τ ∈ Icc t₁ t₂, 0 < 1 - τ ^ 2 := fun τ hτ ↦ by
          nlinarith [ht₁.trans hτ.1, hτ.2.trans_lt ht₂]
        have hsub_ico : Icc t₁ t₂ ⊆ Ico 0 1 := fun τ hτ ↦ ⟨ht₁.trans hτ.1, hτ.2.trans_lt ht₂⟩
        have hphi_cont_ico : ContinuousOn phi (Ico 0 1) :=
          fun τ hτ ↦ (hphi_deriv τ hτ).continuousWithinAt
        have hphi_cont : ContinuousOn phi (Icc t₁ t₂) := hphi_cont_ico.mono hsub_ico
        refine ((continuousOn_const.div (continuousOn_const.sub (continuousOn_id.pow 2))
          fun τ hτ ↦ (h1_pos τ hτ).ne').mul (hphi'_cont.mono hsub_ico)).add ?_
        exact (continuousOn_const.div ((continuousOn_const.sub (continuousOn_id.pow 2)).pow 2)
          fun τ hτ ↦ pow_ne_zero 2 (h1_pos τ hτ).ne').mul hphi_cont
      have hpt_le : ∀ τ ∈ Icc t₁ t₂,
          Real.sqrt n * ‖w' τ‖ ≤
            2 * a / (1 - τ ^ 2) * phi' τ + b / (1 - τ ^ 2) ^ 2 * phi τ := by
        intro τ hτ
        have hτ_nonneg : 0 ≤ τ := ht₁.trans hτ.1
        have hτ_lt : τ < 1 := hτ.2.trans_lt ht₂
        have hτ_ico : τ ∈ Ico (0 : ℝ) 1 := ⟨hτ_nonneg, hτ_lt⟩
        have hden_pos : 0 < 1 - τ ^ 2 := by nlinarith
        let zτ : Fin n → ℂ := (τ : ℂ) • ζ
        have hzτ_poly : zτ ∈ polydisk n := radial_mem_polydisk hζ_norm (hico_sub hτ_ico)
        have hzτ_norm : ‖zτ‖ = τ := norm_radial_eq hζ_norm hτ_nonneg
        have hw'_norm : ‖w' τ‖ ≤
            euclidNorm ((pdeSliceMat S ζ zτ)ᵀ *ᵥ φ τ) +
              ‖u zτ‖ * euclidNorm (pdeSliceVec S ζ zτ) := by
          have heq : ‖w' τ‖ =
              euclidNorm ((pdeSliceMat S ζ zτ)ᵀ *ᵥ φ τ +
                u zτ • pdeSliceVec S ζ zτ) :=
            (euclidNorm_eq_norm_toLp _).symm
          rw [heq]
          exact (euclidNorm_add_le _ _).trans
            (by rw [euclidNorm_smul])
        have hmat_le : (1 - τ ^ 2) * euclidNorm ((pdeSliceMat S ζ zτ)ᵀ *ᵥ φ τ) ≤
            (2 * a) * euclidNorm (φ τ) := by
          have h1 := euclidNorm_pdeSliceMat_transpose_mulVec_le hS hzτ_poly hζ_norm.le (φ τ)
          rw [hzτ_norm] at h1
          refine h1.trans_eq ?_
          dsimp only [a, lemma33A]
          ring
        have hterm1 : Real.sqrt n * euclidNorm ((pdeSliceMat S ζ zτ)ᵀ *ᵥ φ τ) ≤
            2 * a / (1 - τ ^ 2) * phi' τ := by
          have hm : euclidNorm ((pdeSliceMat S ζ zτ)ᵀ *ᵥ φ τ) ≤
              2 * a / (1 - τ ^ 2) * euclidNorm (φ τ) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
            linarith [mul_comm (2 * a * euclidNorm (φ τ)) 1]
          calc Real.sqrt n * euclidNorm ((pdeSliceMat S ζ zτ)ᵀ *ᵥ φ τ)
              ≤ Real.sqrt n * (2 * a / (1 - τ ^ 2) * euclidNorm (φ τ)) :=
                mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg _)
            _ = 2 * a / (1 - τ ^ 2) * phi' τ := by dsimp only [phi']; ring
        have hvec_le : (1 - τ ^ 2) ^ 2 * euclidNorm (pdeSliceVec S ζ zτ) ≤
            (3 + 2 * α) * (2 * a) := by
          have h1 := euclidNorm_pdeSliceVec_le hn hS hzτ_poly hζ_norm.le
          have h2 := c1Const_mul_add_c2Const_mul_sq_le hn hα
          rw [hzτ_norm] at h1
          refine (h1.trans h2).trans_eq ?_
          dsimp only [a, lemma33A]
          ring
        have hterm2 : Real.sqrt n * (‖u zτ‖ * euclidNorm (pdeSliceVec S ζ zτ)) ≤
            b / (1 - τ ^ 2) ^ 2 * phi τ := by
          have hvec' : Real.sqrt n * euclidNorm (pdeSliceVec S ζ zτ) ≤ b / (1 - τ ^ 2) ^ 2 := by
            rw [le_div_iff₀ (sq_pos_of_pos hden_pos)]
            calc Real.sqrt n * euclidNorm (pdeSliceVec S ζ zτ) * (1 - τ ^ 2) ^ 2
                = Real.sqrt n * ((1 - τ ^ 2) ^ 2 * euclidNorm (pdeSliceVec S ζ zτ)) := by ring
              _ ≤ Real.sqrt n * ((3 + 2 * α) * (2 * a)) :=
                  mul_le_mul_of_nonneg_left hvec_le (Real.sqrt_nonneg _)
              _ = b := by dsimp only [b, lemma33B]; ring
          calc Real.sqrt n * (‖u zτ‖ * euclidNorm (pdeSliceVec S ζ zτ))
              = ‖u zτ‖ * (Real.sqrt n * euclidNorm (pdeSliceVec S ζ zτ)) := by ring
            _ ≤ phi τ * (b / (1 - τ ^ 2) ^ 2) :=
                mul_le_mul (hu_le_phi τ hτ_ico) hvec'
                  (mul_nonneg (Real.sqrt_nonneg _) (euclidNorm_nonneg _)) (hphi_nonneg τ hτ_ico)
            _ = b / (1 - τ ^ 2) ^ 2 * phi τ := by ring
        calc Real.sqrt n * ‖w' τ‖
            ≤ Real.sqrt n * (euclidNorm ((pdeSliceMat S ζ zτ)ᵀ *ᵥ φ τ) +
                ‖u zτ‖ * euclidNorm (pdeSliceVec S ζ zτ)) :=
              mul_le_mul_of_nonneg_left hw'_norm (Real.sqrt_nonneg _)
          _ = Real.sqrt n * euclidNorm ((pdeSliceMat S ζ zτ)ᵀ *ᵥ φ τ) +
                Real.sqrt n * (‖u zτ‖ * euclidNorm (pdeSliceVec S ζ zτ)) := by ring
          _ ≤ 2 * a / (1 - τ ^ 2) * phi' τ + b / (1 - τ ^ 2) ^ 2 * phi τ :=
              add_le_add hterm1 hterm2
      calc phi' t₂ - phi' t₁
          = Real.sqrt n * (‖w t₂‖ - ‖w t₁‖) := hphi'_sub
        _ ≤ Real.sqrt n * ∫ τ in t₁..t₂, ‖w' τ‖ :=
            mul_le_mul_of_nonneg_left hnorm_sub (Real.sqrt_nonneg _)
        _ = ∫ τ in t₁..t₂, Real.sqrt n * ‖w' τ‖ := (intervalIntegral.integral_const_mul _ _).symm
        _ ≤ ∫ τ in t₁..t₂, (2 * a / (1 - τ ^ 2) * phi' τ + b / (1 - τ ^ 2) ^ 2 * phi τ) := by
            refine intervalIntegral.integral_mono_on h12
              ((hw'_cont.norm.const_mul (Real.sqrt n)).mono
                (by rw [uIcc_of_le h12])).intervalIntegrable
              ((hrhs_cont.mono (by rw [uIcc_of_le h12])).intervalIntegrable) hpt_le
    have hr_ico : r ∈ Ico (0 : ℝ) 1 := ⟨hr_pos.le, hr_lt⟩
    have hcomp := ode_growth_comparison_integral ha_nn hb_nn hphi'_cont hphi_deriv hphi_nonneg
      hphi0 hphi'0 hphi'_ineq hr_ico
    have hgamma_eq : (a + Real.sqrt (1 + b + a ^ 2) - 1) / 2 = lemma33Gamma n α := by
      dsimp only [a, b, lemma33Gamma]
    have htwo_gamma : a + Real.sqrt (1 + b + a ^ 2) = 1 + 2 * lemma33Gamma n α := by
      rw [← hgamma_eq]; ring
    have h1_le_sqrt : 1 ≤ Real.sqrt n := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_trans (by omega : 1 ≤ 2) hn)
    refine ⟨?_, ?_⟩
    · calc ‖u z‖ = ‖u ((r : ℂ) • ζ)‖ := by rw [hrz_eq]
        _ ≤ phi r := hu_le_phi r hr_ico
        _ ≤ 2 * ((1 + r) / (1 - r)) ^ ((a + Real.sqrt (1 + b + a ^ 2) - 1) / 2) := hcomp.2.2.1
        _ = 2 * ((1 + ‖z‖) / (1 - ‖z‖)) ^ lemma33Gamma n α := by rw [hgamma_eq]
    · calc euclidNorm (cGrad u z)
          = 1 * euclidNorm (φ r) := by dsimp only [φ]; rw [hrz_eq, one_mul]
        _ ≤ Real.sqrt n * euclidNorm (φ r) :=
            mul_le_mul_of_nonneg_right h1_le_sqrt (euclidNorm_nonneg _)
        _ = phi' r := rfl
        _ ≤ 2 * (a + Real.sqrt (1 + b + a ^ 2)) / (1 - r ^ 2) *
              ((1 + r) / (1 - r)) ^ ((a + Real.sqrt (1 + b + a ^ 2) - 1) / 2) := hcomp.2.2.2
        _ = 2 * (1 + 2 * lemma33Gamma n α) / (1 - ‖z‖ ^ 2) *
              ((1 + ‖z‖) / (1 - ‖z‖)) ^ lemma33Gamma n α := by
            rw [htwo_gamma, show (1 + 2 * lemma33Gamma n α - 1) / 2 = lemma33Gamma n α by ring]

/-- Specialization of the PDE growth and gradient bounds to the normalized PDE solution
`normalizedPDESol f u₀` associated to `f ∈ polydiskFamily n α` when `2 ≤ n`. -/
theorem lemma33_normalizedPDESol_bounds {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    {f : (Fin n → ℂ) → (Fin n → ℂ)} (hf : f ∈ polydiskFamily n α)
    {u₀ : (Fin n → ℂ) → ℂ} (hu₀ : DifferentiableOn ℂ u₀ (polydisk n)) (hu₀0 : u₀ 0 = 1)
    (hpow : ∀ z ∈ polydisk n, u₀ z ^ (n + 1) * complexJacobian f z = 1)
    {z : Fin n → ℂ} (hz : z ∈ polydisk n) :
    ‖normalizedPDESol f u₀ z‖ ≤ 2 * ((1 + ‖z‖) / (1 - ‖z‖)) ^ lemma33Gamma n α ∧
      euclidNorm (cGrad (normalizedPDESol f u₀) z) ≤
        2 * (1 + 2 * lemma33Gamma n α) / (1 - ‖z‖ ^ 2) *
          ((1 + ‖z‖) / (1 - ‖z‖)) ^ lemma33Gamma n α := by
  have hf' := (mem_polydiskFamily_iff.mp hf)
  have hbd : HasBoundedSchwarzian f α := by
    rw [hasBoundedSchwarzian_def]; exact ⟨hf'.2.2.2.1, hf'.2.2.2.2⟩
  have hS := polydiskPDEBounded_schwarzianSystem_of_hasBoundedSchwarzian hf'.1 hbd
  have hspec := normalizedPDESol_spec hf'.1 hf'.2.1 hf'.2.2.1 hu₀ hu₀0 hpow
  exact lemma33_pde_solution_bounds hn hS hspec.1 hspec.2.1 hspec.2.2.1 hz

/-! ### 2. Compactness of Normalized Solutions (Corollary 3.4) -/

/-- **Compactness of normalized PDE solutions and bounded canonical systems** when `2 ≤ n`:
every sequence of `polydiskPDEBounded (S m) α` systems with normalized solutions `u m` (`u m 0 = 1`,
`cGrad (u m) 0 = 0`) admits a subsequence converging locally uniformly on `polydisk n` (together
with all coefficient tensors `P`, `P0`) to a `polydiskPDEBounded` system `S_lim` and normalized
solution `u_lim`. -/
theorem corollary34_compactness {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 0 ≤ α)
    {S : ℕ → SchwarzianPDE n} {u : ℕ → (Fin n → ℂ) → ℂ}
    (hS : ∀ m, polydiskPDEBounded (S m) α)
    (hu : ∀ m, (S m).IsSolution (polydisk n) (u m))
    (hu0 : ∀ m, u m 0 = 1) (hgrad0 : ∀ m, cGrad (u m) 0 = 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (S_lim : SchwarzianPDE n) (u_lim : (Fin n → ℂ) → ℂ),
        polydiskPDEBounded S_lim α ∧
        S_lim.IsSolution (polydisk n) u_lim ∧
        u_lim 0 = 1 ∧
        cGrad u_lim 0 = 0 ∧
        TendstoLocallyUniformlyOn (fun k ↦ u (φ k)) u_lim Filter.atTop (polydisk n) ∧
        (∀ k i j, TendstoLocallyUniformlyOn (fun m ↦ (S (φ m)).P k i j)
          (S_lim.P k i j) Filter.atTop (polydisk n)) ∧
        (∀ i j, TendstoLocallyUniformlyOn (fun m ↦ (S (φ m)).P0 i j)
          (S_lim.P0 i j) Filter.atTop (polydisk n)) := by
  classical
  have hS_hol : ∀ m, (S m).HolomorphicOn (polydisk n) := fun m ↦ by
    have hm := hS m
    rw [polydiskPDEBounded_def] at hm
    exact hm.1.2.1
  have hS_can : ∀ m, (S m).IsCanonical (polydisk n) := fun m ↦ by
    have hm := hS m
    rw [polydiskPDEBounded_def] at hm
    exact hm.1.1
  have hbasis : ∀ m, ∃ U : Fin (n + 1) → (Fin n → ℂ) → ℂ,
      (∀ β, (S m).IsSolution (polydisk n) (U β)) ∧
      LinearIndependent ℂ (fun β ↦ Set.domRestrict (polydisk n) (U β)) := fun m ↦ by
    have hm := hS m
    rw [polydiskPDEBounded_def] at hm
    exact hm.1.2.2
  choose U hU_sol hU_li using hbasis
  let W0_inv : ℕ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    fun m ↦ (wronskianMatrix (U m) 0)⁻¹
  have hW0_unit : ∀ m, IsUnit (wronskianMatrix (U m) 0).det := fun m ↦
    isUnit_iff_ne_zero.mpr (wronskianMatrix_det_ne_zero (isOpen_polydisk n)
      (convex_polydisk n).isPreconnected (hS_hol m) (hU_sol m) (hU_li m) 0 (zero_mem_polydisk n))
  let V : ℕ → Fin (n + 1) → (Fin n → ℂ) → ℂ :=
    fun m β z ↦ ∑ γ : Fin (n + 1), W0_inv m γ β * U m γ z
  have hV_sol : ∀ m β, (S m).IsSolution (polydisk n) (V m β) := fun m β ↦
    (S m).isSolution_sum (isOpen_polydisk n) (fun γ ↦ W0_inv m γ β) (hU_sol m)
  have hV_wronsk : ∀ m, wronskianMatrix (V m) 0 = 1 := fun m ↦ by
    have hmul := Matrix.mul_nonsing_inv (wronskianMatrix (U m) 0) (hW0_unit m)
    ext row β
    cases row using Fin.cases with
    | zero =>
        rw [wronskianMatrix_apply_zero, ← hmul, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [wronskianMatrix_apply_zero, mul_comm]
    | succ i =>
        rw [wronskianMatrix_apply_succ, ← hmul, Matrix.mul_apply]
        have hc : cPartial i (V m β) 0 =
            ∑ γ : Fin (n + 1), W0_inv m γ β * cPartial i (U m γ) 0 := by
          have heq : V m β = fun z ↦ ∑ γ : Fin (n + 1), (fun w ↦ W0_inv m γ β * U m γ w) z := rfl
          rw [heq, cPartial_sum Finset.univ (fun γ _ ↦
            ((hU_sol m γ).1.differentiableAt ((isOpen_polydisk n).mem_nhds
              (zero_mem_polydisk n))).const_mul (W0_inv m γ β)) i]
          exact Finset.sum_congr rfl fun γ _ ↦ cPartial_const_mul (W0_inv m γ β) i
        rw [hc]
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [wronskianMatrix_apply_succ, mul_comm]
  have hV0_eq_u : ∀ m, EqOn (V m 0) (u m) (polydisk n) := fun m ↦ by
    have hv0 : V m 0 0 = 1 := by
      have := congrFun (congrFun (hV_wronsk m) 0) 0
      simpa using this
    have hvg : cGrad (V m 0) 0 = 0 := by
      ext i
      have := congrFun (congrFun (hV_wronsk m) i.succ) 0
      simpa [cGrad_apply] using this
    exact eq_of_isSolution_eq_zero_cGrad_eq_zero (isOpen_polydisk n)
      (convex_polydisk n).isPreconnected (hS_hol m) (zero_mem_polydisk n)
      (hV_sol m 0) (hu m) (by rw [hv0, hu0 m]) (by rw [hvg, hgrad0 m])
  let Idx := Fin (n + 1) ⊕ ((Fin n × Fin n × Fin n) ⊕ (Fin n × Fin n))
  let e : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
  let Pack : ℕ → Fin (Fintype.card Idx) → (Fin n → ℂ) → ℂ := fun m a ↦
    match e.symm a with
    | Sum.inl β => V m β
    | Sum.inr (Sum.inl (k, i, j)) => (S m).P k i j
    | Sum.inr (Sum.inr (i, j)) => (S m).P0 i j
  have hPack_diff : ∀ a m, DifferentiableOn ℂ (Pack m a) (polydiskR n 1) := by
    intro a m
    rw [polydiskR_one]
    dsimp only [Pack]
    cases e.symm a with
    | inl β => exact (hV_sol m β).1
    | inr p => cases p with
      | inl k_ij => exact (hS_hol m).1 k_ij.1 k_ij.2.1 k_ij.2.2
      | inr ij => exact (hS_hol m).2 ij.1 ij.2
  have hPack_bd : ∀ ρ ∈ Ioo (0 : ℝ) 1,
      ∃ M : ℝ, ∀ m a, ∀ z ∈ polydiskR n ρ, ‖Pack m a z‖ ≤ M := by
    intro ρ hρ
    let M₁ : ℝ := Real.sqrt 2 * α / (1 - ρ ^ 2)
    let M₀ : ℝ := (4 * Real.sqrt 2 * α + 2 * (n : ℝ) * α ^ 2) / (1 - ρ ^ 2) ^ 2
    have hden_pos : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
    have hM₁_nn : 0 ≤ M₁ := by positivity
    have hM₀_nn : 0 ≤ M₀ := by positivity
    let MV : ℝ := Real.sqrt (Real.exp (pdeGronwallConst n ρ M₁ M₀))
    refine ⟨max M₁ (max M₀ MV), fun m a z hz ↦ ?_⟩
    have hball_sub : Metric.ball (0 : Fin n → ℂ) ρ ⊆ polydisk n := by
      rw [← polydiskR_def]
      exact polydiskR_subset_polydisk hρ.2.le
    have hz_ball : z ∈ Metric.ball (0 : Fin n → ℂ) ρ := by simpa [polydiskR_def] using hz
    dsimp only [Pack]
    cases e.symm a with
    | inl β =>
        have hcoeff_bd : ∀ w ∈ Metric.ball (0 : Fin n → ℂ) ρ,
            (∀ k i j, ‖(S m).P k i j w‖ ≤ M₁) ∧ (∀ i j, ‖(S m).P0 i j w‖ ≤ M₀) := fun w hw ↦
          ⟨fun k i j ↦ norm_pde_P_le_of_mem_polydiskR (hS m) hρ (by simpa [polydiskR_def] using hw)
              k i j,
           fun i j ↦ norm_pde_P0_le_of_mem_polydiskR hn (hS m) hρ
              (by simpa [polydiskR_def] using hw) i j⟩
        have hsol_ball : (S m).IsSolution (Metric.ball 0 ρ) (V m β) :=
          ⟨(hV_sol m β).1.mono hball_sub, fun w hw i j ↦ (hV_sol m β).2 w (hball_sub hw) i j⟩
        have hgron := pde_solution_norm_sq_add_grad_le hρ.1 hM₁_nn hM₀_nn hcoeff_bd
          hsol_ball hz_ball
        have hinit : ‖V m β 0‖ ^ 2 + ∑ j, ‖cPartial j (V m β) 0‖ ^ 2 = 1 := by
          have h0 : V m β 0 = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) 0 β := by
            have hwr := congrFun (congrFun (hV_wronsk m) 0) β
            simpa only [wronskianMatrix_apply_zero] using hwr
          have hs : ∀ j : Fin n,
              cPartial j (V m β) 0 = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) j.succ β :=
            fun j ↦ by
              have hwr := congrFun (congrFun (hV_wronsk m) j.succ) β
              simpa only [wronskianMatrix_apply_succ] using hwr
          rw [h0]
          simp_rw [hs]
          have hsum_all :
              ‖(1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) 0 β‖ ^ 2 +
                ∑ j : Fin n, ‖(1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) j.succ β‖ ^ 2 =
                ∑ r : Fin (n + 1), ‖(1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) r β‖ ^ 2 :=
            (Fin.sum_univ_succ (fun r ↦ ‖(1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) r β‖ ^ 2)).symm
          rw [hsum_all]
          rw [Finset.sum_eq_single β (fun r _ hrβ ↦ by simp [hrβ])
            (fun h ↦ absurd (Finset.mem_univ β) h)]
          simp
        rw [hinit, one_mul] at hgron
        have hsq : ‖V m β z‖ ^ 2 ≤ Real.exp (pdeGronwallConst n ρ M₁ M₀) := by
          have hsum_nn : 0 ≤ ∑ j, ‖cPartial j (V m β) z‖ ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          linarith
        have hle_mv : ‖V m β z‖ ≤ MV := Real.le_sqrt_of_sq_le hsq
        exact hle_mv.trans ((le_max_right _ _).trans (le_max_right _ _))
    | inr p => cases p with
      | inl k_ij =>
          exact (norm_pde_P_le_of_mem_polydiskR (hS m) hρ hz k_ij.1 k_ij.2.1 k_ij.2.2).trans
            (le_max_left _ _)
      | inr ij =>
          exact (norm_pde_P0_le_of_mem_polydiskR hn (hS m) hρ hz ij.1 ij.2).trans
            ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨φ, hφ, G, hG⟩ :=
    tendstoLocallyUniformlyOn_tuple_subseq_of_bounded_polydiskR zero_lt_one hPack_diff hPack_bd
  simp only [polydiskR_one] at hG
  let V_lim : Fin (n + 1) → (Fin n → ℂ) → ℂ := fun β ↦ G (e (Sum.inl β))
  let S_lim : SchwarzianPDE n :=
    { P := fun k i j ↦ G (e (Sum.inr (Sum.inl (k, i, j))))
      P0 := fun i j ↦ G (e (Sum.inr (Sum.inr (i, j)))) }
  let u_lim : (Fin n → ℂ) → ℂ := V_lim 0
  have hV_conv : ∀ β, TendstoLocallyUniformlyOn (fun m ↦ V (φ m) β) (V_lim β) Filter.atTop
      (polydisk n) := fun β ↦ by
    simpa only [Pack, Equiv.symm_apply_apply, V_lim] using (hG (e (Sum.inl β))).2
  have hP_conv : ∀ k i j, TendstoLocallyUniformlyOn (fun m ↦ (S (φ m)).P k i j) (S_lim.P k i j)
      Filter.atTop (polydisk n) := fun k i j ↦ by
    simpa only [Pack, Equiv.symm_apply_apply, S_lim] using (hG (e (Sum.inr (Sum.inl (k, i, j))))).2
  have hP0_conv : ∀ i j, TendstoLocallyUniformlyOn (fun m ↦ (S (φ m)).P0 i j) (S_lim.P0 i j)
      Filter.atTop (polydisk n) := fun i j ↦ by
    simpa only [Pack, Equiv.symm_apply_apply, S_lim] using (hG (e (Sum.inr (Sum.inr (i, j))))).2
  have hV_diff : ∀ m β, DifferentiableOn ℂ (V m β) (polydisk n) := fun m β ↦ (hV_sol m β).1
  have hS_lim_hol : S_lim.HolomorphicOn (polydisk n) :=
    ⟨fun k i j ↦ by simpa [S_lim] using (hG (e (Sum.inr (Sum.inl (k, i, j))))).1,
     fun i j ↦ by simpa [S_lim] using (hG (e (Sum.inr (Sum.inr (i, j))))).1⟩
  have hV_lim_diff : ∀ β, DifferentiableOn ℂ (V_lim β) (polydisk n) := fun β ↦ by
    simpa [V_lim] using (hG (e (Sum.inl β))).1
  have hV_lim_wronsk : wronskianMatrix V_lim 0 = 1 := by
    ext row β
    cases row using Fin.cases with
    | zero =>
        have ht : Tendsto (fun m ↦ V (φ m) β 0) Filter.atTop (𝓝 (V_lim β 0)) :=
          (hV_conv β).tendsto_at (zero_mem_polydisk n)
        have hconst : ∀ m, V (φ m) β 0 = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) 0 β :=
          fun m ↦ by
            have hwr := congrFun (congrFun (hV_wronsk (φ m)) 0) β
            simpa only [wronskianMatrix_apply_zero] using hwr
        simp_rw [hconst] at ht
        rw [wronskianMatrix_apply_zero]
        exact tendsto_nhds_unique ht tendsto_const_nhds
    | succ i =>
        have hc1 := tendstoLocallyUniformlyOn_cPartial (isOpen_polydisk n)
          (fun m ↦ hV_diff (φ m) β) (hV_conv β) i
        have ht : Tendsto (fun m ↦ cPartial i (V (φ m) β) 0) Filter.atTop
            (𝓝 (cPartial i (V_lim β) 0)) :=
          hc1.tendsto_at (zero_mem_polydisk n)
        have hconst : ∀ m, cPartial i (V (φ m) β) 0 =
            (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i.succ β :=
          fun m ↦ by
            have hwr := congrFun (congrFun (hV_wronsk (φ m)) i.succ) β
            simpa only [wronskianMatrix_apply_succ] using hwr
        simp_rw [hconst] at ht
        rw [wronskianMatrix_apply_succ]
        exact tendsto_nhds_unique ht tendsto_const_nhds
  have hS_lim_can : S_lim.IsCanonical (polydisk n) := by
    refine ⟨fun z hz i ↦ ?_, fun z hz k i j ↦ ?_, fun z hz i j ↦ ?_⟩
    · have ht_sum : Tendsto (fun m ↦ ∑ j, (S (φ m)).P j i j z) Filter.atTop
          (𝓝 (∑ j, S_lim.P j i j z)) :=
        tendsto_sum Finset.univ fun j _ ↦ (hP_conv j i j).tendsto_at hz
      have h0 : ∀ m, ∑ j, (S (φ m)).P j i j z = 0 := fun m ↦ (hS_can (φ m)).1 z hz i
      simp_rw [h0] at ht_sum
      exact tendsto_nhds_unique ht_sum tendsto_const_nhds
    · have h1 := (hP_conv k i j).tendsto_at hz
      have h2 := (hP_conv k j i).tendsto_at hz
      have heq : (fun m ↦ (S (φ m)).P k i j z) = (fun m ↦ (S (φ m)).P k j i z) :=
        funext fun m ↦ (hS_can (φ m)).2.1 z hz k i j
      rw [heq] at h1
      exact tendsto_nhds_unique h1 h2
    · have h1 := (hP0_conv i j).tendsto_at hz
      have h2 := (hP0_conv j i).tendsto_at hz
      have heq : (fun m ↦ (S (φ m)).P0 i j z) = (fun m ↦ (S (φ m)).P0 j i z) :=
        funext fun m ↦ (hS_can (φ m)).2.2 z hz i j
      rw [heq] at h1
      exact tendsto_nhds_unique h1 h2
  have hV_lim_sol : ∀ β, S_lim.IsSolution (polydisk n) (V_lim β) := fun β ↦ by
    refine ⟨hV_lim_diff β, fun z hz i j ↦ ?_⟩
    have hlhs := (tendstoLocallyUniformlyOn_cPartial2 (isOpen_polydisk n)
      (fun m ↦ hV_diff (φ m) β) (hV_conv β) i j).tendsto_at hz
    have hrhs_k : ∀ k, Tendsto
        (fun m ↦ (S (φ m)).P k i j z * cPartial k (V (φ m) β) z) Filter.atTop
        (𝓝 (S_lim.P k i j z * cPartial k (V_lim β) z)) := fun k ↦
      ((hP_conv k i j).tendsto_at hz).mul
        ((tendstoLocallyUniformlyOn_cPartial (isOpen_polydisk n)
          (fun m ↦ hV_diff (φ m) β) (hV_conv β) k).tendsto_at hz)
    have hrhs : Tendsto
        (fun m ↦ ∑ k, (S (φ m)).P k i j z * cPartial k (V (φ m) β) z +
          (S (φ m)).P0 i j z * V (φ m) β z) Filter.atTop
        (𝓝 (∑ k, S_lim.P k i j z * cPartial k (V_lim β) z + S_lim.P0 i j z * V_lim β z)) :=
      (tendsto_sum Finset.univ fun k _ ↦ hrhs_k k).add
        (((hP0_conv i j).tendsto_at hz).mul ((hV_conv β).tendsto_at hz))
    have heq : (fun m ↦ cPartial2 i j (V (φ m) β) z) =
        (fun m ↦ ∑ k, (S (φ m)).P k i j z * cPartial k (V (φ m) β) z +
          (S (φ m)).P0 i j z * V (φ m) β z) :=
      funext fun m ↦ (hV_sol (φ m) β).2 z hz i j
    rw [heq] at hlhs
    exact tendsto_nhds_unique hlhs hrhs
  have hV_lim_li : LinearIndependent ℂ (fun β ↦ Set.domRestrict (polydisk n) (V_lim β)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let w : (Fin n → ℂ) → ℂ := fun z ↦ ∑ β : Fin (n + 1), c β * V_lim β z
    have hw_zero : ∀ z ∈ polydisk n, w z = 0 := fun z hz ↦ by
      have h0z := congrArg (fun g : polydisk n → ℂ ↦ g ⟨z, hz⟩) hc
      simpa [w, Set.domRestrict_apply, smul_eq_mul] using h0z
    have hc0 : c 0 = 0 := by
      have h0 := hw_zero 0 (zero_mem_polydisk n)
      have hV0 : ∀ β : Fin (n + 1), V_lim β 0 = if 0 = β then (1 : ℂ) else 0 := fun β ↦ by
        have hwr := congrFun (congrFun hV_lim_wronsk 0) β
        simpa only [wronskianMatrix_apply_zero, Matrix.one_apply] using hwr
      simpa [w, hV0] using h0
    have hci : ∀ i : Fin n, c i.succ = 0 := fun i ↦ by
      have hw_diff : ∀ β : Fin (n + 1), DifferentiableAt ℂ (fun z ↦ c β * V_lim β z) 0 :=
        fun β ↦ ((hV_lim_diff β).differentiableAt
          ((isOpen_polydisk n).mem_nhds (zero_mem_polydisk n))).const_mul (c β)
      have hc_eq : cPartial i w 0 = 0 := by
        have h0' : cPartial i (fun _ : Fin n → ℂ ↦ (0 : ℂ)) 0 = 0 := by
          simp [cPartial_def]
        rw [cPartial_congr (isOpen_polydisk n) hw_zero (zero_mem_polydisk n) i, h0']
      have hc_sum : cPartial i w 0 = ∑ β : Fin (n + 1), c β * cPartial i (V_lim β) 0 := by
        rw [show w = fun z ↦ ∑ β, (fun x ↦ c β * V_lim β x) z from rfl,
          cPartial_sum Finset.univ (fun β _ ↦ hw_diff β) i]
        exact Finset.sum_congr rfl fun β _ ↦ cPartial_const_mul (c β) i
      have hVi : ∀ β : Fin (n + 1), cPartial i (V_lim β) 0 =
          if i.succ = β then (1 : ℂ) else 0 := fun β ↦ by
        have hwr := congrFun (congrFun hV_lim_wronsk i.succ) β
        simpa only [wronskianMatrix_apply_succ, Matrix.one_apply] using hwr
      rw [hc_sum] at hc_eq
      simpa [hVi] using hc_eq
    exact Fin.cases hc0 hci
  have hS_lim_bdd : polydiskPDEBounded S_lim α := by
    rw [polydiskPDEBounded_def]
    refine ⟨⟨hS_lim_can, hS_lim_hol, V_lim, hV_lim_sol, hV_lim_li⟩, ?_⟩
    rw [hasPDEBound_iff S_lim α]
    refine ⟨hα, fun z hz v ↦ ?_⟩
    have hpt_le : ∀ m, bergmanNorm z (pdeQuad (S (φ m)) z v) ≤ α * bergmanNorm z v ^ 2 :=
      fun m ↦ by
        have hm := hS (φ m)
        rw [polydiskPDEBounded_def] at hm
        exact ((hasPDEBound_iff (S (φ m)) α).mp hm.2).2 z hz v
    have hquad_tend : ∀ k, Tendsto (fun m ↦ pdeQuad (S (φ m)) z v k) Filter.atTop
        (𝓝 (pdeQuad S_lim z v k)) := fun k ↦ by
      simp_rw [pdeQuad_apply_eq_sum]
      refine tendsto_sum Finset.univ fun i _ ↦ tendsto_sum Finset.univ fun j _ ↦ ?_
      exact tendsto_const_nhds.mul ((hP_conv k i j).tendsto_at hz)
    have hnorm_tend : Tendsto (fun m ↦ bergmanNorm z (pdeQuad (S (φ m)) z v)) Filter.atTop
        (𝓝 (bergmanNorm z (pdeQuad S_lim z v))) := by
      simp_rw [bergmanNorm_def, bergmanNormSq_def]
      refine (Continuous.continuousAt (by fun_prop)).tendsto.comp ?_
      refine tendsto_const_nhds.mul (tendsto_sum Finset.univ fun k _ ↦ ?_)
      exact ((hquad_tend k).norm.pow 2).div_const _
    exact le_of_tendsto hnorm_tend (Eventually.of_forall hpt_le)
  have hu_lim_0 : u_lim 0 = 1 := by
    have := congrFun (congrFun hV_lim_wronsk 0) 0
    simpa [u_lim] using this
  have hu_lim_grad0 : cGrad u_lim 0 = 0 := by
    ext i
    have := congrFun (congrFun hV_lim_wronsk i.succ) 0
    simpa [u_lim, cGrad_apply] using this
  have hu_conv : TendstoLocallyUniformlyOn (fun k ↦ u (φ k)) u_lim Filter.atTop (polydisk n) :=
    (hV_conv 0).congr fun k ↦ hV0_eq_u (φ k)
  exact ⟨φ, hφ, S_lim, u_lim, hS_lim_bdd, hV_lim_sol 0, hu_lim_0, hu_lim_grad0,
    hu_conv, hP_conv, hP0_conv⟩

/-! ### 3. Holomorphic and Locally Biholomorphic Radius (Lemma 3.5) -/

/-- Explicit radius `r₀(n, α) ∈ (0, 1 / 2]` on which normalized PDE solutions never vanish
and normalized maps `g ∈ 𝓕_{α,0}` remain holomorphic and locally biholomorphic. -/
@[expose, nolint defsWithUnderscore]
def holomorphicRadius (n : ℕ) (α : ℝ) : ℝ :=
  lowerBarrierRadius
    (5 * (n : ℝ) ^ 2 * α + 2 * (n : ℝ) * ((n : ℝ) + 1) * α ^ 2)
    (6 * (n : ℝ) * Real.sqrt n * α * (1 + 2 * lemma33Gamma n α))
    (lemma33Gamma n α)

/-- Explicit formula for `holomorphicRadius`. -/
lemma holomorphicRadius_def (n : ℕ) (α : ℝ) :
    holomorphicRadius n α =
      lowerBarrierRadius
        (5 * (n : ℝ) ^ 2 * α + 2 * (n : ℝ) * ((n : ℝ) + 1) * α ^ 2)
        (6 * (n : ℝ) * Real.sqrt n * α * (1 + 2 * lemma33Gamma n α))
        (lemma33Gamma n α) := by rfl

/-- When `0 ≤ α`, `holomorphicRadius n α` lies in `Set.Ioc 0 (1 / 2)`. -/
lemma holomorphicRadius_mem_Ioc {n : ℕ} {α : ℝ} (hα : 0 ≤ α) :
    holomorphicRadius n α ∈ Set.Ioc (0 : ℝ) (1 / 2) := by
  have hγ : 0 ≤ lemma33Gamma n α := lemma33Gamma_nonneg hα
  have hε : 0 < 5 * (n : ℝ) ^ 2 * α + 2 * (n : ℝ) * ((n : ℝ) + 1) * α ^ 2 + 1 := by positivity
  have hδ : 0 ≤ 6 * (n : ℝ) * Real.sqrt n * α * (1 + 2 * lemma33Gamma n α) := by positivity
  exact (lowerBarrierRadius_mem_Ioo_and_pos hε hδ hγ).1

/-- **Lower barrier and nonvanishing on `polydiskR n (holomorphicRadius n α)`**: if `2 ≤ n`,
`polydiskPDEBounded S α`, and `u` solves `S` on `polydisk n` with `u 0 = 1` and `cGrad u 0 = 0`,
then for every `z ∈ polydiskR n (holomorphicRadius n α)`,
`lowerBarrierSol ... ‖z‖ ≤ ‖u z‖` and `u z ≠ 0`. -/
theorem lemma35_normalizedPDESol_ne_zero {n : ℕ} (hn : 2 ≤ n) {S : SchwarzianPDE n} {α : ℝ}
    (hS : polydiskPDEBounded S α) {u : (Fin n → ℂ) → ℂ} (hu : S.IsSolution (polydisk n) u)
    (hu0 : u 0 = 1) (hgrad0 : cGrad u 0 = 0) {z : Fin n → ℂ}
    (hz : z ∈ polydiskR n (holomorphicRadius n α)) :
    lowerBarrierSol
        (5 * (n : ℝ) ^ 2 * α + 2 * (n : ℝ) * ((n : ℝ) + 1) * α ^ 2)
        (6 * (n : ℝ) * Real.sqrt n * α * (1 + 2 * lemma33Gamma n α))
        (lemma33Gamma n α) ‖z‖ ≤ ‖u z‖ ∧ u z ≠ 0 := by
  have hα : 0 ≤ α := alpha_nonneg_of_polydiskPDEBounded hS
  have hγ : 0 ≤ lemma33Gamma n α := lemma33Gamma_nonneg hα
  let ε : ℝ := 5 * (n : ℝ) ^ 2 * α + 2 * (n : ℝ) * ((n : ℝ) + 1) * α ^ 2
  let δ : ℝ := 6 * (n : ℝ) * Real.sqrt n * α * (1 + 2 * lemma33Gamma n α)
  have hε : 0 < ε + 1 := by dsimp [ε]; positivity
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  by_cases hz0 : z = 0
  · subst hz0
    have hy0 : lowerBarrierSol ε δ (lemma33Gamma n α) 0 = 1 :=
      (lowerBarrierSol_hasDerivAt hε δ (lemma33Gamma n α)).1
    dsimp only [ε, δ] at hy0
    simp only [norm_zero, hy0, hu0, norm_one, le_refl, ne_eq, one_ne_zero, not_false_eq_true,
      and_self]
  · have hT0 : 0 ≤ ‖z‖ := norm_nonneg z
    have hT_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hT_lt : ‖z‖ < holomorphicRadius n α := by
      simpa [polydiskR_def, mem_ball_zero_iff] using hz
    have hT1 : ‖z‖ ≤ lowerBarrierRadius ε δ (lemma33Gamma n α) := hT_lt.le
    have hr_ioc := holomorphicRadius_mem_Ioc (n := n) hα
    have hT_lt1 : ‖z‖ < 1 := hT_lt.trans (hr_ioc.2.trans_lt (by norm_num))
    let T : ℝ := ‖z‖
    let ζ : Fin n → ℂ := ((T⁻¹ : ℝ) : ℂ) • z
    have hζ_norm : ‖ζ‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT_pos),
        inv_mul_cancel₀ hT_pos.ne']
    have hTz_eq : (T : ℂ) • ζ = z := by
      dsimp only [ζ]
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hT_pos.ne', Complex.ofReal_one,
        one_smul]
    let φ : ℝ → ℂ := fun t ↦ u ((t : ℂ) • ζ)
    let φ' : ℝ → ℂ := fun t ↦ ∑ i, ζ i * cPartial i u ((t : ℂ) • ζ)
    let φ'' : ℝ → ℂ := fun t ↦
      ∑ k, pdeQuad S ((t : ℂ) • ζ) ζ k * cPartial k u ((t : ℂ) • ζ) +
        (ζ ⬝ᵥ (Matrix.of (fun i j ↦ S.P0 i j ((t : ℂ) • ζ)) *ᵥ ζ)) * u ((t : ℂ) • ζ)
    have hdu_diff : ∀ j : Fin n, DifferentiableOn ℂ (cPartial j u) (polydisk n) :=
      fun j ↦ differentiableOn_cPartial (isOpen_polydisk n) hu.1 j
    have hsub_ioo : Icc (0 : ℝ) T ⊆ Ioo (-1 : ℝ) 1 := fun t ht ↦
      ⟨by linarith [ht.1], ht.2.trans_lt hT_lt1⟩
    have hd1 : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt φ (φ' t) (Icc 0 T) t := fun t ht ↦ by
      have hd := hasDerivAt_comp_radial hu.1 hζ_norm (hsub_ioo ht)
      refine hd.hasDerivWithinAt.congr_deriv ?_
      rw [fderiv_apply_eq_sum_cPartial]
      exact Finset.sum_congr rfl fun i _ ↦ smul_eq_mul _ _
    have hd2 : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt φ' (φ'' t) (Icc 0 T) t := fun t ht ↦ by
      have ht_ioo := hsub_ioo ht
      have ht_poly : (t : ℂ) • ζ ∈ polydisk n := radial_mem_polydisk hζ_norm ht_ioo
      have hterm : ∀ i ∈ Finset.univ,
          HasDerivAt (fun s : ℝ ↦ ζ i * cPartial i u ((s : ℂ) • ζ))
            (ζ i * ∑ j, ζ j * cPartial2 j i u ((t : ℂ) • ζ)) t := fun i _ ↦ by
        have hd := hasDerivAt_comp_radial (hdu_diff i) hζ_norm ht_ioo
        refine (hd.const_mul (ζ i)).congr_deriv ?_
        congr 1
        rw [fderiv_apply_eq_sum_cPartial]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul, cPartial2_def]
      have hsum := HasDerivAt.fun_sum hterm
      refine hsum.hasDerivWithinAt.congr_deriv ?_
      have h1 : ∑ i, ζ i * ∑ j, ζ j * cPartial2 j i u ((t : ℂ) • ζ) =
          ∑ j, ∑ i, ζ j * ζ i * (∑ k, S.P k j i ((t : ℂ) • ζ) * cPartial k u ((t : ℂ) • ζ) +
            S.P0 j i ((t : ℂ) • ζ) * u ((t : ℂ) • ζ)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hu.2 ((t : ℂ) • ζ) ht_poly i j]
        ring
      rw [h1]
      simp_rw [mul_add, Finset.sum_add_distrib]
      dsimp only [φ'']
      congr 1
      · have hcomm1 : ∀ j i, ζ j * ζ i * ∑ k, S.P k j i ((t : ℂ) • ζ) * cPartial k u ((t : ℂ) • ζ) =
            ∑ k, (ζ j * ζ i * S.P k j i ((t : ℂ) • ζ)) * cPartial k u ((t : ℂ) • ζ) := fun j i ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        simp_rw [hcomm1]
        have hswap : ∑ j, ∑ i, ∑ k, (ζ j * ζ i * S.P k j i ((t : ℂ) • ζ)) *
              cPartial k u ((t : ℂ) • ζ) =
            ∑ k, ∑ j, ∑ i, (ζ j * ζ i * S.P k j i ((t : ℂ) • ζ)) *
              cPartial k u ((t : ℂ) • ζ) := by
          have h1' : ∑ j, ∑ i, ∑ k, (ζ j * ζ i * S.P k j i ((t : ℂ) • ζ)) *
                cPartial k u ((t : ℂ) • ζ) =
              ∑ j, ∑ k, ∑ i, (ζ j * ζ i * S.P k j i ((t : ℂ) • ζ)) *
                cPartial k u ((t : ℂ) • ζ) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          rw [h1', Finset.sum_comm]
        rw [hswap]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [pdeQuad_apply_eq_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
      · rw [dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.of_apply]
        ring
    have hφ0 : ‖φ 0‖ = 1 := by simp [φ, hu0]
    have hφ'0 : φ' 0 = 0 := by
      have h0 : ∀ i, cPartial i u 0 = 0 := fun i ↦ by
        have := congrFun hgrad0 i
        simpa [cGrad_apply] using this
      simp [φ', h0]
    have hineq : ∀ t ∈ Icc (0 : ℝ) T, φ t ≠ 0 →
        -(ε / (1 - t ^ 2) ^ 2 * ‖φ t‖) -
            δ / (1 - t ^ 2) ^ 2 * ((1 + t) / (1 - t)) ^ lemma33Gamma n α ≤
          (starRingEnd ℂ (φ t) * φ'' t).re / ‖φ t‖ := by
      intro t ht hnz
      let w : Fin n → ℂ := (t : ℂ) • ζ
      have hw_poly : w ∈ polydisk n := radial_mem_polydisk hζ_norm (hsub_ioo ht)
      have hw_norm : ‖w‖ = t := norm_radial_eq hζ_norm ht.1
      have hnt_pos : 0 < ‖u w‖ := norm_pos_iff.mpr hnz
      have hden_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2.trans_lt hT_lt1]
      have hlem33 := lemma33_pde_solution_bounds hn hS hu hu0 hgrad0 hw_poly
      rw [hw_norm] at hlem33
      have hquad_bd := euclidNorm_pdeQuad_le hS hw_poly hζ_norm
      rw [hw_norm] at hquad_bd
      have hp0_bd := norm_pdeZeroQuad_le hn hS hw_poly hζ_norm
      rw [hw_norm] at hp0_bd
      let q1 : ℂ := ∑ k, pdeQuad S w ζ k * cPartial k u w
      let q2 : ℂ := ζ ⬝ᵥ (Matrix.of (fun i j ↦ S.P0 i j w) *ᵥ ζ)
      have hre_split : (starRingEnd ℂ (φ t) * φ'' t).re =
          (starRingEnd ℂ (u w) * q1).re + ‖u w‖ ^ 2 * q2.re := by
        have hmul : starRingEnd ℂ (φ t) * φ'' t =
            starRingEnd ℂ (u w) * q1 + ((‖u w‖ ^ 2 : ℝ) : ℂ) * q2 := by
          dsimp only [φ, φ'', q1, q2, w]
          have hcc : starRingEnd ℂ (u ((t : ℂ) • ζ)) * u ((t : ℂ) • ζ) =
              ((‖u ((t : ℂ) • ζ)‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.conj_mul']; push_cast; ring
          calc starRingEnd ℂ (u ((t : ℂ) • ζ)) * (q1 + q2 * u ((t : ℂ) • ζ))
              = starRingEnd ℂ (u ((t : ℂ) • ζ)) * q1 +
                  (starRingEnd ℂ (u ((t : ℂ) • ζ)) * u ((t : ℂ) • ζ)) * q2 := by ring
            _ = starRingEnd ℂ (u ((t : ℂ) • ζ)) * q1 +
                  ((‖u ((t : ℂ) • ζ)‖ ^ 2 : ℝ) : ℂ) * q2 := by rw [hcc]
        rw [hmul, Complex.add_re, Complex.mul_re ((‖u w‖ ^ 2 : ℝ) : ℂ) q2, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
      have hq1_re : |(starRingEnd ℂ (u w) * q1).re| ≤ ‖u w‖ * ‖q1‖ := by
        calc |(starRingEnd ℂ (u w) * q1).re|
            ≤ ‖starRingEnd ℂ (u w) * q1‖ := Complex.abs_re_le_norm _
          _ = ‖u w‖ * ‖q1‖ := by rw [norm_mul, Complex.norm_conj]
      have hq1_norm : ‖q1‖ ≤ δ / (1 - t ^ 2) ^ 2 * ((1 + t) / (1 - t)) ^ lemma33Gamma n α := by
        have hcs : ‖q1‖ ≤ euclidNorm (pdeQuad S w ζ) * euclidNorm (cGrad u w) := by
          simpa [q1, cGrad_apply] using norm_dotProduct_le_euclidNorm (pdeQuad S w ζ) (cGrad u w)
        have h1 : ‖q1‖ ≤ (3 * (n : ℝ) * Real.sqrt n * α / (1 - t ^ 2)) *
            (2 * (1 + 2 * lemma33Gamma n α) / (1 - t ^ 2) *
              ((1 + t) / (1 - t)) ^ lemma33Gamma n α) :=
          hcs.trans (mul_le_mul hquad_bd hlem33.2 (euclidNorm_nonneg _) (by positivity))
        refine h1.trans_eq ?_
        dsimp only [δ]
        field_simp [hden_pos.ne']
        ring
      have hq1_div : -(δ / (1 - t ^ 2) ^ 2 * ((1 + t) / (1 - t)) ^ lemma33Gamma n α) ≤
          (starRingEnd ℂ (u w) * q1).re / ‖u w‖ := by
        have habs : |(starRingEnd ℂ (u w) * q1).re / ‖u w‖| ≤
            δ / (1 - t ^ 2) ^ 2 * ((1 + t) / (1 - t)) ^ lemma33Gamma n α := by
          rw [abs_div, abs_of_pos hnt_pos, div_le_iff₀ hnt_pos]
          exact hq1_re.trans
            ((mul_le_mul_of_nonneg_left hq1_norm hnt_pos.le).trans_eq (mul_comm _ _))
        exact (neg_le_of_abs_le habs)
      have hq2_div : -(ε / (1 - t ^ 2) ^ 2 * ‖u w‖) ≤ ‖u w‖ ^ 2 * q2.re / ‖u w‖ := by
        have hrew : ‖u w‖ ^ 2 * q2.re / ‖u w‖ = ‖u w‖ * q2.re := by
          field_simp [hnt_pos.ne']
        have hq2_abs : |q2.re| ≤ ε / (1 - t ^ 2) ^ 2 :=
          (Complex.abs_re_le_norm q2).trans hp0_bd
        have hneg : -(ε / (1 - t ^ 2) ^ 2) ≤ q2.re := neg_le_of_abs_le hq2_abs
        rw [hrew]
        linarith [mul_le_mul_of_nonneg_left hneg hnt_pos.le]
      rw [hre_split, add_div]
      have heps : -(ε / (1 - t ^ 2) ^ 2 * ‖u w‖) =
          -((5 * (n : ℝ) ^ 2 * α / (1 - t ^ 2) ^ 2 +
            2 * (n : ℝ) * ((n : ℝ) + 1) * α ^ 2 / (1 - t ^ 2) ^ 2) * ‖φ t‖) := by
        dsimp only [ε, φ, w]; ring
      have hlhs : (starRingEnd ℂ (u w) * q1).re / ‖u w‖ + ‖u w‖ ^ 2 * q2.re / ‖u w‖ =
          ((starRingEnd ℂ (u w) * q1).re + ‖u w‖ ^ 2 * q2.re) / ‖φ t‖ := by
        dsimp only [φ, w]; ring
      linarith
    have hbar := complex_radial_lower_barrier hε hδ hγ hT0 hT1 hd1 hd2 hφ0 hφ'0 hineq
      T (right_mem_Icc.mpr hT0)
    dsimp only [ε, δ, φ] at hbar
    rw [hTz_eq] at hbar
    exact hbar

/-- **Holomorphic and locally biholomorphic radius for `𝓕_{α,0}`** when `2 ≤ n`:
for every `f ∈ polydiskFamily n α`, the normalization `normalizedMap f` is holomorphic and
locally biholomorphic on `polydiskR n (holomorphicRadius n α)`, and
`1 + ∑ i, normCoeff f i * f z i ≠ 0` throughout `polydiskR n (holomorphicRadius n α)`. -/
theorem lemma35_normalizedMap_holomorphic_and_biholomorphic {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    {f : (Fin n → ℂ) → (Fin n → ℂ)} (hf : f ∈ polydiskFamily n α) :
    DifferentiableOn ℂ (normalizedMap f) (polydiskR n (holomorphicRadius n α)) ∧
      IsLocallyBiholomorphicOn (normalizedMap f) (polydiskR n (holomorphicRadius n α)) ∧
      ∀ z ∈ polydiskR n (holomorphicRadius n α),
        1 + ∑ i : Fin n, normCoeff f i * f z i ≠ 0 := by
  have hf' := mem_polydiskFamily_iff.mp hf
  have hbd : HasBoundedSchwarzian f α := by
    rw [hasBoundedSchwarzian_def]; exact ⟨hf'.2.2.2.1, hf'.2.2.2.2⟩
  have hS := polydiskPDEBounded_schwarzianSystem_of_hasBoundedSchwarzian hf'.1 hbd
  have hα : 0 ≤ α := alpha_nonneg_of_polydiskPDEBounded hS
  have hr_ioc := holomorphicRadius_mem_Ioc (n := n) hα
  have hr_sub : polydiskR n (holomorphicRadius n α) ⊆ polydisk n :=
    polydiskR_subset_polydisk (hr_ioc.2.trans (by norm_num))
  obtain ⟨_, u, _, _, _, _, hsol, hu0, hgrad0, hzero_iff, _⟩ :=
    exists_normalizedPDESol hf'.1 hf'.2.1 hf'.2.2.1
  have hden_ne : ∀ z ∈ polydiskR n (holomorphicRadius n α),
      1 + ∑ i : Fin n, normCoeff f i * f z i ≠ 0 := fun z hz ↦ by
    have huz_ne : u z ≠ 0 :=
      (lemma35_normalizedPDESol_ne_zero hn hS hsol hu0 hgrad0 hz).2
    exact (hzero_iff z (hr_sub hz)).not.mp huz_ne
  have hbih_full := isLocallyBiholomorphicOn_normalizedMap (isOpen_polydisk n) hf'.1
  have hsub_dom : polydiskR n (holomorphicRadius n α) ⊆
      {z ∈ polydisk n | 1 + ∑ i : Fin n, normCoeff f i * f z i ≠ 0} :=
    fun z hz ↦ ⟨hr_sub hz, hden_ne z hz⟩
  have hbih : IsLocallyBiholomorphicOn (normalizedMap f)
      (polydiskR n (holomorphicRadius n α)) := by
    rw [isLocallyBiholomorphicOn_iff] at hbih_full ⊢
    exact ⟨hbih_full.1.mono hsub_dom, fun z hz ↦ hbih_full.2 z (hsub_dom hz)⟩
  exact ⟨hbih.1, hbih, hden_ne⟩

/-! ### 4. Finite Order and Uniform Covering Theorem (Theorem 3.6) -/

/-- Minimum of the radial lower barrier on `[0, holomorphicRadius n α]`. -/
private def lemma35BarrierMin (n : ℕ) (α : ℝ) : ℝ :=
  sInf (lowerBarrierSol
    (5 * (n : ℝ) ^ 2 * α + 2 * (n : ℝ) * ((n : ℝ) + 1) * α ^ 2)
    (6 * (n : ℝ) * Real.sqrt n * α * (1 + 2 * lemma33Gamma n α))
    (lemma33Gamma n α) '' Set.Icc 0 (holomorphicRadius n α))

private lemma lemma35BarrierMin_pos_and_le {n : ℕ} {α : ℝ} (hα : 0 ≤ α) :
    0 < lemma35BarrierMin n α ∧
      ∀ t ∈ Set.Icc 0 (holomorphicRadius n α),
        lemma35BarrierMin n α ≤ lowerBarrierSol
          (5 * (n : ℝ) ^ 2 * α + 2 * (n : ℝ) * ((n : ℝ) + 1) * α ^ 2)
          (6 * (n : ℝ) * Real.sqrt n * α * (1 + 2 * lemma33Gamma n α))
          (lemma33Gamma n α) t := by
  let ε : ℝ := 5 * (n : ℝ) ^ 2 * α + 2 * (n : ℝ) * ((n : ℝ) + 1) * α ^ 2
  let δ : ℝ := 6 * (n : ℝ) * Real.sqrt n * α * (1 + 2 * lemma33Gamma n α)
  let γ : ℝ := lemma33Gamma n α
  have hγ : 0 ≤ γ := lemma33Gamma_nonneg hα
  have hε : 0 < ε + 1 := by dsimp [ε]; positivity
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hr := lowerBarrierRadius_mem_Ioo_and_pos hε hδ hγ
  have hsub_ioo : Icc (0 : ℝ) (holomorphicRadius n α) ⊆ Ioo (-1 : ℝ) 1 := fun t ht ↦
    ⟨by linarith [ht.1],
      ht.2.trans_lt (by rw [holomorphicRadius_def]; exact hr.1.2.trans_lt (by norm_num))⟩
  have hy_cont : ContinuousOn (lowerBarrierSol ε δ γ) (Icc 0 (holomorphicRadius n α)) := fun t ht ↦
    ((lowerBarrierSol_hasDerivAt hε δ γ).2.2 t (hsub_ioo ht)).1.continuousAt.continuousWithinAt
  have hne : (Icc (0 : ℝ) (holomorphicRadius n α)).Nonempty := ⟨0, left_mem_Icc.mpr hr.1.1.le⟩
  obtain ⟨t_min, ht_min, hmin⟩ := isCompact_Icc.exists_isMinOn hne hy_cont
  have hbdd : BddBelow (lowerBarrierSol ε δ γ '' Icc 0 (holomorphicRadius n α)) :=
    ⟨lowerBarrierSol ε δ γ t_min, by rintro _ ⟨t, ht, rfl⟩; exact hmin ht⟩
  have hinf_ge : lowerBarrierSol ε δ γ t_min ≤ lemma35BarrierMin n α :=
    le_csInf (hne.image _) (by rintro _ ⟨t, ht, rfl⟩; exact hmin ht)
  exact ⟨lt_of_lt_of_le (hr.2 t_min ht_min) hinf_ge, fun t ht ↦ csInf_le hbdd ⟨t, ht, rfl⟩⟩

/-- Uniform supremum bound on `normalizedMap f` over `polydiskR n (holomorphicRadius n α)`. -/
private def theorem36MapBound (n : ℕ) (α : ℝ) : ℝ :=
  Real.exp (pdeGronwallConst n (holomorphicRadius n α) (4 * Real.sqrt 2 / 3 * α)
    ((4 * Real.sqrt 2 * α + 2 * (n : ℝ) * α ^ 2) * (16 / 9)) / 2) /
    lemma35BarrierMin n α

private lemma theorem36MapBound_pos {n : ℕ} {α : ℝ} (hα : 0 ≤ α) :
    0 < theorem36MapBound n α :=
  div_pos (Real.exp_pos _) (lemma35BarrierMin_pos_and_le hα).1

/-- Uniform Euclidean ball covering radius `s₀(n, α) > 0` for `𝓕_{α,0}` and order bound
`1 / s₀(n, α)` for `𝓕_α`. -/
@[nolint defsWithUnderscore]
def coveringRadius (n : ℕ) (α : ℝ) : ℝ :=
  uniformCoveringRadius (holomorphicRadius n α) (theorem36MapBound n α) / ((n : ℝ) + 1)

/-- Positivity of `coveringRadius n α` whenever `0 ≤ α`. -/
theorem coveringRadius_pos {n : ℕ} {α : ℝ} (hα : 0 ≤ α) : 0 < coveringRadius n α :=
  div_pos (uniformCoveringRadius_pos (holomorphicRadius_mem_Ioc (n := n) hα).1
    (theorem36MapBound_pos hα).le) (by positivity)

/-- **Finite order and uniform Euclidean ball covering theorem** when `2 ≤ n` and `0 ≤ α`:
(1) `λ_α ≤ 1 / coveringRadius n α` (with boundedness of `{|∇J_f(0)| | f ∈ 𝓕_α}`),
(2) every `normalizedMap f` (`f ∈ 𝓕_α`) covers `{w | euclidNorm w < coveringRadius n α}` on
`polydiskR n (holomorphicRadius n α)`, and
(3) every `f ∈ 𝓕_α` covers `{w | euclidNorm w < coveringRadius n α / 2}` on `polydisk n`. -/
theorem theorem36_finite_order_and_covering {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 0 ≤ α) :
    (BddAbove {euclidNorm (cGrad (complexJacobian f) 0) | f ∈ polydiskFamily n α} ∧
        familyOrder n α ≤ 1 / coveringRadius n α) ∧
      (∀ f ∈ polydiskFamily n α,
        {w : Fin n → ℂ | euclidNorm w < coveringRadius n α} ⊆
          normalizedMap f '' polydiskR n (holomorphicRadius n α)) ∧
      (∀ f ∈ polydiskFamily n α,
        {w : Fin n → ℂ | euclidNorm w < coveringRadius n α / 2} ⊆ f '' polydisk n) := by
  have hr_ioc := holomorphicRadius_mem_Ioc (n := n) hα
  have hM_pos : 0 < theorem36MapBound n α := theorem36MapBound_pos hα
  have hs0_pos : 0 < coveringRadius n α := coveringRadius_pos hα
  let r₀ : ℝ := holomorphicRadius n α
  let M : ℝ := theorem36MapBound n α
  let s₁ : ℝ := uniformCoveringRadius r₀ M
  have hs₁_pos : 0 < s₁ := uniformCoveringRadius_pos hr_ioc.1 hM_pos.le
  have hs0_eq : coveringRadius n α = s₁ / ((n : ℝ) + 1) := rfl
  have hs0_le_s1 : coveringRadius n α ≤ s₁ :=
    hs0_eq ▸ div_le_self hs₁_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hcov_s1 : ∀ f ∈ polydiskFamily n α,
      {w : Fin n → ℂ | euclidNorm w < s₁} ⊆ normalizedMap f '' polydiskR n r₀ := by
    intro f hf
    have hf' := mem_polydiskFamily_iff.mp hf
    have hbd_sch : HasBoundedSchwarzian f α := by
      rw [hasBoundedSchwarzian_def]; exact ⟨hf'.2.2.2.1, hf'.2.2.2.2⟩
    have hS := polydiskPDEBounded_schwarzianSystem_of_hasBoundedSchwarzian hf'.1 hbd_sch
    obtain ⟨u₀, u, hu₀_diff, hu₀_0, hpow, hu_eq, hsol, hu_0, hu_grad0, _, _⟩ :=
      exists_normalizedPDESol hf'.1 hf'.2.1 hf'.2.2.1
    have hlem35 := lemma35_normalizedMap_holomorphic_and_biholomorphic hn hf
    have hdiff_g : DifferentiableOn ℂ (normalizedMap f) (Metric.ball (0 : Fin n → ℂ) r₀) := by
      simpa [polydiskR_def] using hlem35.1
    have hg0 : normalizedMap f 0 = 0 := normalizedMap_zero hf'.2.1
    have hdg0 : fderiv ℂ (normalizedMap f) 0 = ContinuousLinearMap.id ℂ (Fin n → ℂ) :=
      fderiv_normalizedMap_zero (isOpen_polydisk n) (zero_mem_polydisk n) hf'.1.1
        hf'.2.1 hf'.2.2.1
    let M₁ : ℝ := 4 * Real.sqrt 2 / 3 * α
    let M₀ : ℝ := (4 * Real.sqrt 2 * α + 2 * (n : ℝ) * α ^ 2) * (16 / 9)
    have hcoeff_bd : ∀ z ∈ Metric.ball (0 : Fin n → ℂ) r₀,
        (∀ k i j, ‖(schwarzianSystem f).P k i j z‖ ≤ M₁) ∧
          (∀ i j, ‖(schwarzianSystem f).P0 i j z‖ ≤ M₀) := by
      intro z hz
      have hz_r : z ∈ polydiskR n r₀ := by simpa [polydiskR_def] using hz
      have hz_half : z ∈ polydiskR n (1 / 2) := by
        rw [polydiskR_def, mem_ball_zero_iff] at hz_r ⊢; exact hz_r.trans_le hr_ioc.2
      have hhalf_ioo : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      refine ⟨fun k i j ↦ ?_, fun i j ↦ ?_⟩
      · calc ‖(schwarzianSystem f).P k i j z‖
            ≤ Real.sqrt 2 * α / (1 - (1 / 2 : ℝ) ^ 2) :=
              norm_pde_P_le_of_mem_polydiskR hS hhalf_ioo hz_half k i j
          _ = M₁ := by dsimp [M₁]; ring
      · calc ‖(schwarzianSystem f).P0 i j z‖
            ≤ (4 * Real.sqrt 2 * α + 2 * (n : ℝ) * α ^ 2) / (1 - (1 / 2 : ℝ) ^ 2) ^ 2 :=
              norm_pde_P0_le_of_mem_polydiskR hn hS hhalf_ioo hz_half i j
          _ = M₀ := by dsimp [M₀]; ring
    have hball_sub : Metric.ball (0 : Fin n → ℂ) r₀ ⊆ polydisk n := by
      rw [← polydiskR_def]; exact polydiskR_subset_polydisk (hr_ioc.2.trans (by norm_num))
    have hvm_bd : ∀ m : Fin n, ∀ z ∈ Metric.ball (0 : Fin n → ℂ) r₀,
        ‖f z m * u₀ z‖ ≤ Real.exp (pdeGronwallConst n r₀ M₁ M₀ / 2) := by
      intro m z hz
      let vm : (Fin n → ℂ) → ℂ := fun w ↦ f w m * u₀ w
      have hvm_sol_full := isSolution_mul_schwarzianSystem (isOpen_polydisk n) hf'.1 hu₀_diff
        one_ne_zero hpow m
      have hvm_sol : (schwarzianSystem f).IsSolution (Metric.ball 0 r₀) vm :=
        ⟨hvm_sol_full.1.mono hball_sub, fun w hw i j ↦ hvm_sol_full.2 w (hball_sub hw) i j⟩
      have hvm0 : vm 0 = 0 := by simp [vm, hf'.2.1]
      have hf_coord_at : DifferentiableAt ℂ (fun w ↦ f w m) 0 :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) m).differentiableAt.comp 0
          (hf'.1.1.differentiableAt ((isOpen_polydisk n).mem_nhds (zero_mem_polydisk n)))
      have hu0_at : DifferentiableAt ℂ u₀ 0 :=
        hu₀_diff.differentiableAt ((isOpen_polydisk n).mem_nhds (zero_mem_polydisk n))
      have hdvm0 : ∀ j : Fin n, cPartial j vm 0 = if m = j then (1 : ℂ) else 0 := fun j ↦ by
        change cPartial j (fun w ↦ f w m * u₀ w) 0 = _
        rw [cPartial_mul hf_coord_at hu0_at j, hu₀_0, mul_one, hf'.2.1, Pi.zero_apply, zero_mul,
          add_zero, ← jacMatrix_apply, hf'.2.2.1, Matrix.one_apply]
      have hinit : ‖vm 0‖ ^ 2 + ∑ j, ‖cPartial j vm 0‖ ^ 2 = 1 := by
        rw [hvm0, norm_zero, zero_pow two_ne_zero, zero_add]
        simp_rw [hdvm0]
        rw [Finset.sum_eq_single m (fun j _ hjm ↦ by simp [hjm.symm])
          (fun hm ↦ absurd (Finset.mem_univ m) hm)]
        simp
      have hgron := pde_solution_norm_sq_add_grad_le hr_ioc.1 (by positivity) (by positivity)
        hcoeff_bd hvm_sol hz
      rw [hinit, one_mul] at hgron
      have hexp_sq : (Real.exp (pdeGronwallConst n r₀ M₁ M₀ / 2)) ^ 2 =
          Real.exp (pdeGronwallConst n r₀ M₁ M₀) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have hsq : ‖vm z‖ ^ 2 ≤ (Real.exp (pdeGronwallConst n r₀ M₁ M₀ / 2)) ^ 2 := by
        rw [hexp_sq]
        linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg ‖cPartial j vm z‖]
      exact (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp hsq
    have hbd_g : ∀ z ∈ Metric.ball (0 : Fin n → ℂ) r₀, ‖normalizedMap f z‖ ≤ M := by
      intro z hz
      refine (pi_norm_le_iff_of_nonneg hM_pos.le).mpr fun m ↦ ?_
      have hz_r : z ∈ polydiskR n r₀ := by simpa [polydiskR_def] using hz
      have hu₀_ne : u₀ z ≠ 0 := by
        intro h0; have := hpow z (hball_sub hz); simp [h0] at this
      have huz_lower := (lemma35_normalizedPDESol_ne_zero hn hS hsol hu_0 hu_grad0 hz_r).1
      have hmin_le := (lemma35BarrierMin_pos_and_le (n := n) hα).2 ‖z‖
        ⟨norm_nonneg z, (by simpa [polydiskR_def, mem_ball_zero_iff] using hz : ‖z‖ < r₀).le⟩
      have hmin_pos := (lemma35BarrierMin_pos_and_le (n := n) hα).1
      have hdiv_eq : normalizedMap f z m = (f z m * u₀ z) / u z := by
        rw [normalizedMap_apply, moebiusNormMap_apply, hu_eq, normalizedPDESol_apply]
        field_simp [hu₀_ne]
      rw [hdiv_eq, norm_div]
      exact div_le_div₀ (Real.exp_pos _).le (hvm_bd m z hz) hmin_pos (hmin_le.trans huz_lower)
    simpa only [polydiskR_def] using
      euclidBall_subset_image_of_uniform_bound hr_ioc.1 hM_pos.le hdiff_g hg0 hdg0 hbd_g
  have ha_le : ∀ f ∈ polydiskFamily n α, euclidNorm (normCoeff f) ≤ 1 / s₁ := by
    intro f hf
    by_contra hlt
    push Not at hlt
    let a : Fin n → ℂ := normCoeff f
    have hlt' : s₁⁻¹ < euclidNorm a := by simpa [a, one_div] using hlt
    have ha_pos : 0 < euclidNorm a := lt_trans (inv_pos.mpr hs₁_pos) hlt'
    have hainv_lt : (euclidNorm a)⁻¹ < s₁ := (inv_lt_comm₀ ha_pos hs₁_pos).mpr hlt'
    let w : Fin n → ℂ := (((euclidNorm a ^ 2)⁻¹ : ℝ) : ℂ) • fun i ↦ starRingEnd ℂ (a i)
    have hw_norm : euclidNorm w < s₁ := by
      have hconj : euclidNorm (fun i ↦ starRingEnd ℂ (a i)) = euclidNorm a := by
        simp [euclidNorm_def]
      have hmul_a : (euclidNorm a ^ 2)⁻¹ * euclidNorm a = (euclidNorm a)⁻¹ := by
        field_simp [ha_pos.ne']
      rw [euclidNorm_smul, hconj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (sq_pos_of_pos ha_pos)), hmul_a]
      exact hainv_lt
    obtain ⟨z, hz_r, hgz⟩ := hcov_s1 f hf hw_norm
    have hden_ne : 1 + ∑ i : Fin n, a i * f z i ≠ 0 :=
      (lemma35_normalizedMap_holomorphic_and_biholomorphic hn hf).2.2 z hz_r
    have hrec := one_sub_sum_mul_moebiusNormMap_mul (a := a) (w := f z) hden_ne
    have hg_eq : moebiusNormMap a (f z) = w := by simpa [normalizedMap_apply, a] using hgz
    rw [hg_eq] at hrec
    have hsum_w : ∑ i : Fin n, a i * w i = 1 := by
      have ha2_ne : ((euclidNorm a ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 ha_pos.ne')
      calc ∑ i : Fin n, a i * w i
          = ∑ i : Fin n, (((euclidNorm a ^ 2)⁻¹ : ℝ) : ℂ) * (a i * starRingEnd ℂ (a i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [w, Pi.smul_apply, smul_eq_mul]; ring
        _ = (((euclidNorm a ^ 2)⁻¹ : ℝ) : ℂ) * ∑ i : Fin n, ((‖a i‖ ^ 2 : ℝ) : ℂ) := by
            rw [← Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Complex.mul_conj']; push_cast; ring
        _ = (((euclidNorm a ^ 2)⁻¹ : ℝ) : ℂ) * ((euclidNorm a ^ 2 : ℝ) : ℂ) := by
            congr 1
            rw [euclidNorm_sq]
            push_cast; rfl
        _ = 1 := by
            rw [Complex.ofReal_inv, inv_mul_cancel₀ ha2_ne]
    rw [hsum_w, sub_self, zero_mul] at hrec
    exact one_ne_zero hrec.symm
  have hpart1 : BddAbove {euclidNorm (cGrad (complexJacobian f) 0) | f ∈ polydiskFamily n α} ∧
      familyOrder n α ≤ 1 / coveringRadius n α := by
    rw [familyOrder_le_iff]
    refine ⟨(div_pos zero_lt_one hs0_pos).le, fun f hf ↦ ?_⟩
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hnorm := euclidNorm_normCoeff f
    have hle := ha_le f hf
    rw [hnorm] at hle
    calc euclidNorm (cGrad (complexJacobian f) 0)
        = ((n : ℝ) + 1) * ((1 / ((n : ℝ) + 1)) * euclidNorm (cGrad (complexJacobian f) 0)) := by
          field_simp [hn1_pos.ne']
      _ ≤ ((n : ℝ) + 1) * (1 / s₁) := mul_le_mul_of_nonneg_left hle hn1_pos.le
      _ = 1 / coveringRadius n α := by
          rw [hs0_eq]
          field_simp [hn1_pos.ne', hs₁_pos.ne']
  have hpart2 : ∀ f ∈ polydiskFamily n α,
      {w : Fin n → ℂ | euclidNorm w < coveringRadius n α} ⊆
        normalizedMap f '' polydiskR n (holomorphicRadius n α) :=
    fun f hf w hw ↦ hcov_s1 f hf (lt_of_lt_of_le hw hs0_le_s1)
  have hpart3 : ∀ f ∈ polydiskFamily n α,
      {w : Fin n → ℂ | euclidNorm w < coveringRadius n α / 2} ⊆ f '' polydisk n := by
    intro f hf v hv
    let a : Fin n → ℂ := normCoeff f
    have ha_le_s1 : euclidNorm a ≤ 1 / s₁ := ha_le f hf
    have hv_s1 : euclidNorm v < s₁ / 2 := lt_of_lt_of_le hv (by linarith [hs0_le_s1])
    have hsum_lt : ‖∑ i : Fin n, a i * v i‖ < 1 / 2 := by
      have hcs := norm_dotProduct_le_euclidNorm a v
      by_cases hv0 : euclidNorm v = 0
      · rw [hv0, mul_zero] at hcs
        linarith
      · have hv_pos : 0 < euclidNorm v := lt_of_le_of_ne (euclidNorm_nonneg v) (Ne.symm hv0)
        calc ‖∑ i : Fin n, a i * v i‖
            ≤ euclidNorm a * euclidNorm v := hcs
          _ ≤ (1 / s₁) * euclidNorm v := mul_le_mul_of_nonneg_right ha_le_s1 hv_pos.le
          _ < (1 / s₁) * (s₁ / 2) := mul_lt_mul_of_pos_left hv_s1 (div_pos zero_lt_one hs₁_pos)
          _ = 1 / 2 := by field_simp [hs₁_pos.ne']
    have hden_gt : 1 / 2 < ‖1 + ∑ i : Fin n, a i * v i‖ := by
      have htri : ‖(1 : ℂ)‖ ≤ ‖1 + ∑ i : Fin n, a i * v i‖ + ‖-(∑ i : Fin n, a i * v i)‖ := by
        simpa [add_neg_cancel_right] using
          norm_add_le (1 + ∑ i : Fin n, a i * v i) (-(∑ i : Fin n, a i * v i))
      rw [norm_one, norm_neg] at htri
      linarith
    have hden_ne : 1 + ∑ i : Fin n, a i * v i ≠ 0 := by
      rw [← norm_pos_iff]; linarith
    have hT_lt : euclidNorm (moebiusNormMap a v) < s₁ := by
      have heq : moebiusNormMap a v = ((1 + ∑ i : Fin n, a i * v i)⁻¹) • v := by
        ext m; simp [moebiusNormMap_apply, div_eq_inv_mul]
      rw [heq, euclidNorm_smul, norm_inv]
      have hinv_lt : ‖1 + ∑ i : Fin n, a i * v i‖⁻¹ < 2 := by
        rw [inv_lt_iff_one_lt_mul₀ (by linarith)]
        linarith
      calc ‖1 + ∑ i : Fin n, a i * v i‖⁻¹ * euclidNorm v
          < 2 * (s₁ / 2) := mul_lt_mul_of_nonneg hinv_lt hv_s1 (inv_nonneg.mpr (by linarith))
            (euclidNorm_nonneg v)
        _ = s₁ := by ring
    obtain ⟨z, hz_r, hgz⟩ := hcov_s1 f hf hT_lt
    have hz_poly : z ∈ polydisk n := polydiskR_subset_polydisk (hr_ioc.2.trans (by norm_num)) hz_r
    have hden_fz : 1 + ∑ i : Fin n, a i * f z i ≠ 0 :=
      (lemma35_normalizedMap_holomorphic_and_biholomorphic hn hf).2.2 z hz_r
    have hfz_eq : f z = v := by
      calc f z = moebiusNormMap (-a) (moebiusNormMap a (f z)) :=
            (moebiusNormMap_neg_comp hden_fz).symm
        _ = moebiusNormMap (-a) (moebiusNormMap a v) := by
            simpa [normalizedMap_apply, a] using congrArg (moebiusNormMap (-a)) hgz
        _ = v := moebiusNormMap_neg_comp hden_ne
    exact ⟨z, hz_poly, hfz_eq⟩
  exact ⟨hpart1, hpart2, hpart3⟩

end Papers.arxiv_2208_06934

end
