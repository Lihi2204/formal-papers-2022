module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Canale, "Multipolar potentials and
   weighted Hardy inequalities", arXiv:2212.00835, https://arxiv.org/abs/2212.00835. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.WeightedSpace.Basic
public import PaperLib.Analysis.Sobolev.WeightedSpace.Local

import PaperLib.Analysis.Sobolev.Hardy.Radial
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Definitions, Algebraic Identities, and Hypotheses for Weighted Multipolar Hardy Inequalities

Defines the multipolar pairwise-interaction potential `V`, product profile `f`, logarithmic
gradient `G`, vector field `F`, weighted drift `W`, optimal constants `c_{N,μ}` and `c_{N,n,μ}`,
illustrative weight family `\mu`, and hypotheses `H_1)–H_4)` from A. Canale, *Multipolar
potentials and weighted Hardy inequalities* (`arXiv:2212.00835v1`), together with the pointwise
Laplacian, polarization, and `C¹` drift consistency identities.

## Main declarations

* `Papers.arxiv_2212_00835.multipolarPotential`,
  `tendsto_multipolarPotential_mul_norm_sub_sq`, `multipolarProfile`, `multipolarLogGrad`,
  `multipolarField`, `weightedMultipolarDrift`: core potential, pole asymptotic, profile,
  vector field, and drift.
* `Papers.arxiv_2212_00835.canaleBeta`, `canaleConstant`, `canaleBetaOpt`, `canaleConstantOpt`,
  `canaleWeight`: optimal exponents, Hardy constants, and illustrative weight family.
* `Papers.arxiv_2212_00835.HypothesisH1`, `HypothesisH2`, `HypothesisH3`, `HypothesisH4`:
  standing admissibility, drift-upper-bound, ball-average, and optimality weight hypotheses.
* `Papers.arxiv_2212_00835.trace_fderiv_gradient_multipolarProfile_div_eq`,
  `neg_trace_fderiv_gradient_multipolarProfile_div_eq`,
  `weightedMultipolarDrift_ae_eq_of_contDiffOn`: Laplacian and `C¹` consistency identities.

## Source correspondence

* `main.tex` (`arXiv:2212.00835v1`):
  * Eq. `\label{V}`, `\label{def V}` and pole asymptotic (`main.tex` L308):
    `multipolarPotential`, `tendsto_multipolarPotential_mul_norm_sub_sq`.
  * Hypotheses `H_1)–H_3)` (`\label{cond W}`): `weightedMultipolarDrift`, `HypothesisH1`,
    `HypothesisH2`, `HypothesisH3`.
  * Eq. `\label{def mu}`: `canaleWeight`.
  * Proof intermediates (`\label{def F}`, `\label{delta f su f}`): `multipolarProfile`,
    `multipolarLogGrad`, `multipolarField`, `trace_fderiv_gradient_multipolarProfile_div_eq`,
    `neg_trace_fderiv_gradient_multipolarProfile_div_eq`.
  * Hypothesis `H_4)`: `HypothesisH4`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_00835

open Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace WeightedSobolev
open scoped ContDiff ENNReal Gradient InnerProductSpace Topology

/-! ### Multipolar potential, profile, logarithmic gradient, and vector field -/

section MultipolarDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- Multipolar pairwise-interaction potential
`V(x) = 2⁻¹ * ∑ i, ∑ j ≠ i, ‖a i - a j‖ ^ 2 / (‖x - a i‖ ^ 2 * ‖x - a j‖ ^ 2)`. -/
def multipolarPotential {n : ℕ} (a : Fin n → E) (x : E) : ℝ :=
  (2 : ℝ)⁻¹ * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
    ‖a i - a j‖ ^ 2 / (‖x - a i‖ ^ 2 * ‖x - a j‖ ^ 2)

/-- Unfolding formula for `multipolarPotential`. -/
theorem multipolarPotential_def {n : ℕ} (a : Fin n → E) (x : E) :
    multipolarPotential a x = (2 : ℝ)⁻¹ * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      ‖a i - a j‖ ^ 2 / (‖x - a i‖ ^ 2 * ‖x - a j‖ ^ 2) := rfl

@[simp, grind =] theorem multipolarPotential_zero (a : Fin 0 → E) (x : E) :
    multipolarPotential a x = 0 := by simp [multipolarPotential_def]

@[simp, grind =] theorem multipolarPotential_one (a : Fin 1 → E) (x : E) :
    multipolarPotential a x = 0 := by simp [multipolarPotential_def]

/-- For `n ≤ 1`, the off-diagonal sum is empty so `multipolarPotential a x = 0`. -/
theorem multipolarPotential_eq_zero_of_le_one {n : ℕ} (hn : n ≤ 1) (a : Fin n → E) (x : E) :
    multipolarPotential a x = 0 := by
  rw [multipolarPotential_def]
  suffices ∀ i : Fin n, (∑ j ∈ Finset.univ.erase i,
      ‖a i - a j‖ ^ 2 / (‖x - a i‖ ^ 2 * ‖x - a j‖ ^ 2)) = 0 by simp [this]
  intro i; refine Finset.sum_eq_zero fun j hj ↦ ?_
  exact absurd (Fin.ext (by omega)) (Finset.mem_erase.mp hj).1

/-- Explicit dipole formula for `n = 2`. -/
theorem multipolarPotential_two (a : Fin 2 → E) (x : E) :
    multipolarPotential a x = ‖a 0 - a 1‖ ^ 2 / (‖x - a 0‖ ^ 2 * ‖x - a 1‖ ^ 2) := by
  rw [multipolarPotential_def, Fin.sum_univ_two]
  have h0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have h1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [h0, h1, Finset.sum_singleton, Finset.sum_singleton, norm_sub_rev (a 1) (a 0)]; ring

/-- `multipolarPotential a x` is everywhere nonnegative. -/
theorem multipolarPotential_nonneg {n : ℕ} (a : Fin n → E) (x : E) :
    0 ≤ multipolarPotential a x := by
  rw [multipolarPotential_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- Away from `Set.range a`, `multipolarPotential a x` is positive when `a i ≠ a j`. -/
theorem multipolarPotential_pos_of_ne {n : ℕ} {a : Fin n → E} {i j : Fin n} (hab : a i ≠ a j)
    {x : E} (hx : x ∉ Set.range a) : 0 < multipolarPotential a x := by
  have hij : j ≠ i := fun h ↦ hab (h ▸ rfl)
  have hxi : 0 < ‖x - a i‖ := norm_sub_pos_iff.2 fun h ↦ hx ⟨i, h.symm⟩
  have hxj : 0 < ‖x - a j‖ := norm_sub_pos_iff.2 fun h ↦ hx ⟨j, h.symm⟩
  have hab_pos : 0 < ‖a i - a j‖ := norm_sub_pos_iff.2 hab
  rw [multipolarPotential_def]
  refine mul_pos (by positivity) (Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    by positivity) ⟨i, Finset.mem_univ i, Finset.sum_pos' (fun _ _ ↦ by positivity)
    ⟨j, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩, by positivity⟩⟩)

/-- Near each pole `a i` (for distinct poles `Function.Injective a` and `1 ≤ n`),
`V(x) * ‖x - a i‖ ^ 2 → n - 1` as `x → a i` with `x ≠ a i` (`main.tex` L308). -/
theorem tendsto_multipolarPotential_mul_norm_sub_sq {n : ℕ} (hn : 1 ≤ n)
    {a : Fin n → E} (hinj : Function.Injective a) (i : Fin n) :
    Tendsto (fun x : E ↦ multipolarPotential a x * ‖x - a i‖ ^ 2) (𝓝[≠] (a i))
      (𝓝 ((n : ℝ) - 1)) := by
  have hcancel : ∀ A B C : ℝ, B ≠ 0 → A / (B * C) * B = A / C := by
    intro A B C hB
    by_cases hC : C = 0
    · simp [hC]
    · field_simp [hB, hC]
  have heq : ∀ x : E, x ≠ a i →
      multipolarPotential a x * ‖x - a i‖ ^ 2 =
        (2 : ℝ)⁻¹ * ((∑ j ∈ Finset.univ.erase i, ‖a i - a j‖ ^ 2 / ‖x - a j‖ ^ 2) +
          (∑ k ∈ Finset.univ.erase i, ‖a k - a i‖ ^ 2 / ‖x - a k‖ ^ 2) +
          ∑ k ∈ Finset.univ.erase i, ∑ j ∈ (Finset.univ.erase k).erase i,
            ‖a k - a j‖ ^ 2 / (‖x - a k‖ ^ 2 * ‖x - a j‖ ^ 2) * ‖x - a i‖ ^ 2) := by
    intro x hx
    have hxi2 : ‖x - a i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_sub_pos_iff.2 hx).ne'
    rw [multipolarPotential_def, mul_assoc,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    rw [add_mul, Finset.sum_mul, Finset.sum_mul]
    have h1 : (∑ j ∈ Finset.univ.erase i,
        ‖a i - a j‖ ^ 2 / (‖x - a i‖ ^ 2 * ‖x - a j‖ ^ 2) * ‖x - a i‖ ^ 2) =
        ∑ j ∈ Finset.univ.erase i, ‖a i - a j‖ ^ 2 / ‖x - a j‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ hcancel _ _ _ hxi2
    have h2 : (∑ k ∈ Finset.univ.erase i,
        (∑ j ∈ Finset.univ.erase k,
          ‖a k - a j‖ ^ 2 / (‖x - a k‖ ^ 2 * ‖x - a j‖ ^ 2)) * ‖x - a i‖ ^ 2) =
        (∑ k ∈ Finset.univ.erase i, ‖a k - a i‖ ^ 2 / ‖x - a k‖ ^ 2) +
          ∑ k ∈ Finset.univ.erase i, ∑ j ∈ (Finset.univ.erase k).erase i,
            ‖a k - a j‖ ^ 2 / (‖x - a k‖ ^ 2 * ‖x - a j‖ ^ 2) * ‖x - a i‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hik : i ∈ Finset.univ.erase k :=
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1.symm, Finset.mem_univ i⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase k) _ hik, add_mul, Finset.sum_mul,
        mul_comm (‖x - a k‖ ^ 2) (‖x - a i‖ ^ 2), hcancel _ _ _ hxi2]
    rw [h1, h2, add_assoc]
  have hcont_norm_sq : ∀ b : E, Continuous (fun x : E ↦ ‖x - b‖ ^ 2) :=
    fun b ↦ (continuous_id.sub continuous_const).norm.pow 2
  have hlim1 : ∀ j ∈ Finset.univ.erase i,
      Tendsto (fun x : E ↦ ‖a i - a j‖ ^ 2 / ‖x - a j‖ ^ 2) (𝓝 (a i)) (𝓝 1) := by
    intro j hj
    have hden : ‖a i - a j‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_sub_pos_iff.2 (hinj.ne (Finset.mem_erase.mp hj).1.symm)).ne'
    have hlim := (tendsto_const_nhds (x := ‖a i - a j‖ ^ 2)).div
      (hcont_norm_sq (a j)).continuousAt hden
    rwa [div_self hden] at hlim
  have hlim2 : ∀ k ∈ Finset.univ.erase i,
      Tendsto (fun x : E ↦ ‖a k - a i‖ ^ 2 / ‖x - a k‖ ^ 2) (𝓝 (a i)) (𝓝 1) :=
    fun k hk ↦ by simpa only [norm_sub_rev (a k) (a i)] using hlim1 k hk
  have hlim3 : ∀ k ∈ Finset.univ.erase i, ∀ j ∈ (Finset.univ.erase k).erase i,
      Tendsto (fun x : E ↦ ‖a k - a j‖ ^ 2 / (‖x - a k‖ ^ 2 * ‖x - a j‖ ^ 2) * ‖x - a i‖ ^ 2)
        (𝓝 (a i)) (𝓝 0) := by
    intro k hk j hj
    have hdk : ‖a i - a k‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_sub_pos_iff.2 (hinj.ne (Finset.mem_erase.mp hk).1.symm)).ne'
    have hdj : ‖a i - a j‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_sub_pos_iff.2 (hinj.ne (Finset.mem_erase.mp hj).1.symm)).ne'
    have hquot := (tendsto_const_nhds (x := ‖a k - a j‖ ^ 2)).div
      ((hcont_norm_sq (a k)).continuousAt.mul (hcont_norm_sq (a j)).continuousAt)
      (mul_ne_zero hdk hdj)
    have hprod := hquot.mul (hcont_norm_sq (a i)).continuousAt
    dsimp only at hprod
    rwa [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero] at hprod
  have htendsto_sum : ∀ (s : Finset (Fin n)) {f : Fin n → E → ℝ} {b : Fin n → ℝ},
      (∀ k ∈ s, Tendsto (f k) (𝓝 (a i)) (𝓝 (b k))) →
      Tendsto (fun x : E ↦ ∑ k ∈ s, f k x) (𝓝 (a i)) (𝓝 (∑ k ∈ s, b k)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro f b _; simp
    | @insert k s hks ih =>
      intro f b hf
      simp_rw [Finset.sum_insert hks]
      exact (hf k (Finset.mem_insert_self k s)).add
        (ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm))
  have hsum1 := htendsto_sum (Finset.univ.erase i) hlim1
  have hsum2 := htendsto_sum (Finset.univ.erase i) hlim2
  have hsum3 := htendsto_sum (Finset.univ.erase i) fun k hk ↦
    htendsto_sum ((Finset.univ.erase k).erase i) (hlim3 k hk)
  have hcard : (∑ _j ∈ Finset.univ.erase i, (1 : ℝ)) = (n : ℝ) - 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, Nat.cast_sub hn, Nat.cast_one]
  have htot : Tendsto (fun x : E ↦
      (2 : ℝ)⁻¹ * ((∑ j ∈ Finset.univ.erase i, ‖a i - a j‖ ^ 2 / ‖x - a j‖ ^ 2) +
        (∑ k ∈ Finset.univ.erase i, ‖a k - a i‖ ^ 2 / ‖x - a k‖ ^ 2) +
        ∑ k ∈ Finset.univ.erase i, ∑ j ∈ (Finset.univ.erase k).erase i,
          ‖a k - a j‖ ^ 2 / (‖x - a k‖ ^ 2 * ‖x - a j‖ ^ 2) * ‖x - a i‖ ^ 2))
      (𝓝 (a i)) (𝓝 ((n : ℝ) - 1)) := by
    have hlim := ((hsum1.add hsum2).add hsum3).const_mul (2 : ℝ)⁻¹
    have hval : (2 : ℝ)⁻¹ * ((∑ _j ∈ Finset.univ.erase i, (1 : ℝ)) +
        (∑ _k ∈ Finset.univ.erase i, (1 : ℝ)) +
        ∑ _k ∈ Finset.univ.erase i, ∑ _j ∈ (Finset.univ.erase _k).erase i, (0 : ℝ)) =
        (n : ℝ) - 1 := by
      rw [hcard]
      simp only [Finset.sum_const_zero, add_zero]
      ring
    rwa [hval] at hlim
  exact (htot.mono_left nhdsWithin_le_nhds).congr'
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun x hx ↦ (heq x hx).symm)

/-- Multipolar product profile `f(x) = ∏ i : Fin n, ‖x - a i‖ ^ (-β)`. -/
def multipolarProfile {n : ℕ} (a : Fin n → E) (β : ℝ) (x : E) : ℝ :=
  ∏ i : Fin n, ‖x - a i‖ ^ (-β)

/-- Unfolding formula for `multipolarProfile`. -/
theorem multipolarProfile_def {n : ℕ} (a : Fin n → E) (β : ℝ) (x : E) :
    multipolarProfile a β x = ∏ i : Fin n, ‖x - a i‖ ^ (-β) := rfl

@[simp, grind =] theorem multipolarProfile_zero_poles (a : Fin 0 → E) (β : ℝ) (x : E) :
    multipolarProfile a β x = 1 := by simp [multipolarProfile_def]

@[simp, grind =] theorem multipolarProfile_zero {n : ℕ} (a : Fin n → E) (x : E) :
    multipolarProfile a 0 x = 1 := by simp [multipolarProfile_def]

/-- `multipolarProfile a β x` is everywhere nonnegative. -/
theorem multipolarProfile_nonneg {n : ℕ} (a : Fin n → E) (β : ℝ) (x : E) :
    0 ≤ multipolarProfile a β x := by
  rw [multipolarProfile_def]; exact Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _

/-- Away from `Set.range a`, `multipolarProfile a β x` is strictly positive. -/
theorem multipolarProfile_pos {n : ℕ} (a : Fin n → E) (β : ℝ) {x : E} (hx : x ∉ Set.range a) :
    0 < multipolarProfile a β x := by
  rw [multipolarProfile_def]
  exact Finset.prod_pos fun i _ ↦
    Real.rpow_pos_of_pos (norm_sub_pos_iff.2 fun h ↦ hx ⟨i, h.symm⟩) (-β)

/-- Illustrative multipolar weight family
`μ(x) = (∏ i, ‖x - a i‖ ^ (-γ)) * exp(-δ * ∑ j, ‖x - a j‖ ^ m)`. -/
def canaleWeight {n : ℕ} (a : Fin n → E) (γ δ m : ℝ) (x : E) : ℝ :=
  (∏ i : Fin n, ‖x - a i‖ ^ (-γ)) * Real.exp (-δ * ∑ j : Fin n, ‖x - a j‖ ^ m)

/-- Unfolding formula for `canaleWeight`. -/
theorem canaleWeight_def {n : ℕ} (a : Fin n → E) (γ δ m : ℝ) (x : E) :
    canaleWeight a γ δ m x =
      (∏ i : Fin n, ‖x - a i‖ ^ (-γ)) * Real.exp (-δ * ∑ j : Fin n, ‖x - a j‖ ^ m) := rfl

@[simp, grind =] theorem canaleWeight_zero_poles (a : Fin 0 → E) (γ δ m : ℝ) (x : E) :
    canaleWeight a γ δ m x = 1 := by simp [canaleWeight_def]

/-- `canaleWeight` is strictly positive away from `Set.range a`. -/
theorem canaleWeight_pos {n : ℕ} (a : Fin n → E) (γ δ m : ℝ) {x : E}
    (hx : x ∉ Set.range a) : 0 < canaleWeight a γ δ m x := by
  rw [canaleWeight_def]
  refine mul_pos (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (norm_sub_pos_iff.2
    fun h ↦ hx ⟨i, h.symm⟩) (-γ)) (Real.exp_pos _)

/-- `canaleWeight` is strictly positive everywhere when `γ = 0`. -/
theorem canaleWeight_zero_gamma_pos {n : ℕ} (a : Fin n → E) (δ m : ℝ) (x : E) :
    0 < canaleWeight a 0 δ m x := by
  rw [canaleWeight_def]; simp [Real.exp_pos]

variable [NormedSpace ℝ E]

/-- Logarithmic gradient `G(x) = ∇f(x)/f(x) = -∑ i, (β / ‖x - a i‖ ^ 2) • (x - a i)`. -/
def multipolarLogGrad {n : ℕ} (a : Fin n → E) (β : ℝ) (x : E) : E :=
  -∑ i : Fin n, (β / ‖x - a i‖ ^ 2) • (x - a i)

/-- Unfolding formula for `multipolarLogGrad`. -/
theorem multipolarLogGrad_def {n : ℕ} (a : Fin n → E) (β : ℝ) (x : E) :
    multipolarLogGrad a β x = -∑ i : Fin n, (β / ‖x - a i‖ ^ 2) • (x - a i) := rfl

@[simp, grind =] theorem multipolarLogGrad_zero_poles (a : Fin 0 → E) (β : ℝ) (x : E) :
    multipolarLogGrad a β x = 0 := by simp [multipolarLogGrad_def]

@[simp, grind =] theorem multipolarLogGrad_zero {n : ℕ} (a : Fin n → E) (x : E) :
    multipolarLogGrad a 0 x = 0 := by simp [multipolarLogGrad_def]

/-- Multipolar vector field `F(x) = -(∇f/f)(x) * μ(x) = ∑ i, (β * μ x / ‖x - a i‖ ^ 2) • (x - a i)`.
-/
def multipolarField {n : ℕ} (μ : E → ℝ) (a : Fin n → E) (β : ℝ) (x : E) : E :=
  ∑ i : Fin n, (β * μ x / ‖x - a i‖ ^ 2) • (x - a i)

/-- Unfolding formula for `multipolarField`. -/
theorem multipolarField_def {n : ℕ} (μ : E → ℝ) (a : Fin n → E) (β : ℝ) (x : E) :
    multipolarField μ a β x = ∑ i : Fin n, (β * μ x / ‖x - a i‖ ^ 2) • (x - a i) := rfl

@[simp, grind =] theorem multipolarField_zero_poles (μ : E → ℝ) (a : Fin 0 → E) (β : ℝ) (x : E) :
    multipolarField μ a β x = 0 := by simp [multipolarField_def]

@[simp, grind =] theorem multipolarField_zero_beta {n : ℕ} (μ : E → ℝ) (a : Fin n → E) (x : E) :
    multipolarField μ a 0 x = 0 := by simp [multipolarField_def]

/-- Relation `F(x) = -(μ(x) • multipolarLogGrad a β x)`. -/
theorem multipolarField_eq_neg_smul_multipolarLogGrad {n : ℕ} (μ : E → ℝ) (a : Fin n → E)
    (β : ℝ) (x : E) : multipolarField μ a β x = -(μ x • multipolarLogGrad a β x) := by
  rw [multipolarField_def, multipolarLogGrad_def, smul_neg, neg_neg, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul]; congr 1; ring

/-- Pointwise norm bound `‖multipolarField μ a β x‖ ≤ ∑ i, |β| * |μ x| / ‖x - a i‖`. -/
theorem norm_multipolarField_le {n : ℕ} (μ : E → ℝ) (a : Fin n → E) (β : ℝ) (x : E) :
    ‖multipolarField μ a β x‖ ≤ ∑ i : Fin n, |β| * |μ x| / ‖x - a i‖ := by
  rw [multipolarField_def]
  refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, sq_abs]
  by_cases hxi : ‖x - a i‖ = 0
  · simp [hxi]
  · have hpos : 0 < ‖x - a i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxi)
    calc |β| * |μ x| / ‖x - a i‖ ^ 2 * ‖x - a i‖
        = |β| * |μ x| / ‖x - a i‖ := by field_simp [hpos.ne']
      _ ≤ _ := le_rfl

end MultipolarDefs

section MultipolarMeasurable

/-- `multipolarPotential a` is Borel measurable on `E`. -/
theorem measurable_multipolarPotential {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [OpensMeasurableSpace E] {n : ℕ} (a : Fin n → E) :
    Measurable (multipolarPotential a) := by
  have heq : multipolarPotential a = fun x ↦ (2 : ℝ)⁻¹ * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      ‖a i - a j‖ ^ 2 / (‖x - a i‖ ^ 2 * ‖x - a j‖ ^ 2) := funext (multipolarPotential_def a)
  rw [heq]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    Finset.measurable_sum (Finset.univ.erase i) fun j _ ↦ measurable_const.div ?_)
  exact (((continuous_id.sub continuous_const).norm.pow 2).mul
    ((continuous_id.sub continuous_const).norm.pow 2)).measurable

/-- `multipolarProfile a β` is Borel measurable on `E`. -/
theorem measurable_multipolarProfile {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [OpensMeasurableSpace E] {n : ℕ} (a : Fin n → E) (β : ℝ) :
    Measurable (multipolarProfile a β) := by
  have heq : multipolarProfile a β = fun x ↦ ∏ i : Fin n, ‖x - a i‖ ^ (-β) :=
    funext (multipolarProfile_def a β)
  rw [heq]
  exact Finset.measurable_prod Finset.univ fun i _ ↦
    ((continuous_id.sub continuous_const).norm.measurable).pow_const (-β)

/-- `multipolarLogGrad a β` is Borel measurable on finite-dimensional `E`. -/
theorem measurable_multipolarLogGrad {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {n : ℕ} (a : Fin n → E) (β : ℝ) :
    Measurable (multipolarLogGrad a β) := by
  have heq : multipolarLogGrad a β = fun x ↦ -∑ i : Fin n, (β / ‖x - a i‖ ^ 2) • (x - a i) :=
    funext (multipolarLogGrad_def a β)
  rw [heq]
  refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).neg
  exact (measurable_const.div ((continuous_id.sub continuous_const).norm.pow 2).measurable).smul
    (continuous_id.sub continuous_const).measurable

/-- `canaleWeight` is Borel measurable on `E`. -/
theorem measurable_canaleWeight {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [OpensMeasurableSpace E] {n : ℕ} (a : Fin n → E) (γ δ m : ℝ) :
    Measurable (canaleWeight a γ δ m) := by
  have heq : canaleWeight a γ δ m = fun x ↦
      (∏ i : Fin n, ‖x - a i‖ ^ (-γ)) * Real.exp (-δ * ∑ j : Fin n, ‖x - a j‖ ^ m) :=
    funext (canaleWeight_def a γ δ m)
  rw [heq]
  refine (Finset.measurable_prod Finset.univ fun i _ ↦
    ((continuous_id.sub continuous_const).norm.measurable).pow_const (-γ)).mul ?_
  exact Real.continuous_exp.measurable.comp (measurable_const.mul (Finset.measurable_sum
    Finset.univ fun j _ ↦ ((continuous_id.sub continuous_const).norm.measurable).pow_const m))

end MultipolarMeasurable

/-! ### Pointwise algebraic, envelope, and Laplacian identities -/

section MultipolarAlgebraic

private lemma sum_offDiag_add_eq {n : ℕ} (f : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (f j + f i)) =
      2 * ((n : ℝ) - 1) * ∑ i : Fin n, f i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hcard : ∀ i : Fin n, ((Finset.univ.erase i).card : ℝ) = (n : ℝ) - 1 := fun i ↦ by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub hn, Nat.cast_one]
    have h1 : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f j) =
        ((n : ℝ) - 1) * ∑ i : Fin n, f i := by
      have herase : ∀ i : Fin n, (∑ j ∈ Finset.univ.erase i, f j) = (∑ j : Fin n, f j) - f i :=
        fun i ↦ Finset.sum_erase_eq_sub (Finset.mem_univ i)
      simp_rw [herase, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; ring
    have h2 : (∑ i : Fin n, ∑ _j ∈ Finset.univ.erase i, f i) =
        ((n : ℝ) - 1) * ∑ i : Fin n, f i := by
      simp_rw [Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum]
    calc (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (f j + f i))
        = (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f j) +
            ∑ i : Fin n, ∑ _j ∈ Finset.univ.erase i, f i := by simp_rw [Finset.sum_add_distrib]
      _ = 2 * ((n : ℝ) - 1) * ∑ i : Fin n, f i := by rw [h1, h2]; ring

/-- Global inverse-square envelope `multipolarPotential a x ≤ 2 * (n - 1) * ∑ i, ‖x - a i‖⁻²`. -/
theorem multipolarPotential_le_two_mul_pred_sum_inv_sq {E : Type*} [NormedAddCommGroup E]
    {n : ℕ} (a : Fin n → E) (x : E) :
    multipolarPotential a x ≤ 2 * ((n : ℝ) - 1) * ∑ i : Fin n, (‖x - a i‖ ^ 2)⁻¹ := by
  rw [multipolarPotential_def]
  have hterm : ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i,
      ‖a i - a j‖ ^ 2 / (‖x - a i‖ ^ 2 * ‖x - a j‖ ^ 2) ≤
        2 * ((‖x - a j‖ ^ 2)⁻¹ + (‖x - a i‖ ^ 2)⁻¹) := by
    intro i j _
    by_cases hxi : ‖x - a i‖ = 0
    · rw [hxi, zero_pow two_ne_zero, zero_mul, div_zero]; positivity
    · by_cases hxj : ‖x - a j‖ = 0
      · rw [hxj, zero_pow two_ne_zero, mul_zero, div_zero]; positivity
      · have hpi : 0 < ‖x - a i‖ ^ 2 := sq_pos_of_ne_zero hxi
        have hpj : 0 < ‖x - a j‖ ^ 2 := sq_pos_of_ne_zero hxj
        have htri : ‖a i - a j‖ ≤ ‖x - a i‖ + ‖x - a j‖ := by
          calc ‖a i - a j‖ = ‖(a i - x) + (x - a j)‖ := by congr 1; abel
            _ ≤ ‖a i - x‖ + ‖x - a j‖ := norm_add_le _ _
            _ = ‖x - a i‖ + ‖x - a j‖ := by rw [norm_sub_rev]
        have hsq : ‖a i - a j‖ ^ 2 ≤ 2 * ‖x - a i‖ ^ 2 + 2 * ‖x - a j‖ ^ 2 := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
          nlinarith [sq_nonneg (‖x - a i‖ - ‖x - a j‖)]
        calc ‖a i - a j‖ ^ 2 / (‖x - a i‖ ^ 2 * ‖x - a j‖ ^ 2)
            ≤ (2 * ‖x - a i‖ ^ 2 + 2 * ‖x - a j‖ ^ 2) / (‖x - a i‖ ^ 2 * ‖x - a j‖ ^ 2) :=
              div_le_div_of_nonneg_right hsq (by positivity)
          _ = 2 * ((‖x - a j‖ ^ 2)⁻¹ + (‖x - a i‖ ^ 2)⁻¹) := by field_simp [hpi.ne', hpj.ne']
  calc (2 : ℝ)⁻¹ * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          ‖a i - a j‖ ^ 2 / (‖x - a i‖ ^ 2 * ‖x - a j‖ ^ 2)
      ≤ (2 : ℝ)⁻¹ * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          2 * ((‖x - a j‖ ^ 2)⁻¹ + (‖x - a i‖ ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum (hterm i)) (by positivity)
    _ = (2 : ℝ)⁻¹ * (2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          ((‖x - a j‖ ^ 2)⁻¹ + (‖x - a i‖ ^ 2)⁻¹)) := by simp_rw [← Finset.mul_sum]
    _ = 2 * ((n : ℝ) - 1) * ∑ i : Fin n, (‖x - a i‖ ^ 2)⁻¹ := by
        rw [sum_offDiag_add_eq (fun i ↦ (‖x - a i‖ ^ 2)⁻¹)]; ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Off-diagonal polarization identity away from `Set.range a`. -/
theorem sum_offDiag_inner_div_norm_sq_eq {n : ℕ} (a : Fin n → E) {x : E}
    (hx : x ∉ Set.range a) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      ⟪x - a i, x - a j⟫_ℝ / (‖x - a i‖ ^ 2 * ‖x - a j‖ ^ 2)) =
      ((n : ℝ) - 1) * (∑ i : Fin n, (‖x - a i‖ ^ 2)⁻¹) - multipolarPotential a x := by
  have hne : ∀ i : Fin n, ‖x - a i‖ ≠ 0 := fun i ↦
    (norm_sub_pos_iff.2 fun h ↦ hx ⟨i, h.symm⟩).ne'
  have hpol : ∀ i j : Fin n,
      ⟪x - a i, x - a j⟫_ℝ / (‖x - a i‖ ^ 2 * ‖x - a j‖ ^ 2) =
        (2 : ℝ)⁻¹ * ((‖x - a j‖ ^ 2)⁻¹ + (‖x - a i‖ ^ 2)⁻¹) -
          (2 : ℝ)⁻¹ * (‖a i - a j‖ ^ 2 / (‖x - a i‖ ^ 2 * ‖x - a j‖ ^ 2)) := by
    intro i j
    have hsub : (x - a i) - (x - a j) = a j - a i := by abel
    have hsq := norm_sub_sq_real (x - a i) (x - a j)
    rw [hsub, norm_sub_rev (a j) (a i)] at hsq
    have h2 : ⟪x - a i, x - a j⟫_ℝ =
        (2 : ℝ)⁻¹ * (‖x - a i‖ ^ 2 + ‖x - a j‖ ^ 2 - ‖a i - a j‖ ^ 2) := by linarith
    rw [h2]; have hi := hne i; have hj := hne j; field_simp [hi, hj]
  simp_rw [hpol, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_offDiag_add_eq (fun i ↦ (‖x - a i‖ ^ 2)⁻¹), ← multipolarPotential_def]; ring

/-- Logarithmic-gradient norm-squared identity away from `Set.range a`. -/
theorem norm_multipolarLogGrad_sq_eq {n : ℕ} (a : Fin n → E) (β : ℝ) {x : E}
    (hx : x ∉ Set.range a) :
    ‖multipolarLogGrad a β x‖ ^ 2 =
      (n : ℝ) * β ^ 2 * (∑ i : Fin n, (‖x - a i‖ ^ 2)⁻¹) -
        β ^ 2 * multipolarPotential a x := by
  have hne : ∀ i : Fin n, ‖x - a i‖ ≠ 0 := fun i ↦
    (norm_sub_pos_iff.2 fun h ↦ hx ⟨i, h.symm⟩).ne'
  rw [multipolarLogGrad_def, norm_neg, ← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum]
  have hsplit : ∀ i : Fin n,
      (∑ j : Fin n, ⟪(β / ‖x - a i‖ ^ 2) • (x - a i), (β / ‖x - a j‖ ^ 2) • (x - a j)⟫_ℝ) =
        β ^ 2 * (‖x - a i‖ ^ 2)⁻¹ + β ^ 2 * ∑ j ∈ Finset.univ.erase i,
          ⟪x - a i, x - a j⟫_ℝ / (‖x - a i‖ ^ 2 * ‖x - a j‖ ^ 2) := by
    intro i; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hdiag : ⟪(β / ‖x - a i‖ ^ 2) • (x - a i), (β / ‖x - a i‖ ^ 2) • (x - a i)⟫_ℝ =
        β ^ 2 * (‖x - a i‖ ^ 2)⁻¹ := by
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hi := hne i; field_simp [hi]
    have hoff : (∑ j ∈ Finset.univ.erase i,
        ⟪(β / ‖x - a i‖ ^ 2) • (x - a i), (β / ‖x - a j‖ ^ 2) • (x - a j)⟫_ℝ) =
        β ^ 2 * ∑ j ∈ Finset.univ.erase i,
          ⟪x - a i, x - a j⟫_ℝ / (‖x - a i‖ ^ 2 * ‖x - a j‖ ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right]; ring
    rw [hdiag, hoff]
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_offDiag_inner_div_norm_sq_eq a hx]; ring

private lemma hasFDerivAt_norm_sub_rpow {a₀ : E} (β : ℝ) {x : E} (hx : x ≠ a₀) :
    HasFDerivAt (fun y : E ↦ ‖y - a₀‖ ^ (-β))
      ((‖x - a₀‖ ^ (-β) * -(β / ‖x - a₀‖ ^ 2)) • innerSL ℝ (x - a₀)) x := by
  have hpos : 0 < ‖x - a₀‖ := norm_sub_pos_iff.2 hx
  have hq : 0 < ‖x - a₀‖ ^ 2 := sq_pos_of_pos hpos
  have hw1 : HasFDerivAt (fun y : E ↦ ‖y - a₀‖ ^ 2) (2 • innerSL ℝ (x - a₀)) x :=
    ((hasFDerivAt_id x).sub_const a₀).norm_sq
  have heq : (fun y : E ↦ ‖y - a₀‖ ^ (-β)) = fun y ↦ (‖y - a₀‖ ^ 2) ^ (-β / 2) := by
    ext y; rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
  rw [heq]; refine (hw1.rpow_const (p := -β / 2) (Or.inl hq.ne')).congr_fderiv ?_
  ext v; simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  have hpow : (‖x - a₀‖ ^ 2) ^ (-β / 2 - 1) = ‖x - a₀‖ ^ (-β) / ‖x - a₀‖ ^ 2 := by
    rw [Real.rpow_sub hq, Real.rpow_one, ← Real.rpow_natCast ‖x - a₀‖ 2,
      ← Real.rpow_mul (norm_nonneg _), show (2 : ℕ) * (-β / 2) = -β by push_cast; ring,
      Real.rpow_natCast]
  rw [hpow]; ring

/-- Away from `Set.range a`, `multipolarProfile a β` is Fréchet differentiable with derivative
represented by `multipolarProfile a β x • multipolarLogGrad a β x`. -/
theorem hasFDerivAt_multipolarProfile {n : ℕ} (a : Fin n → E) (β : ℝ) {x : E}
    (hx : x ∉ Set.range a) :
    HasFDerivAt (multipolarProfile a β)
      (innerSL ℝ (multipolarProfile a β x • multipolarLogGrad a β x)) x := by
  have hxi : ∀ i : Fin n, x ≠ a i := fun i h ↦ hx ⟨i, h.symm⟩
  have hf := HasFDerivAt.finsetProd (u := Finset.univ) (g := fun i (y : E) ↦ ‖y - a i‖ ^ (-β))
    (g' := fun i ↦ (‖x - a i‖ ^ (-β) * -(β / ‖x - a i‖ ^ 2)) • innerSL ℝ (x - a i))
    fun i _ ↦ hasFDerivAt_norm_sub_rpow β (hxi i)
  refine (hf.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · simp [multipolarProfile_def]
  · ext v
    simp only [sum_apply, smul_apply, innerSL_apply_apply,
      multipolarLogGrad_def, smul_neg, inner_neg_left, inner_smul_left, sum_inner,
      RCLike.conj_to_real, smul_eq_mul]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hprod : (∏ j ∈ Finset.univ.erase i, ‖x - a j‖ ^ (-β)) * ‖x - a i‖ ^ (-β) =
        multipolarProfile a β x := by
      rw [multipolarProfile_def, mul_comm,
        Finset.mul_prod_erase Finset.univ (fun j ↦ ‖x - a j‖ ^ (-β)) (Finset.mem_univ i)]
    calc (∏ j ∈ Finset.univ.erase i, ‖x - a j‖ ^ (-β)) *
            (‖x - a i‖ ^ (-β) * -(β / ‖x - a i‖ ^ 2) * ⟪x - a i, v⟫_ℝ)
        = ((∏ j ∈ Finset.univ.erase i, ‖x - a j‖ ^ (-β)) * ‖x - a i‖ ^ (-β)) *
            (-(β / ‖x - a i‖ ^ 2) * ⟪x - a i, v⟫_ℝ) := by ring
      _ = -(multipolarProfile a β x * (β / ‖x - a i‖ ^ 2 * ⟪x - a i, v⟫_ℝ)) := by
          rw [hprod]; ring

/-- On `(Set.range a)ᶜ`, `multipolarProfile a β` is smooth (`ContDiffOn ℝ ⊤`). -/
theorem contDiffOn_multipolarProfile {n : ℕ} (a : Fin n → E) (β : ℝ) :
    ContDiffOn ℝ ⊤ (multipolarProfile a β) (Set.range a)ᶜ := by
  have hfun : multipolarProfile a β = fun x ↦ ∏ i : Fin n, (‖x - a i‖ ^ 2) ^ (-β / 2) := by
    ext x; rw [multipolarProfile_def]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
  rw [hfun]; refine contDiffOn_prod fun i _ ↦ ?_
  refine ((contDiffOn_id.sub contDiffOn_const).norm_sq ℝ).rpow_const_of_ne fun x hx ↦ ?_
  exact pow_ne_zero 2 (norm_sub_pos_iff.2 fun h ↦ hx ⟨i, h.symm⟩).ne'

/-- Away from `Set.range a`, `∇ (multipolarProfile a β) x = f(x) • G(x)`. -/
theorem gradient_multipolarProfile_eq [CompleteSpace E] {n : ℕ} (a : Fin n → E) (β : ℝ) {x : E}
    (hx : x ∉ Set.range a) :
    ∇ (multipolarProfile a β) x = multipolarProfile a β x • multipolarLogGrad a β x :=
  (hasGradientAt_iff_hasFDerivAt.2 (hasFDerivAt_multipolarProfile a β hx)).gradient

/-- Away from `Set.range a`, `f(x)⁻¹ • ∇ f(x) = multipolarLogGrad a β x`. -/
theorem gradient_multipolarProfile_div_eq [CompleteSpace E] {n : ℕ} (a : Fin n → E) (β : ℝ)
    {x : E} (hx : x ∉ Set.range a) :
    (multipolarProfile a β x)⁻¹ • ∇ (multipolarProfile a β) x = multipolarLogGrad a β x := by
  rw [gradient_multipolarProfile_eq a β hx, inv_smul_smul₀ (multipolarProfile_pos a β hx).ne']

private lemma multipolarLogGrad_eq_neg_sum_radialField {n : ℕ} (a : Fin n → E) (β : ℝ) :
    multipolarLogGrad a β = fun y : E ↦ -∑ i : Fin n, β • radialField (a i) 2 y := by
  ext y; rw [multipolarLogGrad_def]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [radialField_apply, smul_smul]
  by_cases hy : y = a i
  · subst hy; simp [Real.zero_rpow (by norm_num : (-2 : ℝ) ≠ 0)]
  · have hpos : 0 < ‖y - a i‖ := norm_sub_pos_iff.2 hy
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast,
      div_eq_mul_inv]

section MultipolarLaplacian

variable [FiniteDimensional ℝ E]

/-- Away from `Set.range a`, divergence of `multipolarLogGrad a β` equals
`-β * (finrank ℝ E - 2) * ∑ i, ‖x - a i‖⁻²`. -/
theorem trace_fderiv_multipolarLogGrad_eq {n : ℕ} (a : Fin n → E) (β : ℝ) {x : E}
    (hx : x ∉ Set.range a) :
    LinearMap.trace ℝ E (fderiv ℝ (multipolarLogGrad a β) x : E →ₗ[ℝ] E) =
      -β * ((Module.finrank ℝ E : ℝ) - 2) * ∑ i : Fin n, (‖x - a i‖ ^ 2)⁻¹ := by
  have hxi : ∀ i : Fin n, x ≠ a i := fun i h ↦ hx ⟨i, h.symm⟩
  have hdiff : ∀ i : Fin n, DifferentiableAt ℝ (radialField (a i) 2) x :=
    fun i ↦ (contDiffAt_radialField 2 (hxi i)).differentiableAt (by simp)
  rw [multipolarLogGrad_eq_neg_sum_radialField, fderiv_fun_neg,
    fderiv_fun_sum (A := fun i y ↦ β • radialField (a i) 2 y) fun i _ ↦ (hdiff i).const_smul β,
    ContinuousLinearMap.toLinearMap_neg, map_neg, ContinuousLinearMap.toLinearMap_sum, map_sum]
  have hterm : ∀ i : Fin n,
      LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ β • radialField (a i) 2 y) x : E →ₗ[ℝ] E) =
        β * (((Module.finrank ℝ E : ℝ) - 2) * (‖x - a i‖ ^ 2)⁻¹) := by
    intro i; rw [fderiv_fun_const_smul (hdiff i)]
    have htr : LinearMap.trace ℝ E
        ((β • fderiv ℝ (radialField (a i) 2) x : E →L[ℝ] E) : E →ₗ[ℝ] E) =
        β * LinearMap.trace ℝ E (fderiv ℝ (radialField (a i) 2) x : E →ₗ[ℝ] E) := by
      change LinearMap.trace ℝ E (β • (fderiv ℝ (radialField (a i) 2) x : E →ₗ[ℝ] E)) = _
      rw [map_smul, smul_eq_mul]
    rw [htr, trace_fderiv_radialField (a i) 2 (hxi i)]
    have hpos : 0 < ‖x - a i‖ := norm_sub_pos_iff.2 (hxi i)
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast]
  simp_rw [hterm, ← Finset.mul_sum]; ring

/-- Pointwise Laplacian identity `\Delta f / f = (n β² - β(N - 2)) ∑ ‖x - a_i‖⁻² - β² V(x)`
away from `Set.range a`. -/
theorem trace_fderiv_gradient_multipolarProfile_div_eq {n : ℕ} (a : Fin n → E) (β : ℝ) {x : E}
    (hx : x ∉ Set.range a) :
    LinearMap.trace ℝ E (fderiv ℝ (∇ (multipolarProfile a β)) x : E →ₗ[ℝ] E) /
        multipolarProfile a β x =
      ((n : ℝ) * β ^ 2 - β * ((Module.finrank ℝ E : ℝ) - 2)) *
          (∑ i : Fin n, (‖x - a i‖ ^ 2)⁻¹) - β ^ 2 * multipolarPotential a x := by
  have hopen : IsOpen (Set.range a)ᶜ := (Set.finite_range a).isClosed.isOpen_compl
  have hev : ∇ (multipolarProfile a β) =ᶠ[𝓝 x]
      fun y ↦ multipolarProfile a β y • multipolarLogGrad a β y :=
    Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy ↦ gradient_multipolarProfile_eq a β hy
  have hf_diff : DifferentiableAt ℝ (multipolarProfile a β) x :=
    (hasFDerivAt_multipolarProfile a β hx).differentiableAt
  have hG_diff : DifferentiableAt ℝ (multipolarLogGrad a β) x := by
    rw [multipolarLogGrad_eq_neg_sum_radialField]
    exact (DifferentiableAt.fun_sum fun i _ ↦ ((contDiffAt_radialField 2
      fun h ↦ hx ⟨i, h.symm⟩).differentiableAt (by simp)).const_smul β).neg
  rw [hev.fderiv_eq, trace_fderiv_smul hf_diff hG_diff,
    (hasFDerivAt_multipolarProfile a β hx).fderiv, innerSL_apply_apply, inner_smul_left,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, trace_fderiv_multipolarLogGrad_eq a β hx,
    norm_multipolarLogGrad_sq_eq a β hx]
  have hf_ne : multipolarProfile a β x ≠ 0 := (multipolarProfile_pos a β hx).ne'
  field_simp [hf_ne]; ring

/-- Critical-exponent Laplacian identity `-(Δf / f) = ((N - 2)² / n²) V` at `β = (N - 2) / n`. -/
theorem neg_trace_fderiv_gradient_multipolarProfile_div_eq {n : ℕ} (hn : 1 ≤ n) (a : Fin n → E)
    {x : E} (hx : x ∉ Set.range a) :
    -(LinearMap.trace ℝ E
        (fderiv ℝ (∇ (multipolarProfile a (((Module.finrank ℝ E : ℝ) - 2) / n))) x : E →ₗ[ℝ] E) /
        multipolarProfile a (((Module.finrank ℝ E : ℝ) - 2) / n) x) =
      ((Module.finrank ℝ E : ℝ) - 2) ^ 2 / (n : ℝ) ^ 2 * multipolarPotential a x := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [trace_fderiv_gradient_multipolarProfile_div_eq a _ hx]; field_simp [hn0]; ring

end MultipolarLaplacian

end MultipolarAlgebraic

/-! ### Weighted multipolar drift, optimal parameters, and Canale hypotheses -/

section WeightedDriftAndHypotheses

private lemma gradient_sqrt_eq_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {w : E → ℝ} {U : Opens E}
    (hw_diff : ContDiffOn ℝ 1 w U) (hw_pos : ∀ x ∈ U, 0 < w x) {x : E} (hx : x ∈ U) :
    ∇ (fun y ↦ √(w y)) x = (2 * √(w x))⁻¹ • ∇ w x := by
  have hw_nhds : ContDiffAt ℝ 1 w x := hw_diff.contDiffAt (U.isOpen.mem_nhds hx)
  have hw_fderiv := hasGradientAt_iff_hasFDerivAt.mp
    (hw_nhds.differentiableAt one_ne_zero).hasGradientAt
  have hcomp : HasFDerivAt (fun y ↦ √(w y))
      (InnerProductSpace.toDual ℝ E ((2 * √(w x))⁻¹ • ∇ w x)) x := by
    rw [map_smul, ← one_div]
    exact (Real.hasDerivAt_sqrt (hw_pos x hx).ne').comp_hasFDerivAt x hw_fderiv
  exact (hasGradientAt_iff_hasFDerivAt.mpr hcomp).gradient

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- Weighted multipolar drift function
`W(x) = -∑ i, (β / ‖x - a i‖ ^ 2) * (2 * ⟪x - a i, ∇_E(√μ)(x)⟫ / √(μ x) - K_μ)`. -/
def weightedMultipolarDrift {n : ℕ} (μ : E → ℝ) (a : Fin n → E) (β K_μ : ℝ) (x : E) : ℝ :=
  -∑ i : Fin n, (β / ‖x - a i‖ ^ 2) *
    (2 * ⟪x - a i, locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x⟫_ℝ / √(μ x) - K_μ)

/-- Unfolding formula for `weightedMultipolarDrift`. -/
theorem weightedMultipolarDrift_def {n : ℕ} (μ : E → ℝ) (a : Fin n → E) (β K_μ : ℝ) (x : E) :
    weightedMultipolarDrift μ a β K_μ x =
      -∑ i : Fin n, (β / ‖x - a i‖ ^ 2) *
        (2 * ⟪x - a i, locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x⟫_ℝ / √(μ x) - K_μ) := rfl

@[simp, grind =] theorem weightedMultipolarDrift_zero_poles (μ : E → ℝ) (a : Fin 0 → E)
    (β K_μ : ℝ) (x : E) : weightedMultipolarDrift μ a β K_μ x = 0 := by
  simp [weightedMultipolarDrift_def]

@[simp, grind =] theorem weightedMultipolarDrift_zero_beta {n : ℕ} (μ : E → ℝ) (a : Fin n → E)
    (K_μ : ℝ) (x : E) : weightedMultipolarDrift μ a 0 K_μ x = 0 := by
  simp [weightedMultipolarDrift_def]

/-- Homogeneity of `weightedMultipolarDrift` in `β`. -/
theorem weightedMultipolarDrift_mul_beta {n : ℕ} (μ : E → ℝ) (a : Fin n → E) (c β K_μ : ℝ)
    (x : E) :
    weightedMultipolarDrift μ a (c * β) K_μ x = c * weightedMultipolarDrift μ a β K_μ x := by
  rw [weightedMultipolarDrift_def, weightedMultipolarDrift_def, mul_neg, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

/-- Constant-weight evaluation of `weightedMultipolarDrift`. -/
theorem weightedMultipolarDrift_const_ae {n : ℕ} (c : ℝ) (a : Fin n → E) (β K_μ : ℝ) :
    weightedMultipolarDrift (fun _ : E ↦ c) a β K_μ =ᵐ[volume]
      fun x ↦ ∑ i : Fin n, β * K_μ / ‖x - a i‖ ^ 2 := by
  have hgrad : locWeakGrad (⊤ : Opens E) (fun _ : E ↦ √c) =ᵐ[volume] 0 := by
    simpa only [EventuallyEq, Opens.coe_top, Measure.restrict_univ] using
      locWeakGrad_const_ae (⊤ : Opens E) √c
  filter_upwards [hgrad] with x hx
  rw [weightedMultipolarDrift_def, hx, Pi.zero_apply]
  simp only [inner_zero_right, mul_zero, zero_div, zero_sub, mul_neg, Finset.sum_neg_distrib,
    neg_neg]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

/-- Constant-weight specialization with `K_μ = 0`. -/
theorem weightedMultipolarDrift_const_zero_ae {n : ℕ} (c : ℝ) (a : Fin n → E) (β : ℝ) :
    weightedMultipolarDrift (fun _ : E ↦ c) a β 0 =ᵐ[volume] 0 := by
  filter_upwards [weightedMultipolarDrift_const_ae c a β 0] with x hx; simpa using hx

/-- Classical `C¹` consistency of `weightedMultipolarDrift` on an open set `U`. -/
theorem weightedMultipolarDrift_ae_eq_of_contDiffOn {p : ℝ≥0∞} {n : ℕ} {μ : E → ℝ} {U : Opens E}
    (hμ_sqrt : MemW1pLoc p (⊤ : Opens E) (fun x ↦ √(μ x))) (hμ_diff : ContDiffOn ℝ 1 μ U)
    (hμ_pos : ∀ x ∈ U, 0 < μ x) (a : Fin n → E) (β K_μ : ℝ) :
    weightedMultipolarDrift μ a β K_μ =ᵐ[volume.restrict U]
      fun x ↦ -∑ i : Fin n, (β / ‖x - a i‖ ^ 2) * (⟪x - a i, ∇ μ x⟫_ℝ / μ x - K_μ) := by
  have hsqrt_diff : ContDiffOn ℝ 1 (fun y ↦ √(μ y)) U :=
    hμ_diff.sqrt fun x hx ↦ (hμ_pos x hx).ne'
  have hloc_mono : locWeakGrad U (fun y ↦ √(μ y)) =ᵐ[volume.restrict U]
      locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) :=
    locWeakGrad_mono_ae hμ_sqrt (le_top : U ≤ ⊤)
  have hloc_c1 : locWeakGrad U (fun y ↦ √(μ y)) =ᵐ[volume.restrict U] ∇ (fun y ↦ √(μ y)) :=
    locWeakGrad_ae_eq_gradient_of_contDiffOn hsqrt_diff
  filter_upwards [hloc_mono.symm.trans hloc_c1, ae_restrict_mem U.isOpen.measurableSet]
    with x hgrad hxU
  rw [weightedMultipolarDrift_def, hgrad, gradient_sqrt_eq_of_contDiffOn hμ_diff hμ_pos hxU]
  have hwx_pos : 0 < μ x := hμ_pos x hxU
  have hσ_ne : √(μ x) ≠ 0 := (Real.sqrt_pos.mpr hwx_pos).ne'
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1; rw [real_inner_smul_right]
  have hratio : 2 * ((2 * √(μ x))⁻¹ * ⟪x - a i, ∇ μ x⟫_ℝ) / √(μ x) =
      ⟪x - a i, ∇ μ x⟫_ℝ / μ x := by
    calc 2 * ((2 * √(μ x))⁻¹ * ⟪x - a i, ∇ μ x⟫_ℝ) / √(μ x)
        = ⟪x - a i, ∇ μ x⟫_ℝ / (√(μ x) ^ 2) := by field_simp [hσ_ne]
      _ = ⟪x - a i, ∇ μ x⟫_ℝ / μ x := by rw [Real.sq_sqrt hwx_pos.le]
  rw [hratio]

/-- Global `C¹` consistency of `weightedMultipolarDrift`. -/
theorem weightedMultipolarDrift_ae_eq_of_contDiff {n : ℕ} {μ : E → ℝ} (hμ_diff : ContDiff ℝ 1 μ)
    (hμ_pos : ∀ x, 0 < μ x) (a : Fin n → E) (β K_μ : ℝ) :
    weightedMultipolarDrift μ a β K_μ =ᵐ[volume]
      fun x ↦ -∑ i : Fin n, (β / ‖x - a i‖ ^ 2) * (⟪x - a i, ∇ μ x⟫_ℝ / μ x - K_μ) := by
  have hsqrt_diff : ContDiffOn ℝ 1 (fun y ↦ √(μ y)) (⊤ : Opens E) :=
    (hμ_diff.contDiffOn (s := ((⊤ : Opens E) : Set E))).sqrt fun x _ ↦ (hμ_pos x).ne'
  simpa only [EventuallyEq, Opens.coe_top, Measure.restrict_univ] using
    weightedMultipolarDrift_ae_eq_of_contDiffOn (p := (2 : ℝ≥0∞)) (U := (⊤ : Opens E))
      (memW1pLoc_of_contDiffOn hsqrt_diff) (hμ_diff.contDiffOn (s := ((⊤ : Opens E) : Set E)))
      (fun x _ ↦ hμ_pos x) a β K_μ

/-- Optimal multipolar exponent `β = (N + K_μ - 2) / n`. -/
def canaleBeta (N n : ℕ) (K_μ : ℝ) : ℝ := ((N : ℝ) + K_μ - 2) / (n : ℝ)

/-- Optimal multipolar weighted Hardy constant `c_{N,μ} = (N + K_μ - 2)² / n²`. -/
def canaleConstant (N n : ℕ) (K_μ : ℝ) : ℝ := ((N : ℝ) + K_μ - 2) ^ 2 / (n : ℝ) ^ 2

/-- Suboptimal pole-splitting exponent `β_opt = (N + K_μ - 2) / (2n)`. -/
def canaleBetaOpt (N n : ℕ) (K_μ : ℝ) : ℝ := ((N : ℝ) + K_μ - 2) / (2 * (n : ℝ))

/-- Improved inverse-square constant `c_{N,n,μ} = (N + K_μ - 2)² / (4n)`. -/
def canaleConstantOpt (N n : ℕ) (K_μ : ℝ) : ℝ := ((N : ℝ) + K_μ - 2) ^ 2 / (4 * (n : ℝ))

theorem canaleBeta_def (N n : ℕ) (K_μ : ℝ) :
    canaleBeta N n K_μ = ((N : ℝ) + K_μ - 2) / (n : ℝ) := rfl

theorem canaleConstant_def (N n : ℕ) (K_μ : ℝ) :
    canaleConstant N n K_μ = ((N : ℝ) + K_μ - 2) ^ 2 / (n : ℝ) ^ 2 := rfl

theorem canaleBetaOpt_def (N n : ℕ) (K_μ : ℝ) :
    canaleBetaOpt N n K_μ = ((N : ℝ) + K_μ - 2) / (2 * (n : ℝ)) := rfl

theorem canaleConstantOpt_def (N n : ℕ) (K_μ : ℝ) :
    canaleConstantOpt N n K_μ = ((N : ℝ) + K_μ - 2) ^ 2 / (4 * (n : ℝ)) := rfl

theorem canaleBeta_sq (N n : ℕ) (K_μ : ℝ) :
    canaleBeta N n K_μ ^ 2 = canaleConstant N n K_μ := by
  rw [canaleBeta_def, canaleConstant_def, div_pow]

/-- Admissibility hypothesis `H_1)` on the weight `μ`: `μ` is a.e. measurable and positive,
`√μ ∈ W^{1,2}_loc(E)`, and `μ⁻¹ ∈ L¹_loc(E)`. -/
def HypothesisH1 (μ : E → ℝ) : Prop :=
  AEMeasurable μ volume ∧ (∀ᵐ x ∂volume, 0 < μ x) ∧
    MemW1pLoc 2 (⊤ : Opens E) (fun x ↦ √(μ x)) ∧
    LocallyIntegrable (fun x ↦ (μ x)⁻¹) volume

theorem hypothesisH1_iff (μ : E → ℝ) :
    HypothesisH1 μ ↔ AEMeasurable μ volume ∧ (∀ᵐ x ∂volume, 0 < μ x) ∧
      MemW1pLoc 2 (⊤ : Opens E) (fun x ↦ √(μ x)) ∧
      LocallyIntegrable (fun x ↦ (μ x)⁻¹) volume := Iff.rfl

/-- Drift upper-bound hypothesis `H_2)`: `K_μ > 2 - N` and `W ≤ C_μ` a.e. on `E`. -/
def HypothesisH2 {n : ℕ} (μ : E → ℝ) (a : Fin n → E) (β K_μ C_μ : ℝ) : Prop :=
  2 - (Module.finrank ℝ E : ℝ) < K_μ ∧
    ∀ᵐ x ∂volume, weightedMultipolarDrift μ a β K_μ x ≤ C_μ

theorem hypothesisH2_iff {n : ℕ} (μ : E → ℝ) (a : Fin n → E) (β K_μ C_μ : ℝ) :
    HypothesisH2 μ a β K_μ C_μ ↔ 2 - (Module.finrank ℝ E : ℝ) < K_μ ∧
      ∀ᵐ x ∂volume, weightedMultipolarDrift μ a β K_μ x ≤ C_μ := Iff.rfl

/-- Vanishing ball-average hypothesis `H_3)` at every pole `a i`. -/
def HypothesisH3 {n : ℕ} (μ : E → ℝ) (a : Fin n → E) : Prop :=
  ∀ i : Fin n, Tendsto (fun δ : ℝ ↦ δ⁻¹ ^ 2 * ∫ x in ball (a i) δ, μ x ∂volume) (𝓝[>] 0) (𝓝 0)

theorem hypothesisH3_iff {n : ℕ} (μ : E → ℝ) (a : Fin n → E) :
    HypothesisH3 μ a ↔ ∀ i : Fin n,
      Tendsto (fun δ : ℝ ↦ δ⁻¹ ^ 2 * ∫ x in ball (a i) δ, μ x ∂volume) (𝓝[>] 0) (𝓝 0) := Iff.rfl

/-- Optimality hypothesis `H_4)` on `μ`, poles `a`, and parameter `K_μ`: `2 ≤ n`, local
integrability `μ / ‖x - a_i‖^{2(N + K_μ - 2)/n + 2} ∈ L¹_loc(E)`, and polynomial upper bound
`μ(x) ≤ C / ‖x‖^γ` outside `max_i ‖a_i‖` for some `γ > -(N + 2 K_μ - 2)`. -/
def HypothesisH4 {n : ℕ} (μ : E → ℝ) (a : Fin n → E) (K_μ : ℝ) : Prop :=
  2 ≤ n ∧
    (∀ i : Fin n, LocallyIntegrable (fun x ↦ μ x /
      ‖x - a i‖ ^ (2 / (n : ℝ) * ((Module.finrank ℝ E : ℝ) + K_μ - 2) + 2)) volume) ∧
    ∃ C γ : ℝ, -((Module.finrank ℝ E : ℝ) + 2 * K_μ - 2) < γ ∧
      ∀ x : E, (∀ i : Fin n, ‖a i‖ < ‖x‖) → μ x ≤ C / ‖x‖ ^ γ

theorem hypothesisH4_iff {n : ℕ} (μ : E → ℝ) (a : Fin n → E) (K_μ : ℝ) :
    HypothesisH4 μ a K_μ ↔ 2 ≤ n ∧
      (∀ i : Fin n, LocallyIntegrable (fun x ↦ μ x /
        ‖x - a i‖ ^ (2 / (n : ℝ) * ((Module.finrank ℝ E : ℝ) + K_μ - 2) + 2)) volume) ∧
      ∃ C γ : ℝ, -((Module.finrank ℝ E : ℝ) + 2 * K_μ - 2) < γ ∧
        ∀ x : E, (∀ i : Fin n, ‖a i‖ < ‖x‖) → μ x ≤ C / ‖x‖ ^ γ := Iff.rfl

end WeightedDriftAndHypotheses

end Papers.arxiv_2212_00835

end
