module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucia Falconi, Augusto Ferrante, Mattia
   Zorzi, "Mean-square consistency of the $f$-truncated $\text{M}^2$-periodogram",
   arXiv:2208.11980, https://arxiv.org/abs/2208.11980. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11980.SampleEstimators

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration

/-!
# Real-Valued Multidimensional Linear Random Fields and Second-Order Stationarity

Formalizes real-valued multidimensional linear random fields, $L^4(P)$ and $L^2(P)$ moment
regularity, zero mean, and second-order stationarity from Section 3 (`\label{sec:multidim}`,
lines 453--510) of Lucia Falconi, Augusto Ferrante, and Mattia Zorzi, *Mean-square consistency
of the $f$-truncated $\mathrm{M}^2$-periodogram* (`arXiv:2208.11980`).

## Main declarations

- `Papers.«arxiv-2208.11980».realLinearField`,
  `Papers.«arxiv-2208.11980».realLinearField_def`,
  `Papers.«arxiv-2208.11980».realLinearField_apply`: multidimensional real linear random field
  `y(t) = ∑_{σ ∈ ℤ^d} M(σ) e(t - σ)` (`\eqref{eq:model}`).
- `Papers.«arxiv-2208.11980».realLinearField_memLp_four`,
  `Papers.«arxiv-2208.11980».realLinearField_memLp_two`,
  `Papers.«arxiv-2208.11980».integral_realLinearField_eq_zero`,
  `Papers.«arxiv-2208.11980».realProcessCov_realLinearField`: $L^4(P)$/$L^2(P)$ regularity,
  zero mean, and second-order stationarity (`\eqref{eq:cov}`).

## Source correspondence

- `consistency.tex` (`arXiv:2208.11980`, lines 453--510):
  - `\eqref{eq:model}` (lines 458--467): `realLinearField`, `realLinearField_def`,
    `realLinearField_apply`, `realLinearField_memLp_four`, `realLinearField_memLp_two`,
    `integral_realLinearField_eq_zero`.
  - `\eqref{eq:cov}` and second-order stationarity (lines 466--467, 510):
    `realProcessCov_realLinearField`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate ENNReal Matrix Matrix.Norms.Frobenius NNReal Topology

namespace Papers.arxiv_2208_11980

/-! ### 1. Real-Valued Linear Random Fields, Fourth-Moment Bounds, and Stationarity -/

section LinearFieldDef

/-- Real-valued `m`-dimensional linear random field
`y(t) = ∑_{σ ∈ ℤ^d} M(σ) e(t - σ)` (`\eqref{eq:model}`). -/
noncomputable def realLinearField {d m p : ℕ} {Ω : Type*}
    (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ)
    (e : (Fin d → ℤ) → Ω → Fin p → ℝ)
    (t : Fin d → ℤ) (ω : Ω) : Fin m → ℝ :=
  fun q ↦ ∑' σ : Fin d → ℤ, (M σ).mulVec (e (t - σ) ω) q

/-- Definitional unfolding of `realLinearField`. -/
theorem realLinearField_def {d m p : ℕ} {Ω : Type*}
    (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ)
    (e : (Fin d → ℤ) → Ω → Fin p → ℝ)
    (t : Fin d → ℤ) (ω : Ω) :
    realLinearField M e t ω = fun q ↦ ∑' σ : Fin d → ℤ, (M σ).mulVec (e (t - σ) ω) q := rfl

/-- Coordinatewise series representation of `realLinearField`. -/
@[simp, grind =]
theorem realLinearField_apply {d m p : ℕ} {Ω : Type*}
    (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ)
    (e : (Fin d → ℤ) → Ω → Fin p → ℝ)
    (t : Fin d → ℤ) (ω : Ω) (q : Fin m) :
    realLinearField M e t ω q = ∑' σ : Fin d → ℤ, (M σ).mulVec (e (t - σ) ω) q := rfl

end LinearFieldDef

section LinearFieldHelpers

private noncomputable def realLinearFieldSum {d m p : ℕ} {Ω : Type*}
    (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ)
    (e : (Fin d → ℤ) → Ω → Fin p → ℝ) (s : Finset (Fin d → ℤ))
    (t : Fin d → ℤ) (ω : Ω) (q : Fin m) : ℝ :=
  ∑ σ ∈ s, (M σ).mulVec (e (t - σ) ω) q

private lemma integral_single_three_zero {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ι → Ω → ℝ} (hZ_ind : iIndepFun Z P) (hZ4 : ∀ u, MemLp (Z u) 4 P)
    (hZ0 : ∀ u, ∫ ω, Z u ω ∂P = 0) {a b c d' : ι} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d') :
    ∫ ω, Z a ω * (Z b ω * Z c ω * Z d' ω) ∂P = 0 := by
  classical
  let S : Finset ι := {a}
  let T : Finset ι := {b, c, d'}
  have hm : ∀ u, AEMeasurable (Z u) P := fun u ↦ (hZ4 u).aestronglyMeasurable.aemeasurable
  have hind := (hZ_ind.indepFun_finset₀ S T (by simp [S, T, hab, hac, had]) hm).comp
    (measurable_pi_apply (⟨a, by simp [S]⟩ : S))
    (((measurable_pi_apply (⟨b, by simp [T]⟩ : T)).mul
      (measurable_pi_apply (⟨c, by simp [T]⟩ : T))).mul
      (measurable_pi_apply (⟨d', by simp [T]⟩ : T)))
  have hcomp := IndepFun.integral_fun_mul_eq_mul_integral hind (hZ4 a).aestronglyMeasurable
    (((hZ4 b).aestronglyMeasurable.mul (hZ4 c).aestronglyMeasurable).mul
      (hZ4 d').aestronglyMeasurable)
  change ∫ ω, Z a ω * (Z b ω * Z c ω * Z d' ω) ∂P =
    (∫ ω, Z a ω ∂P) * ∫ ω, Z b ω * Z c ω * Z d' ω ∂P at hcomp
  rw [hcomp, hZ0 a, zero_mul]

private lemma integral_pair_pair_eq {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ι → Ω → ℝ} (hZ_ind : iIndepFun Z P) (hZ4 : ∀ u, MemLp (Z u) 4 P)
    {a b : ι} (hab : a ≠ b) :
    ∫ ω, (Z a ω * Z a ω) * (Z b ω * Z b ω) ∂P =
      (∫ ω, Z a ω * Z a ω ∂P) * (∫ ω, Z b ω * Z b ω ∂P) := by
  have : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have hind := (hZ_ind.indepFun hab).comp (measurable_id.mul measurable_id)
    (measurable_id.mul measurable_id)
  have ha2 : MemLp (fun ω ↦ Z a ω * Z a ω) 2 P := (hZ4 a).fun_mul (hZ4 a)
  have hb2 : MemLp (fun ω ↦ Z b ω * Z b ω) 2 P := (hZ4 b).fun_mul (hZ4 b)
  simpa [Function.comp_def] using
    hind.integral_fun_mul_eq_mul_integral ha2.aestronglyMeasurable hb2.aestronglyMeasurable

private lemma finset_sum_ite_eq_const {ι : Type*} (F : Finset ι) (a : ι) (v : ℝ)
    {inst1 : ∀ x, Decidable (a = x)} [inst2 : Decidable (a ∈ F)] :
    (∑ x ∈ F, @ite _ (a = x) (inst1 x) v 0) = @ite _ (a ∈ F) inst2 v 0 := by
  by_cases ha : a ∈ F
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h, Finset.sum_eq_single a]
    · simp
    · intro x _ hxa; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hxa
    · intro hna; exact absurd ha hna
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha]
    exact Finset.sum_eq_zero fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hx) ha

private lemma integral_finset_sum_pow_four_le {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : ι → Ω → ℝ} {M4 : ℝ} (hM4 : 0 ≤ M4)
    (hZ_ind : iIndepFun Z P) (hZ4 : ∀ u, MemLp (Z u) 4 P)
    (hZ0 : ∀ u, ∫ ω, Z u ω ∂P = 0) (hZ2 : ∀ u, ∫ ω, (Z u ω) ^ 2 ∂P = 1)
    (hZ4_le : ∀ u, ∫ ω, (Z u ω) ^ 4 ∂P ≤ M4) (F : Finset ι) (c : ι → ℝ) :
    ∫ ω, (∑ u ∈ F, c u * Z u ω) ^ 4 ∂P ≤ (M4 + 3) * (∑ u ∈ F, (c u) ^ 2) ^ 2 := by
  classical
  have h2 : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have h1 : ENNReal.HolderTriple 2 2 1 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have hint4 (u₁ u₂ u₃ u₄ : ι) :
      Integrable (fun ω ↦ (c u₁ * c u₂ * c u₃ * c u₄) *
        (Z u₁ ω * Z u₂ ω * Z u₃ ω * Z u₄ ω)) P := by
    have hm12 : MemLp (fun ω ↦ Z u₁ ω * Z u₂ ω) 2 P := (hZ4 u₁).fun_mul (hZ4 u₂)
    have hm34 : MemLp (fun ω ↦ Z u₃ ω * Z u₄ ω) 2 P := (hZ4 u₃).fun_mul (hZ4 u₄)
    have hm1234 : MemLp (fun ω ↦ (Z u₁ ω * Z u₂ ω) * (Z u₃ ω * Z u₄ ω)) 1 P :=
      hm12.fun_mul hm34
    simpa only [mul_assoc] using
      (memLp_one_iff_integrable.mp hm1234).const_mul (c u₁ * c u₂ * c u₃ * c u₄)
  have hexp (ω : Ω) : (∑ u ∈ F, c u * Z u ω) ^ 4 =
      ∑ u₁ ∈ F, ∑ u₂ ∈ F, ∑ u₃ ∈ F, ∑ u₄ ∈ F,
        (c u₁ * c u₂ * c u₃ * c u₄) * (Z u₁ ω * Z u₂ ω * Z u₃ ω * Z u₄ ω) := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq, sq, Finset.sum_mul_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
    refine Finset.sum_congr rfl fun u₂ _ ↦ Finset.sum_congr rfl fun u₃ _ ↦ ?_
    exact Finset.sum_congr rfl fun u₄ _ ↦ by ring
  simp_rw [hexp]
  rw [integral_finsetSum F fun u₁ _ ↦ integrable_finsetSum F fun u₂ _ ↦
      integrable_finsetSum F fun u₃ _ ↦ integrable_finsetSum F fun u₄ _ ↦ hint4 u₁ u₂ u₃ u₄]
  simp_rw [integral_finsetSum F fun u₂ _ ↦ integrable_finsetSum F fun u₃ _ ↦
      integrable_finsetSum F fun u₄ _ ↦ hint4 _ u₂ u₃ u₄,
    integral_finsetSum F fun u₃ _ ↦ integrable_finsetSum F fun u₄ _ ↦ hint4 _ _ u₃ u₄,
    integral_finsetSum F fun u₄ _ ↦ hint4 _ _ _ u₄, integral_const_mul]
  let B (u₁ u₂ u₃ u₄ : ι) : ℝ :=
    (if u₁ = u₂ ∧ u₂ = u₃ ∧ u₃ = u₄ then M4 * (c u₁) ^ 4 else 0) +
    (if u₁ = u₂ ∧ u₃ = u₄ then (c u₁) ^ 2 * (c u₃) ^ 2 else 0) +
    (if u₁ = u₃ ∧ u₂ = u₄ then (c u₁) ^ 2 * (c u₂) ^ 2 else 0) +
    (if u₁ = u₄ ∧ u₂ = u₃ then (c u₁) ^ 2 * (c u₂) ^ 2 else 0)
  have hterm (u₁ u₂ u₃ u₄ : ι) :
      (c u₁ * c u₂ * c u₃ * c u₄) * ∫ ω, Z u₁ ω * Z u₂ ω * Z u₃ ω * Z u₄ ω ∂P ≤
        B u₁ u₂ u₃ u₄ := by
    have hB_nn : 0 ≤ B u₁ u₂ u₃ u₄ := by
      dsimp [B]; split_ifs <;> positivity
    by_cases h1234 : u₁ = u₂ ∧ u₂ = u₃ ∧ u₃ = u₄
    · rcases h1234 with ⟨rfl, rfl, rfl⟩
      have h4eq : (fun ω ↦ Z u₁ ω * Z u₁ ω * Z u₁ ω * Z u₁ ω) = fun ω ↦ (Z u₁ ω) ^ 4 := by
        ext ω; ring
      have hc4 : c u₁ * c u₁ * c u₁ * c u₁ = (c u₁) ^ 4 := by ring
      rw [h4eq, hc4]
      calc (c u₁) ^ 4 * ∫ ω, (Z u₁ ω) ^ 4 ∂P
          ≤ (c u₁) ^ 4 * M4 := mul_le_mul_of_nonneg_left (hZ4_le u₁) (by positivity)
        _ ≤ B u₁ u₁ u₁ u₁ := by
            simp only [B, and_self, ↓reduceIte]; nlinarith [sq_nonneg ((c u₁) ^ 2)]
    · by_cases h1 : u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₁ ≠ u₄
      · have hz := integral_single_three_zero hZ_ind hZ4 hZ0 h1.1 h1.2.1 h1.2.2
        rw [show (fun ω ↦ Z u₁ ω * Z u₂ ω * Z u₃ ω * Z u₄ ω) =
          fun ω ↦ Z u₁ ω * (Z u₂ ω * Z u₃ ω * Z u₄ ω) by ext; ring, hz, mul_zero]; exact hB_nn
      · by_cases h2' : u₂ ≠ u₁ ∧ u₂ ≠ u₃ ∧ u₂ ≠ u₄
        · have hz := integral_single_three_zero hZ_ind hZ4 hZ0 h2'.1 h2'.2.1 h2'.2.2
          rw [show (fun ω ↦ Z u₁ ω * Z u₂ ω * Z u₃ ω * Z u₄ ω) =
            fun ω ↦ Z u₂ ω * (Z u₁ ω * Z u₃ ω * Z u₄ ω) by ext; ring, hz, mul_zero]; exact hB_nn
        · by_cases h3' : u₃ ≠ u₁ ∧ u₃ ≠ u₂ ∧ u₃ ≠ u₄
          · have hz := integral_single_three_zero hZ_ind hZ4 hZ0 h3'.1 h3'.2.1 h3'.2.2
            rw [show (fun ω ↦ Z u₁ ω * Z u₂ ω * Z u₃ ω * Z u₄ ω) =
              fun ω ↦ Z u₃ ω * (Z u₁ ω * Z u₂ ω * Z u₄ ω) by ext; ring, hz, mul_zero]; exact hB_nn
          · by_cases h4' : u₄ ≠ u₁ ∧ u₄ ≠ u₂ ∧ u₄ ≠ u₃
            · have hz := integral_single_three_zero hZ_ind hZ4 hZ0 h4'.1 h4'.2.1 h4'.2.2
              rw [show (fun ω ↦ Z u₁ ω * Z u₂ ω * Z u₃ ω * Z u₄ ω) =
                fun ω ↦ Z u₄ ω * (Z u₁ ω * Z u₂ ω * Z u₃ ω) by ext; ring, hz, mul_zero]
              exact hB_nn
            · by_cases h12 : u₁ = u₂
              · subst h12
                have h34 : u₃ = u₄ := by
                  by_contra hne
                  by_cases h13 : u₁ = u₃
                  · subst h13; exact h4' ⟨Ne.symm hne, Ne.symm hne, Ne.symm hne⟩
                  · exact h3' ⟨Ne.symm h13, Ne.symm h13, hne⟩
                subst h34
                have h13 : u₁ ≠ u₃ := fun h ↦ h1234 ⟨rfl, h, rfl⟩
                have hp := integral_pair_pair_eq hZ_ind hZ4 h13
                rw [show (fun ω ↦ Z u₁ ω * Z u₁ ω * Z u₃ ω * Z u₃ ω) =
                  fun ω ↦ (Z u₁ ω * Z u₁ ω) * (Z u₃ ω * Z u₃ ω) by ext; ring, hp,
                  show (fun ω ↦ Z u₁ ω * Z u₁ ω) = fun ω ↦ (Z u₁ ω) ^ 2 by ext; ring,
                  show (fun ω ↦ Z u₃ ω * Z u₃ ω) = fun ω ↦ (Z u₃ ω) ^ 2 by ext; ring,
                  hZ2 u₁, hZ2 u₃, mul_one, mul_one]
                simp only [B, h13, and_self, and_true, and_false, ↓reduceIte, add_zero, zero_add]
                nlinarith [sq_nonneg (c u₁ * c u₃)]
              · by_cases h13 : u₁ = u₃
                · subst h13
                  have h24 : u₂ = u₄ := by
                    by_contra hne
                    by_cases h14 : u₁ = u₄
                    · subst h14; exact h2' ⟨Ne.symm h12, Ne.symm h12, Ne.symm h12⟩
                    · exact h4' ⟨Ne.symm h14, Ne.symm hne, Ne.symm h14⟩
                  subst h24
                  have hp := integral_pair_pair_eq hZ_ind hZ4 h12
                  rw [show (fun ω ↦ Z u₁ ω * Z u₂ ω * Z u₁ ω * Z u₂ ω) =
                    fun ω ↦ (Z u₁ ω * Z u₁ ω) * (Z u₂ ω * Z u₂ ω) by ext; ring, hp,
                    show (fun ω ↦ Z u₁ ω * Z u₁ ω) = fun ω ↦ (Z u₁ ω) ^ 2 by ext; ring,
                    show (fun ω ↦ Z u₂ ω * Z u₂ ω) = fun ω ↦ (Z u₂ ω) ^ 2 by ext; ring,
                    hZ2 u₁, hZ2 u₂, mul_one, mul_one]
                  simp only [B, h12, Ne.symm h12, and_self, ↓reduceIte, zero_add, add_zero]
                  nlinarith [sq_nonneg (c u₁ * c u₂)]
                · have h14 : u₁ = u₄ := by
                    by_contra hne; exact h1 ⟨h12, h13, hne⟩
                  subst h14
                  have h23 : u₂ = u₃ := by
                    by_contra hne; exact h2' ⟨Ne.symm h12, hne, Ne.symm h12⟩
                  subst h23
                  have hp := integral_pair_pair_eq hZ_ind hZ4 h12
                  rw [show (fun ω ↦ Z u₁ ω * Z u₂ ω * Z u₂ ω * Z u₁ ω) =
                    fun ω ↦ (Z u₁ ω * Z u₁ ω) * (Z u₂ ω * Z u₂ ω) by ext; ring, hp,
                    show (fun ω ↦ Z u₁ ω * Z u₁ ω) = fun ω ↦ (Z u₁ ω) ^ 2 by ext; ring,
                    show (fun ω ↦ Z u₂ ω * Z u₂ ω) = fun ω ↦ (Z u₂ ω) ^ 2 by ext; ring,
                    hZ2 u₁, hZ2 u₂, mul_one, mul_one]
                  simp only [B, h12, Ne.symm h12, and_self, and_false, ↓reduceIte, zero_add]
                  nlinarith [sq_nonneg (c u₁ * c u₂)]
  calc ∑ u₁ ∈ F, ∑ u₂ ∈ F, ∑ u₃ ∈ F, ∑ u₄ ∈ F,
        (c u₁ * c u₂ * c u₃ * c u₄) * ∫ ω, Z u₁ ω * Z u₂ ω * Z u₃ ω * Z u₄ ω ∂P
      ≤ ∑ u₁ ∈ F, ∑ u₂ ∈ F, ∑ u₃ ∈ F, ∑ u₄ ∈ F, B u₁ u₂ u₃ u₄ :=
        Finset.sum_le_sum fun u₁ _ ↦ Finset.sum_le_sum fun u₂ _ ↦
          Finset.sum_le_sum fun u₃ _ ↦ Finset.sum_le_sum fun u₄ _ ↦ hterm u₁ u₂ u₃ u₄
    _ = M4 * (∑ u ∈ F, (c u) ^ 4) + 3 * (∑ u ∈ F, (c u) ^ 2) ^ 2 := by
        have hsum1 : ∑ u₁ ∈ F, ∑ u₂ ∈ F, ∑ u₃ ∈ F, ∑ u₄ ∈ F,
            (if u₁ = u₂ ∧ u₂ = u₃ ∧ u₃ = u₄ then M4 * (c u₁) ^ 4 else 0) =
            M4 * ∑ u ∈ F, (c u) ^ 4 := by
          have h1 (u₁ u₂ u₃ u₄ : ι) :
              (if u₁ = u₂ ∧ u₂ = u₃ ∧ u₃ = u₄ then M4 * (c u₁) ^ 4 else 0) =
              if u₃ = u₄ then if u₂ = u₃ then if u₁ = u₂ then
                M4 * (c u₁) ^ 4 else 0 else 0 else 0 := by
            by_cases h12 : u₁ = u₂ <;> by_cases h23 : u₂ = u₃ <;> by_cases h34 : u₃ = u₄ <;>
              simp [h12, h23, h34]
          simp_rw [h1]
          simp only [finset_sum_ite_eq_const]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u₁ hu₁ ↦ ?_
          have h2 : ∑ u₂ ∈ F, ∑ u₃ ∈ F, (if u₃ ∈ F then if u₂ = u₃ then
              if u₁ = u₂ then M4 * (c u₁) ^ 4 else 0 else 0 else 0) =
              ∑ u₂ ∈ F, if u₁ = u₂ then M4 * (c u₁) ^ 4 else 0 := by
            refine Finset.sum_congr rfl fun u₂ hu₂ ↦ ?_
            have h3 : ∑ u₃ ∈ F, (if u₃ ∈ F then if u₂ = u₃ then
                if u₁ = u₂ then M4 * (c u₁) ^ 4 else 0 else 0 else 0) =
                ∑ u₃ ∈ F, if u₂ = u₃ then if u₁ = u₂ then M4 * (c u₁) ^ 4 else 0 else 0 :=
              Finset.sum_congr rfl fun u₃ hu₃ ↦ by simp [hu₃]
            rw [h3, finset_sum_ite_eq_const]; simp [hu₂]
          rw [h2, finset_sum_ite_eq_const]; simp [hu₁]
        have hsum2 : ∑ u₁ ∈ F, ∑ u₂ ∈ F, ∑ u₃ ∈ F, ∑ u₄ ∈ F,
            (if u₁ = u₂ ∧ u₃ = u₄ then (c u₁) ^ 2 * (c u₃) ^ 2 else 0) =
            (∑ u ∈ F, (c u) ^ 2) ^ 2 := by
          have h1 (u₁ u₂ u₃ u₄ : ι) :
              (if u₁ = u₂ ∧ u₃ = u₄ then (c u₁) ^ 2 * (c u₃) ^ 2 else 0) =
              if u₃ = u₄ then if u₁ = u₂ then (c u₁) ^ 2 * (c u₃) ^ 2 else 0 else 0 := by
            by_cases h12 : u₁ = u₂ <;> by_cases h34 : u₃ = u₄ <;> simp [h12, h34]
          simp_rw [h1]
          simp only [finset_sum_ite_eq_const]
          rw [sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun u₁ hu₁ ↦ ?_
          have h2 : ∑ u₂ ∈ F, ∑ u₃ ∈ F, (if u₃ ∈ F then if u₁ = u₂ then
              (c u₁) ^ 2 * (c u₃) ^ 2 else 0 else 0) =
              ∑ u₂ ∈ F, if u₁ = u₂ then ∑ u₃ ∈ F, (c u₁) ^ 2 * (c u₃) ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
            by_cases h12 : u₁ = u₂ <;> simp [h12]
          rw [h2, finset_sum_ite_eq_const]; simp [hu₁]
        have hsum3 : ∑ u₁ ∈ F, ∑ u₂ ∈ F, ∑ u₃ ∈ F, ∑ u₄ ∈ F,
            (if u₁ = u₃ ∧ u₂ = u₄ then (c u₁) ^ 2 * (c u₂) ^ 2 else 0) =
            (∑ u ∈ F, (c u) ^ 2) ^ 2 := by
          have h1 (u₁ u₂ u₃ u₄ : ι) :
              (if u₁ = u₃ ∧ u₂ = u₄ then (c u₁) ^ 2 * (c u₂) ^ 2 else 0) =
              if u₂ = u₄ then if u₁ = u₃ then (c u₁) ^ 2 * (c u₂) ^ 2 else 0 else 0 := by
            by_cases h13 : u₁ = u₃ <;> by_cases h24 : u₂ = u₄ <;> simp [h13, h24]
          simp_rw [h1]
          simp only [finset_sum_ite_eq_const]
          rw [sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun u₁ hu₁ ↦ Finset.sum_congr rfl fun u₂ hu₂ ↦ ?_
          have h3 : ∑ u₃ ∈ F, (if u₂ ∈ F then if u₁ = u₃ then
              (c u₁) ^ 2 * (c u₂) ^ 2 else 0 else 0) =
              ∑ u₃ ∈ F, if u₁ = u₃ then (c u₁) ^ 2 * (c u₂) ^ 2 else 0 :=
            Finset.sum_congr rfl fun _ _ ↦ by simp [hu₂]
          rw [h3, finset_sum_ite_eq_const]; simp [hu₁]
        have hsum4 : ∑ u₁ ∈ F, ∑ u₂ ∈ F, ∑ u₃ ∈ F, ∑ u₄ ∈ F,
            (if u₁ = u₄ ∧ u₂ = u₃ then (c u₁) ^ 2 * (c u₂) ^ 2 else 0) =
            (∑ u ∈ F, (c u) ^ 2) ^ 2 := by
          have h1 (u₁ u₂ u₃ u₄ : ι) :
              (if u₁ = u₄ ∧ u₂ = u₃ then (c u₁) ^ 2 * (c u₂) ^ 2 else 0) =
              if u₁ = u₄ then if u₂ = u₃ then (c u₁) ^ 2 * (c u₂) ^ 2 else 0 else 0 := by
            by_cases h14 : u₁ = u₄ <;> by_cases h23 : u₂ = u₃ <;> simp [h14, h23]
          simp_rw [h1]
          simp only [finset_sum_ite_eq_const]
          rw [sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun u₁ hu₁ ↦ Finset.sum_congr rfl fun u₂ hu₂ ↦ ?_
          have h3 : ∑ u₃ ∈ F, (if u₁ ∈ F then if u₂ = u₃ then
              (c u₁) ^ 2 * (c u₂) ^ 2 else 0 else 0) =
              ∑ u₃ ∈ F, if u₂ = u₃ then (c u₁) ^ 2 * (c u₂) ^ 2 else 0 :=
            Finset.sum_congr rfl fun _ _ ↦ by simp [hu₁]
          rw [h3, finset_sum_ite_eq_const]; simp [hu₂]
        simp only [B, Finset.sum_add_distrib]
        rw [hsum1, hsum2, hsum3, hsum4]; ring
    _ ≤ (M4 + 3) * (∑ u ∈ F, (c u) ^ 2) ^ 2 := by
        have hdiag : ∑ u ∈ F, (c u) ^ 4 ≤ (∑ u ∈ F, (c u) ^ 2) ^ 2 := by
          rw [sq, Finset.sum_mul_sum]
          refine Finset.sum_le_sum fun u hu ↦ ?_
          rw [← Finset.add_sum_erase F _ hu]
          have hnn : 0 ≤ ∑ v ∈ F.erase u, (c u) ^ 2 * (c v) ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ by positivity
          nlinarith [show (c u) ^ 4 = (c u) ^ 2 * (c u) ^ 2 by ring]
        nlinarith

private lemma realLinearFieldSum_memLp_four {d m p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {e : (Fin d → ℤ) → Ω → Fin p → ℝ} {M4 : ℝ}
    (he : IsRealWhiteNoiseL4 P e M4) (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ)
    (s : Finset (Fin d → ℤ)) (t : Fin d → ℤ) (q : Fin m) :
    MemLp (fun ω ↦ realLinearFieldSum M e s t ω q) 4 P := by
  refine memLp_finsetSum s fun σ _ ↦ ?_
  change MemLp (fun ω ↦ ∑ i : Fin p, M σ q i * e (t - σ) ω i) 4 P
  exact memLp_finsetSum Finset.univ fun i _ ↦ (he.memLp_four (t - σ) i).const_mul (M σ q i)

private lemma integral_realLinearFieldSum_pow_four_le {d m p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {e : (Fin d → ℤ) → Ω → Fin p → ℝ} {M4 : ℝ} (hM4 : 0 ≤ M4)
    (he : IsRealWhiteNoiseL4 P e M4) (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ)
    (s : Finset (Fin d → ℤ)) (t : Fin d → ℤ) (q : Fin m) :
    ∫ ω, (realLinearFieldSum M e s t ω q) ^ 4 ∂P ≤
      (M4 + 3) * (∑ σ ∈ s, ‖M σ‖ ^ 2) ^ 2 := by
  have hrew (ω : Ω) : realLinearFieldSum M e s t ω q =
      ∑ u ∈ s ×ˢ (Finset.univ : Finset (Fin p)), M u.1 q u.2 * e (t - u.1) ω u.2 := by
    simp [realLinearFieldSum, Finset.sum_product, Matrix.mulVec, dotProduct]
  simp_rw [hrew]
  have hinj : Function.Injective (fun u : (Fin d → ℤ) × Fin p ↦ (t - u.1, u.2)) :=
    fun u v h ↦ Prod.ext (sub_right_injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
  have h4 := integral_finset_sum_pow_four_le hM4 (he.iIndepFun.precomp hinj)
    (fun u ↦ he.memLp_four (t - u.1) u.2) (fun u ↦ he.integral_eq_zero (t - u.1) u.2)
    (fun u ↦ he.integral_sq_eq_one (t - u.1) u.2)
    (fun u ↦ he.integral_pow_four_le (t - u.1) u.2) (s ×ˢ Finset.univ) (fun u ↦ M u.1 q u.2)
  refine h4.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦
    sq_nonneg _) ?_ 2) (by linarith))
  rw [Finset.sum_product]
  refine Finset.sum_le_sum fun σ _ ↦ ?_
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  exact Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ q)

private lemma ae_summable_realLinearField {d m p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ}
    (hM : IsBIBOStable M) {e : (Fin d → ℤ) → Ω → Fin p → ℝ} {M4 : ℝ}
    (he : IsRealWhiteNoiseL4 P e M4) (t : Fin d → ℤ) (q : Fin m) :
    ∀ᵐ ω ∂P, Summable fun σ : Fin d → ℤ ↦ (M σ).mulVec (e (t - σ) ω) q := by
  have he1 (s : Fin d → ℤ) (i : Fin p) : ∫⁻ ω, ‖e s ω i‖ₑ ∂P ≤ 1 := by
    have hm1 : eLpNorm (fun ω ↦ e s ω i) 1 P ≤ eLpNorm (fun ω ↦ e s ω i) 2 P :=
      eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
    have h2 : eLpNorm (fun ω ↦ e s ω i) 2 P ≤ 1 := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (he.memLp_four s i).aestronglyMeasurable, ENNReal.toReal_ofNat]
      have hlint : ∫⁻ ω, ‖e s ω i‖ₑ ^ (2 : ℝ) ∂P = 1 := by
        have hint : Integrable (fun ω ↦ (e s ω i) ^ 2) P := (he.memLp_two s i).integrable_sq
        have hpos : ∀ᵐ ω ∂P, 0 ≤ (e s ω i) ^ 2 := ae_of_all _ fun _ ↦ sq_nonneg _
        have heq := ofReal_integral_eq_lintegral_ofReal hint hpos
        rw [he.integral_sq_eq_one s i, ENNReal.ofReal_one] at heq
        rw [heq]; congr 1 with ω
        simp [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      rw [hlint]; simp
    simpa [eLpNorm_one_eq_lintegral_eNorm (he.memLp_four s i).aestronglyMeasurable] using
      hm1.trans h2
  have hterm_le (σ : Fin d → ℤ) :
      ∫⁻ ω, ‖(M σ).mulVec (e (t - σ) ω) q‖ₑ ∂P ≤ ENNReal.ofReal ((p : ℝ) * ‖M σ‖) := by
    have hpt (ω : Ω) : ‖(M σ).mulVec (e (t - σ) ω) q‖ₑ ≤
        ∑ i : Fin p, ENNReal.ofReal ‖M σ q i‖ * ‖e (t - σ) ω i‖ₑ := by
      have htri : ‖(M σ).mulVec (e (t - σ) ω) q‖ ≤ ∑ i : Fin p, ‖M σ q i‖ * ‖e (t - σ) ω i‖ := by
        change ‖∑ i : Fin p, M σ q i * e (t - σ) ω i‖ ≤ _
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ norm_mul_le _ _)
      calc ‖(M σ).mulVec (e (t - σ) ω) q‖ₑ
          = ENNReal.ofReal ‖(M σ).mulVec (e (t - σ) ω) q‖ := by simp [Real.eNorm_eq_ofReal_abs]
        _ ≤ ENNReal.ofReal (∑ i : Fin p, ‖M σ q i‖ * ‖e (t - σ) ω i‖) :=
            ENNReal.ofReal_le_ofReal htri
        _ = ∑ i : Fin p, ENNReal.ofReal ‖M σ q i‖ * ‖e (t - σ) ω i‖ₑ := by
            rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [ENNReal.ofReal_mul (norm_nonneg _)]; simp [Real.eNorm_eq_ofReal_abs]
    have hsum_lint : ∫⁻ ω, ∑ i : Fin p, ENNReal.ofReal ‖M σ q i‖ * ‖e (t - σ) ω i‖ₑ ∂P =
        ∑ i : Fin p, ∫⁻ ω, ENNReal.ofReal ‖M σ q i‖ * ‖e (t - σ) ω i‖ₑ ∂P := by
      refine Finset.induction_on Finset.univ (by simp) fun i s hi ih ↦ ?_
      simp_rw [Finset.sum_insert hi]
      rw [lintegral_add_left'
        ((he.memLp_four (t - σ) i).aestronglyMeasurable.eNorm.const_mul _), ih]
    calc ∫⁻ ω, ‖(M σ).mulVec (e (t - σ) ω) q‖ₑ ∂P
        ≤ ∫⁻ ω, ∑ i : Fin p, ENNReal.ofReal ‖M σ q i‖ * ‖e (t - σ) ω i‖ₑ ∂P :=
          lintegral_mono hpt
      _ = ∑ i : Fin p, ENNReal.ofReal ‖M σ q i‖ * ∫⁻ ω, ‖e (t - σ) ω i‖ₑ ∂P := by
          rw [hsum_lint]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ∑ i : Fin p, ENNReal.ofReal ‖M σ‖ * 1 := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul' ?_ (he1 (t - σ) i)
          exact ENNReal.ofReal_le_ofReal (Matrix.norm_apply_le_frobenius_norm (M σ) q i)
      _ = ENNReal.ofReal ((p : ℝ) * ‖M σ‖) := by
          simp [ENNReal.ofReal_mul (Nat.cast_nonneg p)]
  have hae : ∀ σ : Fin d → ℤ, AEMeasurable (fun ω ↦ ‖(M σ).mulVec (e (t - σ) ω) q‖ₑ) P :=
    fun σ ↦ (realLinearFieldSum_memLp_four he M {σ} t q).aestronglyMeasurable.eNorm.congr
      (ae_of_all _ fun ω ↦ by simp [realLinearFieldSum])
  have hlt : ∫⁻ ω, ∑' σ : Fin d → ℤ, ‖(M σ).mulVec (e (t - σ) ω) q‖ₑ ∂P < ⊤ := by
    rw [lintegral_tsum hae]
    calc ∑' σ : Fin d → ℤ, ∫⁻ ω, ‖(M σ).mulVec (e (t - σ) ω) q‖ₑ ∂P
        ≤ ∑' σ : Fin d → ℤ, ENNReal.ofReal ((p : ℝ) * ‖M σ‖) := tsum_le_tsum hterm_le
      _ = ENNReal.ofReal (∑' σ : Fin d → ℤ, (p : ℝ) * ‖M σ‖) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
            ((isBIBOStable_iff.mp hM).mul_left (p : ℝ))).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hae) hlt.ne] with ω hω
  exact (tsum_eNorm_ne_top_iff_summable_norm.mp hω.ne).of_norm

private lemma tendsto_lambdaBox_realLinearField_ae {d m p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ}
    (hM : IsBIBOStable M) {e : (Fin d → ℤ) → Ω → Fin p → ℝ} {M4 : ℝ}
    (he : IsRealWhiteNoiseL4 P e M4) (t : Fin d → ℤ) (q : Fin m) :
    ∀ᵐ ω ∂P, Tendsto (fun K ↦ realLinearFieldSum M e (lambdaBox d K) t ω q)
      atTop (𝓝 (realLinearField M e t ω q)) := by
  filter_upwards [ae_summable_realLinearField hM he t q] with ω hsum
  have hhas : Tendsto (fun s : Finset (Fin d → ℤ) ↦ ∑ σ ∈ s, (M σ).mulVec (e (t - σ) ω) q)
      atTop (𝓝 (realLinearField M e t ω q)) := hsum.hasSum
  rw [Metric.tendsto_nhds] at hhas ⊢
  intro ε hε
  obtain ⟨s, hs⟩ := eventually_atTop.mp (hhas ε hε)
  let K₀ : ℕ := s.sup fun σ : Fin d → ℤ ↦ Finset.univ.sup fun j : Fin d ↦ (σ j).natAbs
  filter_upwards [eventually_ge_atTop K₀] with K hK
  refine hs (lambdaBox d K) fun σ hσ ↦ ?_
  rw [mem_lambdaBox_iff_natAbs]
  intro j
  exact (Finset.le_sup (f := fun i : Fin d ↦ (σ i).natAbs) (Finset.mem_univ j)).trans
    ((Finset.le_sup (f := fun u : Fin d → ℤ ↦
      Finset.univ.sup fun i : Fin d ↦ (u i).natAbs) hσ).trans hK)

private lemma eLpNorm_realLinearFieldSum_le {d m p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {e : (Fin d → ℤ) → Ω → Fin p → ℝ} {M4 : ℝ} (hM4 : 0 ≤ M4)
    (he : IsRealWhiteNoiseL4 P e M4) (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ)
    (s : Finset (Fin d → ℤ)) (t : Fin d → ℤ) (q : Fin m) :
    eLpNorm (fun ω ↦ realLinearFieldSum M e s t ω q) 4 P ≤
      ENNReal.ofReal (((M4 + 3) * (∑ σ ∈ s, ‖M σ‖ ^ 2) ^ 2) ^ ((1 : ℝ) / 4)) := by
  have hm := realLinearFieldSum_memLp_four he M s t q
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm.aestronglyMeasurable,
    ENNReal.toReal_ofNat]
  have hint : Integrable (fun ω ↦ (realLinearFieldSum M e s t ω q) ^ 4) P := by
    have : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
    have : ENNReal.HolderTriple 2 2 1 := .of_toReal (by norm_num [Real.holderTriple_iff])
    have h2 : MemLp (fun ω ↦ (realLinearFieldSum M e s t ω q) ^ 2) 2 P := by
      simpa only [sq] using hm.fun_mul hm
    simpa only [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq] using
      memLp_one_iff_integrable.mp (h2.fun_mul h2)
  have hpos : ∀ᵐ ω ∂P, 0 ≤ (realLinearFieldSum M e s t ω q) ^ 4 :=
    ae_of_all _ fun _ ↦ by positivity
  have heq := ofReal_integral_eq_lintegral_ofReal hint hpos
  have hlint_eq : ∫⁻ ω, ‖realLinearFieldSum M e s t ω q‖ₑ ^ (4 : ℝ) ∂P =
      ∫⁻ ω, ENNReal.ofReal ((realLinearFieldSum M e s t ω q) ^ 4) ∂P := by
    congr 1 with ω
    have habs4 : |realLinearFieldSum M e s t ω q| ^ 4 = (realLinearFieldSum M e s t ω q) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    rw [Real.eNorm_eq_ofReal_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (abs_nonneg _), habs4]
  have hlint : ∫⁻ ω, ‖realLinearFieldSum M e s t ω q‖ₑ ^ (4 : ℝ) ∂P ≤
      ENNReal.ofReal ((M4 + 3) * (∑ σ ∈ s, ‖M σ‖ ^ 2) ^ 2) := by
    rw [hlint_eq, ← heq]
    exact ENNReal.ofReal_le_ofReal (integral_realLinearFieldSum_pow_four_le hM4 he M s t q)
  calc (∫⁻ ω, ‖realLinearFieldSum M e s t ω q‖ₑ ^ (4 : ℝ) ∂P) ^ ((1 : ℝ) / 4)
      ≤ (ENNReal.ofReal ((M4 + 3) * (∑ σ ∈ s, ‖M σ‖ ^ 2) ^ 2)) ^ ((1 : ℝ) / 4) :=
        ENNReal.rpow_le_rpow hlint (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 4)
    _ = ENNReal.ofReal (((M4 + 3) * (∑ σ ∈ s, ‖M σ‖ ^ 2) ^ 2) ^ ((1 : ℝ) / 4)) :=
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 4)

private lemma tendsto_lambdaBox_tsum_tail_zero {d : ℕ} {a : (Fin d → ℤ) → ℝ}
    (ha_nonneg : ∀ k, 0 ≤ a k) (ha_sum : Summable a) :
    Tendsto (fun K ↦ ∑' k : Fin d → ℤ, if k ∈ lambdaBox d K then 0 else a k) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hhas := ha_sum.hasSum
  rw [HasSum, Metric.tendsto_nhds] at hhas
  obtain ⟨s, hs⟩ := eventually_atTop.mp (hhas (ε / 2) (half_pos hε))
  let K₀ : ℕ := s.sup fun k : Fin d → ℤ ↦ Finset.univ.sup fun j : Fin d ↦ (k j).natAbs
  have hs_sub : s ⊆ lambdaBox d K₀ := fun k hk ↦ mem_lambdaBox_iff_natAbs.mpr fun j ↦
    (Finset.le_sup (f := fun i : Fin d ↦ (k i).natAbs) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun u : Fin d → ℤ ↦ Finset.univ.sup fun i : Fin d ↦ (u i).natAbs) hk)
  have hK₀ : ∑' k : Fin d → ℤ, (if k ∈ lambdaBox d K₀ then 0 else a k) < ε := by
    have hsplit := ha_sum.sum_add_tsum_compl (s := lambdaBox d K₀)
    have hcompl : (∑' k : ((lambdaBox d K₀ : Set (Fin d → ℤ))ᶜ : Set (Fin d → ℤ)), a k) =
        ∑' k : Fin d → ℤ, if k ∈ lambdaBox d K₀ then 0 else a k := by
      rw [← tsum_subtype_eq_of_support_subset (s := ((lambdaBox d K₀ : Set (Fin d → ℤ))ᶜ))]
      · exact tsum_congr fun k ↦ by have hnk : k.1 ∉ lambdaBox d K₀ := k.2; simp [hnk]
      · intro k hk; simp only [Function.mem_support, ne_eq, Set.mem_compl_iff,
          Finset.mem_coe] at hk ⊢; exact fun hm ↦ hk (by simp [hm])
    rw [hcompl] at hsplit
    have hlt := hs (lambdaBox d K₀) hs_sub
    rw [Real.dist_eq] at hlt
    have hdiff : ∑' k : Fin d → ℤ, a k - ∑ k ∈ lambdaBox d K₀, a k < ε / 2 :=
      (le_abs_self _).trans_lt (abs_sub_comm (∑ k ∈ lambdaBox d K₀, a k) _ ▸ hlt)
    linarith
  filter_upwards [eventually_ge_atTop K₀] with K hK
  have hsub := lambdaBox_mono (d := d) hK
  have h1 : Summable fun k : Fin d → ℤ ↦ if k ∈ lambdaBox d K then 0 else a k :=
    ha_sum.of_nonneg_of_le (fun k ↦ by split_ifs <;> simp [ha_nonneg k])
      (fun k ↦ by split_ifs <;> simp [ha_nonneg k])
  have h2 : Summable fun k : Fin d → ℤ ↦ if k ∈ lambdaBox d K₀ then 0 else a k :=
    ha_sum.of_nonneg_of_le (fun k ↦ by split_ifs <;> simp [ha_nonneg k])
      (fun k ↦ by split_ifs <;> simp [ha_nonneg k])
  have hle : ∑' k : Fin d → ℤ, (if k ∈ lambdaBox d K then 0 else a k) ≤
      ∑' k : Fin d → ℤ, (if k ∈ lambdaBox d K₀ then 0 else a k) :=
    h1.tsum_le_tsum (fun k ↦ by
      by_cases hk : k ∈ lambdaBox d K <;> by_cases hk0 : k ∈ lambdaBox d K₀
      · simp [hk, hk0]
      · simp [hk, hk0, ha_nonneg k]
      · exact absurd (hsub hk0) hk
      · simp [hk, hk0]) h2
  have hnn : 0 ≤ ∑' k : Fin d → ℤ, if k ∈ lambdaBox d K then 0 else a k :=
    tsum_nonneg fun k ↦ by split_ifs <;> simp [ha_nonneg k]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact hle.trans_lt hK₀

private lemma tendsto_partialSum_realLinearField_eLpNorm_four {d m p : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ} (hM : IsBIBOStable M)
    {e : (Fin d → ℤ) → Ω → Fin p → ℝ} {M4 : ℝ} (hM4 : 0 ≤ M4)
    (he : IsRealWhiteNoiseL4 P e M4) (t : Fin d → ℤ) (q : Fin m) :
    Tendsto (fun K ↦ eLpNorm (fun ω ↦ realLinearField M e t ω q -
      realLinearFieldSum M e (lambdaBox d K) t ω q) 4 P) atTop (𝓝 0) := by
  let S : ℝ := ∑' σ : Fin d → ℤ, ‖M σ‖ ^ 2
  have hS_sum : Summable fun σ : Fin d → ℤ ↦ ‖M σ‖ ^ 2 := hM.isFiniteEnergy
  have htail : Tendsto (fun K ↦ ∑' σ : Fin d → ℤ, if σ ∈ lambdaBox d K then 0 else ‖M σ‖ ^ 2)
      atTop (𝓝 0) :=
    tendsto_lambdaBox_tsum_tail_zero (fun _ ↦ sq_nonneg _) hS_sum
  have hbound : ∀ K : ℕ, eLpNorm (fun ω ↦ realLinearField M e t ω q -
      realLinearFieldSum M e (lambdaBox d K) t ω q) 4 P ≤
      ENNReal.ofReal (((M4 + 3) *
        (∑' σ : Fin d → ℤ, if σ ∈ lambdaBox d K then 0 else ‖M σ‖ ^ 2) ^ 2) ^ ((1 : ℝ) / 4)) := by
    intro K
    refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop)
      (f := fun N ω ↦ realLinearFieldSum M e (lambdaBox d N \ lambdaBox d K) t ω q)
      (g := fun ω ↦ realLinearField M e t ω q - realLinearFieldSum M e (lambdaBox d K) t ω q)
      ?_ ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop K] with N hKN
      refine (eLpNorm_realLinearFieldSum_le hM4 he M _ t q).trans (ENNReal.ofReal_le_ofReal ?_)
      refine Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_ 2) (by linarith))
        (by norm_num)
      have hsplit := hS_sum.sum_add_tsum_compl (s := lambdaBox d K)
      have hsub : ∑ σ ∈ lambdaBox d N \ lambdaBox d K, ‖M σ‖ ^ 2 =
          (∑ σ ∈ lambdaBox d N, ‖M σ‖ ^ 2) - ∑ σ ∈ lambdaBox d K, ‖M σ‖ ^ 2 :=
        Finset.sum_sdiff_eq_sub (lambdaBox_mono hKN)
      have hleS : ∑ σ ∈ lambdaBox d N, ‖M σ‖ ^ 2 ≤ S :=
        hS_sum.sum_le_tsum (lambdaBox d N) fun _ _ ↦ sq_nonneg _
      have hcompl : (∑' σ : ((lambdaBox d K : Set (Fin d → ℤ))ᶜ : Set (Fin d → ℤ)), ‖M σ‖ ^ 2) =
          ∑' σ : Fin d → ℤ, if σ ∈ lambdaBox d K then 0 else ‖M σ‖ ^ 2 := by
        rw [← tsum_subtype_eq_of_support_subset (s := ((lambdaBox d K : Set (Fin d → ℤ))ᶜ))]
        · exact tsum_congr fun σ ↦ by have hnk : σ.1 ∉ lambdaBox d K := σ.2; simp [hnk]
        · intro σ hσ; simp only [Function.mem_support, ne_eq, Set.mem_compl_iff,
            Finset.mem_coe] at hσ ⊢; exact fun hm ↦ hσ (by simp [hm])
      linarith
    · exact fun N ↦ (realLinearFieldSum_memLp_four he M _ t q).aestronglyMeasurable
    · exact (aestronglyMeasurable_of_tendsto_ae atTop
        (fun N ↦ (realLinearFieldSum_memLp_four he M (lambdaBox d N) t q).aestronglyMeasurable)
        (tendsto_lambdaBox_realLinearField_ae hM he t q)).sub
        (realLinearFieldSum_memLp_four he M (lambdaBox d K) t q).aestronglyMeasurable
    · filter_upwards [tendsto_lambdaBox_realLinearField_ae hM he t q] with ω hω
      have hev : ∀ᶠ N in atTop, realLinearFieldSum M e (lambdaBox d N \ lambdaBox d K) t ω q =
          realLinearFieldSum M e (lambdaBox d N) t ω q -
            realLinearFieldSum M e (lambdaBox d K) t ω q := by
        filter_upwards [eventually_ge_atTop K] with N hKN
        exact Finset.sum_sdiff_eq_sub (lambdaBox_mono hKN)
      exact (hω.sub_const _).congr' (hev.mono fun _ h ↦ h.symm)
  have h0 : ((M4 + 3) * (0 : ℝ) ^ 2) ^ ((1 : ℝ) / 4) = 0 := by simp
  have hcont : Continuous fun x : ℝ ↦ x ^ ((1 : ℝ) / 4) := Real.continuous_rpow_const (by norm_num)
  have hlim0 : Tendsto (fun K ↦ ((M4 + 3) *
      (∑' σ : Fin d → ℤ, if σ ∈ lambdaBox d K then 0 else ‖M σ‖ ^ 2) ^ 2) ^ ((1 : ℝ) / 4))
      atTop (𝓝 0) := by
    simpa [Function.comp_def, h0] using
      (hcont.tendsto ((M4 + 3) * (0 : ℝ) ^ 2)).comp ((htail.pow 2).const_mul (M4 + 3))
  have hlim : Tendsto (fun K ↦ ENNReal.ofReal (((M4 + 3) *
      (∑' σ : Fin d → ℤ, if σ ∈ lambdaBox d K then 0 else ‖M σ‖ ^ 2) ^ 2) ^ ((1 : ℝ) / 4)))
      atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun _ ↦ by positivity) (Filter.Eventually.of_forall hbound)

end LinearFieldHelpers

section LinearFieldProperties
variable {d m p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ} {e : (Fin d → ℤ) → Ω → Fin p → ℝ} {M4 : ℝ}

/-- Every coordinate `ω ↦ realLinearField M e t ω q` belongs to `L⁴(P)` when `M` is BIBO stable
and `e` is a real fourth-moment white noise field (`0 ≤ M4`). -/
theorem realLinearField_memLp_four (hM : IsBIBOStable M) (hM4 : 0 ≤ M4)
    (he : IsRealWhiteNoiseL4 P e M4) (t : Fin d → ℤ) (q : Fin m) :
    MemLp (fun ω ↦ realLinearField M e t ω q) 4 P := by
  have hae := aestronglyMeasurable_of_tendsto_ae atTop
    (fun K ↦ (realLinearFieldSum_memLp_four he M (lambdaBox d K) t q).aestronglyMeasurable)
    (tendsto_lambdaBox_realLinearField_ae hM he t q)
  have ht := tendsto_partialSum_realLinearField_eLpNorm_four hM hM4 he t q
  obtain ⟨K, hK⟩ := (ht.eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
  have hdiff : MemLp (fun ω ↦ realLinearField M e t ω q -
      realLinearFieldSum M e (lambdaBox d K) t ω q) 4 P := by
    rw [MemLp]
    exact hK
  have hsum := hdiff.add (realLinearFieldSum_memLp_four he M (lambdaBox d K) t q)
  have hsum_eq : ((fun ω ↦ realLinearField M e t ω q -
      realLinearFieldSum M e (lambdaBox d K) t ω q) +
      fun ω ↦ realLinearFieldSum M e (lambdaBox d K) t ω q) =
      fun ω ↦ realLinearField M e t ω q := by ext ω; simp
  rwa [hsum_eq] at hsum

/-- Every coordinate `ω ↦ realLinearField M e t ω q` belongs to `L²(P)`. -/
theorem realLinearField_memLp_two (hM : IsBIBOStable M) (hM4 : 0 ≤ M4)
    (he : IsRealWhiteNoiseL4 P e M4) (t : Fin d → ℤ) (q : Fin m) :
    MemLp (fun ω ↦ realLinearField M e t ω q) 2 P :=
  (realLinearField_memLp_four hM hM4 he t q).mono_exponent (by norm_num)

private lemma tendsto_partialSum_realLinearField_L2 (hM : IsBIBOStable M) (hM4 : 0 ≤ M4)
    (he : IsRealWhiteNoiseL4 P e M4) (t : Fin d → ℤ) (q : Fin m) :
    Tendsto (fun K ↦ ∫ ω, (realLinearField M e t ω q -
      realLinearFieldSum M e (lambdaBox d K) t ω q) ^ 2 ∂P) atTop (𝓝 0) := by
  have h4 := tendsto_partialSum_realLinearField_eLpNorm_four hM hM4 he t q
  have h2 : Tendsto (fun K ↦ eLpNorm (fun ω ↦ realLinearField M e t ω q -
      realLinearFieldSum M e (lambdaBox d K) t ω q) 2 P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4
      (Filter.Eventually.of_forall fun _ ↦ by positivity)
      (Filter.Eventually.of_forall fun _ ↦ eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
  have hsq : Tendsto (fun K ↦ (ENNReal.toReal (eLpNorm (fun ω ↦ realLinearField M e t ω q -
      realLinearFieldSum M e (lambdaBox d K) t ω q) 2 P)) ^ 2) atTop (𝓝 0) := by
    simpa using ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h2).pow 2
  refine hsq.congr fun K ↦ ?_
  have hm : MemLp (fun ω ↦ realLinearField M e t ω q -
      realLinearFieldSum M e (lambdaBox d K) t ω q) 2 P :=
    (realLinearField_memLp_two hM hM4 he t q).sub
      ((realLinearFieldSum_memLp_four he M (lambdaBox d K) t q).mono_exponent (by norm_num))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm.aestronglyMeasurable,
    ENNReal.toReal_ofNat, ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show ((1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  have hint : Integrable (fun ω ↦ (realLinearField M e t ω q -
      realLinearFieldSum M e (lambdaBox d K) t ω q) ^ 2) P := hm.integrable_sq
  have heq := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)
  have hlint_eq : ∫⁻ ω, ‖realLinearField M e t ω q -
      realLinearFieldSum M e (lambdaBox d K) t ω q‖ₑ ^ (2 : ℝ) ∂P =
      ∫⁻ ω, ENNReal.ofReal ((realLinearField M e t ω q -
        realLinearFieldSum M e (lambdaBox d K) t ω q) ^ 2) ∂P := by
    congr 1 with ω
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [hlint_eq, ← heq, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

/-- Every coordinate of `realLinearField M e` has zero expectation (`line 464`). -/
theorem integral_realLinearField_eq_zero (hM : IsBIBOStable M) (hM4 : 0 ≤ M4)
    (he : IsRealWhiteNoiseL4 P e M4) (t : Fin d → ℤ) (q : Fin m) :
    ∫ ω, realLinearField M e t ω q ∂P = 0 := by
  have hsum_zero (K : ℕ) : ∫ ω, realLinearFieldSum M e (lambdaBox d K) t ω q ∂P = 0 := by
    have hint_term (σ : Fin d → ℤ) : Integrable (fun ω ↦ (M σ).mulVec (e (t - σ) ω) q) P := by
      simpa [realLinearFieldSum] using
        (realLinearFieldSum_memLp_four he M {σ} t q).integrable (by norm_num)
    change ∫ ω, ∑ σ ∈ lambdaBox d K, (M σ).mulVec (e (t - σ) ω) q ∂P = 0
    rw [integral_finsetSum (lambdaBox d K) fun σ _ ↦ hint_term σ]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    change ∫ ω, ∑ i : Fin p, M σ q i * e (t - σ) ω i ∂P = 0
    rw [integral_finsetSum Finset.univ fun i _ ↦
      ((he.memLp_four (t - σ) i).const_mul (M σ q i)).integrable (by norm_num)]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [integral_const_mul, he.integral_eq_zero (t - σ) i, mul_zero]
  have hL2 := tendsto_partialSum_realLinearField_L2 hM hM4 he t q
  have habs (K : ℕ) : |∫ ω, (realLinearField M e t ω q -
      realLinearFieldSum M e (lambdaBox d K) t ω q) ∂P| ≤
      Real.sqrt (∫ ω, (realLinearField M e t ω q -
        realLinearFieldSum M e (lambdaBox d K) t ω q) ^ 2 ∂P) := by
    have hm := (realLinearField_memLp_two hM hM4 he t q).sub
      ((realLinearFieldSum_memLp_four he M (lambdaBox d K) t q).mono_exponent (by norm_num))
    have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (by simpa using hm) (by simpa using (memLp_const (1 : ℝ)))
    simp only [norm_one, mul_one, Real.norm_eq_abs, one_pow, integral_const, probReal_univ,
      one_smul, Real.rpow_two, sq_abs] at hcs
    have hcs2 := pow_le_pow_left₀ (integral_nonneg fun _ ↦ by positivity) hcs 2
    simp only [← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
      Real.sqrt_one, mul_one] at hcs2
    exact (abs_integral_le_integral_abs).trans (Real.le_sqrt_of_sq_le hcs2)
  have hdiff : Tendsto (fun K ↦ ∫ ω, (realLinearField M e t ω q -
      realLinearFieldSum M e (lambdaBox d K) t ω q) ∂P) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa [Function.comp_def] using ((Real.continuous_sqrt.tendsto 0).comp hL2).neg)
      (by simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hL2)
      (Filter.Eventually.of_forall fun K ↦ neg_le_of_abs_le (habs K))
      (Filter.Eventually.of_forall fun K ↦ le_of_abs_le (habs K))
  have heq : ∀ K, ∫ ω, (realLinearField M e t ω q -
      realLinearFieldSum M e (lambdaBox d K) t ω q) ∂P =
      ∫ ω, realLinearField M e t ω q ∂P := fun K ↦ by
    rw [integral_sub ((realLinearField_memLp_two hM hM4 he t q).integrable (by norm_num))
      ((realLinearFieldSum_memLp_four he M (lambdaBox d K) t q).integrable (by norm_num)),
      hsum_zero K, sub_zero]
  simp_rw [heq] at hdiff
  exact tendsto_nhds_unique tendsto_const_nhds hdiff

/-- Second-order stationarity (`\eqref{eq:cov}` and line 510): the process autocovariance of
`realLinearField M e` at any base `t` and lag `k` equals `realCovLag M k`. -/
theorem realProcessCov_realLinearField (hM : IsBIBOStable M) (hM4 : 0 ≤ M4)
    (he : IsRealWhiteNoiseL4 P e M4) (t k : Fin d → ℤ) :
    realProcessCov P (realLinearField M e) t k = realCovLag M k := by
  ext q z
  rw [realProcessCov_apply, realCovLag_apply]
  let Y1 : Ω → ℝ := fun ω ↦ realLinearField M e (t + k) ω q
  let Y2 : Ω → ℝ := fun ω ↦ realLinearField M e t ω z
  let S1 (K : ℕ) : Ω → ℝ := fun ω ↦ realLinearFieldSum M e (lambdaBox d K) (t + k) ω q
  let S2 (K : ℕ) : Ω → ℝ := fun ω ↦ realLinearFieldSum M e (lambdaBox d K) t ω z
  have hY1 : MemLp Y1 2 P := realLinearField_memLp_two hM hM4 he (t + k) q
  have hY2 : MemLp Y2 2 P := realLinearField_memLp_two hM hM4 he t z
  have hS1 (K : ℕ) : MemLp (S1 K) 2 P :=
    (realLinearFieldSum_memLp_four he M (lambdaBox d K) (t + k) q).mono_exponent (by norm_num)
  have hS2 (K : ℕ) : MemLp (S2 K) 2 P :=
    (realLinearFieldSum_memLp_four he M (lambdaBox d K) t z).mono_exponent (by norm_num)
  have hL2_1 := tendsto_partialSum_realLinearField_L2 hM hM4 he (t + k) q
  have hL2_2 := tendsto_partialSum_realLinearField_L2 hM hM4 he t z
  have hprod_lim : Tendsto (fun K ↦ ∫ ω, S1 K ω * S2 K ω ∂P) atTop
      (𝓝 (∫ ω, Y1 ω * Y2 ω ∂P)) := by
    have : ENNReal.HolderTriple 2 2 1 := .of_toReal (by norm_num [Real.holderTriple_iff])
    have hcs_term (A B : Ω → ℝ) (hA : MemLp A 2 P) (hB : MemLp B 2 P) :
        |∫ ω, A ω * B ω ∂P| ≤ Real.sqrt (∫ ω, (A ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (B ω) ^ 2 ∂P) := by
      have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
        (by simpa using hA) (by simpa using hB)
      simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs] at hcs
      have hcs2 := pow_le_pow_left₀ (integral_nonneg fun _ ↦ by positivity) hcs 2
      simp only [← Real.sqrt_eq_rpow, mul_pow,
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hcs2
      have hcs3 := Real.le_sqrt_of_sq_le hcs2
      rw [Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)] at hcs3
      simp_rw [← abs_mul] at hcs3
      exact (abs_integral_le_integral_abs).trans hcs3
    have hS1_le (K : ℕ) : Real.sqrt (∫ ω, (S1 K ω) ^ 2 ∂P) ≤
        Real.sqrt 2 *
          (Real.sqrt (∫ ω, (Y1 ω) ^ 2 ∂P) + Real.sqrt (∫ ω, (Y1 ω - S1 K ω) ^ 2 ∂P)) := by
      have hpt (ω : Ω) : (S1 K ω) ^ 2 ≤ 2 * (Y1 ω) ^ 2 + 2 * (Y1 ω - S1 K ω) ^ 2 := by
        nlinarith [sq_nonneg (2 * Y1 ω - S1 K ω)]
      have hi : ∫ ω, (S1 K ω) ^ 2 ∂P ≤
          2 * (∫ ω, (Y1 ω) ^ 2 ∂P) + 2 * ∫ ω, (Y1 ω - S1 K ω) ^ 2 ∂P := by
        calc ∫ ω, (S1 K ω) ^ 2 ∂P
            ≤ ∫ ω, (2 * (Y1 ω) ^ 2 + 2 * (Y1 ω - S1 K ω) ^ 2) ∂P :=
              integral_mono (hS1 K).integrable_sq
                ((hY1.integrable_sq.const_mul 2).add
                  ((hY1.sub (hS1 K)).integrable_sq.const_mul 2)) hpt
          _ = (∫ ω, 2 * (Y1 ω) ^ 2 ∂P) + ∫ ω, 2 * (Y1 ω - S1 K ω) ^ 2 ∂P :=
              integral_add (hY1.integrable_sq.const_mul 2)
                ((hY1.sub (hS1 K)).integrable_sq.const_mul 2)
          _ = 2 * (∫ ω, (Y1 ω) ^ 2 ∂P) + 2 * ∫ ω, (Y1 ω - S1 K ω) ^ 2 ∂P := by
              rw [integral_const_mul, integral_const_mul]
      have hy1_nn : 0 ≤ ∫ ω, (Y1 ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
      have hy2_nn : 0 ≤ ∫ ω, (Y1 ω - S1 K ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
      have hsq' : ∫ ω, (S1 K ω) ^ 2 ∂P ≤
          (Real.sqrt 2 *
            (Real.sqrt (∫ ω, (Y1 ω) ^ 2 ∂P) + Real.sqrt (∫ ω, (Y1 ω - S1 K ω) ^ 2 ∂P))) ^ 2 := by
        calc ∫ ω, (S1 K ω) ^ 2 ∂P
            ≤ 2 * (∫ ω, (Y1 ω) ^ 2 ∂P) + 2 * ∫ ω, (Y1 ω - S1 K ω) ^ 2 ∂P := hi
          _ = 2 * (Real.sqrt (∫ ω, (Y1 ω) ^ 2 ∂P)) ^ 2 +
                2 * (Real.sqrt (∫ ω, (Y1 ω - S1 K ω) ^ 2 ∂P)) ^ 2 := by
              rw [Real.sq_sqrt hy1_nn, Real.sq_sqrt hy2_nn]
          _ ≤ (Real.sqrt 2 *
                (Real.sqrt (∫ ω, (Y1 ω) ^ 2 ∂P) +
                  Real.sqrt (∫ ω, (Y1 ω - S1 K ω) ^ 2 ∂P))) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
              have ha : 0 ≤ Real.sqrt (∫ ω, (Y1 ω) ^ 2 ∂P) := Real.sqrt_nonneg _
              have hb : 0 ≤ Real.sqrt (∫ ω, (Y1 ω - S1 K ω) ^ 2 ∂P) := Real.sqrt_nonneg _
              generalize Real.sqrt (∫ ω, (Y1 ω) ^ 2 ∂P) = a at ha ⊢
              generalize Real.sqrt (∫ ω, (Y1 ω - S1 K ω) ^ 2 ∂P) = b at hb ⊢
              have hab : 0 ≤ 4 * a * b := by positivity
              calc 2 * a ^ 2 + 2 * b ^ 2
                  ≤ 2 * a ^ 2 + 2 * b ^ 2 + 4 * a * b := le_add_of_nonneg_right hab
                _ = 2 * (a + b) ^ 2 := by ring
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq'⟩
    let g (K : ℕ) : ℝ :=
      Real.sqrt (∫ ω, (Y1 ω - S1 K ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (Y2 ω) ^ 2 ∂P) +
        (Real.sqrt 2 *
          (Real.sqrt (∫ ω, (Y1 ω) ^ 2 ∂P) + Real.sqrt (∫ ω, (Y1 ω - S1 K ω) ^ 2 ∂P))) *
          Real.sqrt (∫ ω, (Y2 ω - S2 K ω) ^ 2 ∂P)
    have hg0 : Tendsto g atTop (𝓝 0) := by
      have hsq1 : Tendsto (fun K ↦ Real.sqrt (∫ ω, (Y1 ω - S1 K ω) ^ 2 ∂P)) atTop (𝓝 0) := by
        simpa [Function.comp_def, Y1, S1] using (Real.continuous_sqrt.tendsto 0).comp hL2_1
      have hsq2 : Tendsto (fun K ↦ Real.sqrt (∫ ω, (Y2 ω - S2 K ω) ^ 2 ∂P)) atTop (𝓝 0) := by
        simpa [Function.comp_def, Y2, S2] using (Real.continuous_sqrt.tendsto 0).comp hL2_2
      simpa [g] using (hsq1.mul_const _).add (((tendsto_const_nhds.add hsq1).const_mul _).mul hsq2)
    have habs_le (K : ℕ) : |∫ ω, Y1 ω * Y2 ω ∂P - ∫ ω, S1 K ω * S2 K ω ∂P| ≤ g K := by
      have hYY : Integrable (fun ω ↦ Y1 ω * Y2 ω) P := (hY1.fun_mul hY2).integrable le_rfl
      have hSS : Integrable (fun ω ↦ S1 K ω * S2 K ω) P :=
        ((hS1 K).fun_mul (hS2 K)).integrable le_rfl
      have h1 : Integrable (fun ω ↦ (Y1 ω - S1 K ω) * Y2 ω) P :=
        ((hY1.sub (hS1 K)).fun_mul hY2).integrable le_rfl
      have h2 : Integrable (fun ω ↦ S1 K ω * (Y2 ω - S2 K ω)) P :=
        ((hS1 K).fun_mul (hY2.sub (hS2 K))).integrable le_rfl
      have hdiff : ∫ ω, Y1 ω * Y2 ω ∂P - ∫ ω, S1 K ω * S2 K ω ∂P =
          (∫ ω, (Y1 ω - S1 K ω) * Y2 ω ∂P) + (∫ ω, S1 K ω * (Y2 ω - S2 K ω) ∂P) := by
        rw [← integral_sub hYY hSS, ← integral_add h1 h2]
        congr 1 with ω; ring
      rw [hdiff]
      calc |∫ ω, (Y1 ω - S1 K ω) * Y2 ω ∂P + ∫ ω, S1 K ω * (Y2 ω - S2 K ω) ∂P|
          ≤ |∫ ω, (Y1 ω - S1 K ω) * Y2 ω ∂P| + |∫ ω, S1 K ω * (Y2 ω - S2 K ω) ∂P| :=
            abs_add_le _ _
        _ ≤ Real.sqrt (∫ ω, (Y1 ω - S1 K ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (Y2 ω) ^ 2 ∂P) +
              Real.sqrt (∫ ω, (S1 K ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (Y2 ω - S2 K ω) ^ 2 ∂P) :=
            add_le_add (hcs_term _ _ (hY1.sub (hS1 K)) hY2) (hcs_term _ _ (hS1 K) (hY2.sub (hS2 K)))
        _ ≤ g K := by
            dsimp [g]
            exact add_le_add_right (mul_le_mul_of_nonneg_right (hS1_le K) (Real.sqrt_nonneg _)) _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using (tendsto_const_nhds (x := ∫ ω, Y1 ω * Y2 ω ∂P)).sub hg0)
      (by simpa only [add_zero] using (tendsto_const_nhds (x := ∫ ω, Y1 ω * Y2 ω ∂P)).add hg0)
      (Filter.Eventually.of_forall fun K ↦ ?_) (Filter.Eventually.of_forall fun K ↦ ?_)
    · have h := abs_sub_le_iff.mp (habs_le K); linarith
    · have h := abs_sub_le_iff.mp (habs_le K); linarith
  have hint_eq (K : ℕ) : ∫ ω, S1 K ω * S2 K ω ∂P =
      ∑ σ ∈ lambdaBox d K, if σ + k ∈ lambdaBox d K then (M (σ + k) * (M σ)ᵀ) q z else 0 := by
    have : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
    have hint_term (σ1 σ2 : Fin d → ℤ) (i j : Fin p) :
        Integrable (fun ω ↦ (M σ1 q i * M σ2 z j) *
          (e (t + k - σ1) ω i * e (t - σ2) ω j)) P := by
      have hm : MemLp (fun ω ↦ e (t + k - σ1) ω i * e (t - σ2) ω j) 2 P :=
        (he.memLp_four (t + k - σ1) i).fun_mul (he.memLp_four (t - σ2) j)
      exact (hm.integrable (by simp)).const_mul _
    have hexp (ω : Ω) : S1 K ω * S2 K ω =
        ∑ σ1 ∈ lambdaBox d K, ∑ σ2 ∈ lambdaBox d K, ∑ i : Fin p, ∑ j : Fin p,
          (M σ1 q i * M σ2 z j) * (e (t + k - σ1) ω i * e (t - σ2) ω j) := by
      simp only [S1, S2, realLinearFieldSum, Matrix.mulVec, dotProduct]
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun σ1 _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ2 _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hexp]
    rw [integral_finsetSum _ fun σ1 _ ↦ integrable_finsetSum _ fun σ2 _ ↦
      integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_term σ1 σ2 i j]
    simp_rw [integral_finsetSum _ fun σ2 _ ↦ integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hint_term _ σ2 i j,
      integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_term _ _ i j,
      integral_finsetSum _ fun j _ ↦ hint_term _ _ _ j, integral_const_mul, he.integral_mul_two]
    have hidx (σ1 σ2 : Fin d → ℤ) : (t + k - σ1 = t - σ2) ↔ σ1 = σ2 + k := by
      constructor
      · intro h
        have h1 : (t + k - σ1) + σ1 + σ2 = (t - σ2) + σ1 + σ2 := by rw [h]
        have h2 : t + (k + σ2) = t + σ1 := by
          calc t + (k + σ2) = (t + k - σ1) + σ1 + σ2 := by abel
            _ = (t - σ2) + σ1 + σ2 := h1
            _ = t + σ1 := by abel
        rw [add_comm k σ2] at h2
        exact (add_left_cancel h2).symm
      · rintro rfl; abel
    simp_rw [hidx]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hpull (σ1 : Fin d → ℤ) :
        ∑ i : Fin p, ∑ j : Fin p,
          (M σ1 q i * M σ z j) * (if σ1 = σ + k ∧ i = j then (1 : ℝ) else 0) =
          if σ1 = σ + k then
            ∑ i : Fin p, ∑ j : Fin p, if i = j then M (σ + k) q i * M σ z j else 0
          else 0 := by
      by_cases h1 : σ1 = σ + k <;> simp [h1]
    simp_rw [hpull]
    rw [Finset.sum_ite_eq' (lambdaBox d K) (σ + k)
      (fun _ ↦ ∑ i : Fin p, ∑ j : Fin p, if i = j then M (σ + k) q i * M σ z j else 0)]
    split_ifs with hmem
    · simp [Matrix.mul_apply, Matrix.transpose_apply]
    · simp
  let f : (Fin d → ℤ) → ℝ := fun σ ↦ (M (σ + k) * (M σ)ᵀ) q z
  have hf_sum : Summable f := hM.isFiniteEnergy.summable_realCovLag_term k q z
  have hsum_lim : Tendsto (fun K ↦ ∑ σ ∈ lambdaBox d K, if σ + k ∈ lambdaBox d K then f σ else 0)
      atTop (𝓝 (∑' σ : Fin d → ℤ, f σ)) := by
    let K₀ : ℕ := Finset.univ.sup fun j : Fin d ↦ (k j).natAbs
    have htail : Tendsto (fun K ↦ ∑' σ : Fin d → ℤ,
        if σ ∈ lambdaBox d (K - K₀) then 0 else ‖f σ‖) atTop (𝓝 0) :=
      (tendsto_lambdaBox_tsum_tail_zero (fun _ ↦ norm_nonneg _) hf_sum.norm).comp
        (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + K₀, fun K hK ↦ by omega⟩)
    have hdiff_le (K : ℕ) (hK : K₀ ≤ K) :
        |∑ σ ∈ lambdaBox d K, (if σ + k ∈ lambdaBox d K then f σ else 0) - ∑' σ, f σ| ≤
          ∑' σ : Fin d → ℤ, if σ ∈ lambdaBox d (K - K₀) then 0 else ‖f σ‖ := by
      let S : Finset (Fin d → ℤ) := (lambdaBox d K).filter fun σ ↦ σ + k ∈ lambdaBox d K
      have hS_eq : ∑ σ ∈ lambdaBox d K, (if σ + k ∈ lambdaBox d K then f σ else 0) =
          ∑ σ ∈ S, f σ := (Finset.sum_filter _ _).symm
      have hsplit := hf_sum.sum_add_tsum_compl (s := S)
      have habs : |∑ σ ∈ S, f σ - ∑' σ, f σ| ≤
          ∑' σ : ((S : Set (Fin d → ℤ))ᶜ : Set (Fin d → ℤ)), ‖f σ‖ := by
        have hsub : ∑ σ ∈ S, f σ - ∑' σ, f σ =
            -(∑' σ : ((S : Set (Fin d → ℤ))ᶜ : Set (Fin d → ℤ)), f σ) := by linarith
        rw [hsub, abs_neg, ← Real.norm_eq_abs]
        exact norm_tsum_le_tsum_norm (hf_sum.norm.subtype _)
      have hcompl : (∑' σ : ((S : Set (Fin d → ℤ))ᶜ : Set (Fin d → ℤ)), ‖f σ‖) =
          ∑' σ : Fin d → ℤ, if σ ∈ S then 0 else ‖f σ‖ := by
        rw [← tsum_subtype_eq_of_support_subset (s := ((S : Set (Fin d → ℤ))ᶜ))]
        · exact tsum_congr fun σ ↦ by have hnk : σ.1 ∉ S := σ.2; simp [hnk]
        · intro σ hσ; simp only [Function.mem_support, ne_eq, Set.mem_compl_iff,
            Finset.mem_coe] at hσ ⊢; exact fun hm ↦ hσ (by simp [hm])
      have hsub_box : lambdaBox d (K - K₀) ⊆ S := by
        intro σ hσ
        rw [mem_lambdaBox_iff_natAbs] at hσ
        simp only [S, Finset.mem_filter, mem_lambdaBox_iff_natAbs]
        refine ⟨fun j ↦ (hσ j).trans (Nat.sub_le K K₀), fun j ↦ ?_⟩
        have hkj : (k j).natAbs ≤ K₀ :=
          Finset.le_sup (f := fun i : Fin d ↦ (k i).natAbs) (Finset.mem_univ j)
        have htri : ((σ + k) j).natAbs ≤ (σ j).natAbs + (k j).natAbs := by
          rw [Pi.add_apply]; exact Int.natAbs_add_le _ _
        have h1 := hσ j
        omega
      have h1 : Summable fun σ : Fin d → ℤ ↦ if σ ∈ S then 0 else ‖f σ‖ :=
        hf_sum.norm.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          (fun _ ↦ by split_ifs <;> simp)
      have h2 : Summable fun σ : Fin d → ℤ ↦ if σ ∈ lambdaBox d (K - K₀) then 0 else ‖f σ‖ :=
        hf_sum.norm.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          (fun _ ↦ by split_ifs <;> simp)
      rw [hS_eq]
      refine habs.trans (hcompl ▸ h1.tsum_le_tsum (fun σ ↦ ?_) h2)
      by_cases hmem : σ ∈ lambdaBox d (K - K₀)
      · simp [hmem, hsub_box hmem]
      · split_ifs <;> simp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using (tendsto_const_nhds (x := ∑' σ, f σ)).sub htail)
      (by simpa only [add_zero] using (tendsto_const_nhds (x := ∑' σ, f σ)).add htail)
      ?_ ?_
    · filter_upwards [eventually_ge_atTop K₀] with K hK
      have h := abs_sub_le_iff.mp (hdiff_le K hK); linarith
    · filter_upwards [eventually_ge_atTop K₀] with K hK
      have h := abs_sub_le_iff.mp (hdiff_le K hK); linarith
  simp_rw [hint_eq] at hprod_lim
  exact tendsto_nhds_unique hprod_lim hsum_lim

end LinearFieldProperties

end Papers.arxiv_2208_11980
