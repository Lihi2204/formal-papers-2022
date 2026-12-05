module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Heerten, Julia Krecklenberg, Christoph
   Thäle, "The proportion of triangles in a class of anisotropic Poisson line tessellations",
   arXiv:2209.14121v1, https://arxiv.org/abs/2209.14121v1, DOI: https://doi.org/10.1017/jpr.2023.45.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Papers.arxiv_2209_14121.Asymptotics

import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Alternative Proof of Miles' Theorem via Weak Convergence (Section 5)

This module formalizes Section 5 (`\label{sec:alt_miles}`, `Triangles_Final.tex:979-1013`) of
Heerten, Krecklenberg, and Thäle (`arXiv:2209.14121`), giving the weak-convergence and
continuous-mapping proof of Miles' theorem `p_3(G_unif) = 2 - π² / 6` without invoking
`miles_triangleProb_uniform`, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.«arxiv-2209.14121».equiDirProbMeasure`,
  `Papers.«arxiv-2209.14121».uniformProbMeasure`: `G_k` (`k ≥ 3`) and `G_unif` packaged as
  `MeasureTheory.ProbabilityMeasure ℝ`.
* `Papers.«arxiv-2209.14121».tendsto_equiDirProbMeasure`: weak convergence `G_k ⇒ G_unif`.
* `Papers.«arxiv-2209.14121».milesIntegrand`,
  `Papers.«arxiv-2209.14121».milesIntegrand_mem_Icc`,
  `Papers.«arxiv-2209.14121».measurable_milesIntegrand`,
  `Papers.«arxiv-2209.14121».ae_continuousAt_milesIntegrand`: the repaired unscaled kernel
  from `\eqref{eq:Functionfk}`, bounded in `[0, 1]`, measurable, and
  `G_unif ⊗ G_unif ⊗ G_unif`-almost everywhere continuous.
* `Papers.«arxiv-2209.14121».triangleProb_equiDir_eq_prod_integral`: representation of
  `p_3(G_k)` as a 3-fold product integral against `G_k ⊗ G_k ⊗ G_k`.
* `Papers.«arxiv-2209.14121».tendsto_integral_milesIntegrand`: convergence of the 3-fold
  product integrals via `ProbabilityMeasure.continuous_prod` and the Mann–Wald–Rubin almost-sure
  continuous mapping theorem.
* `Papers.«arxiv-2209.14121».pi_sq_mul_integral_milesIntegrand_eq_double_integral`:
  identification `π² ∫ milesIntegrand d(G_unif^{⊗ 3}) = isotropicDoubleIntegral`.
* `Papers.«arxiv-2209.14121».tendsto_triangleProb_equiDir_via_weak_convergence`,
  `Papers.«arxiv-2209.14121».miles_triangleProb_uniform_via_weak_convergence`: weak-convergence
  derivation of `p_3(G_{k+3}) → 2 - π² / 6` and `p_3(G_unif) = 2 - π² / 6`.

## Source correspondence

* Section 5 (`\label{sec:alt_miles}`, `Triangles_Final.tex:979-1013`):
  `equiDirProbMeasure`, `uniformProbMeasure`, `tendsto_equiDirProbMeasure`, `milesIntegrand`,
  `ae_continuousAt_milesIntegrand`, `triangleProb_equiDir_eq_prod_integral`,
  `tendsto_integral_milesIntegrand`, `pi_sq_mul_integral_milesIntegrand_eq_double_integral`,
  `tendsto_triangleProb_equiDir_via_weak_convergence`,
  `miles_triangleProb_uniform_via_weak_convergence`.

## Implementation notes

* In `\eqref{eq:Functionfk}` (`Triangles_Final.tex:991-996`), the printed formula for
  `T(ϕ₀, ϕ₁, ϕ₂)` contains a spurious numerator factor `sin(ϕ₀ - ϕ₁)` and writes
  `+ sin(ϕ₁ - ϕ₂)` instead of `- sin(ϕ₁ - ϕ₂)` in the denominator (together with the sign of
  `sin(ϕ₁ - ϕ₂)` for `0 < ϕ₁ < ϕ₂ < π`). `milesIntegrand` uses the repaired expression
  `(sin ϕ₁ · sin ϕ₂ · (-sin(ϕ₁ - ϕ₂))) / (sin ϕ₁ + sin ϕ₂ - sin(ϕ₁ - ϕ₂))` on
  `{0 ≤ ϕ₀ < π - ϕ₁, 0 < ϕ₁ < ϕ₂ < π}`, matching `\eqref{eq:p3GkRepresentation}` upon
  integrating out `ϕ₀` (`triangleProb_equiDir_eq_prod_integral`) and `\eqref{eq:IsoInt2}` in
  the limit (`pi_sq_mul_integral_milesIntegrand_eq_double_integral`). See
  `README.md#formalization-notes` and `Papers/arxiv-2209.14121/ErrataCounterexamples.lean`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2209_14121

/-! ### Probability measures `G_k`, `G_unif` and weak convergence `G_k ⇒ G_unif` -/

/-- The equispaced directional distribution `G_k` (`k ≥ 3`) packaged as a `ProbabilityMeasure ℝ`
(`Triangles_Final.tex:375, 981`). -/
def equiDirProbMeasure (k : ℕ) (hk : 3 ≤ k) : ProbabilityMeasure ℝ :=
  ⟨equiDirMeasure k, isProbabilityMeasure_equiDirMeasure k hk⟩

lemma equiDirProbMeasure_def (k : ℕ) (hk : 3 ≤ k) :
    equiDirProbMeasure k hk = ⟨equiDirMeasure k, isProbabilityMeasure_equiDirMeasure k hk⟩ := by
  rfl

@[simp]
lemma toMeasure_equiDirProbMeasure (k : ℕ) (hk : 3 ≤ k) :
    ((equiDirProbMeasure k hk : ProbabilityMeasure ℝ) : Measure ℝ) = equiDirMeasure k := by rfl

/-- The uniform directional distribution `G_unif` on `[0, π)` packaged as a
`ProbabilityMeasure ℝ` (`Triangles_Final.tex:663, 981`). -/
def uniformProbMeasure : ProbabilityMeasure ℝ :=
  ⟨uniformDirectionalMeasure, isProbabilityMeasure_uniformDirectionalMeasure⟩

lemma uniformProbMeasure_def :
    uniformProbMeasure =
      ⟨uniformDirectionalMeasure, isProbabilityMeasure_uniformDirectionalMeasure⟩ := by rfl

@[simp]
lemma toMeasure_uniformProbMeasure :
    ((uniformProbMeasure : ProbabilityMeasure ℝ) : Measure ℝ) = uniformDirectionalMeasure := by
  rfl

/-- Weak convergence `G_k ⇒ G_unif` as `k → ∞` (`Triangles_Final.tex:981`). -/
theorem tendsto_equiDirProbMeasure :
    Tendsto (fun k : ℕ ↦ equiDirProbMeasure (k + 3) (by omega)) atTop (𝓝 uniformProbMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous f.continuous.continuousOn)
    (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.pi / δ)
  refine ⟨N, fun k hk ↦ ?_⟩
  let m : ℕ := k + 3
  have hm_pos : (0 : ℝ) < (m : ℝ) := by dsimp only [m]; positivity
  have hm_lt : Real.pi / (m : ℝ) < δ := by
    rw [div_lt_iff₀ hm_pos]
    have hN' : Real.pi < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
    have hk' : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hm_cast : (m : ℝ) = (k : ℝ) + 3 := by dsimp only [m]; push_cast; ring
    nlinarith
  let a : ℕ → ℝ := fun ℓ ↦ (ℓ : ℝ) * Real.pi / (m : ℝ)
  have hint_unif : (∫ x, f x ∂uniformProbMeasure) =
      (1 / Real.pi) * ∑ ℓ ∈ Finset.range m, ∫ x in a ℓ..a (ℓ + 1), f x := by
    rw [toMeasure_uniformProbMeasure]
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := m)
      (fun ℓ _ ↦ f.continuous.intervalIntegrable (μ := volume) (a ℓ) (a (ℓ + 1)))
    have ha0 : a 0 = 0 := by simp [a]
    have ham : a m = Real.pi := by dsimp only [a]; field_simp [hm_pos.ne']
    rw [ha0, ham] at hadj
    rw [uniformDirectionalMeasure_def, integral_smul_measure,
      ENNReal.toReal_ofReal (one_div_nonneg.mpr Real.pi_pos.le), smul_eq_mul,
      integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le Real.pi_pos.le, ← hadj]
  have hdiff :
      (∫ x, f x ∂(equiDirProbMeasure m (by omega))) - (∫ x, f x ∂uniformProbMeasure) =
        (1 / Real.pi) * ∑ ℓ ∈ Finset.range m, ∫ x in a ℓ..a (ℓ + 1), (f (a ℓ) - f x) := by
    rw [toMeasure_equiDirProbMeasure, integral_equiDirMeasure m (by omega) f, hint_unif]
    have hconst : (1 / (m : ℝ)) * ∑ ℓ ∈ Finset.range m, f (a ℓ) =
        (1 / Real.pi) * ∑ ℓ ∈ Finset.range m, ∫ x in a ℓ..a (ℓ + 1), f (a ℓ) := by
      have hterm : ∀ ℓ ∈ Finset.range m,
          (∫ x in a ℓ..a (ℓ + 1), f (a ℓ)) = (Real.pi / (m : ℝ)) * f (a ℓ) := by
        intro ℓ _; rw [intervalIntegral.integral_const, smul_eq_mul]
        congr 1; dsimp only [a]; push_cast; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; field_simp [Real.pi_pos.ne', hm_pos.ne']
    rw [hconst, ← mul_sub, ← Finset.sum_sub_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun ℓ _ ↦
      (intervalIntegral.integral_sub
        (continuous_const.intervalIntegrable _ _) (f.continuous.intervalIntegrable _ _)).symm)
  rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
  have hsum_le : |∑ ℓ ∈ Finset.range m, ∫ x in a ℓ..a (ℓ + 1), (f (a ℓ) - f x)| ≤
      ∑ ℓ ∈ Finset.range m, (ε / 2) * (Real.pi / (m : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ hℓ ↦ ?_)
    rw [Finset.mem_range] at hℓ
    have hale : a ℓ ≤ a (ℓ + 1) := by dsimp only [a]; gcongr; exact Nat.le_succ ℓ
    have hstep : a (ℓ + 1) - a ℓ = Real.pi / (m : ℝ) := by dsimp only [a]; push_cast; ring
    have hbound : ∀ x ∈ uIcc (a ℓ) (a (ℓ + 1)), ‖f (a ℓ) - f x‖ ≤ ε / 2 := by
      intro x hx; rw [uIcc_of_le hale] at hx; rw [Real.norm_eq_abs, ← Real.dist_eq]
      have ha_mem : a ℓ ∈ Icc (0 : ℝ) Real.pi := by
        refine ⟨by dsimp only [a]; positivity, ?_⟩
        dsimp only [a]; rw [div_le_iff₀ hm_pos]
        have hℓm : (ℓ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hℓ.le
        nlinarith [Real.pi_pos]
      have hx_mem : x ∈ Icc (0 : ℝ) Real.pi := by
        refine ⟨le_trans ha_mem.1 hx.1, hx.2.trans ?_⟩
        dsimp only [a]; rw [div_le_iff₀ hm_pos]
        have hℓm : ((ℓ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hℓ
        nlinarith [Real.pi_pos]
      have hdist : dist (a ℓ) x < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.1)]
        linarith [hx.2, hstep]
      exact (hunif (a ℓ) ha_mem x hx_mem hdist).le
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const
      (fun x hx ↦ hbound x (uIoc_subset_uIcc hx))
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hale), hstep] at hint_le
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
  calc
    (1 / Real.pi) * |∑ ℓ ∈ Finset.range m, ∫ x in a ℓ..a (ℓ + 1), (f (a ℓ) - f x)|
      ≤ (1 / Real.pi) * ((m : ℝ) * ((ε / 2) * (Real.pi / (m : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ε / 2 := by field_simp [Real.pi_pos.ne', hm_pos.ne']
    _ < ε := half_lt_self hε

/-! ### Repaired integrand `\eqref{eq:Functionfk}`, boundedness, and a.e. continuity -/

/-- Repaired normalized integrand
`T(ϕ₀, ϕ₁, ϕ₂) 𝟙_{0 ≤ ϕ₀ < π - ϕ₁, 0 < ϕ₁ < ϕ₂ < π}` used in the weak-convergence proof of
Miles' theorem (`\eqref{eq:Functionfk}`, `Triangles_Final.tex:991-996`). Compared to the printed
expression in `\eqref{eq:Functionfk}`, the spurious numerator factor `sin(ϕ₀ - ϕ₁)` is removed
and `sin(ϕ₁ - ϕ₂)` is negated in both numerator and denominator so that integrating out `ϕ₀`
yields `\eqref{eq:p3GkRepresentation}`. -/
def milesIntegrand (p : ℝ × ℝ × ℝ) : ℝ :=
  if 0 ≤ p.1 ∧ 0 < p.2.1 ∧ p.2.2 < Real.pi ∧ p.1 < Real.pi - p.2.1 ∧ p.2.1 < p.2.2 then
    (Real.sin p.2.1 * Real.sin p.2.2 * (-Real.sin (p.2.1 - p.2.2))) /
      (Real.sin p.2.1 + Real.sin p.2.2 - Real.sin (p.2.1 - p.2.2))
  else 0

lemma milesIntegrand_def :
    milesIntegrand = fun p : ℝ × ℝ × ℝ ↦
      if 0 ≤ p.1 ∧ 0 < p.2.1 ∧ p.2.2 < Real.pi ∧ p.1 < Real.pi - p.2.1 ∧ p.2.1 < p.2.2 then
        (Real.sin p.2.1 * Real.sin p.2.2 * (-Real.sin (p.2.1 - p.2.2))) /
          (Real.sin p.2.1 + Real.sin p.2.2 - Real.sin (p.2.1 - p.2.2))
      else 0 := by rfl

@[simp]
lemma milesIntegrand_apply (p : ℝ × ℝ × ℝ) :
    milesIntegrand p =
      if 0 ≤ p.1 ∧ 0 < p.2.1 ∧ p.2.2 < Real.pi ∧ p.1 < Real.pi - p.2.1 ∧ p.2.1 < p.2.2 then
        (Real.sin p.2.1 * Real.sin p.2.2 * (-Real.sin (p.2.1 - p.2.2))) /
          (Real.sin p.2.1 + Real.sin p.2.2 - Real.sin (p.2.1 - p.2.2))
      else 0 := by rfl

/-- `milesIntegrand` takes values in `[0, 1]` everywhere on `ℝ × ℝ × ℝ`. -/
theorem milesIntegrand_mem_Icc (p : ℝ × ℝ × ℝ) :
    0 ≤ milesIntegrand p ∧ milesIntegrand p ≤ 1 := by
  rw [milesIntegrand_apply]
  split_ifs with h
  · rcases h with ⟨_, h1, h2, _, h12⟩
    have ha : 0 < Real.sin p.2.1 := Real.sin_pos_of_pos_of_lt_pi h1 (by linarith)
    have hb : 0 < Real.sin p.2.2 := Real.sin_pos_of_pos_of_lt_pi (by linarith) h2
    have hc : 0 < -Real.sin (p.2.1 - p.2.2) := by
      have hp : 0 < Real.sin (p.2.2 - p.2.1) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hn : Real.sin (p.2.1 - p.2.2) = -Real.sin (p.2.2 - p.2.1) := by
        rw [← Real.sin_neg]; ring_nf
      linarith
    have hden : 0 < Real.sin p.2.1 + Real.sin p.2.2 - Real.sin (p.2.1 - p.2.2) := by linarith
    have hab : Real.sin p.2.1 * Real.sin p.2.2 ≤ 1 :=
      ((mul_le_mul_of_nonneg_left (Real.sin_le_one p.2.2) ha.le).trans_eq (mul_one _)).trans
        (Real.sin_le_one p.2.1)
    have habc := mul_le_mul_of_nonneg_right hab hc.le; rw [one_mul] at habc
    refine ⟨div_nonneg (by positivity) hden.le, (div_le_one hden).mpr (by linarith)⟩
  · exact ⟨le_rfl, zero_le_one⟩

private lemma measurableSet_milesIntegrand_support :
    MeasurableSet {p : ℝ × ℝ × ℝ |
      0 ≤ p.1 ∧ 0 < p.2.1 ∧ p.2.2 < Real.pi ∧ p.1 < Real.pi - p.2.1 ∧ p.2.1 < p.2.2} :=
  (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
      ((measurableSet_lt (measurable_snd.comp measurable_snd) measurable_const).inter
        ((measurableSet_lt measurable_fst
          (measurable_const.sub (measurable_fst.comp measurable_snd))).inter
          (measurableSet_lt (measurable_fst.comp measurable_snd)
            (measurable_snd.comp measurable_snd)))))

/-- `milesIntegrand` is Borel measurable on `ℝ × ℝ × ℝ`. -/
theorem measurable_milesIntegrand : Measurable milesIntegrand := by
  rw [milesIntegrand_def]
  refine Measurable.ite measurableSet_milesIntegrand_support ?_ measurable_const
  fun_prop

private lemma uniformDirectionalMeasure_singleton_zero (c : ℝ) :
    uniformDirectionalMeasure {c} = 0 := by
  rw [uniformDirectionalMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply (measurableSet_singleton c),
    measure_mono_null inter_subset_left Real.volume_singleton, mul_zero]

/-- `milesIntegrand` is continuous `(G_unif ⊗ G_unif ⊗ G_unif)`-almost everywhere on
`ℝ × ℝ × ℝ` (`Triangles_Final.tex:1012`). -/
theorem ae_continuousAt_milesIntegrand :
    ∀ᵐ p ∂(uniformProbMeasure.prod (uniformProbMeasure.prod uniformProbMeasure) :
        Measure (ℝ × ℝ × ℝ)),
      ContinuousAt milesIntegrand p := by
  have : IsProbabilityMeasure uniformDirectionalMeasure :=
    isProbabilityMeasure_uniformDirectionalMeasure
  let u : Measure ℝ := uniformDirectionalMeasure
  let μ₃ : Measure (ℝ × ℝ × ℝ) := u.prod (u.prod u)
  let U : Set (ℝ × ℝ × ℝ) :=
    {p | 0 < p.1 ∧ 0 < p.2.1 ∧ p.2.2 < Real.pi ∧ p.1 < Real.pi - p.2.1 ∧ p.2.1 < p.2.2}
  let V : Set (ℝ × ℝ × ℝ) :=
    {p | ¬ (0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ p.2.2 ≤ Real.pi ∧ p.1 ≤ Real.pi - p.2.1 ∧ p.2.1 ≤ p.2.2)}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
        ((isOpen_lt (continuous_snd.comp continuous_snd) continuous_const).inter
          ((isOpen_lt continuous_fst
            (continuous_const.sub (continuous_fst.comp continuous_snd))).inter
            (isOpen_lt (continuous_fst.comp continuous_snd)
              (continuous_snd.comp continuous_snd)))))
  have hV : IsOpen V :=
    ((isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter
        ((isClosed_le (continuous_snd.comp continuous_snd) continuous_const).inter
          ((isClosed_le continuous_fst
            (continuous_const.sub (continuous_fst.comp continuous_snd))).inter
            (isClosed_le (continuous_fst.comp continuous_snd)
              (continuous_snd.comp continuous_snd)))))).isOpen_compl
  have hcontU : ∀ p ∈ U, ContinuousAt milesIntegrand p := by
    intro p hp
    have heq : milesIntegrand =ᶠ[𝓝 p] fun q : ℝ × ℝ × ℝ ↦
        (Real.sin q.2.1 * Real.sin q.2.2 * (-Real.sin (q.2.1 - q.2.2))) /
          (Real.sin q.2.1 + Real.sin q.2.2 - Real.sin (q.2.1 - q.2.2)) :=
      Filter.Eventually.mono (hU.mem_nhds hp) fun q hq ↦ by
        rw [milesIntegrand_apply, ite_eq_left_iff.mpr fun hnot ↦
          absurd ⟨hq.1.le, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2⟩ hnot]
    refine ContinuousAt.congr ?_ heq.symm
    rcases hp with ⟨_, h1, h2, _, h12⟩
    have ha : 0 < Real.sin p.2.1 := Real.sin_pos_of_pos_of_lt_pi h1 (by linarith)
    have hb : 0 < Real.sin p.2.2 := Real.sin_pos_of_pos_of_lt_pi (by linarith) h2
    have hc : 0 < -Real.sin (p.2.1 - p.2.2) := by
      have hp' : 0 < Real.sin (p.2.2 - p.2.1) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hn : Real.sin (p.2.1 - p.2.2) = -Real.sin (p.2.2 - p.2.1) := by
        rw [← Real.sin_neg]; ring_nf
      linarith
    have hden : Real.sin p.2.1 + Real.sin p.2.2 - Real.sin (p.2.1 - p.2.2) ≠ 0 := by linarith
    fun_prop (disch := assumption)
  have hcontV : ∀ p ∈ V, ContinuousAt milesIntegrand p := by
    intro p hp
    have heq : milesIntegrand =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) :=
      Filter.Eventually.mono (hV.mem_nhds hp) fun q hq ↦ by
        have hnot : ¬ (0 ≤ q.1 ∧ 0 < q.2.1 ∧ q.2.2 < Real.pi ∧
            q.1 < Real.pi - q.2.1 ∧ q.2.1 < q.2.2) :=
          fun h ↦ hq ⟨h.1, h.2.1.le, h.2.2.1.le, h.2.2.2.1.le, h.2.2.2.2.le⟩
        rw [milesIntegrand_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    exact continuousAt_const.congr heq.symm
  have hnull_yz : ∀ {S : Set (ℝ × ℝ)}, MeasurableSet S → (u.prod u) S = 0 →
      μ₃ {p : ℝ × ℝ × ℝ | p.2 ∈ S} = 0 := by
    intro S hS h0
    change (u.prod (u.prod u)) (Prod.snd ⁻¹' S) = 0
    rw [Measure.prod_apply (hS.preimage measurable_snd)]
    exact lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun _ ↦ h0)
  have hnull0 : μ₃ {p : ℝ × ℝ × ℝ | p.1 = 0} = 0 := by
    have hset : {p : ℝ × ℝ × ℝ | p.1 = 0} = ({0} : Set ℝ) ×ˢ univ := by ext p; simp
    rw [hset]; dsimp only [μ₃]; rw [Measure.prod_prod, uniformDirectionalMeasure_singleton_zero,
      zero_mul]
  have hnull1 : μ₃ {p : ℝ × ℝ × ℝ | p.2.1 = 0} = 0 := by
    refine hnull_yz (measurableSet_eq_fun measurable_fst measurable_const) ?_
    have hset : {yz : ℝ × ℝ | yz.1 = 0} = ({0} : Set ℝ) ×ˢ univ := by ext yz; simp
    rw [hset, Measure.prod_prod, uniformDirectionalMeasure_singleton_zero, zero_mul]
  have hnull2 : μ₃ {p : ℝ × ℝ × ℝ | p.2.2 = Real.pi} = 0 := by
    refine hnull_yz (measurableSet_eq_fun measurable_snd measurable_const) ?_
    have hset : {yz : ℝ × ℝ | yz.2 = Real.pi} = univ ×ˢ ({Real.pi} : Set ℝ) := by ext yz; simp
    rw [hset, Measure.prod_prod, uniformDirectionalMeasure_singleton_zero, mul_zero]
  have hnull3 : μ₃ {p : ℝ × ℝ × ℝ | p.1 = Real.pi - p.2.1} = 0 := by
    have hm : MeasurableSet {p : ℝ × ℝ × ℝ | p.1 = Real.pi - p.2.1} :=
      measurableSet_eq_fun measurable_fst
        (measurable_const.sub (measurable_fst.comp measurable_snd))
    dsimp only [μ₃]; rw [Measure.prod_apply_symm hm]
    refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun yz ↦ ?_)
    have hset : (fun x : ℝ ↦ (x, yz)) ⁻¹' {p : ℝ × ℝ × ℝ | p.1 = Real.pi - p.2.1} =
        {Real.pi - yz.1} := by ext x; simp
    dsimp only; rw [hset]; exact uniformDirectionalMeasure_singleton_zero (Real.pi - yz.1)
  have hnull4 : μ₃ {p : ℝ × ℝ × ℝ | p.2.2 = p.2.1} = 0 := by
    refine hnull_yz (measurableSet_eq_fun measurable_snd measurable_fst) ?_
    rw [Measure.prod_apply (measurableSet_eq_fun measurable_snd measurable_fst)]
    refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun y ↦ ?_)
    have hset : Prod.mk y ⁻¹' {yz : ℝ × ℝ | yz.2 = yz.1} = {y} := by ext z; simp
    dsimp only; rw [hset]; exact uniformDirectionalMeasure_singleton_zero y
  have hsub : {p : ℝ × ℝ × ℝ | ¬ ContinuousAt milesIntegrand p} ⊆
      {p | p.1 = 0} ∪ {p | p.2.1 = 0} ∪ {p | p.2.2 = Real.pi} ∪ {p | p.1 = Real.pi - p.2.1} ∪
        {p | p.2.2 = p.2.1} := by
    intro p hp
    have hnotU : p ∉ U := fun h ↦ hp (hcontU p h)
    have hnotV : p ∉ V := fun h ↦ hp (hcontV p h)
    dsimp only [V, U, mem_ofPred_eq] at hnotV hnotU; rw [not_not] at hnotV
    rcases hnotV with ⟨h0, h1, h2, h3, h4⟩
    by_cases e0 : p.1 = 0
    · exact Or.inl (Or.inl (Or.inl (Or.inl e0)))
    · by_cases e1 : p.2.1 = 0
      · exact Or.inl (Or.inl (Or.inl (Or.inr e1)))
      · by_cases e2 : p.2.2 = Real.pi
        · exact Or.inl (Or.inl (Or.inr e2))
        · by_cases e3 : p.1 = Real.pi - p.2.1
          · exact Or.inl (Or.inr e3)
          · exact Or.inr (le_antisymm (not_lt.mp fun hlt ↦ hnotU
              ⟨lt_of_le_of_ne h0 (Ne.symm e0), lt_of_le_of_ne h1 (Ne.symm e1),
                lt_of_le_of_ne h2 e2, lt_of_le_of_ne h3 e3, hlt⟩) h4)
  rw [ae_iff]
  rw [ProbabilityMeasure.toMeasure_prod, ProbabilityMeasure.toMeasure_prod,
    toMeasure_uniformProbMeasure]
  change μ₃ {p : ℝ × ℝ × ℝ | ¬ ContinuousAt milesIntegrand p} = 0
  exact measure_mono_null hsub (measure_union_null (measure_union_null (measure_union_null
    (measure_union_null hnull0 hnull1) hnull2) hnull3) hnull4)

/-! ### Continuous mapping and product-integral representation -/

private lemma integrable_milesIntegrand_of_isProbabilityMeasure
    {ν : Measure ℝ} [IsProbabilityMeasure ν] :
    Integrable milesIntegrand (ν.prod (ν.prod ν)) := by
  refine Integrable.of_bound measurable_milesIntegrand.aestronglyMeasurable 1 ?_
  filter_upwards with p; rcases milesIntegrand_mem_Icc p with ⟨h0, _⟩
  rwa [Real.norm_eq_abs, abs_of_nonneg h0]

/-- Representation of `p_3(G_k)` (`k ≥ 3`) as a 3-fold product integral against
`G_k ⊗ G_k ⊗ G_k` (`\eqref{eq:Functionfk}`, `Triangles_Final.tex:987-996`). -/
theorem triangleProb_equiDir_eq_prod_integral (k : ℕ) (hk : 3 ≤ k) :
    triangleProb (equiDirMeasure k) =
      4 * (k : ℝ) ^ 2 * (Real.tan (Real.pi / (2 * (k : ℝ)))) ^ 2 *
        ∫ p, milesIntegrand p
          ∂((equiDirProbMeasure k hk).prod
            ((equiDirProbMeasure k hk).prod (equiDirProbMeasure k hk))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have : IsProbabilityMeasure (equiDirMeasure k) := isProbabilityMeasure_equiDirMeasure k hk
  let ν : Measure ℝ := equiDirMeasure k
  let T : ℕ → ℕ → ℝ := fun a b ↦
    (Real.sin ((a : ℝ) * Real.pi / (k : ℝ)) * Real.sin ((b : ℝ) * Real.pi / (k : ℝ)) *
      Real.sin (((a + b : ℕ) : ℝ) * Real.pi / (k : ℝ))) /
    (Real.sin ((a : ℝ) * Real.pi / (k : ℝ)) + Real.sin ((b : ℝ) * Real.pi / (k : ℝ)) +
      Real.sin (((a + b : ℕ) : ℝ) * Real.pi / (k : ℝ)))
  have hprod_eq :
      ∫ p, milesIntegrand p ∂(ν.prod (ν.prod ν)) =
        (1 / (k : ℝ) ^ 3) * ∑ i ∈ Finset.Icc 1 (k - 2), ((k - i : ℕ) : ℝ) *
          ∑ j ∈ Finset.Icc 1 (k - i - 1), T i j := by
    rw [integral_prod _ integrable_milesIntegrand_of_isProbabilityMeasure]
    let F₀ : ℝ → ℝ := fun ϕ₀ ↦ (1 / (k : ℝ) ^ 2) * ∑ i ∈ Finset.range k, ∑ r ∈ Finset.range k,
      milesIntegrand (ϕ₀, (i : ℝ) * Real.pi / (k : ℝ), (r : ℝ) * Real.pi / (k : ℝ))
    have hinner : ∀ ϕ₀ : ℝ, (∫ yz, milesIntegrand (ϕ₀, yz) ∂(ν.prod ν)) = F₀ ϕ₀ := by
      intro ϕ₀
      have hint2 : Integrable (fun yz : ℝ × ℝ ↦ milesIntegrand (ϕ₀, yz)) (ν.prod ν) :=
        Integrable.of_bound
          (measurable_milesIntegrand.comp
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          1 (Filter.Eventually.of_forall fun yz ↦ by
            rcases milesIntegrand_mem_Icc (ϕ₀, yz) with ⟨h0, _⟩
            rwa [Real.norm_eq_abs, abs_of_nonneg h0])
      rw [integral_prod _ hint2]
      have h3 : ∀ ϕ₁ : ℝ, (∫ ϕ₂, milesIntegrand (ϕ₀, ϕ₁, ϕ₂) ∂ν) =
          (1 / (k : ℝ)) *
            ∑ r ∈ Finset.range k, milesIntegrand (ϕ₀, ϕ₁, (r : ℝ) * Real.pi / (k : ℝ)) :=
        fun ϕ₁ ↦ integral_equiDirMeasure k hk _
      simp_rw [h3, integral_const_mul]
      change (1 / (k : ℝ)) *
        (∫ ϕ₁, (∑ r ∈ Finset.range k,
          milesIntegrand (ϕ₀, ϕ₁, (r : ℝ) * Real.pi / (k : ℝ))) ∂ν) = F₀ ϕ₀
      rw [integral_equiDirMeasure k hk]; dsimp only [F₀]; ring
    simp_rw [hinner]
    change (∫ ϕ₀, F₀ ϕ₀ ∂equiDirMeasure k) = _
    rw [integral_equiDirMeasure k hk F₀]; dsimp only [F₀]; rw [← Finset.mul_sum, Finset.sum_comm]
    rw [← Finset.sum_subset (s₁ := Finset.Icc 1 (k - 2)) (s₂ := Finset.range k)
      (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega))
      (fun i hi hnot ↦ ?_)]
    · rw [← mul_assoc, show (1 / (k : ℝ)) * (1 / (k : ℝ) ^ 2) = 1 / (k : ℝ) ^ 3 by ring]
      congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      rw [Finset.sum_comm, ← Finset.sum_subset (s₁ := Finset.Ico (i + 1) k) (s₂ := Finset.range k)
        (fun r hr ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hr).2)
        (fun r hr hnot ↦ ?_)]
      · have hbij :
            (∑ r ∈ Finset.Ico (i + 1) k, ∑ m ∈ Finset.range k,
              milesIntegrand
                ((m : ℝ) * Real.pi / (k : ℝ), (i : ℝ) * Real.pi / (k : ℝ),
                  (r : ℝ) * Real.pi / (k : ℝ))) =
              ∑ j ∈ Finset.Icc 1 (k - i - 1), ((k - i : ℕ) : ℝ) * T i j := by
          refine Finset.sum_bij (fun r _ ↦ r - i)
            (fun r hr ↦ Finset.mem_Icc.mpr ⟨by rw [Finset.mem_Ico] at hr; omega,
              by rw [Finset.mem_Ico] at hr; omega⟩)
            (fun r₁ hr₁ r₂ hr₂ h ↦ by rw [Finset.mem_Ico] at hr₁ hr₂; omega)
            (fun j hj ↦ ⟨i + j, Finset.mem_Ico.mpr ⟨by rw [Finset.mem_Icc] at hj; omega,
              by rw [Finset.mem_Icc] at hj; omega⟩, by omega⟩)
            (fun r hr ↦ ?_)
          rw [Finset.mem_Ico] at hr
          have hri : i + (r - i) = r := by omega
          rw [← Finset.sum_subset (s₁ := Finset.range (k - i)) (s₂ := Finset.range k)
            (fun m hm ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hm; omega))
            (fun m hm hnot ↦ ?_)]
          · have hm_congr :
                (∑ m ∈ Finset.range (k - i),
                  milesIntegrand
                    ((m : ℝ) * Real.pi / (k : ℝ), (i : ℝ) * Real.pi / (k : ℝ),
                      (r : ℝ) * Real.pi / (k : ℝ))) =
                  ∑ _m ∈ Finset.range (k - i), T i (r - i) := by
              refine Finset.sum_congr rfl fun m hm ↦ ?_
              rw [Finset.mem_range] at hm
              have hc0 : 0 ≤ (m : ℝ) * Real.pi / (k : ℝ) := by positivity
              have hc1 : 0 < (i : ℝ) * Real.pi / (k : ℝ) := by
                have : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
                positivity
              have hc2 : (r : ℝ) * Real.pi / (k : ℝ) < Real.pi := by
                rw [div_lt_iff₀ hk_pos]
                have : (r : ℝ) < (k : ℝ) := by exact_mod_cast hr.2
                nlinarith [Real.pi_pos]
              have hc3 : (m : ℝ) * Real.pi / (k : ℝ) < Real.pi - (i : ℝ) * Real.pi / (k : ℝ) := by
                rw [lt_sub_iff_add_lt, ← add_div, div_lt_iff₀ hk_pos]
                have : (m : ℝ) + (i : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : m + i < k)
                nlinarith [Real.pi_pos]
              have hc4 : (i : ℝ) * Real.pi / (k : ℝ) < (r : ℝ) * Real.pi / (k : ℝ) := by
                gcongr; exact_mod_cast (by omega : i < r)
              rw [milesIntegrand_apply]; dsimp only [T]
              rw [ite_eq_left_iff.mpr fun hnot' ↦ False.elim (hnot' ⟨hc0, hc1, hc2, hc3, hc4⟩)]
              have hang : (i : ℝ) * Real.pi / (k : ℝ) - (r : ℝ) * Real.pi / (k : ℝ) =
                  -(((r - i : ℕ) : ℝ) * Real.pi / (k : ℝ)) := by
                rw [Nat.cast_sub (by omega)]; ring
              rw [hang, Real.sin_neg, neg_neg, sub_neg_eq_add, hri]; ring
            rw [hm_congr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          · rw [Finset.mem_range] at hm hnot
            have hnotc :
                ¬ ((m : ℝ) * Real.pi / (k : ℝ) < Real.pi - (i : ℝ) * Real.pi / (k : ℝ)) := by
              rw [lt_sub_iff_add_lt, ← add_div, div_lt_iff₀ hk_pos, not_lt]
              have : (k : ℝ) ≤ (m : ℝ) + (i : ℝ) := by exact_mod_cast (by omega : k ≤ m + i)
              nlinarith [Real.pi_pos]
            rw [milesIntegrand_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hnotc h.2.2.2.1)]
        rw [hbij, ← Finset.mul_sum]
      · rw [Finset.mem_range] at hr; rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hnot
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        have hnotc : ¬ ((i : ℝ) * Real.pi / (k : ℝ) < (r : ℝ) * Real.pi / (k : ℝ)) := by
          rw [not_lt]; gcongr; exact_mod_cast (by omega : r ≤ i)
        rw [milesIntegrand_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hnotc h.2.2.2.2)]
    · rw [Finset.mem_range] at hi; rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnot
      refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rcases hnot with hi0 | hhi
      · have hi0' : i = 0 := by omega
        subst hi0'; simp
      · have hnotc :
            ¬ ((m : ℝ) * Real.pi / (k : ℝ) < Real.pi - (i : ℝ) * Real.pi / (k : ℝ) ∧
                (i : ℝ) * Real.pi / (k : ℝ) < (r : ℝ) * Real.pi / (k : ℝ)) := by
          rintro ⟨_, hir⟩; rw [div_lt_div_iff₀ hk_pos hk_pos] at hir
          have : (r : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : r ≤ i)
          nlinarith [mul_pos Real.pi_pos hk_pos]
        rw [milesIntegrand_apply,
          ite_eq_right_iff.mpr fun h ↦ False.elim (hnotc ⟨h.2.2.2.1, h.2.2.2.2⟩)]
  rw [ProbabilityMeasure.toMeasure_prod, ProbabilityMeasure.toMeasure_prod,
    toMeasure_equiDirProbMeasure]
  change triangleProb (equiDirMeasure k) =
    4 * (k : ℝ) ^ 2 * (Real.tan (Real.pi / (2 * (k : ℝ)))) ^ 2 *
      ∫ p, milesIntegrand p ∂(ν.prod (ν.prod ν))
  rw [triangleProb_equiDir k hk, hprod_eq]; dsimp only [T]; field_simp [hk_pos.ne']

/-- Weak convergence `∫ milesIntegrand d(G_{k+3}^{⊗ 3}) → ∫ milesIntegrand d(G_unif^{⊗ 3})`
via `ProbabilityMeasure.continuous_prod` and the Mann–Wald–Rubin almost-sure continuous mapping
theorem (`Triangles_Final.tex:985, 1007-1012`). -/
theorem tendsto_integral_milesIntegrand :
    Tendsto
      (fun k : ℕ ↦
        ∫ p, milesIntegrand p
          ∂((equiDirProbMeasure (k + 3) (by omega)).prod
            ((equiDirProbMeasure (k + 3) (by omega)).prod
              (equiDirProbMeasure (k + 3) (by omega)))))
      atTop
      (𝓝 (∫ p, milesIntegrand p
        ∂(uniformProbMeasure.prod (uniformProbMeasure.prod uniformProbMeasure)))) := by
  let μk : ℕ → ProbabilityMeasure (ℝ × ℝ × ℝ) := fun k ↦
    (equiDirProbMeasure (k + 3) (by omega)).prod
      ((equiDirProbMeasure (k + 3) (by omega)).prod (equiDirProbMeasure (k + 3) (by omega)))
  let μ : ProbabilityMeasure (ℝ × ℝ × ℝ) :=
    uniformProbMeasure.prod (uniformProbMeasure.prod uniformProbMeasure)
  have hprod : Tendsto μk atTop (𝓝 μ) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      (tendsto_equiDirProbMeasure.prodMk_nhds
        (ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
          (tendsto_equiDirProbMeasure.prodMk_nhds tendsto_equiDirProbMeasure)))
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_measurable_of_ae_continuousAt
    hprod measurable_milesIntegrand ae_continuousAt_milesIntegrand
  let clamp : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨fun x ↦ max 0 (min 1 x), by fun_prop⟩ 1 fun x y ↦ by
      change |max 0 (min 1 x) - max 0 (min 1 y)| ≤ 1
      have h01 : ∀ z : ℝ, 0 ≤ max 0 (min 1 z) ∧ max 0 (min 1 z) ≤ 1 :=
        fun z ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      rw [abs_le]; constructor <;> linarith [h01 x, h01 y]
  have hclamp_eq : ∀ p : ℝ × ℝ × ℝ, clamp (milesIntegrand p) = milesIntegrand p := by
    intro p; rcases milesIntegrand_mem_Icc p with ⟨h0, h1⟩
    change max 0 (min 1 (milesIntegrand p)) = milesIntegrand p
    rw [min_eq_right h1, max_eq_right h0]
  have heval : ∀ ν : ProbabilityMeasure (ℝ × ℝ × ℝ),
      (∫ y, clamp y ∂(ν.map milesIntegrand)) = ∫ p, milesIntegrand p ∂ν := by
    intro ν
    rw [ProbabilityMeasure.toMeasure_map (f := milesIntegrand) ν,
      integral_map measurable_milesIntegrand.aemeasurable clamp.continuous.aestronglyMeasurable]
    simp_rw [hclamp_eq]
  simpa only [heval] using (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hmap) clamp

/-! ### Identification of the limiting integral and Miles' theorem via weak convergence -/

/-- Identification of the limiting 3-fold `G_unif^{⊗ 3}` integral with `isotropicDoubleIntegral`
(`\eqref{eq:IsoInt2}`, `Triangles_Final.tex:983, 1005`). -/
theorem pi_sq_mul_integral_milesIntegrand_eq_double_integral :
    Real.pi ^ 2 *
      ∫ p, milesIntegrand p
        ∂(uniformProbMeasure.prod (uniformProbMeasure.prod uniformProbMeasure)) =
      isotropicDoubleIntegral := by
  have : IsProbabilityMeasure uniformDirectionalMeasure :=
    isProbabilityMeasure_uniformDirectionalMeasure
  let u : Measure ℝ := uniformDirectionalMeasure
  have hint_prod : (∫ p, milesIntegrand p ∂(u.prod (u.prod u))) =
      ∫ ϕ₁, ∫ ϕ₀, ∫ ϕ₂, milesIntegrand (ϕ₀, ϕ₁, ϕ₂) ∂u ∂u ∂u := by
    rw [integral_prod _ integrable_milesIntegrand_of_isProbabilityMeasure,
      integral_integral_swap (f := fun ϕ₀ yz ↦ milesIntegrand (ϕ₀, yz))
        integrable_milesIntegrand_of_isProbabilityMeasure,
      integral_prod]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun ϕ₁ ↦ ?_); dsimp only
      refine (integral_integral_swap (f := fun ϕ₀ ϕ₂ ↦ milesIntegrand (ϕ₀, ϕ₁, ϕ₂))
        (Integrable.of_bound
          (measurable_milesIntegrand.comp
            (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).aestronglyMeasurable
          1 (Filter.Eventually.of_forall fun q ↦ ?_))).symm
      change |milesIntegrand (q.1, ϕ₁, q.2)| ≤ 1
      rcases milesIntegrand_mem_Icc (q.1, ϕ₁, q.2) with ⟨h0, _⟩; rwa [abs_of_nonneg h0]
    · refine Integrable.of_bound
        ((measurable_milesIntegrand.comp
          (measurable_snd.prodMk measurable_fst)).stronglyMeasurable.integral_prod_right'
          ).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun yz ↦ ?_)
      change |∫ ϕ₀, milesIntegrand (ϕ₀, yz) ∂u| ≤ 1
      refine abs_integral_le_integral_abs.trans ?_
      have hle1 : (∫ ϕ₀, |milesIntegrand (ϕ₀, yz)| ∂u) ≤ ∫ _ : ℝ, (1 : ℝ) ∂u := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (integrable_const 1) (Filter.Eventually.of_forall fun ϕ₀ ↦ ?_)
        change |milesIntegrand (ϕ₀, yz)| ≤ 1
        rcases milesIntegrand_mem_Icc (ϕ₀, yz) with ⟨h0, _⟩; rwa [abs_of_nonneg h0]
      simpa using hle1
  have houter :
      (∫ ϕ₁, ∫ ϕ₀, ∫ ϕ₂, milesIntegrand (ϕ₀, ϕ₁, ϕ₂) ∂u ∂u ∂u) =
        (1 / Real.pi ^ 2) *
          ∫ ϕ₁ in Ioo 0 Real.pi,
            ((Real.pi - ϕ₁) / Real.pi) *
              ∫ ϕ₂ in Ioo (ϕ₁ - Real.pi) 0,
                (Real.sin ϕ₁ * Real.sin ϕ₂ * Real.sin (ϕ₁ - ϕ₂)) /
                  (Real.sin ϕ₂ - Real.sin ϕ₁ - Real.sin (ϕ₁ - ϕ₂)) := by
    dsimp only [u]
    rw [uniformDirectionalMeasure_def, integral_smul_measure,
      ENNReal.toReal_ofReal (one_div_nonneg.mpr Real.pi_pos.le), smul_eq_mul,
      integral_Ico_eq_integral_Ioo]
    conv_rhs => rw [sq, ← one_div_mul_one_div, mul_assoc, ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun ϕ₁ hϕ₁ ↦ ?_
    let g : ℝ → ℝ := fun ϕ₂ ↦
      (Real.sin ϕ₁ * Real.sin ϕ₂ * (-Real.sin (ϕ₁ - ϕ₂))) /
        (Real.sin ϕ₁ + Real.sin ϕ₂ - Real.sin (ϕ₁ - ϕ₂))
    have hϕ₂_int : ∀ ϕ₀ : ℝ,
        (∫ ϕ₂, milesIntegrand (ϕ₀, ϕ₁, ϕ₂) ∂uniformDirectionalMeasure) =
          (Ico 0 (Real.pi - ϕ₁)).indicator
            (fun _ ↦ (1 / Real.pi) * ∫ ϕ₂ in Ioo ϕ₁ Real.pi, g ϕ₂) ϕ₀ := by
      intro ϕ₀; by_cases h0 : ϕ₀ ∈ Ico 0 (Real.pi - ϕ₁)
      · rw [indicator_of_mem h0, uniformDirectionalMeasure_def, integral_smul_measure,
          ENNReal.toReal_ofReal (one_div_nonneg.mpr Real.pi_pos.le), smul_eq_mul,
          integral_Ico_eq_integral_Ioo]
        congr 1
        have hsub : Ioo ϕ₁ Real.pi ⊆ Ioo 0 Real.pi := Ioo_subset_Ioo_left hϕ₁.1.le
        conv_rhs => rw [← inter_eq_right.mpr hsub,
          ← setIntegral_indicator (measurableSet_Ioo : MeasurableSet (Ioo ϕ₁ Real.pi))]
        refine setIntegral_congr_fun measurableSet_Ioo fun ϕ₂ hϕ₂ ↦ ?_
        by_cases h12 : ϕ₁ < ϕ₂
        · rw [indicator_of_mem (s := Ioo ϕ₁ Real.pi) ⟨h12, hϕ₂.2⟩, milesIntegrand_apply]
          simp [g, h0.1, h0.2, hϕ₁.1, hϕ₂.2, h12]
        · rw [indicator_of_notMem (s := Ioo ϕ₁ Real.pi) (fun hm ↦ h12 hm.1), milesIntegrand_apply]
          exact ite_eq_right_iff.mpr fun h ↦ False.elim (h12 h.2.2.2.2)
      · rw [indicator_of_notMem (s := Ico 0 (Real.pi - ϕ₁)) h0]
        exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ϕ₂ ↦ by
          rw [Pi.zero_apply]; dsimp only; rw [milesIntegrand_apply]
          exact ite_eq_right_iff.mpr fun h ↦ False.elim (h0 ⟨h.1, h.2.2.2.1⟩))
    simp_rw [← uniformDirectionalMeasure_def, hϕ₂_int]
    rw [uniformDirectionalMeasure_def, integral_smul_measure,
      ENNReal.toReal_ofReal (one_div_nonneg.mpr Real.pi_pos.le), smul_eq_mul,
      integral_Ico_eq_integral_Ioo, setIntegral_indicator measurableSet_Ico]
    have hinter : Ioo 0 Real.pi ∩ Ico 0 (Real.pi - ϕ₁) = Ioo 0 (Real.pi - ϕ₁) := by
      ext x; simp only [mem_inter_iff, mem_Ioo, mem_Ico]
      exact ⟨fun h ↦ ⟨h.1.1, h.2.2⟩, fun h ↦ ⟨⟨h.1, by linarith [hϕ₁.1]⟩, h.1.le, h.2⟩⟩
    rw [hinter, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal (by linarith [hϕ₁.2]), ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hϕ₁.2.le]
    have hshift := intervalIntegral.integral_comp_add_right g Real.pi (a := ϕ₁ - Real.pi) (b := 0)
    rw [sub_add_cancel, zero_add] at hshift
    rw [← hshift, intervalIntegral.integral_of_le (by linarith [hϕ₁.2]),
      integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo (fun ϕ₂ _ ↦ ?_)]
    · ring
    · dsimp only [g]
      have hang : ϕ₁ - (ϕ₂ + Real.pi) = (ϕ₁ - ϕ₂) - Real.pi := by ring
      have hden_eq : Real.sin ϕ₁ + -Real.sin ϕ₂ - -Real.sin (ϕ₁ - ϕ₂) =
          -(Real.sin ϕ₂ - Real.sin ϕ₁ - Real.sin (ϕ₁ - ϕ₂)) := by ring
      rw [Real.sin_add_pi, hang, Real.sin_sub_pi, hden_eq, div_neg, ← neg_div]; ring
  rw [ProbabilityMeasure.toMeasure_prod, ProbabilityMeasure.toMeasure_prod,
    toMeasure_uniformProbMeasure]
  change Real.pi ^ 2 * ∫ p, milesIntegrand p ∂(u.prod (u.prod u)) = isotropicDoubleIntegral
  rw [hint_prod, houter, isotropicDoubleIntegral_def]; field_simp [Real.pi_pos.ne']

/-- Weak-convergence limit `p_3(G_{k+3}) → 2 - π² / 6` as `k → ∞` (`Triangles_Final.tex:983,
1002-1006`), obtained from `triangleProb_equiDir_eq_prod_integral`,
`tendsto_four_mul_sq_mul_tan_sq`, `tendsto_integral_milesIntegrand`,
`pi_sq_mul_integral_milesIntegrand_eq_double_integral`, and `isotropic_outer_integral_eval`
without invoking `miles_triangleProb_uniform`. -/
theorem tendsto_triangleProb_equiDir_via_weak_convergence :
    Tendsto (fun k : ℕ ↦ triangleProb (equiDirMeasure (k + 3))) atTop
      (𝓝 (2 - Real.pi ^ 2 / 6)) := by
  have hprod :
      Tendsto
        (fun k : ℕ ↦
          4 * ((k + 3 : ℕ) : ℝ) ^ 2 *
            (Real.tan (Real.pi / (2 * ((k + 3 : ℕ) : ℝ)))) ^ 2 *
            ∫ p, milesIntegrand p
              ∂((equiDirProbMeasure (k + 3) (by omega)).prod
                ((equiDirProbMeasure (k + 3) (by omega)).prod
                  (equiDirProbMeasure (k + 3) (by omega)))))
        atTop
        (𝓝 (Real.pi ^ 2 *
          ∫ p, milesIntegrand p
            ∂(uniformProbMeasure.prod (uniformProbMeasure.prod uniformProbMeasure)))) :=
    (tendsto_four_mul_sq_mul_tan_sq.comp (tendsto_add_atTop_nat 3)).mul
      tendsto_integral_milesIntegrand
  rw [pi_sq_mul_integral_milesIntegrand_eq_double_integral,
    isotropic_outer_integral_eval] at hprod
  exact hprod.congr fun k ↦ (triangleProb_equiDir_eq_prod_integral (k + 3) (by omega)).symm

/-- Alternative derivation of Miles' theorem `p_3(G_unif) = 2 - π² / 6` via weak convergence
`G_k ⊗ G_k ⊗ G_k ⇒ G_unif^{⊗ 3}` (`\label{sec:alt_miles}`, `Triangles_Final.tex:983`),
combining `tendsto_triangleProb_equiDir` with `tendsto_triangleProb_equiDir_via_weak_convergence`
without invoking `miles_triangleProb_uniform`. -/
theorem miles_triangleProb_uniform_via_weak_convergence :
    triangleProb uniformDirectionalMeasure = 2 - Real.pi ^ 2 / 6 :=
  tendsto_nhds_unique (tendsto_triangleProb_equiDir.comp (tendsto_add_atTop_nat 3))
    tendsto_triangleProb_equiDir_via_weak_convergence

end Papers.arxiv_2209_14121
