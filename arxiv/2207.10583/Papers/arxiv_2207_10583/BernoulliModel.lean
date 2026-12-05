module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrique Miralles-Dolz, Ander Gray, Edoardo
   Patelli, Scott Ferson, "Correlated Boolean Operators for Uncertainty Logic",
   arXiv:2207.10583, https://arxiv.org/abs/2207.10583, DOI:
   https://doi.org/10.1007/978-3-031-08971-8_64. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Dependence.Correlation
public import Papers.arxiv_2207_10583.CorrelatedAnd

import Mathlib.Tactic

/-!
# Bivariate Bernoulli Distributions, Pearson Correlation, and Complement Laws

Formalizes the probabilistic interpretation of `corrAnd` from Sections 1–3 of Miralles-Dolz,
Gray, Patelli, and Ferson (arXiv:2207.10583):
* Construction of the bivariate Bernoulli probability measure `corrBernoulliMeasure ρ u v` on
  `Bool × Bool` with marginals `u, v ∈ [0, 1]` and joint cells
  `(C_ρ(u, v), C_{-ρ}(u, 1-v), C_{-ρ}(1-u, v), C_ρ(1-u, 1-v))`.
* Uniqueness and Pearson-correlation realization (Joe 1997, Lucas 1995): any bivariate Bernoulli
  probability measure is uniquely determined by its marginals and Pearson correlation via
  `lucasModel`, its correlation lies in `[corrLower u v, corrUpper u v]`, and `corrBernoulliMeasure`
  realizes every feasible `ρ` inside `[corrLower u v, corrUpper u v]`.
* Complement correlation reversal laws (`pearsonCorr_one_sub_left`, `pearsonCorr_one_sub_right`,
  `pearsonCorr_one_sub_one_sub`, citing Nelsen 2007) and event-indicator identities.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2207_10583

/-! ### 1. Bivariate Bernoulli Measures on `Bool × Bool` -/

/-- Bivariate Bernoulli measure on `Bool × Bool` with explicit cell weights
`p₁₁` (`(true, true)`), `p₁₀` (`(true, false)`), `p₀₁` (`(false, true)`),
and `p₀₀` (`(false, false)`). -/
def bivariateBernoulliMeasure (p₁₁ p₁₀ p₀₁ p₀₀ : ℝ) : Measure (Bool × Bool) :=
  ENNReal.ofReal p₁₁ • Measure.dirac (true, true) +
  ENNReal.ofReal p₁₀ • Measure.dirac (true, false) +
  ENNReal.ofReal p₀₁ • Measure.dirac (false, true) +
  ENNReal.ofReal p₀₀ • Measure.dirac (false, false)

/-- Definitional unfolding of `bivariateBernoulliMeasure`. -/
theorem bivariateBernoulliMeasure_def (p₁₁ p₁₀ p₀₁ p₀₀ : ℝ) :
    bivariateBernoulliMeasure p₁₁ p₁₀ p₀₁ p₀₀ =
      ENNReal.ofReal p₁₁ • Measure.dirac (true, true) +
      ENNReal.ofReal p₁₀ • Measure.dirac (true, false) +
      ENNReal.ofReal p₀₁ • Measure.dirac (false, true) +
      ENNReal.ofReal p₀₀ • Measure.dirac (false, false) := by rfl

/-- `bivariateBernoulliMeasure` is a probability measure whenever its four cell weights are
nonnegative and sum to `1`. -/
lemma isProbabilityMeasure_bivariateBernoulliMeasure {p₁₁ p₁₀ p₀₁ p₀₀ : ℝ}
    (h11 : 0 ≤ p₁₁) (h10 : 0 ≤ p₁₀) (h01 : 0 ≤ p₀₁) (h00 : 0 ≤ p₀₀)
    (hsum : p₁₁ + p₁₀ + p₀₁ + p₀₀ = 1) :
    IsProbabilityMeasure (bivariateBernoulliMeasure p₁₁ p₁₀ p₀₁ p₀₀) := by
  refine ⟨?_⟩
  simp only [bivariateBernoulliMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (mem_univ _), mul_one]
  rw [← ENNReal.ofReal_add h11 h10, ← ENNReal.ofReal_add (add_nonneg h11 h10) h01,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg h11 h10) h01) h00, hsum, ENNReal.ofReal_one]

/-- Integral against `bivariateBernoulliMeasure`. -/
theorem integral_bivariateBernoulliMeasure {p₁₁ p₁₀ p₀₁ p₀₀ : ℝ}
    (f : Bool × Bool → ℝ) :
    ∫ x, f x ∂(bivariateBernoulliMeasure p₁₁ p₁₀ p₀₁ p₀₀) =
      max p₁₁ 0 * f (true, true) + max p₁₀ 0 * f (true, false) +
      max p₀₁ 0 * f (false, true) + max p₀₀ 0 * f (false, false) := by
  have hint : ∀ (w : ℝ) (pt : Bool × Bool), Integrable f (ENNReal.ofReal w • Measure.dirac pt) :=
    fun w pt ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  simp only [bivariateBernoulliMeasure_def]
  rw [integral_add_measure ((hint p₁₁ _).add_measure (hint p₁₀ _) |>.add_measure (hint p₀₁ _))
      (hint p₀₀ _),
    integral_add_measure ((hint p₁₁ _).add_measure (hint p₁₀ _)) (hint p₀₁ _),
    integral_add_measure (hint p₁₁ _) (hint p₁₀ _),
    integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_ofReal', smul_eq_mul]

/-- The canonical bivariate Bernoulli distribution induced by `corrAnd` with marginals `u, v` and
correlation parameter `ρ` (Section 2 & 3). -/
def corrBernoulliMeasure (ρ u v : ℝ) : Measure (Bool × Bool) :=
  bivariateBernoulliMeasure (corrAnd ρ u v) (corrAnd (-ρ) u (1 - v))
    (corrAnd (-ρ) (1 - u) v) (corrAnd ρ (1 - u) (1 - v))

/-- Definitional unfolding of `corrBernoulliMeasure`. -/
theorem corrBernoulliMeasure_def (ρ u v : ℝ) :
    corrBernoulliMeasure ρ u v =
      bivariateBernoulliMeasure (corrAnd ρ u v) (corrAnd (-ρ) u (1 - v))
        (corrAnd (-ρ) (1 - u) v) (corrAnd ρ (1 - u) (1 - v)) := by rfl

/-- `corrBernoulliMeasure ρ u v` is a probability measure whenever `u, v ∈ [0, 1]`. -/
theorem isProbabilityMeasure_corrBernoulliMeasure (ρ : ℝ) {u v : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (corrBernoulliMeasure ρ u v) := by
  have hu' : 1 - u ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hu.2, sub_le_self 1 hu.1⟩
  have hv' : 1 - v ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hv.2, sub_le_self 1 hv.1⟩
  refine isProbabilityMeasure_bivariateBernoulliMeasure
    (corrAnd_mem_Icc ρ hu hv).1 (corrAnd_mem_Icc (-ρ) hu hv').1
    (corrAnd_mem_Icc (-ρ) hu' hv).1 (corrAnd_mem_Icc ρ hu' hv').1 ?_
  rw [corrAnd_neg_right ρ hu hv, corrAnd_neg_left ρ hu hv, corrAnd_one_sub_one_sub ρ hu hv]
  ring

/-- Cell probabilities and marginals of `corrBernoulliMeasure ρ u v`. -/
theorem corrBernoulliMeasure_cells (ρ : ℝ) {u v : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    ((corrBernoulliMeasure ρ u v).real {(true, true)} = corrAnd ρ u v) ∧
    ((corrBernoulliMeasure ρ u v).real {(true, false)} = corrAnd (-ρ) u (1 - v)) ∧
    ((corrBernoulliMeasure ρ u v).real {(false, true)} = corrAnd (-ρ) (1 - u) v) ∧
    ((corrBernoulliMeasure ρ u v).real {(false, false)} = corrAnd ρ (1 - u) (1 - v)) ∧
    ((corrBernoulliMeasure ρ u v).real {p | p.1 = true} = u) ∧
    ((corrBernoulliMeasure ρ u v).real {p | p.2 = true} = v) := by
  have hu' : 1 - u ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hu.2, sub_le_self 1 hu.1⟩
  have hv' : 1 - v ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hv.2, sub_le_self 1 hv.1⟩
  have h11 := (corrAnd_mem_Icc ρ hu hv).1
  have h10 := (corrAnd_mem_Icc (-ρ) hu hv').1
  have h01 := (corrAnd_mem_Icc (-ρ) hu' hv).1
  have h00 := (corrAnd_mem_Icc ρ hu' hv').1
  have hcell : ∀ (pt : Bool × Bool),
      (corrBernoulliMeasure ρ u v).real {pt} =
        ((if pt = (true, true) then corrAnd ρ u v else 0) +
         (if pt = (true, false) then corrAnd (-ρ) u (1 - v) else 0) +
         (if pt = (false, true) then corrAnd (-ρ) (1 - u) v else 0) +
         (if pt = (false, false) then corrAnd ρ (1 - u) (1 - v) else 0)) := by
    intro pt
    simp only [corrBernoulliMeasure_def, bivariateBernoulliMeasure_def, measureReal_def,
      add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (MeasurableSet.singleton _)]
    have hfin : ∀ w : ℝ, ENNReal.ofReal w ≠ ⊤ := fun _ ↦ ENNReal.ofReal_ne_top
    have hind : ∀ (s : Set (Bool × Bool)) (q : Bool × Bool),
        s.indicator (1 : Bool × Bool → ENNReal) q ≠ ⊤ := fun s q ↦ by
      by_cases hq : q ∈ s <;> simp [hq]
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top (hfin _) (hind _ _), ENNReal.mul_ne_top (hfin _) (hind _ _)⟩,
        ENNReal.mul_ne_top (hfin _) (hind _ _)⟩) (ENNReal.mul_ne_top (hfin _) (hind _ _)),
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top (hfin _) (hind _ _), ENNReal.mul_ne_top (hfin _) (hind _ _)⟩)
        (ENNReal.mul_ne_top (hfin _) (hind _ _)),
      ENNReal.toReal_add (ENNReal.mul_ne_top (hfin _) (hind _ _))
        (ENNReal.mul_ne_top (hfin _) (hind _ _))]
    simp only [ENNReal.toReal_mul, Set.indicator_apply, Set.mem_singleton_iff]
    rcases pt with ⟨a, b⟩; cases a <;> cases b <;>
      simp [ENNReal.toReal_ofReal h11, ENNReal.toReal_ofReal h10,
        ENNReal.toReal_ofReal h01, ENNReal.toReal_ofReal h00]
  have hf1 : ({p : Bool × Bool | p.1 = true} : Set (Bool × Bool)) =
      {(true, true)} ∪ {(true, false)} := by
    ext ⟨a, b⟩; cases a <;> cases b <;> simp
  have hf2 : ({p : Bool × Bool | p.2 = true} : Set (Bool × Bool)) =
      {(true, true)} ∪ {(false, true)} := by
    ext ⟨a, b⟩; cases a <;> cases b <;> simp
  refine ⟨by simpa using hcell (true, true), by simpa using hcell (true, false),
    by simpa using hcell (false, true), by simpa using hcell (false, false), ?_, ?_⟩
  · have : IsProbabilityMeasure (corrBernoulliMeasure ρ u v) :=
      isProbabilityMeasure_corrBernoulliMeasure ρ hu hv
    rw [hf1, measureReal_union (by simp) (MeasurableSet.singleton _)]
    have c1 : (corrBernoulliMeasure ρ u v).real {(true, true)} = corrAnd ρ u v := by
      simpa using hcell (true, true)
    have c2 : (corrBernoulliMeasure ρ u v).real {(true, false)} = corrAnd (-ρ) u (1 - v) := by
      simpa using hcell (true, false)
    rw [c1, c2, corrAnd_neg_right ρ hu hv]; ring
  · have : IsProbabilityMeasure (corrBernoulliMeasure ρ u v) :=
      isProbabilityMeasure_corrBernoulliMeasure ρ hu hv
    rw [hf2, measureReal_union (by simp) (MeasurableSet.singleton _)]
    have c1 : (corrBernoulliMeasure ρ u v).real {(true, true)} = corrAnd ρ u v := by
      simpa using hcell (true, true)
    have c2 : (corrBernoulliMeasure ρ u v).real {(false, true)} = corrAnd (-ρ) (1 - u) v := by
      simpa using hcell (false, true)
    rw [c1, c2, corrAnd_neg_left ρ hu hv]; ring

/-! ### 2. Uniqueness of Bivariate Bernoulli and Pearson Correlation Realization -/

private def boolFstReal (p : Bool × Bool) : ℝ := boolToReal p.1
private def boolSndReal (p : Bool × Bool) : ℝ := boolToReal p.2

private lemma bivariate_bernoulli_moments (π : Measure (Bool × Bool)) [IsProbabilityMeasure π] :
    let u := π.real {p | p.1 = true}
    let v := π.real {p | p.2 = true}
    let p11 := π.real {(true, true)}
    (MemLp boolFstReal 2 π) ∧
    (MemLp boolSndReal 2 π) ∧
    (∫ p, boolFstReal p ∂π = u) ∧
    (∫ p, boolSndReal p ∂π = v) ∧
    (Var[boolFstReal; π] = u * (1 - u)) ∧
    (Var[boolSndReal; π] = v * (1 - v)) ∧
    (cov[boolFstReal, boolSndReal; π] = p11 - u * v) := by
  intro u v p11
  have hmem1 : MemLp boolFstReal 2 π :=
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (.of_forall fun p ↦ by
      simp only [boolFstReal, boolToReal_def]; split_ifs <;> norm_num)
  have hmem2 : MemLp boolSndReal 2 π :=
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (.of_forall fun p ↦ by
      simp only [boolSndReal, boolToReal_def]; split_ifs <;> norm_num)
  have hset1 : ∀ p, boolFstReal p = Set.indicator {p | p.1 = true} 1 p := by
    intro ⟨a, b⟩; cases a <;> simp [boolFstReal]
  have hset2 : ∀ p, boolSndReal p = Set.indicator {p | p.2 = true} 1 p := by
    intro ⟨a, b⟩; cases b <;> simp [boolSndReal]
  have hint1 : ∫ p, boolFstReal p ∂π = u := by
    rw [show (∫ p, boolFstReal p ∂π) = ∫ p, Set.indicator {p | p.1 = true} 1 p ∂π
      from integral_congr_ae (.of_forall hset1),
      integral_indicator_one (MeasurableSet.of_discrete)]
  have hint2 : ∫ p, boolSndReal p ∂π = v := by
    rw [show (∫ p, boolSndReal p ∂π) = ∫ p, Set.indicator {p | p.2 = true} 1 p ∂π
      from integral_congr_ae (.of_forall hset2),
      integral_indicator_one (MeasurableSet.of_discrete)]
  have hsq1 : ∀ p, boolFstReal p ^ 2 = boolFstReal p := fun ⟨a, b⟩ ↦ by
    cases a <;> simp [boolFstReal]
  have hsq2 : ∀ p, boolSndReal p ^ 2 = boolSndReal p := fun ⟨a, b⟩ ↦ by
    cases b <;> simp [boolSndReal]
  have hmul : ∀ p, boolFstReal p * boolSndReal p =
      Set.indicator {(true, true)} 1 p := by
    intro ⟨a, b⟩; cases a <;> cases b <;> simp [boolFstReal, boolSndReal]
  have hvar1 : Var[boolFstReal; π] = u * (1 - u) := by
    rw [variance_eq_sub hmem1, Pi.pow_def]
    simp_rw [hsq1]
    rw [hint1]; ring
  have hvar2 : Var[boolSndReal; π] = v * (1 - v) := by
    rw [variance_eq_sub hmem2, Pi.pow_def]
    simp_rw [hsq2]
    rw [hint2]; ring
  have hcov : cov[boolFstReal, boolSndReal; π] = p11 - u * v := by
    rw [covariance_eq_sub hmem1 hmem2]
    have hmul' : (∫ p, (boolFstReal * boolSndReal) p ∂π) = p11 := by
      rw [show (∫ p, (boolFstReal * boolSndReal) p ∂π) =
          ∫ p, Set.indicator {(true, true)} 1 p ∂π
        from integral_congr_ae (.of_forall fun p ↦ hmul p),
        integral_indicator_one (MeasurableSet.singleton _)]
    rw [hmul', hint1, hint2]
  exact ⟨hmem1, hmem2, hint1, hint2, hvar1, hvar2, hcov⟩

/-- **Joe (1997) / Lucas (1995) uniqueness & Lucas formula**: any probability measure `π` on
`Bool × Bool` with nondegenerate marginals `u, v ∈ (0, 1)` has `pearsonCorr ∈ [corrLower u v,
corrUpper u v]`, satisfies Eq. (2) `π.real {(true, true)} = lucasModel u v ρ`, and equals
`corrBernoulliMeasure ρ u v`. -/
theorem bivariateBernoulli_eq_corrBernoulliMeasure (π : Measure (Bool × Bool))
    [IsProbabilityMeasure π]
    (hu : π.real {p | p.1 = true} ∈ Set.Ioo (0 : ℝ) 1)
    (hv : π.real {p | p.2 = true} ∈ Set.Ioo (0 : ℝ) 1) :
    let u := π.real {p | p.1 = true}
    let v := π.real {p | p.2 = true}
    let ρ := pearsonCorr (fun p ↦ boolToReal p.1) (fun p ↦ boolToReal p.2) π
    (ρ ∈ Set.Icc (corrLower u v) (corrUpper u v)) ∧
    (π.real {(true, true)} = lucasModel u v ρ) ∧
    (π.real {(true, true)} = corrAnd ρ u v) ∧
    (π = corrBernoulliMeasure ρ u v) := by
  intro u v ρ
  obtain ⟨hmem1, hmem2, _, _, hvar1, hvar2, hcov⟩ := bivariate_bernoulli_moments π
  have hs : 0 < √(u * (1 - u) * v * (1 - v)) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos (mul_pos hu.1 (sub_pos.mpr hu.2)) hv.1) (sub_pos.mpr hv.2))
  have hden : √Var[boolFstReal; π] * √Var[boolSndReal; π] = √(u * (1 - u) * v * (1 - v)) := by
    rw [hvar1, hvar2, ← Real.sqrt_mul (mul_nonneg hu.1.le (sub_nonneg.mpr hu.2.le))]
    congr 1; ring
  have hρ_eq : ρ = (π.real {(true, true)} - u * v) / √(u * (1 - u) * v * (1 - v)) := by
    change pearsonCorr boolFstReal boolSndReal π = _
    rw [pearsonCorr_def, hcov, hden]
  have hfr := frechet_event_bounds π (A := {p : Bool × Bool | p.1 = true})
    (MeasurableSet.of_discrete (s := {p : Bool × Bool | p.2 = true}))
  have hinter : ({p : Bool × Bool | p.1 = true} ∩ {p | p.2 = true}) = {(true, true)} := by
    ext ⟨a, b⟩; cases a <;> cases b <;> simp
  rw [hinter] at hfr
  have hmem : ρ ∈ Set.Icc (corrLower u v) (corrUpper u v) := by
    rw [hρ_eq, corrLower_def, corrUpper_def, frechetW_def, frechetM_def]
    exact ⟨div_le_div_of_nonneg_right (sub_le_sub_right hfr.1 _) hs.le,
      div_le_div_of_nonneg_right (sub_le_sub_right hfr.2 _) hs.le⟩
  have hluc : π.real {(true, true)} = lucasModel u v ρ := by
    rw [lucasModel_def, hρ_eq, div_mul_cancel₀ _ hs.ne']; ring
  have hcorr : π.real {(true, true)} = corrAnd ρ u v := by
    rw [corrAnd_eq_piecewise hu hv ρ]
    by_cases h1 : ρ ≤ corrLower u v
    · have heq : ρ = corrLower u v := le_antisymm h1 hmem.1
      rw [lucasModel_def, heq, corrLower_def, div_mul_cancel₀ _ hs.ne'] at hluc
      rw [ite_eq_left h1]
      linarith
    · rw [ite_eq_right h1]
      by_cases h2 : corrUpper u v ≤ ρ
      · have heq : ρ = corrUpper u v := le_antisymm hmem.2 h2
        rw [lucasModel_def, heq, corrUpper_def, div_mul_cancel₀ _ hs.ne'] at hluc
        rw [ite_eq_left h2]
        linarith
      · rw [ite_eq_right h2]; exact hluc
  have hπ_eq : π = corrBernoulliMeasure ρ u v := by
    have : IsProbabilityMeasure (corrBernoulliMeasure ρ u v) :=
      isProbabilityMeasure_corrBernoulliMeasure ρ ⟨hu.1.le, hu.2.le⟩ ⟨hv.1.le, hv.2.le⟩
    have hcells := corrBernoulliMeasure_cells ρ ⟨hu.1.le, hu.2.le⟩ ⟨hv.1.le, hv.2.le⟩
    ext s _
    have hsplit : ∀ (m : Measure (Bool × Bool)) [IsProbabilityMeasure m] (pt : Bool × Bool),
        m {pt} = ENNReal.ofReal (m.real {pt}) := fun m _ pt ↦
      (ENNReal.ofReal_toReal (measure_ne_top m {pt})).symm
    have hpt : ∀ pt : Bool × Bool, π {pt} = corrBernoulliMeasure ρ u v {pt} := by
      intro ⟨a, b⟩
      rw [hsplit π, hsplit (corrBernoulliMeasure ρ u v)]
      congr 1
      have hd1 : Disjoint {(true, true)} ({(true, false)} : Set (Bool × Bool)) := by simp
      have hd2 : Disjoint {(true, true)} ({(false, true)} : Set (Bool × Bool)) := by simp
      have hf1 : ({p : Bool × Bool | p.1 = true} : Set (Bool × Bool)) =
          {(true, true)} ∪ {(true, false)} := by ext ⟨x, y⟩; cases x <;> cases y <;> simp
      have hf2 : ({p : Bool × Bool | p.2 = true} : Set (Bool × Bool)) =
          {(true, true)} ∪ {(false, true)} := by ext ⟨x, y⟩; cases x <;> cases y <;> simp
      have hu_eq : π.real {(true, true)} + π.real {(true, false)} = u := by
        simpa [u, hf1] using (measureReal_union hd1 (MeasurableSet.singleton _)).symm
      have hv_eq : π.real {(true, true)} + π.real {(false, true)} = v := by
        simpa [v, hf2] using (measureReal_union hd2 (MeasurableSet.singleton _)).symm
      have htot : π.real {(true, true)} + π.real {(true, false)} +
          π.real {(false, true)} + π.real {(false, false)} = 1 := by
        have hun1 : π.real ({(true, true), (true, false)} : Set (Bool × Bool)) =
            π.real {(true, true)} + π.real {(true, false)} := by
          rw [Set.insert_eq, measureReal_union (by simp) (MeasurableSet.singleton _)]
        have hun2 : π.real ({(false, true), (false, false)} : Set (Bool × Bool)) =
            π.real {(false, true)} + π.real {(false, false)} := by
          rw [Set.insert_eq, measureReal_union (by simp) (MeasurableSet.singleton _)]
        have hun : π.real (univ : Set (Bool × Bool)) =
            π.real ({(true, true), (true, false)} : Set (Bool × Bool)) +
            π.real ({(false, true), (false, false)} : Set (Bool × Bool)) := by
          rw [show (univ : Set (Bool × Bool)) =
              {(true, true), (true, false)} ∪ {(false, true), (false, false)} by
            ext ⟨x, y⟩; cases x <;> cases y <;> simp]
          exact measureReal_union (by simp) .of_discrete
        rw [probReal_univ, hun1, hun2] at hun
        linarith
      cases a <;> cases b
      · rw [hcells.2.2.2.1, corrAnd_one_sub_one_sub ρ ⟨hu.1.le, hu.2.le⟩ ⟨hv.1.le, hv.2.le⟩,
          ← hcorr]
        linarith
      · rw [hcells.2.2.1, corrAnd_neg_left ρ ⟨hu.1.le, hu.2.le⟩ ⟨hv.1.le, hv.2.le⟩, ← hcorr]
        linarith
      · rw [hcells.2.1, corrAnd_neg_right ρ ⟨hu.1.le, hu.2.le⟩ ⟨hv.1.le, hv.2.le⟩, ← hcorr]
        linarith
      · rw [hcells.1, hcorr]
    rw [← Measure.sum_smul_dirac π, ← Measure.sum_smul_dirac (corrBernoulliMeasure ρ u v)]
    simp only [FunLike.coe_smul, Measure.sum_apply, MeasurableSet.of_discrete]
    congr 1; ext pt; exact congrArg (· * Measure.dirac pt s) (hpt pt)
  exact ⟨hmem, hluc, hcorr, hπ_eq⟩

/-- **Realization of `corrAnd` via Pearson correlation**: for any `u, v ∈ (0, 1)` and `ρ : ℝ`,
the Pearson correlation of `(boolToReal p.1, boolToReal p.2)` under `corrBernoulliMeasure ρ u v`
equals `max (corrLower u v) (min (corrUpper u v) ρ)` (in particular `ρ` whenever
`ρ ∈ [corrLower u v, corrUpper u v]`). -/
theorem corrBernoulliMeasure_pearsonCorr (ρ : ℝ) {u v : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    pearsonCorr (fun p ↦ boolToReal p.1) (fun p ↦ boolToReal p.2) (corrBernoulliMeasure ρ u v) =
      max (corrLower u v) (min (corrUpper u v) ρ) := by
  have : IsProbabilityMeasure (corrBernoulliMeasure ρ u v) :=
    isProbabilityMeasure_corrBernoulliMeasure ρ ⟨hu.1.le, hu.2.le⟩ ⟨hv.1.le, hv.2.le⟩
  have hcells := corrBernoulliMeasure_cells ρ ⟨hu.1.le, hu.2.le⟩ ⟨hv.1.le, hv.2.le⟩
  obtain ⟨_, _, _, _, hvar1, hvar2, hcov⟩ :=
    bivariate_bernoulli_moments (corrBernoulliMeasure ρ u v)
  have hs : 0 < √(u * (1 - u) * v * (1 - v)) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos (mul_pos hu.1 (sub_pos.mpr hu.2)) hv.1) (sub_pos.mpr hv.2))
  have hden : √Var[boolFstReal; corrBernoulliMeasure ρ u v] *
      √Var[boolSndReal; corrBernoulliMeasure ρ u v] = √(u * (1 - u) * v * (1 - v)) := by
    rw [hvar1, hvar2, hcells.2.2.2.2.1, hcells.2.2.2.2.2,
      ← Real.sqrt_mul (mul_nonneg hu.1.le (sub_nonneg.mpr hu.2.le))]
    congr 1; ring
  change pearsonCorr boolFstReal boolSndReal (corrBernoulliMeasure ρ u v) = _
  rw [pearsonCorr_def, hcov, hden, hcells.1, hcells.2.2.2.2.1, hcells.2.2.2.2.2]
  rw [corrAnd_def, corrLower_def, corrUpper_def]
  simp only [lucasModel_def]
  have h1 : (max (frechetW u v) (min (frechetM u v) (u * v + ρ * √(u * (1 - u) * v * (1 - v)))) -
      u * v) / √(u * (1 - u) * v * (1 - v)) =
      max ((frechetW u v - u * v) / √(u * (1 - u) * v * (1 - v)))
        (min ((frechetM u v - u * v) / √(u * (1 - u) * v * (1 - v))) ρ) := by
    rcases le_total (u * v + ρ * √(u * (1 - u) * v * (1 - v))) (frechetM u v) with hM | hM
    · rw [min_eq_right hM]
      have hM' : ρ ≤ (frechetM u v - u * v) / √(u * (1 - u) * v * (1 - v)) := by
        rw [le_div_iff₀ hs]; linarith
      rw [min_eq_right hM']
      rcases le_total (frechetW u v) (u * v + ρ * √(u * (1 - u) * v * (1 - v))) with hW | hW
      · rw [max_eq_right hW]
        have hW' : (frechetW u v - u * v) / √(u * (1 - u) * v * (1 - v)) ≤ ρ := by
          rw [div_le_iff₀ hs]; linarith
        rw [max_eq_right hW', add_sub_cancel_left, mul_div_cancel_right₀ _ hs.ne']
      · rw [max_eq_left hW]
        have hW' : ρ ≤ (frechetW u v - u * v) / √(u * (1 - u) * v * (1 - v)) := by
          rw [le_div_iff₀ hs]; linarith
        rw [max_eq_left hW']
    · rw [min_eq_left hM]
      have hM' : (frechetM u v - u * v) / √(u * (1 - u) * v * (1 - v)) ≤ ρ := by
        rw [div_le_iff₀ hs]; linarith
      rw [min_eq_left hM']
      have hWM := frechetW_le_frechetM ⟨hu.1.le, hu.2.le⟩ ⟨hv.1.le, hv.2.le⟩
      rw [max_eq_right hWM,
        max_eq_right (div_le_div_of_nonneg_right (sub_le_sub_right hWM _) hs.le)]
  exact h1

/-! ### 3. Complement Correlation Reversal Laws (Section 3, Nelsen 2007) -/

/-- **Complement correlation reversal in the first variable** (Section 3, Nelsen 2007):
`pearsonCorr (1 - X) Y μ = -pearsonCorr X Y μ`. -/
theorem pearsonCorr_one_sub_left {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) :
    pearsonCorr (fun ω ↦ 1 - X ω) Y μ = -pearsonCorr X Y μ := by
  have h1 : (fun ω ↦ 1 - X ω) = fun ω ↦ (-X) ω + 1 := by
    ext ω; simp [sub_eq_add_neg, add_comm]
  rw [h1, pearsonCorr_add_const_left hX.neg 1, pearsonCorr_neg_left]

/-- **Complement correlation reversal in the second variable** (Section 3, Nelsen 2007):
`pearsonCorr X (1 - Y) μ = -pearsonCorr X Y μ`. -/
theorem pearsonCorr_one_sub_right {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    pearsonCorr X (fun ω ↦ 1 - Y ω) μ = -pearsonCorr X Y μ := by
  have h1 : (fun ω ↦ 1 - Y ω) = fun ω ↦ (-Y) ω + 1 := by
    ext ω; simp [sub_eq_add_neg, add_comm]
  rw [h1, pearsonCorr_add_const_right hY.neg 1, pearsonCorr_neg_right]

/-- **Double complement correlation invariance** (Section 3):
`pearsonCorr (1 - X) (1 - Y) μ = pearsonCorr X Y μ`. -/
theorem pearsonCorr_one_sub_one_sub {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    pearsonCorr (fun ω ↦ 1 - X ω) (fun ω ↦ 1 - Y ω) μ = pearsonCorr X Y μ := by
  rw [pearsonCorr_one_sub_left μ hX, pearsonCorr_one_sub_right μ hY, neg_neg]

end Papers.arxiv_2207_10583
