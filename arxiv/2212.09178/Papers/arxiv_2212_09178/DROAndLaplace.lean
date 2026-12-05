module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Malandii, Stan Uryasev, "Support
   Vector Regression: Risk Quadrangle Framework", arXiv:2212.09178 (v1),
   https://arxiv.org/abs/2212.09178v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09178.Defs
public import Papers.arxiv_2212_09178.DualAndKernel
public import Papers.arxiv_2212_09178.EstimationAndDRO
public import TauCeti.Probability.Distributions.Laplace.Basic

import Mathlib.Probability.UniformOn
import TauCeti.Probability.Distributions.Laplace.Affine
import TauCeti.Probability.Distributions.Laplace.Quantile
import TauCeti.Probability.Distributions.Uniform.Finite
import TauCeti.Probability.Quantile.Map

/-!
# Distributionally Robust SVR, Stable Regression, and Laplace Case Study

Formalizes Section 4.4 and Section 5 of Anton Malandii and Stan Uryasev, *Support Vector
Regression: Risk Quadrangle Framework* (`arXiv:2212.09178v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_09178.isGreatest_scaledCVaRNorm_cvarDualMeasureSet`,
  `Papers.arxiv_2212_09178.cvarWorstCaseDensity_abs_linearResidual_attains`,
  `Papers.arxiv_2212_09178.stochNuSVRObj_eq_sSup_cvarDualMeasureSet`,
  `Papers.arxiv_2212_09178.stochNuSVRObj_rescaled_eq_sSup_cvarDualMeasureSet`,
  `Papers.arxiv_2212_09178.stochNuSVRObj_eq_l1_at_zero`: stochastic distributionally robust
  regression `(4.20)` and worst-case density attainment.
* `Papers.arxiv_2212_09178.empiricalOptimalWeight`,
  `Papers.arxiv_2212_09178.empiricalOptimalWeight_eq_piecewise`,
  `Papers.arxiv_2212_09178.empiricalOptimalWeight_mem_empiricalCVaRWeightSet`,
  `Papers.arxiv_2212_09178.isGreatest_empiricalCVaRWeightSet`,
  `Papers.arxiv_2212_09178.stochNuSVRObj_rescaled_eq_scaled_cvar`: empirical DRR `(4.21)–(4.23)`
  and sparse weights `(4.25)`.
* `Papers.arxiv_2212_09178.stable_regression_weight_equivalence`,
  `Papers.arxiv_2212_09178.errata_5_stable_regression_counterexample`: `Q_α`/`Q_k` equivalence
  for `k = l (1 - α)` and counterexample when `l (1 - α) ∉ ℕ`.
* `Papers.arxiv_2212_09178.mem_cvarNormStatistic_of_neg_invariant`,
  `Papers.arxiv_2212_09178.optimal_alpha_selection_homoskedastic`,
  `Papers.arxiv_2212_09178.optimal_alpha_selection_steps_homoskedastic`: optimal `α` selection
  for MSE recovery.
* `Papers.arxiv_2212_09178.section_5_primal_dual_kernel_correspondence`,
  `Papers.arxiv_2212_09178.laplaceMeasure_zero_one_quantileInterval_four_fifths`,
  `Papers.arxiv_2212_09178.laplaceMeasure_zero_one_cvarNormStatistic`,
  `Papers.arxiv_2212_09178.laplaceMeasure_zero_one_abs_cdf_three_fifths`,
  `Papers.arxiv_2212_09178.laplaceMeasure_zero_one_vapnik_connection`,
  `Papers.arxiv_2212_09178.section_5_laplace_homoskedastic_regression`,
  `Papers.arxiv_2212_09178.errata_6_laplace_density_integral_eq_two`: Section 5 case studies
  and `main.tex:1205` Laplace density integral check.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.09178v1`):
* Section 4.4 (`\label{dual cvar formulation}`, Eqs. `(4.19)–(4.26)`).
* Section 5 (`\label{dual SVR l2 numerical}`, Eqs. `(5.1)–(5.2)`, Table 1).

## Formalization notes

See `Papers/arxiv_2212_09178/README.md` (`## Formalization Notes`) for verified discrepancies in
Section 4.4 (Note 5: `λ` vs `λ / 2` scaling and `Q_α`/`Q_k` integrality `l (1 - α) ∈ ℕ`) and
Section 5 (Note 6: the Laplace density at `main.tex:1205` integrating to `2` instead of `1`).
-/

public section

namespace Papers.arxiv_2212_09178

open MeasureTheory ProbabilityTheory Filter Set Topology
open TauCeti.Probability
  (laplaceMeasure laplacePDFReal laplacePDFReal_of_pos laplaceMeasure_eq_withDensity
   integral_laplacePDFReal isProbabilityMeasure_laplaceMeasure cdf_laplaceMeasure_eq
   integrable_id_laplaceMeasure laplaceMeasure_map_affine quantile_laplaceMeasure)
open scoped ENNReal RealInnerProductSpace Matrix

private lemma iSup_mem_eq_of_isGreatest {ι : Type*} {S : Set ι} {f : ι → ℝ} {m : ℝ}
    (hm : IsGreatest (f '' S) m) (hm0 : 0 ≤ m) :
    (⨆ x ∈ S, f x) = m := by
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := hm.1
  have : Nonempty ι := ⟨x₀⟩
  have hle_m : ∀ x : ι, (⨆ (_ : x ∈ S), f x) ≤ m := fun x ↦ by
    by_cases hx : x ∈ S
    · rw [ciSup_pos hx]; exact hm.2 ⟨x, hx, rfl⟩
    · simp [hx, hm0]
  have hbdd : BddAbove (range fun x : ι ↦ ⨆ (_ : x ∈ S), f x) :=
    ⟨m, by rintro _ ⟨x, rfl⟩; exact hle_m x⟩
  have h0 : f x₀ = ⨆ (_ : x₀ ∈ S), f x₀ := by rw [ciSup_pos hx₀]
  refine le_antisymm (ciSup_le hle_m) ?_
  calc
    m = f x₀ := hx₀_eq.symm
    _ = ⨆ (_ : x₀ ∈ S), f x₀ := h0
    _ ≤ ⨆ x : ι, ⨆ (_ : x ∈ S), f x := le_ciSup hbdd x₀

section StochasticDRR

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

private lemma integrable_inner_dro {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : Integrable X P) (w : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ω ↦ ⟪w, X ω⟫) P :=
  (hX.norm.const_mul ‖w‖).mono'
    ((continuous_const.inner continuous_id).comp_aestronglyMeasurable hX.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm w (X ω))

private lemma integrable_abs_linearResidual {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P) (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    Integrable (fun ω ↦ |linearResidual X Y w b ω|) P :=
  ((hY.sub ((integrable_inner_dro hX w).add (integrable_const b))).congr
    (Eventually.of_forall fun _ ↦ by simp)).abs

/-- **Dual representation of `scaledCVaRNorm` (`\label{dual cvar formulation}`, Eq. `4.19`)**. -/
theorem isGreatest_scaledCVaRNorm_cvarDualMeasureSet {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P) {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1)
    (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    IsGreatest
      ((fun Q : Measure Ω ↦ ∫ ω, |linearResidual X Y w b ω| ∂Q) '' cvarDualMeasureSet P α)
      (scaledCVaRNorm P α (linearResidual X Y w b)) := by
  rw [scaledCVaRNorm_apply]
  exact isGreatest_cvarDualMeasureSet (integrable_abs_linearResidual hX hY w b) hα

/-- **Worst-case measure attainment for stochastic DRR** via `cvarWorstCaseDensity`. -/
theorem cvarWorstCaseDensity_abs_linearResidual_attains {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P) {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1)
    (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    let Q := P.withDensity (fun ω ↦
      ENNReal.ofReal (cvarWorstCaseDensity P α (fun ω' ↦ |linearResidual X Y w b ω'|) ω))
    Q ∈ cvarDualMeasureSet P α ∧
      ∫ ω, |linearResidual X Y w b ω| ∂Q = scaledCVaRNorm P α (linearResidual X Y w b) := by
  have hZ := integrable_abs_linearResidual hX hY w b
  exact ⟨withDensity_cvarWorstCaseDensity_mem_cvarDualMeasureSet hZ.aemeasurable hα,
    by rw [scaledCVaRNorm_apply]
       exact integral_withDensity_cvarWorstCaseDensity_eq_rvExpectedShortfall hZ hα⟩

/-- **Stochastic DRR equivalence (`\label{nu svr dro stoch}`, Eq. `4.20`)**. -/
theorem stochNuSVRObj_eq_sSup_cvarDualMeasureSet {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P) {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1)
    (lam : ℝ) (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    stochNuSVRObj P X Y α lam w b =
      (1 - α) * (⨆ Q ∈ cvarDualMeasureSet P α, ∫ ω, |linearResidual X Y w b ω| ∂Q) +
        (lam / 2) * ‖w‖ ^ 2 := by
  have hgr := isGreatest_scaledCVaRNorm_cvarDualMeasureSet hX hY hα w b
  have hnn : 0 ≤ scaledCVaRNorm P α (linearResidual X Y w b) := by
    obtain ⟨Q, _, hQ⟩ := hgr.1; dsimp only at hQ; rw [← hQ]
    exact integral_nonneg fun _ ↦ abs_nonneg _
  rw [iSup_mem_eq_of_isGreatest hgr hnn, stochNuSVRObj_apply, cvarNorm_apply, scaledCVaRNorm_apply]

/-- **Exact rescaled stochastic DRR equivalence (`(4.6) ↔ (4.20)`)**. -/
theorem stochNuSVRObj_rescaled_eq_sSup_cvarDualMeasureSet {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P) {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1)
    (lam : ℝ) (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    (1 - α)⁻¹ * stochNuSVRObj P X Y α lam w b =
      (⨆ Q ∈ cvarDualMeasureSet P α, ∫ ω, |linearResidual X Y w b ω| ∂Q) +
        (lam / (2 * (1 - α))) * ‖w‖ ^ 2 := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.2.ne'
  rw [stochNuSVRObj_eq_sSup_cvarDualMeasureSet hX hY hα lam w b]; field_simp [h1α]

/-- **Special case `α = 0` (`main.tex:1033`)**: `cvarDualMeasureSet P 0 = {P}` and `L¹` SVR. -/
theorem stochNuSVRObj_eq_l1_at_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P)
    (lam : ℝ) (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    cvarDualMeasureSet P 0 = {P} ∧
      stochNuSVRObj P X Y 0 lam w b =
        (∫ ω, |linearResidual X Y w b ω| ∂P) + (lam / 2) * ‖w‖ ^ 2 := by
  refine ⟨cvarDualMeasureSet_zero P, ?_⟩
  have hZ := integrable_abs_linearResidual hX hY w b
  rw [stochNuSVRObj_apply, cvarNorm_apply, sub_zero, one_mul, rvExpectedShortfall_apply,
    expectedShortfall_zero,
    integral_map hZ.aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id]

end StochasticDRR

section EmpiricalDRRAndOptimalWeights

variable {l n : ℕ}

/-- **Optimal empirical DRO weights (`\label{optimal q}`, Eq. `4.25`)** on `Fin l`. -/
noncomputable def empiricalOptimalWeight (l : ℕ) (α : ℝ) (z : Fin l → ℝ) (i : Fin l) : ℝ :=
  (l : ℝ)⁻¹ * cvarWorstCaseDensity (uniformOn (univ : Set (Fin l))) α (fun j ↦ |z j|) i

theorem empiricalOptimalWeight_def (l : ℕ) (α : ℝ) (z : Fin l → ℝ) :
    empiricalOptimalWeight l α z = fun i ↦
      (l : ℝ)⁻¹ * cvarWorstCaseDensity (uniformOn (univ : Set (Fin l))) α (fun j ↦ |z j|) i := by
  unfold empiricalOptimalWeight; rfl

@[simp, grind =]
theorem empiricalOptimalWeight_apply (l : ℕ) (α : ℝ) (z : Fin l → ℝ) (i : Fin l) :
    empiricalOptimalWeight l α z i =
      (l : ℝ)⁻¹ * cvarWorstCaseDensity (uniformOn (univ : Set (Fin l))) α (fun j ↦ |z j|) i := by
  unfold empiricalOptimalWeight; rfl

/-- At `α ≤ 0`, `empiricalOptimalWeight l α z` assigns the uniform weight `l⁻¹`. -/
theorem empiricalOptimalWeight_of_nonpos {α : ℝ} (hα : α ≤ 0) (z : Fin l → ℝ) (i : Fin l) :
    empiricalOptimalWeight l α z i = (l : ℝ)⁻¹ := by
  simp [empiricalOptimalWeight_apply, cvarWorstCaseDensity_apply, hα]

/-- **Explicit piecewise formula for `empiricalOptimalWeight`
(`\label{optimal q}`, Eq. `4.25`)**. -/
theorem empiricalOptimalWeight_eq_piecewise [NeZero l] {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (z : Fin l → ℝ) (i : Fin l) :
    let P := uniformOn (univ : Set (Fin l))
    let t := rvValueAtRisk P α (fun j : Fin l ↦ |z j|)
    let Pq := P.real {j : Fin l | |z j| ≤ t}
    let m := (Finset.univ.filter fun j : Fin l ↦ |z j| = t).card
    empiricalOptimalWeight l α z i =
      if t < |z i| then ((l : ℝ) * (1 - α))⁻¹
      else if |z i| = t then (Pq - α) / ((m : ℝ) * (1 - α))
      else 0 := by
  intro P t Pq m
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr (NeZero.pos l)
  have ht_eq : (P.map (fun j : Fin l ↦ |z j|)).quantile α = t := by
    rw [← valueAtRisk_apply, ← rvValueAtRisk_apply]
  have hreal_eq : P.real {j : Fin l | |z j| = t} = (m : ℝ) / (l : ℝ) := by
    rw [show {j : Fin l | |z j| = t} =
        ((Finset.univ.filter fun j : Fin l ↦ |z j| = t : Finset (Fin l)) : Set (Fin l)) by
        ext j; simp, Finset.uniformOn_univ_real_finset, Fintype.card_fin]
  rw [empiricalOptimalWeight_apply, cvarWorstCaseDensity_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hα.1)),
    ite_eq_left_iff.mpr (fun h ↦ absurd hα.2 h)]
  dsimp only; rw [ht_eq]
  split_ifs with hgt heq hpos
  · rw [mul_inv_rev, mul_comm]
  · have hm_pos : 0 < m := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩⟩
    have hcdf_eq : cdf (P.map (fun j : Fin l ↦ |z j|)) t = Pq := by
      rw [cdf_eq_real, map_measureReal_apply_of_aemeasurable
        (measurable_of_finite _).aemeasurable measurableSet_Iic]; rfl
    rw [hcdf_eq, hreal_eq]
    field_simp [hl_pos.ne', sub_ne_zero.mpr hα.2.ne', (Nat.cast_ne_zero.mpr hm_pos.ne')]
  · have hm_pos : 0 < m := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩⟩
    exact absurd (hreal_eq ▸ div_pos (Nat.cast_pos.mpr hm_pos) hl_pos) hpos
  · exact mul_zero _

/-- **Sparsity below `VaR_α(|z|)`**: any sample with `|z i| < VaR_α(|z|)` gets zero weight. -/
theorem empiricalOptimalWeight_eq_zero_of_lt [NeZero l] {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    {z : Fin l → ℝ} {i : Fin l}
    (h_lt : |z i| < rvValueAtRisk (uniformOn (univ : Set (Fin l))) α (fun j ↦ |z j|)) :
    empiricalOptimalWeight l α z i = 0 := by
  rw [empiricalOptimalWeight_eq_piecewise hα,
    ite_eq_right_iff.mpr (fun h ↦ absurd h h_lt.not_gt),
    ite_eq_right_iff.mpr (fun h ↦ absurd h h_lt.ne)]

private lemma cvarWorstCaseDensity_fin_nonneg {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1)
    (z : Fin l → ℝ) (j : Fin l) :
    0 ≤ cvarWorstCaseDensity (uniformOn (univ : Set (Fin l))) α (fun k ↦ |z k|) j := by
  rw [cvarWorstCaseDensity_apply]
  rcases hα.1.eq_or_lt with rfl | h0
  · simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr h0)),
      ite_eq_left_iff.mpr (fun h ↦ absurd hα.2 h)]
    dsimp only; split_ifs with hgt heq hpos
    · exact inv_nonneg.mpr (sub_pos.mpr hα.2).le
    · exact div_nonneg (sub_nonneg.mpr (Measure.le_cdf_quantile _ hα.2))
        (mul_nonneg (sub_pos.mpr hα.2).le hpos.le)
    · exact le_rfl
    · exact le_rfl

private lemma real_withDensity_cvarWorstCaseDensity_fin [NeZero l] {α : ℝ}
    (hα : α ∈ Ico (0 : ℝ) 1) (z : Fin l → ℝ) (i : Fin l) :
    let P := uniformOn (univ : Set (Fin l))
    let d := cvarWorstCaseDensity P α (fun j ↦ |z j|)
    (P.withDensity (fun j ↦ ENNReal.ofReal (d j))).real {i} = empiricalOptimalWeight l α z i := by
  intro P d
  have hQ_mem := withDensity_cvarWorstCaseDensity_mem_cvarDualMeasureSet
    (P := P) (X := fun j ↦ |z j|) (measurable_of_finite _).aemeasurable hα
  have _ : IsProbabilityMeasure (P.withDensity (fun j ↦ ENNReal.ofReal (d j))) :=
    (mem_cvarDualMeasureSet_iff.mp hQ_mem).1
  have hind : (fun j : Fin l ↦ if j = i then (1 : ℝ) else 0) =
      ({i} : Set (Fin l)).indicator (fun _ ↦ 1) := by ext j; by_cases h : j = i <;> simp [h]
  have hint_Q :
      ∫ j : Fin l, ({i} : Set (Fin l)).indicator (fun _ ↦ (1 : ℝ)) j ∂
          P.withDensity (fun j ↦ ENNReal.ofReal (d j)) =
        (P.withDensity (fun j ↦ ENNReal.ofReal (d j))).real {i} := by
    rw [integral_indicator (measurableSet_singleton i), setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def]
  rw [← hint_Q, integral_withDensity_fin (cvarWorstCaseDensity_fin_nonneg hα z), ← hind]
  simp [empiricalOptimalWeight_apply]

/-- **Feasibility of optimal empirical weights (`\label{Q_alpha}`, Eq. `4.25`)**. -/
theorem empiricalOptimalWeight_mem_empiricalCVaRWeightSet [NeZero l] {α : ℝ}
    (hα : α ∈ Ico (0 : ℝ) 1) (z : Fin l → ℝ) :
    empiricalOptimalWeight l α z ∈ empiricalCVaRWeightSet l α := by
  let P := uniformOn (univ : Set (Fin l))
  let Q := P.withDensity (fun j ↦ ENNReal.ofReal (cvarWorstCaseDensity P α (fun k ↦ |z k|) j))
  have hQ_mem : Q ∈ cvarDualMeasureSet P α :=
    withDensity_cvarWorstCaseDensity_mem_cvarDualMeasureSet (measurable_of_finite _).aemeasurable hα
  have _ : IsProbabilityMeasure Q := (mem_cvarDualMeasureSet_iff.mp hQ_mem).1
  have hQ_le := (mem_cvarDualMeasureSet_iff_le_smul.mp hQ_mem).2
  have hQ_eq := real_withDensity_cvarWorstCaseDensity_fin hα z
  rw [mem_empiricalCVaRWeightSet_iff]
  refine ⟨?_, fun i ↦ ⟨?_, ?_⟩⟩
  · have h1 := integral_fintype (μ := Q) (f := fun _ : Fin l ↦ (1 : ℝ)) Integrable.of_finite
    simp only [smul_eq_mul, mul_one, integral_const, probReal_univ] at h1
    exact (Finset.sum_congr rfl fun i _ ↦ (hQ_eq i).symm).trans h1.symm
  · rw [← hQ_eq]; exact measureReal_nonneg
  · rw [← hQ_eq]
    have hs : Q {i} ≤ ENNReal.ofReal ((1 - α)⁻¹) * P {i} := by
      simpa [smul_apply, smul_eq_mul] using hQ_le {i}
    have htoReal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P {i})) hs
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (sub_pos.mpr hα.2).le),
      ← Measure.real_def, ← Measure.real_def, uniformOn_fin_real_univ_singleton i,
      ← mul_inv_rev] at htoReal
    exact htoReal

/-- **Attainment by `empiricalOptimalWeight`**: weighted sum equals `empiricalScaledCVaRNorm`. -/
theorem sum_empiricalOptimalWeight_mul_abs_eq_empiricalScaledCVaRNorm [NeZero l] {α : ℝ}
    (hα : α ∈ Ico (0 : ℝ) 1) (z : Fin l → ℝ) :
    ∑ i : Fin l, empiricalOptimalWeight l α z i * |z i| = empiricalScaledCVaRNorm α z := by
  let P := uniformOn (univ : Set (Fin l))
  let Q := P.withDensity (fun j ↦ ENNReal.ofReal (cvarWorstCaseDensity P α (fun k ↦ |z k|) j))
  have hQ_mem : Q ∈ cvarDualMeasureSet P α :=
    withDensity_cvarWorstCaseDensity_mem_cvarDualMeasureSet (measurable_of_finite _).aemeasurable hα
  have _ : IsProbabilityMeasure Q := (mem_cvarDualMeasureSet_iff.mp hQ_mem).1
  have hQ_eq := real_withDensity_cvarWorstCaseDensity_fin hα z
  have hQ_eval : ∫ i : Fin l, |z i| ∂Q = ∑ i : Fin l, Q.real {i} * |z i| :=
    integral_fintype Integrable.of_finite
  simp_rw [← hQ_eq]
  rw [← hQ_eval, empiricalScaledCVaRNorm_apply]
  exact integral_withDensity_cvarWorstCaseDensity_eq_rvExpectedShortfall Integrable.of_finite hα

/-- **Empirical DRR minimax attainment (`\label{Q_alpha}`, Eq. `4.21`)**. -/
theorem isGreatest_empiricalCVaRWeightSet [NeZero l] {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1)
    (z : Fin l → ℝ) :
    IsGreatest ((fun q : Fin l → ℝ ↦ ∑ i : Fin l, q i * |z i|) '' empiricalCVaRWeightSet l α)
      (empiricalScaledCVaRNorm α z) := by
  refine ⟨⟨empiricalOptimalWeight l α z,
    empiricalOptimalWeight_mem_empiricalCVaRWeightSet hα z,
    sum_empiricalOptimalWeight_mul_abs_eq_empiricalScaledCVaRNorm hα z⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩; dsimp only
  rw [mem_empiricalCVaRWeightSet_iff] at hq
  let P := uniformOn (univ : Set (Fin l))
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr (NeZero.pos l)
  let Q := P.withDensity (fun i ↦ ENNReal.ofReal ((l : ℝ) * q i))
  have hQ_mem : Q ∈ cvarDualMeasureSet P α :=
    withDensity_mem_cvarDualMeasureSet_fin (fun i ↦ (hq.2 i).1) hq.1 (fun i ↦ (hq.2 i).2)
  have hQ_int : ∫ i : Fin l, |z i| ∂Q = ∑ i : Fin l, q i * |z i| := by
    rw [integral_withDensity_fin (fun i ↦ mul_nonneg hl_pos.le (hq.2 i).1),
      show ∑ i : Fin l, ((l : ℝ) * q i) * |z i| = (l : ℝ) * ∑ i : Fin l, q i * |z i| by
        simp only [mul_assoc, ← Finset.mul_sum], inv_mul_cancel_left₀ hl_pos.ne']
  rw [← hQ_int, empiricalScaledCVaRNorm_apply]
  exact integral_le_rvExpectedShortfall_of_mem_cvarDualMeasureSet Integrable.of_finite hα hQ_mem

/-- **Empirical scaled CVaR norm as `iSup` over `empiricalCVaRWeightSet l α`**. -/
theorem iSup_empiricalCVaRWeightSet_eq_empiricalScaledCVaRNorm [NeZero l] {α : ℝ}
    (hα : α ∈ Ico (0 : ℝ) 1) (z : Fin l → ℝ) :
    (⨆ q ∈ empiricalCVaRWeightSet l α, ∑ i : Fin l, q i * |z i|) =
      empiricalScaledCVaRNorm α z :=
  iSup_mem_eq_of_isGreatest (isGreatest_empiricalCVaRWeightSet hα z)
    (empiricalScaledCVaRNorm_nonneg hα z)

/-- **Empirical measure vs `uniformOn` equivalence** for `stochNuSVRObj`. -/
theorem stochNuSVRObj_empiricalSampleMeasure_eq_uniformOn [NeZero l]
    (x : Fin l → EuclideanSpace ℝ (Fin n)) (y : Fin l → ℝ) (α lam : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    stochNuSVRObj (empiricalSampleMeasure x y) Prod.fst Prod.snd α lam w b =
      stochNuSVRObj (uniformOn (univ : Set (Fin l))) x y α lam w b := by
  have _ : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp (NeZero.pos l)
  let f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ |p.2 - (⟪w, p.1⟫ + b)|
  have hmap : (empiricalSampleMeasure x y).map f =
      (uniformOn (univ : Set (Fin l))).map (fun i : Fin l ↦ |linearResidual x y w b i|) := by
    rw [empiricalSampleMeasure_def,
      ← TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype,
      MeasureTheory.ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
      TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn,
      Measure.map_map (Continuous.measurable (by fun_prop)) (measurable_of_finite _)]
    congr 1; ext i; simp [f, linearResidual_apply]
  rw [stochNuSVRObj_apply, stochNuSVRObj_apply, cvarNorm_apply, cvarNorm_apply,
    rvExpectedShortfall_apply, rvExpectedShortfall_apply,
    show (fun ω : EuclideanSpace ℝ (Fin n) × ℝ ↦ |linearResidual Prod.fst Prod.snd w b ω|) = f by
      ext p; simp [f, linearResidual_apply], hmap]

/-- **Empirical DRR equivalence (`(4.6) ↔ (4.21)`)** for `stochNuSVRObj (uniformOn univ)`. -/
theorem stochNuSVRObj_rescaled_eq_scaled_cvar [NeZero l]
    (x : Fin l → EuclideanSpace ℝ (Fin n)) (y : Fin l → ℝ)
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) (lam : ℝ) (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    let z : Fin l → ℝ := linearResidual x y w b
    stochNuSVRObj (uniformOn (univ : Set (Fin l))) x y α lam w b =
        (1 - α) * empiricalScaledCVaRNorm α z + (lam / 2) * ‖w‖ ^ 2 ∧
      stochNuSVRObj (uniformOn (univ : Set (Fin l))) x y α lam w b =
        (1 - α) * (⨆ q ∈ empiricalCVaRWeightSet l α, ∑ i : Fin l, q i * |z i|) +
          (lam / 2) * ‖w‖ ^ 2 ∧
      (1 - α)⁻¹ * stochNuSVRObj (uniformOn (univ : Set (Fin l))) x y α lam w b =
        (⨆ q ∈ empiricalCVaRWeightSet l α, ∑ i : Fin l, q i * |z i|) +
          (lam / (2 * (1 - α))) * ‖w‖ ^ 2 := by
  intro z
  have h1 : stochNuSVRObj (uniformOn (univ : Set (Fin l))) x y α lam w b =
      (1 - α) * empiricalScaledCVaRNorm α z + (lam / 2) * ‖w‖ ^ 2 := by
    rw [stochNuSVRObj_apply, cvarNorm_apply, empiricalScaledCVaRNorm_apply]
  have h2 : stochNuSVRObj (uniformOn (univ : Set (Fin l))) x y α lam w b =
      (1 - α) * (⨆ q ∈ empiricalCVaRWeightSet l α, ∑ i : Fin l, q i * |z i|) +
        (lam / 2) * ‖w‖ ^ 2 := by
    rwa [iSup_empiricalCVaRWeightSet_eq_empiricalScaledCVaRNorm hα z]
  refine ⟨h1, h2, ?_⟩
  rw [h2]; field_simp [sub_ne_zero.mpr hα.2.ne']

end EmpiricalDRRAndOptimalWeights

section StableRegressionAndErrata5

variable {l n : ℕ}

/-- **Stable-regression weight equivalence (`\label{Q_k}`, Eqs. `4.22–4.24`)** when
`k = l * (1 - α) ∈ ℕ`. -/
theorem stable_regression_weight_equivalence {l k : ℕ} (hl : 0 < l)
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) (hk : (k : ℝ) = (l : ℝ) * (1 - α)) :
    0 < k ∧ k ≤ l ∧
    (∀ q : Fin l → ℝ,
      q ∈ stableRegressionWeightSet l k ↔
        (fun i ↦ (k : ℝ)⁻¹ * q i) ∈ empiricalCVaRWeightSet l α) ∧
    (∀ (q z : Fin l → ℝ),
      ∑ i : Fin l, ((k : ℝ)⁻¹ * q i) * |z i| = (k : ℝ)⁻¹ * ∑ i : Fin l, q i * |z i|) ∧
    (∀ z : Fin l → ℝ,
      empiricalScaledCVaRNorm α z =
        (k : ℝ)⁻¹ * (⨆ q ∈ stableRegressionWeightSet l k, ∑ i : Fin l, q i * |z i|) ∧
      (1 - α) * empiricalScaledCVaRNorm α z =
        (l : ℝ)⁻¹ * (⨆ q ∈ stableRegressionWeightSet l k, ∑ i : Fin l, q i * |z i|)) ∧
    (∀ (x : Fin l → EuclideanSpace ℝ (Fin n)) (y : Fin l → ℝ) (lam : ℝ)
        (w : EuclideanSpace ℝ (Fin n)) (b : ℝ),
      stochNuSVRObj (uniformOn (univ : Set (Fin l))) x y α lam w b =
        (l : ℝ)⁻¹ * ((⨆ q ∈ stableRegressionWeightSet l k,
          ∑ i : Fin l, q i * |linearResidual x y w b i|) + ((l : ℝ) * lam / 2) * ‖w‖ ^ 2)) ∧
    (∀ (x : Fin l → EuclideanSpace ℝ (Fin n)) (y : Fin l → ℝ) (lam : ℝ)
        (wStar : EuclideanSpace ℝ (Fin n)) (bStar : ℝ),
      IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        stochNuSVRObj (uniformOn (univ : Set (Fin l))) x y α lam p.1 p.2) univ (wStar, bStar) ↔
      IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (⨆ q ∈ stableRegressionWeightSet l k,
          ∑ i : Fin l, q i * |linearResidual x y p.1 p.2 i|) +
        ((l : ℝ) * lam / 2) * ‖p.1‖ ^ 2) univ (wStar, bStar)) := by
  have _ : NeZero l := ⟨hl.ne'⟩
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hk_pos_real : (0 : ℝ) < k := by rw [hk]; exact mul_pos hl_pos (sub_pos.mpr hα.2)
  have hk_pos : 0 < k := Nat.cast_pos.mp hk_pos_real
  have hk_le : k ≤ l := by
    rw [← Nat.cast_le (α := ℝ), hk]
    exact mul_le_of_le_one_right hl_pos.le (by linarith [hα.1])
  have hbij : ∀ q : Fin l → ℝ,
      q ∈ stableRegressionWeightSet l k ↔
        (fun i ↦ (k : ℝ)⁻¹ * q i) ∈ empiricalCVaRWeightSet l α := fun q ↦ by
    rw [mem_stableRegressionWeightSet_iff, mem_empiricalCVaRWeightSet_iff, ← hk]
    simp only [← Finset.mul_sum]
    refine ⟨fun ⟨hsum, hbd⟩ ↦ ⟨by rw [hsum, inv_mul_cancel₀ hk_pos_real.ne'], fun i ↦
        ⟨mul_nonneg (inv_nonneg.mpr hk_pos_real.le) (hbd i).1,
         mul_le_of_le_one_right (inv_nonneg.mpr hk_pos_real.le) (hbd i).2⟩⟩,
      fun ⟨hsum, hbd⟩ ↦ ⟨((inv_mul_eq_one₀ hk_pos_real.ne').mp hsum).symm, fun i ↦
        ⟨nonneg_of_mul_nonneg_right (hbd i).1 (inv_pos.mpr hk_pos_real),
         (mul_le_iff_le_one_right (inv_pos.mpr hk_pos_real)).mp (hbd i).2⟩⟩⟩
  have hscale : ∀ q z : Fin l → ℝ,
      ∑ i : Fin l, ((k : ℝ)⁻¹ * q i) * |z i| = (k : ℝ)⁻¹ * ∑ i : Fin l, q i * |z i| :=
    fun q z ↦ by simp_rw [mul_assoc, ← Finset.mul_sum]
  have heq_sup : ∀ z : Fin l → ℝ,
      (⨆ q ∈ stableRegressionWeightSet l k, ∑ i : Fin l, q i * |z i|) =
        (k : ℝ) * empiricalScaledCVaRNorm α z := fun z ↦ by
    have hgr_alpha := isGreatest_empiricalCVaRWeightSet hα z
    have hgr_k : IsGreatest
        ((fun q : Fin l → ℝ ↦ ∑ i : Fin l, q i * |z i|) '' stableRegressionWeightSet l k)
        ((k : ℝ) * empiricalScaledCVaRNorm α z) := by
      obtain ⟨qStar, hqStar_mem, hqStar_eq⟩ := hgr_alpha.1
      dsimp only at hqStar_eq
      refine ⟨⟨fun i ↦ (k : ℝ) * qStar i, ?_, ?_⟩, ?_⟩
      · rw [hbij]; rwa [show (fun i ↦ (k : ℝ)⁻¹ * ((k : ℝ) * qStar i)) = qStar by
          ext i; rw [← mul_assoc, inv_mul_cancel₀ hk_pos_real.ne', one_mul]]
      · simp_rw [mul_assoc, ← Finset.mul_sum, hqStar_eq]
      · rintro _ ⟨q, hq, rfl⟩
        have hle := hgr_alpha.2 ⟨fun i ↦ (k : ℝ)⁻¹ * q i, (hbij q).mp hq, rfl⟩
        dsimp only at hle; rw [hscale] at hle
        exact (inv_mul_le_iff₀ hk_pos_real).mp hle
    exact iSup_mem_eq_of_isGreatest hgr_k
      (mul_nonneg hk_pos_real.le (empiricalScaledCVaRNorm_nonneg hα z))
  have hcvar_k : ∀ z : Fin l → ℝ,
      empiricalScaledCVaRNorm α z =
        (k : ℝ)⁻¹ * (⨆ q ∈ stableRegressionWeightSet l k, ∑ i : Fin l, q i * |z i|) ∧
      (1 - α) * empiricalScaledCVaRNorm α z =
        (l : ℝ)⁻¹ * (⨆ q ∈ stableRegressionWeightSet l k, ∑ i : Fin l, q i * |z i|) := fun z ↦ by
    rw [heq_sup z]
    refine ⟨by rw [← mul_assoc, inv_mul_cancel₀ hk_pos_real.ne', one_mul], ?_⟩
    rw [hk]; field_simp [hl_pos.ne']
  have hobj : ∀ (x : Fin l → EuclideanSpace ℝ (Fin n)) (y : Fin l → ℝ) (lam : ℝ)
      (w : EuclideanSpace ℝ (Fin n)) (b : ℝ),
      stochNuSVRObj (uniformOn (univ : Set (Fin l))) x y α lam w b =
        (l : ℝ)⁻¹ * ((⨆ q ∈ stableRegressionWeightSet l k,
          ∑ i : Fin l, q i * |linearResidual x y w b i|) + ((l : ℝ) * lam / 2) * ‖w‖ ^ 2) :=
    fun x y lam w b ↦ by
      rw [(stochNuSVRObj_rescaled_eq_scaled_cvar x y hα lam w b).1, (hcvar_k _).2]
      field_simp [hl_pos.ne']
  refine ⟨hk_pos, hk_le, hbij, hscale, hcvar_k, hobj, fun x y lam wStar bStar ↦ ?_⟩
  simp only [isMinOn_iff, mem_univ, true_implies, hobj]
  exact ⟨fun hmin p ↦ (mul_le_mul_iff_right₀ (inv_pos.mpr hl_pos)).mp (hmin p),
    fun hmin p ↦ mul_le_mul_of_nonneg_left (hmin p) (inv_nonneg.mpr hl_pos.le)⟩

/-- **Errata 5 counterexample (`main.tex:1031-1047`, Eqs. `4.21–4.24`)**: non-equivalence when
`l (1 - α) ∉ ℕ` (`l = 3`, `α = 1 / 2`, `k = 1`, `z = ![0, 1, 2]`) and `λ` vs `λ / 2` scaling. -/
theorem errata_5_stable_regression_counterexample :
    let α : ℝ := 1 / 2
    let k : ℕ := Nat.floor ((3 : ℝ) * (1 - α))
    let z : Fin 3 → ℝ := ![0, 1, 2]
    k = 1 ∧ (3 : ℝ) * (1 - α) ≠ (k : ℝ) ∧
    empiricalScaledCVaRNorm α z = 5 / 3 ∧
    (1 - α) * empiricalScaledCVaRNorm α z = 5 / 6 ∧
    (⨆ q ∈ stableRegressionWeightSet 3 k, ∑ i : Fin 3, q i * |z i|) = 2 ∧
    (3 : ℝ)⁻¹ * (⨆ q ∈ stableRegressionWeightSet 3 k, ∑ i : Fin 3, q i * |z i|) = 2 / 3 ∧
    (1 - α) * empiricalScaledCVaRNorm α z ≠
      (3 : ℝ)⁻¹ * (⨆ q ∈ stableRegressionWeightSet 3 k, ∑ i : Fin 3, q i * |z i|) ∧
    empiricalScaledCVaRNorm α z ≠
      (k : ℝ)⁻¹ * (⨆ q ∈ stableRegressionWeightSet 3 k, ∑ i : Fin 3, q i * |z i|) ∧
    (let x : Fin 3 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
     let y : Fin 3 → ℝ := 0
     let w₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
     stochNuSVRObj (uniformOn (univ : Set (Fin 3))) x y α 1 w₀ 0 = 1 / 2 ∧
     (⨆ q ∈ empiricalCVaRWeightSet 3 α, ∑ i : Fin 3, q i * |linearResidual x y w₀ 0 i|) +
       1 * ‖w₀‖ ^ 2 = 1 ∧
     stochNuSVRObj (uniformOn (univ : Set (Fin 3))) x y α 1 w₀ 0 ≠
       (⨆ q ∈ empiricalCVaRWeightSet 3 α, ∑ i : Fin 3, q i * |linearResidual x y w₀ 0 i|) +
         1 * ‖w₀‖ ^ 2) := by
  intro α k z
  have hk : k = 1 := by
    dsimp [k, α]; rw [show (3 : ℝ) * (1 - 1 / 2) = 3 / 2 by norm_num]; norm_num [Nat.floor_eq_iff]
  have hα : α ∈ Ico (0 : ℝ) 1 := by norm_num [α]
  have hgr_cvar : IsGreatest
      ((fun q : Fin 3 → ℝ ↦ ∑ i : Fin 3, q i * |z i|) '' empiricalCVaRWeightSet 3 α) (5 / 3) := by
    let qStar : Fin 3 → ℝ := ![0, 1 / 3, 2 / 3]
    refine ⟨⟨qStar, ?_, ?_⟩, ?_⟩
    · rw [mem_empiricalCVaRWeightSet_iff]
      refine ⟨by simp [qStar, Fin.sum_univ_three]; norm_num, fun i ↦ ?_⟩
      fin_cases i <;> norm_num [qStar, α]
    · simp [qStar, z, Fin.sum_univ_three]; norm_num
    · rintro _ ⟨q, hq, rfl⟩
      rw [mem_empiricalCVaRWeightSet_iff] at hq
      have hsum : q 0 + q 1 + q 2 = 1 := by simpa [Fin.sum_univ_three, add_assoc] using hq.1
      have hq0 := (hq.2 0).1
      have hq2 : q 2 ≤ 2 / 3 := by have h := (hq.2 2).2; norm_num [α] at h; exact h
      simp only [Fin.sum_univ_three, z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num; linarith
  have hcvar_val : empiricalScaledCVaRNorm α z = 5 / 3 :=
    (isGreatest_empiricalCVaRWeightSet hα z).unique hgr_cvar
  have hgr_k : IsGreatest
      ((fun q : Fin 3 → ℝ ↦ ∑ i : Fin 3, q i * |z i|) '' stableRegressionWeightSet 3 k) 2 := by
    let q₁ : Fin 3 → ℝ := ![0, 0, 1]
    refine ⟨⟨q₁, ?_, ?_⟩, ?_⟩
    · rw [mem_stableRegressionWeightSet_iff, hk]
      refine ⟨by simp [q₁, Fin.sum_univ_three], fun i ↦ ?_⟩; fin_cases i <;> norm_num [q₁]
    · simp [q₁, z, Fin.sum_univ_three]
    · rintro _ ⟨q, hq, rfl⟩
      rw [mem_stableRegressionWeightSet_iff, hk] at hq
      have hsum : q 0 + q 1 + q 2 = 1 := by simpa [Fin.sum_univ_three, add_assoc] using hq.1
      have hq0 := (hq.2 0).1; have hq1 := (hq.2 1).1
      simp only [Fin.sum_univ_three, z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num; linarith
  have hsup_k : (⨆ q ∈ stableRegressionWeightSet 3 k, ∑ i : Fin 3, q i * |z i|) = 2 :=
    iSup_mem_eq_of_isGreatest hgr_k (by norm_num)
  refine ⟨hk, by rw [hk]; norm_num [α], hcvar_val, by rw [hcvar_val]; norm_num [α], hsup_k,
    by rw [hsup_k]; norm_num, by rw [hcvar_val, hsup_k]; norm_num [α],
    by rw [hcvar_val, hsup_k, hk]; norm_num, ?_⟩
  intro x y w₀
  have hw_sq : ‖w₀‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [w₀, dotProduct]
  have hres0 : linearResidual x y w₀ 0 = 0 := by ext i; simp [x, y, linearResidual_apply]
  have h1 : stochNuSVRObj (uniformOn (univ : Set (Fin 3))) x y α 1 w₀ 0 = 1 / 2 := by
    rw [(stochNuSVRObj_rescaled_eq_scaled_cvar x y hα 1 w₀ 0).1, hres0,
      empiricalScaledCVaRNorm_zero hα, hw_sq]; norm_num
  have h2 :
      (⨆ q ∈ empiricalCVaRWeightSet 3 α, ∑ i : Fin 3, q i * |linearResidual x y w₀ 0 i|) +
        1 * ‖w₀‖ ^ 2 = 1 := by
    rw [iSup_empiricalCVaRWeightSet_eq_empiricalScaledCVaRNorm hα _, hres0,
      empiricalScaledCVaRNorm_zero hα, hw_sq]; norm_num
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

end StableRegressionAndErrata5

section OptimalAlphaSelection

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

/-- Any integrable random variable `ξ` with `P.map ξ = P.map (-ξ)` has zero expectation. -/
theorem integral_eq_zero_of_neg_invariant {P : Measure Ω} {ξ : Ω → ℝ}
    (hξ : Integrable ξ P) (hsym : P.map ξ = P.map (fun ω ↦ -ξ ω)) :
    ∫ ω, ξ ω ∂P = 0 := by
  have heq : ∫ ω, ξ ω ∂P = -∫ ω, ξ ω ∂P := by
    calc
      ∫ ω, ξ ω ∂P = ∫ y : ℝ, y ∂(P.map ξ) :=
        (integral_map hξ.aemeasurable aestronglyMeasurable_id).symm
      _ = ∫ y : ℝ, y ∂(P.map (fun ω ↦ -ξ ω)) := by rw [hsym]
      _ = ∫ ω, -ξ ω ∂P := integral_map hξ.neg.aemeasurable aestronglyMeasurable_id
      _ = -∫ ω, ξ ω ∂P := integral_neg ξ
  linarith

/-- **Symmetric noise belongs to `cvarNormStatistic` at every `α ∈ [0, 1)` (`main.tex:1070`)**. -/
theorem mem_cvarNormStatistic_of_neg_invariant {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → ℝ} (hξ : AEMeasurable ξ P) (hsym : P.map ξ = P.map (fun ω ↦ -ξ ω))
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) :
    0 ∈ cvarNormStatistic P α ξ := by
  let μ := P.map ξ
  have _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hξ).mpr ‹_›
  have hμ_neg : μ.neg = μ := by
    rw [Measure.neg_def, AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable hξ]
    exact hsym.symm
  have hβ₁ : (1 - α) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hβ₂ : (1 + α) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  obtain ⟨u, hu⟩ := erealQuantileInterval_nonempty μ hβ₁
  have hnu : -u ∈ erealQuantileInterval μ ((1 + α) / 2) := by
    rw [← hμ_neg, erealQuantileInterval_eq_Icc _ hβ₂, mem_Icc, Measure.quantile_neg hβ₂.1 hβ₂.2,
      Measure.upperQuantile_neg hβ₂.1 hβ₂.2, show 1 - (1 + α) / 2 = (1 - α) / 2 by ring]
    rw [erealQuantileInterval_eq_Icc _ hβ₁, mem_Icc] at hu
    exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
  exact mem_cvarNormStatistic_iff.mpr
    ⟨u, mem_rvQuantileInterval_iff.mpr hu, -u, mem_rvQuantileInterval_iff.mpr hnu, by ring⟩

private lemma condDistrib_add_of_indepFun_dro {E : Type*} [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → E} {ξ : Ω → ℝ}
    (hX : AEMeasurable X P) (hξ : AEMeasurable ξ P) (hInd : IndepFun X ξ P)
    {f₀ : E → ℝ} (hf₀ : Measurable f₀) :
    condDistrib (fun ω ↦ f₀ (X ω) + ξ ω) X P =ᵐ[P.map X] fun x ↦ (P.map ξ).map (· + f₀ x) := by
  have hY_meas : AEMeasurable (fun ω ↦ f₀ (X ω) + ξ ω) P := (hf₀.comp_aemeasurable hX).add hξ
  let φ : E × ℝ → E × ℝ := fun p ↦ (p.1, p.2 + f₀ p.1)
  have hφ_meas : Measurable φ :=
    measurable_fst.prodMk (measurable_snd.add (hf₀.comp measurable_fst))
  let κ : Kernel E ℝ :=
    (Kernel.id.prod (Kernel.const E (P.map ξ))).map (fun p : E × ℝ ↦ p.2 + f₀ p.1)
  have : IsMarkovKernel (Kernel.const E (P.map ξ)) :=
    ⟨fun _ ↦ (Measure.isProbabilityMeasure_map_iff hξ).mpr inferInstance⟩
  have hκ_meas : Measurable (fun p : E × ℝ ↦ p.2 + f₀ p.1) :=
    measurable_snd.add (hf₀.comp measurable_fst)
  have : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ hκ_meas
  have hκ_eq : ∀ x : E, κ x = (P.map ξ).map (· + f₀ x) := fun x ↦ by
    rw [Kernel.map_apply _ hκ_meas, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply]
    refine Measure.ext fun t ht ↦ ?_
    rw [Measure.map_apply hκ_meas ht, Measure.map_apply (measurable_add_const (f₀ x)) ht,
      Measure.prod_apply (ht.preimage hκ_meas),
      lintegral_dirac' _ (measurable_measure_prodMk_left (ht.preimage hκ_meas))]
    rfl
  have hcomp : P.map (fun ω ↦ (X ω, f₀ (X ω) + ξ ω)) = (P.map X) ⊗ₘ κ := by
    have hmap_eq : P.map (fun ω ↦ (X ω, f₀ (X ω) + ξ ω)) = ((P.map X).prod (P.map ξ)).map φ := by
      rw [← hInd.map_prod_eq_prod_map_map hX hξ,
        AEMeasurable.map_map_of_aemeasurable hφ_meas.aemeasurable (hX.prodMk hξ)]
      congr 1; funext ω; exact Prod.ext rfl (add_comm _ _)
    rw [hmap_eq]
    refine Measure.ext_prod fun {s} {t} hs ht ↦ ?_
    rw [Measure.map_apply hφ_meas (hs.prod ht), Measure.compProd_apply_prod hs ht,
      Measure.prod_apply ((hs.prod ht).preimage hφ_meas)]
    have hlin : (fun x : E ↦
        (P.map ξ) (Prod.mk x ⁻¹' (φ ⁻¹' (s ×ˢ t)))) = s.indicator (fun x ↦ κ x t) := by
      ext x
      by_cases hx : x ∈ s
      · rw [indicator_of_mem hx, hκ_eq x, Measure.map_apply (measurable_add_const (f₀ x)) ht]
        congr 1; ext y; simp [φ, hx]
      · rw [indicator_of_notMem hx, show Prod.mk x ⁻¹' (φ ⁻¹' (s ×ˢ t)) = ∅ by
          ext y; simp [φ, hx], measure_empty]
    rw [hlin, lintegral_indicator hs]
  exact (condDistrib_ae_eq_of_measure_eq_compProd hX hY_meas hcomp).mono fun x hx ↦ by
    rw [hx, hκ_eq x]

private lemma condDistrib_integral_add_of_indepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {ξ : Ω → ℝ}
    (hX : AEMeasurable X P) (hξ : Integrable ξ P) (hInd : IndepFun X ξ P)
    (w₀ : EuclideanSpace ℝ (Fin n)) (b₀ : ℝ) :
    let Y : Ω → ℝ := fun ω ↦ ⟪w₀, X ω⟫ + b₀ + ξ ω
    ∀ᵐ x ∂(P.map X), ∫ y, y ∂(condDistrib Y X P x) = ⟪w₀, x⟫ + b₀ + ∫ ω, ξ ω ∂P := by
  let f₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ⟪w₀, x⟫ + b₀
  have hf₀ : Measurable f₀ :=
    ((continuous_const.inner continuous_id).add continuous_const).measurable
  have _ : IsProbabilityMeasure (P.map ξ) :=
    (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).mpr ‹_›
  have hξ_map : Integrable (fun y : ℝ ↦ y) (P.map ξ) :=
    (integrable_map_measure aestronglyMeasurable_id hξ.aemeasurable).mpr hξ
  refine (condDistrib_add_of_indepFun_dro P hX hξ.aemeasurable hInd hf₀).mono fun x hx ↦ ?_
  change condDistrib (fun ω ↦ f₀ (X ω) + ξ ω) X P x = (P.map ξ).map (· + f₀ x) at hx
  rw [hx, integral_map (measurable_add_const (f₀ x)).aemeasurable
      (f := fun y : ℝ ↦ y) aestronglyMeasurable_id,
    integral_add hξ_map (integrable_const (f₀ x)), integral_const, probReal_univ, one_smul,
    integral_map hξ.aemeasurable (f := fun y : ℝ ↦ y) aestronglyMeasurable_id]
  dsimp [f₀]; ring

/-- **Optimal `α` selection for symmetric homoskedastic noise (`main.tex:1061-1071`, Step 6)**:
every `α ∈ [0, 1)` minimizes `stochNuSVRObj P X Y α 0` at `(w₀, b₀)` and recovers `E[Y | X]`
and the `L²` MSE minimizer. -/
theorem optimal_alpha_selection_homoskedastic {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {ξ : Ω → ℝ}
    (hX : Integrable X P) (hξ : Integrable ξ P) (hInd : IndepFun X ξ P)
    (hsym : P.map ξ = P.map (fun ω ↦ -ξ ω)) (w₀ : EuclideanSpace ℝ (Fin n)) (b₀ : ℝ) :
    let Y : Ω → ℝ := fun ω ↦ ⟪w₀, X ω⟫ + b₀ + ξ ω
    (∀ α ∈ Ico (0 : ℝ) 1,
      IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ stochNuSVRObj P X Y α 0 p.1 p.2)
        univ (w₀, b₀)) ∧
    (∀ α ∈ Ico (0 : ℝ) 1, ∀ᵐ x ∂(P.map X),
      ⟪w₀, x⟫ + b₀ ∈ cvarNormStatistic (condDistrib Y X P x) α id) ∧
    (∀ᵐ x ∂(P.map X), ⟪w₀, x⟫ + b₀ = ∫ y, y ∂(condDistrib Y X P x)) ∧
    (MemLp X 2 P → MemLp ξ 2 P →
      ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, Measurable g → MemLp (fun ω ↦ g (X ω)) 2 P →
        ∫ ω, (Y ω - (⟪w₀, X ω⟫ + b₀)) ^ 2 ∂P ≤ ∫ ω, (Y ω - g (X ω)) ^ 2 ∂P) := by
  intro Y
  have hmean0 : ∫ ω, ξ ω ∂P = 0 := integral_eq_zero_of_neg_invariant hξ hsym
  have hmin : ∀ α ∈ Ico (0 : ℝ) 1,
      IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ stochNuSVRObj P X Y α 0 p.1 p.2)
        univ (w₀, b₀) := fun α hα ↦ by
    simpa only [add_zero] using homoskedastic_affine_stochNuSVRObj_optimal P hX hξ hInd w₀ b₀ hα
      (mem_cvarNormStatistic_of_neg_invariant hξ.aemeasurable hsym hα)
  have hY_int : Integrable Y P :=
    ((integrable_inner_dro hX w₀).add (integrable_const b₀)).add hξ
  have hInd_res : IndepFun X (linearResidual X Y w₀ b₀) P := by
    rwa [show linearResidual X Y w₀ b₀ = ξ by ext ω; simp [Y, linearResidual_apply]]
  have hae_stat : ∀ α ∈ Ico (0 : ℝ) 1, ∀ᵐ x ∂(P.map X),
      ⟪w₀, x⟫ + b₀ ∈ cvarNormStatistic (condDistrib Y X P x) α id := fun α hα ↦
    (svr_estimation_asymptotic_unbiased P hX hY_int hα (hmin α hα) hInd_res).1
  have hae_mean : ∀ᵐ x ∂(P.map X), ⟪w₀, x⟫ + b₀ = ∫ y, y ∂(condDistrib Y X P x) :=
    (condDistrib_integral_add_of_indepFun hX.aemeasurable hξ hInd w₀ b₀).mono fun x hx ↦ by
      rw [hx, hmean0, add_zero]
  refine ⟨hmin, hae_stat, hae_mean, fun hX2 hξ2 g hg hg2 ↦ ?_⟩
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ⟪w₀, x⟫ + b₀
  have hf_meas : Measurable f :=
    ((continuous_const.inner continuous_id).add continuous_const).measurable
  have hfX2 : MemLp (fun ω ↦ f (X ω)) 2 P :=
    ((hX2.norm.const_mul ‖w₀‖).mono
      ((continuous_const.inner continuous_id).measurable.comp_aemeasurable
        hX2.aemeasurable).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact abs_real_inner_le_norm w₀ (X ω))).add (memLp_const b₀)
  exact least_squares_regression_optimal P hX.aemeasurable (hfX2.add hξ2) hf_meas hfX2
    hae_mean g hg hg2

/-- **General optimal `α` selection procedure (`main.tex:1063-1070`, Steps 1–5)**:
for `μ = E[ξ]`, `u ∈ q_{(1-α)/2}(ξ)`, `v ∈ q_{(1+α)/2}(ξ)` with `u ≤ v`, `u + v = 2 * μ`, and
`ε = (v - u) / 2`, `(w₀, b₀ + μ)` minimizes `stochNuSVRObj` and `stochEpsSVRObj` at `λ = 0`,
recovers `E[Y | X]`, and gives `P.real {ω | |ξ ω - μ| ≤ ε} = α` when atomless at `u, v`. -/
theorem optimal_alpha_selection_steps_homoskedastic {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {ξ : Ω → ℝ}
    (hX : Integrable X P) (hξ : Integrable ξ P) (hInd : IndepFun X ξ P)
    (w₀ : EuclideanSpace ℝ (Fin n)) (b₀ : ℝ) {α u v : ℝ} (hα : α ∈ Ico (0 : ℝ) 1)
    (hu : u ∈ rvQuantileInterval P ((1 - α) / 2) ξ)
    (hv : v ∈ rvQuantileInterval P ((1 + α) / 2) ξ)
    (huv_le : u ≤ v) (huv_mean : u + v = 2 * ∫ ω, ξ ω ∂P) :
    let μ := ∫ ω, ξ ω ∂P
    let ε := (v - u) / 2
    let Y : Ω → ℝ := fun ω ↦ ⟪w₀, X ω⟫ + b₀ + ξ ω
    0 ≤ ε ∧ μ ∈ cvarNormStatistic P α ξ ∧ μ ∈ vapnikShiftedQuantileStatistic P ε α ξ ∧
    IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ stochNuSVRObj P X Y α 0 p.1 p.2)
      univ (w₀, b₀ + μ) ∧
    IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ stochEpsSVRObj P X Y ε 0 p.1 p.2)
      univ (w₀, b₀ + μ) ∧
    (∀ᵐ x ∂(P.map X), ⟪w₀, x⟫ + b₀ + μ = ∫ y, y ∂(condDistrib Y X P x)) ∧
    ((P.map ξ) {u} = 0 → (P.map ξ) {v} = 0 → P.real {ω | |ξ ω - μ| ≤ ε} = α) := by
  intro μ ε Y
  have hε0 : 0 ≤ ε := by dsimp [ε]; linarith
  have hμ_cvar : μ ∈ cvarNormStatistic P α ξ :=
    mem_cvarNormStatistic_iff.mpr ⟨u, hu, v, hv, by dsimp [μ]; linarith⟩
  have hμ_vap : μ ∈ vapnikShiftedQuantileStatistic P ε α ξ :=
    mem_vapnikShiftedQuantileStatistic_iff.mpr
      ⟨by convert hu using 1; dsimp [μ, ε]; linarith,
       by convert hv using 1; dsimp [μ, ε]; linarith⟩
  have hY_int : Integrable Y P := ((integrable_inner_dro hX w₀).add (integrable_const b₀)).add hξ
  have hmin_eps :
      IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ stochEpsSVRObj P X Y ε 0 p.1 p.2)
        univ (w₀, b₀ + μ) := by
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ⟪w₀, x⟫ + b₀ + μ
    have hf_meas : Measurable f :=
      ((continuous_const.inner continuous_id).add continuous_const).add continuous_const
        |>.measurable
    have hf_int : Integrable (fun ω ↦ f (X ω)) P :=
      ((integrable_inner_dro hX w₀).add (integrable_const b₀)).add (integrable_const μ)
    let f₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ⟪w₀, x⟫ + b₀
    have hf₀_meas : Measurable f₀ :=
      ((continuous_const.inner continuous_id).add continuous_const).measurable
    have _ : IsProbabilityMeasure (P.map ξ) :=
      (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).mpr ‹_›
    have hcond : ∀ᵐ x ∂(P.map X),
        f x ∈ vapnikShiftedQuantileStatistic (condDistrib Y X P x) ε α id := by
      refine (condDistrib_add_of_indepFun_dro P hX.aemeasurable hξ.aemeasurable hInd
        hf₀_meas).mono fun x hx ↦ ?_
      change condDistrib Y X P x = (P.map ξ).map (· + f₀ x) at hx
      rw [mem_vapnikShiftedQuantileStatistic_iff, hx, rvQuantileInterval_def,
        rvQuantileInterval_def, Measure.map_id, erealQuantileInterval_map_add_right,
        erealQuantileInterval_map_add_right]
      simp only [mem_image, f, f₀]
      rw [mem_vapnikShiftedQuantileStatistic_iff, rvQuantileInterval_def,
        rvQuantileInterval_def] at hμ_vap
      exact ⟨⟨μ - ε, hμ_vap.1, by ring⟩, ⟨μ + ε, hμ_vap.2, by ring⟩⟩
    intro p _; simp only [stochEpsSVRObj_apply, zero_div, zero_mul, add_zero]
    let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ⟪p.1, x⟫ + p.2
    have hopt := vapnik_conditional_statistic_optimal P hX.aemeasurable hY_int hε0 hf_meas hf_int
      (fun _ ↦ α) (Eventually.of_forall fun _ ↦ hα) hcond g
      ((continuous_const.inner continuous_id).add continuous_const).measurable
      ((integrable_inner_dro hX p.1).add (integrable_const p.2))
    change vapnikErrorReal P ε (linearResidual X Y w₀ (b₀ + μ)) ≤
      vapnikErrorReal P ε (linearResidual X Y p.1 p.2)
    rw [show linearResidual X Y w₀ (b₀ + μ) = fun ω ↦ Y ω - f (X ω) by
        ext ω; simp [f, linearResidual_apply]; ring,
      show linearResidual X Y p.1 p.2 = fun ω ↦ Y ω - g (X ω) by
        ext ω; simp [g, linearResidual_apply]]
    exact hopt
  refine ⟨hε0, hμ_cvar, hμ_vap,
    homoskedastic_affine_stochNuSVRObj_optimal P hX hξ hInd w₀ b₀ hα hμ_cvar, hmin_eps,
    (condDistrib_integral_add_of_indepFun hX.aemeasurable hξ hInd w₀ b₀).mono fun _ hx ↦ hx.symm,
    fun hu0 hv0 ↦ ?_⟩
  let ν := P.map ξ
  have _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).mpr ‹_›
  have hβ₁ : (1 - α) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hβ₂ : (1 + α) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  rw [mem_rvQuantileInterval_iff, mem_erealQuantileInterval_iff_measureReal hβ₁] at hu
  rw [mem_rvQuantileInterval_iff, mem_erealQuantileInterval_iff_measureReal hβ₂] at hv
  have hu_real : ν.real {u} = 0 := by simp [Measure.real_def, show ν {u} = 0 from hu0]
  have h_io_u : ν.real (Iio u) = (1 - α) / 2 := by
    have h_iic : ν.real (Iic u) = ν.real (Iio u) := by
      rw [← Iio_union_right, measureReal_union
        (Set.disjoint_singleton_right.mpr fun h : u < u ↦ h.false) (measurableSet_singleton u),
        hu_real, add_zero]
    rw [cdf_eq_real, h_iic] at hu; linarith [hu.1, hu.2]
  have h_ic_v : ν.real (Iic v) = (1 + α) / 2 := by
    have hv_real : ν.real {v} = 0 := by simp [Measure.real_def, show ν {v} = 0 from hv0]
    have h_iic : ν.real (Iic v) = ν.real (Iio v) := by
      rw [← Iio_union_right, measureReal_union
        (Set.disjoint_singleton_right.mpr fun h : v < v ↦ h.false) (measurableSet_singleton v),
        hv_real, add_zero]
    rw [cdf_eq_real] at hv; linarith [hv.1, hv.2]
  have hset : {ω | |ξ ω - μ| ≤ ε} = ξ ⁻¹' Icc u v := by
    ext ω; simp only [Set.mem_ofPred_eq, mem_preimage, mem_Icc, abs_sub_le_iff]; dsimp [μ, ε]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hunion : Iio u ∪ Icc u v = Iic v := by
    ext y; simp only [mem_union, mem_Iio, mem_Icc, mem_Iic]
    refine ⟨?_, fun h ↦ lt_or_ge y u |>.imp id fun h2 ↦ ⟨h2, h⟩⟩
    rintro (h | ⟨_, h⟩)
    · exact h.le.trans huv_le
    · exact h
  have hdisj : Disjoint (Iio u) (Icc u v) :=
    Set.disjoint_left.mpr fun _ (h1 : _ < u) (h2 : u ≤ _ ∧ _) ↦ h1.not_ge h2.1
  have hmeas_sum : ν.real (Iio u) + ν.real (Icc u v) = ν.real (Iic v) := by
    rw [← measureReal_union hdisj measurableSet_Icc, hunion]
  rw [hset, ← map_measureReal_apply_of_aemeasurable hξ.aemeasurable measurableSet_Icc]
  change ν.real (Icc u v) = α; linarith

end OptimalAlphaSelection

section Section5CaseStudies

variable {l n : ℕ}

/-- **Section 5 primal-dual and kernelized correspondence (`main.tex:1224-1235`, Eq. `5.2`)**. -/
theorem section_5_primal_dual_kernel_correspondence [NeZero l] {C α : ℝ} (hC : 0 < C)
    (hα : α ∈ Ico (0 : ℝ) 1) (Xmat : Matrix (Fin l) (Fin n) ℝ) (y : Fin l → ℝ) :
    let C' := C * (l : ℝ)
    let K := Xmat * Xmatᵀ
    let P_emp := empiricalSampleMeasure (fun i ↦ WithLp.toLp 2 (Xmat i)) y
    ∃ (wStar : EuclideanSpace ℝ (Fin n)) (bStar : ℝ) (μStar : Fin l → ℝ),
      (∑ i : Fin l, |μStar i| ≤ C * (l : ℝ) * (1 - α)) ∧
      (∀ i : Fin l, -C ≤ μStar i ∧ μStar i ≤ C) ∧
      (∑ i : Fin l, μStar i = 0) ∧
      IsMaxOn (dualKernelSVRObj K y) (dualSVRFeasibleSet l C' α) μStar ∧
      IsMaxOn (libsvmDualSVRObj K y) (libsvmDualFeasibleSet l C' α)
        (fun i ↦ max (μStar i) 0, fun i ↦ max (-μStar i) 0) ∧
      IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ primalMatrixSVRObj Xmat y C' α p.1 p.2)
        univ (wStar, bStar) ∧
      IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          stochNuSVRObj P_emp Prod.fst Prod.snd α (1 / C') p.1 p.2) univ (wStar, bStar) ∧
      libsvmDualSVRObj K y (fun i ↦ max (μStar i) 0, fun i ↦ max (-μStar i) 0) =
        dualKernelSVRObj K y μStar ∧
      dualKernelSVRObj K y μStar = primalMatrixSVRObj Xmat y C' α wStar bStar ∧
      primalMatrixSVRObj Xmat y C' α wStar bStar =
        C' * stochNuSVRObj P_emp Prod.fst Prod.snd α (1 / C') wStar bStar ∧
      wStar = WithLp.toLp 2 (Xmatᵀ.mulVec μStar) := by
  intro C' K P_emp
  have hC' : 0 < C' := mul_pos hC (Nat.cast_pos.mpr (NeZero.pos l))
  obtain ⟨wStar, bStar, μStar, hμ_feas, hμ_max, hw_min, hstrong, hw_rec, _, _⟩ :=
    strongDuality_primalMatrixSVRObj hC' hα Xmat y
  have hbox : (∑ i : Fin l, |μStar i| ≤ C * (l : ℝ) * (1 - α)) ∧
      (∀ i : Fin l, -C ≤ μStar i ∧ μStar i ≤ C) ∧ (∑ i : Fin l, μStar i = 0) := by
    have hmem : μStar ∈ dualSVRFeasibleSet l C' α := hμ_feas
    rwa [dualSVRFeasibleSet_mul_card C α] at hmem
  have hstoch_eq : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
      primalMatrixSVRObj Xmat y C' α p.1 p.2 =
        C' * stochNuSVRObj P_emp Prod.fst Prod.snd α (1 / C') p.1 p.2 := fun p ↦
    primalMatrixSVRObj_mul_card_eq_stochNuSVRObj hC Xmat y α p.1 p.2
  have hstoch_min : IsMinOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      stochNuSVRObj P_emp Prod.fst Prod.snd α (1 / C') p.1 p.2) univ (wStar, bStar) := by
    intro p _
    have h := hw_min (mem_univ p)
    change primalMatrixSVRObj Xmat y C' α wStar bStar ≤ primalMatrixSVRObj Xmat y C' α p.1 p.2
      at h
    rw [hstoch_eq (wStar, bStar), hstoch_eq p] at h
    exact (mul_le_mul_iff_right₀ hC').mp h
  exact ⟨wStar, bStar, μStar, hbox.1, hbox.2.1, hbox.2.2, hμ_max,
    (isMaxOn_dualKernelSVRObj_iff_libsvm K y).mp hμ_max, hw_min, hstoch_min,
    (dualKernelSVRObj_eq_libsvmDualSVRObj_posNeg K y μStar).symm, hstrong,
    hstoch_eq (wStar, bStar), hw_rec⟩

/-- **Symmetry of centered Laplace measure**:
`(laplaceMeasure 0 b).map Neg.neg = laplaceMeasure 0 b`. -/
theorem laplaceMeasure_zero_map_neg (b : ℝ) :
    (laplaceMeasure 0 b).map Neg.neg = laplaceMeasure 0 b := by
  simpa using laplaceMeasure_map_affine 0 b 0 (by norm_num : (-1 : ℝ) ≠ 0)

private lemma laplaceMeasure_zero_one_measureReal_singleton (x : ℝ) :
    (laplaceMeasure 0 1).real {x} = 0 := by
  have hac : laplaceMeasure 0 1 ≪ volume := by
    rw [laplaceMeasure_eq_withDensity]; exact withDensity_absolutelyContinuous volume _
  have h0 : laplaceMeasure 0 1 {x} = 0 := hac Real.volume_singleton
  simp [Measure.real_def, h0]

private lemma laplaceMeasure_zero_one_measureReal_Iio (x : ℝ) :
    (laplaceMeasure 0 1).real (Iio x) = cdf (laplaceMeasure 0 1) x := by
  have _ : IsProbabilityMeasure (laplaceMeasure 0 1) :=
    isProbabilityMeasure_laplaceMeasure (by norm_num) 0
  rw [cdf_eq_real, ← Iio_union_right, measureReal_union
    (Set.disjoint_singleton_right.mpr fun h : x < x ↦ h.false) (measurableSet_singleton x),
    laplaceMeasure_zero_one_measureReal_singleton x, add_zero]

/-- **Laplace(0, 1) quantile interval at `4 / 5` (`α = 0.6` in Section 5 Table 1)**. -/
theorem laplaceMeasure_zero_one_quantileInterval_four_fifths :
    erealQuantileInterval (laplaceMeasure 0 1) (4 / 5) = {Real.log (5 / 2)} := by
  have _ : IsProbabilityMeasure (laplaceMeasure 0 1) :=
    isProbabilityMeasure_laplaceMeasure (by norm_num) 0
  ext x
  rw [mem_erealQuantileInterval_iff_measureReal (by norm_num : (4 / 5 : ℝ) ∈ Ioo 0 1),
    laplaceMeasure_zero_one_measureReal_Iio x, mem_singleton_iff]
  have hcdf_iff : cdf (laplaceMeasure 0 1) x = 4 / 5 ↔ x = Real.log (5 / 2) := by
    rw [cdf_laplaceMeasure_eq (by norm_num) 0 x]
    by_cases hx : x < 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]
      exact ⟨fun h ↦ by linarith [Real.exp_lt_one_iff.mpr (by linarith : (x - 0) / 1 < 0)],
        fun h ↦ by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 5 / 2)]⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
      refine ⟨fun h ↦ ?_, fun hx_eq ↦ by
        rw [hx_eq, sub_zero, div_one, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num⟩
      simp only [sub_zero, div_one] at h
      have hlog := congrArg Real.log (show Real.exp (-x) = 2 / 5 by linarith)
      rw [Real.log_exp] at hlog
      have hinv : Real.log (5 / 2) = -Real.log (2 / 5) := by rw [← Real.log_inv]; norm_num
      linarith
  exact ⟨fun ⟨h1, h2⟩ ↦ hcdf_iff.mp (le_antisymm h1 h2), fun h ↦ by
    have heq := hcdf_iff.mpr h; exact ⟨heq.le, heq.ge⟩⟩

/-- **Laplace(0, 1) quantile interval at `1 / 5`**. -/
theorem laplaceMeasure_zero_one_quantileInterval_one_fifth :
    erealQuantileInterval (laplaceMeasure 0 1) (1 / 5) = {-Real.log (5 / 2)} := by
  have _ : IsProbabilityMeasure (laplaceMeasure 0 1) :=
    isProbabilityMeasure_laplaceMeasure (by norm_num) 0
  have h4 := laplaceMeasure_zero_one_quantileInterval_four_fifths
  rw [erealQuantileInterval_eq_Icc _ (by norm_num : (4 / 5 : ℝ) ∈ Ioo 0 1)] at h4
  have hneg : (laplaceMeasure 0 1).neg = laplaceMeasure 0 1 := by
    rw [Measure.neg_def]; exact laplaceMeasure_zero_map_neg 1
  have h15 : (1 / 5 : ℝ) ∈ Ioo 0 1 := by norm_num
  ext x
  rw [erealQuantileInterval_eq_Icc _ h15, ← hneg, Measure.quantile_neg h15.1 h15.2,
    Measure.upperQuantile_neg h15.1 h15.2, show (1 - (1 / 5 : ℝ)) = 4 / 5 by norm_num,
    mem_Icc, mem_singleton_iff]
  have hq := Set.ext_iff.mp h4 (Real.log (5 / 2))
  simp only [mem_Icc, mem_singleton_iff, iff_true] at hq
  have hqu := Set.ext_iff.mp h4 (-x)
  simp only [mem_Icc, mem_singleton_iff] at hqu
  exact ⟨fun ⟨hx1, hx2⟩ ↦ by linarith [hqu.mp ⟨by linarith, by linarith⟩],
    fun h ↦ ⟨by linarith [hq.2], by linarith [hq.1]⟩⟩

/-- **Exact `quantile_laplaceMeasure` value at `4 / 5`**: `Real.log (5 / 2) ≈ 0.91629`. -/
theorem laplaceMeasure_zero_one_quantile_four_fifths :
    (laplaceMeasure 0 1).quantile (4 / 5) = Real.log (5 / 2) := by
  rw [quantile_laplaceMeasure (by norm_num) (by norm_num : (4 / 5 : ℝ) ∈ Ioo 0 1),
    ite_eq_right_iff.mpr (by norm_num),
    show (2 : ℝ) * (1 - 4 / 5) = (5 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv]; ring

/-- **Laplace(0, 1) CVaR-norm statistic at `α = 3 / 5` (`0.6`)**: `{0}`. -/
theorem laplaceMeasure_zero_one_cvarNormStatistic :
    cvarNormStatistic (laplaceMeasure 0 1) (3 / 5) id = {0} := by
  ext c
  rw [mem_cvarNormStatistic_iff, rvQuantileInterval_def, rvQuantileInterval_def, Measure.map_id,
    show (1 - (3 / 5 : ℝ)) / 2 = 1 / 5 by norm_num,
    show (1 + (3 / 5 : ℝ)) / 2 = 4 / 5 by norm_num,
    laplaceMeasure_zero_one_quantileInterval_one_fifth,
    laplaceMeasure_zero_one_quantileInterval_four_fifths, mem_singleton_iff]
  exact ⟨fun ⟨u, hu, v, hv, h⟩ ↦ by rw [mem_singleton_iff] at hu hv; linarith,
    fun hc ↦ ⟨-Real.log (5 / 2), rfl, Real.log (5 / 2), rfl, by linarith⟩⟩

/-- **Laplace(0, 1) symmetric coverage at `ε = Real.log (5 / 2)` (`α = 0.6`, `ν = 0.4`)**. -/
theorem laplaceMeasure_zero_one_abs_cdf_three_fifths :
    (laplaceMeasure 0 1).real {x : ℝ | |x| ≤ Real.log (5 / 2)} = 3 / 5 := by
  have _ : IsProbabilityMeasure (laplaceMeasure 0 1) :=
    isProbabilityMeasure_laplaceMeasure (by norm_num) 0
  let ε := Real.log (5 / 2)
  have hε_pos : 0 < ε := Real.log_pos (by norm_num)
  have hset : {x : ℝ | |x| ≤ ε} = Icc (-ε) ε := by ext x; simp [abs_le]
  have hunion : Iio (-ε) ∪ Icc (-ε) ε = Iic ε := by
    ext x; simp only [mem_union, mem_Iio, mem_Icc, mem_Iic]
    refine ⟨?_, fun h ↦ lt_or_ge x (-ε) |>.imp id fun h2 ↦ ⟨h2, h⟩⟩
    rintro (h | ⟨_, h⟩)
    · exact h.le.trans (by linarith)
    · exact h
  have hdisj : Disjoint (Iio (-ε)) (Icc (-ε) ε) :=
    Set.disjoint_left.mpr fun _ (h1 : _ < -ε) (h2 : -ε ≤ _ ∧ _) ↦ h1.not_ge h2.1
  have hsum : (laplaceMeasure 0 1).real (Iio (-ε)) + (laplaceMeasure 0 1).real (Icc (-ε) ε) =
      (laplaceMeasure 0 1).real (Iic ε) := by
    rw [← measureReal_union hdisj measurableSet_Icc, hunion]
  have h_hi : (laplaceMeasure 0 1).real (Iic ε) = 4 / 5 := by
    rw [← cdf_eq_real, cdf_laplaceMeasure_eq (by norm_num) 0 ε,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hε_pos.not_gt)]
    dsimp [ε]; rw [sub_zero, div_one, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have h_lo : (laplaceMeasure 0 1).real (Iio (-ε)) = 1 / 5 := by
    rw [laplaceMeasure_zero_one_measureReal_Iio (-ε), cdf_laplaceMeasure_eq (by norm_num) 0 (-ε),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith : -ε < 0) h)]
    dsimp [ε]; rw [sub_zero, div_one, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  rw [hset]; linarith

/-- **Laplace(0, 1) strict `|x| < log (5 / 2)` probability** (`= 3 / 5`). -/
theorem laplaceMeasure_zero_one_abs_lt_three_fifths :
    (laplaceMeasure 0 1).real {x : ℝ | |x| < Real.log (5 / 2)} = 3 / 5 := by
  have _ : IsProbabilityMeasure (laplaceMeasure 0 1) :=
    isProbabilityMeasure_laplaceMeasure (by norm_num) 0
  let ε := Real.log (5 / 2)
  have hε_pos : 0 < ε := Real.log_pos (by norm_num)
  have h_le : {x : ℝ | |x| ≤ ε} = {x : ℝ | |x| < ε} ∪ ({-ε, ε} : Set ℝ) := by
    ext x; simp only [Set.mem_ofPred_eq, mem_union, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun hx ↦ (lt_or_eq_of_le hx).imp id fun h ↦ ?_, ?_⟩
    · rcases abs_eq hε_pos.le |>.mp h with rfl | rfl <;> simp
    · rintro (h | rfl | rfl)
      · exact h.le
      · simp [abs_of_pos hε_pos]
      · simp [abs_of_pos hε_pos]
  have h_null : (laplaceMeasure 0 1).real ({-ε, ε} : Set ℝ) = 0 := by
    rw [show ({-ε, ε} : Set ℝ) = {-ε} ∪ {ε} by rfl,
      measureReal_union (Set.disjoint_singleton.mpr (by linarith)) (measurableSet_singleton ε),
      laplaceMeasure_zero_one_measureReal_singleton (-ε),
      laplaceMeasure_zero_one_measureReal_singleton ε, add_zero]
  have hdisj2 : Disjoint {x : ℝ | |x| < ε} ({-ε, ε} : Set ℝ) :=
    Set.disjoint_left.mpr fun x hx hmem ↦ by
      rcases hmem with rfl | rfl
      · simp [abs_neg, abs_of_pos hε_pos] at hx
      · simp [abs_of_pos hε_pos] at hx
  have hsum : (laplaceMeasure 0 1).real {x : ℝ | |x| ≤ ε} =
      (laplaceMeasure 0 1).real {x : ℝ | |x| < ε} +
        (laplaceMeasure 0 1).real ({-ε, ε} : Set ℝ) := by
    rw [h_le, measureReal_union hdisj2 ((measurableSet_singleton _).insert _)]
  rw [h_null, add_zero] at hsum
  exact hsum.symm.trans laplaceMeasure_zero_one_abs_cdf_three_fifths

/-- **Laplace(0, 1) `ν`-SVR ↔ `ε`-SVR analytical connection at `α = 0.6`, `ε = log (5 / 2)`**. -/
theorem laplaceMeasure_zero_one_vapnik_connection :
    (3 / 5 : ℝ) ∈ vapnikAlphaSet (laplaceMeasure 0 1) (Real.log (5 / 2)) id ∧
    vapnikShiftedQuantileStatistic (laplaceMeasure 0 1) (Real.log (5 / 2)) (3 / 5) id = {0} ∧
    Real.log (5 / 2) ∈ rvQuantileInterval (laplaceMeasure 0 1) (3 / 5) (fun x : ℝ ↦ |x|) := by
  have _ : IsProbabilityMeasure (laplaceMeasure 0 1) :=
    isProbabilityMeasure_laplaceMeasure (by norm_num) 0
  have h1 : (3 / 5 : ℝ) ∈ vapnikAlphaSet (laplaceMeasure 0 1) (Real.log (5 / 2)) id := by
    rw [mem_vapnikAlphaSet_iff, rvQuantileInterval_def, rvQuantileInterval_def, Measure.map_id,
      show (1 + (3 / 5 : ℝ)) / 2 = 4 / 5 by norm_num,
      show (1 - (3 / 5 : ℝ)) / 2 = 1 / 5 by norm_num,
      laplaceMeasure_zero_one_quantileInterval_four_fifths,
      laplaceMeasure_zero_one_quantileInterval_one_fifth]
    exact ⟨by norm_num, Real.log (5 / 2), rfl, -Real.log (5 / 2), rfl, by ring⟩
  have h2 : vapnikShiftedQuantileStatistic (laplaceMeasure 0 1) (Real.log (5 / 2)) (3 / 5) id =
      {0} := by
    ext c
    rw [mem_vapnikShiftedQuantileStatistic_iff, rvQuantileInterval_def, rvQuantileInterval_def,
      Measure.map_id, show (1 - (3 / 5 : ℝ)) / 2 = 1 / 5 by norm_num,
      show (1 + (3 / 5 : ℝ)) / 2 = 4 / 5 by norm_num,
      laplaceMeasure_zero_one_quantileInterval_one_fifth,
      laplaceMeasure_zero_one_quantileInterval_four_fifths,
      mem_singleton_iff, mem_singleton_iff, mem_singleton_iff]
    exact ⟨fun ⟨hlo, hhi⟩ ↦ by linarith, fun hc ↦ ⟨by linarith, by linarith⟩⟩
  have h3 : Real.log (5 / 2) ∈
      rvQuantileInterval (laplaceMeasure 0 1) (3 / 5) (fun x : ℝ ↦ |x|) := by
    let μ := (laplaceMeasure 0 1).map (fun x : ℝ ↦ |x|)
    have habs_meas : Measurable (fun x : ℝ ↦ |x|) := continuous_abs.measurable
    have _ : IsProbabilityMeasure μ :=
      (Measure.isProbabilityMeasure_map_iff habs_meas.aemeasurable).mpr inferInstance
    rw [mem_rvQuantileInterval_iff,
      mem_erealQuantileInterval_iff_measureReal (by norm_num : (3 / 5 : ℝ) ∈ Ioo 0 1),
      cdf_eq_real, map_measureReal_apply_of_aemeasurable habs_meas.aemeasurable measurableSet_Iic,
      map_measureReal_apply_of_aemeasurable habs_meas.aemeasurable measurableSet_Iio,
      show (fun x : ℝ ↦ |x|) ⁻¹' Iic (Real.log (5 / 2)) = {x : ℝ | |x| ≤ Real.log (5 / 2)}
        from rfl,
      show (fun x : ℝ ↦ |x|) ⁻¹' Iio (Real.log (5 / 2)) = {x : ℝ | |x| < Real.log (5 / 2)}
        from rfl,
      laplaceMeasure_zero_one_abs_cdf_three_fifths, laplaceMeasure_zero_one_abs_lt_three_fifths]
    exact ⟨le_rfl, le_rfl⟩
  exact ⟨h1, h2, h3⟩

/-- **Section 5 analytical homoskedastic Laplace regression (`main.tex:1201-1255`)**. -/
theorem section_5_laplace_homoskedastic_regression {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin 1)} {ξ : Ω → ℝ}
    (hX : Integrable X P) (hξ_law : HasLaw ξ (laplaceMeasure 0 1) P) (hInd : IndepFun X ξ P) :
    let w₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let Y : Ω → ℝ := fun ω ↦ ⟪w₀, X ω⟫ + 0 + ξ ω
    cvarNormStatistic P (3 / 5) ξ = {0} ∧
    IsMinOn (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ stochNuSVRObj P X Y (3 / 5) 0 p.1 p.2)
      univ (w₀, 0) ∧
    IsMinOn (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦
        stochEpsSVRObj P X Y (Real.log (5 / 2)) 0 p.1 p.2) univ (w₀, 0) ∧
    (∀ᵐ x ∂(P.map X), ∫ y, y ∂(condDistrib Y X P x) = x.ofLp 0) := by
  intro w₀ Y
  have hξ_map : P.map ξ = laplaceMeasure 0 1 := hξ_law.map_eq
  have hξ_int : Integrable ξ P := by
    have h_id : Integrable id (laplaceMeasure 0 1) := integrable_id_laplaceMeasure 0
    rw [← hξ_map] at h_id
    exact (integrable_map_measure aestronglyMeasurable_id hξ_law.aemeasurable).mp h_id
  have hstat : cvarNormStatistic P (3 / 5) ξ = {0} := by
    rw [cvarNormStatistic_def, rvQuantileInterval_def, rvQuantileInterval_def, hξ_map]
    simpa [cvarNormStatistic_def, rvQuantileInterval_def, Measure.map_id] using
      laplaceMeasure_zero_one_cvarNormStatistic
  have hsym : P.map ξ = P.map (fun ω ↦ -ξ ω) := by
    have hneg : P.map (fun ω ↦ -ξ ω) = (P.map ξ).map Neg.neg :=
      (AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable
        hξ_law.aemeasurable).symm
    rw [hneg, hξ_map, laplaceMeasure_zero_map_neg 1]
  have hopt := optimal_alpha_selection_homoskedastic hX hξ_int hInd hsym w₀ 0
  have hmean0 : ∫ ω, ξ ω ∂P = 0 := integral_eq_zero_of_neg_invariant hξ_int hsym
  have hu : -Real.log (5 / 2) ∈ rvQuantileInterval P ((1 - (3 / 5 : ℝ)) / 2) ξ := by
    rw [rvQuantileInterval_def, hξ_map, show (1 - (3 / 5 : ℝ)) / 2 = 1 / 5 by norm_num,
      laplaceMeasure_zero_one_quantileInterval_one_fifth]; rfl
  have hv : Real.log (5 / 2) ∈ rvQuantileInterval P ((1 + (3 / 5 : ℝ)) / 2) ξ := by
    rw [rvQuantileInterval_def, hξ_map, show (1 + (3 / 5 : ℝ)) / 2 = 4 / 5 by norm_num,
      laplaceMeasure_zero_one_quantileInterval_four_fifths]; rfl
  have hsteps := optimal_alpha_selection_steps_homoskedastic hX hξ_int hInd w₀ 0
    (by norm_num : (3 / 5 : ℝ) ∈ Ico 0 1) hu hv
    (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 5 / 2)])
    (by rw [hmean0]; ring)
  have hmin_eps : IsMinOn (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦
      stochEpsSVRObj P X Y (Real.log (5 / 2)) 0 p.1 p.2) univ (w₀, 0) := by
    have h := hsteps.2.2.2.2.1
    rw [hmean0, add_zero, show (Real.log (5 / 2) - -Real.log (5 / 2)) / 2 =
      Real.log (5 / 2) by ring] at h
    exact h
  have hae_mean : ∀ᵐ x ∂(P.map X), ∫ y, y ∂(condDistrib Y X P x) = x.ofLp 0 :=
    hopt.2.2.1.mono fun x hx ↦ by
      have hinner : ⟪w₀, x⟫ = x.ofLp 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [w₀, dotProduct]
      linarith
  exact ⟨hstat, hopt.1 (3 / 5) (by norm_num), hmin_eps, hae_mean⟩

/-- **Errata 6 (`main.tex:1205`)**: `(2 * d)⁻¹ * exp (-|x - a| / (2 * d))` integrates to `2 ≠ 1`,
and `laplaceMeasure 0 2` has `4/5`-quantile `2 * log (5 / 2)` vs Table 1's `log (5 / 2)`. -/
theorem errata_6_laplace_density_integral_eq_two (a : ℝ) {d : ℝ} (hd : 0 < d) :
    (∫ x : ℝ, (2 * d)⁻¹ * Real.exp (-|x - a| / (2 * d))) = 2 ∧
    (∫ x : ℝ, (2 * d)⁻¹ * Real.exp (-|x - a| / (2 * d))) ≠ 1 ∧
    (∫ x : ℝ, laplacePDFReal a d x) = 1 ∧
    (laplaceMeasure 0 2).quantile (4 / 5) = 2 * Real.log (5 / 2) ∧
    (laplaceMeasure 0 2).quantile (4 / 5) ≠ (laplaceMeasure 0 1).quantile (4 / 5) := by
  have h2d : 0 < 2 * d := by linarith
  have hfn : (fun x : ℝ ↦ (2 * d)⁻¹ * Real.exp (-|x - a| / (2 * d))) =
      fun x ↦ 2 * laplacePDFReal a (2 * d) x := by
    ext x; rw [laplacePDFReal_of_pos h2d]; field_simp [hd.ne']
  have hint2 : (∫ x : ℝ, (2 * d)⁻¹ * Real.exp (-|x - a| / (2 * d))) = 2 := by
    rw [hfn, integral_const_mul, integral_laplacePDFReal h2d a, mul_one]
  have hq2 : (laplaceMeasure 0 2).quantile (4 / 5) = 2 * Real.log (5 / 2) := by
    rw [quantile_laplaceMeasure (by norm_num : (0 : ℝ) < 2)
        (by norm_num : (4 / 5 : ℝ) ∈ Ioo 0 1), ite_eq_right_iff.mpr (by norm_num),
      show (2 : ℝ) * (1 - 4 / 5) = (5 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv]; ring
  have hq_ne : (laplaceMeasure 0 2).quantile (4 / 5) ≠ (laplaceMeasure 0 1).quantile (4 / 5) := by
    rw [hq2, laplaceMeasure_zero_one_quantile_four_fifths]
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 5 / 2)]
  exact ⟨hint2, by rw [hint2]; norm_num, integral_laplacePDFReal hd a, hq2, hq_ne⟩

end Section5CaseStudies

end Papers.arxiv_2212_09178
