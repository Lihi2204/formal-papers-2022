module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allon Adir, Ehud Aharoni, Nir Drucker, Eyal
   Kushnir, Ramy Masalha, Michael Mirkin, Omri Soceanu, "Privacy-preserving record linkage using
   local sensitive hash and private set intersection", arXiv:2203.14284,
   https://arxiv.org/abs/2203.14284, DOI: https://doi.org/10.1007/978-3-031-16815-4_22. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Weighted Min-Hash Distribution Equivalence (Appendix D, Lemma 1)

Formalizes Appendix D (`sec:weights`, `main.tex:812-844`) of Adir et al., *Privacy-preserving
record linkage using local sensitive hash and private set intersection* (`arXiv:2203.14284`),
in particular **Lemma 1** (`lemma_weighted`, `main.tex:824-838`):

If $H_1, \dots, H_w$ ($w \ge 1$) are i.i.d. random variables uniformly distributed over $[0, 1]$
(`TauCeti.Probability.uniformMeasure 0 1`), then the transformed single hash
$X = 1 - (1 - H_1)^{1/w}$ has the exact same probability distribution as
$Y = \min(H_1, \dots, H_w)$.

We also prove the non-vacuity of the hypotheses on the canonical product probability space
`Measure.pi (fun _ : Fin w ↦ uniformMeasure 0 1)` (`lemma_weighted_nonvacuous`).

## Main definitions

* `Papers.arxiv_2203_14284.weightedHashTransform`: the transformation
  $x \mapsto 1 - (1 - x)^{1/w}$.
* `Papers.arxiv_2203_14284.minUniform`: the pointwise minimum
  $\omega \mapsto \min_{i : \mathrm{Fin}\,w} H_i(\omega)$ for $w > 0$.

## Main results

* `Papers.arxiv_2203_14284.cdf_minUniform`: closed-form CDF of $Y = \min(H_1, \dots, H_w)$.
* `Papers.arxiv_2203_14284.cdf_weightedHashTransform`: closed-form CDF of
  $X = 1 - (1 - H_1)^{1/w}$.
* `Papers.arxiv_2203_14284.lemma_weighted`: Lemma 1 (`lemma_weighted`, `main.tex:824-828`) —
  equality of distributions $P.\mathrm{map}\,X = P.\mathrm{map}\,Y$.
* `Papers.arxiv_2203_14284.lemma_weighted_nonvacuous`: non-degenerate witness on
  $\mathrm{Fin}\,3$.
-/

public section

namespace Papers.arxiv_2203_14284

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

/-- The hash-dropping transformation $x \mapsto 1 - (1 - x)^{1/w}$ for relative field weight
$w \in \mathbb{N}$ (`main.tex:821,826`). -/
noncomputable def weightedHashTransform (w : ℕ) (x : ℝ) : ℝ :=
  1 - (1 - x) ^ ((1 : ℝ) / (w : ℝ))

@[fun_prop]
theorem continuous_weightedHashTransform (w : ℕ) : Continuous (weightedHashTransform w) := by
  unfold weightedHashTransform
  have hexp : (0 : ℝ) ≤ (1 : ℝ) / (w : ℝ) := by positivity
  exact continuous_const.sub ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hexp)

@[fun_prop]
theorem measurable_weightedHashTransform (w : ℕ) : Measurable (weightedHashTransform w) :=
  (continuous_weightedHashTransform w).measurable

/-- The pointwise minimum $Y(\omega) = \min(H_1(\omega), \dots, H_w(\omega))$ of $w > 0$
real-valued random variables (`main.tex:825`). -/
def minUniform {Ω : Type*} {w : ℕ} (hw : 0 < w) (H : Fin w → Ω → ℝ) (ω : Ω) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hw⟩⟩) fun i ↦ H i ω

private theorem aemeasurable_finset_inf' {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι) (hs : s.Nonempty) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, AEMeasurable (f i) P) :
    AEMeasurable (fun ω ↦ s.inf' hs (fun i ↦ f i ω)) P := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a t hat ih =>
      rcases t.eq_empty_or_nonempty with rfl | ht
      · simpa using hf a (Finset.mem_singleton_self a)
      · have hstep : (fun ω ↦ (insert a t).inf' hs fun i ↦ f i ω) =
            fun ω ↦ min (f a ω) (t.inf' ht fun i ↦ f i ω) := by
          funext ω
          exact Finset.inf'_insert ht _
        rw [hstep]
        exact (hf a (Finset.mem_insert_self a t)).min
          (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

@[fun_prop]
theorem aemeasurable_minUniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {w : ℕ} (hw : 0 < w) {H : Fin w → Ω → ℝ} (hH : ∀ i, AEMeasurable (H i) P) :
    AEMeasurable (minUniform hw H) P :=
  aemeasurable_finset_inf' Finset.univ _ H fun i _ ↦ hH i

private theorem uniformMeasure_zero_one_Ioi (y : ℝ) :
    uniformMeasure 0 1 (Set.Ioi y) = ENNReal.ofReal (1 - cdf (uniformMeasure 0 1) y) := by
  have hcompl : (Set.Ioi y) = (Set.Iic y)ᶜ := Set.compl_Iic.symm
  rw [hcompl, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ,
    ← ofReal_cdf (uniformMeasure 0 1) y,
    ENNReal.ofReal_sub 1 (cdf_nonneg _ y), ENNReal.ofReal_one]

/-- The CDF of $Y = \min(H_1, \dots, H_w)$ for i.i.d. $\mathrm{Uniform}[0, 1]$ random variables
equals $1 - (1 - F_H(y))^w$ (`main.tex:832`). -/
theorem cdf_minUniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {w : ℕ} (hw : 0 < w) {H : Fin w → Ω → ℝ}
    (hIndep : iIndepFun H P) (hUnif : ∀ i, HasLaw (H i) (uniformMeasure 0 1) P) (y : ℝ) :
    cdf (P.map (minUniform hw H)) y = 1 - (1 - cdf (uniformMeasure 0 1) y) ^ w := by
  have hYae : AEMeasurable (minUniform hw H) P :=
    aemeasurable_minUniform hw fun i ↦ (hUnif i).aemeasurable
  have : IsProbabilityMeasure (P.map (minUniform hw H)) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hYae MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hle_compl : (P.map (minUniform hw H)) (Set.Iic y) =
      1 - (P.map (minUniform hw H)) (Set.Ioi y) := by
    have h := measure_compl (μ := P.map (minUniform hw H)) (s := Set.Iic y) measurableSet_Iic
      (measure_ne_top _ _)
    rw [Set.compl_Iic, measure_univ] at h
    have hle1 : (P.map (minUniform hw H)) (Set.Iic y) ≤ 1 := prob_le_one
    rw [h, ENNReal.sub_sub_cancel ENNReal.one_ne_top hle1]
  have hIoi : (P.map (minUniform hw H)) (Set.Ioi y) =
      ENNReal.ofReal ((1 - cdf (uniformMeasure 0 1) y) ^ w) := by
    rw [Measure.map_apply_of_aemeasurable hYae measurableSet_Ioi]
    have hpre : minUniform hw H ⁻¹' Set.Ioi y = ⋂ i ∈ (Finset.univ : Finset (Fin w)),
        (H i ⁻¹' Set.Ioi y) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iInter, Finset.mem_univ, forall_true_left,
        minUniform, Finset.lt_inf'_iff]
    rw [hpre, (iIndepFun_iff _ _ _).1 hIndep Finset.univ
      (fun i _ ↦ ⟨Set.Ioi y, measurableSet_Ioi, rfl⟩)]
    have hfac : ∀ i : Fin w, P (H i ⁻¹' Set.Ioi y) =
        ENNReal.ofReal (1 - cdf (uniformMeasure 0 1) y) := fun i ↦ by
      have hmeas : P {ω | H i ω ∈ Set.Ioi y} = uniformMeasure 0 1 (Set.Ioi y) :=
        (hUnif i).measure_eq measurableSet_Ioi
      simpa only [Set.preimage, uniformMeasure_zero_one_Ioi] using hmeas
    simp only [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.ofReal_pow (sub_nonneg.2 (cdf_le_one _ y))]
  have h1 : 0 ≤ (1 - cdf (uniformMeasure 0 1) y) ^ w :=
    pow_nonneg (sub_nonneg.2 (cdf_le_one _ y)) w
  have h2 : (1 - cdf (uniformMeasure 0 1) y) ^ w ≤ 1 :=
    pow_le_one₀ (sub_nonneg.2 (cdf_le_one _ y)) (sub_le_self 1 (cdf_nonneg _ y))
  have hc : ENNReal.ofReal (cdf (P.map (minUniform hw H)) y) =
      ENNReal.ofReal (1 - (1 - cdf (uniformMeasure 0 1) y) ^ w) := by
    rw [ofReal_cdf, hle_compl, hIoi, ENNReal.ofReal_sub 1 h1, ENNReal.ofReal_one]
  exact (ENNReal.ofReal_eq_ofReal_iff (cdf_nonneg _ y) (sub_nonneg.2 h2)).1 hc

/-- The CDF of $X = 1 - (1 - H_1)^{1/w}$ for $H_1 \sim \mathrm{Uniform}[0, 1]$ equals
$1 - (1 - F_H(x))^w$ (`main.tex:832-836`). -/
theorem cdf_weightedHashTransform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {w : ℕ} (hw : 0 < w) {H₁ : Ω → ℝ}
    (hUnif : HasLaw H₁ (uniformMeasure 0 1) P) (x : ℝ) :
    cdf (P.map (fun ω ↦ weightedHashTransform w (H₁ ω))) x =
      1 - (1 - cdf (uniformMeasure 0 1) x) ^ w := by
  have hXae : AEMeasurable (fun ω ↦ weightedHashTransform w (H₁ ω)) P :=
    (measurable_weightedHashTransform w).comp_aemeasurable hUnif.aemeasurable
  have hmap : P.map (fun ω ↦ weightedHashTransform w (H₁ ω)) =
      (uniformMeasure 0 1).map (weightedHashTransform w) := by
    rw [← hUnif.map_eq,
      AEMeasurable.map_map_of_aemeasurable (measurable_weightedHashTransform w).aemeasurable
        hUnif.aemeasurable]
    rfl
  have : IsProbabilityMeasure ((uniformMeasure 0 1).map (weightedHashTransform w)) :=
    ⟨by rw [Measure.map_apply (measurable_weightedHashTransform w) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  rw [hmap]
  have hwR : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.2 hw
  have hc : ENNReal.ofReal (cdf ((uniformMeasure 0 1).map (weightedHashTransform w)) x) =
      ENNReal.ofReal (1 - (1 - cdf (uniformMeasure 0 1) x) ^ w) := by
    rw [ofReal_cdf, Measure.map_apply (measurable_weightedHashTransform w) measurableSet_Iic]
    have hae : ∀ᵐ u ∂uniformMeasure 0 1, u ∈ Set.Ioc (0 : ℝ) 1 := ae_mem_Ioc_uniformMeasure
    by_cases hx0 : x ≤ 0
    · have hcdf : cdf (uniformMeasure 0 1) x = 0 := by
        rw [cdf_uniformMeasure zero_lt_one]
        simp [hx0]
      rw [hcdf, sub_zero, one_pow, sub_self, ENNReal.ofReal_zero]
      refine measure_mono_null (fun u hu ↦ ?_) (ae_iff.1 hae)
      intro huIoc
      simp only [Set.mem_preimage, Set.mem_Iic, weightedHashTransform] at hu
      have h1u_lt : 1 - u < 1 := by linarith [huIoc.1]
      have h1u_nn : 0 ≤ 1 - u := by linarith [huIoc.2]
      have hrpow_lt : (1 - u) ^ ((1 : ℝ) / (w : ℝ)) < 1 :=
        Real.rpow_lt_one h1u_nn h1u_lt (by positivity)
      linarith
    · push Not at hx0
      by_cases hx1 : 1 ≤ x
      · have hcdf : cdf (uniformMeasure 0 1) x = 1 := by
          rw [cdf_uniformMeasure zero_lt_one]
          simp [not_le.2 hx0, hx1]
        rw [hcdf, sub_self, zero_pow hw.ne', sub_zero, ENNReal.ofReal_one]
        have hsub : Set.Ioc (0 : ℝ) 1 ⊆ weightedHashTransform w ⁻¹' Set.Iic x := by
          intro u hu
          simp only [Set.mem_preimage, Set.mem_Iic, weightedHashTransform]
          have hrpow_nn : 0 ≤ (1 - u) ^ ((1 : ℝ) / (w : ℝ)) :=
            Real.rpow_nonneg (by linarith [hu.2]) _
          linarith
        exact le_antisymm prob_le_one
          ((by rw [← measure_univ (μ := uniformMeasure 0 1)]
               exact measure_mono_ae (hae.mono fun u hu _ ↦ hsub hu)))
      · push Not at hx1
        have hcdf : cdf (uniformMeasure 0 1) x = x := by
          rw [cdf_uniformMeasure zero_lt_one]
          simp [not_le.2 hx0, not_le.2 hx1]
        rw [hcdf]
        have hiff : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
            u ∈ weightedHashTransform w ⁻¹' Set.Iic x ↔ u ∈ Set.Iic (1 - (1 - x) ^ w) := by
          intro u hu
          simp only [Set.mem_preimage, Set.mem_Iic, weightedHashTransform]
          have h1u_nn : 0 ≤ 1 - u := by linarith [hu.2]
          have h1x_nn : 0 ≤ 1 - x := by linarith
          constructor
          · intro h
            have hle : 1 - x ≤ (1 - u) ^ ((1 : ℝ) / (w : ℝ)) := by linarith
            have hpow : (1 - x) ^ (w : ℝ) ≤ ((1 - u) ^ ((1 : ℝ) / (w : ℝ))) ^ (w : ℝ) :=
              Real.rpow_le_rpow h1x_nn hle hwR.le
            rw [← Real.rpow_mul h1u_nn, one_div_mul_cancel hwR.ne', Real.rpow_one,
              Real.rpow_natCast] at hpow
            linarith
          · intro h
            have hle : (1 - x) ^ w ≤ 1 - u := by linarith
            have hpow : ((1 - x) ^ (w : ℝ)) ^ ((1 : ℝ) / (w : ℝ)) ≤
                (1 - u) ^ ((1 : ℝ) / (w : ℝ)) := by
              rw [Real.rpow_natCast]
              exact Real.rpow_le_rpow (pow_nonneg h1x_nn w) hle (by positivity)
            rw [← Real.rpow_mul h1x_nn, mul_one_div_cancel hwR.ne', Real.rpow_one] at hpow
            linarith
        have heq : (uniformMeasure 0 1) (weightedHashTransform w ⁻¹' Set.Iic x) =
            (uniformMeasure 0 1) (Set.Iic (1 - (1 - x) ^ w)) :=
          measure_congr (hae.mono hiff)
        rw [heq, ← ofReal_cdf]
        have hval_pos : 0 < 1 - (1 - x) ^ w := by
          have : (1 - x) ^ w < 1 := pow_lt_one₀ (by linarith) (by linarith) hw.ne'
          linarith
        have hval_lt : 1 - (1 - x) ^ w < 1 := by
          have : 0 < (1 - x) ^ w := pow_pos (by linarith) w
          linarith
        rw [cdf_uniformMeasure zero_lt_one]
        simp [not_le.2 hval_pos, not_le.2 hval_lt]
  have h2 : (1 - cdf (uniformMeasure 0 1) x) ^ w ≤ 1 :=
    pow_le_one₀ (sub_nonneg.2 (cdf_le_one _ x)) (sub_le_self 1 (cdf_nonneg _ x))
  exact (ENNReal.ofReal_eq_ofReal_iff (cdf_nonneg _ x) (sub_nonneg.2 h2)).1 hc

/-- **Lemma 1** (`lemma_weighted`, `main.tex:824-828`): Let $H_1, \dots, H_w$ ($w \ge 1$) be
i.i.d. random variables with uniform distribution over $[0, 1]$, and let
$Y = \min(H_1, \dots, H_w)$. Then $X = 1 - (1 - H_1)^{1/w}$ has the same distribution as $Y$. -/
theorem lemma_weighted {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {w : ℕ} (hw : 0 < w) {H : Fin w → Ω → ℝ}
    (hIndep : iIndepFun H P) (hUnif : ∀ i, HasLaw (H i) (uniformMeasure 0 1) P) :
    P.map (fun ω ↦ weightedHashTransform w (H ⟨0, hw⟩ ω)) = P.map (minUniform hw H) := by
  have hXae : AEMeasurable (fun ω ↦ weightedHashTransform w (H ⟨0, hw⟩ ω)) P :=
    (measurable_weightedHashTransform w).comp_aemeasurable (hUnif ⟨0, hw⟩).aemeasurable
  have hYae : AEMeasurable (minUniform hw H) P :=
    aemeasurable_minUniform hw fun i ↦ (hUnif i).aemeasurable
  have : IsProbabilityMeasure (P.map (fun ω ↦ weightedHashTransform w (H ⟨0, hw⟩ ω))) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hXae MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have : IsProbabilityMeasure (P.map (minUniform hw H)) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hYae MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  apply Measure.eq_of_cdf
  ext x
  rw [cdf_weightedHashTransform hw (hUnif ⟨0, hw⟩) x, cdf_minUniform hw hIndep hUnif x]

/-- Equivalent `HasLaw` phrasing of Lemma 1 (`lemma_weighted`): $X = 1 - (1 - H_1)^{1/w}$ has the
law of $Y = \min(H_1, \dots, H_w)$. -/
theorem hasLaw_weightedHashTransform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {w : ℕ} (hw : 0 < w) {H : Fin w → Ω → ℝ}
    (hIndep : iIndepFun H P) (hUnif : ∀ i, HasLaw (H i) (uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ weightedHashTransform w (H ⟨0, hw⟩ ω)) (P.map (minUniform hw H)) P where
  aemeasurable :=
    (measurable_weightedHashTransform w).comp_aemeasurable (hUnif ⟨0, hw⟩).aemeasurable
  map_eq := lemma_weighted hw hIndep hUnif

/-- Non-vacuity witness for Lemma 1 (`lemma_weighted`): on the canonical product space
`(Fin 3 → ℝ)` with `Measure.pi (fun _ ↦ uniformMeasure 0 1)`, the coordinate projections satisfy
all hypotheses of `lemma_weighted` for weight `w = 3`. -/
theorem lemma_weighted_nonvacuous :
    let P : Measure (Fin 3 → ℝ) := Measure.pi (fun _ : Fin 3 ↦ uniformMeasure 0 1)
    let H : Fin 3 → (Fin 3 → ℝ) → ℝ := fun i ω ↦ ω i
    IsProbabilityMeasure P ∧ iIndepFun H P ∧
      (∀ i, HasLaw (H i) (uniformMeasure 0 1) P) ∧
      P.map (fun ω ↦ weightedHashTransform 3 (H ⟨0, by decide⟩ ω)) =
        P.map (minUniform (by decide) H) := by
  intro P H
  have hP : IsProbabilityMeasure P := inferInstance
  have hIndep : iIndepFun H P :=
    iIndepFun_pi (μ := fun _ : Fin 3 ↦ uniformMeasure 0 1) (X := fun _ ↦ id)
      (fun _ ↦ aemeasurable_id)
  have hUnif : ∀ i : Fin 3, HasLaw (H i) (uniformMeasure 0 1) P := fun i ↦
    (MeasureTheory.measurePreserving_eval (fun _ : Fin 3 ↦ uniformMeasure 0 1) i).hasLaw
  exact ⟨hP, hIndep, hUnif, lemma_weighted (by decide) hIndep hUnif⟩

end Papers.arxiv_2203_14284
