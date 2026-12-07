module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae Oh Woo, "Analytic Mutual Information in
   Bayesian Neural Networks", arXiv:2201.09815 (v1), https://arxiv.org/abs/2201.09815. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Dirichlet.Density

/-!
# Hybrid Janossy Density and Joint Entropy on the Simplex Chart

This module formalizes the point-process Janossy density and hybrid joint entropy identities from
Section 2 (, Equations (5)–(7)) of Jae Oh Woo,
*Analytic Mutual Information in Bayesian Neural Networks* (`arXiv:2201.09815v3`).

## Main definitions

* `Papers.arxiv_2201_09815.janossyDensity`: hybrid Janossy density `j(p, y = i) = p_i f(p)` on a
  simplex chart `{i // i ≠ i₀} → ℝ` (Equation (5), ).
* `Papers.arxiv_2201_09815.janossyJointEntropy`: hybrid joint entropy
  `H(Φ(x, ω), Y(x, ω)) = -∑ i, ∫ j(p, i) log j(p, i) dp` (Equation (6), ).

## Main results

* `Papers.arxiv_2201_09815.janossyJointEntropy_eq_diffEntropy_add_aleatoric`: forward hybrid chain
  rule `H(Φ, Y) = h(Φ) + 𝔼_Φ[H(Y | Φ)]`.
* `Papers.arxiv_2201_09815.janossyJointEntropy_eq_outputEntropy_add_condDiffEntropy`: reverse
  hybrid chain rule `H(Φ, Y) = H(Y) + 𝔼_Y[h(Φ | Y)]`.
* `Papers.arxiv_2201_09815.bald_eq_diffEntropy_add_outputEntropy_sub_janossy` and
  `Papers.arxiv_2201_09815.bald_eq_diffEntropy_sub_condDiffEntropy`: both equivalent forms of
  Equation (7).

## Source correspondence

* Section 2, Equation (5), Equation (6), and Equation (7) of
  `main.tex` (`arXiv:2201.09815v3`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2201_09815

section JanossyHybridEntropy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma integrable_finset_sum_chart {α β : Type*} [MeasurableSpace β] (s : Finset α)
    (f : α → β → ℝ) (μ : Measure β) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_chart {α β : Type*} [MeasurableSpace β] (s : Finset α)
    (f : α → β → ℝ) (μ : Measure β) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum_chart s _ μ fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- **Janossy density function**:
For a chart density `f` on `{i // i ≠ i₀} → ℝ` representing the law of `Φ(x, ω)` on the simplex
chart, `j(p, y = i) = p_i * f(p)`. -/
def janossyDensity (i₀ : ι) (f : ({i // i ≠ i₀} → ℝ) → ℝ) (x : {i // i ≠ i₀} → ℝ) (i : ι) : ℝ :=
  TauCeti.Probability.dirichletChart i₀ x i * f x

/-- Definitional unfolding of `janossyDensity`. -/
theorem janossyDensity_def (i₀ : ι) (f : ({i // i ≠ i₀} → ℝ) → ℝ)
    (x : {i // i ≠ i₀} → ℝ) (i : ι) :
    janossyDensity i₀ f x i = TauCeti.Probability.dirichletChart i₀ x i * f x := by
  unfold janossyDensity; rfl

/-- **Hybrid joint entropy**:
`H(Φ(x, ω), Y(x, ω)) = -∑ i, ∫ j(p, i) log j(p, i) dp`. -/
def janossyJointEntropy (i₀ : ι) (f : ({i // i ≠ i₀} → ℝ) → ℝ) : ℝ :=
  -∑ i : ι, ∫ x : {i // i ≠ i₀} → ℝ,
    janossyDensity i₀ f x i * Real.log (janossyDensity i₀ f x i)

/-- Definitional unfolding of `janossyJointEntropy`. -/
theorem janossyJointEntropy_def (i₀ : ι) (f : ({i // i ≠ i₀} → ℝ) → ℝ) :
    janossyJointEntropy i₀ f =
      -∑ i : ι, ∫ x : {i // i ≠ i₀} → ℝ,
        janossyDensity i₀ f x i * Real.log (janossyDensity i₀ f x i) := by
  unfold janossyJointEntropy; rfl

private lemma janossy_pointwise_identity {i₀ : ι} {f : ({i // i ≠ i₀} → ℝ) → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_supp : ∀ x, x ∉ TauCeti.Probability.dirichletChartRegion i₀ → f x = 0)
    (x : {i // i ≠ i₀} → ℝ) :
    (∑ i : ι, janossyDensity i₀ f x i * Real.log (janossyDensity i₀ f x i)) =
      f x * Real.log (f x) +
        f x * ∑ i : ι, TauCeti.Probability.dirichletChart i₀ x i *
          Real.log (TauCeti.Probability.dirichletChart i₀ x i) := by
  by_cases hx : x ∈ TauCeti.Probability.dirichletChartRegion i₀
  · by_cases hfx : f x = 0
    · simp [janossyDensity_def, hfx]
    · have hfx_pos : 0 < f x := lt_of_le_of_ne (hf_nonneg x) (Ne.symm hfx)
      have hterm : ∀ i : ι,
          janossyDensity i₀ f x i * Real.log (janossyDensity i₀ f x i) =
            (f x * Real.log (f x)) * TauCeti.Probability.dirichletChart i₀ x i +
              f x * (TauCeti.Probability.dirichletChart i₀ x i *
                Real.log (TauCeti.Probability.dirichletChart i₀ x i)) := by
        intro i
        have hpi_pos : 0 < TauCeti.Probability.dirichletChart i₀ x i :=
          TauCeti.Probability.dirichletChart_pos hx i
        rw [janossyDensity_def, Real.log_mul hpi_pos.ne' hfx_pos.ne']
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
        TauCeti.Probability.sum_dirichletChart i₀ x, mul_one]
  · simp [janossyDensity_def, hf_supp x hx]

/-- **Hybrid joint entropy chain rule (forward direction)**:
`H(Φ(x, ω), Y(x, ω)) = h(Φ(x, ω)) + 𝔼_Φ[H(Y(x, ω) | Φ(x, ω))]`. -/
theorem janossyJointEntropy_eq_diffEntropy_add_aleatoric {i₀ : ι} {f : ({i // i ≠ i₀} → ℝ) → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_supp : ∀ x, x ∉ TauCeti.Probability.dirichletChartRegion i₀ → f x = 0)
    (hf_log_int : Integrable (fun x ↦ f x * Real.log (f x)) volume)
    (hf_cond_int : ∀ i : ι,
      Integrable (fun x ↦ f x * (TauCeti.Probability.dirichletChart i₀ x i *
        Real.log (TauCeti.Probability.dirichletChart i₀ x i))) volume)
    (hj_int : ∀ i : ι,
      Integrable (fun x ↦ janossyDensity i₀ f x i * Real.log (janossyDensity i₀ f x i)) volume) :
    janossyJointEntropy i₀ f =
      (-∫ x, f x * Real.log (f x)) +
        ∫ x, f x * (-∑ i : ι, TauCeti.Probability.dirichletChart i₀ x i *
          Real.log (TauCeti.Probability.dirichletChart i₀ x i)) := by
  rw [janossyJointEntropy_def, ← integral_finset_sum_chart Finset.univ _ volume fun i _ ↦ hj_int i]
  simp_rw [janossy_pointwise_identity hf_nonneg hf_supp]
  have hsum_int : Integrable
      (fun x ↦ f x * ∑ i : ι, TauCeti.Probability.dirichletChart i₀ x i *
        Real.log (TauCeti.Probability.dirichletChart i₀ x i)) volume := by
    have heq : (fun x ↦ f x * ∑ i : ι, TauCeti.Probability.dirichletChart i₀ x i *
        Real.log (TauCeti.Probability.dirichletChart i₀ x i)) =
        fun x ↦ ∑ i : ι, f x * (TauCeti.Probability.dirichletChart i₀ x i *
          Real.log (TauCeti.Probability.dirichletChart i₀ x i)) :=
      funext fun x ↦ Finset.mul_sum _ _ _
    rw [heq]
    exact integrable_finset_sum_chart Finset.univ _ volume fun i _ ↦ hf_cond_int i
  rw [integral_add hf_log_int hsum_int]
  simp_rw [mul_neg]
  rw [integral_neg]
  ring

/-- **Hybrid joint entropy chain rule (reverse direction)**:
`H(Φ(x, ω), Y(x, ω)) = H(Y(x, ω)) + 𝔼_Y[h(Φ(x, ω) | Y(x, ω))]`, where `q i = ∫ j(p, i) dp`
is the marginal probability of class `i`. -/
theorem janossyJointEntropy_eq_outputEntropy_add_condDiffEntropy {i₀ : ι}
    {f : ({i // i ≠ i₀} → ℝ) → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_supp : ∀ x, x ∉ TauCeti.Probability.dirichletChartRegion i₀ → f x = 0)
    (hf_int : Integrable f volume)
    (hj_int : ∀ i : ι,
      Integrable (fun x ↦ janossyDensity i₀ f x i * Real.log (janossyDensity i₀ f x i)) volume) :
    let q : ι → ℝ := fun i ↦ ∫ x, janossyDensity i₀ f x i
    janossyJointEntropy i₀ f =
      (-∑ i : ι, q i * Real.log (q i)) +
        ∑ i : ι, q i * (-∫ x, (janossyDensity i₀ f x i / q i) *
          Real.log (janossyDensity i₀ f x i / q i)) := by
  intro q
  rw [janossyJointEntropy_def]
  have hj_dom : ∀ i : ι, Integrable (fun x ↦ janossyDensity i₀ f x i) volume := by
    intro i
    have hmeas_coord : Measurable fun x : {i // i ≠ i₀} → ℝ ↦
        TauCeti.Probability.dirichletChart i₀ x i := by
      have hm := TauCeti.Probability.measurable_dirichletChart (i₀ := i₀)
      fun_prop
    refine hf_int.mono' (hmeas_coord.aestronglyMeasurable.mul hf_int.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ TauCeti.Probability.dirichletChartRegion i₀
    · have hp0 : 0 < TauCeti.Probability.dirichletChart i₀ x i :=
        TauCeti.Probability.dirichletChart_pos hx i
      have hp1 : TauCeti.Probability.dirichletChart i₀ x i ≤ 1 := by
        have hs := TauCeti.Probability.sum_dirichletChart i₀ x
        have hle : TauCeti.Probability.dirichletChart i₀ x i ≤
            ∑ k, TauCeti.Probability.dirichletChart i₀ x k :=
          Finset.single_le_sum (fun k _ ↦ (TauCeti.Probability.dirichletChart_pos hx k).le)
            (Finset.mem_univ i)
        linarith
      rw [janossyDensity_def, Real.norm_eq_abs, abs_mul, abs_of_pos hp0,
        abs_of_nonneg (hf_nonneg x)]
      exact mul_le_of_le_one_left (hf_nonneg x) hp1
    · simp [janossyDensity_def, hf_supp x hx]
  have hterm : ∀ i : ι,
      (∫ x, janossyDensity i₀ f x i * Real.log (janossyDensity i₀ f x i)) =
        q i * Real.log (q i) +
          q i * ∫ x, (janossyDensity i₀ f x i / q i) *
            Real.log (janossyDensity i₀ f x i / q i) := by
    intro i
    have hj_nn : ∀ x, 0 ≤ janossyDensity i₀ f x i := fun x ↦ by
      by_cases hx : x ∈ TauCeti.Probability.dirichletChartRegion i₀
      · exact mul_nonneg (TauCeti.Probability.dirichletChart_pos hx i).le (hf_nonneg x)
      · simp [janossyDensity_def, hf_supp x hx]
    have hqi_nn : 0 ≤ q i := integral_nonneg hj_nn
    by_cases hqi : q i = 0
    · have hae0 : (fun x ↦ janossyDensity i₀ f x i) =ᵐ[volume] fun _ ↦ (0 : ℝ) :=
        (integral_eq_zero_iff_of_nonneg hj_nn (hj_dom i)).mp hqi
      have hae_log :
          (fun x ↦ janossyDensity i₀ f x i * Real.log (janossyDensity i₀ f x i)) =ᵐ[volume]
            fun _ ↦ (0 : ℝ) := hae0.mono fun x hx ↦ by simp [hx]
      rw [integral_congr_ae hae_log]
      simp [hqi]
    · have hqi_pos : 0 < q i := lt_of_le_of_ne hqi_nn (Ne.symm hqi)
      have hcongr :
          (fun x ↦ janossyDensity i₀ f x i * Real.log (janossyDensity i₀ f x i)) =
          fun x ↦ Real.log (q i) * janossyDensity i₀ f x i +
            q i * ((janossyDensity i₀ f x i / q i) *
              Real.log (janossyDensity i₀ f x i / q i)) := by
        ext x
        by_cases hjx : janossyDensity i₀ f x i = 0
        · simp [hjx]
        · rw [Real.log_div hjx hqi_pos.ne']
          field_simp
          ring
      have hint_part2 : Integrable
          (fun x ↦ (janossyDensity i₀ f x i / q i) *
            Real.log (janossyDensity i₀ f x i / q i)) volume := by
        have hrel :
            (fun x ↦ (janossyDensity i₀ f x i / q i) *
              Real.log (janossyDensity i₀ f x i / q i)) =
            fun x ↦ (q i)⁻¹ * (janossyDensity i₀ f x i * Real.log (janossyDensity i₀ f x i)) -
              ((q i)⁻¹ * Real.log (q i)) * janossyDensity i₀ f x i := by
          ext x
          by_cases hjx : janossyDensity i₀ f x i = 0
          · simp [hjx]
          · rw [Real.log_div hjx hqi_pos.ne']
            field_simp
        rw [hrel]
        exact ((hj_int i).const_mul _).sub ((hj_dom i).const_mul _)
      rw [hcongr, integral_add ((hj_dom i).const_mul _) (hint_part2.const_mul _),
        integral_const_mul, integral_const_mul]
      dsimp only [q]
      ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ ↦ ?_)
  ring

/-- **Hybrid mutual information formula (Equation (7), first form, )**:
`h(Φ(x, ω)) + H(Y(x, ω)) - H(Φ(x, ω), Y(x, ω)) = H(Y(x, ω)) - 𝔼_Φ[H(Y(x, ω) | Φ(x, ω))]`. -/
theorem bald_eq_diffEntropy_add_outputEntropy_sub_janossy {i₀ : ι} {f : ({i // i ≠ i₀} → ℝ) → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_supp : ∀ x, x ∉ TauCeti.Probability.dirichletChartRegion i₀ → f x = 0)
    (hf_log_int : Integrable (fun x ↦ f x * Real.log (f x)) volume)
    (hf_cond_int : ∀ i : ι,
      Integrable (fun x ↦ f x * (TauCeti.Probability.dirichletChart i₀ x i *
        Real.log (TauCeti.Probability.dirichletChart i₀ x i))) volume)
    (hj_int : ∀ i : ι,
      Integrable (fun x ↦ janossyDensity i₀ f x i * Real.log (janossyDensity i₀ f x i)) volume)
    (hY : ℝ) :
    (-∫ x, f x * Real.log (f x)) + hY - janossyJointEntropy i₀ f =
      hY - ∫ x, f x * (-∑ i : ι, TauCeti.Probability.dirichletChart i₀ x i *
        Real.log (TauCeti.Probability.dirichletChart i₀ x i)) := by
  rw [janossyJointEntropy_eq_diffEntropy_add_aleatoric hf_nonneg hf_supp hf_log_int
    hf_cond_int hj_int]
  ring

/-- **Hybrid mutual information formula (Equation (7), second form, )**:
`h(Φ(x, ω)) + H(Y(x, ω)) - H(Φ(x, ω), Y(x, ω)) = h(Φ(x, ω)) - 𝔼_Y[h(Φ(x, ω) | Y(x, ω))]`. -/
theorem bald_eq_diffEntropy_sub_condDiffEntropy {i₀ : ι} {f : ({i // i ≠ i₀} → ℝ) → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_supp : ∀ x, x ∉ TauCeti.Probability.dirichletChartRegion i₀ → f x = 0)
    (hf_int : Integrable f volume)
    (hj_int : ∀ i : ι,
      Integrable (fun x ↦ janossyDensity i₀ f x i * Real.log (janossyDensity i₀ f x i)) volume) :
    let q : ι → ℝ := fun i ↦ ∫ x, janossyDensity i₀ f x i
    (-∫ x, f x * Real.log (f x)) + (-∑ i : ι, q i * Real.log (q i)) - janossyJointEntropy i₀ f =
      (-∫ x, f x * Real.log (f x)) -
        ∑ i : ι, q i * (-∫ x, (janossyDensity i₀ f x i / q i) *
          Real.log (janossyDensity i₀ f x i / q i)) := by
  intro q
  rw [janossyJointEntropy_eq_outputEntropy_add_condDiffEntropy hf_nonneg hf_supp hf_int hj_int]
  ring

end JanossyHybridEntropy

end Papers.arxiv_2201_09815
